import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
  ⟨0, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨1, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨2, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨3, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨4, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨5, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨6, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨7, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨8, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨9, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨10, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨11, [(124,125),(125,126),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨12, [(122,123),(123,124),(124,125),(125,126),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨13, [(121,122),(122,123),(123,124),(124,125),(125,126),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300)]⟩,
  ⟨14, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨15, [(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨16, [(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨17, [(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(178,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨18, [(120,121),(121,122),(122,123),(123,124),(124,125),(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨19, [(123,124),(124,125),(186,188),(188,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨20, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨21, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨22, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨23, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨24, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨25, [(123,124),(124,125),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨26, [(122,123),(123,124),(124,125),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨27, [(120,121),(121,122),(122,123),(123,124),(124,125),(206,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨28, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨29, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨30, [(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨31, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(220,224),(224,228),(228,230)]⟩,
  ⟨32, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨33, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨34, [(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨35, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨36, [(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨37, [(123,124),(124,125),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨38, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨39, [(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨40, [(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨41, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324)]⟩,
  ⟨42, [(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328)]⟩,
  ⟨43, [(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨44, [(152,154),(154,156),(156,158),(158,160),(240,242),(242,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨45, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334)]⟩,
  ⟨46, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨47, [(226,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨48, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨49, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨50, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨51, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨52, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨53, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨54, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨55, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨56, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨57, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨58, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨59, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨60, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨61, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨62, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨63, [(190,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨64, [(190,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨65, [(190,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨66, [(190,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨67, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨68, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨69, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨70, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨71, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨72, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨73, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨74, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨75, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨76, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨77, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨78, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨79, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨81, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨82, [(218,220),(220,224),(224,228),(228,232),(232,234),(234,236)]⟩,
  ⟨87, [(170,172),(172,174),(174,176),(176,178)]⟩,
  ⟨88, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨89, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨90, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨91, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨92, [(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨93, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨94, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨95, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨98, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨100, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨101, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨103, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨104, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(150,152),(152,160),(160,176),(176,192),(192,256),(256,258)]⟩,
  ⟨106, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(152,156),(156,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨108, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨109, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨110, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(158,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨112, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨113, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨114, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨115, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨116, [(166,168),(168,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨117, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,272),(272,274)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨119, [(174,176),(176,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨120, [(176,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨122, [(182,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨124, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨125, [(190,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨126, [(192,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨128, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨129, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨130, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨131, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨132, [(216,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(272,274)]⟩,
  ⟨133, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨134, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨135, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨136, [(218,220),(220,222),(222,224),(224,226),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨137, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨139, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨142, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨143, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨144, [(184,186),(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨145, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨146, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨147, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨148, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨149, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨150, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨151, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨152, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨153, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨154, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨155, [(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨187, [(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨188, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨189, [(198,200),(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨190, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨191, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨192, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨193, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨194, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨195, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨196, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨198, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨199, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨200, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨201, [(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨202, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨203, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨204, [(120,121),(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨205, [(116,117),(117,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨206, [(112,113),(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨207, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨208, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨209, [(101,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨210, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨211, [(94,95),(95,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨212, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨213, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨214, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282)]⟩,
  ⟨215, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨216, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨217, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨218, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨219, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨220, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨222, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨223, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨224, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(64,65),(65,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨227, [(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨229, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨234, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨235, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨237, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,206)]⟩,
  ⟨238, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨239, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨240, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨241, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨242, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨243, [(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨244, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨245, [(67,68),(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨246, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨247, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨248, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨249, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨250, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨251, [(78,79),(79,80),(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨252, [(80,81),(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨253, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨254, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨255, [(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 184 168 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨1, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨2, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨3, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨4, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨5, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨6, [(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336)]⟩,
  ⟨7, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨8, [(135,136),(136,137),(137,138),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨9, [(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨10, [(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨11, [(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨12, [(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306)]⟩,
  ⟨13, [(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨14, [(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨15, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨16, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨17, [(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(178,180),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨18, [(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨19, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨20, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨21, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨22, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨24, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨25, [(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨26, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨27, [(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(206,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨28, [(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,138),(208,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨29, [(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨30, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨32, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164)]⟩,
  ⟨33, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(168,170)]⟩,
  ⟨34, [(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨35, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174)]⟩,
  ⟨36, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨37, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨38, [(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(294,296),(296,298),(298,300),(300,302)]⟩,
  ⟨39, [(123,124),(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨40, [(126,127),(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨41, [(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨42, [(130,131),(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨43, [(133,134),(134,135),(135,136),(136,137),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨44, [(136,137),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(242,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨45, [(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨46, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨47, [(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨48, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨49, [(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨50, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨51, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨52, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨53, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨54, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨55, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨56, [(200,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨57, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨58, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨59, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨60, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨61, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334)]⟩,
  ⟨62, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨63, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨64, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨65, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨66, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨67, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨68, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨69, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨70, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨71, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨72, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨73, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨74, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨75, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284)]⟩,
  ⟨76, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨77, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨78, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,266),(266,268)]⟩,
  ⟨79, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨81, [(212,214),(214,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨82, [(218,220),(220,224),(224,232),(232,234),(234,236),(236,238)]⟩,
  ⟨89, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨90, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210)]⟩,
  ⟨91, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨92, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨93, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨94, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨95, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨97, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨98, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨99, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨101, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨103, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨105, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨106, [(154,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨107, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,258)]⟩,
  ⟨108, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(156,160),(160,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨110, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨112, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨113, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨116, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨117, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨119, [(174,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨120, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨122, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨123, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨125, [(190,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨126, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨128, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270),(270,272)]⟩,
  ⟨130, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨131, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272)]⟩,
  ⟨132, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨133, [(224,226),(226,228),(228,230),(230,232),(232,234),(234,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨134, [(238,240),(240,242),(242,244),(244,246),(246,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨135, [(236,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨136, [(218,220),(220,222),(222,224),(224,226),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨137, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268),(268,270)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨139, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264)]⟩,
  ⟨142, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨143, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨144, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨145, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨146, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨147, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨148, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨149, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨150, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨151, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨152, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨153, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨154, [(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨155, [(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨187, [(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨188, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234)]⟩,
  ⟨189, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨190, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨191, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨193, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨194, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨195, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨196, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨197, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨198, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨199, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨200, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,258),(258,260)]⟩,
  ⟨201, [(132,133),(133,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨202, [(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨203, [(123,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨204, [(119,120),(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨205, [(114,115),(115,116),(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨206, [(110,111),(111,112),(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨207, [(106,107),(107,108),(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨208, [(102,103),(103,104),(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨209, [(99,100),(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨210, [(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨211, [(92,93),(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨212, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨213, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨214, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨215, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨216, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨217, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨218, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨219, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨220, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨221, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨222, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨223, [(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨224, [(63,64),(64,65),(65,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨225, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨226, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨229, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨230, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨234, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨236, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨237, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,202),(202,204)]⟩,
  ⟨238, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨239, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨240, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨241, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨242, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨243, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨244, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨245, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨246, [(67,68),(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨247, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨248, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨249, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨250, [(74,75),(75,76),(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨251, [(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨252, [(78,79),(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨253, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨254, [(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨255, [(86,87),(87,88),(88,89),(89,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 184 168 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(155,156),(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨1, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352),(352,354)]⟩,
  ⟨2, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨3, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨4, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨5, [(148,149),(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨6, [(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨7, [(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨8, [(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,150),(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328)]⟩,
  ⟨9, [(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320),(320,322)]⟩,
  ⟨10, [(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨11, [(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310)]⟩,
  ⟨12, [(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨13, [(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨14, [(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(162,163),(163,164),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨15, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩,
  ⟨16, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286)]⟩,
  ⟨17, [(125,126),(126,127),(127,128),(180,182),(182,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨18, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨19, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨20, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨21, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨22, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨24, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨25, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨26, [(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨27, [(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,129),(129,130),(130,131),(131,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(204,206),(206,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨28, [(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,123),(123,124),(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,133),(133,134),(134,135),(135,136),(136,137),(137,138),(138,139),(139,140),(140,141),(141,142),(142,143),(143,144),(144,145),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨29, [(115,116),(116,117),(117,118),(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,143),(143,144),(144,145),(145,146),(146,147),(147,148),(148,149),(149,150),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨30, [(114,115),(115,116),(116,117),(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,151),(151,152),(152,153),(153,154),(154,155),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨31, [(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,157),(157,158),(158,159),(159,160),(160,161),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨32, [(113,114),(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,163),(163,164)]⟩,
  ⟨33, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168)]⟩,
  ⟨34, [(113,114),(114,115),(115,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172)]⟩,
  ⟨35, [(114,115),(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174)]⟩,
  ⟨36, [(115,116),(116,117),(117,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨37, [(117,118),(118,119),(119,120),(120,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176)]⟩,
  ⟨38, [(118,119),(119,120),(120,121),(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨39, [(120,121),(121,122),(122,123),(123,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨40, [(122,123),(123,124),(124,125),(125,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨41, [(124,125),(125,126),(126,127),(127,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330)]⟩,
  ⟨42, [(126,127),(127,128),(128,129),(129,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,330),(330,332),(332,334)]⟩,
  ⟨43, [(128,129),(129,130),(130,131),(131,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(172,174),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336)]⟩,
  ⟨44, [(131,132),(132,133),(133,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(242,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨45, [(133,134),(134,135),(135,136),(136,137),(137,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(236,238),(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,338),(338,340)]⟩,
  ⟨46, [(137,138),(138,139),(139,140),(140,141),(141,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340),(340,342)]⟩,
  ⟨47, [(140,141),(141,142),(142,143),(143,144),(144,145),(145,146),(146,148),(148,150),(150,152),(152,154),(154,156),(156,158),(158,160),(160,162),(162,164),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨48, [(145,146),(146,147),(147,148),(148,149),(149,150),(150,151),(151,152),(152,153),(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨49, [(153,154),(154,155),(155,156),(156,157),(157,158),(158,159),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,342),(342,344)]⟩,
  ⟨50, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨51, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨52, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨53, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344),(344,346)]⟩,
  ⟨54, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344),(344,346)]⟩,
  ⟨55, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨56, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨57, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨58, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,342)]⟩,
  ⟨59, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,338),(338,340)]⟩,
  ⟨60, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336),(336,338)]⟩,
  ⟨61, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨62, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨63, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨64, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨65, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨66, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨67, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨68, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨69, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨70, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨71, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨72, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨73, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨74, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨75, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨76, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨77, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨78, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270)]⟩,
  ⟨79, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨81, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,248)]⟩,
  ⟨82, [(216,218),(218,220),(220,224),(224,232),(232,234),(234,236),(236,238)]⟩,
  ⟨90, [(160,161),(161,162),(162,163),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202)]⟩,
  ⟨91, [(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210)]⟩,
  ⟨92, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨93, [(151,152),(152,153),(153,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨94, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨95, [(149,150),(150,151),(151,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨96, [(149,150),(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨97, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨98, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨99, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨100, [(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨101, [(150,151),(151,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨102, [(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨103, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨104, [(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨105, [(154,155),(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨106, [(155,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨107, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨108, [(157,158),(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨109, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨110, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨111, [(160,161),(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨112, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨115, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨116, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(174,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(176,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨120, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨121, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨122, [(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨123, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨125, [(192,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨126, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨127, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨128, [(200,208),(208,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨132, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨133, [(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨134, [(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨135, [(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨136, [(218,220),(220,222),(222,224),(234,236),(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264),(264,266)]⟩,
  ⟨137, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨139, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨140, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,262)]⟩,
  ⟨142, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨143, [(186,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,258)]⟩,
  ⟨144, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨145, [(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨146, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨147, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨148, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨149, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,242)]⟩,
  ⟨150, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨151, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨152, [(180,182),(182,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨153, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨154, [(186,188),(188,190),(190,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨187, [(216,218),(218,220),(220,224),(224,228)]⟩,
  ⟨188, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨190, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨191, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨193, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨194, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨195, [(161,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(156,157),(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨197, [(150,151),(151,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨198, [(145,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨199, [(140,141),(141,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨200, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,258)]⟩,
  ⟨201, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨202, [(126,127),(127,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨203, [(121,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨204, [(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨205, [(112,113),(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨206, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨207, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨208, [(100,101),(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨209, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨210, [(93,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨211, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨212, [(86,87),(87,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨213, [(83,84),(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨214, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨215, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨216, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨217, [(74,75),(75,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨218, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨219, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨220, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨221, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨222, [(64,65),(65,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨223, [(63,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨224, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,266)]⟩,
  ⟨225, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨226, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨227, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨228, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨229, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨231, [(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨232, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨233, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨236, [(55,56),(56,57),(57,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨237, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨238, [(56,57),(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202)]⟩,
  ⟨239, [(57,58),(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨240, [(57,58),(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,198),(198,200),(200,202),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨241, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨242, [(59,60),(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨243, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨244, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262),(262,264)]⟩,
  ⟨245, [(63,64),(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,266),(266,268)]⟩,
  ⟨246, [(64,65),(65,66),(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨247, [(66,67),(67,68),(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨248, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨249, [(70,71),(71,72),(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨250, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨251, [(74,75),(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨252, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨253, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨254, [(82,83),(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨255, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 184 168 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨1, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨2, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨3, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨4, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨5, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨6, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨7, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨8, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨9, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨10, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨11, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨12, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨13, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨14, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨15, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨16, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨17, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨18, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨19, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨20, [(188,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨21, [(192,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨22, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨25, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨26, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨28, [(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨29, [(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨31, [(216,224),(224,232)]⟩,
  ⟨32, [(220,224),(224,228)]⟩,
  ⟨33, [(140,144),(144,148),(148,152),(152,156)]⟩,
  ⟨34, [(140,144),(144,148),(148,152),(152,156)]⟩,
  ⟨35, [(144,148),(148,152),(152,156)]⟩,
  ⟨37, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨38, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨39, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨40, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨41, [(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨42, [(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨43, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨44, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨45, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨46, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨47, [(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨48, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨49, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨50, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨51, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨52, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨53, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨54, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨55, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨56, [(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨57, [(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨58, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨59, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨60, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨61, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨63, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨64, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨65, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨66, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨67, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨68, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(184,192),(192,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨70, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨71, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨72, [(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨73, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨74, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨76, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨77, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨78, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨79, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨80, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨81, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨82, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨83, [(220,224),(224,228),(228,232)]⟩,
  ⟨86, [(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨87, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨88, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨89, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨90, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨91, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨92, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨96, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨103, [(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨104, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨105, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨107, [(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨108, [(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨109, [(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨110, [(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(156,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨112, [(156,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨113, [(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨114, [(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨116, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨118, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨120, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(176,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨126, [(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨127, [(192,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨133, [(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264),(264,268)]⟩,
  ⟨134, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨135, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨136, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨137, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨139, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨142, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨143, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨144, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨145, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨146, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨147, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨148, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨149, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨150, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨151, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨152, [(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨153, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨154, [(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨155, [(196,200),(200,204)]⟩,
  ⟨187, [(220,224),(224,228)]⟩,
  ⟨188, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨189, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨190, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨191, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨193, [(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨194, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨197, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨198, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨200, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨201, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨202, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨203, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨204, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨205, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨206, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨207, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨208, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨209, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨210, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨211, [(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨213, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨214, [(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨215, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨216, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨220, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨221, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272)]⟩,
  ⟨224, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨225, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨227, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨228, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨229, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨239, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(216,224),(224,232),(232,236)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨241, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨243, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨245, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨246, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨247, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨248, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨249, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨250, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨251, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(82,84),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 180 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨1, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨2, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨3, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨4, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨5, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨6, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨7, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨8, [(142,144),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨9, [(142,144),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨10, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨11, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨12, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨13, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨14, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨15, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨16, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨17, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨18, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨19, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨20, [(188,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨21, [(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨22, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨25, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨26, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(130,132),(132,134),(134,136),(136,138),(138,140),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨29, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨31, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(216,224),(224,232),(232,236)]⟩,
  ⟨32, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(220,224),(224,228)]⟩,
  ⟨33, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156)]⟩,
  ⟨34, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156)]⟩,
  ⟨35, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160)]⟩,
  ⟨36, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160)]⟩,
  ⟨37, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(144,148),(148,152),(152,156),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨38, [(132,134),(134,136),(136,138),(138,140),(140,142),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨39, [(136,138),(138,140),(140,142),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨40, [(138,140),(140,142),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨41, [(248,252),(252,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨42, [(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨43, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨44, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨45, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨46, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨47, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨48, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨49, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨50, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨51, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨52, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨53, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨54, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨55, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨56, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨57, [(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨58, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨59, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨60, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨61, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨62, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨65, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨66, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨70, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨73, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨74, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨76, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨77, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨78, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272)]⟩,
  ⟨79, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨80, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨81, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨83, [(220,224),(224,228),(228,232)]⟩,
  ⟨87, [(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨88, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨89, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨90, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨91, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨92, [(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨93, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨94, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨107, [(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(152,156),(156,160),(160,192),(192,256),(256,264)]⟩,
  ⟨109, [(156,160),(160,192),(192,256),(256,264)]⟩,
  ⟨110, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨112, [(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(176,192),(192,256),(256,272)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨124, [(184,188),(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨126, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨128, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨133, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨134, [(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨135, [(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨136, [(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨137, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨139, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨142, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨143, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨144, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨145, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨146, [(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨147, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨148, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨149, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨150, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨151, [(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨152, [(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨153, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨154, [(188,192),(192,196),(196,200),(200,208),(208,212),(212,216)]⟩,
  ⟨187, [(220,224),(224,228)]⟩,
  ⟨188, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨190, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨191, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨193, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨194, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨197, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨198, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨200, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨201, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨202, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨203, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨204, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨205, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨206, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨207, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨208, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨211, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨212, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨213, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨214, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨215, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨216, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨219, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨220, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨221, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨223, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨224, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨225, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨227, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨228, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨229, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨230, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨236, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨237, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(216,224),(224,232),(232,236)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(208,212),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨242, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨243, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨244, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨245, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨246, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨247, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨248, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨249, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨250, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨251, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨253, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 180 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨1, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨2, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨3, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨4, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨5, [(148,150),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨6, [(148,150),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨7, [(148,150),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨8, [(146,148),(148,150),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨9, [(146,148),(148,150),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨10, [(148,150),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨11, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨12, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨13, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨14, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨15, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨16, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨17, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨18, [(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨19, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨20, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨21, [(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨22, [(192,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨23, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨25, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨26, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨27, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨28, [(130,132),(132,134),(134,136),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨29, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(208,224),(224,240),(240,244)]⟩,
  ⟨30, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨31, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(216,224),(224,232),(232,236)]⟩,
  ⟨32, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(220,224),(224,228)]⟩,
  ⟨33, [(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156)]⟩,
  ⟨34, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156)]⟩,
  ⟨35, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160)]⟩,
  ⟨36, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160)]⟩,
  ⟨37, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨38, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,156),(156,160),(272,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨39, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,156),(156,160),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨40, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,152),(152,156),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨41, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨42, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨43, [(142,144),(144,146),(146,148),(148,150),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨44, [(148,150),(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨45, [(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨46, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨47, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨48, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨49, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨50, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨51, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨52, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨53, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨57, [(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨58, [(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨59, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨60, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨62, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨63, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨65, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨66, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨68, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(188,192),(192,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨73, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨74, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨75, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨76, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨77, [(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨78, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨79, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨80, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨81, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨82, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨83, [(220,224),(224,228),(228,232)]⟩,
  ⟨88, [(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨89, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨90, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨91, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨92, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨93, [(148,150),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨94, [(146,148),(148,150),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨95, [(146,148),(148,150),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨96, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨97, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨98, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨99, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨101, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(148,150),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨104, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨106, [(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨107, [(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨108, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨110, [(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨119, [(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨120, [(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨126, [(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨128, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨129, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨130, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨131, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨132, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨133, [(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨134, [(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨135, [(244,248),(248,252),(252,256)]⟩,
  ⟨136, [(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨137, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨138, [(204,208),(208,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨139, [(200,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨141, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨142, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨143, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨144, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨145, [(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨146, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨147, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨148, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨149, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨150, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨151, [(180,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨152, [(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨153, [(184,188),(188,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨154, [(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨187, [(220,224),(224,228)]⟩,
  ⟨188, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨190, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨191, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨193, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨194, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨196, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨197, [(148,150),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨198, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨200, [(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨201, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨202, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨203, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨204, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨205, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨206, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨207, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨208, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨209, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨211, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨212, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨213, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨214, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨215, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨216, [(76,78),(78,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨218, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨219, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272)]⟩,
  ⟨223, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨224, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨227, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨229, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨230, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨231, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨232, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨233, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨234, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨235, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨236, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨237, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨238, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨239, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(216,224),(224,232),(232,236)]⟩,
  ⟨240, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(208,212),(212,216),(216,224),(224,240),(240,244)]⟩,
  ⟨241, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨242, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨243, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨244, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨245, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨246, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨247, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨248, [(68,70),(70,72),(72,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨249, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨250, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨251, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨253, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 180 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨2, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨3, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨4, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨5, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨6, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨7, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨8, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨9, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨10, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨11, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨12, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨13, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨14, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨15, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨16, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨17, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨18, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨19, [(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨20, [(192,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨21, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨22, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨24, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨27, [(208,224),(224,240),(240,244)]⟩,
  ⟨28, [(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(130,132),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨30, [(130,132),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(128,130),(220,224),(224,228)]⟩,
  ⟨32, [(128,130)]⟩,
  ⟨35, [(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨36, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨37, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨38, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨39, [(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨40, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨41, [(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨42, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨43, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨44, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨45, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨46, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨47, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨48, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨49, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨50, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨51, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨52, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨53, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨54, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨55, [(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨56, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨57, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨58, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨59, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨60, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨61, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨62, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨63, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨64, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨65, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨66, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨67, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨68, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨69, [(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨70, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨71, [(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨72, [(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨73, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨74, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨75, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨76, [(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨77, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨78, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨79, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨80, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨81, [(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨82, [(216,224),(224,232),(232,236)]⟩,
  ⟨85, [(160,164),(164,168),(168,172),(172,176),(176,180)]⟩,
  ⟨86, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨87, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨88, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨89, [(148,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨90, [(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨91, [(144,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨92, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨93, [(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨94, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨95, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨96, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨97, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨99, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨100, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨101, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨102, [(144,148),(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨103, [(148,152),(152,160),(160,192),(192,256)]⟩,
  ⟨104, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨105, [(148,152),(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨106, [(148,152),(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨107, [(152,160),(160,192),(192,256),(256,264)]⟩,
  ⟨108, [(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨109, [(152,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨110, [(156,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(156,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨112, [(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨113, [(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨117, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨119, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨120, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(180,184),(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨125, [(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨126, [(192,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨128, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨132, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨133, [(220,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨134, [(240,244),(244,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨135, [(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨136, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨137, [(208,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨139, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨141, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨142, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨143, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨144, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨145, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨146, [(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨147, [(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨148, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨149, [(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨150, [(184,188),(188,192),(192,208),(208,224),(224,232)]⟩,
  ⟨151, [(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨152, [(188,192),(192,196),(196,200),(200,208),(208,216),(216,220)]⟩,
  ⟨153, [(200,204),(204,208)]⟩,
  ⟨187, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨188, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨190, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨191, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨192, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨193, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨194, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨196, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨197, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨198, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(140,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨200, [(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨202, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨203, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨204, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨205, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨206, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨207, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨208, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨209, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨210, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨211, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨212, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨213, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨214, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨215, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨216, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨219, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨220, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272)]⟩,
  ⟨223, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨224, [(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨226, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨227, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨229, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨232, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨236, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨237, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(220,224),(224,232),(232,236)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨240, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨241, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨242, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨243, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨244, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨245, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨246, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨247, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨248, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨249, [(76,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨250, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨251, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨255, [(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 188 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨2, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨3, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨4, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨5, [(146,148),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨6, [(144,146),(146,148),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨7, [(144,146),(146,148),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨8, [(142,144),(144,146),(146,148),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨9, [(144,146),(146,148),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨10, [(146,148),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨11, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨12, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨13, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨14, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨15, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨16, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨17, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨19, [(188,192),(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨20, [(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨21, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨22, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨24, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨27, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨28, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨30, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(220,224),(224,228)]⟩,
  ⟨32, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146)]⟩,
  ⟨33, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146)]⟩,
  ⟨34, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146)]⟩,
  ⟨35, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨36, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨37, [(136,138),(138,140),(140,142),(142,144),(144,146),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨38, [(138,140),(140,142),(142,144),(144,146),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨39, [(142,144),(144,146),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨40, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨41, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨42, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨43, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨44, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨45, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨46, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨47, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨48, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨49, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨50, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨51, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨52, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨53, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨55, [(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨56, [(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨57, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨58, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨59, [(184,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨60, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨61, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨63, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨64, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨65, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨66, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨67, [(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨68, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨70, [(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨71, [(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨72, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨73, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨74, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨76, [(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨77, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨78, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨79, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨80, [(208,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨81, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨82, [(216,224),(224,232),(232,236)]⟩,
  ⟨86, [(164,168),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨87, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨88, [(156,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨89, [(152,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨90, [(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨91, [(144,146),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨92, [(142,144),(144,146),(148,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨93, [(142,144),(144,146),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨94, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨95, [(142,144),(144,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨96, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨97, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨98, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨99, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨100, [(144,146),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨101, [(144,146),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨102, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨103, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨104, [(148,152),(152,160),(160,176),(176,192),(192,256)]⟩,
  ⟨105, [(152,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨106, [(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨107, [(152,160),(160,192),(192,256),(256,260)]⟩,
  ⟨108, [(152,156),(156,160),(160,192),(192,256),(256,264)]⟩,
  ⟨109, [(156,160),(160,192),(192,256),(256,264)]⟩,
  ⟨110, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨111, [(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨112, [(160,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨113, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨115, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨116, [(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨119, [(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨120, [(176,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨122, [(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨123, [(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨125, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨126, [(192,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨128, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨132, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨133, [(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨134, [(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨135, [(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨136, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨137, [(208,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨139, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨141, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨142, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨143, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨144, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨145, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨146, [(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨147, [(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨148, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨149, [(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨150, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨151, [(188,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨152, [(192,196),(196,200),(200,208),(208,212),(212,216)]⟩,
  ⟨187, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨188, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨190, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨191, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨192, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨193, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨194, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨196, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨197, [(144,146),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨198, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨200, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨201, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨202, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨203, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨204, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨205, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨206, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨207, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨208, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨209, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨210, [(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨211, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨212, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨213, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨214, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨215, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨216, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨217, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨219, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨220, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨223, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨224, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨226, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨227, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨229, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨236, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(220,224),(224,232),(232,236)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨240, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨241, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨242, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨243, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨244, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨245, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨246, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨247, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨248, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨249, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨250, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨251, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨255, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 188 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨1, [(150,152),(152,154),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨2, [(150,152),(152,154),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨3, [(150,152),(152,154),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨4, [(150,152),(152,154),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨5, [(150,152),(152,154),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨6, [(148,150),(150,152),(152,154),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨7, [(146,148),(148,150),(150,152),(152,154),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨8, [(146,148),(148,150),(150,152),(152,154),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨9, [(148,150),(150,152),(152,154),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨10, [(152,154),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨11, [(164,168),(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨12, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨13, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨14, [(172,176),(176,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨15, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨16, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨17, [(184,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨18, [(184,188),(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨19, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨20, [(188,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨21, [(192,224),(224,256),(256,264)]⟩,
  ⟨22, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨23, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨24, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨25, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨26, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨27, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨28, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(208,224),(224,240),(240,244)]⟩,
  ⟨29, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨30, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(216,224),(224,232),(232,236)]⟩,
  ⟨31, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(220,224),(224,228)]⟩,
  ⟨32, [(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,150),(150,152),(152,154)]⟩,
  ⟨33, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,140),(140,144),(144,148),(148,152),(152,154)]⟩,
  ⟨34, [(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,154)]⟩,
  ⟨35, [(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,144),(144,148),(148,152),(152,154),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨36, [(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,148),(148,152),(152,154),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324)]⟩,
  ⟨37, [(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨38, [(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨39, [(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨40, [(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨41, [(142,144),(144,146),(146,148),(148,150),(150,152),(152,154),(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨42, [(150,152),(152,154),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨43, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨44, [(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨45, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨46, [(220,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨47, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348)]⟩,
  ⟨48, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨49, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨50, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨51, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨52, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨53, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨54, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨55, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨56, [(192,256),(256,288),(288,320),(320,336),(336,344),(344,348)]⟩,
  ⟨57, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨58, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨59, [(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨60, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨61, [(184,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨62, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨64, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨65, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨66, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨67, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(184,188),(188,192),(192,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨70, [(188,192),(192,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨71, [(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨72, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨73, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨74, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨76, [(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨77, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276)]⟩,
  ⟨78, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨79, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨80, [(208,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨81, [(212,216),(216,224),(224,232),(232,240),(240,244),(244,248)]⟩,
  ⟨82, [(216,224),(224,232),(232,236)]⟩,
  ⟨87, [(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨88, [(152,154),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨89, [(150,152),(152,154),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨90, [(150,152),(152,154),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨91, [(148,150),(150,152),(152,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨92, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨93, [(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨94, [(144,146),(146,148),(148,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨95, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨96, [(144,146),(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨97, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨98, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨99, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨100, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨101, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨102, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨103, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨104, [(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨105, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨106, [(152,156),(156,160),(160,176),(176,192),(192,256)]⟩,
  ⟨107, [(152,154),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨108, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨109, [(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨110, [(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨111, [(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨112, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨113, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨114, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨115, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨116, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨120, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨121, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨122, [(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨123, [(184,188),(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨124, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨125, [(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨126, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨127, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨128, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨129, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨130, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨131, [(212,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨132, [(216,224),(224,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨133, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨134, [(244,248),(248,252),(252,256)]⟩,
  ⟨135, [(240,244),(244,248),(248,252)]⟩,
  ⟨136, [(212,216),(216,224),(224,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨137, [(208,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨138, [(200,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,252),(252,256)]⟩,
  ⟨139, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨140, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨141, [(192,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨142, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨143, [(188,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨144, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨145, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨146, [(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨147, [(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨148, [(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨149, [(184,188),(188,192),(192,208),(208,224),(224,232)]⟩,
  ⟨150, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨151, [(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨152, [(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨187, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨188, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨189, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨190, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨191, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨192, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨193, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨194, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨195, [(152,154),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨196, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨197, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨198, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨199, [(132,134),(134,136),(136,140),(140,144),(144,160),(160,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨200, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264)]⟩,
  ⟨201, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨202, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨203, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨204, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨205, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨206, [(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨207, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨208, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨209, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨210, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨211, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨212, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨213, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨214, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨215, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨216, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨217, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280)]⟩,
  ⟨218, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨219, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨220, [(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨221, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨222, [(64,66),(66,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,272)]⟩,
  ⟨223, [(62,64),(64,68),(68,72),(72,80),(80,96),(96,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨224, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268)]⟩,
  ⟨225, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,192),(192,256),(256,264)]⟩,
  ⟨226, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨227, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨228, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨229, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨230, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨231, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨232, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨233, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨234, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨235, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224)]⟩,
  ⟨236, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208)]⟩,
  ⟨237, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(220,224),(224,232),(232,236)]⟩,
  ⟨239, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,248)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨242, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨243, [(62,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨244, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨245, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨246, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨247, [(68,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨248, [(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨249, [(72,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨250, [(76,78),(78,80),(80,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨251, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨252, [(80,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨253, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,176),(176,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨254, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨255, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 188 184 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((176:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((160:ℝ)*(Real.pi/512)) ((176:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : f ≤ ((77824:ℝ)/65536)
    · have hL1 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hf.1,hcut1⟩
      have A : |α-angle 184| ≤ angle 8 := by
        rw [abs_le]
        unfold angle
        constructor <;> linarith only [ha.1,ha.2]
      have B : |β-angle 168| ≤ angle 8 := by
        rw [abs_le]
        unfold angle
        constructor <;> linarith only [hL0.1,hL0.2]
      have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
        constructor <;> norm_num [S] <;> linarith only [hL1.1,hL1.2]
      exact witness_of_grouped_bands 184 168 8 8 73728 77824 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
    · have hR1 : f ∈ Icc ((77824:ℝ)/65536) ((86016:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : f ≤ ((81920:ℝ)/65536)
      · have hL2 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨hR1.1,hcut2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 184 168 8 8 77824 81920 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
      · have hR2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have A : |α-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 168| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 184 168 8 8 81920 86016 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
  · have hR0 : β ∈ Icc ((176:ℝ)*(Real.pi/512)) ((192:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : α ≤ ((184:ℝ)*(Real.pi/512))
    · have hL1 : α ∈ Icc ((176:ℝ)*(Real.pi/512)) ((184:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut1⟩
      by_cases hcut2 : f ≤ ((77824:ℝ)/65536)
      · have hL2 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 180| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have B : |β-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 180 184 4 8 73728 77824 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
      · have hR2 : f ∈ Icc ((77824:ℝ)/65536) ((86016:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((81920:ℝ)/65536)
        · have hL3 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 180| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 180 184 4 8 77824 81920 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
        · have hR3 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 180| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 180 184 4 8 81920 86016 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
    · have hR1 : α ∈ Icc ((184:ℝ)*(Real.pi/512)) ((192:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,ha.2⟩
      by_cases hcut2 : f ≤ ((77824:ℝ)/65536)
      · have hL2 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 188| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have B : |β-angle 184| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 188 184 4 8 73728 77824 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((77824:ℝ)/65536) ((86016:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((81920:ℝ)/65536)
        · have hL3 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 188| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 188 184 4 8 77824 81920 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
        · have hR3 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 188| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have B : |β-angle 184| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 188 184 4 8 81920 86016 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
