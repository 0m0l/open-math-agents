import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
  ⟨0, [(180,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨1, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨2, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨3, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨4, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨5, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨6, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨7, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨8, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨9, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨10, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨11, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨12, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨13, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨14, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨15, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨16, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨17, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(318,320),(320,322),(322,324)]⟩,
  ⟨18, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,266),(266,268),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334)]⟩,
  ⟨19, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,266),(266,268),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨20, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,316),(316,320),(320,324),(324,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨21, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338)]⟩,
  ⟨22, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨23, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨24, [(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨25, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨26, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨27, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,244),(274,276),(276,278),(278,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨28, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,240),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨29, [(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(266,268),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨30, [(212,214),(214,216),(216,224),(224,228),(228,230),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨31, [(254,256),(256,258),(258,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨32, [(246,248),(248,250),(250,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨33, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨34, [(228,230),(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨35, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨36, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨37, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨38, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨39, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨40, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨41, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨43, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨44, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨45, [(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨46, [(184,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨47, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨48, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨49, [(176,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368)]⟩,
  ⟨50, [(174,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368)]⟩,
  ⟨51, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368)]⟩,
  ⟨52, [(168,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364)]⟩,
  ⟨53, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨54, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨55, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360)]⟩,
  ⟨56, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨57, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356)]⟩,
  ⟨58, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨59, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨60, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨62, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨63, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨64, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨65, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨66, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨67, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨68, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,322)]⟩,
  ⟨69, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨70, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨71, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨72, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨73, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨74, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨76, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨77, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨78, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨79, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨81, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨90, [(186,188)]⟩,
  ⟨91, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨92, [(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨93, [(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨94, [(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨135, [(228,230)]⟩,
  ⟨136, [(220,224),(224,232),(232,236)]⟩,
  ⟨137, [(210,212),(212,214),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨138, [(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨139, [(204,206),(206,208),(208,216),(216,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨140, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨141, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨142, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨143, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨144, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,266)]⟩,
  ⟨145, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨146, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨147, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨148, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,278)]⟩,
  ⟨149, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨150, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨151, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨152, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨153, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨154, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨155, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨156, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨157, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨158, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,300)]⟩,
  ⟨159, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨160, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨161, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨162, [(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨163, [(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨164, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨165, [(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨166, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨167, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨168, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨169, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨170, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨171, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨172, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨173, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨174, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨175, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨176, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨177, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨178, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨179, [(234,236),(236,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨180, [(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨181, [(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨182, [(250,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨183, [(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨184, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨185, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨186, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨187, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨188, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨189, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨190, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨191, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨192, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨193, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨194, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨195, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨196, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,270)]⟩,
  ⟨197, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨198, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨199, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨200, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨201, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨202, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨203, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨204, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288)]⟩,
  ⟨205, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284),(284,286),(286,288)]⟩,
  ⟨206, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨207, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨208, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨209, [(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨210, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨211, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨212, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨213, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨214, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨215, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨216, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨217, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨218, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨220, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨221, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨222, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨223, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨224, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨225, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨226, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨227, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨228, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨229, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234),(234,236)]⟩,
  ⟨231, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨232, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,228)]⟩,
  ⟨233, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨234, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,214),(214,216)]⟩,
  ⟨235, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨236, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨237, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(192,194),(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨238, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨239, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨240, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨241, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,170),(170,172),(172,174),(174,176),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨242, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(170,172),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨243, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨245, [(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨247, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨248, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨249, [(188,190),(190,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨250, [(188,192),(192,256),(256,258),(258,260)]⟩,
  ⟨251, [(186,188),(188,192),(192,256),(256,260)]⟩,
  ⟨252, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨253, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨254, [(182,184),(184,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨255, [(182,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 196 328 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨1, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨2, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨3, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨4, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨5, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨6, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨7, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨8, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨9, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨10, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨11, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨12, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨13, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨14, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨15, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨16, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨17, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨18, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,266),(266,268),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨19, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,266),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340)]⟩,
  ⟨20, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346)]⟩,
  ⟨21, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨22, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨23, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨24, [(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358)]⟩,
  ⟨25, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨26, [(186,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,364)]⟩,
  ⟨27, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,244),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨28, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,240),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368)]⟩,
  ⟨29, [(202,204),(204,206),(206,208),(208,216),(216,224),(224,232),(232,236),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨30, [(212,214),(214,216),(216,224),(224,228),(228,230),(230,232),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨31, [(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨32, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨33, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨34, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨35, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨36, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨37, [(216,224),(224,240),(240,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨38, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨39, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨40, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨41, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨42, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨43, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨44, [(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨45, [(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨46, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨47, [(182,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,374),(374,376)]⟩,
  ⟨48, [(180,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,374),(374,376)]⟩,
  ⟨49, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,374)]⟩,
  ⟨50, [(174,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨51, [(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,370),(370,372)]⟩,
  ⟨52, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨53, [(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368)]⟩,
  ⟨54, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,366)]⟩,
  ⟨55, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨56, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,362)]⟩,
  ⟨57, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨58, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358)]⟩,
  ⟨59, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354)]⟩,
  ⟨60, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨61, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨63, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨64, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨65, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334),(334,336)]⟩,
  ⟨66, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨67, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326),(326,328)]⟩,
  ⟨68, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322),(322,324)]⟩,
  ⟨69, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨70, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨71, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨72, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨73, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨74, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨75, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨76, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨77, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨78, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨79, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨81, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨135, [(228,230)]⟩,
  ⟨136, [(220,224),(224,232),(232,236),(236,238)]⟩,
  ⟨137, [(212,214),(214,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨138, [(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨139, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,250)]⟩,
  ⟨140, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨141, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨142, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨143, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨144, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,266)]⟩,
  ⟨145, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨146, [(196,198),(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨147, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨148, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276)]⟩,
  ⟨149, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨150, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨151, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨152, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨153, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨154, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨155, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨156, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨157, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨158, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨159, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨160, [(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨161, [(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨162, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨163, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨164, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨165, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨166, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨167, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨168, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨169, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨170, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨171, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨172, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨173, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨174, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨175, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨176, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨177, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨178, [(234,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨179, [(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨180, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨181, [(246,248),(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨182, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨183, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨184, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨185, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨186, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨187, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨188, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨189, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨190, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨191, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨192, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨193, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨194, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨195, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨196, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨197, [(132,134),(134,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨198, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨199, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨200, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨201, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨202, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨203, [(108,110),(110,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨204, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨205, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨206, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨207, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨208, [(91,92),(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨209, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨210, [(85,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨211, [(83,84),(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨212, [(81,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨213, [(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨214, [(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨215, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨216, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨217, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨218, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨219, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨220, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨221, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨222, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨223, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨224, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨225, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨226, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨227, [(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨228, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨229, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨230, [(67,68),(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨231, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨232, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨233, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨234, [(71,72),(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨235, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨236, [(73,74),(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198)]⟩,
  ⟨237, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨238, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨239, [(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨240, [(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨241, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨242, [(85,86),(86,87),(87,88),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨243, [(88,89),(89,90),(90,91),(91,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(91,92),(92,93),(93,94),(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(160,162),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨245, [(94,95),(95,96),(96,97),(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨247, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨248, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨249, [(188,190),(190,192),(192,256),(256,258)]⟩,
  ⟨250, [(186,188),(188,192),(192,256),(256,260)]⟩,
  ⟨251, [(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨252, [(184,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨253, [(182,184),(184,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨254, [(182,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨255, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 196 328 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨1, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨2, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨3, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨4, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨5, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨6, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨7, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨8, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨9, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨10, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨11, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨12, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨13, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨14, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,276),(276,278),(278,280)]⟩,
  ⟨15, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨17, [(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(300,302)]⟩,
  ⟨18, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(296,298),(298,300)]⟩,
  ⟨19, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(290,292),(292,294),(294,296),(296,298),(298,300),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨20, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨21, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨22, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨23, [(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨24, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨25, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨26, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨27, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨28, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,240),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨29, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨30, [(212,214),(214,216),(216,224),(224,228),(228,230),(230,232),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨31, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨32, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨33, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨34, [(228,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨35, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨36, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨37, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨38, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨39, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨40, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨41, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨43, [(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨44, [(188,190),(190,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨45, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨46, [(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨47, [(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨48, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨49, [(174,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨50, [(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368)]⟩,
  ⟨51, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368)]⟩,
  ⟨52, [(168,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368)]⟩,
  ⟨53, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364)]⟩,
  ⟨54, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨55, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360)]⟩,
  ⟨56, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨57, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356)]⟩,
  ⟨58, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨59, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨60, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344)]⟩,
  ⟨62, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨63, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨64, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨65, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨67, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨68, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨69, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨70, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨71, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,304)]⟩,
  ⟨72, [(182,184),(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨73, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨74, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨75, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨76, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨77, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨78, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨79, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨81, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨135, [(222,224),(224,228),(228,232)]⟩,
  ⟨136, [(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨137, [(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨138, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨139, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨140, [(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨141, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨142, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨143, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,266)]⟩,
  ⟨144, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨145, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨146, [(188,190),(190,192),(192,208),(208,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨147, [(188,192),(192,224),(224,256),(256,272),(272,276),(276,278)]⟩,
  ⟨148, [(188,192),(192,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨149, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨150, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨151, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨152, [(188,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨153, [(188,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨154, [(188,192),(192,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨155, [(188,192),(192,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨156, [(190,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨157, [(190,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨158, [(190,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨159, [(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨160, [(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨161, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨162, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨163, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨164, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨165, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨166, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨167, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨168, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨169, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨170, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨171, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨172, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨173, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨174, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨175, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨176, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨177, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨178, [(228,230),(230,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨179, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨180, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨181, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨182, [(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨183, [(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨184, [(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨185, [(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨186, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨187, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨188, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨189, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨190, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨191, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨192, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨193, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨194, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨195, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨196, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨197, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨198, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨199, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨200, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨201, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨202, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨203, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨204, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨205, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨206, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨207, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨208, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨209, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨210, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨211, [(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨212, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨213, [(84,86),(86,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨214, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨215, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨216, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨217, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨218, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨219, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨220, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨221, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨222, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨223, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨224, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨225, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨226, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨227, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨228, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨229, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨230, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨231, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨232, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨233, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨234, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨235, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨236, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨237, [(84,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨238, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(184,186),(214,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨239, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨240, [(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨241, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(206,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨243, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨244, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(154,156),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨245, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨246, [(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨247, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨248, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨249, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨250, [(188,190),(190,192),(192,256),(256,260)]⟩,
  ⟨251, [(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨252, [(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨253, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨254, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨255, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 196 344 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨1, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨2, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨3, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨4, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨5, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨6, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨7, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨8, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨9, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨10, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨11, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨12, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨13, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨14, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨15, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(316,318),(318,320)]⟩,
  ⟨17, [(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨18, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨19, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨20, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,266),(266,268),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340)]⟩,
  ⟨21, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨22, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,256),(256,260),(260,262),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨23, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨24, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨25, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨26, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨27, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(274,276),(276,278),(278,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨28, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,240),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨29, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(266,268),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368)]⟩,
  ⟨30, [(212,214),(214,216),(216,224),(224,228),(228,230),(230,232),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨31, [(254,256),(256,258),(258,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨32, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨33, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372)]⟩,
  ⟨34, [(228,230),(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨35, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨36, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨37, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨38, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨39, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨40, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨41, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨42, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨43, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨44, [(190,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨45, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨46, [(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨47, [(182,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨48, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨49, [(176,180),(180,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨50, [(174,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨51, [(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368)]⟩,
  ⟨52, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368)]⟩,
  ⟨53, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368)]⟩,
  ⟨54, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364)]⟩,
  ⟨55, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364)]⟩,
  ⟨56, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360)]⟩,
  ⟨57, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨58, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356)]⟩,
  ⟨59, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨60, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨61, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨62, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨63, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨64, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨65, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨66, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨67, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨68, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨69, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨70, [(176,178),(178,180),(180,182),(182,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨71, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨72, [(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨73, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨74, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨75, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨76, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨77, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨78, [(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨79, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨80, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨81, [(214,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,242)]⟩,
  ⟨135, [(222,224),(224,228),(228,232)]⟩,
  ⟨136, [(206,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨137, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨138, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨139, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨140, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨141, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨142, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨143, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,266)]⟩,
  ⟨144, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨145, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨146, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨147, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,278)]⟩,
  ⟨148, [(190,192),(192,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨149, [(190,192),(192,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨150, [(190,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨151, [(190,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨152, [(190,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨153, [(190,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨154, [(190,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨155, [(192,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨156, [(192,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨157, [(192,224),(224,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨158, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨159, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨160, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨161, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨162, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨163, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,310),(310,312)]⟩,
  ⟨164, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨165, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨166, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨167, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨168, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨169, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,318)]⟩,
  ⟨170, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,318)]⟩,
  ⟨171, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,318)]⟩,
  ⟨172, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨173, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨174, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨175, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨176, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨177, [(230,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨178, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨179, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨180, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨181, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨182, [(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨183, [(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨184, [(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨185, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨186, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,234),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨187, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨188, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨189, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨190, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨191, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨192, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨193, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨194, [(148,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨195, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨196, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨197, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268),(268,270)]⟩,
  ⟨198, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨199, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨200, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨201, [(116,118),(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨202, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨203, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨204, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨205, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨206, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨207, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨208, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨209, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨210, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨211, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨212, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨213, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨214, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨215, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨216, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨217, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨218, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨220, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨221, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨222, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨223, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨224, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨225, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨226, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨227, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨228, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨229, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨231, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨232, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨233, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨234, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨235, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨236, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨237, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(218,220),(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨238, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(214,216),(216,224),(224,232),(232,236)]⟩,
  ⟨239, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,176),(176,178),(178,180),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨240, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,170),(170,172),(172,174),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨241, [(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(168,170),(206,208),(208,224),(224,240),(240,244)]⟩,
  ⟨242, [(94,96),(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨243, [(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨244, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨245, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨246, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨247, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨248, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨249, [(190,192),(192,256),(256,258),(258,260)]⟩,
  ⟨250, [(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨251, [(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨252, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨253, [(184,188),(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨254, [(182,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨255, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 196 344 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨1, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨2, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨3, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨4, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨5, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨6, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨7, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨8, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨9, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨10, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨11, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨12, [(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨13, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨14, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨15, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨16, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨17, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨18, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,266),(266,268),(268,270),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨19, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨20, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350)]⟩,
  ⟨21, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨22, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352)]⟩,
  ⟨23, [(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨24, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨25, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨26, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨27, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,240),(240,242),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨28, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(266,268),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨29, [(210,212),(212,216),(216,224),(224,232),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368)]⟩,
  ⟨30, [(254,256),(256,258),(258,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨31, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨32, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨33, [(228,230),(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨34, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨35, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨36, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨37, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨38, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨39, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨40, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨41, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨42, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨43, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨44, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨45, [(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨46, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨47, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨48, [(176,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨49, [(174,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368)]⟩,
  ⟨50, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368)]⟩,
  ⟨51, [(168,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368)]⟩,
  ⟨52, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨53, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨54, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360)]⟩,
  ⟨55, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨56, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356)]⟩,
  ⟨57, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356)]⟩,
  ⟨58, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨59, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350),(350,352)]⟩,
  ⟨60, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342)]⟩,
  ⟨63, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,338)]⟩,
  ⟨64, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,334)]⟩,
  ⟨65, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨66, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨67, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨68, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨69, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨70, [(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨71, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨72, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨73, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨74, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨75, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨76, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨77, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268)]⟩,
  ⟨78, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨79, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,254)]⟩,
  ⟨80, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨81, [(222,224),(224,226),(226,228)]⟩,
  ⟨135, [(218,220),(220,224),(224,232),(232,234),(234,236)]⟩,
  ⟨136, [(206,208),(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨137, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨138, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨139, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨140, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨141, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨142, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨143, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨144, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨145, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨146, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨147, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276)]⟩,
  ⟨148, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,278)]⟩,
  ⟨149, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨150, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨151, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨152, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨153, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290),(290,292)]⟩,
  ⟨154, [(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨155, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨156, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨157, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨158, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨159, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨160, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨161, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨162, [(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨163, [(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨164, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨165, [(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨166, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨167, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨168, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨169, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨170, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨171, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨172, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨173, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨174, [(222,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨175, [(224,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨176, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨177, [(228,230),(230,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨178, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨179, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨180, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,318),(318,320)]⟩,
  ⟨181, [(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨182, [(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨183, [(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨184, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨185, [(208,210),(210,212),(212,216),(216,224),(224,232),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨186, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨187, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨188, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨189, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨190, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨191, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨192, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨193, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨194, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨195, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨196, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨197, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨198, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨199, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨200, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨201, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨202, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨203, [(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨204, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨205, [(100,102),(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286)]⟩,
  ⟨206, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨207, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,286)]⟩,
  ⟨208, [(92,94),(94,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨209, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,282),(282,284)]⟩,
  ⟨210, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨211, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨212, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨213, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,274),(274,276)]⟩,
  ⟨214, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨215, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨216, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨217, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨218, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨220, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨221, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨222, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨223, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨224, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨225, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨226, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨227, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨228, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨229, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨230, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨231, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨232, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨233, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨234, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,204),(204,206),(206,208)]⟩,
  ⟨235, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨236, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,190),(190,192),(220,224),(224,228),(228,230)]⟩,
  ⟨237, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨238, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨239, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨240, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨241, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨242, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨243, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,154),(154,156),(156,158),(158,160),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,146),(146,148),(148,150),(150,152),(152,154),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨245, [(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨247, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨248, [(190,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨249, [(188,190),(190,192),(192,256),(256,258),(258,260)]⟩,
  ⟨250, [(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨251, [(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨252, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264)]⟩,
  ⟨253, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,266)]⟩,
  ⟨254, [(182,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨255, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 204 328 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨1, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨2, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨3, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨4, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨5, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨6, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨7, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨8, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨9, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨10, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨11, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨12, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨13, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨14, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨15, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨16, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨17, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338)]⟩,
  ⟨18, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,266),(266,268),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,318),(318,320),(320,322),(322,324),(324,326),(326,328),(328,330),(330,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344)]⟩,
  ⟨19, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,260),(260,264),(264,266),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338),(338,340),(340,342),(342,344),(344,346),(346,348)]⟩,
  ⟨20, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,342),(342,344),(344,346),(346,348),(348,350),(350,352)]⟩,
  ⟨21, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348),(348,350),(350,352),(352,354),(354,356)]⟩,
  ⟨22, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354),(354,356),(356,358)]⟩,
  ⟨23, [(178,180),(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352),(352,354),(354,356),(356,358),(358,360)]⟩,
  ⟨24, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362),(362,364)]⟩,
  ⟨25, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366)]⟩,
  ⟨26, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,362),(362,364),(364,366),(366,368)]⟩,
  ⟨27, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,242),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨28, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨29, [(210,212),(212,216),(216,224),(224,232),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨30, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨31, [(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨32, [(238,240),(240,242),(242,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨33, [(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨34, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨35, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨36, [(216,224),(224,240),(240,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨37, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨38, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨39, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨40, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨41, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨42, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨43, [(190,192),(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨44, [(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨45, [(184,186),(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨46, [(182,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,376),(376,378)]⟩,
  ⟨47, [(180,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,374),(374,376)]⟩,
  ⟨48, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,374),(374,376)]⟩,
  ⟨49, [(174,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,374)]⟩,
  ⟨50, [(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨51, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,370),(370,372)]⟩,
  ⟨52, [(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368),(368,370)]⟩,
  ⟨53, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,366),(366,368)]⟩,
  ⟨54, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,366)]⟩,
  ⟨55, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,362),(362,364)]⟩,
  ⟨56, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨57, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,358)]⟩,
  ⟨58, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,354),(354,356)]⟩,
  ⟨59, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨60, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,350)]⟩,
  ⟨61, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344),(344,346)]⟩,
  ⟨62, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,342),(342,344)]⟩,
  ⟨63, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336),(336,340)]⟩,
  ⟨64, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨65, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨66, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨67, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨68, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318),(318,320)]⟩,
  ⟨69, [(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314)]⟩,
  ⟨70, [(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨71, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,306)]⟩,
  ⟨72, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨73, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨74, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨75, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨76, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨77, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270)]⟩,
  ⟨78, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨79, [(208,210),(210,212),(212,216),(216,224),(224,240),(240,244),(244,248),(248,252),(252,254)]⟩,
  ⟨80, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨81, [(222,224),(224,226),(226,228)]⟩,
  ⟨135, [(218,220),(220,224),(224,232),(232,236)]⟩,
  ⟨136, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨137, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨138, [(202,204),(204,206),(206,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨139, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨140, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨141, [(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨142, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨143, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨144, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨145, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨146, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨147, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨148, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,278)]⟩,
  ⟨149, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨150, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨151, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨152, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨153, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨154, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨155, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,294),(294,296)]⟩,
  ⟨156, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨157, [(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,298),(298,300)]⟩,
  ⟨158, [(198,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302)]⟩,
  ⟨159, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨160, [(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨161, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨162, [(202,204),(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨163, [(204,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308)]⟩,
  ⟨164, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨165, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨166, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨167, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨168, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨169, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨170, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨171, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨172, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨173, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨174, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨175, [(226,228),(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨176, [(230,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318)]⟩,
  ⟨177, [(232,234),(234,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨178, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨179, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318),(318,320)]⟩,
  ⟨180, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨181, [(252,254),(254,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316),(316,318)]⟩,
  ⟨182, [(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨183, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨184, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨185, [(208,210),(210,212),(212,216),(216,224),(224,232),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨186, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨187, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨188, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨189, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨190, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨191, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨192, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨193, [(148,150),(150,152),(152,160),(160,176),(176,192),(192,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨194, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨195, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨196, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,266),(266,268),(268,270)]⟩,
  ⟨197, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨198, [(124,126),(126,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨199, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨200, [(116,118),(118,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨201, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨202, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨203, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨204, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨205, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨206, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨207, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨208, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨209, [(86,87),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨210, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨211, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨212, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,276)]⟩,
  ⟨213, [(78,79),(79,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨214, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨215, [(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨216, [(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨217, [(72,73),(73,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨218, [(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨219, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨220, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨221, [(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨222, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨223, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨224, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨225, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨226, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨227, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨228, [(68,69),(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨229, [(69,70),(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨230, [(69,70),(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨231, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨232, [(71,72),(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨233, [(72,73),(73,74),(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,204),(204,208),(208,212),(212,214)]⟩,
  ⟨234, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204),(204,206)]⟩,
  ⟨235, [(75,76),(76,77),(77,78),(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,196),(196,198)]⟩,
  ⟨236, [(77,78),(78,79),(79,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,180),(180,184),(184,188),(188,190),(190,192),(220,224),(224,228),(228,230)]⟩,
  ⟨237, [(78,79),(79,80),(80,81),(81,82),(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,182),(182,184),(184,186),(216,224),(224,232),(232,236)]⟩,
  ⟨238, [(80,81),(81,82),(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,178),(178,180),(180,182),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨239, [(83,84),(84,85),(85,86),(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨240, [(85,86),(86,87),(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(206,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨241, [(90,92),(92,94),(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨242, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨243, [(98,100),(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨244, [(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨247, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨248, [(188,190),(190,192),(192,256),(256,258)]⟩,
  ⟨249, [(186,188),(188,192),(192,256),(256,260)]⟩,
  ⟨250, [(186,188),(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨251, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨252, [(182,184),(184,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨253, [(182,184),(184,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨254, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨255, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 204 328 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨1, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨2, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨3, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨4, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨5, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨6, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨7, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨8, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨9, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨10, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨11, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨12, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨13, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨14, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280)]⟩,
  ⟨17, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(278,280),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332)]⟩,
  ⟨18, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(284,286),(286,288),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨19, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,276),(280,282),(282,284),(284,286),(286,288),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨20, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,272),(278,280),(280,282),(282,284),(284,286),(286,288),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨21, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266),(266,268),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨22, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,262),(262,264),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨23, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨24, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨25, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨26, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨27, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨28, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(264,266),(266,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨29, [(210,212),(212,216),(216,224),(224,232),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨30, [(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨31, [(246,248),(248,250),(250,252),(252,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨32, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨33, [(228,232),(232,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨34, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨35, [(216,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨36, [(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨37, [(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨38, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨39, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨40, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨41, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨42, [(192,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨43, [(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨44, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨45, [(182,184),(184,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨46, [(180,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨47, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨48, [(174,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨49, [(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨50, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368)]⟩,
  ⟨51, [(168,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368)]⟩,
  ⟨52, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364)]⟩,
  ⟨53, [(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,364)]⟩,
  ⟨54, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360)]⟩,
  ⟨55, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨56, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356)]⟩,
  ⟨57, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352),(352,356)]⟩,
  ⟨58, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨59, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨60, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340),(340,344)]⟩,
  ⟨62, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨63, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨64, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨66, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨68, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨70, [(178,180),(180,182),(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304)]⟩,
  ⟨71, [(184,186),(186,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨72, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨73, [(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨74, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨75, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨76, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨77, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨78, [(206,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262)]⟩,
  ⟨79, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,250),(250,252),(252,254)]⟩,
  ⟨80, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨81, [(222,224),(224,226),(226,228)]⟩,
  ⟨134, [(206,208),(224,228),(228,230)]⟩,
  ⟨135, [(200,202),(202,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨136, [(198,200),(200,202),(202,204),(204,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨137, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨138, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨139, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨140, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨141, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨142, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨143, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨144, [(188,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨145, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨146, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨147, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨148, [(186,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨149, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨150, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨151, [(186,188),(188,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨152, [(186,188),(188,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨153, [(188,192),(192,256),(256,272),(272,288),(288,292)]⟩,
  ⟨154, [(188,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨155, [(188,192),(192,256),(256,288),(288,296)]⟩,
  ⟨156, [(190,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨157, [(190,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨158, [(190,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨159, [(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨160, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨161, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨162, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308)]⟩,
  ⟨163, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨164, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨165, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨166, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,312)]⟩,
  ⟨167, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨168, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨169, [(208,224),(224,256),(256,272),(272,288),(288,304),(304,312),(312,316)]⟩,
  ⟨170, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨171, [(212,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨172, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨173, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨174, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨175, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨176, [(224,228),(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨177, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨178, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨179, [(236,238),(238,240),(240,244),(244,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨180, [(242,244),(244,246),(246,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨181, [(248,250),(250,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨182, [(256,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨183, [(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨184, [(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨185, [(208,210),(210,212),(212,216),(216,224),(224,232),(282,284),(284,286)]⟩,
  ⟨186, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨187, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨188, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨189, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨190, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨191, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨192, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨193, [(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨194, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨195, [(140,142),(142,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨196, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨197, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨198, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨199, [(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨200, [(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨201, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨202, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨203, [(108,110),(110,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨204, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨205, [(102,104),(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨206, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282)]⟩,
  ⟨207, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨208, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨209, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨210, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨211, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨212, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨213, [(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨215, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨216, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266)]⟩,
  ⟨217, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨218, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨219, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨220, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258)]⟩,
  ⟨221, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨222, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨224, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨225, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨226, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,242)]⟩,
  ⟨227, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨228, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨229, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,232)]⟩,
  ⟨230, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨231, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨232, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216),(216,218)]⟩,
  ⟨233, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210),(210,212)]⟩,
  ⟨234, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨235, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196),(196,198)]⟩,
  ⟨236, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(220,224),(224,228),(228,230)]⟩,
  ⟨237, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨238, [(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨239, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(172,174),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨240, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,164),(164,166),(166,168),(206,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨241, [(100,102),(102,104),(104,106),(106,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(162,164),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨242, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(156,158),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨243, [(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(150,152),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨244, [(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨245, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨247, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨248, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,258)]⟩,
  ⟨249, [(188,190),(190,192),(192,256),(256,260)]⟩,
  ⟨250, [(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨251, [(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨252, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨253, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨254, [(182,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨255, [(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨81920,86016⟩ (sq ⟨81920,86016⟩) (cube ⟨81920,86016⟩) 204 344 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨1, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨2, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨3, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨4, [(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨5, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨6, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨7, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨8, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨9, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨10, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284)]⟩,
  ⟨11, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282),(282,284)]⟩,
  ⟨12, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨13, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,282)]⟩,
  ⟨14, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316)]⟩,
  ⟨17, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312),(312,314),(314,316),(316,320),(320,324),(324,328)]⟩,
  ⟨18, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨19, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨20, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,268),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348)]⟩,
  ⟨21, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,266),(282,284),(284,286),(286,288),(288,290),(290,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,316),(316,320),(320,324),(324,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨22, [(174,176),(176,180),(180,184),(184,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,262),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨23, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(278,280),(280,282),(282,284),(284,286),(286,288),(288,292),(292,296),(296,300),(300,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352),(352,356)]⟩,
  ⟨24, [(180,182),(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨25, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248),(248,250),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360),(360,364)]⟩,
  ⟨26, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244),(244,246),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨27, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,242),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,368)]⟩,
  ⟨28, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238),(266,268),(268,270),(270,272),(272,276),(276,280),(280,288),(288,296),(296,304),(304,312),(312,320),(320,328),(328,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨29, [(210,212),(212,216),(216,224),(224,232),(260,262),(262,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨30, [(254,256),(256,258),(258,260),(260,264),(264,272),(272,280),(280,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨31, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨32, [(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨33, [(228,230),(230,232),(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨34, [(222,224),(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨35, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨36, [(214,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨37, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨38, [(206,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨39, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨40, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨41, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨42, [(192,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨43, [(190,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨44, [(186,188),(188,192),(192,256),(256,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨45, [(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨46, [(182,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨47, [(178,180),(180,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨48, [(176,180),(180,184),(184,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨49, [(174,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨50, [(170,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368),(368,372)]⟩,
  ⟨51, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,368)]⟩,
  ⟨52, [(166,168),(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364),(364,368)]⟩,
  ⟨53, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364)]⟩,
  ⟨54, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,352),(352,360),(360,364)]⟩,
  ⟨55, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,360)]⟩,
  ⟨56, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356),(356,360)]⟩,
  ⟨57, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,352),(352,356)]⟩,
  ⟨58, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,352)]⟩,
  ⟨59, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348),(348,352)]⟩,
  ⟨60, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,320),(320,336),(336,344),(344,348)]⟩,
  ⟨61, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,344)]⟩,
  ⟨62, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,336),(336,340)]⟩,
  ⟨63, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨64, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨65, [(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨66, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨67, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨68, [(172,174),(174,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨69, [(178,180),(180,182),(182,184),(184,192),(192,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨70, [(182,184),(184,188),(188,192),(192,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨71, [(186,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨72, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,292),(292,296),(296,298)]⟩,
  ⟨73, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨74, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨75, [(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,280),(280,282)]⟩,
  ⟨76, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨77, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,256),(256,264),(264,268),(268,270)]⟩,
  ⟨78, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨79, [(210,212),(212,216),(216,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,254)]⟩,
  ⟨80, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨81, [(222,224),(224,226),(226,228)]⟩,
  ⟨134, [(224,226),(226,228),(228,230)]⟩,
  ⟨135, [(202,204),(204,206),(206,208),(208,210),(210,212),(212,214),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨136, [(198,200),(200,202),(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨137, [(196,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨138, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨139, [(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨140, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨141, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,262)]⟩,
  ⟨142, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨143, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨144, [(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270)]⟩,
  ⟨145, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274)]⟩,
  ⟨146, [(188,190),(190,192),(192,224),(224,256),(256,272),(272,276)]⟩,
  ⟨147, [(188,190),(190,192),(192,224),(224,256),(256,272),(272,276),(276,278),(278,280)]⟩,
  ⟨148, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,282)]⟩,
  ⟨149, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨150, [(188,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,286),(286,288)]⟩,
  ⟨151, [(188,190),(190,192),(192,256),(256,272),(272,280),(280,288),(288,290)]⟩,
  ⟨152, [(190,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨153, [(190,192),(192,256),(256,272),(272,288),(288,292),(292,294)]⟩,
  ⟨154, [(190,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨155, [(190,192),(192,256),(256,272),(272,288),(288,296),(296,298)]⟩,
  ⟨156, [(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨157, [(192,224),(224,256),(256,288),(288,296),(296,300),(300,302)]⟩,
  ⟨158, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨159, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨160, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,306),(306,308)]⟩,
  ⟨161, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨162, [(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310)]⟩,
  ⟨163, [(200,208),(208,224),(224,256),(256,288),(288,296),(296,304),(304,308),(308,310),(310,312)]⟩,
  ⟨164, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨165, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨166, [(206,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,308),(308,312),(312,314)]⟩,
  ⟨167, [(208,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316)]⟩,
  ⟨168, [(210,212),(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,314)]⟩,
  ⟨169, [(212,216),(216,224),(224,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨170, [(214,216),(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨171, [(216,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨172, [(218,220),(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨173, [(220,224),(224,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨174, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨175, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨176, [(228,232),(232,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨177, [(232,236),(236,240),(240,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨178, [(236,238),(238,240),(240,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨179, [(240,242),(242,244),(244,248),(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312),(312,316)]⟩,
  ⟨180, [(246,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314)]⟩,
  ⟨181, [(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312),(312,314)]⟩,
  ⟨182, [(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨183, [(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,306),(306,308),(308,310),(310,312),(312,314)]⟩,
  ⟨184, [(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨185, [(208,210),(210,212),(212,216),(216,224),(224,232),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨186, [(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨187, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242)]⟩,
  ⟨188, [(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨189, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨190, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨191, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨192, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨193, [(148,150),(150,152),(152,156),(156,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨194, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264)]⟩,
  ⟨195, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨196, [(134,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨197, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨198, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨199, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨200, [(118,120),(120,124),(124,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨201, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨202, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276),(276,278)]⟩,
  ⟨203, [(106,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨204, [(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨205, [(100,102),(102,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨206, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨207, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨208, [(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨209, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨210, [(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨211, [(84,86),(86,88),(88,92),(92,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨212, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨213, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨214, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨215, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨216, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨217, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨218, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨219, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,258),(258,260)]⟩,
  ⟨220, [(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨221, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨222, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨223, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨224, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨225, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨226, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨227, [(72,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨228, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,232),(232,234)]⟩,
  ⟨229, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨230, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨231, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨232, [(78,80),(80,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨233, [(78,80),(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨234, [(80,82),(82,84),(84,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,176),(176,184),(184,192),(192,196),(196,200),(200,202),(202,204)]⟩,
  ⟨235, [(82,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,120),(120,128),(128,144),(144,160),(160,168),(168,176),(176,184),(184,188),(188,192),(192,194),(194,196)]⟩,
  ⟨236, [(84,86),(86,88),(88,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,176),(176,180),(180,184),(184,186),(186,188),(188,190),(220,224),(224,228),(228,230)]⟩,
  ⟨237, [(86,88),(88,90),(90,92),(92,96),(96,100),(100,104),(104,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,168),(168,172),(172,176),(176,180),(180,182),(182,184),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨238, [(88,90),(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,160),(160,164),(164,168),(168,172),(172,174),(174,176),(176,178),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨239, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,136),(136,144),(144,152),(152,156),(156,160),(160,164),(164,168),(168,170),(170,172),(208,210),(210,212),(212,216),(216,224),(224,232),(232,240),(240,242)]⟩,
  ⟨240, [(94,96),(96,98),(98,100),(100,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,148),(148,152),(152,156),(156,160),(160,162),(162,164),(164,166),(166,168),(206,208),(208,224),(224,240),(240,244)]⟩,
  ⟨241, [(96,98),(98,100),(100,102),(102,104),(104,108),(108,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,152),(152,156),(156,158),(158,160),(160,162),(204,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨242, [(100,102),(102,104),(104,106),(106,108),(108,110),(110,112),(112,116),(116,120),(120,124),(124,128),(128,132),(132,136),(136,140),(140,144),(144,148),(148,150),(150,152),(152,154),(154,156),(202,204),(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨243, [(104,106),(106,108),(108,110),(110,112),(112,114),(114,116),(116,118),(118,120),(120,124),(124,128),(128,132),(132,136),(136,138),(138,140),(140,142),(142,144),(144,146),(146,148),(148,150),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨244, [(110,112),(112,114),(114,116),(116,118),(118,120),(120,122),(122,124),(124,126),(126,128),(128,130),(130,132),(132,134),(134,136),(136,138),(138,140),(140,142),(142,144),(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨245, [(122,124),(124,126),(126,128),(128,130),(130,132),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨247, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨248, [(190,192),(192,256),(256,258),(258,260)]⟩,
  ⟨249, [(188,192),(192,256),(256,260),(260,262)]⟩,
  ⟨250, [(186,188),(188,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨251, [(184,186),(186,188),(188,192),(192,256),(256,260),(260,264),(264,266)]⟩,
  ⟨252, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨253, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨254, [(180,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨255, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨86016,90112⟩ (sq ⟨86016,90112⟩) (cube ⟨86016,90112⟩) 204 344 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro α ha β hb f hf
  by_cases hcut0 : α ≤ ((200:ℝ)*(Real.pi/512))
  · have hL0 : α ∈ Icc ((192:ℝ)*(Real.pi/512)) ((200:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut0⟩
    by_cases hcut1 : β ≤ ((336:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((320:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut1⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 196| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have B : |β-angle 328| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 196 328 4 8 81920 86016 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        have A : |α-angle 196| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have B : |β-angle 328| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 196 328 4 8 86016 90112 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
    · have hR1 : β ∈ Icc ((336:ℝ)*(Real.pi/512)) ((352:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hb.2⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 196| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have B : |β-angle 344| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 196 344 4 8 81920 86016 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        have A : |α-angle 196| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have B : |β-angle 344| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 196 344 4 8 86016 90112 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
  · have hR0 : α ∈ Icc ((200:ℝ)*(Real.pi/512)) ((208:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,ha.2⟩
    by_cases hcut1 : β ≤ ((336:ℝ)*(Real.pi/512))
    · have hL1 : β ∈ Icc ((320:ℝ)*(Real.pi/512)) ((336:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut1⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 204| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have B : |β-angle 328| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 204 328 4 8 81920 86016 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        have A : |α-angle 204| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have B : |β-angle 328| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 204 328 4 8 86016 90112 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
    · have hR1 : β ∈ Icc ((336:ℝ)*(Real.pi/512)) ((352:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hb.2⟩
      by_cases hcut2 : f ≤ ((86016:ℝ)/65536)
      · have hL2 : f ∈ Icc ((81920:ℝ)/65536) ((86016:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 204| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have B : |β-angle 344| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨81920,86016⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 204 344 4 8 81920 86016 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((86016:ℝ)/65536) ((90112:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        have A : |α-angle 204| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have B : |β-angle 344| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have F : (⟨86016,90112⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
        exact witness_of_grouped_bands 204 344 4 8 86016 90112 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
