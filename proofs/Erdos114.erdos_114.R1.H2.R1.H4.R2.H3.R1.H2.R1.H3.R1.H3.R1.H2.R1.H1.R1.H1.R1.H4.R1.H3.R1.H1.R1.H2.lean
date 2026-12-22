import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
  ⟨0, [(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨1, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨2, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨3, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨7, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨8, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(164,166),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(164,166),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨13, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨14, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨17, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨18, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340)]⟩,
  ⟨20, [(162,164),(164,166),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨21, [(164,166),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨22, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨23, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨24, [(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨25, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨26, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨27, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨28, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨29, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨30, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨31, [(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨32, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨33, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨34, [(192,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨35, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨36, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨37, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨38, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨39, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨40, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨41, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨42, [(208,224),(224,240),(240,244)]⟩,
  ⟨43, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨44, [(216,224),(224,232),(232,236)]⟩,
  ⟨55, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨56, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨57, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨58, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨59, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨60, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨61, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨62, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨63, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨64, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨65, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨66, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨67, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨68, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨69, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨70, [(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨71, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨72, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨73, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨74, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨75, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨76, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨77, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨78, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨80, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨81, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨82, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨83, [(164,166),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨84, [(162,164),(164,166),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(162,164),(164,166),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(162,164),(164,166),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨87, [(160,162),(162,164),(164,166),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨88, [(160,162),(162,164),(164,166),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨89, [(162,164),(164,166),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨90, [(162,164),(164,166),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272)]⟩,
  ⟨91, [(164,166),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨92, [(164,166),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨93, [(162,164),(208,216),(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨94, [(162,164),(212,216),(216,224),(224,240),(240,248)]⟩,
  ⟨95, [(158,160),(160,162),(162,164),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨96, [(156,158),(158,160),(160,162),(162,164),(220,224),(224,228)]⟩,
  ⟨97, [(154,156),(156,158),(158,160),(160,162),(162,164),(168,172),(172,176),(176,180),(180,184)]⟩,
  ⟨98, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨99, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208)]⟩,
  ⟨100, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨101, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨102, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨103, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨104, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨106, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨107, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨109, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨112, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(158,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨121, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(172,176),(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨128, [(176,192),(192,256),(256,272),(272,280)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨130, [(180,184),(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨132, [(184,192),(192,256),(256,272),(272,280)]⟩,
  ⟨133, [(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨134, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨135, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨136, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨138, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨139, [(204,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨142, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,272)]⟩,
  ⟨143, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨144, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨145, [(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨149, [(216,220),(220,224),(224,228)]⟩,
  ⟨150, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨152, [(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨153, [(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨154, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨155, [(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨156, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨157, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨158, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨159, [(172,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨160, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨161, [(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨162, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨163, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨164, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨165, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨166, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,232),(232,236)]⟩,
  ⟨167, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨168, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨169, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨170, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨171, [(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨172, [(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨173, [(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨189, [(272,276),(276,280),(280,284)]⟩,
  ⟨190, [(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨191, [(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨192, [(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨193, [(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨194, [(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨195, [(284,288)]⟩,
  ⟨200, [(216,220),(220,224),(224,228)]⟩,
  ⟨201, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨202, [(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨203, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨205, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨206, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨209, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨210, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨212, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨213, [(138,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨215, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨216, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨217, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨220, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨221, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨222, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨223, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨224, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨225, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨226, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨227, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨228, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨229, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨230, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨231, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨232, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨233, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨234, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨236, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨237, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨239, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨240, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨242, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨243, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨245, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨247, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨248, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨249, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨250, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨251, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,216),(220,224),(224,228)]⟩,
  ⟨252, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨253, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨254, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨255, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds0 : cellGroups0.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 52 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted0 : bandsSorted (flattenGroups cellGroups0) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount0 : 25992 ≤ countBands (flattenGroups cellGroups0) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups1 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(190,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨5, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨12, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨14, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨15, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨16, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨17, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348)]⟩,
  ⟨18, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨19, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨20, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨21, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨22, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨23, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨24, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨25, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨26, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨27, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304)]⟩,
  ⟨28, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨29, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨30, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨31, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨32, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨33, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨34, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨35, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨36, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨37, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨38, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨39, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨40, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨41, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨42, [(206,208),(208,224),(224,240),(240,244)]⟩,
  ⟨43, [(208,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨44, [(212,214),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨45, [(222,224),(224,226)]⟩,
  ⟨55, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨56, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨57, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨58, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨59, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨60, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨61, [(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨62, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨63, [(218,220),(220,224),(224,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨64, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨65, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨66, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨67, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨68, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨69, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨70, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨71, [(190,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨72, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨73, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨74, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨75, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨76, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨77, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨78, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨80, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨81, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨82, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨83, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨84, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨87, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨88, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨89, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨90, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨91, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨92, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨93, [(206,208),(208,216),(216,224),(224,240),(240,248),(248,256)]⟩,
  ⟨94, [(210,212),(212,216),(216,224),(224,240),(240,248)]⟩,
  ⟨95, [(168,170),(170,172),(172,174),(174,176),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨96, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(220,224),(224,228),(228,230)]⟩,
  ⟨97, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192)]⟩,
  ⟨98, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200)]⟩,
  ⟨99, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,208),(208,210),(210,212)]⟩,
  ⟨100, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨101, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨102, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228),(228,230)]⟩,
  ⟨103, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨104, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨106, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨107, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(166,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨124, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(174,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨128, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨130, [(182,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨131, [(186,188),(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨133, [(190,192),(192,256),(256,272),(272,276)]⟩,
  ⟨134, [(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨135, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨136, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨138, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨139, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨142, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨143, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨144, [(222,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨145, [(228,230),(230,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨149, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨150, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨152, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨153, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,240)]⟩,
  ⟨154, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨155, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨156, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨157, [(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨158, [(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨159, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨160, [(166,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨161, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨162, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨163, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨164, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨165, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨166, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨167, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨168, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨169, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨170, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨171, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨172, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨173, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202)]⟩,
  ⟨174, [(180,182),(182,184),(184,186)]⟩,
  ⟨200, [(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨201, [(202,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨202, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨203, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨205, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨206, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨208, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨209, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨210, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(146,148),(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨212, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨213, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨214, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨215, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨216, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨217, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨218, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨222, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨223, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨224, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨225, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨226, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨227, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨230, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨231, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨233, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨236, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨239, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨242, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨243, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨245, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨247, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨248, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨249, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨250, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨251, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218),(220,224),(224,228)]⟩,
  ⟨252, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨253, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨254, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨255, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds1 : cellGroups1.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 52 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted1 : bandsSorted (flattenGroups cellGroups1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount1 : 25992 ≤ countBands (flattenGroups cellGroups1) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups2 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(190,192),(192,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384),(384,388)]⟩,
  ⟨1, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨4, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨5, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨7, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨11, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨12, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨13, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨14, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨15, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨16, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨17, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨18, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨19, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨20, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨21, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨22, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨23, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨24, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨25, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨26, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨27, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨28, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨29, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨30, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨31, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨32, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨33, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨34, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280)]⟩,
  ⟨35, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨36, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274)]⟩,
  ⟨37, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨38, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨39, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨40, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨41, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨42, [(204,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨43, [(208,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨44, [(212,214),(214,216),(216,224),(224,232),(232,236),(236,238)]⟩,
  ⟨45, [(222,224),(224,226)]⟩,
  ⟨54, [(274,276),(276,278),(278,280)]⟩,
  ⟨55, [(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨56, [(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨57, [(248,250),(250,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨58, [(242,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨59, [(238,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨60, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨61, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨62, [(222,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨63, [(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨64, [(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨65, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨66, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨67, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨68, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨69, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨70, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨71, [(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨72, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨73, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨74, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨75, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨76, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨77, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨78, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨80, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨81, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨82, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨83, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨84, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨86, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨87, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨88, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨89, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨90, [(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨91, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨92, [(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266)]⟩,
  ⟨93, [(206,208),(208,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨94, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨95, [(214,216),(216,224),(224,232),(232,236),(236,240),(240,242),(242,244)]⟩,
  ⟨96, [(220,224),(224,228),(228,230),(230,232)]⟩,
  ⟨97, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨98, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196)]⟩,
  ⟨99, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208)]⟩,
  ⟨100, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,214),(214,216),(216,218)]⟩,
  ⟨101, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,222)]⟩,
  ⟨102, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨103, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228),(228,230)]⟩,
  ⟨104, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨105, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨106, [(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨107, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨108, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨110, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨112, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨114, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨115, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨117, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨118, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨120, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨123, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨124, [(172,174),(174,176),(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨125, [(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨126, [(178,180),(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨128, [(182,184),(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨129, [(184,192),(192,256),(256,272),(272,274)]⟩,
  ⟨130, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨131, [(188,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨132, [(190,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨133, [(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨134, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨135, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨137, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨138, [(206,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨140, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨141, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨142, [(218,220),(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266),(266,268)]⟩,
  ⟨143, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨144, [(224,226),(226,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨145, [(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨149, [(214,216),(216,220),(220,224),(224,228)]⟩,
  ⟨150, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨151, [(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,236)]⟩,
  ⟨152, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨153, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240),(240,242)]⟩,
  ⟨154, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨155, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨156, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨157, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨158, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨159, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250),(250,252)]⟩,
  ⟨160, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨161, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,248),(248,250)]⟩,
  ⟨162, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨163, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨164, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨165, [(158,160),(160,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨166, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨167, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨168, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨169, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,216),(216,224),(224,226)]⟩,
  ⟨170, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,216),(216,220)]⟩,
  ⟨171, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,216)]⟩,
  ⟨172, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208)]⟩,
  ⟨173, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200)]⟩,
  ⟨174, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨189, [(276,278)]⟩,
  ⟨190, [(274,276),(276,278)]⟩,
  ⟨191, [(274,276),(276,278)]⟩,
  ⟨192, [(274,276),(276,278)]⟩,
  ⟨193, [(276,278)]⟩,
  ⟨200, [(212,214),(214,216),(216,220),(220,224),(224,228),(228,230)]⟩,
  ⟨201, [(202,204),(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨202, [(194,196),(196,200),(200,204),(204,208),(208,224),(224,240),(240,242)]⟩,
  ⟨203, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨205, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨206, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨207, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨209, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨210, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨211, [(146,148),(148,152),(152,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨212, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨213, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨214, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨215, [(126,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,278)]⟩,
  ⟨216, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨217, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨218, [(114,116),(116,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨219, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨220, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨222, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨223, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨224, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨225, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨226, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨230, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨236, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨237, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨239, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨240, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨242, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨243, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨244, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩,
  ⟨245, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨246, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨247, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨248, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238)]⟩,
  ⟨249, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨250, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨251, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,212),(212,216),(216,218),(220,224),(224,228)]⟩,
  ⟨252, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨253, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨254, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨255, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds2 : cellGroups2.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 52 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted2 : bandsSorted (flattenGroups cellGroups2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount2 : 25992 ≤ countBands (flattenGroups cellGroups2) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups3 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨1, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨2, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨3, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨4, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372)]⟩,
  ⟨6, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨7, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨8, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨9, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364)]⟩,
  ⟨10, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨11, [(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨12, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨13, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨14, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨15, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨16, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨17, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨18, [(162,164),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨19, [(162,164),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨20, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨21, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨22, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨23, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨24, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨25, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨26, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨27, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨28, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨29, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨30, [(188,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨31, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨32, [(188,192),(192,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨33, [(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨34, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨35, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,268)]⟩,
  ⟨36, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨37, [(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨38, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨41, [(208,224),(224,240),(240,244)]⟩,
  ⟨42, [(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨43, [(216,224),(224,232),(232,236)]⟩,
  ⟨44, [(220,224),(224,228)]⟩,
  ⟨53, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨54, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨55, [(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312)]⟩,
  ⟨56, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,316)]⟩,
  ⟨57, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨58, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨59, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨60, [(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨61, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨62, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨63, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨64, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨65, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨66, [(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨67, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨68, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328)]⟩,
  ⟨69, [(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨70, [(188,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨71, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨72, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨73, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨74, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨75, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨76, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨77, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨78, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨80, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨81, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨82, [(162,164),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨83, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨84, [(160,162),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨85, [(160,162),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨86, [(160,162),(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨87, [(160,162),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨88, [(160,162),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨89, [(160,162),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨90, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨91, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨92, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨93, [(160,162),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨94, [(158,160),(160,162),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨95, [(156,158),(158,160),(160,162),(220,224),(224,228),(228,232)]⟩,
  ⟨96, [(154,156),(156,158),(158,160),(160,162),(168,172),(172,176),(176,180)]⟩,
  ⟨97, [(152,154),(154,156),(156,158),(158,160),(160,162),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨98, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨99, [(150,152),(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨100, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨101, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨102, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨103, [(150,152),(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨104, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨105, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨106, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨107, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨108, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨109, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨110, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨111, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨112, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨113, [(152,154),(154,156),(156,160),(160,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨115, [(154,156),(156,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨117, [(156,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨118, [(158,160),(160,176),(176,192),(192,256),(256,272)]⟩,
  ⟨119, [(160,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨120, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨121, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨122, [(164,168),(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨123, [(168,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨124, [(168,172),(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨125, [(172,176),(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(176,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨129, [(180,184),(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨131, [(184,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨132, [(188,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨133, [(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨134, [(192,256),(256,272),(272,276)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨137, [(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨138, [(204,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨140, [(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨141, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨142, [(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨143, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨144, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨148, [(220,224)]⟩,
  ⟨149, [(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨150, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨151, [(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨152, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨153, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨154, [(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨155, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨156, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨157, [(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨158, [(172,176),(176,184),(184,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨159, [(172,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨160, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨161, [(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨162, [(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨163, [(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨164, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨165, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨166, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨167, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨168, [(168,176),(176,184),(184,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨169, [(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216)]⟩,
  ⟨170, [(172,176),(176,184),(184,192),(192,200),(200,208)]⟩,
  ⟨171, [(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨186, [(268,272),(272,276),(276,280)]⟩,
  ⟨187, [(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨188, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨189, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨190, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨191, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨192, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨193, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨194, [(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨195, [(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨199, [(220,224),(224,228)]⟩,
  ⟨200, [(208,212),(212,216),(216,224),(224,232)]⟩,
  ⟨201, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨202, [(192,196),(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨203, [(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨206, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨209, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨211, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨212, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨213, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨214, [(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨215, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨216, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨217, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨218, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨219, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨220, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨221, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨222, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨223, [(94,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨224, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨225, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨226, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨227, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨228, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨230, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨231, [(74,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨233, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨236, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨239, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨244, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨246, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨247, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240)]⟩,
  ⟨248, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨249, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨250, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨251, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨252, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240)]⟩,
  ⟨253, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨254, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨255, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds3 : cellGroups3.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 60 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted3 : bandsSorted (flattenGroups cellGroups3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount3 : 25992 ≤ countBands (flattenGroups cellGroups3) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups4 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨2, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨3, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372)]⟩,
  ⟨7, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨8, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨9, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨11, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨13, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨14, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(162,164),(164,166),(166,168),(168,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨16, [(162,164),(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨17, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨18, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨20, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨21, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨22, [(170,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨23, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨24, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨25, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨26, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨27, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨28, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨29, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨30, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨32, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨33, [(188,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨34, [(190,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨35, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨36, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨37, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨38, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨41, [(204,206),(206,208),(208,224),(224,240),(240,244)]⟩,
  ⟨42, [(208,212),(212,216),(216,224),(224,232),(232,240)]⟩,
  ⟨43, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨44, [(220,224),(224,228)]⟩,
  ⟨53, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨54, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨55, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨56, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨57, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨58, [(232,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨59, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨60, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨61, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨62, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨63, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨64, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨65, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨66, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨67, [(198,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨68, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨69, [(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨70, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨71, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨72, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨73, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨74, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨75, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨76, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨77, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨78, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨80, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨81, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨82, [(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨83, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300)]⟩,
  ⟨84, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨85, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨86, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨87, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨88, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨89, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨90, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨91, [(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨92, [(204,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨93, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨94, [(168,170),(170,172),(172,174),(214,216),(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨95, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(220,224),(224,228),(228,232)]⟩,
  ⟨96, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨97, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,198)]⟩,
  ⟨98, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,198),(198,200),(200,202),(202,204),(204,206),(206,208),(208,210)]⟩,
  ⟨99, [(154,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,218)]⟩,
  ⟨100, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨101, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨102, [(154,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨103, [(152,154),(154,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨104, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨106, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨107, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨109, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(156,160),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(156,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨114, [(156,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨116, [(158,160),(160,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨119, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(166,168),(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨122, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨125, [(174,176),(176,192),(192,256),(256,272)]⟩,
  ⟨126, [(176,192),(192,256),(256,272),(272,276)]⟩,
  ⟨127, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨129, [(182,184),(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨130, [(184,192),(192,256),(256,272),(272,276)]⟩,
  ⟨131, [(186,188),(188,192),(192,256),(256,272),(272,276)]⟩,
  ⟨132, [(190,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨133, [(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨134, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨135, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,272)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨137, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨138, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨139, [(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨140, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,268)]⟩,
  ⟨141, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨142, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260),(260,264)]⟩,
  ⟨143, [(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,260)]⟩,
  ⟨144, [(228,232),(232,236),(236,240),(240,244),(244,248),(248,252)]⟩,
  ⟨148, [(216,218),(220,224)]⟩,
  ⟨149, [(206,208),(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨150, [(200,202),(202,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨151, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨152, [(190,192),(192,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨153, [(186,188),(188,192),(192,200),(200,208),(208,224),(224,240)]⟩,
  ⟨154, [(182,184),(184,188),(188,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨155, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244)]⟩,
  ⟨156, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨157, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨158, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨159, [(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨160, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨161, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨162, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨163, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨164, [(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨165, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨166, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨167, [(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨168, [(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,220)]⟩,
  ⟨169, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,218)]⟩,
  ⟨170, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨171, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202)]⟩,
  ⟨172, [(182,184),(184,186),(186,188)]⟩,
  ⟨189, [(276,280),(280,284)]⟩,
  ⟨190, [(276,280),(280,284)]⟩,
  ⟨191, [(276,280),(280,284),(284,288)]⟩,
  ⟨192, [(280,284),(284,288)]⟩,
  ⟨199, [(216,218),(220,224),(224,228)]⟩,
  ⟨200, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨201, [(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,240)]⟩,
  ⟨202, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨209, [(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264)]⟩,
  ⟨211, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264)]⟩,
  ⟨212, [(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨213, [(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨215, [(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨216, [(120,122),(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨217, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨220, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨221, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨222, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨223, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨224, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨225, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨226, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨230, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(70,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨235, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨242, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256)]⟩,
  ⟨244, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨246, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨247, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,240)]⟩,
  ⟨248, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨249, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨250, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,218)]⟩,
  ⟨251, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨252, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨253, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨254, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨255, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds4 : cellGroups4.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 60 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted4 : bandsSorted (flattenGroups cellGroups4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount4 : 25992 ≤ countBands (flattenGroups cellGroups4) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups5 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨5, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨14, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨16, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨17, [(164,166),(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨18, [(166,168),(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(166,168),(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨20, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨21, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨22, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨23, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨24, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨25, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨26, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨27, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨28, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨29, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨30, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨32, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨33, [(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278)]⟩,
  ⟨34, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨35, [(190,192),(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨36, [(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨37, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264)]⟩,
  ⟨38, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260)]⟩,
  ⟨39, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨40, [(202,204),(204,208),(208,224),(224,240),(240,248),(248,250),(250,252)]⟩,
  ⟨41, [(204,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨42, [(206,208),(208,212),(212,216),(216,224),(224,232),(232,240),(240,242),(242,244)]⟩,
  ⟨43, [(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨44, [(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨53, [(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨54, [(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨55, [(252,254),(254,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨56, [(244,246),(246,248),(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨57, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨58, [(234,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨59, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨60, [(224,228),(228,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨61, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨62, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨63, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨64, [(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨65, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨66, [(202,204),(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨67, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨68, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨69, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨70, [(190,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨71, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨72, [(184,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨73, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨74, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨75, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨76, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨77, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨78, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨80, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨81, [(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨82, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨83, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300)]⟩,
  ⟨84, [(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨87, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨88, [(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨89, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨90, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨91, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,266),(266,268)]⟩,
  ⟨92, [(206,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262)]⟩,
  ⟨93, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨94, [(214,216),(216,224),(224,232),(232,240),(240,244),(244,246)]⟩,
  ⟨95, [(220,224),(224,228),(228,232),(232,234)]⟩,
  ⟨96, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186)]⟩,
  ⟨97, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194)]⟩,
  ⟨98, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,204)]⟩,
  ⟨99, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216)]⟩,
  ⟨100, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220),(220,222)]⟩,
  ⟨101, [(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,226)]⟩,
  ⟨102, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨103, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨104, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨105, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨106, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨107, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242)]⟩,
  ⟨108, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨109, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨111, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨113, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨115, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨117, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨120, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨124, [(174,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨125, [(176,184),(184,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨126, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨128, [(182,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨129, [(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨130, [(188,192),(192,256),(256,264),(264,272),(272,274)]⟩,
  ⟨131, [(190,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨132, [(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨133, [(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨136, [(202,204),(204,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨137, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨138, [(208,224),(224,240),(240,256),(256,260),(260,264),(264,268),(268,270)]⟩,
  ⟨139, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268),(268,270)]⟩,
  ⟨140, [(214,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,268)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,264),(264,266)]⟩,
  ⟨142, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,256),(256,258),(258,260),(260,262),(262,264)]⟩,
  ⟨143, [(224,228),(228,232),(232,236),(236,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,258),(258,260),(260,262)]⟩,
  ⟨144, [(230,232),(232,234),(234,236),(236,238),(238,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,254),(254,256),(256,258),(258,260)]⟩,
  ⟨148, [(216,218),(218,220),(220,224),(224,226)]⟩,
  ⟨149, [(206,208),(208,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨150, [(200,204),(204,208),(208,216),(216,224),(224,232),(232,234)]⟩,
  ⟨151, [(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨152, [(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨153, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨154, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246)]⟩,
  ⟨155, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨156, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨157, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨158, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,246),(246,248),(248,250)]⟩,
  ⟨159, [(166,168),(168,172),(172,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨160, [(164,166),(166,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨161, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨162, [(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,242),(242,244)]⟩,
  ⟨163, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨164, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨165, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,234)]⟩,
  ⟨166, [(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228),(228,230)]⟩,
  ⟨167, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,226)]⟩,
  ⟨168, [(160,162),(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,220),(220,222)]⟩,
  ⟨169, [(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212),(212,216)]⟩,
  ⟨170, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,204),(204,208),(208,210)]⟩,
  ⟨171, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,202)]⟩,
  ⟨172, [(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨186, [(272,274),(274,276)]⟩,
  ⟨187, [(270,272),(272,274),(274,276)]⟩,
  ⟨188, [(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨189, [(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨190, [(268,270),(270,272),(272,274),(274,276)]⟩,
  ⟨191, [(270,272),(272,274),(274,276)]⟩,
  ⟨192, [(272,274),(274,276)]⟩,
  ⟨193, [(274,276)]⟩,
  ⟨199, [(216,218),(218,220),(220,224),(224,228),(228,230)]⟩,
  ⟨200, [(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨201, [(194,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨202, [(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨204, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250)]⟩,
  ⟨205, [(170,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨206, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,256)]⟩,
  ⟨207, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258)]⟩,
  ⟨208, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260)]⟩,
  ⟨209, [(150,152),(152,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262)]⟩,
  ⟨210, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266)]⟩,
  ⟨211, [(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨212, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨213, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨214, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276)]⟩,
  ⟨215, [(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨216, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨217, [(114,116),(116,120),(120,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨218, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨221, [(98,100),(100,104),(104,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨222, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨223, [(90,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨224, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨225, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨226, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨229, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨235, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274)]⟩,
  ⟨239, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,268)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨242, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262)]⟩,
  ⟨243, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,256),(256,258)]⟩,
  ⟨244, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨245, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,250)]⟩,
  ⟨246, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨247, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨248, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨249, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216),(216,218)]⟩,
  ⟨250, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,218)]⟩,
  ⟨251, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨252, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨253, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨254, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨255, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,258)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds5 : cellGroups5.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 60 264 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted5 : bandsSorted (flattenGroups cellGroups5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount5 : 25992 ≤ countBands (flattenGroups cellGroups5) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups6 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380),(380,382)]⟩,
  ⟨1, [(189,190),(190,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380),(380,382)]⟩,
  ⟨2, [(186,187),(187,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,378),(378,380)]⟩,
  ⟨3, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,374),(374,376),(376,378)]⟩,
  ⟨4, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨5, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372),(372,374),(374,376)]⟩,
  ⟨6, [(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372),(372,374)]⟩,
  ⟨7, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,370),(370,372)]⟩,
  ⟨8, [(174,175),(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366),(366,368),(368,370)]⟩,
  ⟨9, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364),(364,366)]⟩,
  ⟨10, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360),(360,362),(362,364)]⟩,
  ⟨11, [(172,173),(173,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360),(360,362)]⟩,
  ⟨12, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,358),(358,360)]⟩,
  ⟨13, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,354),(354,356)]⟩,
  ⟨14, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,350),(350,352),(352,354)]⟩,
  ⟨15, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,346),(346,348),(348,350)]⟩,
  ⟨16, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344),(344,346),(346,348)]⟩,
  ⟨17, [(173,174),(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,342),(342,344)]⟩,
  ⟨18, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336),(336,338),(338,340),(340,342)]⟩,
  ⟨19, [(175,176),(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,334),(334,336),(336,338)]⟩,
  ⟨20, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,326),(326,328),(328,330),(330,332)]⟩,
  ⟨21, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320),(320,322),(322,324),(324,326)]⟩,
  ⟨22, [(179,180),(180,182),(182,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨23, [(181,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨24, [(182,183),(183,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨25, [(183,184),(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨26, [(184,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨27, [(184,185),(185,186),(186,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,295)]⟩,
  ⟨28, [(185,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,289),(289,290),(290,291),(291,292)]⟩,
  ⟨29, [(185,186),(186,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286),(286,287),(287,288)]⟩,
  ⟨30, [(186,187),(187,188),(188,192),(192,224),(224,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282),(282,283)]⟩,
  ⟨31, [(188,190),(190,192),(192,224),(224,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279)]⟩,
  ⟨32, [(189,190),(190,192),(192,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,272),(272,274),(274,275)]⟩,
  ⟨33, [(191,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,270),(270,271),(271,272)]⟩,
  ⟨34, [(192,193),(193,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨35, [(194,196),(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,263),(263,264),(264,265)]⟩,
  ⟨36, [(196,198),(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261)]⟩,
  ⟨37, [(198,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,256),(256,257),(257,258)]⟩,
  ⟨38, [(200,202),(202,204),(204,208),(208,224),(224,240),(240,248),(248,252),(252,254),(254,255)]⟩,
  ⟨39, [(202,204),(204,208),(208,224),(224,240),(240,244),(244,248),(248,250),(250,251)]⟩,
  ⟨40, [(204,206),(206,208),(208,224),(224,240),(240,244),(244,246),(246,247),(247,248)]⟩,
  ⟨41, [(206,207),(207,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨42, [(209,210),(210,212),(212,216),(216,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨43, [(212,213),(213,214),(214,216),(216,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨44, [(219,220),(220,224),(224,228),(228,229)]⟩,
  ⟨52, [(271,272),(272,273),(273,274),(274,275),(275,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨53, [(261,262),(262,263),(263,264),(264,266),(266,268),(268,270),(270,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨54, [(253,254),(254,255),(255,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,310),(310,312),(312,314)]⟩,
  ⟨55, [(246,247),(247,248),(248,250),(250,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,314),(314,316),(316,318)]⟩,
  ⟨56, [(240,241),(241,242),(242,244),(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,318),(318,320),(320,322)]⟩,
  ⟨57, [(235,236),(236,240),(240,248),(248,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,322),(322,324)]⟩,
  ⟨58, [(230,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326)]⟩,
  ⟨59, [(225,226),(226,228),(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,326),(326,328)]⟩,
  ⟨60, [(221,222),(222,224),(224,240),(240,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,330)]⟩,
  ⟨61, [(217,218),(218,220),(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,324),(324,328),(328,330)]⟩,
  ⟨62, [(213,214),(214,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨63, [(209,210),(210,212),(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,330),(330,332)]⟩,
  ⟨64, [(206,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨65, [(203,204),(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨66, [(199,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨67, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨68, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨69, [(190,192),(192,256),(256,288),(288,320),(320,328),(328,330),(330,332)]⟩,
  ⟨70, [(187,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,330)]⟩,
  ⟨71, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,330)]⟩,
  ⟨72, [(181,182),(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨73, [(179,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,326)]⟩,
  ⟨74, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨75, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,322)]⟩,
  ⟨76, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨77, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,318)]⟩,
  ⟨78, [(168,169),(169,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,314),(314,316)]⟩,
  ⟨79, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨80, [(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,310)]⟩,
  ⟨81, [(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,306)]⟩,
  ⟨82, [(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,302),(302,304)]⟩,
  ⟨83, [(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨84, [(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨85, [(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨86, [(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,284),(284,288),(288,290)]⟩,
  ⟨87, [(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,286)]⟩,
  ⟨88, [(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280),(280,281),(281,282)]⟩,
  ⟨89, [(159,160),(160,161),(161,162),(162,163),(163,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,274),(274,276),(276,277)]⟩,
  ⟨90, [(161,162),(162,163),(163,164),(164,165),(165,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨91, [(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195),(195,196),(196,197),(197,198),(198,200),(200,202),(202,204),(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,267)]⟩,
  ⟨92, [(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(203,204),(204,205),(205,206),(206,208),(208,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261)]⟩,
  ⟨93, [(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(209,210),(210,212),(212,216),(216,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨94, [(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(214,215),(215,216),(216,224),(224,232),(232,240),(240,244),(244,246),(246,247)]⟩,
  ⟨95, [(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,169),(169,170),(170,171),(171,172),(172,173),(173,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(220,224),(224,228),(228,232),(232,234),(234,235),(235,236)]⟩,
  ⟨96, [(158,159),(159,160),(160,161),(161,162),(162,163),(163,164),(164,165),(165,166),(166,167),(167,168),(168,170),(170,172),(172,174),(174,175),(175,176),(176,177),(177,178),(178,179),(179,180),(180,181),(181,182),(182,183),(183,184),(184,185)]⟩,
  ⟨97, [(156,157),(157,158),(158,159),(159,160),(160,161),(161,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191)]⟩,
  ⟨98, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(190,192),(192,193),(193,194),(194,195),(195,196),(196,197)]⟩,
  ⟨99, [(155,156),(156,157),(157,158),(158,159),(159,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,190),(190,192),(192,194),(194,196),(196,198),(198,200),(200,202),(202,203),(203,204),(204,205),(205,206),(206,207)]⟩,
  ⟨100, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,210),(210,212),(212,214),(214,216),(216,217)]⟩,
  ⟨101, [(154,155),(155,156),(156,157),(157,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,216),(216,220),(220,222),(222,224)]⟩,
  ⟨102, [(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨103, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,232)]⟩,
  ⟨104, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,235)]⟩,
  ⟨105, [(153,154),(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨106, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,241)]⟩,
  ⟨107, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(154,155),(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244),(244,246)]⟩,
  ⟨109, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨110, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,251)]⟩,
  ⟨111, [(155,156),(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,254)]⟩,
  ⟨112, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(156,157),(157,158),(158,160),(160,168),(168,176),(176,192),(192,256),(256,258)]⟩,
  ⟨114, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,260),(260,262)]⟩,
  ⟨116, [(159,160),(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266)]⟩,
  ⟨118, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,266),(266,267)]⟩,
  ⟨119, [(163,164),(164,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,269)]⟩,
  ⟨120, [(164,166),(166,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270)]⟩,
  ⟨121, [(166,168),(168,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨122, [(168,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(170,172),(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨124, [(173,174),(174,176),(176,192),(192,256),(256,272)]⟩,
  ⟨125, [(175,176),(176,192),(192,256),(256,272),(272,273)]⟩,
  ⟨126, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨127, [(181,182),(182,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨128, [(183,184),(184,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨129, [(186,188),(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨130, [(188,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨131, [(191,192),(192,256),(256,264),(264,268),(268,270),(270,272)]⟩,
  ⟨132, [(193,194),(194,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,271),(271,272)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨134, [(198,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨135, [(201,202),(202,204),(204,208),(208,224),(224,256),(256,264),(264,266),(266,268),(268,269),(269,270)]⟩,
  ⟨136, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264),(264,266),(266,268),(268,269)]⟩,
  ⟨137, [(207,208),(208,224),(224,240),(240,248),(248,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨138, [(210,212),(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,262),(262,264),(264,265),(265,266),(266,267)]⟩,
  ⟨139, [(213,214),(214,216),(216,224),(224,240),(240,248),(248,252),(252,256),(256,260),(260,262),(262,263),(263,264),(264,265)]⟩,
  ⟨140, [(216,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,258),(258,260),(260,261),(261,262),(262,263)]⟩,
  ⟨141, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252),(252,254),(254,256),(256,257),(257,258),(258,259),(259,260)]⟩,
  ⟨142, [(225,226),(226,228),(228,232),(232,236),(236,240),(240,242),(242,244),(244,246),(246,248),(248,250),(250,252),(252,253),(253,254),(254,255),(255,256),(256,257)]⟩,
  ⟨143, [(234,235),(235,236),(236,237),(237,238),(238,239),(239,240),(240,241),(241,242),(242,243),(243,244),(244,245),(245,246),(246,247),(247,248),(248,249),(249,250)]⟩,
  ⟨149, [(214,215),(215,216),(216,218),(218,220),(220,224),(224,226),(226,227)]⟩,
  ⟨150, [(206,207),(207,208),(208,210),(210,212),(212,216),(216,224),(224,228),(228,230)]⟩,
  ⟨151, [(200,201),(201,202),(202,204),(204,208),(208,216),(216,224),(224,232),(232,233)]⟩,
  ⟨152, [(195,196),(196,198),(198,200),(200,204),(204,208),(208,216),(216,224),(224,232),(232,234),(234,235)]⟩,
  ⟨153, [(191,192),(192,194),(194,196),(196,200),(200,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨154, [(187,188),(188,190),(190,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,239)]⟩,
  ⟨155, [(184,185),(185,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨156, [(181,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,238),(238,240),(240,241),(241,242)]⟩,
  ⟨157, [(178,179),(179,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240),(240,241),(241,242)]⟩,
  ⟨158, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240),(240,241),(241,242)]⟩,
  ⟨159, [(174,175),(175,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,240),(240,241)]⟩,
  ⟨160, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238),(238,240)]⟩,
  ⟨161, [(171,172),(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,238)]⟩,
  ⟨162, [(170,171),(171,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,234),(234,235),(235,236)]⟩,
  ⟨163, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨164, [(169,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228),(228,229)]⟩,
  ⟨165, [(170,171),(171,172),(172,176),(176,180),(180,184),(184,192),(192,208),(208,216),(216,224),(224,225)]⟩,
  ⟨166, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨167, [(172,173),(173,174),(174,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,212),(212,214),(214,215)]⟩,
  ⟨168, [(176,177),(177,178),(178,180),(180,182),(182,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,206),(206,207),(207,208)]⟩,
  ⟨169, [(184,185),(185,186),(186,187),(187,188),(188,189),(189,190),(190,191),(191,192),(192,193),(193,194),(194,195)]⟩,
  ⟨179, [(261,262),(262,263),(263,264),(264,265),(265,266),(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,277)]⟩,
  ⟨180, [(257,258),(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,279),(279,280),(280,281),(281,282)]⟩,
  ⟨181, [(255,256),(256,257),(257,258),(258,260),(260,262),(262,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,283),(283,284),(284,285)]⟩,
  ⟨182, [(253,254),(254,255),(255,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,287),(287,288),(288,289)]⟩,
  ⟨183, [(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,289),(289,290),(290,291)]⟩,
  ⟨184, [(251,252),(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,293),(293,294)]⟩,
  ⟨185, [(250,251),(251,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,295)]⟩,
  ⟨186, [(250,251),(251,252),(252,254),(254,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨187, [(250,251),(251,252),(252,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨188, [(251,252),(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,294),(294,296),(296,298),(298,300)]⟩,
  ⟨189, [(252,253),(253,254),(254,256),(256,258),(258,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨190, [(253,254),(254,255),(255,256),(256,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302)]⟩,
  ⟨191, [(254,255),(255,256),(256,257),(257,258),(258,260),(260,262),(262,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304)]⟩,
  ⟨192, [(257,258),(258,259),(259,260),(260,262),(262,264),(264,266),(266,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨193, [(259,260),(260,261),(261,262),(262,263),(263,264),(264,266),(266,268),(268,270),(270,272),(272,274),(274,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨194, [(263,264),(264,265),(265,266),(266,267),(267,268),(268,270),(270,272),(272,274),(274,276),(276,278),(278,280),(280,284),(284,288),(288,292),(292,296),(296,298),(298,300),(300,302),(302,304),(304,306)]⟩,
  ⟨195, [(266,267),(267,268),(268,269),(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308)]⟩,
  ⟨196, [(268,269),(269,270),(270,271),(271,272),(272,274),(274,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨197, [(270,271),(271,272),(272,273),(273,274),(274,275),(275,276),(276,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨198, [(273,274),(274,275),(275,276),(276,277),(277,278),(278,280),(280,282),(282,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨199, [(278,279),(279,280),(280,281),(281,282),(282,283),(283,284),(284,286),(286,288),(288,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310),(310,312)]⟩,
  ⟨200, [(212,213),(213,214),(214,216),(216,220),(220,224),(224,228),(228,230),(230,231),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,292),(292,294),(294,296),(296,298),(298,300),(300,302),(302,304),(304,306),(306,308),(308,310)]⟩,
  ⟨201, [(201,202),(202,203),(203,204),(204,206),(206,208),(208,212),(212,216),(216,224),(224,232),(232,236),(290,291),(291,292),(292,293),(293,294),(300,302),(302,304),(304,306)]⟩,
  ⟨202, [(194,195),(195,196),(196,198),(198,200),(200,204),(204,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨203, [(187,188),(188,190),(190,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,242),(242,244)]⟩,
  ⟨204, [(182,183),(183,184),(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,246),(246,247)]⟩,
  ⟨205, [(176,177),(177,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,244),(244,248),(248,249),(249,250)]⟩,
  ⟨206, [(171,172),(172,174),(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,250),(250,252),(252,253)]⟩,
  ⟨207, [(166,167),(167,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,254),(254,255),(255,256)]⟩,
  ⟨208, [(161,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256),(256,258),(258,259)]⟩,
  ⟨209, [(157,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256),(256,258),(258,260),(260,261),(261,262)]⟩,
  ⟨210, [(152,153),(153,154),(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,262),(262,264),(264,265)]⟩,
  ⟨211, [(148,149),(149,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260),(260,264),(264,266),(266,267),(267,268)]⟩,
  ⟨212, [(144,145),(145,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,266),(266,268),(268,269),(269,270),(270,271)]⟩,
  ⟨213, [(139,140),(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,270),(270,272),(272,273),(273,274),(274,275),(275,276)]⟩,
  ⟨214, [(135,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,274),(274,276),(276,277),(277,278),(278,279),(279,280),(280,281)]⟩,
  ⟨215, [(130,131),(131,132),(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,278),(278,280),(280,281),(281,282),(282,283),(283,284),(284,285),(285,286)]⟩,
  ⟨216, [(126,127),(127,128),(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,282),(282,284),(284,285),(285,286),(286,287),(287,288),(288,289),(289,290),(290,291)]⟩,
  ⟨217, [(121,122),(122,124),(124,126),(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,284),(284,286),(286,288),(288,289),(289,290),(290,291),(291,292),(292,293),(293,294)]⟩,
  ⟨218, [(117,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,290),(290,292),(292,293),(293,294)]⟩,
  ⟨219, [(112,113),(113,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294)]⟩,
  ⟨220, [(108,109),(109,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,294),(294,296)]⟩,
  ⟨221, [(104,105),(105,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292),(292,294),(294,296)]⟩,
  ⟨222, [(101,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨223, [(97,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296),(296,298)]⟩,
  ⟨224, [(94,95),(95,96),(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨225, [(90,91),(91,92),(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294),(294,296)]⟩,
  ⟨226, [(88,89),(89,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨227, [(85,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,294)]⟩,
  ⟨228, [(82,83),(83,84),(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,292),(292,293),(293,294)]⟩,
  ⟨229, [(80,81),(81,82),(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291),(291,292),(292,293)]⟩,
  ⟨230, [(78,79),(79,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,290),(290,291)]⟩,
  ⟨231, [(76,77),(77,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,288),(288,289),(289,290)]⟩,
  ⟨232, [(74,75),(75,76),(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,286),(286,287),(287,288)]⟩,
  ⟨233, [(72,73),(73,74),(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,282),(282,284),(284,285),(285,286)]⟩,
  ⟨234, [(70,71),(71,72),(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,282),(282,283),(283,284)]⟩,
  ⟨235, [(68,69),(69,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,280),(280,281)]⟩,
  ⟨236, [(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,278),(278,279)]⟩,
  ⟨237, [(65,66),(66,67),(67,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,274),(274,276)]⟩,
  ⟨238, [(64,65),(65,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272),(272,273),(273,274)]⟩,
  ⟨239, [(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,270),(270,271)]⟩,
  ⟨240, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,266),(266,267),(267,268)]⟩,
  ⟨241, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,262),(262,264)]⟩,
  ⟨242, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,261)]⟩,
  ⟨243, [(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256),(256,257)]⟩,
  ⟨244, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,253)]⟩,
  ⟨245, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,249)]⟩,
  ⟨246, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244),(244,245)]⟩,
  ⟨247, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236),(236,238),(238,239),(239,240)]⟩,
  ⟨248, [(58,59),(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,233)]⟩,
  ⟨249, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,208),(208,216),(216,218),(218,219)]⟩,
  ⟨250, [(59,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,217)]⟩,
  ⟨251, [(59,60),(60,61),(61,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(216,217),(217,218),(218,219),(221,222),(222,224),(224,226),(226,228)]⟩,
  ⟨252, [(60,61),(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,237)]⟩,
  ⟨253, [(61,62),(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240),(240,242),(242,243)]⟩,
  ⟨254, [(61,62),(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,246),(246,248)]⟩,
  ⟨255, [(62,63),(63,64),(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,250),(250,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds6 : cellGroups6.all (bandGoodHoist ⟨69632,73728⟩ (sq ⟨69632,73728⟩) (cube ⟨69632,73728⟩) 56 280 8 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted6 : bandsSorted (flattenGroups cellGroups6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount6 : 25992 ≤ countBands (flattenGroups cellGroups6) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups7 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨2, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨3, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨8, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨13, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨14, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨16, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨17, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨18, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨20, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨21, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨22, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨23, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨24, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨25, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨26, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨27, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨28, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨29, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨30, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨32, [(188,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨33, [(188,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨34, [(192,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨35, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨36, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨37, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨38, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨41, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨42, [(208,224),(224,240),(240,244)]⟩,
  ⟨43, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨44, [(216,224),(224,232)]⟩,
  ⟨53, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨54, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨55, [(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨56, [(244,248),(248,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨57, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨58, [(232,236),(236,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨59, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨60, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨61, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨62, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨63, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨64, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨65, [(204,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨66, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨67, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨68, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨69, [(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨70, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨71, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨72, [(184,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨73, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨74, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨75, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨76, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨77, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨78, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨79, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨80, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨81, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨82, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨83, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨84, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨85, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨86, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292)]⟩,
  ⟨87, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨88, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨89, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,276),(276,280)]⟩,
  ⟨90, [(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨91, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨92, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨93, [(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨94, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨96, [(158,160),(220,224),(224,228)]⟩,
  ⟨97, [(156,158),(158,160)]⟩,
  ⟨98, [(154,156),(156,158),(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨99, [(154,156),(156,158),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨100, [(154,156),(156,158),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216),(216,220)]⟩,
  ⟨101, [(152,154),(154,156),(156,158),(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨102, [(152,154),(154,156),(156,158),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨103, [(152,154),(154,156),(156,158),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨104, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨106, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨107, [(152,154),(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(156,158),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(156,158),(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(168,176),(176,192),(192,256),(256,272)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨124, [(172,176),(176,192),(192,256),(256,272)]⟩,
  ⟨125, [(176,192),(192,256),(256,272)]⟩,
  ⟨126, [(176,192),(192,256),(256,272)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨128, [(180,184),(184,192),(192,256),(256,272)]⟩,
  ⟨129, [(184,192),(192,256),(256,272)]⟩,
  ⟨130, [(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨131, [(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨132, [(192,256),(256,264),(264,272)]⟩,
  ⟨133, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨134, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,268),(268,272)]⟩,
  ⟨136, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨137, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨138, [(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨139, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨140, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨141, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨142, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨143, [(224,232),(232,240),(240,244),(244,248),(248,252)]⟩,
  ⟨144, [(228,232),(232,236),(236,240),(240,244)]⟩,
  ⟨149, [(216,220),(220,224),(224,228)]⟩,
  ⟨150, [(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨151, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨152, [(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨153, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨154, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨155, [(184,188),(188,192),(192,208),(208,224),(224,240)]⟩,
  ⟨156, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨157, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨158, [(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨159, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨160, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨161, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨162, [(168,172),(172,176),(176,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨163, [(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨164, [(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨165, [(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨166, [(168,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨167, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,216),(216,220),(220,224)]⟩,
  ⟨168, [(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216)]⟩,
  ⟨169, [(172,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨170, [(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨178, [(264,268),(268,272)]⟩,
  ⟨179, [(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨180, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨181, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨182, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨183, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨184, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨185, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨186, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨187, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨188, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨189, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨190, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨191, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨192, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨193, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨194, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨195, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨196, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨197, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨198, [(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨199, [(292,296),(296,300),(300,304)]⟩,
  ⟨200, [(216,220),(220,224),(224,228)]⟩,
  ⟨201, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨202, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨203, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨205, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨206, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨209, [(154,156),(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨212, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨213, [(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(132,134),(134,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨215, [(128,130),(130,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨216, [(122,124),(124,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨217, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨220, [(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨221, [(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨222, [(98,100),(100,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨223, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨224, [(92,94),(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨225, [(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨226, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨227, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨228, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨230, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨231, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨232, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨233, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨234, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨236, [(64,66),(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨237, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨239, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨243, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨245, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨247, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨248, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨249, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨250, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨251, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216),(220,224),(224,228)]⟩,
  ⟨252, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨253, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨254, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨255, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds7 : cellGroups7.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 52 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted7 : bandsSorted (flattenGroups cellGroups7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount7 : 25992 ≤ countBands (flattenGroups cellGroups7) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups8 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨1, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨2, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨3, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨4, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372)]⟩,
  ⟨6, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨7, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨8, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨9, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨10, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨11, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨12, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨13, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨14, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨15, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨16, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨17, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨18, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨19, [(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332),(332,336)]⟩,
  ⟨20, [(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨21, [(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨22, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨23, [(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨24, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨25, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨26, [(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨27, [(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨28, [(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨29, [(184,188),(188,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨30, [(188,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨31, [(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨32, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨33, [(192,224),(224,256),(256,264),(264,268)]⟩,
  ⟨34, [(192,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨35, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨36, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨37, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨38, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨39, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨41, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨42, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨43, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨44, [(220,224),(224,228)]⟩,
  ⟨51, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨52, [(264,268),(268,272),(272,276),(276,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨53, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨54, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨55, [(240,244),(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324)]⟩,
  ⟨56, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨57, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨58, [(224,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨59, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨60, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨61, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨63, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨64, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨65, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨66, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨67, [(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨68, [(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨69, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨70, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨71, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨72, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨73, [(176,184),(184,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨74, [(176,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨75, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨76, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨77, [(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨78, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨79, [(168,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨80, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨81, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨82, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨83, [(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,300)]⟩,
  ⟨84, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(168,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨87, [(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨88, [(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨89, [(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨90, [(196,200),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨91, [(200,204),(204,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨92, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨93, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨94, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨95, [(220,224),(224,228),(228,232)]⟩,
  ⟨97, [(168,172),(172,176),(176,180),(180,184),(184,188)]⟩,
  ⟨98, [(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200)]⟩,
  ⟨99, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨100, [(160,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨101, [(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨102, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨103, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨104, [(156,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨106, [(156,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨107, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨108, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨109, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨111, [(156,160),(160,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨113, [(160,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨115, [(160,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨116, [(160,164),(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(164,168),(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨120, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨121, [(168,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨125, [(176,192),(192,256),(256,264),(264,272)]⟩,
  ⟨126, [(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨127, [(180,184),(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨128, [(184,192),(192,256),(256,264),(264,272)]⟩,
  ⟨129, [(188,192),(192,256),(256,264),(264,272)]⟩,
  ⟨130, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨131, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨132, [(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨134, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨136, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨137, [(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨138, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨139, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨140, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨141, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256)]⟩,
  ⟨142, [(224,232),(232,240),(240,244),(244,248),(248,252)]⟩,
  ⟨143, [(228,232),(232,236),(236,240),(240,244)]⟩,
  ⟨148, [(220,224)]⟩,
  ⟨149, [(212,216),(216,224),(224,228)]⟩,
  ⟨150, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨151, [(200,208),(208,224),(224,232)]⟩,
  ⟨152, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨153, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨154, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨155, [(184,192),(192,208),(208,224),(224,232),(232,240)]⟩,
  ⟨156, [(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨157, [(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨158, [(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨159, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,240)]⟩,
  ⟨160, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨161, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨162, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨163, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨164, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨165, [(172,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨166, [(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨167, [(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨168, [(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨176, [(260,264),(264,268),(268,272)]⟩,
  ⟨177, [(256,260),(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨178, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨179, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨180, [(252,256),(256,260),(260,264),(264,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨181, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨182, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨183, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨184, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨185, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨186, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨187, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨188, [(248,252),(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨189, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨190, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨191, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨192, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨193, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨194, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨195, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨196, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨197, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨198, [(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨199, [(220,224),(224,228),(296,300),(300,304)]⟩,
  ⟨200, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨201, [(200,204),(204,208),(208,224),(224,232),(232,240)]⟩,
  ⟨202, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,256),(256,260)]⟩,
  ⟨209, [(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨211, [(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨212, [(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨213, [(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨214, [(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨215, [(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨216, [(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨217, [(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨218, [(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨219, [(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨220, [(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨221, [(104,108),(108,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨222, [(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨223, [(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296),(296,300)]⟩,
  ⟨224, [(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨225, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨226, [(84,86),(88,92),(92,96),(96,104),(104,112),(112,128),(128,192),(192,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨227, [(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨228, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨230, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨231, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨233, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(66,68),(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272)]⟩,
  ⟨239, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨242, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,256)]⟩,
  ⟨244, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨246, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨247, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨248, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨249, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨250, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨251, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨252, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨253, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨254, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨255, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds8 : cellGroups8.all (bandGoodHoist ⟨73728,77824⟩ (sq ⟨73728,77824⟩) (cube ⟨73728,77824⟩) 60 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted8 : bandsSorted (flattenGroups cellGroups8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount8 : 25992 ≤ countBands (flattenGroups cellGroups8) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups9 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(192,200),(200,208),(208,224),(224,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(184,186),(186,188),(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨3, [(182,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380)]⟩,
  ⟨4, [(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨5, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨6, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨8, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨10, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨11, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨12, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨13, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨14, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356),(356,360)]⟩,
  ⟨15, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨16, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352)]⟩,
  ⟨17, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨18, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨19, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340),(340,344)]⟩,
  ⟨20, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨21, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨22, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨23, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨24, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨25, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨26, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304)]⟩,
  ⟨27, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨28, [(180,182),(182,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨29, [(182,184),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨30, [(182,184),(184,188),(188,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨31, [(182,184),(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280),(280,284)]⟩,
  ⟨32, [(184,186),(186,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨33, [(186,188),(188,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨34, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨35, [(192,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨36, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨37, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨38, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨39, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨40, [(200,204),(204,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨41, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨42, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨43, [(208,212),(212,216),(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨44, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨53, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨54, [(260,264),(264,268),(268,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨55, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨56, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320)]⟩,
  ⟨57, [(240,244),(244,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨58, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨59, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨60, [(224,232),(232,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨61, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨62, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨63, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨64, [(208,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨65, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨66, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨67, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨68, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨69, [(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨70, [(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨71, [(186,188),(188,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨72, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨73, [(182,184),(184,192),(192,256),(256,288),(288,320),(320,328)]⟩,
  ⟨74, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨75, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨76, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨77, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,324)]⟩,
  ⟨78, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨79, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨80, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨81, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308),(308,312)]⟩,
  ⟨82, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨83, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304)]⟩,
  ⟨84, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,288),(288,296),(296,300)]⟩,
  ⟨85, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296)]⟩,
  ⟨86, [(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨87, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288)]⟩,
  ⟨88, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨89, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280)]⟩,
  ⟨90, [(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨91, [(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190),(200,204),(204,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨92, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨93, [(208,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨94, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨95, [(216,224),(224,232),(232,236),(236,240)]⟩,
  ⟨96, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(220,224),(224,228)]⟩,
  ⟨97, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188),(188,190)]⟩,
  ⟨98, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨99, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196)]⟩,
  ⟨100, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212),(212,216)]⟩,
  ⟨101, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,216),(216,220),(220,224)]⟩,
  ⟨102, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224),(224,228)]⟩,
  ⟨103, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨104, [(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨105, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨106, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨107, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨108, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨110, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨112, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨114, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨115, [(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨116, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨118, [(164,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨120, [(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨121, [(168,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨122, [(170,172),(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨126, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨127, [(182,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨128, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨129, [(186,188),(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨130, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨131, [(192,256),(256,264),(264,268)]⟩,
  ⟨132, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨133, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨134, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨135, [(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨136, [(204,208),(208,224),(224,240),(240,256),(256,264)]⟩,
  ⟨137, [(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨138, [(208,224),(224,240),(240,248),(248,256),(256,260),(260,264)]⟩,
  ⟨139, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨140, [(216,224),(224,240),(240,248),(248,252),(252,256),(256,260)]⟩,
  ⟨141, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256)]⟩,
  ⟨142, [(224,232),(232,240),(240,244),(244,248),(248,252)]⟩,
  ⟨143, [(228,232),(232,236),(236,240),(240,244),(244,248)]⟩,
  ⟨149, [(216,220),(220,224),(224,228)]⟩,
  ⟨150, [(208,212),(212,216),(216,224),(224,228)]⟩,
  ⟨151, [(200,204),(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨152, [(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨153, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨154, [(184,186),(186,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨155, [(180,182),(182,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨156, [(178,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨157, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨158, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨159, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨160, [(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240)]⟩,
  ⟨161, [(166,168),(168,172),(172,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨162, [(164,166),(166,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨163, [(164,168),(168,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨164, [(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,232)]⟩,
  ⟨165, [(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨166, [(162,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,228)]⟩,
  ⟨167, [(162,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,216),(216,220)]⟩,
  ⟨168, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216)]⟩,
  ⟨169, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨170, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨171, [(176,178),(178,180),(180,182),(182,184),(184,186),(186,188)]⟩,
  ⟨179, [(264,268),(268,272),(272,276)]⟩,
  ⟨180, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨181, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨182, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨183, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨184, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292)]⟩,
  ⟨185, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨186, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨187, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨188, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨189, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨190, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨191, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨192, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨193, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨194, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨195, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨196, [(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨197, [(288,292),(292,296),(296,300)]⟩,
  ⟨200, [(216,220),(220,224),(224,228)]⟩,
  ⟨201, [(204,208),(208,216),(216,224),(224,232),(232,236)]⟩,
  ⟨202, [(196,200),(200,208),(208,224),(224,240)]⟩,
  ⟨203, [(186,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨204, [(180,182),(182,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨205, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨206, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨207, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨208, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨209, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(148,150),(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨211, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨212, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨213, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(130,132),(132,136),(136,140),(140,144),(144,152),(152,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨215, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨216, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨217, [(116,118),(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨218, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨219, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨220, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨221, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨222, [(96,98),(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨223, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨224, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨225, [(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨226, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(82,84),(84,88),(88,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨230, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨231, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨233, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨235, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨236, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨237, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨238, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨239, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨240, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨242, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨243, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨244, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨245, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨246, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨247, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨248, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨249, [(54,56),(56,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨250, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨251, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,176),(176,192),(192,208),(208,212),(212,216),(220,224),(224,228)]⟩,
  ⟨252, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨253, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨254, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨255, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds9 : cellGroups9.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 52 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted9 : bandsSorted (flattenGroups cellGroups9) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount9 : 25992 ≤ countBands (flattenGroups cellGroups9) := by decide +kernel

set_option maxRecDepth 60000 in
def cellGroups10 : List (ℕ × List (ℕ × ℕ)) := [
  ⟨0, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨1, [(188,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,376),(376,380),(380,384)]⟩,
  ⟨2, [(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨3, [(180,182),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376),(376,380)]⟩,
  ⟨4, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨5, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨6, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,368),(368,372),(372,376)]⟩,
  ⟨7, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨8, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368),(368,372)]⟩,
  ⟨9, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,360),(360,364),(364,368)]⟩,
  ⟨10, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨11, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,336),(336,344),(344,352),(352,356),(356,360),(360,364)]⟩,
  ⟨12, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,352),(352,356),(356,360)]⟩,
  ⟨13, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨14, [(168,170),(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,344),(344,348),(348,352),(352,356)]⟩,
  ⟨15, [(170,172),(172,176),(176,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348),(348,352)]⟩,
  ⟨16, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328),(328,336),(336,340),(340,344),(344,348)]⟩,
  ⟨17, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,336),(336,340),(340,344)]⟩,
  ⟨18, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336),(336,340)]⟩,
  ⟨19, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320),(320,328),(328,332),(332,336)]⟩,
  ⟨20, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨21, [(174,176),(176,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324),(324,328)]⟩,
  ⟨22, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨23, [(176,178),(178,180),(180,184),(184,192),(192,256),(256,272),(272,288),(288,296),(296,304),(304,308),(308,312),(312,316)]⟩,
  ⟨24, [(178,180),(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,296),(296,300),(300,304),(304,308)]⟩,
  ⟨25, [(180,184),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨26, [(180,182),(184,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨27, [(180,182),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨28, [(180,182),(184,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨29, [(184,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨30, [(184,188),(188,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨31, [(188,192),(192,256),(256,264),(264,272),(272,276),(276,280)]⟩,
  ⟨32, [(188,192),(192,256),(256,264),(264,268),(268,272),(272,276)]⟩,
  ⟨33, [(188,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨34, [(192,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨35, [(192,200),(200,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨36, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨37, [(196,200),(200,208),(208,224),(224,240),(240,248),(248,256)]⟩,
  ⟨38, [(200,208),(208,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨39, [(200,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨40, [(204,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨41, [(204,208),(208,224),(224,240),(240,244)]⟩,
  ⟨42, [(208,216),(216,224),(224,232),(232,240)]⟩,
  ⟨43, [(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨44, [(220,224),(224,228)]⟩,
  ⟨51, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨52, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308),(308,312)]⟩,
  ⟨53, [(256,260),(260,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,308),(308,312),(312,316),(316,320)]⟩,
  ⟨54, [(248,252),(252,256),(256,264),(264,272),(272,280),(280,288),(288,296),(296,304),(304,312),(312,316),(316,320),(320,324)]⟩,
  ⟨55, [(244,248),(248,256),(256,264),(264,272),(272,288),(288,296),(296,304),(304,312),(312,320),(320,324)]⟩,
  ⟨56, [(236,240),(240,248),(248,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328)]⟩,
  ⟨57, [(232,240),(240,256),(256,272),(272,288),(288,304),(304,312),(312,320),(320,324),(324,328),(328,332)]⟩,
  ⟨58, [(228,232),(232,240),(240,256),(256,272),(272,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨59, [(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332)]⟩,
  ⟨60, [(220,224),(224,240),(240,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨61, [(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,332),(332,336)]⟩,
  ⟨62, [(212,216),(216,224),(224,256),(256,288),(288,304),(304,320),(320,328),(328,336)]⟩,
  ⟨63, [(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨64, [(204,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨65, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨66, [(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨67, [(196,200),(200,208),(208,224),(224,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨68, [(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨69, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,336)]⟩,
  ⟨70, [(188,192),(192,256),(256,288),(288,320),(320,328),(328,332),(332,336)]⟩,
  ⟨71, [(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨72, [(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨73, [(178,180),(180,184),(184,192),(192,256),(256,288),(288,320),(320,328),(328,332)]⟩,
  ⟨74, [(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,328)]⟩,
  ⟨75, [(172,174),(174,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324),(324,328)]⟩,
  ⟨76, [(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,320),(320,324)]⟩,
  ⟨77, [(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,320)]⟩,
  ⟨78, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316),(316,320)]⟩,
  ⟨79, [(166,168),(168,170),(170,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312),(312,316)]⟩,
  ⟨80, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,312)]⟩,
  ⟨81, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,304),(304,308)]⟩,
  ⟨82, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,256),(256,288),(288,296),(296,304),(304,308)]⟩,
  ⟨83, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,256),(256,288),(288,296),(296,300),(300,304)]⟩,
  ⟨84, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,296),(296,300)]⟩,
  ⟨85, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,224),(224,256),(256,272),(272,288),(288,292),(292,296)]⟩,
  ⟨86, [(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,224),(224,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨87, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,184),(184,188),(188,192),(192,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨88, [(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(184,188),(188,192),(192,196),(196,200),(200,208),(208,224),(224,256),(256,272),(272,280),(280,284)]⟩,
  ⟨89, [(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(180,182),(192,196),(196,200),(200,208),(208,224),(224,256),(256,264),(264,272),(272,276)]⟩,
  ⟨90, [(174,176),(176,178),(178,180),(180,182),(200,208),(208,224),(224,240),(240,256),(256,264),(264,268),(268,272)]⟩,
  ⟨91, [(204,208),(208,224),(224,240),(240,256),(256,264),(264,268)]⟩,
  ⟨92, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨93, [(212,216),(216,224),(224,240),(240,248),(248,252)]⟩,
  ⟨94, [(216,224),(224,232),(232,240),(240,244)]⟩,
  ⟨95, [(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180),(220,224),(224,228),(228,232)]⟩,
  ⟨96, [(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨97, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,174),(174,176),(176,178),(178,180)]⟩,
  ⟨98, [(158,160),(160,162),(162,164),(164,166),(166,168),(168,170),(170,172),(172,176),(176,180),(180,184),(184,188),(188,192)]⟩,
  ⟨99, [(156,158),(158,160),(160,162),(162,164),(164,166),(166,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204),(204,208),(208,212)]⟩,
  ⟨100, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,208),(208,212),(212,216),(216,220)]⟩,
  ⟨101, [(156,158),(158,160),(160,162),(162,164),(164,168),(168,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,216),(216,224)]⟩,
  ⟨102, [(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,224),(224,228)]⟩,
  ⟨103, [(156,158),(158,160),(160,164),(164,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨104, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨105, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨106, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨107, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240)]⟩,
  ⟨108, [(156,158),(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,244)]⟩,
  ⟨109, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨110, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248)]⟩,
  ⟨111, [(158,160),(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨112, [(160,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨113, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨114, [(160,162),(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨115, [(162,164),(164,168),(168,176),(176,192),(192,256)]⟩,
  ⟨116, [(162,164),(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨117, [(164,168),(168,176),(176,192),(192,256),(256,260)]⟩,
  ⟨118, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨119, [(166,168),(168,176),(176,192),(192,256),(256,264)]⟩,
  ⟨120, [(168,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨121, [(170,172),(172,176),(176,192),(192,256),(256,264)]⟩,
  ⟨122, [(172,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨123, [(174,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨124, [(178,180),(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨125, [(180,184),(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨126, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨127, [(184,192),(192,256),(256,264),(264,268)]⟩,
  ⟨128, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨129, [(188,192),(192,256),(256,264),(264,268)]⟩,
  ⟨130, [(192,256),(256,264),(264,268)]⟩,
  ⟨131, [(192,256),(256,264),(264,268)]⟩,
  ⟨132, [(196,200),(200,208),(208,224),(224,256),(256,264),(264,268)]⟩,
  ⟨133, [(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨134, [(200,208),(208,224),(224,256),(256,264)]⟩,
  ⟨135, [(204,208),(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨136, [(208,224),(224,240),(240,256),(256,260),(260,264)]⟩,
  ⟨137, [(208,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨138, [(212,216),(216,224),(224,240),(240,248),(248,256),(256,260)]⟩,
  ⟨139, [(216,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨140, [(220,224),(224,232),(232,240),(240,248),(248,252),(252,256)]⟩,
  ⟨141, [(220,224),(224,232),(232,240),(240,244),(244,248),(248,252)]⟩,
  ⟨142, [(228,232),(232,236),(236,240),(240,244)]⟩,
  ⟨148, [(220,224)]⟩,
  ⟨149, [(212,216),(216,224),(224,228)]⟩,
  ⟨150, [(204,208),(208,216),(216,224),(224,232)]⟩,
  ⟨151, [(196,200),(200,208),(208,216),(216,224),(224,232)]⟩,
  ⟨152, [(192,196),(196,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨153, [(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨154, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,232),(232,236)]⟩,
  ⟨155, [(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨156, [(176,178),(178,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨157, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,232),(232,240)]⟩,
  ⟨158, [(172,174),(174,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨159, [(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236),(236,240)]⟩,
  ⟨160, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨161, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨162, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨163, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,232)]⟩,
  ⟨164, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,228)]⟩,
  ⟨165, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,208),(208,216),(216,224)]⟩,
  ⟨166, [(166,168),(168,172),(172,176),(176,184),(184,192),(192,200),(200,208),(208,216),(216,220)]⟩,
  ⟨167, [(168,170),(170,172),(172,176),(176,180),(180,184),(184,192),(192,200),(200,208),(208,212)]⟩,
  ⟨168, [(172,174),(174,176),(176,180),(180,184),(184,188),(188,192),(192,196),(196,200),(200,204)]⟩,
  ⟨169, [(178,180)]⟩,
  ⟨176, [(264,268),(268,272)]⟩,
  ⟨177, [(260,264),(264,268),(268,272),(272,276)]⟩,
  ⟨178, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280)]⟩,
  ⟨179, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284)]⟩,
  ⟨180, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨181, [(252,256),(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288)]⟩,
  ⟨182, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨183, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨184, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296)]⟩,
  ⟨185, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,284),(284,288),(288,292),(292,296),(296,300)]⟩,
  ⟨186, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨187, [(252,256),(256,260),(260,264),(264,272),(272,280),(280,288),(288,292),(292,296),(296,300)]⟩,
  ⟨188, [(256,260),(260,264),(264,268),(268,272),(272,280),(280,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨189, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨190, [(256,260),(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨191, [(260,264),(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨192, [(264,268),(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨193, [(268,272),(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304),(304,308)]⟩,
  ⟨194, [(272,276),(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨195, [(276,280),(280,284),(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨196, [(284,288),(288,292),(292,296),(296,300),(300,304)]⟩,
  ⟨197, [(292,296),(296,300)]⟩,
  ⟨199, [(220,224),(224,228)]⟩,
  ⟨200, [(208,212),(212,216),(216,224),(224,232),(232,236)]⟩,
  ⟨201, [(196,200),(200,204),(204,208),(208,224),(224,240)]⟩,
  ⟨202, [(192,196),(196,200),(200,208),(208,224),(224,240),(240,244)]⟩,
  ⟨203, [(184,188),(188,192),(192,200),(200,208),(208,224),(224,240),(240,244),(244,248)]⟩,
  ⟨204, [(174,176),(176,180),(180,184),(184,192),(192,208),(208,224),(224,240),(240,248)]⟩,
  ⟨205, [(168,170),(170,172),(172,176),(176,184),(184,192),(192,208),(208,224),(224,240),(240,248),(248,252)]⟩,
  ⟨206, [(164,166),(166,168),(168,172),(172,176),(176,184),(184,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩,
  ⟨207, [(158,160),(160,162),(162,164),(164,168),(168,176),(176,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨208, [(154,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨209, [(150,152),(152,156),(156,160),(160,168),(168,176),(176,192),(192,224),(224,256),(256,260)]⟩,
  ⟨210, [(144,146),(146,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,260),(260,264)]⟩,
  ⟨211, [(140,142),(142,144),(144,148),(148,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268)]⟩,
  ⟨212, [(134,136),(136,138),(138,140),(140,144),(144,152),(152,160),(160,176),(176,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨213, [(130,132),(132,136),(136,140),(140,144),(144,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨214, [(126,128),(128,132),(132,136),(136,144),(144,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨215, [(122,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨216, [(118,120),(120,124),(124,128),(128,136),(136,144),(144,160),(160,192),(192,256),(256,272),(272,276),(276,280),(280,284)]⟩,
  ⟨217, [(112,114),(114,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨218, [(108,110),(110,112),(112,116),(116,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨219, [(104,106),(106,108),(108,112),(112,120),(120,128),(128,144),(144,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨220, [(100,102),(102,104),(104,108),(108,112),(112,120),(120,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284),(284,288),(288,292)]⟩,
  ⟨221, [(98,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨222, [(94,96),(96,100),(100,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨223, [(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨224, [(86,88),(88,90),(90,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨225, [(84,86),(86,88),(88,92),(92,96),(96,104),(104,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,288),(288,292),(292,296)]⟩,
  ⟨226, [(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨227, [(78,80),(80,82),(82,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨228, [(76,78),(78,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288),(288,292)]⟩,
  ⟨229, [(74,76),(76,80),(80,84),(84,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,288)]⟩,
  ⟨230, [(72,74),(74,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨231, [(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,192),(192,256),(256,272),(272,280),(280,284),(284,288)]⟩,
  ⟨232, [(68,70),(70,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨233, [(66,68),(68,72),(72,76),(76,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280),(280,284)]⟩,
  ⟨234, [(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,280)]⟩,
  ⟨235, [(62,64),(64,66),(66,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276),(276,280)]⟩,
  ⟨236, [(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,272),(272,276)]⟩,
  ⟨237, [(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,272),(272,276)]⟩,
  ⟨238, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268),(268,272)]⟩,
  ⟨239, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264),(264,268)]⟩,
  ⟨240, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,264)]⟩,
  ⟨241, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260),(260,264)]⟩,
  ⟨242, [(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,256),(256,260)]⟩,
  ⟨243, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,256)]⟩,
  ⟨244, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨245, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,248)]⟩,
  ⟨246, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,240),(240,244)]⟩,
  ⟨247, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232),(232,236)]⟩,
  ⟨248, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,224),(224,232)]⟩,
  ⟨249, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,160),(160,192),(192,208),(208,216)]⟩,
  ⟨250, [(54,56),(56,58),(58,60),(60,64),(64,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,212),(212,216)]⟩,
  ⟨251, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,232),(232,236)]⟩,
  ⟨252, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,208),(208,224),(224,240)]⟩,
  ⟨253, [(56,58),(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,244),(244,248)]⟩,
  ⟨254, [(58,60),(60,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252)]⟩,
  ⟨255, [(58,60),(60,62),(62,64),(64,68),(68,72),(72,80),(80,88),(88,96),(96,112),(112,128),(128,144),(144,160),(160,176),(176,192),(192,224),(224,240),(240,248),(248,252),(252,256)]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellBounds10 : cellGroups10.all (bandGoodHoist ⟨77824,81920⟩ (sq ⟨77824,81920⟩) (cube ⟨77824,81920⟩) 60 280 4 8) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellSorted10 : bandsSorted (flattenGroups cellGroups10) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cellCount10 : 25992 ≤ countBands (flattenGroups cellGroups10) := by decide +kernel

end EHP.Certificates.QuinticMidpoint
open EHP.Certificates EHP.Certificates.QuinticMidpoint EHP.Certificates.QuinticSineGrid Set
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro α ha β hb f hf
  by_cases hcut0 : β ≤ ((272:ℝ)*(Real.pi/512))
  · have hL0 : β ∈ Icc ((256:ℝ)*(Real.pi/512)) ((272:ℝ)*(Real.pi/512)) := ⟨hb.1,hcut0⟩
    by_cases hcut1 : α ≤ ((56:ℝ)*(Real.pi/512))
    · have hL1 : α ∈ Icc ((48:ℝ)*(Real.pi/512)) ((56:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut1⟩
      by_cases hcut2 : f ≤ ((73728:ℝ)/65536)
      · have hL2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 52| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL1.1,hL1.2]
        have B : |β-angle 264| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 52 264 4 8 69632 73728 α β f A B F cellGroups0 cellBounds0 cellSorted0 cellCount0
      · have hR2 : f ∈ Icc ((73728:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((77824:ℝ)/65536)
        · have hL3 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 52| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have B : |β-angle 264| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 52 264 4 8 73728 77824 α β f A B F cellGroups1 cellBounds1 cellSorted1 cellCount1
        · have hR3 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 52| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL1.1,hL1.2]
          have B : |β-angle 264| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 52 264 4 8 77824 81920 α β f A B F cellGroups2 cellBounds2 cellSorted2 cellCount2
    · have hR1 : α ∈ Icc ((56:ℝ)*(Real.pi/512)) ((64:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,ha.2⟩
      by_cases hcut2 : f ≤ ((73728:ℝ)/65536)
      · have hL2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hf.1,hcut2⟩
        have A : |α-angle 60| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR1.1,hR1.2]
        have B : |β-angle 264| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL0.1,hL0.2]
        have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 60 264 4 8 69632 73728 α β f A B F cellGroups3 cellBounds3 cellSorted3 cellCount3
      · have hR2 : f ∈ Icc ((73728:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hf.2⟩
        by_cases hcut3 : f ≤ ((77824:ℝ)/65536)
        · have hL3 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hR2.1,hcut3⟩
          have A : |α-angle 60| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have B : |β-angle 264| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hL3.1,hL3.2]
          exact witness_of_grouped_bands 60 264 4 8 73728 77824 α β f A B F cellGroups4 cellBounds4 cellSorted4 cellCount4
        · have hR3 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have A : |α-angle 60| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR1.1,hR1.2]
          have B : |β-angle 264| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL0.1,hL0.2]
          have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR3.1,hR3.2]
          exact witness_of_grouped_bands 60 264 4 8 77824 81920 α β f A B F cellGroups5 cellBounds5 cellSorted5 cellCount5
  · have hR0 : β ∈ Icc ((272:ℝ)*(Real.pi/512)) ((288:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,hb.2⟩
    by_cases hcut1 : f ≤ ((77824:ℝ)/65536)
    · have hL1 : f ∈ Icc ((69632:ℝ)/65536) ((77824:ℝ)/65536) := ⟨hf.1,hcut1⟩
      by_cases hcut2 : f ≤ ((73728:ℝ)/65536)
      · have hL2 : f ∈ Icc ((69632:ℝ)/65536) ((73728:ℝ)/65536) := ⟨hL1.1,hcut2⟩
        have A : |α-angle 56| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [ha.1,ha.2]
        have B : |β-angle 280| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨69632,73728⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hL2.1,hL2.2]
        exact witness_of_grouped_bands 56 280 8 8 69632 73728 α β f A B F cellGroups6 cellBounds6 cellSorted6 cellCount6
      · have hR2 : f ∈ Icc ((73728:ℝ)/65536) ((77824:ℝ)/65536) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : α ≤ ((56:ℝ)*(Real.pi/512))
        · have hL3 : α ∈ Icc ((48:ℝ)*(Real.pi/512)) ((56:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut3⟩
          have A : |α-angle 52| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hL3.1,hL3.2]
          have B : |β-angle 280| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 52 280 4 8 73728 77824 α β f A B F cellGroups7 cellBounds7 cellSorted7 cellCount7
        · have hR3 : α ∈ Icc ((56:ℝ)*(Real.pi/512)) ((64:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut3).le,ha.2⟩
          have A : |α-angle 60| ≤ angle 4 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR3.1,hR3.2]
          have B : |β-angle 280| ≤ angle 8 := by
            rw [abs_le]
            unfold angle
            constructor <;> linarith only [hR0.1,hR0.2]
          have F : (⟨73728,77824⟩:IntSpan).Contains ((S:ℝ)*f) := by
            constructor <;> norm_num [S] <;> linarith only [hR2.1,hR2.2]
          exact witness_of_grouped_bands 60 280 4 8 73728 77824 α β f A B F cellGroups8 cellBounds8 cellSorted8 cellCount8
    · have hR1 : f ∈ Icc ((77824:ℝ)/65536) ((81920:ℝ)/65536) := ⟨(lt_of_not_ge hcut1).le,hf.2⟩
      by_cases hcut2 : α ≤ ((56:ℝ)*(Real.pi/512))
      · have hL2 : α ∈ Icc ((48:ℝ)*(Real.pi/512)) ((56:ℝ)*(Real.pi/512)) := ⟨ha.1,hcut2⟩
        have A : |α-angle 52| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hL2.1,hL2.2]
        have B : |β-angle 280| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 52 280 4 8 77824 81920 α β f A B F cellGroups9 cellBounds9 cellSorted9 cellCount9
      · have hR2 : α ∈ Icc ((56:ℝ)*(Real.pi/512)) ((64:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut2).le,ha.2⟩
        have A : |α-angle 60| ≤ angle 4 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR2.1,hR2.2]
        have B : |β-angle 280| ≤ angle 8 := by
          rw [abs_le]
          unfold angle
          constructor <;> linarith only [hR0.1,hR0.2]
        have F : (⟨77824,81920⟩:IntSpan).Contains ((S:ℝ)*f) := by
          constructor <;> norm_num [S] <;> linarith only [hR1.1,hR1.2]
        exact witness_of_grouped_bands 60 280 4 8 77824 81920 α β f A B F cellGroups10 cellBounds10 cellSorted10 cellCount10
