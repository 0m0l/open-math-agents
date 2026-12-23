import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.lean (LTS 807173e). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/807173eab13862b94ac21a65b6f4527fabbbc49a/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.lean (via LTS Wiki)

/-!
Quintic integral bound, all 128 phase cells.

The analytic transfer lemmas, certified sine grid, Bernstein test and strip
integration below are adapted from @bigdegenenergy, PR #280360.
Source: https://github.com/lefttosolve2/open-math-agents/pull/280360
Git blob 93087c67ef0e1bde2b890d5fcb049ca41612a702.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP
def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6


def cubicEvenSlice (n α f θ h : ℝ) : ℝ :=
  4/27*Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))^3 +
  h^2*((f*Real.sin (2*θ))^2-4/3*(f*Real.sin ((n-2)*θ+α))^2) +
  4*h^4*f*Real.cos (2*θ)-4*h^6


end EHP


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
    simp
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

structure Band where
  lo : ℕ
  hi : ℕ
  deriving Inhabited

structure Column where
  slopeEnd : ℕ
  bands : List Band
  deriving Inhabited

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.eval (p : Cubic) (t : ℤ) : ℤ := p.a+t*(p.b+t*(p.c+t*p.d))
def Cubic.deriv (p : Cubic) (t : ℤ) : ℤ := p.b+t*(2*p.c+3*p.d*t)

/-- The four Bernstein coefficients multiplied by three. The polynomial's
argument is the square of the height in grid units. -/
def Cubic.positive (p : Cubic) (w : Band) : Bool :=
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  let v := 3*p.eval l
  let u := 3*p.eval r
  decide (0<v ∧ 0<v+(r-l)*p.deriv l ∧ 0<u-(r-l)*p.deriv r ∧ 0<u)

structure Vertex where
  poly : Cubic
  slopeLo : ℤ

def scale : ℤ := 27*65536^4*60000

def vertex (samples : ℕ→ℤ) (i k : ℕ) : Vertex :=
  let y := QuinticSineGrid.span samples (5*k+2*i)
  let j := QuinticSineGrid.span samples (3*k+2*i)
  let z := QuinticSineGrid.span samples (2*k)
  let c := QuinticSineGrid.span samples (2*k+256)
  let j₂ := j.square
  let a₀ := 4*60000*(y.mul (j.mul j₂)).lo-12*27*65536^4
  let a₁ := 9*65536^2*60000*(3*z.square.lo-4*j₂.hi)-30*27*65536^4
  let a₂ := 4*27*65536^3*60000*c.lo-5*27*65536^4
  ⟨⟨a₀*512^6,a₁*512^4,a₂*512^2,-4*scale⟩,(y.mul j).lo⟩

def vertices (samples : ℕ→ℤ) (i k : ℕ) : List Vertex :=
  [vertex samples i k,vertex samples (i+1) k,vertex samples i (k+1),vertex samples (i+1) (k+1)]

def Vertex.slopeCheck (v : Vertex) (m : ℕ) : Bool :=
  decide (7500*65536^2*(m:ℤ)^2 < 512^2*(2500*v.slopeLo-65536^2))

def bandsCheck (vs : List Vertex) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws =>
    decide (prev ≤ w.lo ∧ w.lo<w.hi) && vs.all (fun v=>v.poly.positive w) && bandsCheck vs w.hi ws

def columnCheck (samples : ℕ→ℤ) (i k : ℕ) (c : Column) : Bool :=
  let vs := vertices samples i k
  (c.slopeEnd==0 || vs.all (fun v=>v.slopeCheck c.slopeEnd)) && bandsCheck vs 0 c.bands

def blockCheck (samples : ℕ→ℤ) (i k : ℕ) : List Column → Bool
  | [] => true
  | c :: cs => columnCheck samples i k c && blockCheck samples i (k+1) cs

def bandUnits (ws : List Band) := (ws.map (fun w=>w.hi-w.lo)).sum
def columnUnits (c : Column) := c.slopeEnd + bandUnits c.bands
def blockUnits (cs : List Column) := (cs.map columnUnits).sum

/-- Each leaf checks adjacent angular columns; joins concatenate contiguous
segments and add their independently certified amounts of area. -/
inductive Segment (samples : ℕ→ℤ) (i : ℕ) : ℕ→ℕ→ℕ→Prop where
  | checked (k n u : ℕ) (cs : List Column) (ok : blockCheck samples i k cs=true)
      (endpoint : k+cs.length=n) (width : blockUnits cs=u) : Segment samples i k n u
  | join {k m n u v : ℕ} : Segment samples i k m u → Segment samples i m n v →
      Segment samples i k n (u+v)

end EHP.Certificates.QuinticPaired

noncomputable section
open Set
namespace EHP.Certificates.QuinticPaired

def Cubic.value (p : Cubic) (t : ℝ) : ℝ := p.a+t*(p.b+t*(p.c+t*p.d))
def Cubic.slope (p : Cubic) (t : ℝ) : ℝ := p.b+t*(2*p.c+3*p.d*t)

private theorem cast_eval (p : Cubic) (l : ℤ) : ((p.eval l:ℤ):ℝ)=p.value l := by
  simp [Cubic.eval,Cubic.value]

private theorem cast_deriv (p : Cubic) (l : ℤ) : ((p.deriv l:ℤ):ℝ)=p.slope l := by
  simp [Cubic.deriv,Cubic.slope]

/-- A positive Bernstein expansion certifies the whole interval, including
both endpoints. -/
theorem Cubic.positive_sound (p : Cubic) (w : Band) (hw : w.lo<w.hi)
    (hp : p.positive w=true) {x : ℝ} (hx : x∈Icc ((w.lo:ℝ)^2) ((w.hi:ℝ)^2)) :
    0<p.value x := by
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  have hv : 0<3*p.eval l ∧ 0<3*p.eval l+(r-l)*p.deriv l ∧
      0<3*p.eval r-(r-l)*p.deriv r ∧ 0<3*p.eval r := of_decide_eq_true hp
  have H : 0<3*p.value (l:ℝ) ∧ 0<3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ) ∧
      0<3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ) ∧ 0<3*p.value (r:ℝ) := by
    simp only [←cast_eval,←cast_deriv]
    exact_mod_cast hv
  have hx' : x∈Icc (l:ℝ) (r:ℝ) := by simpa only [l,r,Int.cast_pow,Int.cast_natCast] using hx
  have hrl : (l:ℝ)<r := by
    simp only [l,r,Int.cast_pow,Int.cast_natCast]
    exact pow_lt_pow_left₀ (by exact_mod_cast hw) (by positivity) (by decide)
  rcases H with ⟨v₀,v₁,v₂,v₃⟩
  rcases hx'.2.lt_or_eq with hr | rfl
  · have hu := sub_pos.mpr hr
    have ht := sub_nonneg.mpr hx'.1
    have V : 0 < 3*p.value (l:ℝ)*((r:ℝ)-x)^3 +
        3*(3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ))*((r:ℝ)-x)^2*(x-l) +
        3*(3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ))*((r:ℝ)-x)*(x-l)^2 +
        3*p.value (r:ℝ)*(x-l)^3 := by positivity
    have he : 3*((r:ℝ)-l)^3*p.value x =
        3*p.value (l:ℝ)*((r:ℝ)-x)^3 +
        3*(3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ))*((r:ℝ)-x)^2*(x-l) +
        3*(3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ))*((r:ℝ)-x)*(x-l)^2 +
        3*p.value (r:ℝ)*(x-l)^3 := by
      simp only [Cubic.slope,Cubic.value]; ring
    rw [←he] at V
    by_contra! hn
    exact V.not_ge (mul_nonpos_of_nonneg_of_nonpos (by have := sub_pos.mpr hrl; positivity) hn)
  · linarith only [v₃]

end EHP.Certificates.QuinticPaired


noncomputable section

namespace EHP

/-- A one-sided second-derivative bound controls the error of linear
interpolation on the entire interval, not only at sampled points. -/
theorem interpolation_lower_bound (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a  ≤  b) (hM : 0  ≤  M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x  ≤  M) :
    (1 - t) * f a + t * f b - M * (b - a) ^ 2 / 8  ≤
      f ((1 - t) * a + t * b) := by
  let g : ℝ → ℝ := fun x => M / 2 * x ^ 2 - f x
  have hgcont : ContinuousOn g (Set.Icc a b) :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousOn).sub hc
  have hg : ConvexOn ℝ (Set.Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hgcont
      (f' := fun x => M * x - f₁ x) (f'' := fun x => M - f₂ x)
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      have hd := (((hasDerivAt_id x).fun_pow 2).const_mul (M / 2)).fun_sub (h₁ x hx')
      have hd' : HasDerivAt g (M * x - f₁ x) x := by
        convert hd using 1 <;> first | rfl | (simp only [id_eq]; ring)
      exact hd'.hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id x).const_mul M).fun_sub (h₂ x hx')).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      exact sub_nonneg.mpr (hbound x hx')
  have hchord := hg.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = (1 : ℝ))
  simp only [smul_eq_mul, g] at hchord
  have herr : 0  ≤  M * (b - a) ^ 2 * (2 * t - 1) ^ 2 :=
    mul_nonneg (mul_nonneg hM (sq_nonneg _)) (sq_nonneg _)
  nlinarith [hchord, herr]

theorem positive_on_interval_of_endpoint_bounds (f f₁ f₂ : ℝ → ℝ) (a b M m : ℝ)
    (hab : a < b) (hM : 0  ≤  M)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x  ≤  M)
    (ha : m  ≤  f a) (hb : m  ≤  f b) (hm : M * (b - a) ^ 2 / 8 < m) :
    ∀ x ∈ Set.Icc a b, 0 < f x := by
  intro x hx
  let t := (x - a) / (b - a)
  have hwidth : 0 < b - a := sub_pos.mpr hab
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hwidth.le, ?_⟩
    exact (div_le_one hwidth).mpr (by linarith [hx.2])
  have heq : (1 - t) * a + t * b = x := by
    dsimp [t]
    field_simp
    ring
  have hlower := interpolation_lower_bound f f₁ f₂ a b M t hab.le hM ht hc h₁ h₂ hbound
  rw [heq] at hlower
  have hweights : m  ≤  (1 - t) * f a + t * f b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]
  linarith

end EHP


noncomputable section

namespace EHP

/-- Global bounds with explicit first and second derivatives. These
witnesses make the interpolation error depend on analytic proofs. -/
def HasSecondBounds (f : ℝ → ℝ) (A B C : ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ,
    (∀ x, HasDerivAt f (f₁ x) x) ∧ (∀ x, HasDerivAt f₁ (f₂ x) x) ∧
    ∀ x, |f x|  ≤  A ∧ |f₁ x|  ≤  B ∧ |f₂ x|  ≤  C

theorem HasSecondBounds.nonneg {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) : 0  ≤  A ∧ 0  ≤  B ∧ 0  ≤  C := by
  obtain ⟨f₁, f₂, _, _, hb⟩ := hf
  exact ⟨(abs_nonneg _).trans (hb 0).1,
    (abs_nonneg _).trans (hb 0).2.1, (abs_nonneg _).trans (hb 0).2.2⟩

theorem HasSecondBounds.mono {f : ℝ → ℝ} {A B C A' B' C' : ℝ}
    (hf : HasSecondBounds f A B C) (hA : A  ≤  A') (hB : B  ≤  B') (hC : C  ≤  C') :
    HasSecondBounds f A' B' C' := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact ⟨f₁, f₂, h₁, h₂, fun x => ⟨(hb x).1.trans hA, (hb x).2.1.trans hB,
    (hb x).2.2.trans hC⟩⟩

theorem HasSecondBounds.add {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x + g x) (A + D) (B + E) (C + F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x + g₁ x, fun x => f₂ x + g₂ x,
    fun x => (hf₁ x).fun_add (hg₁ x), fun x => (hf₂ x).fun_add (hg₂ x), ?_⟩
  intro x
  exact ⟨(abs_add_le _ _).trans (add_le_add (hfb x).1 (hgb x).1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.1 (hgb x).2.1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.2 (hgb x).2.2)⟩

theorem HasSecondBounds.const_mul {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (c : ℝ) :
    HasSecondBounds (fun x => c * f x) (|c| * A) (|c| * B) (|c| * C) := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  refine ⟨fun x => c * f₁ x, fun x => c * f₂ x,
    fun x => (h₁ x).const_mul c, fun x => (h₂ x).const_mul c, ?_⟩
  intro x
  simp only [abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hb x).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.2 (abs_nonneg _)⟩

theorem HasSecondBounds.mul {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x * g x) (A * D) (B * D + A * E)
      (C * D + 2 * B * E + A * F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x * g x + f x * g₁ x,
    fun x => (f₂ x * g x + f₁ x * g₁ x) + (f₁ x * g₁ x + f x * g₂ x),
    fun x => (hf₁ x).fun_mul (hg₁ x),
    fun x => ((hf₂ x).fun_mul (hg₁ x)).fun_add ((hf₁ x).fun_mul (hg₂ x)), ?_⟩
  intro x
  have hm {a b A B : ℝ} (ha : |a|  ≤  A) (hb : |b|  ≤  B) : |a * b|  ≤  A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine ⟨hm (hfb x).1 (hgb x).1, ?_, ?_⟩
  · exact (abs_add_le _ _).trans
      (add_le_add (hm (hfb x).2.1 (hgb x).1) (hm (hfb x).1 (hgb x).2.1))
  · calc
      _  ≤  (|f₂ x * g x| + |f₁ x * g₁ x|) + (|f₁ x * g₁ x| + |f x * g₂ x|) :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _  ≤  (C * D + B * E) + (B * E + A * F) :=
        add_le_add (add_le_add (hm (hfb x).2.2 (hgb x).1) (hm (hfb x).2.1 (hgb x).2.1))
          (add_le_add (hm (hfb x).2.1 (hgb x).2.1) (hm (hfb x).1 (hgb x).2.2))
      _ = _ := by ring

theorem hasSecondBounds_const (c : ℝ) : HasSecondBounds (fun _ : ℝ => c) |c| 0 0 := by
  exact ⟨fun _ => 0, fun _ => 0, fun _ => hasDerivAt_const _ _,
    fun _ => hasDerivAt_const _ _, fun _ => by simp⟩

theorem hasSecondBounds_sin_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.sin (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.cos (k * x + b), fun x => -k ^ 2 * Real.sin (k * x + b), ?_, ?_, ?_⟩
  · intro x
    convert (Real.hasDerivAt_sin (k * x + b)).comp x (ha x) using 1 <;>
      (first | rfl | ring)
  · intro x
    convert ((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).const_mul k using 1 <;>
      (first | rfl | ring)
  · intro x
    refine ⟨Real.abs_sin_le_one _, ?_, ?_⟩
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (sq_nonneg k)

theorem hasSecondBounds_cos_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.cos (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => -k * Real.sin (k * x + b), fun x => -k ^ 2 * Real.cos (k * x + b), ?_, ?_, ?_⟩
  · intro x
    convert (Real.hasDerivAt_cos (k * x + b)).comp x (ha x) using 1 <;>
      (first | rfl | ring)
  · intro x
    convert ((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).const_mul (-k) using 1 <;>
      (first | rfl | ring)
  · intro x
    refine ⟨Real.abs_cos_le_one _, ?_, ?_⟩
    · rw [abs_mul, abs_neg]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (sq_nonneg k)

/-- Products of bounded trigonometric factors have second derivative
bounded by the square of the sum of their absolute frequencies. -/
theorem HasSecondBounds.mul_frequency {f g : ℝ → ℝ} {k l : ℝ}
    (hf : HasSecondBounds f 1 k (k ^ 2)) (hg : HasSecondBounds g 1 l (l ^ 2)) :
    HasSecondBounds (fun x => f x * g x) 1 (k + l) ((k + l) ^ 2) := by
  convert hf.mul hg using 1 <;> ring

theorem hasSecondBounds_sin_sq_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.sin (k * x + b) ^ 2) 1 |k| (2 * k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.sin (2 * (k * x + b)),
    fun x => 2 * k ^ 2 * Real.cos (2 * (k * x + b)), ?_, ?_, ?_⟩
  · intro x
    convert ((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).fun_pow 2 using 1 <;>
      (first | rfl | (simp only [Function.comp_def, Real.sin_two_mul]; ring))
  · intro x
    convert ((Real.hasDerivAt_sin (2 * (k * x + b))).comp x ((ha x).const_mul 2)).const_mul k using 1 <;>
      (first | rfl | ring)
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.sin_sq_add_cos_sq (k * x + b), sq_nonneg (Real.cos (k * x + b))]
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * (k * x + b))) (abs_nonneg k)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0  ≤  2 * k ^ 2)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * (k * x + b)))
        (show 0  ≤  2 * k ^ 2 by positivity)

theorem HasSecondBounds.interpolation {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (a b t : ℝ) (hab : a  ≤  b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b - C * (b - a) ^ 2 / 8  ≤  f ((1 - t) * a + t * b) := by
  have hC := hf.nonneg.2.2
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact interpolation_lower_bound f f₁ f₂ a b C t hab hC ht
    (continuous_iff_continuousAt.mpr (fun x => (h₁ x).continuousAt)).continuousOn
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (fun x _ => (le_abs_self _).trans (hb x).2.2)

end EHP


noncomputable section

namespace EHP

def cubicAngularError (n f g r : ℝ) : ℝ :=
  (4 * n - 6) ^ 2 * (g ^ 2 + 4 * f ^ 3 / 27) +
  2 * (2 * n - 1) ^ 2 * f * g * r +
  (8 + 8 / 3 * (n - 2) ^ 2) * f ^ 2 * r ^ 2 +
  (4 * n - 6) ^ 2 * g * r ^ 3 + 16 * f * r ^ 4

theorem cubicAngularError_nonneg (n f g r : ℝ) (hf : 0  ≤  f) (hg : 0  ≤  g) (hr : 0  ≤  r) :
    0  ≤  cubicAngularError n f g r := by unfold cubicAngularError; positivity

theorem cubicAngularError_mono (n f g r F G R : ℝ)
    (hf : 0  ≤  f) (hg : 0  ≤  g) (hr : 0  ≤  r) (hF : f  ≤  F) (hG : g  ≤  G) (hR : r  ≤  R) :
    cubicAngularError n f g r  ≤  cubicAngularError n F G R := by
  have hF0 : 0  ≤  F := hf.trans hF
  have hG0 : 0  ≤  G := hg.trans hG
  have hR0 : 0  ≤  R := hr.trans hR
  unfold cubicAngularError
  gcongr

/-- The angular second-derivative bound is proved term by term, with the
sharper bound for squared sine factors required by the certificate constants. -/
theorem cubicPhase_angular_bounds (n α β f g h : ℝ) (hn : 4  ≤  n) (hf : 0  ≤  f) (hg : 0  ≤  g) :
    ∃ A B : ℝ, HasSecondBounds (fun θ : ℝ => cubicPhaseTest n α β f g θ h)
      A B (cubicAngularError n f g |h|) := by
  have s₀ : HasSecondBounds (fun θ : ℝ => Real.sin (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n by linarith)] using hasSecondBounds_sin_affine n α
  have s₁ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 2) * θ + α)) 1 (n - 2) ((n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n - 2 by linarith)] using hasSecondBounds_sin_affine (n - 2) α
  have s₂ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 3) * θ + (α + β))) 1 (n - 3) ((n - 3) ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n - 3 by linarith)] using hasSecondBounds_sin_affine (n - 3) (α + β)
  have s : HasSecondBounds (fun θ : ℝ => Real.sin (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_sin_affine 2 0
  have c₀ : HasSecondBounds (fun θ : ℝ => Real.cos (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n by linarith)] using hasSecondBounds_cos_affine n α
  have c : HasSecondBounds (fun θ : ℝ => Real.cos (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_cos_affine 2 0
  have sqs : HasSecondBounds (fun θ : ℝ => Real.sin (2 * θ) ^ 2) 1 2 (2 * 2 ^ 2) := by
    simpa using hasSecondBounds_sin_sq_affine 2 0
  have sqs₁ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 2) * θ + α) ^ 2)
      1 (n - 2) (2 * (n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n - 2 by linarith)] using
      hasSecondBounds_sin_sq_affine (n - 2) α
  have t₀ := ((s₀.mul_frequency s₀).mul_frequency (s₂.mul_frequency s₂)).const_mul (g ^ 2)
  have t₁ := (s₀.mul_frequency (s₁.mul_frequency (s₁.mul_frequency s₁))).const_mul (4 / 27 * f ^ 3)
  have t₂ := ((s.mul_frequency s₀).mul_frequency s₂).const_mul (2 * h * f * g)
  have t₃ := sqs.const_mul (h ^ 2 * f ^ 2)
  have t₄ := sqs₁.const_mul (-4 / 3 * h ^ 2 * f ^ 2)
  have t₅ := (c₀.mul_frequency s₂).const_mul (4 * h ^ 3 * g)
  have t₆ := c.const_mul (4 * h ^ 4 * f)
  have t₇ := hasSecondBounds_const (-4 * h ^ 6)
  have H := ((((((t₀.add t₁).add t₂).add t₃).add t₄).add t₅).add t₆).add t₇
  have HC : (|g ^ 2| * (n + n + (n - 3 + (n - 3))) ^ 2 +
      |4 / 27 * f ^ 3| * (n + (n - 2 + (n - 2 + (n - 2)))) ^ 2 +
      |2 * h * f * g| * (2 + n + (n - 3)) ^ 2 + |h ^ 2 * f ^ 2| * (2 * 2 ^ 2) +
      |-4 / 3 * h ^ 2 * f ^ 2| * (2 * (n - 2) ^ 2) +
      |4 * h ^ 3 * g| * (n + (n - 3)) ^ 2 + |4 * h ^ 4 * f| * 2 ^ 2 + 0) =
      cubicAngularError n f g |h| := by
    simp only [cubicAngularError, abs_mul, abs_div, abs_pow, abs_of_nonneg hf,
      abs_of_nonneg hg, abs_neg]
    norm_num
    ring
  rw [HC] at H
  have HF : (fun x : ℝ =>
      g ^ 2 * (Real.sin (n * x + α) * Real.sin (n * x + α) *
        (Real.sin ((n - 3) * x + (α + β)) * Real.sin ((n - 3) * x + (α + β)))) +
      4 / 27 * f ^ 3 * (Real.sin (n * x + α) * (Real.sin ((n - 2) * x + α) *
        (Real.sin ((n - 2) * x + α) * Real.sin ((n - 2) * x + α)))) +
      2 * h * f * g * (Real.sin (2 * x) * Real.sin (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      h ^ 2 * f ^ 2 * Real.sin (2 * x) ^ 2 + -4 / 3 * h ^ 2 * f ^ 2 * Real.sin ((n - 2) * x + α) ^ 2 +
      4 * h ^ 3 * g * (Real.cos (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      4 * h ^ 4 * f * Real.cos (2 * x) + -4 * h ^ 6) =
      (fun θ : ℝ => cubicPhaseTest n α β f g θ h) := by
    funext θ
    dsimp [cubicPhaseTest]
    simp only [add_assoc]
    ring
  rw [HF] at H
  exact ⟨_, _, H⟩

theorem cubicPhase_angular_interpolation (n α β f g F G h r a b t : ℝ)
    (hn : 4  ≤  n) (hf : 0  ≤  f) (hg : 0  ≤  g) (hF : f  ≤  F) (hG : g  ≤  G)
    (hr : |h|  ≤  r) (hab : a  ≤  b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * cubicPhaseTest n α β f g a h + t * cubicPhaseTest n α β f g b h -
      cubicAngularError n F G r * (b - a) ^ 2 / 8  ≤
    cubicPhaseTest n α β f g ((1 - t) * a + t * b) h := by
  obtain ⟨A, B, H⟩ := cubicPhase_angular_bounds n α β f g h hn hf hg
  exact (H.mono le_rfl le_rfl
    (cubicAngularError_mono n f g |h| F G r hf hg (abs_nonneg h) hF hG hr)).interpolation a b t hab ht

end EHP


noncomputable section

namespace EHP

theorem interval_lower_bound_from_interpolation (f : ℝ → ℝ) (a b E m : ℝ)
    (hab : a  ≤  b) (hE : 0  ≤  E)
    (hinterp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * f a + t * f b - E  ≤  f ((1 - t) * a + t * b))
    (ha : m  ≤  f a) (hb : m  ≤  f b) :
    ∀ x ∈ Set.Icc a b, m - E  ≤  f x := by
  intro x hx
  rcases hab.eq_or_lt with heq | hlt
  · have hxa : x = a := by linarith [hx.1, hx.2]
    rw [hxa]
    linarith
  · let t := (x - a) / (b - a)
    have hw : 0 < b - a := sub_pos.mpr hlt
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le,
        (div_le_one hw).mpr (by linarith [hx.2])⟩
    have heq : (1 - t) * a + t * b = x := by
      dsimp [t]
      field_simp
      ring
    have hh := hinterp t ht
    rw [heq] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]

end EHP

noncomputable section
open Set
open EHP.Certificates.QuinticSineGrid (angle)

namespace EHP.Certificates.QuinticPaired

def thetaRange (k : ℕ) := Icc (angle k) (angle (k+1))
def alphaRange (i : ℕ) := Icc (angle (2*i)) (angle (2*(i+1)))

def Corners (P : ℕ → ℕ → Prop) (i k : ℕ) : Prop :=
  P i k ∧ P (i+1) k ∧ P i (k+1) ∧ P (i+1) (k+1)

theorem angle_step (k : ℕ) : angle (k+1)-angle k=Real.pi/512 := by
  unfold angle; push_cast; ring

theorem phase_step (i : ℕ) : angle (2*(i+1))-angle (2*i)=Real.pi/256 := by
  unfold angle; push_cast; ring

theorem angle_nonneg (k : ℕ) : 0 ≤ angle k := by unfold angle; positivity

private theorem strict_between (F : ℝ→ℝ) (a b M m : ℝ) (hab : a ≤ b)
    (hF : ∃ A B, HasSecondBounds F A B M)
    (h₁ : m+M*(b-a)^2/8<F a) (h₂ : m+M*(b-a)^2/8<F b) :
    ∀ x∈Icc a b, m<F x := by
  obtain ⟨_,_,H⟩:=hF
  have he := interval_lower_bound_from_interpolation F a b (M*(b-a)^2/8) (min (F a) (F b))
    hab (div_nonneg (mul_nonneg H.nonneg.2.2 (sq_nonneg _)) (by norm_num))
    (fun t ht=>H.interpolation a b t hab ht) (min_le_left _ _) (min_le_right _ _)
  intro x hx
  linarith only [he x hx,lt_min h₁ h₂]

private theorem rectangle_transfer (F : ℝ→ℝ→ℝ) (i k : ℕ) (ma mt e m : ℝ)
    (hα : ∀ θ, ∃ A B, HasSecondBounds (fun α=>F α θ) A B ma)
    (hθ : ∀ α, ∃ A B, HasSecondBounds (F α) A B mt)
    (he : ma*(Real.pi/256)^2/8+mt*(Real.pi/512)^2/8  ≤  e)
    (hv : Corners (fun j l => m+e<F (angle (2*j)) (angle l)) i k)
    {α θ : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k) : m<F α θ := by
  obtain ⟨h₀₀,h₁₀,h₀₁,h₁₁⟩:=hv
  have hphase : angle (2*i) ≤ angle (2*(i+1)) := by linarith only [phase_step i,Real.pi_pos]
  have hangle : angle k ≤ angle (k+1) := by linarith only [angle_step k,Real.pi_pos]
  apply strict_between (fun a=>F a θ) _ _ ma m hphase (hα θ) _ _ α ha
  · rw [phase_step]
    apply strict_between (F (angle (2*i))) _ _ mt _ hangle (hθ _) _ _ θ ht <;>
      rw [angle_step] <;> linarith only [h₀₀,h₀₁,he]
  · rw [phase_step]
    apply strict_between (F (angle (2*(i+1)))) _ _ mt _ hangle (hθ _) _ _ θ ht <;>
      rw [angle_step] <;> linarith only [h₁₀,h₁₁,he]

private theorem alpha_sine (x : ℝ) : HasSecondBounds (fun a => Real.sin (x+a)) 1 1 (1^2) := by
  simpa only [abs_one,one_pow,one_mul,add_comm] using hasSecondBounds_sin_affine 1 x

private theorem alpha_even_bounds (h θ : ℝ) :
    ∃ A B, HasSecondBounds (fun a=>cubicEvenSlice 5 a 1 θ h) A B (64/27+16/3*h^2) := by
  have s := alpha_sine (5*θ)
  have j := alpha_sine (3*θ)
  have sqj : HasSecondBounds (fun a=>Real.sin (3*θ+a)^2) 1 1 2 := by
    simpa only [abs_one,one_pow,one_mul,mul_one,add_comm] using hasSecondBounds_sin_sq_affine 1 (3*θ)
  have A := (s.mul_frequency (j.mul_frequency (j.mul_frequency j))).const_mul (4/27)
  have B := sqj.const_mul (-4/3*h^2)
  have D := hasSecondBounds_const (h^2*Real.sin (2*θ)^2+4*h^4*Real.cos (2*θ)-4*h^6)
  have H := (A.add B).add D
  have he : (fun a : ℝ => 4/27*(Real.sin (5*θ+a)*
      (Real.sin (3*θ+a)*(Real.sin (3*θ+a)*Real.sin (3*θ+a))))+
      (-4/3*h^2)*(Real.sin (3*θ+a)^2)+(h^2*Real.sin (2*θ)^2+4*h^4*Real.cos (2*θ)-4*h^6)) =
      fun a => cubicEvenSlice 5 a 1 θ h := by
    funext a; norm_num [cubicEvenSlice]; ring
  rw [he] at H
  refine ⟨_,_,H.mono le_rfl le_rfl ?_⟩
  rw [abs_mul,abs_of_nonneg (sq_nonneg h)]
  norm_num
  nlinarith only [sq_nonneg h]

private theorem theta_even_bounds (h α : ℝ) :
    ∃ A B, HasSecondBounds (fun θ=>cubicEvenSlice 5 α 1 θ h) A B
      (784/27+64*h^2+16*h^4) := by
  obtain ⟨A,B,H⟩ := cubicPhase_angular_bounds 5 α 0 1 0 h (by norm_num) (by norm_num) (by norm_num)
  have he : (fun θ : ℝ=>cubicPhaseTest 5 α 0 1 0 θ h) =
      fun θ=>cubicEvenSlice 5 α 1 θ h := by
    funext θ; norm_num [cubicPhaseTest,cubicEvenSlice]
  rw [he] at H
  refine ⟨A,B,H.mono le_rfl le_rfl ?_⟩
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]; norm_num [cubicAngularError]; nlinarith only [sq_nonneg h]
  · rw [abs_of_nonpos hh]; norm_num [cubicAngularError]; nlinarith only [sq_nonneg h]

def angularError (h : ℝ) : ℝ := (12 + 30*h^2 + 5*h^4)/60000

private theorem interpolation_error (ma mt : ℝ) (ha : 0 ≤ ma) (ht : 0 ≤ mt) :
    ma*(Real.pi/256)^2/8+mt*(Real.pi/512)^2/8  ≤  ma*(1/80)^2/8+mt*(1/160)^2/8 := by
  have h₁ : Real.pi/256 ≤ 1/80 := by linarith only [Real.pi_lt_d2]
  have h₂ : Real.pi/512 ≤ 1/160 := by linarith only [Real.pi_lt_d2]
  gcongr

theorem even_inside (i k : ℕ) {α θ h : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hv : Corners (fun j l=>angularError h<cubicEvenSlice 5 (angle (2*j)) 1 (angle l) h) i k) :
    0<cubicEvenSlice 5 α 1 θ h := by
  apply rectangle_transfer (fun a θ=>cubicEvenSlice 5 a 1 θ h) i k
    (64/27+16/3*h^2) (784/27+64*h^2+16*h^4) (angularError h) 0
    (alpha_even_bounds h) (theta_even_bounds h) _ (by simpa only [zero_add] using hv) ha ht
  refine (interpolation_error _ _ (by positivity) (by positivity)).trans ?_
  unfold angularError
  nlinarith only [sq_nonneg h, pow_nonneg (sq_nonneg h) 2]

def slope (α θ : ℝ) : ℝ := Real.sin (5*θ+α)*Real.sin (3*θ+α)

theorem slope_inside (i k : ℕ) {α θ m : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hv : Corners (fun j l=> m+1/2500 < slope (angle (2*j)) (angle l)) i k) :
    m<slope α θ := by
  apply rectangle_transfer slope i k 4 64 (1/2500) m _ _ _ hv ha ht
  · intro t
    have H := (alpha_sine (5*t)).mul_frequency (alpha_sine (3*t))
    exact ⟨1,2,by norm_num [slope] at H ⊢; exact H⟩
  · intro a
    have hy : HasSecondBounds (fun t=>Real.sin (5*t+a)) 1 5 (5^2) := by
      simpa using hasSecondBounds_sin_affine 5 a
    have hj : HasSecondBounds (fun t=>Real.sin (3*t+a)) 1 3 (3^2) := by
      simpa using hasSecondBounds_sin_affine 3 a
    have H := hy.mul_frequency hj
    exact ⟨1,8,by norm_num [slope] at H ⊢; exact H⟩
  · exact (interpolation_error 4 64 (by norm_num) (by norm_num)).trans (by norm_num)

end EHP.Certificates.QuinticPaired

noncomputable section
open Set
open EHP.Certificates.QuinticSineGrid (angle span)

namespace EHP.Certificates.QuinticPaired

private theorem two_angle (k : ℕ) : angle (2*k)=2*angle k := by
  unfold angle
  push_cast
  ring

private theorem sum_angle (n k i : ℕ) :
    angle (n*k+2*i)=(n:ℝ)*angle k+angle (2*i) := by
  unfold angle
  push_cast
  ring

private theorem sin_vertex (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (n k i : ℕ) :
    (span s (n*k+2*i)).Contains (65536*Real.sin ((n:ℝ)*angle k+angle (2*i))) := by
  rw [←sum_angle]
  exact QuinticSineGrid.sin_mem s hs _

/-- At a grid vertex the integer cubic, evaluated at the squared height in
grid units, is a lower bound for the even part after interpolation error. -/
theorem vertex_even_lower (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k : ℕ) (h : ℝ) :
    (vertex s i k).poly.value ((512*h)^2)  ≤
      512^6*(scale:ℝ)*(cubicEvenSlice 5 (angle (2*i)) 1 (angle k) h-angularError h) := by
  let Y := span s (5*k+2*i)
  let J := span s (3*k+2*i)
  let Z := span s (2*k)
  let C := span s (2*k+256)
  let y := Real.sin (5*angle k+angle (2*i))
  let j := Real.sin (3*angle k+angle (2*i))
  let z := Real.sin (2*angle k)
  let c := Real.cos (2*angle k)
  have hy : Y.Contains (65536*y) := sin_vertex s hs 5 k i
  have hj : J.Contains (65536*j) := sin_vertex s hs 3 k i
  have hz : Z.Contains (65536*z) := by
    simpa only [Z,z,two_angle] using QuinticSineGrid.sin_mem s hs (2*k)
  have hc : C.Contains (65536*c) := by
    simpa only [C,c,two_angle] using QuinticSineGrid.cos_mem s hs (2*k)
  let A : ℤ := 4*60000*(Y.mul (J.mul J.square)).lo-12*27*65536^4
  let B : ℤ := 9*65536^2*60000*(3*Z.square.lo-4*J.square.hi)-30*27*65536^4
  let D : ℤ := 4*27*65536^3*60000*C.lo-5*27*65536^4
  have hA : (A:ℝ)  ≤  (scale:ℝ)*(4/27*y*j^3-12/60000) := by
    dsimp only [A,scale]
    push_cast
    linarith only [(IntSpan.mul_mem hy (IntSpan.mul_mem hj (IntSpan.square_mem hj))).1]
  have hB : (B:ℝ)  ≤  (scale:ℝ)*(z^2-4/3*j^2-30/60000) := by
    dsimp only [B,scale]
    push_cast
    linarith only [(IntSpan.square_mem hz).1,(IntSpan.square_mem hj).2]
  have hD : (D:ℝ)  ≤  (scale:ℝ)*(4*c-5/60000) := by
    dsimp only [D,scale]
    push_cast
    linarith only [hc.1]
  have he : cubicEvenSlice 5 (angle (2*i)) 1 (angle k) h=
      4/27*y*j^3+h^2*(z^2-4/3*j^2)+4*h^4*c-4*h^6 := by
    norm_num [cubicEvenSlice,y,j,z,c]
  change (Cubic.mk (A*512^6) (B*512^4) (D*512^2) (-4*scale)).value _  ≤  _
  rw [he]
  simp only [Cubic.value,angularError]
  push_cast
  linarith only [hA, mul_le_mul_of_nonneg_right hB (sq_nonneg h),
    mul_le_mul_of_nonneg_right hD (pow_nonneg (sq_nonneg h) 2)]

private theorem vertex_slope (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k m : ℕ) (hv : (vertex s i k).slopeCheck m=true) :
    3*((m:ℝ)/512)^2+1/2500 < slope (angle (2*i)) (angle k) := by
  let Y := span s (5*k+2*i)
  let J := span s (3*k+2*i)
  have hy := sin_vertex s hs 5 k i
  have hj := sin_vertex s hs 3 k i
  have hc : (7500:ℤ)*65536^2*(m:ℤ)^2 < 512^2*(2500*(Y.mul J).lo-65536^2) := of_decide_eq_true hv
  have hc' : (7500:ℝ)*65536^2*(m:ℝ)^2 < 512^2*(2500*((Y.mul J).lo:ℝ)-65536^2) := by
    exact_mod_cast hc
  have hl : ((Y.mul J).lo:ℝ)  ≤
      (65536*Real.sin (5*angle k+angle (2*i)))*(65536*Real.sin (3*angle k+angle (2*i))) :=
    (IntSpan.mul_mem hy hj).1
  unfold slope
  linarith only [hl,hc']

private theorem all_vertices {s : ℕ→ℤ} {i k : ℕ} (P : Vertex → Bool)
    (hc : (vertices s i k).all P=true) : Corners (fun j l => P (vertex s j l)=true) i k := by
  simpa only [Corners,vertices,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] using hc

/-- Every height in the closed certified band makes the even part positive
for the whole angular cell. -/
theorem even_band (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k : ℕ) (w : Band) (hlo : w.lo<w.hi)
    (hw : (vertices s i k).all (fun v=>v.poly.positive w)=true)
    {α θ h : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hh : h∈Icc ((w.lo:ℝ)/512) ((w.hi:ℝ)/512)) : 0<cubicEvenSlice 5 α 1 θ h := by
  have hx : (512*h)^2 ∈ Icc ((w.lo:ℝ)^2) ((w.hi:ℝ)^2) := by
    have hl : (w.lo:ℝ) ≤ 512*h := by linarith only [hh.1]
    have hu : 512*h ≤ (w.hi:ℝ) := by linarith only [hh.2]
    exact ⟨pow_le_pow_left₀ (by positivity) hl 2,
      pow_le_pow_left₀ ((Nat.cast_nonneg w.lo).trans hl) hu 2⟩
  have point (j l : ℕ) (v : (vertex s j l).poly.positive w=true) :
      angularError h < cubicEvenSlice 5 (angle (2*j)) 1 (angle l) h := by
    have hpos := ((vertex s j l).poly.positive_sound w hlo v hx).trans_le (vertex_even_lower s hs j l h)
    exact sub_pos.mp (pos_of_mul_pos_right hpos (by norm_num [scale]))
  obtain ⟨v₀,v₁,v₂,v₃⟩:=all_vertices _ hw
  exact even_inside i k ha ht ⟨point _ _ v₀,point _ _ v₁,point _ _ v₂,point _ _ v₃⟩

/-- Heights up to the certified endpoint satisfy the slope condition. -/
theorem slope_band (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k m : ℕ) (hm : (vertices s i k).all (fun v=>v.slopeCheck m)=true)
    {α θ h : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hh : h∈Icc 0 ((m:ℝ)/512)) : 3*h^2<slope α θ := by
  obtain ⟨v₀,v₁,v₂,v₃⟩:=all_vertices _ hm
  have hb := slope_inside i k (m:=3*((m:ℝ)/512)^2) ha ht
    ⟨vertex_slope s hs _ _ m v₀,vertex_slope s hs _ _ m v₁,
      vertex_slope s hs _ _ m v₂,vertex_slope s hs _ _ m v₃⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1 hh.2 2) (by norm_num)) hb

end EHP.Certificates.QuinticPaired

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

noncomputable section
open Set MeasureTheory
open scoped ENNReal
open EHP.Certificates.QuinticSineGrid (angle)
namespace EHP.Certificates.QuinticPaired

private def height (j : ℕ) : ℝ := (j:ℝ)/512

private theorem height_mono {j k : ℕ} (h : j ≤ k) : height j ≤ height k := by
  unfold height
  gcongr

private theorem height_add (j k : ℕ) : height (j+k)=height j+height k := by
  unfold height
  push_cast
  ring

private theorem height_sub {j k : ℕ} (h : j ≤ k) : height (k-j)=height k-height j := by
  simp only [height,Nat.cast_sub h]
  ring

private def evenWeight (α θ h : ℝ) : ℝ≥0∞ := if 0<cubicEvenSlice 5 α 1 θ h then 1 else 0
private def slopeWeight (α θ h : ℝ) : ℝ≥0∞ := if 3*h^2<slope α θ then 1 else 0

private def innerArea (α θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0:ℝ), evenWeight α θ h+slopeWeight α θ h

private theorem strip_lower (F : ℝ→ℝ≥0∞) (a b : ℝ) (c : ℝ≥0∞)
    (hf : ∀ t∈Ioc a b, c ≤ F t) :
    c*ENNReal.ofReal (b-a)  ≤  ∫⁻ t in Ioc a b, F t := by
  rw [←Real.volume_Ioc,←setLIntegral_const]
  exact setLIntegral_mono' measurableSet_Ioc hf

private theorem bands_lower (i k : ℕ) {α θ : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (ws : List Band) (prev : ℕ) (hc : bandsCheck (vertices quarter i k) prev ws=true) :
    ENNReal.ofReal (height (bandUnits ws))  ≤  ∫⁻ h in Ioi (height prev), evenWeight α θ h := by
  induction ws generalizing prev with
  | nil => simp [bandUnits,height]
  | cons w ws ih =>
    have ok : (prev ≤ w.lo ∧ w.lo<w.hi) ∧
        (vertices quarter i k).all (fun v=>v.poly.positive w)=true ∧
        bandsCheck (vertices quarter i k) w.hi ws=true := by
      simpa only [bandsCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    obtain ⟨⟨hprev,hlo⟩,hw,htail⟩:=ok
    have hl := height_mono hlo.le
    have H := strip_lower (evenWeight α θ) (height w.lo) (height w.hi) 1 (by
      intro h hh
      simp only [evenWeight,if_pos (even_band quarter quarter_valid i k w hlo hw ha ht
        (Ioc_subset_Icc_self hh)),le_refl])
    rw [one_mul] at H
    change ENNReal.ofReal (height ((w.hi-w.lo)+bandUnits ws))  ≤  _
    rw [height_add,ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity),
      height_sub hlo.le]
    have hb := add_le_add H (ih w.hi htail)
    rw [←lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,Ioc_union_Ioi_eq_Ioi hl] at hb
    exact hb.trans (lintegral_mono_set (fun _ h => (height_mono hprev).trans_lt h))

private theorem column_lower (i k : ℕ) (c : Column) (hc : columnCheck quarter i k c=true)
    {α θ : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k) :
    ENNReal.ofReal (height (columnUnits c))  ≤  innerArea α θ := by
  have ok : (c.slopeEnd=0 ∨ (vertices quarter i k).all (fun v=>v.slopeCheck c.slopeEnd)=true) ∧
      bandsCheck (vertices quarter i k) 0 c.bands=true := by
    simpa only [columnCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] using hc
  have he := bands_lower i k ha ht c.bands 0 ok.2
  have hz : height 0=0 := by norm_num [height]
  rw [hz] at he
  have hs : ENNReal.ofReal (height c.slopeEnd)  ≤  ∫⁻ h in Ioi (0:ℝ), slopeWeight α θ h := by
    rcases ok.1 with hzero|hv
    · simp [hzero,height]
    · have H := strip_lower (slopeWeight α θ) 0 (height c.slopeEnd) 1 (by
        intro h hh
        simp only [slopeWeight,if_pos (slope_band quarter quarter_valid i k c.slopeEnd hv ha ht
          ⟨hh.1.le,hh.2⟩),le_refl])
      rw [sub_zero,one_mul] at H
      exact H.trans (lintegral_mono_set (fun _ h => h.1))
  have hm : Measurable (evenWeight α θ) := by
    have hcont : Continuous (fun h=>cubicEvenSlice 5 α 1 θ h) := by unfold cubicEvenSlice; fun_prop
    exact Measurable.ite (isOpen_lt continuous_const hcont).measurableSet measurable_const measurable_const
  rw [innerArea,lintegral_add_left hm,columnUnits,height_add,
    ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity),add_comm]
  exact add_le_add he hs

private def areaUnits (u : ℕ) : ℝ≥0∞ := ENNReal.ofReal (height u * (Real.pi/512))

private theorem areaUnits_add (u v : ℕ) : areaUnits (u+v)=areaUnits u+areaUnits v := by
  simp only [areaUnits,height_add,add_mul]
  exact ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity)

private theorem angle_mono {k l : ℕ} (h : k ≤ l) : angle k ≤ angle l := by
  unfold angle
  gcongr

private theorem add_cells (α : ℝ) {k m n u v : ℕ} (hk : k ≤ m) (hn : m ≤ n)
    (h₁ : areaUnits u  ≤  ∫⁻ θ in Ioc (angle k) (angle m), innerArea α θ)
    (h₂ : areaUnits v  ≤  ∫⁻ θ in Ioc (angle m) (angle n), innerArea α θ) :
    areaUnits (u+v)  ≤  ∫⁻ θ in Ioc (angle k) (angle n), innerArea α θ := by
  rw [areaUnits_add,←Ioc_union_Ioc_eq_Ioc (angle_mono hk) (angle_mono hn),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  exact add_le_add h₁ h₂

private theorem block_lower (i : ℕ) {α : ℝ} (ha : α∈alphaRange i) (cs : List Column)
    (k : ℕ) (hc : blockCheck quarter i k cs=true) :
    areaUnits (blockUnits cs)  ≤  ∫⁻ θ in Ioc (angle k) (angle (k+cs.length)), innerArea α θ := by
  induction cs generalizing k with
  | nil => simp [blockUnits,areaUnits,height]
  | cons c cs ih =>
    have hh : columnCheck quarter i k c=true ∧ blockCheck quarter i (k+1) cs=true := by
      simpa only [blockCheck,Bool.and_eq_true] using hc
    obtain ⟨h₁,h₂⟩ := hh
    have point := strip_lower (innerArea α) (angle k) (angle (k+1))
      (ENNReal.ofReal (height (columnUnits c))) (fun θ ht=>
        column_lower i k c h₁ ha (Ioc_subset_Icc_self ht))
    rw [angle_step,←ENNReal.ofReal_mul (by unfold height; positivity)] at point
    have tail := ih (k+1) h₂
    have join := add_cells α (Nat.le_succ k) (Nat.le_add_right _ _) point tail
    simpa only [blockUnits,List.map_cons,List.sum_cons,List.length_cons,
      show k+(cs.length+1)=k+1+cs.length by omega] using join

/-- The integer total in a concatenated row bounds the integral on precisely
the angular interval represented by that row. -/
theorem Segment.area_lower {i k n u : ℕ} (seg : Segment quarter i k n u)
    {α : ℝ} (ha : α∈alphaRange i) :
    ENNReal.ofReal ((u:ℝ)/512*(Real.pi/512))  ≤
      ∫⁻ θ in Ioc (angle k) (angle n), ∫⁻ h in Ioi (0:ℝ),
        (if 0<cubicEvenSlice 5 α 1 θ h then (1:ℝ≥0∞) else 0) +
        (if 3*h^2<slope α θ then (1:ℝ≥0∞) else 0) := by
  change areaUnits u  ≤  ∫⁻ θ in Ioc (angle k) (angle n), innerArea α θ
  suffices H : k ≤ n ∧ areaUnits u  ≤  ∫⁻ θ in Ioc (angle k) (angle n), innerArea α θ from H.2
  induction seg with
  | checked k n u cs hc en amount =>
    subst n
    subst u
    exact ⟨Nat.le_add_right _ _,block_lower i ha cs k hc⟩
  | join x y hx hy =>
    exact ⟨hx.1.trans hy.1,add_cells α hx.1 hy.1 hx.2 hy.2⟩


end EHP.Certificates.QuinticPaired
namespace EHP
theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0  ≤  x)
    (ht : x  ≤  (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a  ≤  x ∧ x  ≤  (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a  ≤  x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩


end EHP

/- The remainder is specific to the full phase interval. Each signed coefficient
is stored as a difference of naturals. Comparing the positive and negative
parts of the four Bernstein coefficients avoids repeated sign conversions.
The equivalence is proved before computing any area bounds. -/
namespace EHP.Certificates.QuinticPaired
structure Diff where
  p : ℕ
  n : ℕ

namespace Diff

def ofInt (x : ℤ) : Diff := ⟨x.toNat, (-x).toNat⟩
def neg (a : Diff) : Diff := ⟨a.n, a.p⟩
def mul (a b : Diff) : Diff :=
  ⟨a.p*b.p + a.n*b.n, a.p*b.n + a.n*b.p⟩
def sq (a : Diff) : Diff := ⟨a.p*a.p+a.n*a.n, 2*a.p*a.n⟩
def sub (a b : Diff) : Diff := ⟨a.p + b.n, a.n + b.p⟩
def scaleBy (a : Diff) (k : ℕ) : Diff := ⟨k*a.p, k*a.n⟩
def low (a b : Diff) : Diff := if Nat.ble (a.p+b.n) (b.p+a.n) then a else b
def high (a b : Diff) : Diff := if Nat.ble (a.p+b.n) (b.p+a.n) then b else a
end Diff

structure Slab where
  l : Diff
  r : Diff

namespace Slab
def grid (s : ℕ → ℤ) (k : ℕ) : Slab :=
  let v := Diff.ofInt (QuinticSineGrid.sample s k)
  ⟨⟨v.p, v.n+2⟩, ⟨v.p+2, v.n⟩⟩

def mul (x y : Slab) : Slab :=
  let a := x.l.mul y.l
  let b := x.l.mul y.r
  let c := x.r.mul y.l
  let d := x.r.mul y.r
  ⟨(a.low b).low (c.low d), (a.high b).high (c.high d)⟩

def square (x : Slab) : Slab :=
  ⟨((Diff.mk 0 0).high (x.l.high x.r.neg)).sq, (x.l.neg.high x.r).sq⟩
end Slab

structure DataPt where
  a : Diff
  b : Diff
  c : Diff
  m : Diff

def point (s : ℕ → ℤ) (i k : ℕ) : DataPt :=
  let y := Slab.grid s (5*k+2*i)
  let j := Slab.grid s (3*k+2*i)
  let z := Slab.grid s (2*k)
  let c := Slab.grid s (2*k+256)
  let j₂ := j.square
  let a₀ := ((y.mul (j.mul j₂)).l.scaleBy (4*60000)).sub ⟨12*27*65536^4,0⟩
  let a₁ := (((z.square.l.scaleBy 3).sub (j₂.r.scaleBy 4)).scaleBy (9*65536^2*60000)).sub ⟨30*27*65536^4,0⟩
  let a₂ := (c.l.scaleBy (4*27*65536^3*60000)).sub ⟨5*27*65536^4,0⟩
  ⟨a₀.scaleBy (512^6), a₁.scaleBy (512^4), a₂.scaleBy (512^2), (y.mul j).l⟩

def DataPt.slopeOk (v : DataPt) (m : ℕ) : Bool :=
  Nat.blt (7500*65536^2*(m*m) + 512^2*(2500*v.m.n+65536^2)) (512^2*2500*v.m.p)

def DataPt.test (t : DataPt) (x y : ℕ) : Bool :=
  let u := 2*x + y
  let v := x*(x+2*y)
  let w := 3*x*x*y
  Nat.blt (3*t.a.n + u*t.b.n + v*t.c.n + w*(4*27*65536^4*60000))
    (3*t.a.p + u*t.b.p + v*t.c.p)

def DataPt.good (t : DataPt) (w : Band) : Bool :=
  let a := w.lo*w.lo
  let b := w.hi*w.hi
  t.test a a && t.test a b && t.test b a && t.test b b

def fastBands (vs : List DataPt) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws =>
    (Nat.ble prev w.lo && Nat.blt w.lo w.hi) && vs.all (fun v => v.good w) && fastBands vs w.hi ws

def fastColumn (samples : ℕ→ℤ) (i k : ℕ) (c : Column) : Bool :=
  let vs := [point samples i k,point samples (i+1) k,point samples i (k+1),point samples (i+1) (k+1)]
  (c.slopeEnd==0 || vs.all (fun v=>v.slopeOk c.slopeEnd)) && fastBands vs 0 c.bands

def fastBlock (samples : ℕ→ℤ) (i k : ℕ) : List Column → Bool
  | [] => true
  | c :: cs => fastColumn samples i k c && fastBlock samples i (k+1) cs

namespace Diff
def val (a : Diff) : ℤ := a.p - (a.n : ℤ)
@[simp] lemma val_int (a : ℤ) : (ofInt a).val = a := by
  simp only [ofInt, val]; omega
@[simp] lemma val_neg (a : Diff) : a.neg.val = -a.val := by
  simp [neg, val]
@[simp] lemma val_low (a b : Diff) : (a.low b).val = min a.val b.val := by
  unfold low
  simp only [Nat.ble_eq]
  split <;> unfold val <;> omega
@[simp] lemma val_high (a b : Diff) : (a.high b).val = max a.val b.val := by
  unfold high
  simp only [Nat.ble_eq]
  split <;> unfold val <;> omega
@[simp] lemma val_sq (a : Diff) : a.sq.val = a.val^2 := by
  simp [sq, val]; ring
@[simp] lemma val_mul (a b : Diff) : (a.mul b).val = a.val*b.val := by
  simp [mul, val]; ring
@[simp] lemma val_sub (a b : Diff) : (a.sub b).val = a.val-b.val := by
  simp [sub, val]; ring
@[simp] lemma val_sc (a : Diff) (k : ℕ) : (a.scaleBy k).val = (k:ℤ)*a.val := by
  simp [scaleBy, val, mul_sub]
@[simp] lemma val_lit (k : ℕ) : (Diff.mk k 0).val = k := by
  simp [val]
end Diff

namespace Slab
def val (x : Slab) : IntSpan := ⟨x.l.val,x.r.val⟩
@[simp] lemma val_grid (s : ℕ → ℤ) (k : ℕ) : (grid s k).val = QuinticSineGrid.span s k := by
  simp only [grid, val, QuinticSineGrid.span, Diff.val, Diff.ofInt]
  congr 1 <;> omega
@[simp] lemma val_mul (x y : Slab) : (x.mul y).val = x.val.mul y.val := by
  simp [val, mul, IntSpan.mul]
@[simp] lemma val_sq (x : Slab) : x.square.val = x.val.square := by
  simp [val, square, IntSpan.square, IntSpan.absLo, IntSpan.absHi]
end Slab

def DataPt.val (v : DataPt) : Vertex :=
  ⟨⟨v.a.val, v.b.val, v.c.val, -4*scale⟩, v.m.val⟩
lemma point_val (s : ℕ → ℤ) (i k : ℕ) : (point s i k).val = vertex s i k := by
  have h₁ (x : Slab) : x.l.val = x.val.lo := rfl
  have h₂ (x : Slab) : x.r.val = x.val.hi := rfl
  simp only [point, vertex, DataPt.val, Diff.val_sc, Diff.val_sub, Diff.val_lit,
    h₁, h₂, Slab.val_grid, Slab.val_mul, Slab.val_sq]
  norm_num [mul_comm]

lemma DataPt.test_ok (t : DataPt) (x y : ℕ) :
    t.test x y = true ↔
      0 < 3*t.val.poly.eval x + ((y : ℤ)-x)*t.val.poly.deriv x := by
  rw [test, Nat.blt_eq]
  have lift (m n : ℕ) : m < n ↔ (m:ℤ) < n := by omega
  rw [lift, ← sub_pos]
  unfold Cubic.eval Cubic.deriv
  simp only [val, Diff.val, scale]
  push_cast
  ring_nf

lemma DataPt.slope_ok (v : DataPt) (m : ℕ) :
    v.slopeOk m = v.val.slopeCheck m := by
  apply Bool.eq_iff_iff.mpr
  rw [slopeOk, Nat.blt_eq, Vertex.slopeCheck, decide_eq_true_eq]
  have lift (a b : ℕ) : a < b ↔ (a:ℤ) < b := by omega
  rw [lift]
  simp only [val, Diff.val]
  push_cast
  constructor <;> intro h <;> linarith only [h]

lemma DataPt.good_ok (t : DataPt) (w : Band) :
    t.good w = t.val.poly.positive w := by
  apply Bool.eq_iff_iff.mpr
  simp only [good, Bool.and_eq_true, test_ok, Cubic.positive, decide_eq_true_eq,
    Nat.cast_mul, sq, sub_self, zero_mul, add_zero]
  have h : ∀ a b x y : ℤ, a + (x-y)*b = a - (y-x)*b := by intros; ring
  rw [h (3*t.val.poly.eval ((w.hi:ℤ)*w.hi)) _ ((w.lo:ℤ)*w.lo) ((w.hi:ℤ)*w.hi)]
  tauto

lemma fastBands_ok (vs : List DataPt) (prev : ℕ) (bs : List Band) :
    fastBands vs prev bs = bandsCheck (vs.map DataPt.val) prev bs := by
  induction bs generalizing prev with
  | nil => rfl
  | cons w ws ih =>
    apply Bool.eq_iff_iff.mpr
    simp [fastBands, bandsCheck, List.all_map, Function.comp_def, DataPt.good_ok, ih,
      Nat.ble_eq, Nat.blt_eq]

lemma fastColumn_ok (s : ℕ → ℤ) (i k : ℕ) (c : Column) :
    fastColumn s i k c = columnCheck s i k c := by
  simp only [fastColumn, columnCheck, vertices, fastBands_ok, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, DataPt.slope_ok, point_val]

lemma fastBlock_ok (s : ℕ → ℤ) (i k : ℕ) (cs : List Column) :
    fastBlock s i k cs = blockCheck s i k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => rw [fastBlock, blockCheck, ih, fastColumn_ok]

/- The stream is read from the low end. A zero bit gives the empty column.
Otherwise store an optional nine-bit slope height, three bits of band count,
and for each band its upper endpoint and an optional lower endpoint.
An omitted lower endpoint continues the previous band. -/
def readBands : ℕ → ℕ → ℕ → List Band × ℕ
  | 0, _, x => ([], x)
  | n+1, previous, x =>
    let hi := (x >>> 1) % 512
    let gap := x % 2 == 1
    let lo := if gap then (x >>> 10) % 512 else previous
    let rest := readBands n hi (x >>> (if gap then 19 else 10))
    (⟨lo, hi⟩ :: rest.1, rest.2)

def readColumns : ℕ → ℕ → List Column
  | 0, _ => []
  | n+1, x =>
    if x % 2 == 0 then ⟨0, []⟩ :: readColumns n (x >>> 1)
    else
      let hasSlope := x % 4 == 3
      let m := if hasSlope then (x >>> 2) % 512 else 0
      let y := x >>> (if hasSlope then 11 else 2)
      let bands := readBands (y%8) 0 (y >>> 3)
      ⟨m, bands.1⟩ :: readColumns n bands.2

def decode (chunks : List ℕ) := chunks.flatMap (readColumns 4)

def verified (i n u : ℕ) (chunks : List ℕ) : Bool :=
  let cs := decode chunks
  cs.length == n && blockUnits cs == u && fastBlock quarter i 0 cs

theorem certificate (i n u : ℕ) (chunks : List ℕ) (h : verified i n u chunks = true) :
    Segment quarter i 0 n u := by
  simp only [verified, Bool.and_eq_true, beq_iff_eq, fastBlock_ok] at h
  exact Segment.checked 0 n u (decode chunks) h.2 (by rw [Nat.zero_add]; exact h.1.1) h.1.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase0 : Segment quarter 0 0 512 147080 :=
  certificate 0 512 147080 [
    976134165156386776370707001811304421,510373049142385743579720183455084922991,21483029988969163778033147862041810061535,85260029577811571311148729690395217793355,84245164530323297349926339872714680865207,83059659798291450537148094987706616025627,
    81703349248518803414468608329230623707771,80176731300919158748814292348991200760531,78479473689068293040015714192617941766947,76441435209213414258607491242930370810735,74403064361512341092101156970225909076907,72023912625534739098241233605425712927715,
    69474121205013602934909910230941754004495,66753690079676407177136701353874240017455,63862453075751182296146632087795852678211,59332739803815203989839504390808114251,52317717774830290777484069955,49067973871503382695196920875,
    45663411886950827391174052871,41949308205729010259296553939,37925643947594245408108612499,33437657699722058850983414595,28175864433845486245948951263,21830722462518637252316662375,
    12545170537291129285790173639,1837259,0,0,0,0,
    0,0,2942024494763738625226,19887912404488731774247714789,16177114370813485103538062245,12929032722157769112853530021,
    10144574162163710557287859941,7668693926813630434692220773,5501392034536258421340456741,3797713203268441032614757989,2248474673090481481623192869,1626784514851292215253582693,
    751981266063984601299601899813,90046299719180368421043036749932808363,9048974568015275493912628748994887,31888721373336764847399733655,28793965537994527570458347971,25080088539601897467957348815,
    20592347864024829418789505467,14711697896863417574428117379,2950246975938109218707048727,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,13473663115075673590552692875,
    19663835963236408625204398403,24306356959555134211634727323,28174995380000116686695041475,31269751224572483049736735179,34054889814606231621041883571,302617660794322324992094834264439,
    100887701472494673806799832960780978451,1471437537681338426412285733,2247567941706177163972395429,3642366180017650914084537253,5346044992856736980490044709,7513346885152122296060823141,
    9989227102091486044601599717,12773987893558461559679895269,16021767283125184384796968421,19732565307631100021599290469,24524445283130816695091020197,99754462952549,
    0,0,0,0,0,0,
    147488040559100,20747411305391125060991617339,27402057240577869756622244359,32663869423594997399257156243,37306598204051353050144410375,41485023875011719437401983843,
    45199146454926218884215802795,48603708448704398574931479527,51853452361258057493574061075,54948415980741304184430267443,62033694351289355171109012967555042375,66413740019655447441695433836066216580167,
    69134337318774545262778726003489847088187,71684294892805087077490453999151242417187,74063612782292075378736500069592364946431,76272124813463540642464256937224134366159,78140022130140379139786746611735668495255,80007587099233616143627670696895885677395,
    81534371180060237513016438395878996742919,83060656780096116741218595955741435794099,84246327665627446342249272124839925879383,85091051529665193277681642774310417011187,85933615398199808830891465692233768407439,1023423413434080554398140929694010584043811,
    499759930979775019061116551048554530995,1825383548748927779020303037876291] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase1 : Segment quarter 1 0 512 147058 :=
  certificate 1 512 147058 [
    996862807580777266055137758910283749,510352290097394347315062389761235699839,21998920471352409720453613082959397645076719,85090386935979198526644067792476460224859,84245496898159588217070775497233503621571,83059826012628268288627249554804469502503,
    81533540432884721528385904963414701183623,80006756331785594076840919653140579455711,78309498719934728366861749313099922182959,76271460219807343502116138981595606979447,74062782035136414796492572286392770728887,71683630299158812802632072460840271156203,
    69133838858355257364242521745306943820819,66413241579528501682526024128674424099891,63522004575593363610995130063328520442947,57617590332138231628754689679627339,52008213857096268507134233663,48758469944544862488085498919,
    45353907959992307733818412035,41485042893616132725878524879,37461359736792064359254920075,32973373479696505215519132475,27711580223042178197609679575,21056934343203554719842994775,
    11152336812797261691586709943,1378459,0,0,0,0,
    0,0,23598408215932448471638620837,19115408759728192247791370597,15559050999472686204739830949,12465711874174387920565159525,
    9680951082725425706632071077,7359511120813100062595696613,5192209228517714199416522661,3488530406473268847545632421,2093732158956435811968075109,1472042009958634079400641381,
    751981568295439504956895576357,79391719241972906180479904566040348879,17673807467376875331413286930775,31734016628914588346655508899,28484499399193495256890083787,24770603511333807226011322835,
    20128082542689705748490652091,14092671171927191404601444735,378778377007636351243,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,536,14247432354148198330635028651,
    20128082395105601916501199183,24615841997047722940165327263,28329719013891602915630713283,31424455968995786000277866951,34209575660339104606350477735,175749964871896550672518730354821483,
    197046790163599295159148335060207867,1625877811137107303480999717,2402310455840222284945408421,3951548976812822549397816229,5809970294562581699921560869,7976969955403063906880734693,
    10452850181547785293766837861,13392051246470529685913880101,16639528422993064679109936485,20659811457320325933319111525,25914710049348519593123397733,5912997,
    0,0,0,0,0,0,
    167281399440076,21521199433930706629872847187,28021102854981153854826678807,33282896148532350018813627039,37770863525387603170173094671,41794546691437297023068244843,
    45663392886796537525663599539,49067954871350219279550516203,52317698783902751748463332375,55257901009009394426376293427,62366163609531775055279248855430138947,66754188519813266126846935860602301846595,
    69474785798649954344278557041059974616119,72024577239453519455256410904767364764699,74403895108658098152850786551261202420727,76442265956369094184846279654424817865671,78480304456506401913900456069633529648011,80177562068367180816781636139432578192199,
    81704346149183908336082086092463763100411,83060490545476899057494328444679715689127,84245995277508755542860300017178225873483,85260694191789898527784781477693662859751,85932452242573810254321432028823057502591,978210802412221710959642266242303430931,
    489146866059725028381973383723152754855,1825383548748927634904908803590195] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase2 : Segment quarter 2 0 512 147097 :=
  certificate 2 512 147097 [
    521027589054778829792858514376712243219,520986121670815216592542184852833650827,43911324192448514719085485752457646420379899,85090885457314972179678597974990099681639,84075854236034882965786469275330496532947,82890017197004080251452272877104295744055,
    81363565443478650773075144885816021619347,79836781362661932925181829436539197723371,77969216393568715265335187829934197117755,75931177893431417207687570020677496411007,73892807025447924764942415660375067562943,71513489135960946136284096277424423900143,
    68963531541657917583409856125324977574939,66072793059088273393722852243209794032695,63181556055153135321011365994196525618247,57293071759136990634653012236342347,51543986314693007794064198719,48294223521899042333289352231,
    44889642647880555550618520575,41175520077191681040186215371,36997094415455814239226268551,32354365653448456661154138927,27092534608638894649228167883,20283146214663973700851894859,
    9604760574168223076436347299,723031,0,0,0,0,
    0,48617256,22517023996626282230379330917,18342905105744281233162322597,14940987637355259892552189349,12002088785494716084789298981,
    9217327994045754420612057125,6895888050562158451775752293,4883026431722541464591583205,3179347618883454300821800677,1939291876295308747871962469,1472042000735261492790018981,
    385014669352737039335976415314213,68737136228223885297241339453704521967,34364469363987586646365505895,31579311893714657982792108459,28175033269615834430353672655,24306375978155044449770047959,
    19663836110820513007016806839,13318901942079166250749725047,268088901517497862395,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,7357368,14866440198842992608111429827,
    20592328826975920557949028695,24925327025315813182111386015,28639166254003331713897564611,31733903209106388898503657919,34364242616606045563322403231,100617793305424715060739345328374892891,
    197046790163594572792665121817643227,1625877820360479340335775525,2711493252635393920258654565,4105989268697322201178293093,6118850869126222264551785701,8440593034859362607363868069,
    11071215765914757077294466597,14010114608587955999175198117,17412334290021163526733677669,21586453144081730130868388453,27768295645120872361124019941,0,
    0,0,0,0,0,0,
    1569296809851729875118,22295006461159591714122598763,28640129579919632374357133863,33747161469869726038816262831,38235147736189784768849709851,42258793123307615664448932723,
    45972896804531685146164431799,49377458798308738936906157039,52627183821395340476993899547,55567386037277485218078166071,62698795107243974079513825633883262019,67094637019971084811998437885069634081859,
    69815068145308290243539389172611374158899,72365025719328918865349109127501744608279,74574036251573555216728260955149466571759,76782548282745020479274849178224162411455,78650279425630063066740714930723332592515,80347537037490851639847283273067357573951,
    81874321118307569488921767929782556168943,83230465514590656688839135619081904460443,84415970246622513174205107191511695135291,85430502987121763769587247772213994688987,86100765656420282299274343604967624216947,489105391064906052768686602161571612935,
    478513031951002958352886598983802112151,3644430406164513624526352795679] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase3 : Segment quarter 3 0 512 147071 :=
  certificate 3 512 147071 [
    531661423163498481970306069892073244711,520986131812017601747329788422976882843,43911749576560981708112694064728560844345611,84921242815472686203453096117838751437175,83906045440693123876256868476293094773215,82720208381379901886864444737086211461699,
    81193756627854472407306148664328222577311,79496665189795402609545361948555774825207,77799241404162634837436702753832405144387,75761202904025346451196217196461498667915,73552524699071998470514423160209293972423,71173206809585019840674935132838948574199,
    68623249195009485204463307598922724480031,65732344558930454708571350218742461830203,62841107554995326307266420886693871555659,56968553176464343083634301395407947,51234482396958986073537317951,47984719594940522675933744163,
    44425396216011363358900489211,40711254755855430920157563843,36532829094118438219290774399,31890081442646274512788818727,26473507883700416129764887231,19509339196659587652942596667,
    7747642657320045506574420363,0,0,0,0,0,
    0,381490092633236,21590382291436146710509895525,17725143975099772427021992933,14322924275255847977800320613,11384025432600661808382724069,
    8753704914589455171446818981,6586705244561628628361332901,4573843634927369279522424869,2870164822088282115752675109,1784549362161263077143102885,1472344232190164601401590693,
    197127550322682628766178494000709925,36835677004653968066297849327038220555,34209783518254713661124020599,31269845764138123605985462711,28020309635725474651147766231,23996890949886954207824021975,
    19199570789485388786962139575,12545113822765210168072964463,18884149437860071,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,10503384,15485466933003717814278588631,
    21056575258845113299422873951,25234812053583903424124520867,28793889887893692042926393795,31888589054840387783786203579,192897863339721828053262338451,100638544746988389444584192049916496203,
    384857012038333838328645174184123,1780620325253137476188684069,2866235766769439041231667557,4569914570403166920609776421,6428033665903380599793534053,8904518345770565513822782821,
    11534536613916152669166028197,14628177961482009725825959141,18184837934799716904091108261,22513094840066506916101996901,1636636623974142131493,0,
    0,0,0,0,0,0,
    1716884284236479795510,22914052084787374848667453827,29104413799946313009374136887,34211445689895280224103467707,38699413057526034888878361379,42723058444643865234721770363,
    46437143236400877887705385919,49841686331488628162944338931,52936687739129362197520813083,55876871074768947496878967863,63031264365486384517798173728038128707,67435085520128903497149939909536966317119,
    70155516645466108928690891197009986917423,72535166862244385599452548264756041683987,74914318577949481511156254018265227170795,76952689425650574021656871895424812356535,78820420568545520128256429069337044751227,80687819343574464809129307710002812982067,
    82044296087431240311987415626367288972003,83400440483714317840498226398633239614091,84585945195463764722212526984165825614383,85430170619285482573849946088499512414667,86097608679082977265739804803112788791651,478471556957424340630668542109252700407,
    478513021808562633158669499950683867271,7118028137040065672903032805] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase4 : Segment quarter 4 0 512 147063 :=
  certificate 4 512 147063 [
    542295257272220551999392854631423920183,522578221624576314773908064435366197643435,87650125370242413225594292461446296230926619,84751600153357903816476778392919143977347,83736236625078849030802732320775465079275,82550399565765627041410308018549908869711,
    81023781658730811255647058447726840877739,79326690220671741456705680674118215766783,77459125251568610605138199108280624517967,75421086731148893272432352832143334445971,73212242372705985367806693595573820593103,70832924462936587462908978227154140337151,
    68282966848351149305203052491073581782051,65392062212272118809310518650141015708735,62500659034545194496968373775362683769931,56481775326633888726141045908280395,50924997368689769931617340479,47520473172295827871221517343,
    44115892298275089288737000439,40247008323985112828532722623,36068563772782188099262155639,31271054717708922442988194591,25699719764386459497265171123,18580789673744528520915061291,
    5271516932672815805827942775,0,0,0,0,0,
    0,3034474393424843536202,20663136132541562612836352293,16952640330303204651155047653,13704860913120406716273674021,10920402343920990523436452005,
    8444522117812296836205070629,6122779942855783360247712037,4264660838132197095527041125,2715422298748879357508077413,1629806848045232355753313701,1472344232190164601401590693,
    176317837683417277231524182757785893,4903061464629223561341310223198701859,34055078783055909197234571655,31115141028937067342282328511,27710824616681882346030500315,23687387032152932487297141207,
    18735324366839568632098916787,11771325694227881498718472551,19827970115795,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,107901861765500,16104474768475139505077192939,
    21366079176580261469746661735,25544278192386062187489692071,28948613512560680335100447167,32043293790040318147649636787,430737017838781782340554819975,100638524464581201873665566113115785527,
    751673851637370777992387119247,1935060607932278939867987685,3175418554341238639690203429,4879097367198339105678901989,6891958967609225319225050149,9368141416021507124642727141,
    11998159702577809556676560101,15246241323599436040161018981,18957039338899994038618014437,23749221555077986406258229285,97000315009829,0,
    0,0,0,0,0,0,
    1846027265247821697430,23687840213326955867725728151,29723440524883665628930640451,34830453516143328778401385155,39163678378862285008907012907,43187304867289685939407948671,
    46746666043601957536542919619,50151190258447147820299979771,53246172767398578339440790559,56186356103037037738824993847,63363733603921763773402325217527204931,67775534020286722183482033554790429332543,
    70495965145623927613842393221477319152683,72875449208902721498713380396238688195595,75084459720855044724945410113251578188771,77292971731744090711253179374628213789615,79160702874629133298718468666306361070447,80857960486480018351511330427203462927143,
    82214437210054374578130618818851205780183,83570581606337461778047410610348170515071,84756086318086908658581119575163378733603,85599979414627261007372676444450084950463,2976734722702055289352327940489180483923,478471546814981597584956329005894486247,
    467879182629238162216809224378253265015,3723656009584290229316968906725] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase5 : Segment quarter 5 0 512 147087 :=
  certificate 5 512 147087 [
    552908319658207281966358527772081506375,511689476659336263077830599434454534375611,85596490231722535967672601333247623565607,84581957491233208236599029651068207468947,83566593962954153450924982452955902218747,82380590750141448675641888257814413283931,
    80853972843106632889878638686922592260791,79156881405037649899216420391200142562059,77289150262162539848646846847014546641751,75250945588243349401456887594926035604379,73042267383290001419593924914254162727895,70492642116278251563648147221571367179267,
    67942518348193340291458107946589600650279,65051613691831890520507346201726432220227,62160210514104966206984610269111922889807,56157256753632647731476418511574095,50460750936821703090117446715,47210969245337308213865909279,
    43651626976939965618371005427,39782743011872234745358846903,35604279561980006500652649327,30806770506905614944471845651,25080693039447981527557671591,17652240150828343488980716059,
    517142478256086288735,0,0,0,0,0,
    0,24373934175422168018181864421,19890934719235926742599910053,16334576968203792187721074213,13241237833682121866691627045,10456779264482705672780663077,
    7980899038337983188530350501,5813899368292142795617454501,3955478041337024910457915621,2560982016087751742582376357,1630109070276763426436367845,1472042000735260944107881381,
    90274748105714433190837212086855157883,9576312294963691449962871983425847,33900392937323036761681824147,30960417404271205499770964423,27401358477879724132488251871,23223140609507112332501027287,
    18116316531369273940920207791,10842795060779880295001590111,11580894447803,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,125495392084508,16568740099035888661446297851,
    21830306718983522732639684975,25853763220654152429435750823,29258060761894655270248155579,32197979635773191682781153707,301746180011329677970587280607611,100638501646870395699645399373899221283,
    751673851637370777992387119187,2089803122066324060841000677,3329858846225738291470647589,5188280163993511290748027621,7355582047083538418217665509,9831764495477805825125860517,
    12616223055489877682910512229,15864002463485330732983468965,19729542983678547415975477733,25139184080617413611215896293,5748837,0,
    0,0,0,0,0,0,
    16414148636064555314818648191,24461628332642038949955275183,30342467249822144148393953875,35294737726946636276984842959,39627924810732603650354809655,43496827683715263525074209671,
    47210912475472275628167760843,50460694176182295990556625915,53710400309800713702359829539,56650564746749869036552555575,63696202862164174211687236261635492931,68115982520444540868633536142207715021883,
    70666272442038867462429945897564104692775,73215897688768227058718337333773445338119,75424742047230971019373403739317292241883,77463112874649653925041759571812214838183,79330843997252277236268805799594651849575,81028101609103162289061091099670764360479,
    82384578332677518515680379491318473659083,83740722708678196110764909238082056327795,84756086257249583364399192943846043030035,85599813179998139802153534833421680447919,3231946416762840246830655619561319076167,467858481894931606905813443155469420759,
    913827188287333384022037682831968359,3723656104031619886709873180645] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase6 : Segment quarter 6 0 512 147069 :=
  certificate 6 512 147069 [
    563542153766929351995445312545791920211,11286094395624337465190615091602708443065895111,85427179896879205891821306447092359631159,84582456032851391492105214534614070432159,83396785147329975085157139715922663510535,82040640751046907229234055068197238280807,
    80684164027482454524110218926187096675011,78986906415631588815312217230634860614423,76949034089286096340108947779012402320227,74910829415366905892918988526923857728419,72701985036631675191740226723507137221595,70152359789902334940626711075420284752907,
    67602236001534994720790718898004837045295,64711331345173554620065923012407574795335,61819761993664737917000846199979928065103,54524139036709743604876872553551,50151247019086555469616614459,46746722822691487509246872603,
    43187380545069646976990350315,39318477690537110525237037999,35140014240643756380556888935,30187743791191634911525964555,24461647425044697429353269911,16723671738446226978465483275,
    388001753992897890631,0,0,0,0,0,
    49930536,23292549956116001776922574501,19118431074457372816560342053,15716513596862993838678656741,12623174471564695553430276325,9993156185026405873859611109,
    7516973727426780282071435813,5504716571514984459301997029,3646295244541852725388790053,2251496987819661501710125029,1475366556142718305463354853,753683433618200157573003658149,
    90274763316283697956339704862125181099,9535762331038039692953601235962187,33745688202123106397885532575,30650970154937230014934583759,27091873449612759790516210147,22913655572015650053633116631,
    17652051210034149720865507755,9759503032954148628678838611,1378463,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,1136155648867926150,17187747934506183902515104011,
    22139810645942042939751139699,26163229359456311192800922023,29412765497095712083841321399,32197922976596518033701308835,175263206845975020839935935662164335,100659240410690127171470643763015207183,
    1622855496389912335128771685,2244243404727450575181266661,3639041643038924325293408485,5497462960788683475817153189,7664764853084068791387898789,10295085343479201416997422117,
    13234286417607303996171830245,16636808330513429579533468389,20656184679663323650379530469,26838027171497108243363577189,0,0,
    0,0,0,0,0,0,
    17497459571806342982334482615,25080673956269821534744316351,30806751469848824233655143007,35759003057506258983691225819,40092190132068853770383461183,43961074115585582166454864783,
    47520416402430795835279215567,50924921718584430803786959871,54019904227534735422953819171,56960049775017959278498614331,64028834359876373235921813589844429887,68456431020602369225191595083708411352119,
    71006554788687309512783051903949708891171,73386204985183166907305312986157974033407,75595049343636007347646672810186211890131,77633420171054680581908471725647736804255,79501151293667217084855781451841708004187,81198242731736209746925134814337225233171,
    82554885608800145237940218998934216381119,83911029984800813162798782886431859249767,84926227359580414176802409092399375225351,85769788149121810624038014448467945525667,1658508461344308544269128600139586277687,457224647786209536876870773569851640007,
    913827188287331022694680922477774935,1947076792833247720251568426483685] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase7 : Segment quarter 7 0 512 147089 :=
  certificate 7 512 147089 [
    563542163909369677189662411544550393955,11020770405345757242804610640610674555635927,85257703388263906290736236764690882171203,84412813370726695913408057413411825750447,83226976351988215995627539479903901094419,81870831935422728863465635307461742695027,
    80344047874898333810945407265135770637007,78646956416546931545224384604661695648547,76779059120162435188449857562342267556715,74740854425960835136427636265589093929899,72361702710265652417625940804719500137443,69982218626704468273097566810603475801103,
    67261953654876658821529887329403390956595,64370882845015735934914420987871523116103,61309172289764040396465409987028437570643,54207226358317333309880244638795,49687000596441861214727343159,46437200006267036373310376983,
    42877857737868567328152816615,38854212369200860405208419243,34675730029840448882040539999,29723459571164954826331917055,23842601810640287431309101707,15795122206306669909609220603,
    203515167459223669035,0,0,0,0,0,
    394705707659668,22365606028694335186370052261,18500669934589491974638978341,15098450234763581923926788069,12159551392126410154092415333,9529533105570106624694372965,
    7208093152863139168759106213,5195533774719812275306580517,3337112447746680540319664485,2097056705158534437613979621,1475366546919345719926474277,753683754739120992708878189541,
    79620182839076235715632457490156865747,18545336649794084208373216790879,33590983466924301933996083627,30496246530270242272583485911,26782388421344669548570184167,22449409149369829898837002711,
    17033043383787227066474465703,8676210995905044925501245771,985211,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,1274112864879168327918,17652013265065806609221519639,
    22449295674211259631426963831,26317971873589230963622939051,29567470232295642447704754611,32352608822329391019009903003,175303746908804109597712598298167651,196600577125722295227016740254927091,
    1622553264935008677835095141,2398985918861495696154279653,3948224430610724473507758309,5806645757583855660886278757,8128387923316995453942547237,10758708432158872703017436069,
    13852349770519372672161628965,17254569461157938386747474469,21737871112013676627269205989,1590429689043172899749,0,0,
    0,0,0,0,0,5784248,
    18426009113170399637354252511,25699700690431672640885361107,31425778185562804266601024111,36223287268309566482207574759,40556455453405103890412112711,44425339436920705836820859799,
    47984662825076615990209579987,51234425636319578974043606019,54329389255803951564806687783,57269534803286050070200454203,65905974884671234550141996057501435073599,68796879520760187910343097108175743587379,
    71347003268562718594282307043717486416923,73726653485340985592456815010556553237499,75935497823511406756559355872886730822603,77973702477148206944091351844799563666323,79671292416290361022405542687327682368339,81368550007858826798959009025636981609223,
    82725026731423289175489979671401484260019,84081337260923439886239214014765013275227,84926559605742044782995265892830460711419,85769788067992181877296691830987516645779,850563401772725760230895654105204461863,457224637645007151721939054811649296571,
    1784818724705920727368293198841923,1987641650730899662005865605922789] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase8 : Segment quarter 8 0 512 147074 :=
  certificate 8 512 147074 [
    574155226295356407156628366160184690803,11533591604678293326807903522347723403543376185571,85258368083381572332132515643419013812563,84243170708611913525251148067843526463931,83057333689863510744343233258000894005795,81701023119798550497697216109676200530563,
    80174239038981842321211034038253830771419,78476981427130966941005898401897220739883,76438942947285991679911959057358796166007,74400572099584918513405624221704381010871,72021586517106799305436371312770104529899,69641936280046132373836735242002029745175,
    66921505154718849807784942784988129301559,64030434324565613797203522977241097704523,60968723769323812106481645917827723269203,53731857364342280226871706621003,49377515558949272486196743223,45972953583620089768784497683,
    42413592416532317757880011747,38389947047864610285246876579,34056722203593526227649497939,29104432855450974793453177587,23068813691326330798809385599,14711811279790508827809745387,
    26975400233231,0,0,0,0,0,
    3145335007360491551178,21593404606165326730596762213,17727864058356034939987838565,14480386872646155610665437349,11696230534901642525366077989,9065910026113807376602843877,
    6744167851175308298081225509,4731608463790595519020288677,3182369924407277231245511077,1942314191024488766885120037,1475366546937360118435923493,385886179140495405267822519305189,
    58352547581783227911428381276073216243,36066674798396197734245370223,33436278731724371570132683191,30186780391470335858922064351,26472903402301077793208699371,22139905222411310241481394647,
    16414016668074372933569710495,7438138675012279830825634111,165959,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,1384802344217933648174,18116259696936125800425163043,
    22758799591945281352020953471,26627438012391389726988110251,29722174976718945398245853615,32507294668062264004385606035,100389327173020184773835969009080289619,196600577125717868008720215701604567,
    1777295779069053249052261477,2708168706433295294612782757,4257407227405896659650592933,6270268827834796723024118309,8592011002791309101617234661,11377074016507830088035582757,
    14470413132636798435667133093,18181513379392260091417805093,22818953090659579926843080357,94246167067045,0,0,
    0,0,0,0,0,11289816,
    19199816149622657858104723715,26318746304836083188752484839,31890062405589484351795104379,36687552589645816602303367923,41020720774741354010440764239,44734843354655854007144647579,
    48294166752035136197321001947,51543910664588795115896507399,54638874284072041806819822631,57579019831554140312146480187,66246589538328526349777611620869975282747,68967352990947106957932165864808183796783,
    71687617922220010392737330423281189360663,74066935811707018037977658972277494846451,76105805119916443084832049045953300468679,78144009773553233599776896480046571328395,80011740875873456977577661119376720466759,81538857283981453522399440153970135634683,
    82895500140762989081169410831653273113255,84081669486802670560186957308350964634191,85097199168581227473384198864528467562987,85940261477331891453202089413455165231491,850563381495267914377489915575769010459,446590801000983881236537582232625137835,
    3565202238927882241113176655919,2028127270794630780254285785923557] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase9 : Segment quarter 9 0 512 147114 :=
  certificate 9 512 147114 [
    584789060404078477185714869458918393987,23067450840077455193424045469848505809892454666483,85088725421256886424841916002200153788767,84073528066769627550205661370588566589899,82887691027738815164465483390181364699695,81531214304174372131928796348940704977551,
    80004430223357654284036057360484937536231,78136865274546846227841086177895907693367,76269134111379394037904719771906567410559,74060455926708475004868301614454540112831,71851445374191342241559473932652816765939,69301653933397699996070778899335860851739,
    66581222808060513908524111216386683212859,63690151957624858621703871883991637922895,60628275248883583816497881848627008967767,53414925352582641985052147127371,48913269136303452331333520435,45663449656661570111428856847,
    41949345984663125016406166495,38080424231439033249336429467,33592437992790218729066040139,28485406130513622173896706795,22295025562787876229480942195,13628481463808415717740677591,
    18178434468079,0,0,0,0,0,
    25149157903456983907431431461,20666158447270742632923218917,17110102927711526133847541605,14017066024662773868621253029,11232607455445342727518735077,8601984715202604470143929189,
    6435287276611667734524742501,4422425666995422784195349221,2873187127612105046176385509,1787873899139989665934231589,1475366546937359568680076837,176804580851635758750682813590455269,
    37064140601757297896598307430507563279,35911988961887823235454208383,33126831491613768671974001091,29877314261892675032385620455,26163418374032987551262706159,21675658799765489536929434071,
    15795008832604078242323892635,5735819940698193617627220271,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,12235609665200967251860654175,18580525018272376470209661231,
    23068284629437870080551553411,26782161646281750056016939431,30031622216829548296471677355,270423820419577554558926391687,100389311962450920598773120443070794051,383985502198730896207290989463735,
    1777295779051039400298593381,2862911220567340415585795749,4566590024201068294963904613,6579451633835326545364795813,9055634082247608351856214629,11840394864509226228589216421,
    15088476494736210350419001829,18954017024170813468775268453,24209217847653910238264868197,5551845,0,0,
    0,0,0,0,0,14960216,
    20128365681763341926446696735,26937773029774562258038753783,32509089130526836971351575179,37151817910982067272087833339,41330243591166931596107025239,45199089786526172648525335459,
    48758394285215024873603402719,52008157096456861407707663371,54948359321563504635376471079,57888485970355173175604808763,66587038058768764309987341549267909907515,69307801491104935314490224806308913681451,
    71857925218634950242505474720085386204179,74237409261621431001048748726375745950703,76446253599791852165151289025687217083327,78314317049685763844712778732117386105731,80182048172278493305850930753126840537919,81709164560104089917247004660157710209779,
    83065973570385098590500511852902359863963,84252309069914359333913854685430567146047,85268171038409472216421357787160048964063,85941590644480534596056631659479455142263,425281680606431572034245584585855158539,446590790859779078229966915691050092699,
    3565202238927882241113159878671,1079939557324588063029876425112387557] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase10 : Segment quarter 10 0 512 147090 :=
  certificate 10 512 147090 [
    595422894512798129363162424939919624335,22482423767278672787251634054128036476510408963,84919248932923986754821367080163897708911,83903885404644931970327912065787676660183,82717882212114646470103621109429220217403,81361405488550193766160376588205209391771,
    79834621407733475918267061138997138526963,77967056438640248587013862615358740271935,75929017938502960200773377620937787216775,73890480937302404247195781271650028032967,71511329181032489129369904440634668127227,68961371607021773700461617754681666049059,
    66240940461402178009263279647716517647423,63349703457467049607958927339438937314387,60287826728433452006199835300177021539415,51853528002138897585064021067,48603765209344932124289207347,45199203234015749406809820171,
    41485080663326874896377514967,37616140020636851650726923155,33128172662230596572182612803,28021103021021011159877618399,21675979948383465681613851235,12390409133691152686169164231,
    1804487,0,0,0,0,51243816,
    24067773684150817666172141541,20048397307420875638681781605,16492039556370727783731415141,13398700431072429499556743781,10768984376007057876862978917,8293104140638963355757857765,
    6126104479834509398209252325,4113242870200250599126190885,2718746844932963033814944229,1633131385005944544961218661,1475366546937359568680044133,176764055644091866090921229314999205,
    5131527595795813808959306267610925351,35757303116154950250145646991,32972126756413838308110600651,29722590628002315253112637931,25853933345764897309316680175,21211393478430365866630580691,
    15175982107666725622834563475,3414493407808427860154845475,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,13009378904273491991943186567,19044771450141569211750648119,
    23377769657705960322564721027,27091608886393479404039637415,30186326952029478660335077795,508108232413725709862260935039,100410060867475454486873783896306862383,749971683981896281661683976335,
    1931736061730180314222115877,3172094017362512600654888549,4875772820996240480033030181,7043074704086268157258449253,9519257161703907601021452837,12458458226626651993168495141,
    15706237634622105043241451813,19880960951610493361546739557,26062803443444277954530786277,0,0,0,
    0,0,0,0,0,149687332250108,
    20902172708992227560519403835,27556818653401218393097996807,32973354451863087641203182231,37616083232319443292090436359,41794490023037250237554821983,45508612602950624334284721067,
    49067898212173545080714824675,52317642124726078099383454735,55412586854742267411684887595,58197970998623263417550834743,66927652712426065782210105087437305648183,69648416144762227112945248748891323110439,
    72198373718782875077568659561550745768975,74577857741486936561053705663910469604327,76616560896196898163649947495069773108151,78654765529551279074943124505215792649083,80352521601900602815182031774444646732595,81879804143225672541062219220239285424871,
    83236613153506690885722283892967286149775,84423280960034917200916967074277312303667,85269998666066438223043099026802079764943,86119208654297839552529967112662442938727,425302439652660908338476988930855880955,446611544834168073286703313406809524359,
    7118028127816692536536530917,1100708764568181133688953682045403109] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase11 : Segment quarter 11 0 512 147092 :=
  certificate 11 512 147092 [
    620579584828582984567962736467842653145247,44876167270008978061517719969958052967891210511,84919913607759243193746567155593469825403,83734242742520236390450739221670370644455,82548239549989941218819314887526213096007,81191762826425498186282627283335599952551,
    79494671388366418715934692029812376769275,77797081449224283981614784791876854059851,75759042949096889444282025359603023418255,73550364744143541463599654862667234776015,71171046854666466354075026338248385795071,68621255413862920587092032539748456109095,
    65900658094461422833763629117417011319875,63009421090526294432458700348387127563347,59947378207993233387622628148009704920151,51389281579494203330107640907,48294261291610910403695184943,44734937912680625736510934023,
    41175557856125795797295827923,37151874699300601530698271631,32509145946516615989548059451,27402076305307030577175956179,20902172930379079633771661911,10997594298662090670639745459,
    1378459,0,0,0,0,405722299430548,
    23140829756729151075619619301,19275893662642322262398060197,15873976194271315870053255525,12935379583089047757512559397,10305361296550758627697708069,7829481070406036693203242085,
    5662179178128664679851445285,3958802578315750948419455845,2409261816682887741207956005,1633131385005943996279081061,1475366537713987531825268325,90503211701579822686704103261095807099,
    10022535238779152307874474991110463,35602617270420951364997319067,32817422021213907394491386327,29413105608958722947995372019,25544429428030875588789799411,20747147046561173125156768207,
    14556955382730499453007858063,397227373980805499155,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,504,13628386748968286819175467171,19354275377101215868591900991,
    23687254685974050564510747015,27246332520283839183312652711,30341012797763477545684732315,300795422722957075845428327745907,100410038049767066164348449786730137883,829199846496160619255227926607,
    2086478575864225435195096101,3481276804934312200187133541,5339698122702085199464513573,7507000014997470515035291941,9982880241160206850186690981,13076521588762092704939295077,
    16478741270177285833988292709,20962345152505942131386924645,1544204739712620411493,0,0,0,
    0,0,0,0,0,169480691131100,
    21675960837531809129333557591,28175845378339697462384265751,33592381176800439711003839139,38080348553655693412119087887,42258755335150128320728697703,45972859025597570389054819247,
    49377402129908692701215689703,52627146042460099819910368271,55722071883010357653630913579,58507437146647668317863939127,67268267366083367253252277567770524030007,69988864624637645865851637266444801741859,
    72538988352157757273552027677201058337799,74748165037901886081047239359159583314911,76957175509289370754801630589688926901167,78825238959173388585454817710132277678959,80522995031532615844827416400842913452843,82050443726347264836283991260304211710683,
    83407585043627239081318839364711914181251,84424776260410508032105120517488049689127,85443795145395735818096015711850648179139,2210933263904775598212681013673209336151,414668605545176778348964096283240155371,851519622268678662999180271337523319,
    7272770641950737657509511141,574196719032329610021371985512590460951] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase12 : Segment quarter 12 0 512 147126 :=
  certificate 12 512 147126 [
    620579792530598528346222665009790988503211,43824722413138869488487484434161416432390431,84750270945634557285275375330707245076875,83734741284138419645956347644463896596979,82378430734365772524457452606774068613719,81021954010801319820514207522600104366771,
    79324696419232863715367876250995119592199,77457131450139626711527528626655958963031,75418926776220445935744126854619518440347,73210248571277001475376615297616553317335,70830930661507613241885456846230270710791,68280973067204584687831201534096963441707,
    65560209594303613820018684572933030188103,62668972570086075813881493196219810911319,59436788504092535865907176775093106512983,51079777661759055709673917511,47830014859741718211977186347,44425433994945477566254287875,
    40711292534789545677267176395,36687609377963225510762777479,32044861735714434390871444271,26783049580369678507375299271,20128384811063997101297994311,9449999179791618513670113695,
    690263,0,0,0,0,3237748877220282530762,
    22368628334200142619846329253,18503390017863768885040564133,15255912832153889556791904805,12471756494409376471492512677,9841738217094459378532469925,7520298264387491922597235941,
    5352996372110120457927543973,3649317550065675106056653733,2254821534021760126282254949,1478388870889913273815550117,676157457538393935144831731301,79869402947107700508261801303982164143,
    9981985272435648911635911534496083,35447912535222146901107870123,32507955882414000980829964767,29103639470157690634427075063,25234944390538287410082154995,20282881734449421491712657871,
    13783167263416542820508174727,286536772590693091587,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,6570904,14247413483129012575165581499,19818521808970408610132887879,
    23996720824776209327875918219,27555779760394442631361366435,30495698643497476980656015767,174816983933540274262837962358425959,111043831593669925348175690422647802119,1619530959411185746337675621,
    2395661363436025033653599269,3790459601747498783765708325,5648880928720629421388414949,7970623094471784162709979365,10600943594072274976420643109,13694584941656146432663765221,
    17251244914973853610928947109,22043427121928473393032281381,90941189535781,0,0,0,
    0,0,0,0,0,1587743553925439426734,
    22449748975293636835095611759,28794872103277050081940736551,34056646498137816280762256047,38544613874991943532147772187,42723020656485252540850506607,46437105457466763130528664503,
    49841648552553387505927883755,53091373575638862596285893651,56031556911278447895576939563,58816903285449827081162001463,67608882019740659052887893131070344762419,70329479278294947336893809746778020123679,
    72709461802072179908030250809153696470019,75088779671266864755536309272645595042779,77127648959193889868964994218621382693795,78995878562577380812922279154982127080295,80693634614654208140049188440907839738655,82221249462968339917396433193285070754511,
    83578889220464343243864473140642417906295,84597243532026381957904594569108963758615,85449942743746863762656773246192651801011,1275607772430340965177470852602427445579,414668592868673192737717689719724034267,851519622268676301815938664716257383,
    7427513156084782228726710245,584809783954855480779374143763958941743] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase13 : Segment quarter 13 0 512 147105 :=
  certificate 13 512 147105 [
    635452078361175193678233750372384673191839931,87476071043398178884032484736884092683426091,84580794457291754094940543366471795970455,83565098622013724067259189960311732048383,82208788072241076944579702739023225229923,80682004011716672223014101021098678129343,
    79154887583326275745947786066312372753171,77287156460723662107308465963070461121375,75248951786814375180433366214002165978019,72870132398400557966838716229614375441371,70490648335131686946276296264594748838923,67940690720546248788570369965495550940211,
    65219927247645277920757853004331584099403,62158382886467787896998304430986548024407,59096339963369897971090574200475426198615,50615550119356920346687769671,47520510942006570041720507435,43961187563075159474629413887,
    40247046102919227035886488519,36068601551716302856371768191,31580577524911126892355062567,26164003965966394409238006459,19199835288147812069363649079,7592900143186000385534265739,
    0,0,0,0,0,25924381631491799796680998501,
    21596426911671134713828853029,17885628887201245680390785189,14792591984170507814747720421,11853390910060418537792293989,9378115137638160129367231781,7056372962699661051919355237,
    5043813575314947723102604517,3340134762493874957842303973,2100079019887715006382983845,1478691093121444344498604197,676157759769848838802125375077,69214822469900238562846574299442530519,
    19416875503617850002332201306467,35293207800023342437151312311,32353232257747013238478866919,28948896946800272926910581243,24770697967893593155192883699,19818635302580228750238845387,
    13009398033568517666656422271,74383448745888057583,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,9716888,14866421318600434265964218575,20282749351373669873025878351,
    24306205853044300119644899723,27710503394284802960390195615,30495641984319677431669328271,195586146611296647827124920942659927,216882987938299490258706915866233071,1619228727956282638799812965,
    2550403877570069604870765605,4099642398542670419079020069,5957761494060898498919710565,8279503659794038841731792997,11064566682733931863931175077,14312648303773572745925115941,
    18178188833190161466845642405,23433691888164190690647882725,5387685,0,0,0,
    0,0,0,0,0,1716886537135939326270,
    23223537103833218403909699975,29413898828214402701564348983,34520930708941123779345746619,39008879196328193652243532579,43032524583444898647935912823,46746609375201910751096605627,
    50151133590045975684702669807,53400858613131451324749351955,56341041939546538687278812203,59126388313716791423201217591,67949496673397970195336046067684657370159,70499952748491779576204294923395354399771,
    73050076455719577857577548626501591077883,75259253121181287390014532404529513698259,77298122409098418654534914764587202581403,79166518145708876629638925857963657663327,80864440351275273549755073456855301133075,82392387506588370898883659120964337930947,
    83580550694621826465776135545136007484011,84770873857846322259792215036146117939723,85644674584292618598474079035922205905319,1297723198309009970742076668381499,414668582727468389436142951711895308491,1703689079033036328874923308042323,
    3881957554338199741049387450341,606077442029854459644904250582209873983] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase14 : Segment quarter 14 0 512 147106 :=
  certificate 14 512 147106 [
    650703102477050381372005663564451811332536027339,87302527098576112091312450444864484005353787,84411151795176962036557669287468744282535,83395455959889028487381441218460795507211,82038979256616898578811283541237683098223,80512195196082600007157363514479975895755,
    78814937584241628147266510920322558858015,76947206441356604904976096853954385285991,74908835613937941343302024625983339172779,72699991235202700970716129444712198116323,70150532141972833834087302670378950169619,67600408373887912889309538396962824328247,
    64879644880704532417845351011782886724687,61818100519527032721498653337668335244379,58755891442919766160792527089075518936151,50306046201621772726254046279,47056264510137377850002508839,43651664746650707788870028283,
    39782780781582977465613683647,35604317340914121257695153015,30961550799973774822554438427,25544977241027915889707584175,18426028270143426021454350887,5116755529071713306300123507,
    0,0,0,0,52557096,24842997412185633555421708581,
    20823923266910595186298767013,17267565515878461729857882533,14174528622035067102976887717,11390070062059022945920732453,8914189826708942824398835109,6747492388136020488362839461,
    4734630778519775538033446181,3030951965680688374263696421,1945638728003215355676248741,1478691093121444344498604261,346192879387634619659487136728677,58581011178886557446724767913288878327,
    37923641636404784871789037943,35138521954289343551935875523,32043785017636410340185967087,28639430817222612100307028479,24461194050158445534759160307,19354369981243978630277302727,
    12080867400120516462939572595,20927548917979,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,101304254472556,15485429154071855956695714015,20592253278332190080137333079,
    24615671991846458883010070927,27865208129484733324320737691,30650327830052550417045031299,100160863577152377426185170404101146955,216923552759920218020206069204961491,1773971232866955173162203493,
    2704844160231196668966878181,4408825195337842604148145637,6421686795748728818768002853,8897869244161010075503607845,11682630035645999990165127205,14930409443641453040238083941,
    19105132751424483721271786917,25287277483936543458648504933,0,0,0,0,
    0,0,0,0,0,1846027266347467608470,
    23842582727461000988698741147,30032925553152881221027662407,34985196039500746486052096711,39473144517664443772272184107,43496789904781148218141641599,47210855807071103492570450879,
    50615380012691796389321706483,53710343641399541566762519575,56650508078348697450643983407,59435854452518950186499279923,68290111327055271666378218548017875751979,70840567381856767922099345856043694298135,
    73220549905634000493235786918350651167735,75600033908045758521800253793043739710411,77638903175690374030396676694286145328019,79507298912290938156592385201813187564371,81035412241395831417939354490190433915659,82563857836924957848500554973478139138743,
    83753184119727289328558553927525765386847,84776689149208397825472487340835315356155,81628181531223153901151414891549079,685203445170983191082515901177399595,404034746084683058990026859407770273979,3327517737208765562712001300539,
    3961185867977396888659679379429,616711273603275329217532232328154138703] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase15 : Segment quarter 15 0 512 147134 :=
  certificate 15 512 147134 [
    5905086498465054147302273416184425709672490715695319,85257038814820900506749185949889745293639,84241675286551749242570590438533774021043,83225813297764332907503691913591186067995,81869336594492202998933534236368073659003,80342386360176012037736696869044925633239,
    78645128748325136657532137693440585437991,76777397605440103742653998628500613567347,74568885594560970949248814994616033350579,72359875062326257462178806837462323663851,69980390978774976837964715885545458766871,67260126006947167386397036404414126953531,
    64539362534046196517403927822464029332563,61477651999086814102921446748450972013659,56840457445401202700647808451362886743,49996542283887751005660056643,46592018087491557145383439395,43187418324003761184344116211,
    39318515469471225282346650551,35140052019577871137666501487,30497266589171593223877823251,24925931626624632341326072483,17497478747227240989452864023,507917979769501714779,
    0,0,0,0,416738891201428,23916053484763966964869186341,
    20051419622132041808941303781,16649502153761035416596499109,13710905533373409666784250981,10926446973379351660974427557,8450566747252643575233596965,6283567086448189617684991525,
    4425447981724603352964320613,2876511673796189273312775269,1790896213869170234703235813,1323948588210771261454108901,177210233993098321326006318896793189,26658782767882500905123322088223328531,
    37768955790673038336210209159,34983817219089413188139616715,31889061383746050011224246775,28329945788954522408183925251,23996966516979682758450743795,18735362145773683939031484867,
    11152317877205457880734992747,12680473282755,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,118897785053708,15949694484631478663402129647,20901757196067337700638198107,
    24770414515202750140863941007,28019912864685789588090980759,347795034985298110043710622075,110794672331626917751559003633785096507,423678813984283078278312109066419,1928713746982985345869887845,
    3014026957044383253619194853,4718007992133014790290980261,6730567370312369383398227685,9361492323617309324668813221,12300693397763426303426445221,15703215310669551887861825189,
    20032076678864163612969516197,1488774432193966848229,0,0,0,0,
    0,0,0,0,0,16568910039665657814346434687,
    24616370855999456107850172847,30497209763956189269434075731,35604222755214726518930868947,39937409839000693892300835635,43961036327426968922827819911,47520359724806251662827129799,
    50924883939650316046610238455,54019847559133563287289400343,56959993115840159729444785199,59745320591319983049957608499,68460584797242200385374421245385970455591,71181348189013542507625631875209367589907,
    73561330692508375145336367809885059552239,75770673511459663942169147380793544512451,77809708932593858716341380672000386405259,79678270822693895955840611097573819913035,81206716438515345185317250310785600262911,82735826648042393088034575700434732880555,
    83926814445557133150759882101840996536911,84961617933285132521255576238099090379247,78001367177540337587260623239,361457977753855857851202117926553176347,404055502594373254503078226369494010027,3406745899723029900305545250843,
    4040414124948214256231664451557,627324338525801199975534109104545941599] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase16 : Segment quarter 16 0 512 147102 :=
  certificate 16 512 147102 [
    11811629081913611175550475997837702610834904928489703,85087562306195697384168664580938126201175,84072032644709463266344511557611415867843,83056170635639637327625942608721576628775,81699527778868034304571671955615929176711,80172743698051306786452390647141884957407,
    78305178749240489058851439008271794443059,76437281452855983030669778025216745411451,74398910605154900191576294651811521270715,72019758869177307870303520387712087495667,69640108632116640938703884879893999686687,66919843660288831487136205398762634318911,
    64028772830145508668275625550248193332307,61137203478636682292623399637119784227935,56508130144228658044475509802550334551,49532314741484489742834175043,46282495271067106009446976543,42723153002668637514045230063,
    38854250148134975162317999027,34675767808774563639150152547,29878239864234240604388494087,24152143507309549808919546519,16568929215087683920663742983,388001753992830748995,
    0,0,0,0,3330126718285202030154,23143852062234958509095896293,
    19433356250809257308652521701,16031438791643609104408890277,13092539949024452282839813413,10462823893923052411809189413,8141686181930388897285525157,5974384280429645396834799205,
    4116265184929431167895195045,2567026654769485466731007141,1636153699735125113730222821,1323948578987399224599300325,177210273607179584222782639776745061,5380760380333282654625981177027545387,
    37614269944940165350968756631,34829112483889482824276216279,31579595254168389734443649531,28020460760686432166237932039,23687462590021162551339321843,18116335430061955706033572287,
    10223768354290398748774599007,1444003,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,1082108052071481470,16413959815191101370108578047,21211242224335428492407179615,
    25079880644781536867374336399,28174598719643161060051224979,506406026970093726187770448243,110794652050455252368430643901609953575,827497683563052887269163485323,2083154020438754222938601829,
    3323511976071086509371374501,5027190788928186975360105829,7194492672000200254076075685,9825115412296980610688827173,12918756750675494429660430053,16475718955448105265219255781,
    21267901162420739446905813925,88185967851237,0,0,0,0,
    0,0,0,0,0,17497459581029715019189258423,
    25235416470403866655717329347,31116236488893541888990546531,36068488076550976639026629339,40401675160336944012329487167,44270540254386615029913193355,47984606156675443854545128395,
    51234368967918406838379187195,54329332587402779429142268955,57269478144108249971390811183,60054805610363575355074907183,67188833578238842811187102729187363879,71351821638927974814691004107862801683471,
    73902111479372846277122665659151589020651,75941313114863665842223181465591886451643,77980514669214933798634414788717363204995,79849408866313936609915562023756165944127,81378352942633824524476487043112538870515,82908626226657242257021947017939582947999,
    84102272480163658536965192187383362490947,82923029220126807588752561518479380959,78001291619672108622797244795,361457967613891412736132240195821816075,404055484847264849832127079381446051991,6653800585396542774034268069,
    2149821709078440826445784436604837,637958172634520851857833759440570861679] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase17 : Segment quarter 17 0 512 147167 :=
  certificate 17 512 147167 [
    11791487896286782637716571184917498476693419555655923,84918085797580388111677036855603310727523,84072531166045246590786175117910756364751,82886361820015468633264080327969432179251,81359743933282859821555677867047084528275,79832793698966668860358840499655183471339,
    78135369913333901089430772362768024671035,76097331433479012636615992496047055999879,74058794432278456683038396146759296848835,71679642696300864360585029698992531870715,69299992438957787826514314824994617103395,66579561313630505259281930747194585879619,
    63688490483487163096427644880945984869463,60796921111695936788530306023784956040287,56175823125465715858804990681354474583,49222810823749342122333342783,45818248848420159404921097243,42258887681332387394016611307,
    38389984826798725042289347499,34211502487438313519121501019,29413955653430933105805036283,23533097892906265710715112071,15640360802705567410081401335,194291795422368860455,
    0,0,0,0,26699303128053697629053665125,22371650639705950602004678245,
    18660852615254076517905648165,15568117943660227362364705893,12629219101023056141212437989,9999200814466753162643951269,7677760871001172142072942373,5665201483634472662009859749,
    3807082388134258982826069477,2412586362866971417514822821,1481713417073998049634077477,1323948578987398674843486437,90731675298683152222000771338911664251,10468753228416604529150873768970563,
    37459565209741360887079307683,34674388850000248944977185251,31424871620279155855144618499,27710975732418341924359014919,23223216167375342396543207919,17652070108725705586004920759,
    8985714922864691032653793619,1050751,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,1218768125759608787166,16878206247061420561312221451,21675469766738689205544356195,
    25389327894116638252251810191,28484045959753763958277048715,340409484637165446959394258291047,110815398420178585800072504327063095575,827342941058142214734801094735,2237896534572799342837840229,
    3477952267955585611396004773,5336373585723359160429231397,7658115751474513351994981989,10288436260298376202560388773,13536820112792920742921748069,17247920368771754435527195877,
    22503423414522411623548435045,5190693,0,0,0,0,
    0,0,0,0,5784280,18426028011859703702545729759,
    25854462094031649240439228887,31735263213830894508547017327,36532753397887227308811127527,40865940481673194132358138695,44734805575721739249967893395,48294110074410592024801807311,
    51543872885653554458880052219,54793560129804914792128416795,57578944282909282834849139759,60364271749165734118372969519,67521627335227889937098082159069301795,71692768599574328664613084794009164059655,
    74072751082786751697490982786149123953635,76282260034955113676562761826026256798643,78321627763088274021335744408178740171639,80020713063433450377293458407370005189427,81550487907250742549901177663053784814311,82911949235799640144938881838192078525075,
    84113238530009565065565016987269417013815,79239942165379325231011740160467,1187272862513959941685374519659,361478724124819548583904841547416127739,789171490192876009054284331718953095,6808240868075683687957757861,
    2190307338813578503863037827940261,659205058986786909103322190871516858495] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase18 : Segment quarter 18 0 512 147146 :=
  certificate 18 512 147146 [
    22975928603555141542616484580819864531110483267843,84918750492698054153073315734262723023219,83902888503920551010908425813109866435035,82716719157890773053386331023168542216767,81190101271148260721363645519978282095263,79662984863050177369443876215005785723639,
    77795419914239349970435790635400007127879,75927356444072951551531197714695643304847,73718678239119613242255960032595602314187,71339526503142011248395460206974383231999,68959710112591765051219437285489568715819,66239278966972169360021099178593139790919,
    63348208116536514073200859846129375024219,60286331407795239266814278190116054242399,54372404602127002850752904133448791,48758564391880149380926606399,45508744921461639747565456407,41949383763597239223759932387,
    38080443120907215978109373347,33747218276636131920444885843,28794928928493580486248565491,22759309773591183178308553339,14557049876189406328349002215,26975400200459,
    0,0,0,53869864,25772661413658203923230507557,21599146994945411074474592229,
    18042789253136649655962225445,14949752350087897391809678629,12165596012343384856266133157,9690018017689594827402202981,7368578065000641768902709093,5356018686839300476940701477,
    3652642096249759332119334437,2257843848750940696125000933,1481713417073997499878230821,677859625092591477018650265829,80077097356776890733044347396497918127,10428208213833258274433444268624215,
    37304879364008487901770713523,34364941609889646046751394283,31115386601235563550027319815,27246729309773647669469743627,22758950846040218176488540655,17033043383788353516271405491,
    7747661491437857416559003975,329799,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,1311008609224850870566,17342471577621043267951495447,21984954795006779997313304935,
    25544051528006998581280639371,28638731805486636943652751751,195099388585375117994823051470866779,110815367996566595813022856023554574595,1615904181754184013153908389,2392336817233926408007694693,
    3787135064750757796465130341,5799996655956285822983847141,8121738830930812602233929189,10906801844665348535843831333,14154883474892332657673616805,18174864286988062291443891237,
    24357009010312779339814320357,0,0,0,0,0,
    0,0,0,0,11289848,19354577544000388320710658307,
    26628231323880800844154997223,32199547433857574593741097599,36997018728447975365668506355,41175444408632840239443544911,45044309493456886870535867291,48603614001369111682157415379,
    52008100428055689272043244543,55103045158073005034074442783,57888429311177373076795165739,60673737887966766981831298091,67854421092216937063009061588951239711,72033549386448703317893681408458667299843,
    74413698023150705616348542712067636761563,76453231945358081148398136822556370998187,78492765806708314675410119436627455677295,80192515721061316022657648637762022937387,81723121332366118604404437130576040268507,83087074943124800027117161607286502134407,
    82258800538218767920250474459401982503,77537441857386622344389724611,1742024667070076120446935959899,361478713984852685616907785656925505771,789171490192873647871042690737948787,6962983382209728808930738085,
    1142206564718563116276181873743888293,685913778500616019093710546584306546821259] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase19 : Segment quarter 19 0 512 147150 :=
  certificate 19 512 147150 [
    22976151627340794704261577892775708760605990064403,84749107830573368245782715530162629022079,83733411995295328545514790047072745460203,82376935312305608242957486035300459975247,81020292455524092027001206778473800635051,79493176047425999003674879993517986747139,
    77625611078332762001015123989896237355859,75587406424695990828883968539609398154135,73378562066253073254032344006792617464787,71169385360226563855925120306840446571527,68619593919432911937849275609804055352367,65898996620313833460760267609991693734987,
    63007759616378705058275323680927982589019,59945882867072601373178844259918042076255,54047886029124581265030509245338707,48449060474145001760425774139,45044498498815819042946419731,41485118442260989653487127519,
    37616177799570966407836535707,33282952955298755900509391691,28175902212779600453302717159,22140264159186773180197276271,13473738949673244696793680339,18178367359211,
    0,0,0,425552164749204,24846019717709455388481143909,20826643350166857698190870821,
    17424725881813865705429289957,14486431492881143612910718437,11701972932905100005610376997,9226394938233295578236964837,6904954994749700158082764773,5046835890044128291871575909,
    3343157067999683489756532325,2103403556848426645835074853,1481713407850624913267608421,677705203708601639620162373925,69443288601064410663677154396816034007,20288404686035058879292147911019,
    37150174628808558087730268607,34210217985223784204307106291,30805920462433405336485104143,26937244281505557427523717643,22294704414171025984770509291,16414035548318058275336882603,
    6045323867657839175023888699,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,11771325445174287716489431131,17806718009490236559248296223,22294439823274870239259363691,
    25698756263208054845118024075,28638694035775894773153761663,99911643467880553857187219906486028623,216436774900422785474761975407233259,1770646686664856547516298917,2547079331367971528980707621,
    4096317852340572343188929317,6109179461974830044907748517,8585361910387111851399167397,11524865206782774300423077285,14927387119688899884858457317,19256248487883511611039890213,
    1442549482863414392613,0,0,0,0,0,
    0,0,0,0,14960216,20283108195897387047419709731,
    27247276947508583428876896759,32663831644660882092324588171,37461302939250156964278012667,41639709729969090359472196439,45508555925327205511916555167,49067860424014932386776484823,
    52317585456324905963719035907,55412530186341095276020468767,58197895449978405940253527083,60828461521857127310860127275,68021061349732869703654144181447101467,72204355143362091524153244889124404794367,
    74584503780064093822607530294931057841111,76794511192730894486763595140815344341923,78664236177609720832330356700054465909607,80364650685678243719488896174736700117791,81896585524978889245547933354511104381647,83266022201220396217180646654329239048827,
    78606484331512611243910592696859,77537366308742890766932150711,1013611046175964543212361520712011,361478701308346681858874244655707146459,1541350564369901567486559728355423,7117725896343773380147904421,
    1183744959396300220392606213120491429,685892697782977509235832962389328621619355] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase20 : Segment quarter 20 0 512 147174 :=
  certificate 20 512 147174 [
    22930747331891817853791907805121171836235301458207,84579631321948145780389656224877811503503,83563769353453052241875859703901196292599,82207292650180912663079736730430850536027,80850649773116977172065230132623542260407,79153392181558414917007215481001857258255,
    77285494905456328163884358862698467038043,75417431435289920072392616841224587809695,73208587076837098977226132805456277115867,70829269167067701072328993897788900283407,68279311572774576038588444604152562717747,65558714253373087956667174559606819001423,
    62667477249437949883955688310524864664671,59605434346622479234287354065551498908767,53723347649082711128383681112642643,47984814042276935468614618167,44734975682391367907009924111,41020853120924739533525584859,
    37151912478233590387901041555,32663926239584775867630652223,27556875487842248383502093019,21366476030648318610868832863,12235666619555981115533494723,1804487,
    0,0,0,3422540588147140427850,23919075790269774398345463333,20208882210298976855195765285,
    16806662528919811429022715109,13868368139969075486676733605,11238349853448800206689324965,8762771858776996329071726693,6595772188749170334668312613,4737653093248956106802450341,
    3033974280427883341542182565,1948661042732395924445252901,1326970902939951830223113061,346985170684276053672836332800293,58788708123856948127966117033570748663,39625847070813395959601793403,
    36995488783075685102421674443,34055513250023853840443705851,30651177939077113528875420179,26627740363771535706996869643,21830457991525205280151472615,15640266327694531607935453603,
    3723978436077644002141931819,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,12390333299093580480483592319,18270964441360555200696125735,22449182346632287946842999151,
    26008222402007961808602368391,28793379881508767758462388599,110545452223590616960503014511458896191,216436774900418358256183975877232847,1770646686646842149006816933,2856262128163143164293953829,
    4405500649135744528258054949,6572802532225771656801401957,9048984989843411100564405541,12142928559676828576829652261,15699890755244081225361112101,20337632688778960929562147301,
    84880990319909,0,0,0,0,0,
    0,0,0,0,149687332250108,21056915213902900094881827135,
    27866303672445936048433400331,33282839480132303233300204183,37925568260586407084373805831,42103975051304214579594005343,45972802357196398253390367655,49377345461507520565551238107,
    52627089374058927684245949443,55722015214609185517966494751,58507380478246496182132444203,61137927660658160174251346983,66751970064630901809118894489046039,72545302104008455045481883618272791172087,
    74925783027427003640659282031811861091279,76965815389850408254142067985181520565147,78836038835227682958561431969717005423451,80537284131076029378824417686992337638163,82071378945587502831003677139506614932163,81428398074747166531769040651417883243,
    76764088195813858968853678603,77537290750874661802535881127,560507210715425816704883372175624507,361478688631843095952479932878478461131,3010450325757330200400158967875,7272468410477818501120917413,
    1225242789257247872230669139106660261,713504644012955670169681222975790776823204011] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase21 : Segment quarter 21 0 512 147174 :=
  certificate 21 512 147174 [
    44697935607418979771449131196100224221554512175,84410154833605342590054247799890058973595,83394126691328356661998110962050293305859,82037649988056217083201987425561241096807,80680840957492808477703367288921444356803,78983583365924342701150478537264388969239,
    77115686089832149796934771020424503726951,75077481415912959349745388229088296080299,72868637037177718979521252750073000498147,70489152973908847958958832785122059818003,67939029226116249810734170515534467699771,65218431906714752057406342991005372912723,
    62327028728997731265378481721376220943455,59095010796221254827056015668517435544675,53236569789579669622352606130639955,47675310124541787298357939251,44270729259744421302484012043,40556587799589615313403775955,
    36687647156897340267872390031,32199642019559222232099261239,27092572387571882956675091151,20592669021867304050125605459,10842832895062113521262954927,1345687,
    0,0,0,27474526856088513518303232101,23146572136285862833960568741,19436076343288892407155247973,
    16343341671713057650123754917,13404745060530790087338905445,10774726773992500957524086885,8453589052758451558465720485,6286589391953997599843373221,4428470296453783371977510885,
    2879533988525369292325965541,1793918528598350803472239973,1326970893734594191877819237,177656451956190761824632623736310053,16253422398704085900698209639176358167,39471161225081649424022964623,
    36840784047875754738558274007,33746047111222820977119627779,30341711809499452702339009047,26318255335503445465050843663,21366192670190081609852586471,15021220704067875473010493851,
    415675245603823651099,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,504,13164102538164979320659085467,18580449478853143929293867311,22758648485434447260031125871,
    26162927137209018622195566979,425166230661552733500158183791,110545437013023770637079395238175295795,422728075977443505055019758471343,1925086969325983062930306725,3010702410824270229463808293,
    4869425950841589247689571045,7036727843136974014578244645,9667350574210382884092034213,12760991921794254340335156325,16472092168567730395669052197,21727897454996663277838710949,
    5026469,0,0,0,0,0,
    0,0,0,0,171679714517724,21830703351665854250373646679,
    28485330397384415117719669275,33747123690934485381732666019,38389833581922657754158271247,42568221473951161184119917415,46282306274931545873958341547,49841591884153341270170307551,
    53091316907238816360528317447,56031481353411344281331698719,58816846617047529045590772779,61447393799459193037642566691,67077122424265555895063557603625999,72886415197881795270543820581435393807347,
    75096921091339357418699609963457101009863,77137285760751824083649453786359306228627,79008339953353987290191076087792049984339,80710582170189317234077243455061482083083,82248996975687275418387437964738162725559,77814550829801948904477595832927,
    76918755142856302538819766783,77691957707140477409289636247,581316943168985354608146893965592875,350844849453756564754757132401594190007,3089678488271594537993702918179,7581953429522536156456320933,
    637958142209668502798979650235322517543,724633344889363563380772910419941758454319291] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase22 : Segment quarter 22 0 512 147217 :=
  certificate 22 512 147217 [
    44698458323669891553534217388970656693818560827,84240512171490560203077930637920404935079,83224484029203661082120361657180683899407,81868007325931521503324238120691631657587,80341057111907633994687373763233833652943,78643633346557285499998124588113454600995,
    76775736070455189075468710489757960278895,74737365243036515841207489161154837681075,72528520864301275469802762061353411351531,70149036801042307970735216196300435592219,67598913032957387025958028383636579587135,64878149539774006554493840998456675538007,
    61816605178596516529553700241375521707107,58754562275781026537071675701514371273827,51671905673376757742480847803471,47211063701895967143494716467,43806463938409297082429344775,40247064992387410314348104651,
    36223381835561090147776629639,31735357808755914733582912303,26473545662634530337118653123,19818880893328849480797162051,9295256665656447492790258075,690263,
    0,0,55183144,26547885141693019811406332773,22374370722980226963724159205,18818315212626369202505469029,
    15725278309595631336862404197,12941121971851118801318858725,10311103694536201708358848741,7989965982525524345081516325,5977406595158825415847989477,4119287499658611186908352549,
    2570048960275293998645235493,1639478245937223739376094565,1326970893734594191877786469,177656486618511867579887845086873829,5588457325303673631014954001685563695,39316475379348776438781512095,
    36686079312676950274668825059,33591323486556959134608263691,30032226781231363010215905819,25854008903634253273399953935,20901927348853831489891076579,14247451474219850319158741395,
    304984643663955396875,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,5260152,13628367868725728477028288691,19044695901498964633912936759,23068114624236606023396297075,
    26317631872408948986059000191,298893946812948635583015556712803,110566188453349504981638861684801030431,825640773393444345817487329415,2079829483460028182829545125,3319885207637456263286601957,
    5178306525387215413810313893,7500350922611287662252932005,10130671422211778475963595813,13379055283911680653596507045,17399338327480328344243681893,23426740545876357911060166501,
    0,0,0,0,0,0,
    0,0,0,0,1587743555024951120054,22604510369671367297768622447,
    28949614617411095202980858411,34211389012271861401735301807,38854098903260033774093765399,42877744290375612869879335791,46746552706800738615432186799,50151095811110735027619072995,
    53400801944730279189084933131,56340966381679435073033538591,59126312755849687808888835111,61756859938260225901033753631,67402433220882425395849340943698955,73057553261794139377178168056868225422315,
    75268225308741290462316901769521337504703,77479229622122568565578169825952927159179,79180807245252290162455335523395670610759,80885209437298448033642893807893363364607,80431821819586038397607093713608282795,75990715626327294141120318035,
    76918679594212570961362192879,77691882149272247895070443915,308268088728832965576036674383147419931,350844831705410220044520605104287369383,6034528297405458631774764901,7736393712183663221626175397,
    659225797749368699059690183318516451391,753442657384761529121703016219995713474278574279] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase23 : Segment quarter 23 0 512 147229 :=
  certificate 23 512 147229 [
    87128813033319390819900935906978252854237515,84071035662865337737684294871883317547447,83054841367078965502242612352311074460191,81698198510307352808962375839939487175295,80171248296273561778830636819565084873435,78473824530923203612734830164461354717999,
    76605927234548601104867452223605465125751,74567390253630454756122694379803424986043,72188404691434745152985702952583824118771,69808754454383981742880942107751060083743,67258630686299051126697197377985086952515,64367726009655201422320730505421934072923,
    61476322811655761354054049711076015379555,58414113735058398314842798125399803335775,51196517327142704375211663791183,46901559774937446936383261743,43496960011450777425006595075,39782799671051160194386594759,
    35759097624758908549167123323,31116331093041934150881250083,25854500048231246788737141431,19045073875323337532981021235,7438138739584897336317741447,0,
    0,0,436568756520084,25620941214271353220853810533,21601867078201673587440437797,18200251850526957288827309349,
    15261957452370863159453962021,12477498892412833401981030565,9847480615079902459193610597,7680783176506980124231356837,5513481293452980696416440677,3810104702863439001839226981,
    2415608677596151986283794277,1484735731803178618403081637,1326970893734593642121972645,80305545742070597611913350250218244223,10914976167396067104813934441122119,39161789533615903453472917931,
    36376632072566347376443034091,33281876237221858299620854291,29722741752963272768269912607,25544504985900231552805964299,20437662027518707269836376543,13318920849995221152296667531,
    102054691855938062583,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,8930424,14247375713420522204681701575,19354199828457484841024391487,23222857147592897831005981043,
    26472336607608879349989509499,339537955511316332543865637046619,110566165635641116659113527575224305935,825640773393444346367243143247,2234269766121154698243585701,3629067995209256411500918949,
    5487489322182387598879439461,7963973992844214874563394405,10749037015784107897836518309,14151558928708247880781347621,18325980023465104579721476453,1387101160946251314597,
    0,0,0,0,0,0,
    0,0,0,0,1735333281209648877886,23378298507433194453774862727,
    29568641342349573722444204599,34830415737208088121384897211,39318364224596283894122416931,43341990722245930961571318643,47056056624535886235933019063,50460580839379951169539083239,
    53710286972998369431098100747,56650451409947525314979564575,59435778894650720672347163687,62066326077061258764424973343,65981918710947224424830472981511,73398832509157068538043034190765810947047,
    75610003016612552158354371455446688732087,77651530740238979048300088381743410320255,79524246467826047250620440215898143986495,81061830546401343249676339604513614729971,76864141650804910527101438562975,76145382582593109198118292035,
    77073365439944318046763944419,157152082872257736812793530747,308268076053564902152724930687393351947,685284982010854989799554069124991123,6189270811521488804482449253,4119487374952356523034279247781,
    669838862671894569817692060094925031503,771502556713528868097785914067486464612762036408535] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase24 : Segment quarter 24 0 512 147215 :=
  certificate 24 512 147215 [
    86955269109256360354206403499335055902251351,83901393021023061432864772908063076553155,82885198704954269922364863047441465020971,81528555848182657229084626535069877736075,80001605613866446923894083150012536099559,78133874511556146411583053238943924163383,
    76265977215171630710814243155188112724867,74227440213971074758417238426686484321219,71848288498275892040796134023584381932539,69468638261225128629510780995015500141607,66918348319358315295191252302469787227207,64027443662996865523059898936751768507483,
    61135874291205639216343151700376870458471,58073665214608266503364159393213731738719,50879585315383066133323418375243,46437313343068254744665263147,43032694699337899341899860987,39318534349714910074357943231,
    35140089798511985894776081267,30652065771705684030785456923,25235473323292768269206751915,18116524352408278400953518627,5116755519848340719622392175,0,
    0,0,3496471684036691264202,24693997286849686629227611941,20984105938333792744445365093,17582188488409530975565958693,
    14643591868021905775509524453,12013875812956534152815792421,9538600049757647781245538789,7216857874819149253553476069,5204298487434435924736725413,3500921906068267366525915301,
    2260866163480121264894005093,1484735731803178068647234981,679407050141896360756615859109,80305560953877802416701504775364135091,21239123350059788604648394049883,39007103687883030468164323771,
    36221927337366417012579633655,33127152612554870007446800919,29413256724696308426297838111,25080258563254411398009817611,19818654192048412578590558683,12545132721456766583035332995,
    22027127752927,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,94706646524252,14711641034756773424289188055,19663684856725575632793372995,23532304387705752529179707763,
    26627022462566250821882644851,194612600853728345133933561648810319,110566137747327909572031639661119064315,1767322140444743523360912357,2389012280255199819216565861,3938250792004428596570011813,
    5951414623888232318310955557,8427597072300513575046560485,11367100377919548609607318309,14769320059352756138239539813,19562106729253212034096642085,82125768635301,
    0,0,0,0,0,0,
    0,0,0,0,1864474010421177160086,23997344131062103488226560411,
    30187668067286926342067784263,35294681058545464141387532999,39782610656466602535570213675,43806237154116249602952006523,47520303056406204877313706939,50924827262025771874158119915,
    54019790890732391151624981519,56959936447437861693873523743,59745263922917685014319238179,62375792215862291078060379163,64696759922671703835433208835,73570302880068378216458146117109425476575,
    75781805694512923887056526091357774681007,77823998032137272250338381958149810656119,79698541427936222149811307137050323587891,77411202899254267179620596115772135,75217324176597043421931080339,76300068428325982183426853431,
    77073289882076089082300533203,1266346282514090234157945457003,308268063378299256285760114407516162299,685284982010852038320502103798040703,6343711084977257681551196005,4198715688591571685043080658789,
    691106520748131489017799567555520514147,771479854563084867374055453571008588935450153488611] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase25 : Segment quarter 25 0 512 147231 :=
  certificate 25 512 147231 [
    86781725164424152356684539913268589020453223,83731916512397838968651728762743366914515,82715556042829584013893671222555206685239,81188772002597492417475189926484384191127,79661655614781808997800533565544507478767,77964065695931977716040022313772111500099,
    76096002225755666105414588870885170058123,73887324041094640921285896275717737649099,71678313508859917762809330638511957414911,69128522068066265844734639425998845940779,66578232126199452510414534272700829635659,63687161296046216499833113902003878138975,
    60795591924264893712250058087042042303591,57563075490425159377997038159299835466847,49222867501373886294852537419,46127790535866049195920886823,42568448267468707150114720759,38854269028378659954329291703,
    34675805587708678396259765099,30033039046768331961051941647,24616427708889484171069426335,17342717334402765903314422291,498694607182823983451,0,
    0,0,28249448352650411350675866021,23921795864320678723210135717,20211300071323708296404814949,17118867631202777196666998501,
    14180271010815151996610597029,11550252733500234903650521573,9074674738828431026032956005,6907977300255508689996960357,4895115690639263739667567077,3346179382728864058525503717,
    2106425871577607214604046245,1484735722579805483110354405,679407371262817195892490390437,69671752198167739903825917329655580891,21159933868451691295499774282095,38852398961907598590885497287,
    36067203712700554620446673407,32817667584287906215297681951,29103771696428218184351812131,24770754636295891190898395659,19354388870712162458629048787,11616583198542833900737595767,
    13780052084935,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,110101154636284,15330648870227068665357994215,19973169894218163811568159047,23841770526506785392638036339,
    26781727197766181185746078063,110296232115556733430646047625707080003,215990561860127933903401122252540131,1767322140444743523360912357,2698195067826999417675069029,4247433588799600232957065317,
    6260295198433858484431698405,8891220160980184861066541733,11985163730813602337331821157,15696566209041982049959360869,20797628981354884760495077157,4829477,
    0,0,0,0,0,0,
    0,0,0,0,16723652544576330348708857983,24771113360911255091875252655,
    30806694792224278961624255063,35758946379881714261416184527,40246875977801726755692055347,44115759961317329251856616323,47829806974141352497814571967,51234312299517234152958954479,
    54329275919001607293477850127,57269402586240020457238694943,60054730061719843777617300515,62530496951063347891653577751,65006226061471610798850444283,72179766218957173825209151077511039959,
    76124081862872730420451723539731637932967,77997129917751086991107671211157476479855,77940188488472584310358177616311915307,73979742963398772646621186779,75217267508195871286199585415,76299992879681125255885359659,
    77227956838343030039205349831,810628532471692896827044313827675,308288819889227391838384810545347578091,1338447230490018588169374263003239,6498453599111302802524176229,4357017365580966089712175841125,
    729448612270049986561212147034858467510387,6022991943969300296226390523999395587413835156602753267] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase26 : Segment quarter 26 0 512 147267 :=
  certificate 26 512 147267 [
    86608181219602085565172837109827950998722931,83562273850273153060181113398609411969503,82375772197244419202284234613969713140291,81019129340462883644695432580912435827363,79491846799147727111717830762609818931963,77624115676555016994573961783105534497611,
    75756052206388608903082219761769127777171,73547374021727574047546970249499544687571,71338197315701064650620337607314831676423,68788239721407939618060956958166881735731,66237949779541126282560259621132781196367,63346878929105470995739443827985466037347,
    60285002220364196190534030253373140505703,57222626969984931086832106008629406471263,48913363574415366637496929351,45663544103996857004202888227,42104182946132457030153210867,38390003707042410384056486835,
    34211540266372428276231113571,29568735946499092983887629059,23842639589574401638662867603,16414167811487706771286919683,378777255506313283903,0,
    0,56233768,27168064133344245109416608869,23149292219542124797170567717,19593538940661185091755036005,16500804269085350883405647845,
    13716647931358852747445326181,11086629654043935654485283429,8611051659372131776867717861,6598794503460335955172020901,4585932893844091554598441509,3036996585915677474946928933,
    1951683357461576493214257061,1329993217687146797501599205,347856680472025196232644508273573,59017171719719919772194060424438728955,41328052495998635010559773059,38697713116174725605576903123,
    35912498968276126319821654535,32508201454710245388761270819,28794286668160127942405786147,24306508213650071036102281735,18735381044465239804238006735,10533291161492604297653193067,
    1509547,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,1028058256251912310,15794895311320759893416446195,20437397427396927137699531083,23996494160397145721666865519,
    26936413043499054171121781095,110296219440291087858973533188252092727,215990561862541358324052381071919307,1921762423123884436210660325,2852937581961044538648082021,4556616385594772418026190885,
    6723918268684800095251609957,9354541008981580452938103333,12602924861476124993299462629,16623510127276304305459280037,22651214577145251927005148581,0,
    0,0,0,0,0,0,
    0,0,0,0,17652220984629691618743126199,25390158984539037676664261059,
    31270979003027587009963559523,36223230599908394346610264795,40711141299137976875720706875,44580006393186521993330461575,48139310901098746805086260163,51543816217252382323215600627,
    54638760947269697535490984975,57578887614508110699184720927,60364196191297504604220853279,62839963089864380755044797459,65160930796672667612443642871,67327118219635040178884873171,
    76296382980999044424669093219259748324255,76278998205524680569994422970558026595,72742142851508946006239021855,74134428809131645631929780943,75371934464461686893020482171,76454659826724694725691214363,
    77227881280474801074741938615,891837360391531032958497858423115,308288807212721388375499174723482077399,2693382909565081892619955325007,6653196113245347923497156453,2311922577953807101830675731808101,
    740337834941815301710316801456866252933251,11741043320748921110114125007491925050771087358333187] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase27 : Segment quarter 27 0 512 147313 :=
  certificate 27 512 147313 [
    84578800513885864283057822122826579480959,83392631188148457480303364093808522039787,82206129535119723623587076929886234481235,80849320524838714950333570300160291345071,79152062933280152695275555648538639897351,77454306840648429023972703516953072931671,
    75416102187011648181615582770350247351199,73377399032311609442147315402177929122779,70998081142824621140901846918595242497039,68448123548531496108342466269378573079607,65897667432882790383298851591710312240211,63006430428947661980813907662715320570979,
    59944553699923977571956823664155743753323,56712037245791920441150701169497644307551,48603859656680219016996097091,45199297681351036299583818783,41794660138930251481341725675,37925738394929532300882611115,
    33747256055569120777647655771,28949709221561740364331191035,23223593975171118090214279815,15330856884971545689487411699,194291794872545904935,0,
    0,447581053323412,26241422437377481626401949285,22376788574763571419813104485,18975475578561773178076909157,16037181180423693447213011109,
    13253024851902552949598015973,10623006574587636406393787109,8301868862576959043116487461,6134869201772505634249954085,4276750097048919369529315941,2882556303254549861094969701,
    1796940843327531372241211365,1329993208463774760646823397,178062100148311018897945762772306853,5837679969874279214680501519998077207,41173366659490260511835720083,38543008380974795241780611551,
    35603032838699591942947899919,32353477820819885609488255527,28484782750426106771634752039,23842261781780878294628469255,18116354319529013634411334087,9295237730066896581465278815,
    1116291,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,1144974390766525812950,16259141743191079084620089599,20592139950754344845283199311,24151198895597076085597407599,
    502537445227274414884849224031,110316973415918022954995311178944203047,421856568555692346278146375501995,1921762423123884985966474213,3162120378756216723717174821,4865799182389944603095283685,
    7187843579596002453028452645,9972906593330538387712063909,13220988232816923343415589157,17550151823261080539863332773,1331652839578844083237,0,
    0,0,0,0,0,0,
    0,0,0,6046424,18580770525993748273830004963,26009204608166820261386193367,
    31890005727964939629520030319,36687495921244644466638916327,41020664115563554461386967875,45044252825056840085022444431,48603557323744567509705329611,51853301245520472565161626611,
    54948245984761160364047633423,57888353753309143562575940639,60673662330098537467612072991,63149429228665413618436017167,65470396935472574026105097203,67636565459745643626866478027,
    69493192296572822886872255383,71349781345241388903183813467,72896847586708876370102422291,74289114654864518617238375107,75526620310194559878329076331,76454603167545768726974761487,
    77382548236740616131807021479,498159078637195276669848966531811643,308288792000914183865859206990121453767,2693382909565081892619955324967,6962681141513437615687335781,2393052255063484750916835496951653,
    780385058991389208817514937617553801141405843,11718481500737240322125470676222016568268867094253839] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase28 : Segment quarter 28 0 512 147278 :=
  certificate 28 512 147278 [
    84409324005260661160477300190925006868879,83222988546306171504077285212886163886587,82036486872995028043709327625016625042015,80679677862714019370455820432340728484539,78982254117646070809192852845603917763347,77114356841553877904977721789516335911775,
    75246127197605587096530787988998801101735,73037282839152756328777154852461042078691,70657964949675671549026560468776286852115,68107841201873169880488191617810524673083,65387243882471672127159788195479079883863,62666148062006916477901405670166623196263,
    59604271332973318874962297907920960197739,56371588725351692151166937100296896451675,48139613224811026275589360707,44889774864926585163647355931,41330413707061059289623694311,37461473073593282180853959587,
    33282990734232870657619004243,28485425010758432865747700463,22604548360766708092170111607,14402288463364931242210560483,26425577244939,0,
    0,3588849525099463279818,25469221014866488118893955109,21759027444137077013256031333,18512154721355019399177916261,15419117827529639720562282853,
    12634659267553595564579869349,10159383495131337157228548965,7838245783120660342633321381,5825686395753961413399794533,4122309805164419718822580901,2573071275004474567414239653,
    1642500560666404308145098725,1329993208463774210890976741,178062139762392281794722083719367589,5816920921166645275387012580629367091,41018680813757387526527158691,38388303645775990777891162603,
    35448328103499661579084466711,32043992801776293304370989611,28020555217246217545663679015,23378015349911686102910437891,17497327594592786914828814787,7902422904263458952427243859,
    428107,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,1237214874231768092950,16568645670149599841554499847,20901624979022435087296334163,24460646135708805433552963947,
    338507999060472817388717641632087,120950779635091362823910341380845226263,823938610460336613831422888071,2076202705785011501380514725,3471303166328016322175677989,5329724484095789322526799781,
    7651466659070316100703140005,10590969955465978550800791845,13993491868372104135236171877,18631536033379901895240365669,78820791104037,0,
    0,0,0,0,0,0,
    0,0,0,11551992,19509320058134432891927824643,26782973838014845965128010215,
    32354289947991619714714110591,37151761242580894586734676719,41484910538210501065979988811,45353756742791988255279123347,48913061250703087167060937679,52317528778700361241444027383,
    55412454628473991661775195155,58197819892111302325941111839,60828385963988897796640902171,63304133973088716568977148939,65625101679895876976646196203,67791270204168946027584687043,
    69647897031772753250668546959,71504467190975387788399250255,73051533432441749355411016459,74443800500597391602546969271,75681287266460375485082864223,76609270114589338196780583423,
    77382472678872387167343610263,265691262089794385415765610632530544939,308288771718504578443301351794954520755,5414953777923441485446840101,7117121424192579079366672229,1266740584453451844883943993208536869,
    791513759865200953601757358178689160386037923,12000754045260419640332154767904988954791330582350762271] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase29 : Segment quarter 29 0 512 147310 :=
  certificate 29 512 147310 [
    84239847496635458039077369879672092529051,83053512037680958710090206363882440593927,81866844210870332463831578320147015602795,80339893996846444955194713399807983653575,78812445281739492509998728520187110691611,76944548005647289935557055706962519561067,
    74906177178228616702477002459829145244591,72697332819775785934723945221093736256491,70317848756516818435656399356109479973915,67767725008714307095711473588041567081535,65047127689312809342383069602760168871003,62155724511605701742076624753115910968427,
    59263822792250690652733420894756345713771,54680441531056426655672062911447372891,47830109307075878655088528447,44425528442279638559121443863,40866148385724809169595075551,36997207752257032060825308059,
    32818706523429563159035546439,27866398285821080246191262435,21830760241451625559696444011,13318977536848770160411052495,17628611512555,0,
    0,29024369839988936596437942949,24696717360882576555582802341,21141266304251182321507290533,17894091359237593085916565541,14955494738849967885860164069,
    12171338419552199972708274981,9850502920585710441351959525,7529062977102115572027348005,5516503598958788678574855077,3813127008369247533753455333,2418630992325332555052798373,
    1487758046532358637416271909,1329993208463774210890976805,80534009339173926852062113148698052735,11320634289586077834461730250508619,40863994968024514541285673395,38233598901352688377172986359,
    35138861964698628715760388639,31734507773508203062492072499,27711051299512195825136798247,22913750028576561882855770623,16723558373968134347587684795,6354827785392987345347676483,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,10890898281245606987481175,17032892102019918483002329359,21211091117824593850661505363,24615350880132107834271172967,
    194125832924281777498903643621034319,120971526006052636294693185452504697095,903166772974600951424966838347,2230945219919056622353494949,3780485963123187958562698725,5638605058641416037329614693,
    8115089738526615349868378213,11209033308360032277451552869,14765995513150657512593602469,20021800790374232207735862629,4632421,0,
    0,0,0,0,0,0,
    0,0,0,14960248,20283127085363318526067673379,27402019452419256512995133947,
    32973297774239668269079136907,37616026563918271156426017531,41949175859546751186008640339,45818022064127112475400899483,49377288783882975843276229587,52627032705657754998825683963,
    55721939656742081903721221139,58507304920378266667980295199,61137852102789930660032089111,63613600102666376845757746179,65934548920007606324534676455,67945956049902945462623046587,
    69957325391639671357017262983,71659171926174192252355840839,73206219287397994377574419199,74598486346329138138192906923,75681230598059203899174292051,76763937070855153803534371315,
    77537139625914830187486808459,265691249414528739844093096195142666523,602127097681705721999406740367263903,5414953777923441485446840101,7426606443219282336192593765,1287509791699462767758992735972491045,
    821928180544607290366538912668125394258135697587,23399101331528116014624131902143177992159890230350123] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase30 : Segment quarter 30 0 512 147328 :=
  certificate 30 512 147328 [
    84070204854793210748478095690585581851051,82883869375556263131393048679730242458131,81697201548745636883953829015277406196343,80170085181212363069111434699002225627859,78472661436154318026982157970797243142951,76604597986270329212910403555647250731891,
    74566227158851655979829773284742900093879,72357216646899352097592603633074909451251,69977732583640374925937909230271124739103,67427608795273044378689642051358755853383,64706845322372073510877125090194822567007,61815442144655052717669248097581889819755,
    58753399241849466245501506599919932380267,54181960730410766334794604644049130587,47365862875206685913614683195,43961263120944514338999667731,40401883064388559049633532891,36532942430920781940796656531,
    32199679807716709026063649599,27247371570107100213245414103,21056972112913170440612186715,12080905215954878616005642687,1771715,0,
    57546536,27942985629906142941789242725,23924515947558926286836910885,20368460437241097322637184677,17276027997120166772655214821,14492173890866586692498051749,
    11862457845006573257905427429,9386577618879865722994152549,7219880180324957785467671653,5207320802163616493505696805,3503641989342543728245429029,2263888468985929245978677733,
    1487758046532358637416239141,680954475191183230096072003109,80513255363546992641484050902239594675,22110652527754630998704335669599,40709309122291641555977079235,38078894166152758013309585919,
    34984138340031640973342181927,31425041634707170748789557815,27401566271244105583190772263,22449503605929615828085672447,16104531649031907628005198259,4033482344590546035517786423,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,11771306574156228410750011515,17342396028978438690113816855,21520557256626752614026709335,24770055615332038747957496163,
    214895000553803031724397551097645379,120971498117739429207755412726458534131,1763695372011113825958211813,2540128007490856220811998117,4089668759918360143631824293,6102530360347260756761163557,
    8733153091438683477176072165,11827096670477458590712870885,15692939431384979767019779749,21720946103503472859905700837,0,0,
    0,0,0,0,0,0,
    0,0,0,149687332381180,21211657728038071115761649983,28021046186581107069380364811,
    33437581994265222454366374551,38080291885254521276454669059,42413422291415943377793780571,46127525981862260095901764511,49686792710841496050387651543,52936517733925845790594632699,
    56031424685010172145667247123,58816771059180425431278357531,61447318241590963523423308819,63923047352001478230568111103,66089253664430908725319994335,68255403299236920397703646131,
    70112030126839601720880663423,71813857771907065787420248891,73360905133130867362883013363,74598410788462035073703479967,75835897554326144856146184775,76763880411676227804817918435,
    869896060472368685462498871675,265712005926694815436147287795965839627,602127097681702770520354740680575115,5569696292057486606419820325,7736091471487372027309031205,1329007621560410419597337137002479397,
    833323970239390517020651391018014639566444382403,23340918165470296423242380138697312040630790582210875] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase31 : Segment quarter 31 0 512 147336 :=
  certificate 31 512 147336 [
    83900728346167997954491016841650578035127,82714226713431567551515299937879305949727,81357417703160472072343815945939575673475,80000442519087667489233685394132582634207,78302852600237826537247785306865223177011,76434789150353837721994862247226876695423,
    74226110985985125663013291199675603293119,72017100453750402505717317183324673315831,69637450236982048699264226762370441057319,67087326448614708479428811045707263218763,64366562975713737610435701900875965207651,61474993624214824428866076212117259752555,
    58412950721399344106610016405553389180011,53849653711647825329715706240231019607,46901616452560865758751460407,43651759193985994681644026891,40092360257187479400728890323,36068658220118600342187150219,
    31735395587690029490625415987,26628325955702690215201245899,20283165104132156429624773199,10688071491461011021735102891,1345687,0,
    458593349995668,27016343933939379458774615909,23152012302798387309062671461,19750699306578574667743252389,16812404908458509336462578149,13873808306499614360288351077,
    11398532534095370351446512741,8922954539423566473828947173,6755954878619112516280341733,4898138005368444308436571237,3194459192547371543176303461,1954403449941211591716983333,
    1333015532398313517516968037,680954796312104065231946534437,69879446607834512276968952688845179099,22031453379462342973916986788211,40554623285782141157279074767,37924189430952827649513294347,
    34674672210455106596535536171,31115556606439080506910673463,26937319839374913391539882535,21985238284594491608031005179,15330762409960510437231561131,434123116677085956387,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,472,12390314418851022688159402135,17806642451624259394799995167,21675280890517112943122647383,24924741461066037633240074591,
    110046996796953586021018534016384682295,236272972675122980574039046893553887,1763695372011113825958211813,2694870521624901341784978277,4398851556713532328700917093,6566153439803559457244296933,
    9196776170876968327831828325,12445160041818256940828997413,16619883358824659659791218149,1285409875298952557157,0,0,
    0,0,0,0,0,0,
    0,0,0,171679714517724,21985464755265830300171700571,28640072911518460238692682267,
    33901847315602599024124824227,38544557206590771396483320591,42722945107841520963392899939,46591772413732578737282452391,49996296628575517770981673943,53246002762195061932447534079,
    56340909713277136487706430483,59126237188758086257881910299,61756784380391996386814528527,64077770985890712659622988795,66398700904541512173301599195,68410108034436851311322860459,
    70266715972572474706189257587,71968543626864436709490461491,73515590969640368311336831719,74753096634194908059012074131,75990583400057891941480827447,76918547358718671374716897747,
    648210837974724591289621609515371,265711993250188811973405767162192939255,1176029487659647195679072517441651,5724438806191531177637019429,7890833985621417698037858085,701719560315167054033944121640224671791,
    865015847837655598511259984846469942370152925827279,45496743784191534618765093731256340859456134484295] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase32 : Segment quarter 32 0 512 147386 :=
  certificate 32 512 147386 [
    83731085684043302375793859720448333353411,82544584051306881643044107550043094159919,81187775041025872972151783598870773240463,79660658653220093072791986740882426467051,77962902601153188609973067077908806931259,76094839130986780519662493138042081383303,
    74056302150068624500691192974221798020039,71676984280873958995998826494536364659711,69297334043823195585894065649703600591915,66747210255455855366058649370021749822543,64026280608772992107523199908258548356195,61134711257274078924772406138030128174191,
    57902360997216236981242895171639492940907,52100754784076506730958346512471127,46592093636136414073059150903,43187493881873116598537292807,39628094935851229830456052683,35604392898781224322251688835,
    31271111376886721442353220395,26009299230765338145400621759,19509376975593701860296329791,9140495262055344993262406039,657491,0,
    3681227366162235229898,26244142511428385951266588965,22534251172153878502922374565,19287378449389835288427483237,16194341555564455609811849893,13410185227043315111123112933,
    10934909454639071102281274597,8613771733423036101732423013,6447074304055471952723825957,4588955208573272123367445669,3040018900644858043715900325,1799963167280084527620870693,
    1333015532416327366270603365,348648971768675853618029485379109,48611811350543922324259990545051863295,42875515425496573563942996359,40399918550583336693389658587,37614742190842224751287503379,
    34519948576564746267506706995,30806071578170990264964647483,26627815921639765771039050279,21366230449124196916785187315,14556974290646553804798986659,314209142700362926355,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,3425112,13009322254322444378958071979,18116127489115722223423752487,21984747020095899669565933911,262841304991514317044916521303,
    120680808086729327393146980598180694315,236272972675118848503647736052795587,1918437876903771961811120357,3004053318420072977098257253,4707732122053800856476366181,7029776519277873104918984293,
    9814839533012408489846814501,13217663677391452131159062117,17855707833175877305626375333,75515813605477,0,0,
    0,0,0,0,0,0,
    0,0,0,1606192550898608574646,22759252883805411868985821555,29104357131545140323953871403,
    34520874040539951093925481135,39008822527927021516579080983,43187191539710713704933854059,46901276331467726357783284651,50460524161755406997019855835,53555487790463152174460668927,
    56650375852079295251071601683,59435722217025050599853984791,62066231620503725185014303759,64387218226002441457822764023,66553424538431871952507505619,68719555274547454209548684195,
    70421420716995777656663280491,72123229472597309694866164519,73670257925907309818064571099,74907782479927781044253559431,75990507842189662977084557867,76918471810073813897352481223,
    769984475439904244317125793614171,265711978039619547503050898228771539175,2296932593085248429068589549651,5879181320325576298609999589,8200016782416589334424911653,722966449203972251775176454898876008523,
    876685136487835884131516187917069464535392322228447,45405756787332584206520669981495940586312960905559] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase33 : Segment quarter 33 0 512 147396 :=
  certificate 33 512 147396 [
    83561443021918616467322667895562075017683,82374941389182186063166358245173484720699,81018132378901177391093442673283752497819,79490849837586011186708707477195434496755,77793259918736170233542215769141910704967,75754889131892229401847526570639205274511,
    73716185977192190662379259765485559944143,71507175424675057901431614762168739304455,68957217850664342472523904536968040649779,66406927908797519466797818364370257187923,63685998262114656207081776718939690964071,60624287706872864188947625220979382326383,
    57561912476776008690077963020900344435815,51776216404033456579151484518863955,46127847213490593918195928115,42723247450003924406752152579,39163829614514979710427433927,35140108687979042723642182523,
    30652084661172741409407372063,25390253625585426084118071987,18735569957588189912480188975,7438138730360398849733167491,0,0,
    29799291336550834428810576805,25471941088899378045249145509,21916187800831094552389439141,18669315087272408975166132581,15731020698339687432403407653,12946562147605030261541065893,
    10471286375182771853116036453,8150148663172094489838736805,6137891507260299217898886501,4279772411778099938298320101,2730533881618154237134132197,1799963158056711941010215525,
    1333015523192955329415794789,178508318111398736453627895907372581,6045374379541051587823818388507379995,42875572084675499012970776983,40245232704850463708081064427,37460018566176362359087434267,
    34210482437763713953871333943,30496586549902900023018621499,26163569489771699479294970403,20901965127789072696730487279,13783186162108099235537652119,129724808516392487167,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,7619640,13473587584882067635420367035,18425612517384938915099576619,22139470653986259998661871959,579908640894304540954223872335,
    120701562063594202528598254051864594719,461470649756156113902748527478951,2072878159582912875734610149,3158493601081200042268111717,5016914918848973041545491749,7493399598734172355157964325,
    10432902895129834804181874277,13990167322170005509590234533,19091532316732453689318486949,4468197,0,0,
    0,0,0,0,0,0,
    0,0,0,1735333281209648943422,23378298507433195003530676615,29723383856483618843417217591,
    34985139361876201763777055419,39473087849263271636607765279,43651456851823591788107729775,47365503873870987620743383983,50770028088713926654375463903,54019715332865286987623861247,
    56959860880347385493017660435,59745188355827209363152047127,62220955254394085514043132939,64696684364802348421239999471,66862871778542475400556219339,68874260018969630710360017819,
    70730849067639323176401374051,72277915318330182680174758687,73824943771640182803373165263,75062449436193596651074456187,76145174798456603933989374491,76918396252206710832795912631,
    415001219062001058575351378066639179,265711962827812343288702950862822820051,2376160755599512766662133499947,6188666339370293953945403109,4356862415282670769527646945061,762094576456585231818209237476802511587423,
    888354402834548709689633621810428848880444288897263,45406113631916756900225441872705988948807913576803] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase34 : Segment quarter 34 0 512 147390 :=
  certificate 34 512 147390 [
    83391966533575803605580702553540924805599,82205298727057490483288032479551571890759,80848489716776481811215693368414143058599,79151065992000846375099270868609907397375,77453309899369113032389861819922256827219,75585080295975737910931985262218797650843,
    73376235957815229939732030590399314793431,71167059251798614391713124073380430648335,68617101657505489359153743424232480707639,66066645562139193238943543712802208781399,63175574711713441472437587985556343460971,60283839186422742050056135589562826134639,
    57221630089542950062018915378469118579815,51289418737490966522196044978230355,45818343286532073711084473391,42413724633578346821153000447,38699564293178729590465891263,34675843366642792603546422131,
    30187819339836491289311611671,24771208011181016635762641575,17961762939583803314747968031,4962013005713169698675427691,0,58596648,
    28717907126468040224406095461,24699437444138838517719059493,21143684165257898813377269669,18051251725154982661904781861,15267397618901402582821360613,12482939068148731012375827749,
    10007663295726472603950798309,7840965857171564667498059301,5828708710465127032829728229,3970589614982927753229194533,2576093589715640187917947877,1645220643922666270281388645,
    1333015523192954779659980901,178467792906272696586017074655284773,6045387053571175267142202211251407159,42720886248165998064584067499,40090527969650533344284772851,37305313821751934058462415395,
    33900997418720121648754035263,30187082632168878302558849599,25699323067125878774675933731,20282957301542150042339445227,12854655528660098031820769679,22576950741223,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,83896500556,14092595420352363426245019851,18735097554876401193967520047,22448917894096863446710618451,337557241776813357248491505256775,
    120701546851789416165889535978641836303,901309862804992409973290682499,2227620673716957995633848549,3467676397894386076090905381,5480840220554817760977007845,7957022678190471604323202469,
    11050966248041902929342117349,14917111240404327214260565221,20790375407612148322539909669,0,0,0,
    0,0,0,0,0,0,
    0,0,0,1882923006294700396958,24152086635972776572344797599,30342410581420971463040797255,
    35449423572679509262293437123,39937334281133590278055562023,43960960778782111995219184503,47675007791606135241244216243,51079513116982016896321522659,54329200361133377779325701123,
    57269327019149544256315722771,59899911989717569692247985171,62530421393195118377434352647,64851389109226777271687973867,67017576522965777801274428359,69028945864703630145398410131,
    70885553802839253540197665623,72432601164063055665483385619,73824887112462383254319368899,75062392777015797102020659819,76145118139277678484961593871,77073063208472525889793886631,
    435770381742175284355890747434174779,265711940010103955261325521898255927487,4640938985003670409241755301,6343106622031421018041482981,4515164148940462969182240538341,802663962299917468798780331664861011528992883,
    900023691484728992716276696813775867678249574207739,88505932463257361170829686649498249913941858675] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase35 : Segment quarter 35 0 512 147447 :=
  certificate 35 512 147447 [
    83222323871451108025702953811621268820459,82035656064932794903410283174681962451539,80508705871181403807885416800596058870451,78981257156084354884184306020941836784395,77113359900274571584801437009587636966235,75245130276608680708599616153034035893155,
    73036119764656376827543038122152176030687,70826943058639761279524131042183304942611,68276985464346636245784158772317943665723,65726529348697920849333987177616285144155,62835292365045202051681881754038293075051,59943556819481986874556484496244646909043,
    56711040385642252539122872947785028736103,49770390974070230706257580397647,45354096854662881519366474795,41949478210932526116466854903,38235298971842479470437239735,34211559155839485105030073195,
    29568773725433207740997241611,24152181286243664016206170779,17033213416667618282813590031,498693480733161261399,0,467406623543188,
    27791265421277905254292473957,23926933799360285141435338085,20680363308069159434061533349,17587628636493325225712145125,14649032034534430249537918117,12019315988692431763210589605,
    9698480498931299870199567973,7377040555465719398310696549,5519525913687969246270084645,3815847091643524445228782949,2421351075599609466528125989,1490780361261539206185276069,
    1333015523192954779659980965,80741703748840699225205148542247389311,11766852276805678416508870678956367,42566219291899057107679250875,39935823234451728880395323903,36995847692175399681588660779,
    33591531279917963435211819587,29877597603900788610368670271,25389819140167359117320325663,19818673090739968443729938919,11926106005745038899860375939,14879630854347,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,101304523956700,14556841861446054654303471835,19044582583145617885576235315,22603622638521291747402746195,214408227675014158587357266799462719,
    120722293221512749597386999775402182911,901309862804992409973290682443,2382060947154712474193113317,3776859194689558261159998181,5944463300011117010142213221,8420645757646770853488407909,
    11669029610141314845167695141,15844055158620635070177260517,1229961553380715737253,0,0,0,
    0,0,0,0,0,0,
    0,0,0,16723671443265634413900302467,24925874764511231691429087667,30961437306358324082597268055,
    35913688903239131968999787215,40401599602469840398084213551,44425207210652430086911167359,48139254223475327982718061499,51388998145251233587997314023,54638685389401468021271759875,
    57578812047416508598354906131,60209378128518602555639204879,62839887531995025340918729731,65160855238803311648494652391,67327023763076381249256033215,69183650599903560509261810571,
    71040239648572126525573368655,72587287009795928650791979783,73979572958194130339721120439,75217059724058240122163825247,76299785086320122054927714815,77072968761138365446749620631,
    233748246743005008854986588810183821607,518969214588078346841620402539317419,4795681489914342943604145829,6652591641076138673376886501,4673620587324215964015525330661,824943057043239873806819329702275810976385155,
    5987207670292715611050629882942547074311579630283428107,88328223485016817972720599143794893746375858559] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase36 : Segment quarter 36 0 512 147449 :=
  certificate 36 512 147449 [
    83052681209326422118412353607452421788155,81696038372837199685970677062729764377183,80338897035274825509871307635144326124223,78641473310499190072574292951604039783191,76943551064367983615380770364083867194215,74905180257231719985952387540897744163755,
    72696169745289319625210092552215077295079,70486826865480908166153970492466417898523,67936703117688300347703918824433908913219,65216105818569221869433742743083113059423,62495009998104466220175360217701936895087,59432967115581299024247014142559096181875,
    56370591844919614645486861993816040281191,49295002627836177338988362830923,44889831542551129336166550567,41485212889596276546261126131,37771033650506229900164402095,33747293834503234985001421663,
    29104489514629899692657969919,23533135671839254018162035343,16104663893751433250879244799,369553882919635519803,0,3773605206123348133962,
    27019064007990283783639255589,23309172668715776335295041189,20062299945951733120800149925,16969565283599271499061416869,14185711186551049057249580325,11710435414146805048407741989,
    9234857419475001170790176485,7068159990125450871608989413,5210343116892797061200959077,3506664294830337861650175397,2112168278786422881875809381,1490780352038167169330467493,
    682501900240470099435528147109,80741718959409963990707922792494123191,22902943876250441878810060540259,42411514556701378543696677319,39781118499251798516531923467,36841124067508411939237530163,
    33436788756561671627602135623,29413370070722025834060253759,24925572717521538412768365087,19199665255269673202795416031,10842795079228877818128009591,1575087,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,955996258798502006,15021088293316373845507148003,19354067611413708127589402935,22758327373721222661021993295,214408207870396101721986961679059255,
    120722265333201960066796435940276750571,1760370825791000800729083365,2536803470512129632020869285,4086041991484730446229090981,6253343874574757574772470821,9038709110558838979722360037,
    12441533254937882071278793893,16925439368739456425554293477,72209762332389,0,0,0,
    0,0,0,0,0,0,
    0,0,0,17806963489541490053012359351,25544901498673082797637274051,31425721517161632130936572515,
    36377954224575382089028471515,40865864923804964618206022455,44734711128387578257167813507,48448758141209349703312083903,51853244567895927842886618087,54948170417669558263217785859,
    57888278186218667361720077327,60518844267319635419030424591,62994592267196081604756081659,65315559983226614599035751391,67481709618033752171393387447,69493097849237535994031082371,
    71194925494306125410788838211,72741972855529927536074525435,74134258803927003325029714603,75371745569791113107472419411,76299709537676390477470140911,631902144560485381988974823815,
    233769003255173502298680291144333150487,518969214588075395362568402852628627,4950423994825016027722350245,6962076669344228365567065829,2473944199328568364401424034463461,867577740618495340767403179917922833245130246295,
    5975217648009646744835402632539497029314546171322339611,88150514485508616700848670343157605635329595791] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase37 : Segment quarter 37 0 512 147480 :=
  certificate 37 512 147480 [
    82883204700701199653018717841415334367751,81526395710712504106092927757860154937963,80169254373150129929993558330205997208267,78471664474582698581659328666885889037087,76603601044991022892734118775649832309615,74565064084355286148821045952878917391283,
    72526194755873345348403880787860064080879,70146710692604474329022628341428918195231,67596586924529447234333181250946045547591,64875823471910885970172911174481667003491,62154727631163720716082266604435828216943,59092684728358134243915101567526174233715,
    55860002141009013602276535957982804022371,48978070616075386175595510568011,44580327615591483229148285987,41175690073170698960594865131,37306768338393351816990559143,33283009623699927486417963863,
    28485462789692547622857345783,22914090057434844020050758271,15176095481369317290052717039,185067296386028439843,0,30419470328202059175991297125,
    26246862585461275877621812133,22691411528847896042055782309,19444236583834306807538799205,16506244426374503321652974693,13722088097871377771229533669,11246812334690505799242503909,
    8925674613474470798693652261,6758977184106906649685055269,4901160320097624876131833509,3197481507258537712362083813,1957425764670392160485987429,1336037847127494085212230309,
    682502221361390934571402678437,70087141017501284650111988082394515679,22902982557156608907220624984439,42256828710968505558388083159,39626413754828496115813747219,36531676818174436454401149499,
    33127322626984010801065724491,29103866152988003563777559103,24461307396186414742469511707,18580638530332321133061900759,9604741647803170101940062571,1149063,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,1071180654673930817742,15330592220274894602441558255,19663533750214740991047731511,22913032108921153024952535371,120431585443391825555336096614405949739,
    235786196053560865091325762211236055,1914811099246769677797797349,2845986258083929230479372453,4549967293190575165660607141,6717269176262588445450318821,9657074704131168401595315301,
    13214036890493063412855190501,18160961620841128602196914661,4271205,0,0,0,
    0,0,0,0,0,0,
    0,0,6046424,18735513030905547257855052003,26163947113077493345504397783,32044748242098984750493043311,
    36996962050823430643393465059,41330111355675283259586710335,45198957560256770998641658763,48758262068167869910423505859,52162729605388516021661371371,55257655445937648505163811843,
    58197763214485631703692151823,60828310406120667732665830411,63304058405997114468147301367,65625007223338343946924231643,67636414353233683085012601775,69647783694970408979406818171,
    71349611340038998945920355131,72896658701262800521383119603,74288925760193944831757421215,75371670021146256179863816771,76454376484718834047369120227,1028042881583162213029085940087,
    233768990578667498540790865331207424259,1013611747242405220050313208940667,5105166508941046200430067365,7116516952023370379002216165,2595638705316946689006375825669797,878973530315938321484824243789531143237883676839,
    11647713007263672564449436275854332486368731663339815,85910772716238830127856785574519744989043099] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase38 : Segment quarter 38 0 512 147505 :=
  certificate 38 512 147505 [
    82713562038576504073140969099564364304915,81356586895088335411731065477108010455671,79829470527555061598069838679421310669527,78131714475498060655565202058715603571499,76263651025614062170086890163582293644151,74395255248448698178220364147410039739323,
    72186244716213975020924390131059109729271,69806594499445621215652467228693358285863,67256470731370594120963020138210485605451,64535707258469623253151079637798855742563,61644304080762496308850928770351718306931,58752236207908012105023611373159664620659,
    55519553600286375708640525566963768988771,47365900654141926570631138375,44116062303479731595637066779,40711424761058946777394973671,36842484127591170218381052835,32818744302363677366389312335,
    28021178578889240124273855211,22140301938120887387551042163,14092784554853155658564504031,25875821398279,59909416,29492828623029938056778762021,
    25474358940682721951582244133,22073348166748483578621808805,18826173221716880495351190309,16042621346936218470997185829,13258465018415078522064295525,10783189255234206550077265765,
    8462051543223529186799966117,6449794387329748313369597861,4591675291829534635259549413,3042738983919134404361672165,1802985481991250696806651045,1336037837904121499675349733,
    349441253393910730714344210059429,48819505760210694697403025938601199871,44577720859904058202093095307,42102142865234506673239755235,39471709019628565752017455647,36376953193507448711982942787,
    32817837598715921108942621263,28794362235252855943276726847,23997060964316096101088856599,17961611814619467000090003919,8211926821999732472902060379,493643,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,1163421138139039273222,15794838652144087343982545143,19972999889016899754412902715,419285920677121480210327472455,120431572768126179983519185548241357087,
    235786196053556733020934451387254975,2069553613380814249014963685,3000426540745056294575485029,4858847858512829294926574181,7180892255718887144859743077,10275138057043237076511339493,
    13986540535271616241530548965,20014849438863027390219628645,0,0,0,0,
    0,0,0,0,0,0,
    0,0,11551992,19509320067357805478605555975,26782973847238218551738632683,32509013572659733357106268799,
    37461227372159680763422116591,41639634172100860845252971335,45663222872368522632152877967,49222489601347758586638797767,52472214633656606813363211243,55567140474205738747109837831,
    58352486848375992032788089871,61137776535698328559202274311,63613505655331089952983714803,65779711967761646347709516755,67945861602567658020093201319,69802488430170339343270218611,
    71504316084461175446664579887,73051344546995673506691713767,74443611605926817816998906515,75526336968189825649736780343,76454300936073976570071812563,648052362330476333323642757187943,
    233768975368098234365728016765214673139,2058938606347087033012095567963,5259606791620187664109371045,7426001980273445671609204453,1370464846983224357762530319120629413,923430174488882219334737714978005384390642594156727,
    11903780648488701284829321686946015510206166219206725943,85737228792175789757433013064219720306858407] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase39 : Segment quarter 39 0 512 147528 :=
  certificate 39 512 147528 [
    82373778192991348932938089970962221863455,81186944232963639831853316172238401049219,79659661711930883231120251400166053810915,77962071793081042279134350749948707345207,76093842209989883803137302321308330300291,74055305208789318180514908194293099074499,
    71846128543337531512386491063056965440511,69466478306286768102282306116026517820459,66916188384712267893108746049592390620239,64195424911811287352709656448411278906471,61303855560312374171140030759721292928115,58241812657506797369198253995356648903795,
    55179105059553834293510216410899199104095,47056396736406778950197414979,43806558376521211388525644823,40247159439722696657366322143,36378218806253794198445558683,32199717577426325296588688195,
    27402151853950761604810574559,21521256314493105352584989287,13009473628336994576765028811,17628611479783,478414625248148,28565884686384899429371464037,
    24701855295922182972734262885,21455284804631057266434199973,18362852373733498753307005989,15424557994024149796081161701,12794841938958779272899057445,10319566175759892902402545637,
    8152868737204984965949806629,6140611590534576128300439525,4282492495034361900434577189,2733556187105948370538878501,1648242967875219425661015205,1336037837904121499675316965,
    178913966303518994103401787313901733,6253068789210241812606083006046390559,44423035014172311666514266527,41947438139259074795893819887,39162261779517962853791664679,36067487054706416398347569735,
    32508352570447830866996628051,28330134692850721130113534527,23532795642980971880967047699,17187842584771441846171175371,6509589188995216294605326671,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,10286379995173973033140307,16104342579102607551094032639,20127723513683888046654064955,336448047487326652103497219311935,131086153245333642519374619677652011283,
    460519914167168324023902618896547,2069553613362800400261295589,3309609337558242879227801701,5322773160218674014358090277,7799257840103873326896821029,10892899187705759183796908837,
    14913484462729310532811502117,1174495217614799023845,0,0,0,0,
    0,0,0,0,0,0,
    0,0,15222392,20437869599498489546947528995,27402019461642628549849942523,33128040288372587490145307275,
    37925492693495931433206614775,42103899493435985065374780239,45972726799327042839264332691,49531993519082906756895443915,52781699661924697055376346095,55876606613007897510475009031,
    58661952987178150796086152203,61292481280122757409650248707,63768229279998077695401921519,66089159207872249795691154379,68100566337767588933712415647,69957174275903212328578812775,
    71659001930195174331880016679,73206030392727420592093465307,74443536048058588302846823047,75681022813921572185315576359,76608967883116420139970791875,373381729403320582001093241170561367,
    233768957620989829399628964529111222495,2058938606347087033012095567919,5414349305754232785082384037,7735487008541535913555197605,1412003246617552599932451405147373157,946814289900047825128097497234843051657215592665287,
    11880139466522276217488481421119370959773652572698218819,83558119830234483776521984432759573909943] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase40 : Segment quarter 40 0 512 147545 :=
  certificate 40 512 147545 [
    82204135530866653353060341229042565845551,80847160387368571499929020060701377532559,79319877846063308815859143804683321971435,77622121793996404353040224141709702435647,75753892190612923081671241790641786852235,73715189035912884343383566606274272302031,
    71506012350178688070423463891125779502083,69126362113127914988912145003290957878323,66576072191553405108332028019823433028691,63855142544870541849797154455862581531755,60963573193371628667046360685634161349751,57901364116774255955248537022959410222195,
    54668515335370727166962502993249185076319,46592150304537586208723569727,43342293055184961818319916051,39782894118386447087093484503,35913953484917544078416907155,31735433366624143697979181883,
    26783106248770850093283871443,20747468195178022820111354455,11926143803130403529867200955,1738947,3847500274315391568458,27793985495310794630891850469,
    24084094165277674167667674981,20837523673968534610466493093,17744789011616072989801501925,14960934914585864946499147365,12331218859502480024807561125,10010383369759362530306021413,
    7688943435517154095271925861,5676686288828731408868923429,3973309698239190265121265509,2578813672989917098319533669,1648242958651846839050392805,1336037837922135348428985061,
    178873441098392953659330213758390437,6253081463237947640285237604800743735,44423091673351237115542014383,41792752293526201810585225727,39007538154852100461591595567,35758020925128755571878234703,
    32198867542179740625117710931,28020630775115573509679811135,22913787816735175126549957135,16568815850610717189827037631,4188243757415021121723337023,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,11152260959752943762856740979,16568570112282496777199356167,20437189652484920910045317435,377092065861823272464250409617719,131086135499465595739348363697846110467,
    899452957357750632866253228159,2223993896041941314184818149,3618792125130042477686304805,5631653734782314578988315109,8262578697310626557113676453,11665705063939215669765943909,
    15994868663624759851333759269,69454540614949,0,0,0,0,
    0,0,0,0,0,0,
    0,0,151886355636748,21211657737261443152683567423,28021046186581107619136178699,33592305618933336096758532759,
    38389758014832181553235266307,42568145916082931669967801175,46436973231197360930889173915,49841478556574369035763354571,53091203579658718775903259631,56186091641275987752421035015,
    58971419125979183659544480779,61601947418923790273041468415,64077676529333179080212286443,66243863952295552196409363399,68255271072966393397669006231,70111860130860583800471980895,
    71813687775928047317188610843,73360716238460293577402059471,74598221893791461288155417207,75680947265276715257774082587,76608892334471562662606375347,394150892083499530148397504915835207,
    233768934803279023520612587815514589387,4021364465521654361351749157,5569091819888277356299550373,8044669805354722498207547045,1488382527773993864244207188061355540069,958483578547507178447369158931660658422498972143831,
    23204859075610944229754787406907656135922598759141715,83388643321609261312308940287439864238531] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase41 : Segment quarter 41 0 512 147569 :=
  certificate 41 512 147569 [
    82034492868741957773182592487122909860411,80677517725243875920051270755831768093339,79150235183928709715667111457614519538423,77452312958079912862125259857060271133515,75413942171235962359024013741524168020883,73375239016535923620736337431188027151319,
    71166062330801717676369677798937417192459,68786245940251471480374246498238733423671,66235789844885175358982878705338780324951,63344719014751746389030601442811191137391,60453149642970413931221579768583415534711,57561081749833510449974851225957217342575,
    54327900661421122242179766445214439314523,46282646386802438588222737467,42878046632539141113633737743,39318628797050196967131974611,35449669274115362479740291975,31271149155820836199395724079,
    26318822028744170008089791175,19973661186397008809056832071,10533328977325840000788105639,1312915,31194089584067666915705996645,27021481850550255653117578405,
    23466333025409793874428448933,20219460311869122695714624357,17281165932177787589389899173,14497311825906193660479100709,11867595789269552812497098789,9546760299526435867751405733,
    7380062860953513530641668325,5367503482810187188018763877,3664126901444018080052139941,2424373390310775635713906277,1493500444517801718077379813,1336037837922135348428952293,
    80949395623206270846741475728677750911,12172505447235532148750720624707919,44268405836841736167088228799,41638047558326271446788934151,38852833419651044197821352503,35603278401772464314024397395,
    31889382513912776283078527575,27556384352469753354816555583,22449522495398925556344261131,15795027731296760557327354295,443347615713426377003,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    440,11771268795224366553167235215,16878055149775085505729956107,20591894387685977723705592123,213880875124160082385900807695698223,131106884404490129627448745676071913719,
    978681119872014970459797178439,2533478915068644569936965093,3927974921925214662755430373,6095579036470145448592421221,8880642050222694683347628581,12283466194601738324659876325,
    17385133420637104562338738149,4074149,0,0,0,0,
    0,0,0,0,0,0,
    0,0,171679982953180,21985464755266956749834357083,28640072920741832275547458075,34056589829736644145097837219,
    38854023336168431673331026699,42877649843041451327323442015,46746477148932509101145852831,50305724979220189740382424015,53555431112838607452118518771,56495576669542952094460251143,
    59280885264780216522935700487,61911413557724823136432655355,64232400163222413509267164131,66553311192406155644390968255,68564699432834436854168718223,70421307370970060798723820375,
    71968373621660920302564313871,73515402074969794525855877827,74752888850057276894909205099,75835614212320284177824123403,76763559281514006232505354663,201805244072721635756949087621526112563,
    456580518928590577345861263740815539,4176106970432326895714139685,5878576838932995011634953829,8508897338515470874932706981,783830154174430373952634649119783586121783,981844835694845616983855913240717841084895579771107,
    23715054546121489138742316429611476963154825652098470239,83219000659484575403837747899603652448723] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase42 : Segment quarter 42 0 512 147624 :=
  certificate 42 512 147624 [
    81865016380399144911440050684280736748103,80507875042836770736521851027014907368103,78810285164561652513334166450627374256899,77112529092212328775457018883723152331603,75244133335329374388422755475302953423775,73035288997158962898089685279804072399839,
    70825946137642864564180108869937941484563,68446129747092618367004085385503173481535,65725532447983443410229359864940084991067,63004436647801097365803239947242244314223,60112867276029668427128486155248587379831,57050492025650403324607153531222298170479,
    52520425636547704279495016469854426203,45818399954933245846748892215,42413781311202890993672227847,38854363475713946847103323083,34985403952779112359711640447,30652122440106856166516984615,
    25699776423564258496563088059,19354615562768100874183936571,8985733849230869907123997075,511365584914515,30267447878895545245663905829,26249280437244619782881168869,
    22848269663310381410994475429,19601396949751696383527015525,16817845074971034360246785573,14033688746449894411313862565,11558715214723926097694251173,9237577493507891096071657765,
    7070880064158341346646284581,5058320686015014453193824421,3509384378104614772051761125,2114888362060699793351104165,1493500435312443531049981157,684049344179222900253565145829,
    80949413369076736363850958151683721399,23774463382538150613605324376423,44113738880574795210183412175,41483342823127466982899485203,38543367280851137784092822079,35293812272194803487487953495,
    31579897485644686041132501591,27246880425511233147772242491,21985257174062675436315609607,14866497107072131390465247663,332655887873651280155,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    792,12235534135007361846551480483,17187540178043176297431828755,20746599132110406024397752631,120161591077318983655259985775125973287,131106859051480540848464890048082266339,
    1911486562250029240253033189,2687919197747786033616301477,4237157718720386847824523237,6559202115926444149075587365,9499007643795024654976364965,13210410112836060580159762661,
    19084278733748330815999061669,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,1606192550898608574646,22759252893028784455596411251,29259099645679184895171070507,34675597665206938836410763951,
    39163546152594009258997287699,43341915164377701447352060771,47055962186425097829743528867,50615210007488279982328450003,53864916150330069730919320563,56805042808345110857825422339,
    59590351403581249386326920199,62220879687301357513306442743,64541847403333016407560063967,66708015936830583945083128759,68719404168034367767787932551,70575993216704059684006366027,
    72123059467393793287872908039,73515326526326063498154117815,74907574695790149880217799263,75835538663675427250215487999,314525323638651566324373129623,212439055362494958982290118256316959011,
    456580518928587330718904050358339739,4330849484566371466931306021,6033017130817494662341656165,8818080135328657459585056357,824921193885587042784276435625687498115270739,993514102044282030705336639908772565317914434015475,
    46237078894809253893709534590311338212013420604100975,83049358017642289427611669018750013805023] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase43 : Segment quarter 43 0 512 147615 :=
  certificate 43 512 147615 [
    81695373718264545812428610520879299039827,80168091197241702404598131376230220829363,78640642502427053413142133540608618402575,76772579093117787327868594073388532437855,74904183315952413665776103323918998672295,72695172804010013305033807772286378382307,
    70485829964766430725868175098183030477851,68106013553933765253633924272767613572163,65385250101325107510968528859288592323679,62664154280860351861710146333976135636083,59772418755579546288236996523832031188091,56710043505200271514309106419822357353583,
    52188098325471638127871031133494809687,45354134633596996276476087347,42104277384244371336249478147,38544840668511741298291837891,34521119741975804861195324279,30187838229303548667933526811,
    25080749698625779977032665775,18426066039853041742156401195,7283377326759296350205315455,487223603697300,29340806182928782312405092901,25476776792466066406597414693,
    22230206301192955097733124773,19138076101768315191238677797,16199479490604062028037052133,13570065666993595163222366309,11094789903812723191235336485,8773954423274963883761195429,
    6761697267381183010330827109,4749137889219842268124666085,3200201590514800225327929381,1960448079381558329671767781,1339060161856674653981234469,684049665300125720990930195173,
    70294835427168057023110908253508258015,23695273905652996248044293507451,43959034145375990746293995995,41328638078704164582181308959,38388662545650081520322546247,34984327243927839145515911771,
    31270393567909538420698778199,26782634002866538892815862331,21366249347815752781991676415,14092708978534802721177864611,138949307552732907779,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    5784568,12699799465566985102946666675,17497025206312392439351838999,100361580138940683333104535863,130816174091068004833790852833013549343,256068605628198020693238965527857359,
    2066229067160701773541681957,2842359480408913097712381349,4701083029631589205601333157,7022825195400757796750274725,10116768774475561159697707301,14137354040275740472931233829,
    1119028881298052721957,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,1753782278182818025790,23533041021568366024410532231,29878126370616538064483355191,35139881876010246884682959543,
    39627811473930259379025971995,43806161587023522151971130219,47520208609070917984606784423,50924713934446799639684090839,54174401178598160522688269299,57114508947147270170946407427,
    59899836422625967591351028739,62375584431725786363754417139,64696552147757445257940929495,66862720672030514858702343091,68874108903234298131584256895,70730679062436932669314960195,
    72277745313126666273181534971,73670012372058936483462711979,74907499137921920365998574159,75990205610717870820181608943,869122385680632574614743419267,212439040151925694807371384878400063759,
    932323645239769926117377282066563,4485591989477044551049543205,6342502149862212317677059685,4673310856742078108339472334437,858350639960528094447775999650227235501885547,993514191255430930872069957134737278854965448872195,
    46122081382216273887088756020946205746255706454169979,82879881509017066962218033252712892830187] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase44 : Segment quarter 44 0 512 147657 :=
  certificate 44 512 147657 [
    81355589872679381000819175038262431847007,79998448535117006824719805610608274412223,78300692503342415487048007495388286358295,76602770257201295838133644948635523126119,74564233296575452943128874711782706942895,72525363968093521814118266463865970725867,
    70145713771607577612498013985516190045215,67595590023814969794047962880433634481223,65045133908166254397598367183603078960227,62324038087701489076933428304138458567799,59261995205178321881005082228995584300155,56199453781017174059167374021403424527471,
    50478142112028492599930025012040791,45044630715861848106219408431,41640012072131493253142711295,38080575347175491728019000255,34056854420639554741166672751,29723554009276869132495293203,
    24461704084222496428651186851,17652259031072027731101878811,4807251602112067199214684519,3939878114276504406986,28568604760417788804897065957,24859015661839571998966599781,
    21612445170530432442839159653,18519710508195985220683650533,15736158642620680834674972581,13106442587555310312566610149,10631166824356423940996356517,8464771617256419661837294053,
    6297771965675338290899278309,4594697597335342617417931045,3045761298630300573547452517,1805705565265527607208204005,1339060152633302067370612005,350233535019136384438622079963877,
    49027200169877467070546061332150536451,46125164890712692690284874127,43804348299643117760985401835,41173933343504234218317908519,38079196406850174556905310799,34674861105125680931973663327,
    30806166034730775644390394459,26318387570997346151342049847,20747241512345457540990044667,13164159455619743589150362011,23676529510635,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    71011074364,13164045897437304294217484479,17806510234580482681297897755,575885259968950011295153555763,130816161415799941410334993983459477779,256068605628194183770752868399663287,
    2065926835705798116248005413,3151542277204084734099402149,5009963594971857733376782181,7641190779767729580277903461,10734832136574973074449543269,15218738241171189242771418917,
    66148489341797,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,1882923007394212090270,24306829150106821143561963935,30497153086331644547159001671,35604147197346497004778752707,
    40092057905800578020473768739,44115665513983168259056536435,47829712536028312291811396523,51234198962714890431453039575,54483867317400319286053473271,57423993975414234512918481923,
    60054541167050396441866111999,62685050570526819227145636847,65006018277333980184570530771,67172167912141117756928166827,69028794748967171116959959927,70885383797635737133271518007,
    72432431158859539258490129135,73824698217790683568864430751,75062184983654793351307168323,75990130062073013342817192415,566764296595588393997967656651123,212459794127555047459884768388722542843,
    1820944619608925636955618330723,4640334503593074723757227557,6651987178130302009867239013,4831612628188025542987008671269,901787127303869959108503271291715855905957070975,1016875470703514567939179852979512445935347410735379,
    46028819353580247877629849190341052178703235257047435,82710238846892381054927432485594092376571] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase45 : Segment quarter 45 0 512 147695 :=
  certificate 45 512 147695 [
    81185947190272285488696312226478968771179,79658498536032368897445664405422834520779,78131049820925397110617156186552670655267,76262820237834238635801275839450727814003,74224283277198492220481646099646415213495,72185247795217078305580367395863792882675,
    69805597578448724500308445056447994827815,67255473830656107009271244850664676889675,64704851541225508894685865753935615562855,61813614537300274341108647387156465783927,58921712817945263251765442965846947140731,55859005260567042247688735289286105961579,
    49991344445484821951353868026549331,44580384283992655364745563179,41175746750795243133114092535,37616310025839241607990381495,33592570209836247242583214951,29104527293562888549793598215,
    23842658469818086430607018647,16878452003843143196675148299,489468982246576687443,31969011080611549798739592741,27796403347112152935734398309,24240952290516788048433697125,
    20994381808431020528087290981,18056389660194589080129984165,15272535553941009549728667685,12642819508099011063401372005,10322286249810797226193508901,8000846315568588792233155173,
    5988589159656794068975376933,4285212569085266775055128933,2736276270380225280940464229,1650963051131481937553119013,1339060152633302067370579237,179279054628192104977388131443823333,
    6460763198877013890457098032167045407,46125240439357550167649290659,43649662453910244775676807671,41019228608304303854521616947,37924472782183186814487104087,34520118581769389124296903267,
    30496662116996753923863513691,25854122249661096581136321079,20282957301543275942380538355,12235609923481312970091006351,15429386733779,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    90308600275404,13628292338530995522275936459,17961233868470843560216758555,376062099744286341250552103242027,130836917926730495109747106102689351943,500213223530146355986098314791067,
    2220669349839842687465171685,3460725074017270767922163045,5473888896677702452808298277,8104511627769125173223206885,11507335772148168264779607973,16454562715522407438362390053,
    3877093,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,16878413948176306948262692995,24925874773734603728283896243,30961437306358324632353114707,36068412518682747124807404239,
    40556323227135702240595577643,44579911945852360450774567799,48293958958674132446607510451,51698426495894779107668298715,54793352345668409527999499255,57733460114216392726527839235,
    60364007305851429305257331711,62839774204417179556107324395,65160723021757282585288707019,67326872656563294257739500451,69338241998301146601796340587,71040069643369736018486987567,
    72587117004592412243798723299,73979365174057625075592170127,75062109435009936423698565683,76144797009115456912716171727,607329077136164190851744201607523,212459773846383382076756408656530589927,
    1820944619608925636955618330675,4794774786272216187436531237,6961169974925474196010106469,5069297229086042875413837413925,924600898540302165420597871707853564595630983315,1028544759350972592025385127359249083347219938480415,
    89718063784465812799486954934626831012189914601879,82370455001307216243317995877008598831623] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase46 : Segment quarter 46 0 512 147702 :=
  certificate 46 512 147702 [
    81016304528147589908818562921609325777531,79488855873897760125846498680568331014871,77791099821840759184523029578382385222447,75922870218457277913154047227383189115771,74054474441291904249880964294177537561535,71845297755557707978100876738994119087099,
    69465647538789344501422396919663689405483,66915357637497253895901083737929116947539,64364735348066655780135113020482610730091,61473166016850152202216581294987606168699,58581264297505044633188236376629583910011,55348415536383935122321613492422222713963,
    49666806065441771799547006066496591,44116118971880903731301485607,40866223934370791997177596915,37152044704502991487961729967,33128304888499997122554563419,28640243082759581051210140411,
    23223631744880733810983471751,15949902480926958164740770299,36604333294859268455825901879,30887626870528756144090925285,27023899702351613957960126117,23623191159854264843783918181,
    20376318446313594215899714853,17592766571532932192619452261,14808912474484710300563429605,12179196437866083851090909669,9858360948104952507835734693,7691965741004948227602897573,
    5679406362861621335224179301,3976029781495452227257555365,2581835987701083268579023013,1651265273363013008236173093,1339060152633301517614765413,158509906808134057360042467074003685,
    6460775871666779974142892723450956091,45970554602848049219262613939,43494957718711440311787358723,40709781368193700956295825979,37615006652605526537773615707,34210633562724670919272761959,
    30187177088728663681917487707,25389875817791903839662508595,19663949466072981251134720495,10997575390743782869431847299,1607859,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    865917661664870510,14092538770400188813572770007,18270700007273002323581962527,213353532471981173607857346806941991,141470726682442975769410109598532618491,976824209711629801044992575611,
    2375109632500969752634993381,3769907861589070916136512805,5937511976134001152217689765,8722574989886550936728711013,12434581921837394177573170917,18153708037857005728877489381,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,17806963489541490053079468215,25544901498673082797637274055,31580464031294551352002742883,36532677849243495731420596951,
    41020569659006020881976265523,44889415863587508621031213951,48603443986943349138283334583,52007930413628800828195212255,55102837373936499769945525239,58042926253017425589919058943,
    60673473444652461618892737531,63149221444527782454400256999,65470170261869011933177187271,67481577391763225171358714779,69492927844034019587104967523,71194755489102609553551395619,
    72741802850325285229107317463,74134051010567125474290174595,75216776382052379443908872743,76144721460470599435351755203,352490837608029601873083681820051795,212459751028672576197739750433614285011,
    3556532460173682884678942117,4949517300406261308409544229,7270655003193564436882357797,2676530639910623744448029984947749,970152599553353054460337727159379509970695205589155,5927469224995448969933378278862275600644181378003964207,
    89535911363008615707853010917963449542672166590887,82200978492681993777924359548090243912211] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase47 : Segment quarter 47 0 512 147761 :=
  certificate 47 512 147761 [
    80676520682552521576894266810072335848071,79319213191490654942317078388801483313891,77621290985924267693608065293664234443575,75753061382540796093645063398946132595591,73714358248133060809097952282211459503047,71505181582681264469562978233941928219651,
    69125531365912910663110463147908778431539,66575241444338400782530922062243603584087,63854311797655537525176064221266532865135,61132883649909406698123487681652744492155,58070840747103820225956322081793170576507,55007966995661297227505011480685776376939,
    48027351952048926786472833291339,43806615044921257624283188259,40401958613034541877148945387,36687779383166741367933078439,32664020677696689623971105619,28021216357822228981476625135,
    22449843625565651278576913019,15021334068544842203914275307,18300530651313989896214634589325599,30115425448017762087900826341,26251396057573060580602662885,23005127797754852930105791333,
    19912997598330213023611344421,16974703218638878465968691173,14345289395028411051398191461,11870315863302442737778580069,9549480373559325793032887013,7382782944209775492777958181,
    5370223566066449150155020965,3666846984700280042188429797,2427093464361680509260716261,1496522759246982286846383909,1339060152633301517614732645,81157090032873043219884511087867316351,
    12578158615247534241763277861308755,45815868757116302683683785155,43340271872978567326478764559,40555057743527838564095756867,37460283018716292108651629155,33901148534457707126989392491,
    29722930656859471490266565211,24925610505680152206218398255,19044922741135628631645391335,9914264455004249750844705139,1181835,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    974010660529471678,14556766312803450626288715999,18580166146074035186973182239,234163269874887739954949506799143199,141491475587467509952658396756111280363,976824209711629801044992575555,
    2529852146635014322778450661,4079090658384243101205605605,6401135055608314800966119013,9340638352003977251063770853,13206783335161043897636957733,1063580559379815934821,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,6046424,18735513030905547257855084771,26318689627211537916721596887,32044729361855299958615968367,36996943170579745851449281251,
    41484834980342271002004917051,45353662295456701362572168067,48912947913901868795638942647,52317415451120263107063122911,55412322402203464111984708599,58197668776373717397595851775,
    60982939583453494482283957239,63458687583328815317791476707,65624875006292314333962472383,67791024641097200106439314323,69647632579233949950968367963,71349441334835482538927098647,
    72896469797368854698980281035,74133975461922268546681571959,75371443338319320950569470487,76299388407513043005250734515,180475293645979832023529607203078490431,414961011938764011006303626212231359,
    3711274974307727455896108453,5104259814540306429382557157,7579837800006750471778893349,2757581098533906831476813037501925,993513879001436691527447932489165074856898229473463,5915495005176530277977716111246787873352163714662076735,
    87259530237623210397162878924875364316172032435,82031335830557298198046610806170587894303] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase48 : Segment quarter 48 0 512 147782 :=
  certificate 48 512 147782 [
    80506878020427825995835926447435268526739,78979263192396113495909245762065542222575,77281507120056693278346381237429232767811,75413111383456148494964364713708588569487,73374408228756100086450723670075167773647,71165231543021894143264078634908431750155,
    68785415172754057550920893655890629792823,66234959077397664951024401088925953889371,63514029450997201624734641594897628927091,60622460099508191963479298385388163011707,57730392206371288483413162026429329544315,54497543445250169299959390041383766987879,
    47710419940288135623079981028423,43342349723586133953917226015,39937712190387595272555957219,36223495172364559769323572127,32199736466894508025361599307,27556932147018920933137353447,
    21830798011161241830221449839,13938023142028680572358953431,17652761141509151167126286945749251,29188481520596096046030441637,25633634926928551775536107813,22387366667092330275211859045,
    19294632004757883053056317157,16511080139182578668121381029,13881666315590126201816177189,11406692783846143488613341925,9085555071853480523845524325,6918857642503930774420183909,
    5061040769271276965085895397,3512406692815780941237508645,2117910676771865962536884453,1496522750023609700235761509,685596769228491755194511807845,70523281277162981002156547415254354103,
    24566764397718151927806082173291,45661182911383429698375190995,43185567137778636962682505755,40400353008326782300325513803,37150816879915259795016256103,33591663506189616885110508139,
    29413426739124323869765732951,24461364073809833564837743147,18271153511288729927456295391,8366688234824207559107610983,526415,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    1071180655773577253110,14866270230538598796545427687,18734870881275091450877675807,130546177189691544625760824930070382871,141491450234457921173674541128121632987,2062602289485685092092651493,
    2839034934206813922310662885,4543015960072072872371825893,6864758135064614050131357221,9958701714121403014569307749,14288167536056492667477110053,62842438101413,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,11551992,19664062572268478012967946503,26937716352148891086101023211,32663756077569279991561849467,37461208491915995971477932779,
    41794338907300791209183480643,45817908718102521517435423623,49377194336546563050595322811,52626900479389479798671805407,55721788541005622875349879799,58507134915175876160893914107,
    61137663208119356874551167987,63613392318528745681654877147,65934322246402917781944110007,67945710486831199541477673867,69802318424966822936276962127,71504127180568355524235692815,
    73051155643101727684288842431,74288661307655141531990166123,75371367780451091986106092043,76299293969402254049305463203,191129874124427652450453484544510609711,414961011938760764379346378470049955,
    3866017479218400540014312869,5413744842808396120498961893,7889322828256826314141662757,1509566977237599524101746788927572540837,1016897994409882696841431467536147170754521413193927,11530770285646829158445309270892520802661866785280331,
    87081647013543155746001807015699576733240793539,81861693188715021893226512381529323967023] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase49 : Segment quarter 49 0 512 147780 :=
  certificate 49 512 147780 [
    80337069204803657301474064166683124044447,78809620509989008311198657951778933215995,76941557120962142159351400072942449201995,75073327517578660887981840698172276741015,73034458209379139363803494494988922622939,70825115370145450633546164969822379971599,
    68445298979595204437550733106173742748731,65894842884238811837654239976190393914463,63173747084056465793228696519313609725043,60282177732557542939071921729854141863039,57219968655970073746407212464890229658743,54157094904527531405142787466766086673511,
    46127941651602508224359337027,42878103300939187349391313943,39473446869051345152594414559,35759229851027183749388077975,31735452256091200526778141503,26937886532615637384755841755,
    21211733507290900353529350751,12854712215512519490559445447,8957965276773786210392553382868349325539,28416280107290460176867773989,25015873787060671482296881701,21769303304974903961950508389,
    18831311156756487462258464677,16047759291181183076249786725,13418043236133826952650939045,10942767472934940582154427237,8776674497307854358798523365,6609674836503400951005731749,
    4751857972476104780016769829,3202921664547690700365257317,1963168162655835240073353509,1341780245112937165873338213,685597090349412590330386339173,59868703335254301661416778992055601375,
    24487574920832997562279394265471,45661239570561229247496128995,43030862402578707148574919207,40090886869526875886596983379,36841331860871667489898957419,33282178477921526643164482159,
    28949199205945561093457316439,23997098752474709344783043111,17652126786351377307899857367,6664350601819691380743768407,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    9530727516892037139120207,15175755268031187525076060399,415107759449476544536226597151,141179991016006426493633454814531701007,276351016440775215724647666179164359,2062602298709057677629499429,
    2993475216867940986406775461,4851896534635713986757864613,7328381214520913299296595365,10731205349694598204899339685,15523992019613068501413407781,3680037,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,15222392,20437869599498489546947528995,27556743086310742192242067963,33128021408130028598175074951,37925473813252246091506584311,
    42258604219413669292357356363,46127412645061041724546845583,49686679364815779742271146943,52936385507657570040617831395,56031273569273713117228796919,58816601053976909024285133819,
    61447129346920389737942354927,63922839567863847066465242071,66089026990826220182662286259,68100415222031129905273998211,69957004270700821821559507783,71658813026301228509544286979,
    73051098983922802235328203443,74443328263920957138743954011,75526034736716907043171142139,710201889778102936200400898447,191129858912620447940957631999242619163,810470726442960708198089272969351,
    3866017488423758178359606693,5568185125469523185668816357,8353248129980685433156402661,1552061302660081092152857632338316426661,1040259251557221135377918531330509034436807126618327,11783961126641264513336560308128161074787385947059065179,
    86725532052446709490234889676029001374221965775,81692050526580422793034480034460521566779] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase50 : Segment quarter 50 0 512 147814 :=
  certificate 50 512 147814 [
    79997285359208579298143211138043983401643,78469836664393930307868381383960849027843,76771748285045650669616450385308172358487,74733377498201700165334612086104704488351,72694342036502695855265595989936698201055,70484999176986607192763152394906348459031,
    68105182786436351324180571993438182839363,65554560537570572418079125928339708286051,62833630890897603007271386305877287408759,59941895365616797434978251655766976730239,56879520135529845456423448958639435224183,53646339026835047643796678031034344641635,
    45818437733867360603858472003,42568580484514735663631895571,39009181547715095582321576919,35294964529690934179115240335,31116444420619779935625481015,26318859816901657351742884559,
    20437945387975817821122792019,19597335308702127872321406054959539,16600135697115047963119374458032319,27798518967440593733455892325,24397810424961259018862908261,21305982457009537168171619877,
    18367990299549733682285795429,15584136202519526189812996581,12954420156677527703485700901,10633886907612685903132613605,8312749195602009089611160613,6300492039708228765936606245,
    4442675175680932594947644261,3048481381886563085439556261,1808425648521789570418235685,1341780235889564579262715749,350946598153263555240275491444069,49234894579544239148541191511987308803,
    47827351426430873812932200851,45506553734051728299042310639,42876157667379902134929656371,39936182134326945522733550171,36686608226980181810719132275,32972693449653436401218456175,
    28639695278987040886345894487,23532833431138459224754391587,16878338667037420675467250127,4342986280773564179525110087,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    10135227374233998041071727,15485240296299277767089228019,334388066904664733553073080076571,141200750063476120983937655381419936007,276351016440771378802161534691264691,2217042572164826554698213413,
    3302658013663113172549610149,5315821836341558706189380645,7946444567414967028094807333,11503708994473151583330512101,17223137332742308603827366629,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,151886355636748,21366400242172116236801771839,28175788700714026290379426315,33747048123842883280969927315,38389739134588496761358191359,
    42722850651282861484075354963,46436916562796189345047710611,49996164402308367920978791363,53245870535925660282630999011,56340758597541803359174822903,59126067192777941887743429623,
    61756576596255491122752719851,64077563192529709458665343951,66243731726026151096281533355,68409862462140606903592946555,70111709005899626835204803391,71813498872034101494852881143,
    73205765940189743742055942823,74443271595519785003079535183,75525959178848678078707763691,485397002698186190334699012163967,191129843702051183765894783433249900807,1582950637583907633206908274791,
    4020759993334431262477811045,5877670153737612877859028453,8662733158230761276592946661,1615864530431305794639626743983929982309,1063620531005304772445028736660294022862257846849767,11760226408567262679189603223331050832195010526305096039,
    86547648828366644697868440992898712439098546651,81352266680995257981425043425875028021831] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase51 : Segment quarter 51 0 512 147858 :=
  certificate 51 512 147858 [
    79827642697083883718265461270224420541111,78129886665309292381774254775721844118287,76431964419178076253174175271236993323871,74563402508795639080249240844000954848171,72354392017125735131437775757083028722663,70145049157609636797528775244950528300063,
    67765066593277498210810410880702622897223,65044303160951250072977277511888264238183,62323207340486484752312338069542409901179,59431471815215582699153470738716264469631,56539071594797304041293139802574865372279,53305890486112409748980075456347944850527,
    45354191301998167862384659519,42104315163178486093426199567,38544916226378845462292925391,34830680318888752580438657927,30652160209817598336948865835,25854556707409045787967982275,
    19664157259437362702038534723,9807589598204187299938225531181296355747,16114150119294997229691790857310355,27026015322662040356098429093,23780049294298736362895234149,20687919094892110854910269157,
    17904367220111448832703748325,15120513123063226940647758501,12645539591355273025537629093,10170263828138372805213740133,8003566389583464868761001125,5991309242913056031111666789,
    4287932652323514887364008869,2738996353636487792832567973,1653985365842648106738899301,1341780235889564580336424869,179684702820312362050700720724006245,6668457608541368411960622692390226211,
    47672684470165058755934226855,45351867888318855863489530367,42721452932179971771066255931,39626715995525912659409472099,36377123207936589505601833591,32508465916474673624910039667,
    28175429966875289252901816915,22913825595669290433482525211,16104550547723464042967566787,461795486236932868403,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,408,
    10842738161775238350031652995,15794725324567368558858209527,415596914162602842659560644577563,141221506574406674683349767500633032955,539827307148461906955146908747927,2371785086298871125915379685,
    3611840801234912771008113253,5779444915797857405598772197,8564507929550407190109793445,12430652912707473288000875557,1008114223061995891109,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,173879006208732,22140207269401001321051556187,28794815425652505359665695259,34211313454403631337760197279,38854004455924746881386842887,
    43032373467708439069741615959,46901162994665382086521555863,50305668320042389641572813767,53555355564193750524577024999,56650224736342836222633151479,59435533322355602714279873527,
    61911300220922478865103850471,64387010441863684393813019595,66553178966136753994507324323,68564548317097977825730268015,70266394860855871857435282227,71968184717766974480161475307,
    73360451785922616177541614235,74597938551785600609833323071,75525883630203820601343347163,566526592774658771119336662042991,191129823419641578048189023024387180787,1662178800098171970800452225079,
    4175200276013572176401333605,6187155172782331082950245861,8971915955043948409927368101,869457477674090859782625373519531235935438911,1086981810450666150576771434282372014428254387802359,22922881004926258584612493062393652721447157329203575,
    84345474243705300623106497080809915233278443,81182624018870562402727885741722829886035] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase52 : Segment quarter 52 0 512 147885 :=
  certificate 52 512 147885 [
    79487858831216309303004354237691675710143,77960243982892274005343403466954947859227,76092014420083525134179193543868975780715,74223452489418678357602588692616966542259,72014441977466364805139453181751789130735,69804932964450783685339205753001099138083,
    67254643063158702751224449488368643806283,64704186947509987354774853791538088285291,61982924973545748919625801373309698872443,59091023294765460559081389486582296974463,56028481870614206587331999024873343882359,51523504580220195639757783650726089823,
    44889944870128975120910814263,41640068740532665388807130119,38235374520487336398045842375,34366414997551376560503163771,30187875999014290838365408035,25235529982470567818260482743,
    18890350250656348690984012339,4963987153562007730310046364053550850849048975,15709294184725256744085956304932947,26408254192017531551031874021,23161985932199324449217107237,20224296006230453419791374245,
    17286303867199380157787724197,14656890043606927691482520357,12181916511880959377862908965,9861081022137842433117215909,7694383592806306532445510885,5682126446117883846042508453,
    3978749855528342702294883301,2584556070957345780471126757,1653985356637289918637758821,1341780235907578429090092965,158915555000254315009815808657610085,6668470281333552051993907715211872571,
    47518017523122615186035247543,45197182042585982878180968971,42412005692069368872840464967,39471992370858924916991265387,36067657069135556642210646651,32198961998740651904383158899,
    27711183535006096511495080531,22449560274333040313453873687,15330762419185009473706232251,341880386360235886879,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,760,
    11461727107779603212031461527,16104191472592899359078189307,254364549840058689989690870050785555,151855315330116737491373541738126887151,1054195466769428989494644295799,2526225359736626154230425573,
    3921023598030084956077238821,6243067995272171054347201445,9182571291667833504444853285,13512339345057826264890518309,59536386828261,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,1606192551998120202422,22913995397939456989958801779,29413842150589857979289274923,34675578775739882007611804331,39318250887795065522834639631,
    43496619890354259774360685407,47210666912400529707022388123,50769895853222278867610995655,53864840592461840766523050983,56959690875144994985998322675,59590256956245963043308702707,
    62220766359722385828588227555,64541715186288113244193885123,66707883710560056395225533339,68719253052297908739349482343,70421080706589870742650719019,72122870563499847465470069471,
    73515137622430991226088589967,74597863003140743682291829299,75680550577246264171242326475,310830778183217367519017265173694815,191129798066629571417565656628694862043,3246442968941742130469633253,
    4329942790147617297374313829,6496337969577502718263524773,9436143497428068824581078437,891736551149766599868103818782079419309246559,1098651054499357365765093408880357913316695431581959,23426168743249538265019822643474175909178672688140685699,
    84171760157689612349311682369154557255391735,81012981356745866822850136436853186892383] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase53 : Segment quarter 53 0 512 147921 :=
  certificate 53 512 147921 [
    79318216169081710202811745429870536299211,77620293983807636079249277421734615847715,75922205584167033643263652235448601711475,73883502470041717634955360080480708367291,71674325804599824816915837718898757669879,69464816771291940243375601557298936878123,
    66914526869999849637854288375701803340883,64363904600851651455514022785886562096239,61642642626887413020364969804639533339775,58750740907542305451336048988547880555647,55688199503663547890337473268638526772339,51191177269144130668725419031777776731,
    44580422062926770121922284595,41175803419196415268778478595,37771109208374458314871966659,33902130786749194961893657459,29568849283300310805486668567,24616484377290655756977965739,
    18116562122117894121655568931,2520851575521978990307743283830177871046746490278267,29190899363156067915508764389,25790493052149651257792615205,22543922570081898135955756581,19606232653318385293557422181,
    16822680787761095307131968101,14193266964150628442317282213,11718293432424660128697670821,9397457951904915219733011749,7230760522555365470307671333,5372943649322711660973382885,
    3669567067956542554080533541,2275071042707270486790429477,1499242842503244798738487717,1341780235907578429090060197,81364781905998256950495947300432169091,12983811783259241186870690104822103,
    47363331677389742750549576135,45042477307387178414291520023,42257300956869438508977064527,39162526241282390540184586863,35758172040867466950087543423,31889476970471435762530290291,
    27401679608047576854139472463,21830533558620186180481976847,14402231785737007720233535919,157396052176265414923,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,952,
    11925992438339226468493822119,16413676500860990150847138047,140889235067160271500007205908535331087,151876066770444889982720142656797821151,1054195466769428989494644295747,2680665642397752668570691557,
    4229904163370353483852655077,6706691074728470303512439589,9955074927241028694774918053,14593421314498371376363285029,3515749,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,1753782278182818025790,23533041021567240124503689607,30032868875527210598845778487,35139862986543189506128186039,39782516209130189742956448535,
    43960866322223452515901639523,47674913344269722448496233375,51079399780179672624992652235,54174325620729931008469076967,57269175903411959327970397171,59899723095046995906699922415,
    62530213609057487213398559707,64851162426398716142486784959,66862588445759987308844747667,68873938898030781724658109279,70575766552322743727959313183,72122813904322047916416273107,
    73515062073787260198453938815,74752529950184312602341837347,75680456139135475215297055163,169779169720818555434651481046567471435,373300940129730436473803239190939847,3246442968941742130469633253,
    4639427809192334951635975525,6805822997845592960209550757,4989604574595264078130223512933,947369981158099337081767829893913941580329896055,1122012333947441002832203614210142901742146118226199,23379026683468294023494705078523297802071375077819453843,
    83998046071673924075516867080968078733220355,80673197511150798490925840325316196930155] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase54 : Segment quarter 54 0 512 147930 :=
  certificate 54 512 147930 [
    78978266169997072275537604224685096407767,77450651301390627374224982466982444372783,75582255564799986113517855766212265382783,73543552450664756912308131468344416637891,71334375764940454489436346499079130452991,69124700598415496733657111431529301120047,
    66574410676840996524483550802213939975255,64023622233910915624007501812568912368751,61132219076476294764225906408408300983423,58240317357131177523790428112264577651839,55177609779480440764969775573903607633011,50692696468498470347847960764345979991,
    44116175631057577380381330479,40866280602770837683112250363,37306843887038208194843315131,33437865465412944841797897067,29104565072497003306903177995,23997457652352177237514652315,
    19922176501125821150208064425101847,2450836155861273593287048774596222956457437651079523,28573138232529573508951658533,25172731921505143001408164901,22080601722098516944741127909,19142911805335003551513237797,
    16359057699081424022185663205,13729643884694329193152044069,11254368121513457221165014309,9088275145886370998882852261,6921577716536821248383737253,5063760852527539475904257317,
    3514824544617139795835935845,2120630760028128474428988197,1499242833279872212127865253,686989451772867951998531819429,70710206499393196213146231530777659575,25359055741491596325007802026347,
    47363388336568668199577323991,44887772572187248050495228451,42102577332203576666532776535,39007802607392030211155790455,35448687012599376708141517439,31579973043514042005148633715,
    26937433185401756149520435787,21211525723148765589329316363,13473682262821949138028956067,24226352498931,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,47387967788,
    12390238879431791796645464243,333558402545575859505771317507,140909996651169106486199704966198249735,151876041417432883352096776295482018003,2058975521034040995106727141,2990150670665842360760870821,
    4693829474299570240138946981,7170011922729865895384001253,10727578572019581523450243813,16292566627627612029606832421,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,1882923007394212090270,24306829150106821143561963935,30497134206087959205459003975,35758870822013484747196926655,40246781530466439862917991199,
    44270370249183098073164122987,47984398372538938590416210851,51388884808447762867005819855,54483791768755461808689023975,57423899537302319657066335219,60209189233848028220335328235,
    62684937233724474955816799191,65005867161598647056106032055,67172016796404658728489716619,69028643633230712088521509719,70730452398055616713335016211,72277499750054920351969053383,
    73669747919520133183695424115,74752454401539455674733234707,75835123086176792885222082987,169799923697683430570246869654017788215,373300940129726894699222321415604395,3401185483075787251442613477,
    4794170323308365674099506533,7115005794640765146352385445,5227134508546234463935939575141,970183730619119811981808153719335066003039701131,1133681600294155157615781222485319496908012453990695,45570452531058985575934943938871703313630455036154271,
    83824331985648094598129151777184257102289423,80503554828743693307396420596568055681655] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase55 : Segment quarter 55 0 512 147964 :=
  certificate 55 512 147964 [
    78808623507862473175344995416863990551267,77110701282013666652758346038582236844859,75242305545423025390871203614896996553607,73203602411005386586009232432260873622475,70994259592064020652305004911060303680519,68784584405256643621467541939511152514103,
    66234294483682133739706832772444982383707,63513364857281680086004221253148793476211,60791936709535549260132236334321135850627,57899868836690958905212645062294911030399,54837161238747909021246023334872401843311,49017788726482279558417753294181459,
    43651910309722453160326630443,40402015281435714012813364215,36842578565701958624570477491,32973581254609637343281548131,28640280852470323221709130499,23378412037948893689066064527,
    9977983257455948890429258576794854263303,4541058258048608426846167101922695404822860107,27800634587751020131594195301,24554668559387716139464742181,21462538359981090631479777253,18679288716673346665076447717,
    15895736851080028430314101669,13266020814461401981915323621,10945487556191203092972756389,8624349844180525729695489509,6612394919741649064388353509,4754578055732367290835131749,
    3205641747803953212257328293,1965888245912097751965457253,1344500328369199677765441957,686989772893770772735896868773,60076397744921074034559814351245166819,25279866264606441959481114151299,
    47208702500059167251123538407,44733086726454375065186634287,41947872587779148365907757663,38698336468590997897520417403,35139201984332412366169475715,31115745510334153328933374579,
    26473167864066632479221549639,20592499007435910906601605635,12390390225772845434784254359,15979209689303,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,71011336620,
    12699723916925506974905927871,650780518741434242743338338563,151564579663680187920449263249766566143,296633427253352410756056332470765759,2213718025944713529469117669,3144590953326969424856983461,
    5157452544550511302276786533,7788377507078823280402147941,11654824721708806885414283813,961853244933350696869,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,16878413948176306948262692995,24925855884268672799458855347,31116160931025311825015474771,36223136143349734867225610955,40711027962336758504365787943,
    44734616671828918777783159663,48293902299497458797527665575,51698369836716979558614502351,54793276797023552600390863847,57733365676104478420364397551,60518655363425689046871772135,
    62994384483058450440653212627,65160571906021949456824241075,67326721540827961129207892867,69183329478963585073830103883,70885138243788489698643610379,72432166706321861858696792763,
    73824414875785948790516288103,74907121348581898694876432903,551281374986107365757721708955,180433732453395911230053988303593916711,729103398695662932990496890964111,3555625756531556128511327461,
    5103353120121551708996009317,7424490822908855387224669541,5385590946939210831355834957093,1016852255565145622493262417781766137498923709173919,1133658831244197822829161973307466306563234074431795,46570794633289804535208621788079075671107995170450872751,
    81519915359149302569376063173820964999711,80333912166618997727518671291698412688003] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase56 : Segment quarter 56 0 512 147978 :=
  certificate 56 512 147978 [
    78468839641994889088677331467229095039727,76770917436428492168561183868474958025539,74902521679545537782708087978643273421711,72863652391628425863362003820124581893075,70654309552404640654599548394993409594383,68274327028637321276365117062376124519483,
    65894178290513377106022388617510229447775,63173082490340944254498276740583447204983,60451654342594803756039142720986307728515,57389445266007334564555601537560829727871,54326571534847211499529995501134780568687,48693250346439229406610891300574291,
    43342406391986179639918955559,39937749969322835929639488495,36378313244365708504541825963,32509297043807455744604932951,28021254136756343188763282167,22759366423544483691021896323,
    5053279118402782078855129407667399600611035635,4429772304810960665300368347700089509833773363,27182873457106511326527640229,23936605197288304224712873445,20999217511997708889435592869,18061225363761278539916204709,
    15432113771641743579658345509,12957140239915775267112476005,10481864476716889445298068965,8315469269634899564648488549,6303212122946476329563414053,4445093027464277049962847653,
    2896458960232153062969269413,1811145731778052082310339429,1344500319145827092228561317,351738879778489208964553361348517,49442586453907393213585913144427563267,49374814346704313879797959063,
    47054016654326294815637866999,44578381991254444701323233851,41638406458202613989101111911,38543612843924009605346364035,34829716956064322124223449735,30806241592600131058583571059,
    26008921432196313837840861763,19973472282499684736774932987,11307079299256684353051888011,1640631,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,722470948536422,
    13163970348794700266135619783,414408472377215044438121803286787,151564569523715743100239341831321176311,296633427253348573833288760365893803,2368158308623854993148421349,3453773750122141609926076261,
    5621377855461713658979854629,8406138637741345387687717349,12581466408488225482546751781,56230335555045,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,17806963498764862639690057911,25699644012807127918610287043,31580445141828619873354779231,36687401464687110887228213971,41020550778762336090032048943,
    45044120598787438984961723255,48758129832676221573903190955,52007854864985069800560528335,55102761825290516942430079975,58042831814905511283755617263,60673360107850117897319746531,
    63149089218259506704490564559,65470019146132552904805845931,67481426276026766142920264571,69338015324697583959112649539,71039824089521362683952204543,72586852552054734844005386927,
    73824339317917719276297095767,74907045799937041767267797495,444515299840850695572961774209419,180433714706287506264099051289926060307,1424030075577466666004478707823,3710368270665600698654751973,
    5258095634255596829969022309,7733673619704027573367536997,2879037852334878003268423863991589,1051905548111876482906002101924692553669023187570867,1157020110689559200960904670929544298129247795253571,46478287699718310456691482254636766960974189741055220155,
    81350272697024606989498313869020075037227,79994128321023929394413783559444011422351] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase57 : Segment quarter 57 0 512 148071 :=
  certificate 57 512 148071 [
    78299030826360816874000609683525454140155,76601108600512010350233368121576335709007,74562571660168577060060859929456935146395,72523536218751982354824105315072357471195,70314193379528206816287615186188452008979,67934210835478477834401513429623915648063,
    65383754740112172042784756801228999070819,62832800143682608354056853551264589812859,59941230792183685499900078761736402474115,57048996745557202754257554989110875886719,53815981810654200852667999604304246445163,47076613945210506484719248086095,
    42878141070651055419797146659,39473503537452517288191724519,35914029033563526905932352419,32045031722470079724669438799,27556951036487104211598969579,22140320809140073692910652019,
    2567689228659394956782669468548713397828975285408227,4318486352899924467153189056641970973912273179,26565112317238631033288381349,23473586580759826690791921381,20381154149880283125930088805,17597602284322993139504634725,
    14968490692185444331566849189,12493517160459476016873496037,10172681670716359073201544805,8006286472839727379579330213,5994029326151304144494255717,4290652735579777399256112613,
    2741716436892750304724671717,1656705449098910618631003045,1344500319163841490738010597,180090351012427896757530990114789285,6876152018208140785103658051579824419,49220128500972567344219163051,
    46899330808593421830329272835,44268934751143841803164551747,41483701723002683075481897583,38234146705122977291710990983,34520231927796231882277423751,30341995160730938866932681327,
    25544656110861189617719085631,19354445557562332117285603827,10069025867829850736957098363,1247371,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,847903261008167094,
    13473455377062791057971742927,253796632467565292284323327265147139,151585326034646296799651453950534273263,579362162604263193586601958787219,2522900822739885165856105701,3762956537693941209458321253,
    6085000925694640872364026085,9178944504769444235311425893,13817290892044801317556758565,3318693,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    6046424,18735513040128919294709860579,26318670737744481087989713367,32199471866765972492911250031,37151666786023361007256865503,41484797201408156244962413367,
    45508367021433259139824978811,49067633750411369744159869871,52317339893253160042573695955,55412227964092675705795251175,58352297944483172110359170027,60982826246651150760710933471,
    63458555357059413667907832775,65624723890556981205430864803,67636112121760765028202842995,69492720069119761009612720951,71194509935254235669260798707,72741538388563109892552362659,
    73979006274184660783024835147,75061712746979485337166809575,525724118089273051414795243424123,180433694423877900546537406069139196155,1503258238091731285072999368763,3865110784799645819627764965,
    5567580662523687070841273637,8197901152882790348602211621,3031126025872048538986860909726334181,1075266805259216250670484950634632461483548833910983,1168689377038994285451854001996259550211952458273107,90600881812995606088169401073152770697657482233223627,
    81180630034899911409619988103398162174519,79824485658899233814536034254505682506395] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase58 : Segment quarter 58 0 512 148037 :=
  certificate 58 512 148037 [
    77959246960483338937244627425126118036227,76261158601417459231237809933387328820055,74392762824252085569145318621036527522723,72183586199375021630996861542970991416291,69974077186369353704098046257188976301083,67594094642319624721031352316888355738695,
    65043638546953318929414595125543452152935,62322542746770963213581918290812247381115,59600948425242939995806408687717956818055,56538573174873578414780527187360575329407,53475533269931562957851397029617846654059,46759662581190715037065716274251,
    42413894638780736778416458779,39009238216116267168230181859,35449763712227276785903700891,31580747511666772226085980995,26937924311549752141798345439,20247174602279424087425302154906215,
    2497674009724452159092762309661561510686153397768659,8067050151905217879293848354770066280703,25947351186594122776903931045,22855523218642400377530570661,19917531070441997726592227877,17133979204866693891413138405,
    14504867612729145082401611109,12029591849548273110414581349,9709058600465418011063672549,7542361171133882110392000293,5684846529356131959425130149,3981469938784605214186987045,
    2587276154213608291289488677,1656705439893552430529862565,1344500319163840940982196709,159280638373162546375798183545821093,6876162155699123968678140115354798399,49065461553930123774320150971,
    46744644962860548845020711443,44114230015943911439301151311,41174235584201650761913633399,37924661686079384986593692299,34210746899528141640331397767,30032491242995791246431849071,
    24925648284614266963395152443,18735418832624979497796241899,8676192143337109042727618927,559183,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,937979663413641446,
    13782940414555379786502375639,140598463908985210222530948414699489535,162239903977792917065120318358506129635,1131566723836451549981150759023,2677341096195654042924819685,4071837103034209737233770277,
    6548624014374312158384040037,9951448149566011462496266405,15361995922512914904556709669,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    11551992,19664062572268478012967946503,26937716361372263122955799015,32663737197325595199617632891,37615932107359611677041363687,41949062522744406364923956031,
    45817870948391779346936400767,49377118787902832022960671667,52781567426431922818882112467,55721712992360765947674168295,58661764083284204973750389739,61292292376227685137584720859,
    63613260092259344581594188739,65934171130667584653479611291,67945559361871367926361525099,69647405914852633994988423983,71349195780987108654569392871,72741462839919378864850569879,
    73978949615005735333997087291,75061637198334627859802360279,289939906190126592616585253019158887,180433669070865893915914039673463654631,2936051246272912666158201893,4019853298915676542091263205,
    5876763450095486670373518629,8507083949677962534745079077,1615739834147351969055299771932830727333,1098628084704577628802227648407826180501391201636567,5843812140836052538595018479440597203826256499628380511,90245189387293406153918283965596056389237365078596055,
    80840846189304843077696268452613475635779,79484701813304165482611738142968658989735] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase59 : Segment quarter 59 0 512 148073 :=
  certificate 59 512 148073 [
    77619463114898164454228057438754923418383,75921374735549884814795534819384835707747,74052812804885028366812949511851732210603,71843636159725554825012245549086641394667,69634127166992383308863668544283202720799,67253978449160771607661191204152795796555,
    64703356200294983030153764119823240041579,61982260400112636984547052018526787638399,59090524854559315656329957346719993271431,56198124654423446603301888455243256763519,52964943545738552310989400569768639665255,46284274244401395198485776110663,
    41949629326668985144972381207,38699715399690690132319734747,34985498390889900765968206739,30961720795953918093114084155,26473640100745318193552198355,10148375861923375878372071328527135345239,
    2439327967925074616022234743174898543521840970437055,7854705969462130964565843411056342241503,25329287824476695913886766501,22237459856524974064269220005,19454210213217230098939632357,16670658356865298299541544101,
    14041244542496217870091148773,11720711275002646395611733669,9399875794464887638967181157,7233178365115337889541807973,5375663732560959774356004645,3672287151212805065972637285,
    2277791125963532448926719269,1501962925759507310630591397,1344500319163840940982163941,81551707128230889717976674019975317635,13389464948853391640372548375005527,49065518213107923873196902859,
    46589940227661744381131262495,43959525271521734938489817687,41019511959534663019495393919,37615195547277226223295662735,33901261871260051948208294539,29568244811127724954687769195,
    24461382963279142743340452407,17961649602776954893633227235,6973854519554839001311709535,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,8421835256005824462919,
    251854284238071819626084436187,151253049458035432447816710334035609851,162239886230684512394169452845451692247,1131566723836451549981150791743,2831781378856781107020899557,4535762413963426492446287589,
    7166687367286380284617992229,10723951785121192254316849125,906386908616604427685,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    15222392,20437869599498489546947528995,27556743086310742192174959099,33282745023573643753982659207,38080197428695861797070015219,42258566449702926572102519619,
    46282117371037599501799656327,49686622705637979643461503923,53091052463923385097682914263,56031179121938426774277721063,58816487717174565302779218919,61446997120652113988032695255,
    63922707341594445416581598139,66088875865866389117436169111,68100245216827612948592003939,69802091760586632880203860771,71503881617496609603023211227,72896148685651125950252321419,
    74133616562048178354140252719,75216285255910013501457861063,289939881436161507305979484568783191,352410055754835877451634880552519887,2936051246254898267648719909,4174595813049721663064276197,
    6186248478363576912319544613,8971009260625193689540852965,1698031488630885463770508307864711040302245,1133681377251309818442963117315214336891166808871143,5831838788783731010533735999168578019102164812363370863,87894220052836599413553964042301096668564422859239,
    80671203527180147497818519147743866196563,79315059151179469902733988838099049550515] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase60 : Segment quarter 60 0 512 148138 :=
  certificate 60 512 148138 [
    77449654278981682634719650071070170321691,75581424716172924093329474288718258705259,73712862785508067645346312520501604815795,71503519986849120987880903961067814622195,69294010973823636347766373490117931635751,66913862255992014973976747049286762337359,
    64363240007136129916783026546335376675951,61641978033171891481634550025909370819711,58750076334109193517437891254551133656199,55687534930240349149340747677541735273595,52624495005006010897039106573669177660519,44735240134929044757047413827,
    41640106510243407559306120211,38235450078354440012291083219,34521214180087719167291591563,30497436585150610594530626351,25854594486342034645170719431,5142614001289584466607677801218017361503685195,
    2380981926122976140648187334415933797383467504964015,14657777944334429638334697726120123,24711224462377284549964453541,21773836777086689214687172965,18990889365233848905577519973,16207035268203641412031012133,
    13732363967950591155288301157,11257088204751705334547636005,8935950492759042919535632293,6923995568338180102982164389,5066178704310883931993202533,3362802122944714824026611301,
    2123048611829487327953673573,1501962916536134724019968997,688382134317226134404042349029,70917898373758767834682277242231277751,26151337413858483805176124262767,48910851256842108266443114971,
    46435254381927745495915825707,43804801646854747196138719843,40710045820734756056078158467,37305710519010262431079402131,33591757953526029677925632651,29103998388481904250068732523,
    23997117641942892623311833651,17187861474239626224278735323,4497747684374667228875884875,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,9228459159491931512619111,
    648304562957419038394024167647,161907637542386855129416878583691987191,162260632600410263677306427375521384647,2210091257493069433556935141,3140964175669967141917402277,4999385484196353156074645157,
    7630008215287775876489521061,11650593481123982888304092965,52923210540069,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    151886355636748,21366400242172116236801771839,28175769811248095361554385419,33747029243600323839176739475,38544443860566180438517811963,42722812881572119313576364875,
    46591621297996119708911111051,50150850238816742969525767095,53400537492191475339628940247,56340664150206517016223747047,59125953855975597616414624739,61756463259453146851423882195,
    64077412076794376330267954103,66243580610289691518154378127,68254949952027543862211218263,69956777606319505865512454939,71658567463229482588331805391,73050815641918066907224246907,
    74288283518313993960961149471,75216209707265156573849225655,159083028051024754253825314016118163779,352410055754832335676772453457479859,3090793760388942838865886245,4329036095728863126743612581,
    6495431275158748547632823525,9280494288875269532977396965,1763323417039450175980315416442325210004581,1157042634398648256976914880059940321317091229962487,11367287915878610572081804488281263414146429373157759,87712067631378986938171337240017728569698808011251,
    80501560865055451917940193382121919779423,78975275285301982295752041846333714076351] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase61 : Segment quarter 61 0 512 148112 :=
  certificate 61 512 148112 [
    77109870433396508151703079521748988695335,75411615880256432602413933543247838090103,73372912766131106922699083908365313119167,71163569967472150593827118431829405766651,68953894780664783234396212377382371726383,66573746062833161861787177557268580144215,
    63852982610224494446534633043020077012083,61131554482760773225494910168925801485443,58239652783707978781613110337500387841159,55347252563289690452346221921306918163579,52113905280822903770491393156019163632739,44270993703059852015573568575,
    41175860078374214817765166091,37771165867552258413681576907,34056948858751469047262940031,30033152374347303095947168551,25235567770628054062469057211,2626195635177383521736732151637858644285110426112571,
    2322635862020132466743516474485124941569458976625051,14333893191835378415152873199571087,24248205845848806465213945765,21310515919879935435788245541,18527266285777549107730209829,15743412188747342163939515813,
    13268438657039388248829386469,10793162893840502428088721317,8627069927436788241587593253,6614812771543007368157224933,4756995907515711746924076965,3208361831060215723075690149,
    1968608329150345865348078949,1347220411625462189657545701,688382455438146969539916880357,60263320431850088493942508819032525027,26072157603656943131585908656515,48756165420332607318056438251,
    46280549646728941032026376759,43495354406744144297912928875,40555341085533699792240806539,37150967995652844723562875543,33282272925256813536005655179,28794494461523384592713124455,
    23378109806472597932066015787,16414073354925669591846128079,471019985273273289019,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,376,9681824833629692365422715,
    453784840137159536361897380350179,161928396589856549619721079184939993327,316915838063511754147954299795949751,2364531530948838310625649125,3295404458331094206013514917,5308266058759993720704869989,
    8402814082315874174357448485,12886720186912090343753000485,3121573,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    173879006208732,22140188379933943942563858779,28794796536185447981177997847,34211294564936574508961237663,39008709181901304658639620867,43187059304219065918169385811,
    46901106326265335850831088527,50460354156551890590026599355,53710022520459566131330780119,56650130289007549879614966755,59435419994776630479805844447,61911167994653077215287315407,
    64386878215594282743929375663,66398285345489622431773592455,68409635797760416847519845199,70111463452052378850888157967,71813253308962355573640399555,73050740084049837942760868463,
    74288207960445764446741924367,471434299083706893916043282855,159083012839217550039477085175243098415,688300890146223909780247813736599,3245536265299615373228276773,4638521114773580781005274277,
    6804916303426838789578849509,9744419590599129200674208933,958721060453518890757887944533708397768712144963,1180403891543264436578034126661290218889674720022791,11616508411943400670568263895265556597641145332523209099,87529915209910979484476685774553644397614601738751,
    80161777019460383586016473731337233240683,78805466469677813601389603104829232616139] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase62 : Segment quarter 62 0 512 148188 :=
  certificate 62 512 148188 [
    76769920414019557100462408389596081623855,75071665881161891154824932272160914772863,73032796593254673085567742320346486346695,70823619927812780266347627212078497993731,68613778607788339724677721688662782546995,66063488686213839516685329140817136096347,
    63512700263566158547273801474418630956151,60791272115820027721401816555590973363331,57899370416757320085799176764864249566343,54836662839106583326978524226571999024251,50360430014525724788197172629609223263,43961470895857647016585038903,
    40711594757037964697803656199,37306900555439380330507733959,33592664647948161548746591095,29568868163543995047675005723,20572013318577374270211736205003439,2556180460849375638981341592589129482447926267187759,
    2275958930448640064824693458126289456394747977798023,14009849987837557208788656139604047,23630142483731380153026336869,20692452566985881709137484517,17908900701428591722712063205,15279789118514414951629053541,
    12804815577583088999664148325,10484282328518247749066907685,8317887121418244019663659109,6305629974747835183088066661,4447813110720539561854951333,2898876812033511917567696613,
    1813865815034314593128701349,1347220402402089603046923237,352451933241200598351236613560805,49629511676140025981066921373307160839,50767515872601149933653395863,48601479574600860232654686715,
    46125844911529010668162976323,43340649671544213384293714547,40245874946732666928849586831,36841482967384754481616882331,32818026502612119281116383883,28330229149411632409513200231,
    22913844485136347812104473127,15640285226388340372735822275,351104885396576307495,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,696,10286306226212080462839947,
    273957337712417029872617709210306787,172582979602367631053970355993514821863,316915838065926064156717828462659747,2519274045082883431598629349,3604587255126266391082607717,5926631643126965504232465893,
    9175317727112441402615998053,14431425226603575967607727397,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    1606192551998120202422,22913995397939456989958834547,29413823261122800600734468647,34830302391183497163419388583,39472974503237554778668272395,43496582120643517054105848663,
    47365352758134528592304933779,50769839194043352868827401147,54019507548727656373276806103,56959596427809708093224324067,59744886124354291306409364443,62220634133454110078678535115,
    64541582950794213657548622763,66707732585600225329932274559,68564340532960347211383245639,70266149297785251836196752131,71813177760318624546005748407,73205425929782710928069462627,
    74442874916711580053495712255,788501597198340756381470099863,159103764280783642274960879645780887835,1344337676076066945833731803251,3400278779433660494201289765,4793263628889611503468805285,
    7114099100222010975721716965,10053602396617673422598110373,981534809914538067586189514730794839001341118567,1203765170991348073642609030790618460281755848544535,11592773693872185068483193829475411971635178170319638939,87165075083787897219377028422625633388493624809995,
    79992134357335688006138724426467623801463,78465682624082745268285291270377181319895] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase63 : Segment quarter 63 0 512 148188 :=
  certificate 63 512 148188 [
    76600111598385484885786262503694757172027,74731715861794833952491986702223816037255,72692846573877712361739922087492783313871,70483503754936346429216285624059671221255,68273828568128969398378822652510520022075,65723372493054976730727443029578463777887,
    63172417896625422714586688880383536403575,60280848565418812985577035638540261102727,57388780692574222630657444366514002695303,54496214298374051583254771987540793234551,50028102713353178950856229492409046107,43497224463988454275044084787,
    40247329435701715127530818559,36842635234103130210479082431,33128399326611911428650830703,28949841447830015014729157391,10361220279818377472113820369711663811235,2497857299617294047270595970828054097923675087540767,
    2217612799435395345148827094529382013510988655169907,26103907089565676239138346597,23166821635747998410982152485,20228829487547596309799656357,17445579853427196131914243429,14816166039058115702463815397,
    12341192498108775351989428197,10020357017589030993854357605,7853961819712398750476329125,5996447177952662998018941093,4138630313925367376785825765,2744436520130997867277737765,
    1659123300900269473229430181,1347220402420104002630114277,180455434385336128123512815247186405,7083843892573712406639703763033442595,50767572531780075382748285355,48446793728867987797101906443,
    45971140176330206204273527371,43185926046878351541849459323,39936389927689075173488134803,36532016837807093655080438427,32508541474344029039170357899,27865982717541313768132545123,
    22294817769423493679132576287,14711754592939213269044988347,166619424762943179023,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,888,5551452934053408633596532181147,
    150920744994349300162741461962216425703,172582969462403186233760434575069399263,618976246222578888389363668699275,2673714327744009947012637157,4068512556832110560758277157,6390254722583264754471445925,
    9947821362667622193362838949,850920572298784383909,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    1753782278182818025790,23533022132101308645922834823,30032849986060153220290972215,35294586611210176698857654963,39782478430197200885753711379,43960828552512709795646802783,
    47674856675868550312898923415,51079324222311443110840568767,54328973687529815136641977303,57269062566610740956615543775,59899609758244651635438193627,62375338868654040442541935555,
    64696287695218641958173641635,66862418440557596252069628791,68719026378693220196691839803,70420835143518124821505346299,71967863606050371081651686059,73360092886048526534823217747,
    74442780469377419060695665139,444277586362672391853319639894403,169737567964653363540485857194137635075,1344337680798433428703377016895,3554719062112801407051037733,5102446425702797538365308069,
    7423584128490101216593968293,5385126436073212425788674702437,1015766540917206221534696428543266828206766278783,1227126428138687841407091879651673807317751169814823,22595733577679657416511224786675212403024759311929767,84944260433695713171006947130295057196126902811,
    79652184358241146559730314776098111820419,78296039961958049688406965504755234902755] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase64 : Segment quarter 64 0 512 148209 :=
  certificate 64 512 148209 [
    76260327732517900797937430472590180455235,74391765842417873231025926171557239067539,72352896554500751639092693475356491584471,70143553715276966430330238050156599776271,67763571191509647053276397775306772583487,65383256299896123617357281916842903835747,
    62662160519996187177764000504630782235771,59940566198468173633756231060073431405703,57048498325623573606250067710979981546631,53985624594473354060358152533085760656503,48368771387521606726230733030462551,43032959142653330054989384751,
    39783064123589962944330894331,36378369912766880090450430903,32664115115808603930134481767,28485557227803335479290923783,5254205775458921592541628511379364459237116567,2439511302422130486831065471089995583857530400903695,
    2170935734045821784001275046066160997655499995353439,25640586241582294498167904101,22548758273630572647476648485,19765508630322828681073319013,16981956773988911281258454565,14507285464512488987660967781,
    12032311932786521223797203045,9711476452266776314832543973,7544779022917226566480912677,5687264381157490812949815525,3983887790567949669202190373,2589694006014967145887915813,
    1659425523131800543912484325,1347220402420103452874300453,159686291517038238224149002777287141,7063087377929339179667542755901360447,50612905575514260325750311359,48292088993669183333279599127,
    45816435441130275840410126935,42876478797543250706862017155,39781666293798714844526414491,36222531809539003962890226335,32044295042474836847519435403,27401717396206190097833658975,
    21675791044486141609399028247,13783205070024154137084594607,24776175454455,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,8585484,486753274281733619406991394979,
    161575333078703140991417276569456527591,172603725973333739933028431506206673107,1208937980903474391942633965675,2828456832654682480301285861,4377393122154364690024244197,7008318075495332880705398053,
    10874463058670412828423824613,49617159299621,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    1882923007394212090270,24306810260639763765074266527,30497134206086833305552161347,35758851932546427368642120383,40246743751533451005782362907,44270332470247857965903481699,
    47984341713361139041429523355,51388809250580659802449251263,54638458715797905378588036055,57423786200501101285711449055,60209075897045683949006490583,62684805007455073305933155263,
    65005734935329244856466574235,67017123175757527165688843115,68873712224427219081974385459,70575520989250997806813940463,72122530562317312588379425439,73360017328180297020671134279,
    74442704920732562133087029731,269008474332001800210830607315470707,169737540076340156158399897813778745583,2625659532791425891926801253,3709461576246846528024050725,5411931453970887780311301221,
    7732766925285273402736835749,5543428207519141846587457371237,1063529053310386105875420011201472550225933056381079,1250487707584049219536298966588580378375304408600887,23090561747395962838704067024427919592288911688869843383,84766377209615648378640475425628234639656786471,
    79482541696116450979852565471228502381199,77956256096080562081425018512921179951855] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase65 : Segment quarter 65 0 512 148251 :=
  certificate 65 512 148251 [
    75920377733423349680122463905187270824783,74051815823040912508378698122370934313883,72012946535123790916445464863220199855071,69803437542390629072884612856988626588695,67423454998350793939906236662639932118083,65042973953227893869188724786025615856743,
    62321878153055451346258055429115482510463,59600283831527428129663138009688556672139,56537908621722885755940596794344443843719,53475034870280343414676748256972637836403,47881973720977936077654507359048791,42568712720006384000219319339,
    39318798802253712824302242803,35914104591430630520177593263,32199830905006422331457866587,28021273017000027980707465979,2673032708440979145068853619959380012378853884727943,2381142469263883631033437729442826643650783859806719,
    4051661403860386844309821127485277458181984583,25022522879482882583416035365,22085135194192287248138787557,19301885550884543831491271909,16518333694532612032093216421,14043662385056189738495729637,
    11568386621875318316264546533,9402293646248232093982351717,7235596216916696743066493285,5378081584362318627880689957,3674705002996149520987840613,2280511209201780561235599205,
    1504683009015769821448953317,1347220402420103452874267685,81738629815159904472507555142092179587,13795118116865393733385105611606359,50458238628471816755851299279,48137403147936310347971004963,
    45661730705930345476546726495,42721755172877388864350653067,39472200154997682530891041439,35913027891804982242363345567,31734791124739689227018603143,26937470964336997356359846491,
    21056783209015846368397396499,12699894143507993055352228255,16528965568731,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,9372044,411714637475404732343614325491887,
    172250690350488702983531566804446595299,172624477413661892424230917236801751243,1208937980903474391942633965627,2982897115315809545471107493,4841318423860209409455727525,7626381437612758644210902181,
    11955847259547847199754527781,2924517,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    16878413948176306948262692995,25080598389178219433914403251,31116142041558254446527777363,36223117253882677488670804679,40710990183402643747323317027,44734578902118176057528355687,
    48448588136006959196225637279,51698294278848750044395277251,54947924854598938242046364631,57733271228768065627683523547,60363780632246740762599689171,62839509751878376256474287035,
    65160439670529175770085788563,67171809021490400151064546147,69028398070160092067282979623,70730206825760498755267758819,72277216398826813536766134931,73514684284447238527331764791,
    74597371867775005153230227923,269049009445483861099833108747880799,331519172617881357714846796830001367,2780402037702098426289191781,3864204090380891648997030949,5721114241542687378769804389,
    8196692227009132520677833829,5780958103700421755871375948837,1098582345857118295516155480260271870203075635253419,1262156951632740434724621250520460371192152722477383,22995248593648292036994956324303365509954021136951742915,84410088023936954007425271081603022264299428403,
    79142757850531276496836571945609611186843,77616306096995924155330892467700814385915] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase66 : Segment quarter 66 0 512 148250 :=
  certificate 66 512 148250 [
    75580593867545871743366482209669168665431,73712031957163424900215582486185897104291,71672996495464420590146565827067937362919,69463321349231775959514452307271739544607,67083338805191940826536075549904372175947,64532716556326161920435205945626886968427,
    61981595806397115445816632802677825541247,59089860281116309873523497589686348027019,56197626234489817455294401177112362456195,53134586329547801999545862640087011497075,46442807950130570940399314506835,42259189903581932314459900967,
    39009275985828135238635981803,35449820380628448921568086951,31735565583669046311522372435,20896851415867498204950165780105967,2614686733549280388834154359066939324617283907949179,2334488462866622095408913257496886027200319342186991,
    3962632642331570055795033795670779002217959727,24404459517365456270154684709,21621814336985534018995674021,18838564702883148240693452197,16209453119986985318364110629,13580039305599890489330491493,
    11259506047311677202952216869,8938368344542386824795021733,6926413420121524008241553829,5068898787549132044302082405,3365522206200977335918715045,2125768695085749839845777253,
    1504682999792397235912072677,689774816861584316809552878629,71104821060687782294064971710018603191,26864400590395297100405318502767,50458295287649616854728051167,47982717302202311462755568175,
    45352283465819742578388044395,42412289034076356001026574991,39162715135954090225773742755,35448800358626219466054961823,31270544702094994422373517959,26473205643000747236398303831,
    20437756484078493748840958475,11616602106458889352107526547,1673403,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,83218890846,273186586337925335402759505145530551,
    182905275899541343060456558016441534691,172624454597189026584644036020556646587,2361206993952098421762957029,3292079912110981180784386469,5304941503316508108865119077,8399187304640857492908352549,
    13500552290015960786754478821,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    17806963498764862639690057911,25699625123340070540055480771,31735168766495607066084248159,36687382575218927608766565071,41175255504738893867284859691,45044082819853324227785001839,
    48758073164275049438238772127,52162521812027512820770802627,55257409882867028483992390615,58042737367569098491074743259,60673246771047773625990876107,63148956991990105054606920627,
    65315125525486546692223142799,67326513756690330514927979355,69183102805358897080995351327,70884892671493371740576352983,72277140850181956609224608387,73514608726579009013112539687,
    74597277429663090847133895103,148386901591797799396278369595866368331,331519172617877520792079156022397115,2780402037702098976045005669,4018946604496922371460561893,6030599269810777620715830373,
    8506177255259208363040636005,3155416790350546192034331140242144229,1121943625305203261811261470505930050701164306010303,1285518231078101812856363948293358654074439585599831,44820155198560634025154354219416829534644550931255763,82258012499860243374081283051598491420564031,
    78973115188396677396643963137788471775911,77446663414578915450306021052265092485891] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase67 : Segment quarter 67 0 512 148283 :=
  certificate 67 512 148283 [
    75410785031629380253631532522034925376355,73372081937786464177568353874049605374895,71332880322587977081608667322015712941039,69123371329854815236867223132116774917155,66743222612023184192851631957919539139663,64192600363167308807064468372139023602799,
    61471338409485470304161105358626871383171,58749577914175564369430403976351486317707,55687036530589129604984930823358058665091,52623996605364694872997572761684727633007,45967400261083404302013255062607,41794924582245682194498358303,
    38545010664491885118607363047,34985555059291072901632592799,31271281372865738812938914631,10531529077299997519635933374725016881891,2544671581522020360471766002439557398047541391725167,2276119607407631367712510039446877429386566204199391,
    3895861071184927038395877876308401237606699287,23941138669382075078940088805,21003750984091480292344912997,18374941623444862840281882149,15745830040530686069198872549,13116113994688687582871576805,
    10795580745623846883103924645,8629487769996760659747988005,6617230623326351823172395493,4759413759299056201939280293,3210779682843560178090893541,1971026180951704718872764325,
    1349940494881724701549649445,689775137982505151945427409957,60471014841514442720298128299902879971,26864439276023830611719871154567,50303609441917869769393408495,47828012567003506998799010363,
    45197578730619812214524643955,42257565409410494158515210903,38853248997151932012164418215,35139315330358129224176044707,30961040775136474765017909895,26008940321665623016276494931,
    19663987254231595044651862527,10223787280655451173313677703,1280143,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,144758492039970982,161180718516165777987053157380282566843,
    182926037482312238302223351602372921563,337157685294821685268010534576703659,2515647276631239335686446821,3601262699682780779242889573,5768564582790821757613581093,9171388708741134627435226021,
    795436222132210704805,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,6046424,
    18735513040128919294709860579,26318670737744481087922604503,32199452977298915114423552619,37151629016312618836824984283,41484759431697414074463390511,45508310362256584940922178419,
    49067577082010197608495451043,52472006840295603062716861379,55412133516758514712928062423,58352203497147885217518029783,60982712909847680039719439303,63303661727190035968226167727,
    65624572765597150140204747655,67635942107333876034598964051,69337788651091770066303978259,71039578517226244725884947147,72431826695914829044710279799,73669275682844824619866327579,
    391587204291841616495623735727,148386886379993013033569370013340682551,647498384019358892000651754391707,2935144551836143547262172005,4328129392086736369502288869,6185039561695277271422532645,
    8815360061277752586038279205,3238413202778685160723295714368486309,1156996895551188923693378013112842758087346807312595,1297187475126793028044685922740228825511034802606435,45801274195449227770195833782001791130589267489595660767,82084128272650943523940931481658394127833679,
    78633165189302135950236130511121250194099,77106713415484364332491631508564439700239] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase68 : Segment quarter 68 0 512 148312 :=
  certificate 68 512 148312 [
    75070835012262332722705144432081177744235,73031965764910030340437012286030778635191,70992930303211016357780846526212056486903,68783255136695962123496486121647584449579,66403106418864331079481470845183979197523,63852318016499069387489353761269665076339,
    61131056042544734472655160283042852213895,58239154363764436440704191479350772110475,55346754143356061304338734643176023856259,52113406881171684226135576301835520611435,45492011914849350934744071050315,41330678150376489452957404187,
    38080745343155635548401634271,34521289737954822781536832403,30806997162063557214329441087,5343496634272965208968662248235098204805270231,2498017619728971480846390931807110876484654775505503,2229442765044565604423832872331826872734500704391627,
    7260956401169422900686864324882512122107,23477817812175321300041128613,20540127904635180494497602789,17911318543988563592190385893,15282206961074386820033634405,12807233429366433454679351653,
    10486700171078220167227335205,8320304973201587924923048549,6308047826531179638103269989,4450230962503884016870154725,2901596895271760029876576485,1816585898272562706511323045,
    1349940485658352114939026981,353164986703911987737919865773093,49816434363069040735597521020447312135,52314959894185285935327709595,50148923605408368820939622911,47673326721269508113583573575,
    45042873986196509813806467707,41948118160075392773771954843,38698506473795640204554734251,34829830302090038982230018723,30496794352490654610154687107,25389932495418700911708408395,
    19044941639828310946514569719,8830953556161584128866060663,591955,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,126867243128160470,171856078324492898916991348741758568643,
    182946799063845193209701256397088114903,337198250114025446833996036327229595,2670389781523897471539355365,3910143265023049307018305893,6231885430792217349485109925,10098332626975456332105556709,
    46859790098469,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,11551992,
    19664062572268478012967946503,26937697471906332194063649255,32663718307858537821129935479,37615894337648868956853635811,41949024743810291607881452343,45817814279990607211272014711,
    49377062119501659887296252839,52781491868563693304662887367,55721618545025479054967245783,58506927131038245546613967827,61137417645048736853312637891,63613127865989942381954698151,
    65779277500795954604161305471,67790646851757178435317140299,69492474496825768951519415051,71194245473493186232612686527,72586493642957272614676400747,73669200124976595655402949131,
    708654502406474353061210818975,148386866098821347355293386542429653283,1264645281287810335946019489911,3089887056746816080550820709,4482871906220781489401560037,6494524589963366963612744741,
    9279285363001612253735091237,1763195686506306585425134093503496399649701,1180358174999273889988484003509616377771703601041635,1308856741473507182830799141700576264689407731470707,45611302640687410411284966998736074490851889873195047403,81736189614771734756852867818006098045082203,
    78463522506895030766706134321552052458175,76766929549616789916049356394493227111195] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase69 : Segment quarter 69 0 512 148314 :=
  certificate 69 512 148314 [
    74730885013167781603709586243960856777591,72692015745533069617789783673894486905791,70652814110052172916997834514245978395643,68443138943537109011306916629629435843631,65892849042245008734379622428801254626391,63342060619597337437555243300153558439031,
    60620632492133616216515520426059282879623,57898871996823690936610521405263606977675,54836164419172954178971036948441071162499,51772958340439142811004690685018647303275,43961546453725876530737155143,40866412829040239332995861523,
    37616480021819385428372982743,34057005527152641182927326091,30342712951260249715745950515,2731516033665907830094209089803109856531604731499211,2439648786573446883986666308553115501515800663003731,2182743064417671347246435940590261524986948105310651,
    7091064437831813215745145831431367168219,22859754459281267573390400357,20076807056651799301135523237,17447997695987168000318824293,14818583881618087570868396261,12343610349892119807004631525,
    10022774869372375448869528165,7856379671495743205491532453,5998865029736007453034144421,4141048165708711831801029093,2746854371914342323366682917,1661843384156531984047792101,
    1349940485658352114938994213,180820517758244359489494640379583525,7270769114803927322481482733563627811,52160274057676911436670798255,49994237759675495835698137615,47518621986070703649694124627,
    44888150361530647971362212483,41793394535408405031353748131,38389021445527549962675849903,34520326375131519324874410659,30032547920621461868680841855,24925667174082450241923942983,
    18271172409980285792662817263,7128615923157067400746404199,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,1113948140724591444035,182531438131582079807643878318965409987,
    193601382077594214683235913480562100431,658590332254023712104800983632003,2824830064203038384389103333,4219326061818221492087398693,6849948783686271077209580133,11179716827870905101945741797,
    2727397,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,15222392,
    20437850710031432168459831587,27556724196843684813687261687,33282726134106586375427852931,38080159658985119076882287339,42413271175679484349355297599,46282060711859799402990013307,
    49841289652681548563578653607,53090976906055155583463689159,56031084674603139881570798547,58816374380373346381668518863,61446883783849769716636715967,63767832601189873295573945247,
    65933982245219257004879514487,67945332697490051970381548351,69647160342558641936828009215,71194188814314260233896233651,72586418094312415687067798107,73823867081242410712400890363,
    443960693050669190615596119558539,148386845816411741932735531312919791883,1264645281287810335946019489859,3244327339425957544230157157,4792054703015953125788580837,6958449891669211684118002725,
    9588770400475060134026443749,1828487614909798224194375935116163051289445,1215411445245259551868065244764956898903046835671287,1320503149559113773433028398656062052201585910911363,91034972403297735634337115362998067444106971704620098043,81562475528756046483058052529819582613002855,
    78123738661299952762195265570066603545291,76597286887482190815856747023722167800611] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase70 : Segment quarter 70 0 512 148332 :=
  certificate 70 512 148332 [
    74391101147290293995547047068459403547519,72352065726156108895142555061758195176391,70312864090675212194350605902109686666243,67932881566917796337611625693230062343223,65552732849086155621008884855313391260767,63001778272939011209700969211535429899387,
    60280350145475280316074097236671706043531,57388282272630689962335674046183915394187,54495715898722832038898378672604846789759,51262368616256035685636992427333741155431,43652023646524796881899621439,40402147507703989762723056655,
    37152214700483135308344331215,33592740205815265162991864707,21221689203615916249305431015000875,2661500881638646475099973067891438727793858345505471,2392994824780398004361291238071784707369575434261059,2147758190549040151306774461357502254200397370102183,
    13282218499936336880920943320961207,22396433611297885831346215973,19613183967972128016189218405,16984374616530868751153586213,14354960802161788321703190885,12034729775346493091128042085,
    9713894294826748732992971493,7547196865477198984641340197,5689682232940835267965018853,3986607873824212180020552229,2592414089253215258196795685,1661843374933159398510911461,
    1349940485658351565183180325,160051374889946469590130827909684261,7250012598921614056223659976555710783,52160349606321768364279400895,49839551913942623400145357339,47363917250870773285830724191,
    44578703121418918623473765003,41483928396607372167962528423,38079536426482831757584599731,34210841346863429082928384675,29723043993662942211392342655,24306659347835527587600009795,
    17497384290666329160163133923,4652509087975770278159550803,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,623017519028549796466180191,193186026215935920636175859213072844999,
    193601369401090629071989788426365683911,1286309242692863434749046605927,2979270346864165449558924965,4682949132051148155715756261,7622754650714369376151216613,12724421867562390726874210533,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,151886355636748,
    21366400242170990336827820351,28175750921781037983066688007,33747010354133266460621933199,38544424980321369196910938867,42722775102638004556466752323,46591564629594947573246692223,
    50150793570415570833861348267,53400461934323245825409715143,56340550813405298095113046995,59125840509951007208204962767,61601588519049700080567258043,63922537345614301596198964123,
    66088686980419187368675806063,68100037432689982334244948791,69801846188291514922136603379,71348855770581201740556864167,72741085050579357193795504719,73823772633907124369449814507,
    248077037522116850663836336991996283,148386817928098534550649571898201131255,2470010324238626599249345125,3399069853560002115447323493,4946797217149998796517407653,7267934919937301924990286821,
    10052695702180904853457959845,1939230209822707781746068984280437674433772325,1238772724690622259227803727454023521727949483675911,5748183028976380771026316623204464364004568137432830351,88719201131348067720714506296038542016635002531846663,81214536870866696511167573311605706703706739,
    77954095999175257182316939804375937651415,76257336868105230093210095435288132948783] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase71 : Segment quarter 71 0 512 148369 :=
  certificate 71 512 148369 [
    74051151127913333274080410639990476542859,72012115686496738568843656025674652160975,69972914051015832195464558328206615221259,67592931547540825942377247980324255208507,65212450502417925872840327724496103281763,62491520876027366069226033388201887044731,
    59769926595074065581429907940338405086347,57047999905689944458242003972096750261387,53985126174529821393216974396423004525695,49529682750003798592809986225830597731,43187777214654478790207671355,39937901085058169058103987207,
    36687949379146885188315679687,33128455995013083564315249531,10701837631362996607524714593056662752031,2603177765013501127551740140218257918370365900001971,2346318004723521957479043449278504117741267985338931,2101081303581761732021483812947727680891680326128023,
    12958175295947960406959515564675215,21933112754091132601129360613,19149560888533843165533462245,16520751537092583900497830053,13891337731928861659148542437,11570804473658662771279749797,
    9249968993120904014635164453,7238014068700041198081696613,5380499436145663082895893285,3677122854779493976003043941,2282929060985125017324544357,1507100860799114277537898469,
    1349940485658351565183147557,81925552502088918931889968134902794371,14160201511491788556612756070156635,52005682650055953307281459667,49684866068209750414836763179,47209212515670842922034432615,
    44423979496753056780962400915,41329185882474452947030575791,37770070287681799443949193907,33746594924218734278283299491,29258797571017121506773273211,23842394017275905430716582459,
    16723596162127874590901799387,480244483759857895743,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,344,700691012144226525197418607,203861383487723900775077565429427816651,
    193622120841418781858484294524406220987,1365382662702217099808228198459,3288453134435965048017428133,5146572211525461254708371621,8395258286287564566481248549,739951871415881211813,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,173879006208732,
    22140188379933943942563858779,28794777646719516502530034199,34211275675469517130473540251,39008671412191687838358735615,43187021525284951161059773259,46901049657864163715166669699,
    50460278598683661075874483119,53709928073125404588774886343,56650016952206330958504266703,59280564143840241637326916555,61911035768384801465377622963,64231984585724904494424787859,
    66243372826153186803714165607,68254723278422855319553575723,69956532034024387907512306407,71503541607090702689010649751,72741009492711127679576312383,73978439590172939426447755739,
    268886760069738222066960823741286759,289818537225162372483578065602136283,2624752829149299133611735653,3553812367676032837910854437,5256282245418088487633877925,7577117716732474110059412453,
    10516621003904764521154771877,1015699638668318342096565487595722846178020542539,1262133981837960697761755490198749506153891084636439,5736209950933315497310800682981815595310894274149192095,88343412879726595586961574808000137271064534024002067,81040822784851008237372758023419230261910143,
    77614145979798306132256860293009161360099,75917386869020592167115968827117847515963] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase72 : Segment quarter 72 0 512 148438 :=
  certificate 72 512 148438 [
    73711201108536372551433182027854218400659,71672165667119777846196427413538360431575,69632797878139398358333216177237835027475,67252815354372069309873395446106913576003,64702193125798603527738479308044625679463,62151238529369039840191167678797661279359,
    59429644228123426228428512304104117507211,56537576355278826202102939449828172108939,53474702603846187381152797493971975148667,49197355438927732441186000889470981215,42723511893319354570152971319,39473635763721918938075335683,
    36223684067034007105141803967,32664171784209776065798900595,5455044597061597244452550283452144770758380307,2556500967257368952568268446646721189817732856124071,2299641206964668850189515992961957765552242376151591,2054381558347932557313421233281421590104574059155843,
    12715261735200449448417030406967375,21469489674634833353037831589,18686240040532447574735642533,16057128457636284651332591909,13582154925928331287052018277,11107181394184349123605029669,
    8940786196325731279810225061,6928831271904868463256757157,5071316639332476499317285733,3367940057984321790933918373,2128186546869094294860980645,1507100851575741690927276069,
    691167499405924484816553926245,71291746282917997209906469171212339383,27577463766931533934916569057651,51850996813546452358894750179,49530180222476877429528201783,47054507780472038458077874803,
    44114532247419081845881801371,41019719743673420083639356083,37460585259413709202003167927,33437091006483586657849576099,28794532249681997836474419831,23223367301563051297744685619,
    15795065528679872837429103055,360328257983254038827,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,632,739603311958612784743694463,203882147605795996473447558706177951947,
    193622100560247116475212101113474893999,2666763013072253374553463717,3442893417097092113187249765,5610195290981759954117763109,9167459699611213737862930597,43552665116197,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,1606192551998120202422,
    22913976508473525511377979763,29413804371656869122153613863,34830283510939811821719358115,39472936724303440021625768711,43496525452243470818415414095,47365296089733356456640514951,
    50769763636176249254582127535,54019413101392368930814069703,56959501980473295300543417295,59590030282641273950962322375,62065759393050663307821878191,64386689320924835408111111051,
    66552820066262663802033146715,68409409124155728304929278755,70111217879757260343065086683,71503466058445845761469155979,72895676448976943286330100271,73978345142838778983403522507,
    137670005945136705228217303190297659731,310587724659297846074932444471150783,2624752829149299133611735653,3708554881810077958883867429,5565465042213260673776712613,7886300513545660694711729061,
    10825803809923308743078673253,1049931369673644952036642233154002731013342840943,1297164416120864393513770884994907909742729730330919,5724237124130448352497621739077657607269965336796697007,88161821836571439431687690504931194110437961494075939,78801478501736521285400924919825772712587,
    77274362134213141320647423121473680806635,75577603003143104558952853753814044250947] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase73 : Segment quarter 73 0 512 148428 :=
  certificate 73 512 148428 [
    73371251089159421500192510332820043797403,71332215647742817123549198801402068702175,69122540501520076014411959944522475181079,66912699161213216196503234333440073143367,64362076932639750414367741734556762313835,61810956162428294337278089788446580380803,
    58919220677722211492603731387053405279375,56026986631095719075554650134444527588491,53134254063113655637429045254872049915003,47557494752387725672275845943039067,42259265461449035928772283443,39009370442385668818046684155,
    35759418745697756985113152439,32199906462873525945770249063,2790022127943518767300078497351253134779305261601547,2498154992368395108535166706411823587176707719172763,2252941550944709507949170962108156162656701224849943,2019373781605817020244467317656527396879812277703023,
    23789116229262905483665333285,21006168826651452160749493861,18222616961094162724079886373,15593505378179985403241095589,13118531846454017639377298149,10797998597407190787289539493,
    8631603390325201457469514725,6619648475109696278187598821,4761831611082400656954483621,3213197534626904634179838693,1973746264189952832255386021,1352660578137987212368011301,
    691167820526845319952428457573,60657937528443457179680822767690205411,27577502452560643906983408355719,51696310967814705273560140275,49375475487278072965638752835,46899803045272108094214474363,
    43959808622752093553774889635,40710253604872387770003983031,37151081341679687481476287159,32972863464081451844619274911,28330285817811679195026623091,22604359466092756606498867759,
    14866516005764814255157381571,175843923799283566867,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,824,778515621000865883605221515,214536733154848636550228434730097035463,
    378209284777060083455620736497961123,2666763013072253374553463717,3752076213892263748500528741,6228258643893828080351715301,10248843900506662507703082917,2563045,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,1753782278182818025790,
    23533022132101308645922834823,30032831096594221741710117427,35294548832276061941748042415,39782440651263086128644098827,43960771884112663559889226583,47674800007467378177234504587,
    51079248664444339496528186287,54174136735283855159816850375,57114225614363655629572246475,59899477522753003298850802627,62375206642384638792725400491,64541394065348137808829287299,
    66707505911996662687315692371,68564094969889727190144715543,70265884836024201849792826063,71658151904178718746710641279,72895600891108713772110875171,232511946985710875581753362871,
    137669988199268658153186975709911861567,606616649725257243400592505882783,2779193111828440597291039333,4017737669399891956925561637,5874950070481350365966924645,8195785541795736537074531237,
    5780338812559786173550548548389,1110183015092543291300796632092787100121496128360587,1320525673265480573112354830546917075964148460818743,11400978116547935002662813616054190295627608758397243835,87982605733576935141745311646519972831701703499455023,78631835819329406429284356653258103034519,
    77104553318579059433383552800019197399799,75237653004048563112545020564196835693391] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase74 : Segment quarter 74 0 512 148451 :=
  certificate 74 512 148451 [
    73031301069782460777545281720683752068003,70992099474866383285237265592665830626279,68782590482143115290584139148650099250207,66402441784593893851400810019186279093323,64021960719188584177031627155674758091887,61300698785799068470681366146059859104899,
    58578938290489152864544107846819795866767,55686704264145070051146697018158203016331,52623664359203054595398734941953874957431,47070697095515461580616653635720279,41795000140113911708650474543,38699847625960091232447532023,
    35295134534895575386503646127,21627497863949994710408327515310943,2720006998219724867175685004900603282629195087450879,2451478216913008129486169725108296169102042989990543,2206264730885111202129020364406712117365963370140167,1972673880255882422671650543275570870604880327676247,
    23325493149824620634083319013,20387803242284479827466051365,17758993881637863474914648293,15129882298723686703831671333,12809651271908390923500708709,10489118022843550223733056485,
    8322722824984932379938251877,6310465678314524093118473253,4452648814287228471885358053,2904014747055104484891779813,1819003750073921560036008357,1352660568914614626831130661,
    353878040166623377124602044243557,39369533083718728211749759005991880967,53707642521391692024151935387,51696386516458436850950605315,49220789641544074080423316047,46590355805161505195988683399,
    43650342483951061240139516587,40400768585828795464886684347,36841596313411597239530293943,32663359546346304224185518751,27866020496476554974971955823,21985332750378776023864281639,
    13937966482848629223290145207,25325931333883,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,7799036,428528035671847537699932324151447,214557494736381591752709848041095743683,
    378209284777056836828663557475256463,2821203295751394288476953509,4215699284143204260882554405,6846322006011253844930928485,11793548930974776095776775845,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,1882923007394212090270,
    24306810260639763765007157659,30497115316620901826904197699,35758814153613438511506459319,40246705972599336248672750355,44270275801847811730213014363,47984285035736594868910328719,
    51388733692712429738474212275,54483621754328573364840991687,57423691753165814392870308811,60054201156643363627879599039,62529911377585695056495643555,64850822415992809778230070143,
    66862210656419965087966759755,68718780815622600175453309711,70265828176845276400765078211,71812818860444533803775724147,73050267847374529378931771923,628807407614607949191128615335,
    148303794418439580170462776619120478507,1184798144003866425560799561851,2933935616739113131653429861,4172480192757309113679608613,6184132858053150514181241701,8659710843501581257579789157,
    6018023507905133163369207823077,1133544294540628257598438233175027288219475577245859,1343886952713564207580781305408831503090981424697671,11377266782500129101568270431373770467660185402124177867,87621432676734744311166337003771507500707242242316859,78292051973734338097360059978771126096547,
    76764769452701581497808162725287259575043,75068010321631544736113592794608916534103] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase75 : Segment quarter 75 0 512 148497 :=
  certificate 75 512 148497 [
    72691351050405500054898053671497413759919,70652149455489422562590036980529538896879,68442474288974358658080287177451430548519,66062325591435040738030648906450719151187,63511537189069779046039108283288674899059,60960416418858322967768864716461081629831,
    58068514740078034608405043887569890612367,55176114539961962924598984163526861919371,52113074635019947468850445063551591093367,45492069943292151201664402297939,41330753708243593067269786663,38235582304623841112418880495,
    34830869213558199366501043111,10914598242272191251401032048232702544723,2661661023330749696510736218351731268415465703215859,2404801419156877283730693507118442814292524564517503,2159565052561684399824000953841319535758809491542519,3695807694621207182459611403463113007549911363,
    22707429796930566907432557989,19924180162846194977884037029,17295370802181564226823151973,14821001733401432025883599525,12345725970220560603652416421,10025192721155719353055175781,
    7858797523279087660506735781,6001282881519351908049347685,4143466017492056286816232421,2749272223715701726647182117,1664261235939876439062995429,1352660568914614626831097957,
    181185601131152590855475915756166757,7457691801732942077011800905727068451,53707718079259921538371160495,51541700670725563865709120019,49066084906345269616466758235,46435632180494517453637585551,
    43495637748751130876276083375,40091302447026636701521545919,36532111285143506997651376827,32199113123700483519566482079,27401755175140304855010413163,21366306025442549854037608991,
    12854674445799525520045476267,17078788524255,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,8585580,448929282685942344470696762785947,214578253783851286243014330117303683263,
    738690009334980122647122001545339,2975643569189149316791999397,4524579849483472787584228837,7618825641584449036334702309,693690893286162308517,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,16878395058710375469681838211,
    25080579499712287955333548463,31116123152091197067972971087,36223079474949688631535143619,40710952404468528990213704475,44734522233717003921931045727,48293770073228057147711130515,
    51698218720980520530243161011,54793087893129606228299320263,57733157882743475219406752711,60363667295443270041608162231,62839358626919670541332056991,65005527151192740142093470583,
    67016896502152838623098276675,68873466661355473160829012739,70420514022578149386073639607,71812743302576304839312345699,73050192289506299864712546819,403078980531353425157941241907607,
    148303771600728773996442328404927203603,1184798144003866426110555375683,3088678130873158252626442853,4481965211784012920261376805,6493617886321240756127267685,8968893649538140427769019173,
    6324548560621969675260750586673893,1168597587087360447239173702082416021105187860058295,1367248209858181716409896646562179565037146415010135,11353555448455109432831577722247940540004082900295225815,85340696047149109306135836418395191903562428783175,77952268128149173285750623370185632518831,
    76424819453607030379993196157815630435087,74728060302254584014646955803258789172067] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase76 : Segment quarter 76 0 512 148483 :=
  certificate 76 512 148483 [
    72351401031028539332250825059361122063287,70312199415830042564884581027343878755319,68102524249314988330600795957631803298859,65722209398266293775752761668549330310231,63171420995910925932668370709800811533431,60449992868447204711629224296458872984715,
    57728232373137289104311373813482725479567,54665524836051371553975230204623411713159,51602484910826936821987872142950080648307,45016681597058097834395218285647,40866488386908468847147977763,37771316983288716892297071591,
    34366603892221949246472391583,5566635988382117798184235603123361778963876683,2615007083841169603581883192715460363902901268026087,2358124621400746435381604161061337244381149698134643,2124580245600734646577475619868594385884208024359399,3629036122145356453232568312550538243016823083,
    22244108948947185165388406309,19460859314844799386012475493,16831747731948637014512689637,14357076422490229119424684837,11882102890764261354487178277,9716009915137175132205016229,
    7549614717260543438582801637,5692100084724179722980222117,3989025725607556635035755557,2594831941036559713211999013,1664261226716503853526114789,1352660568914614077075284069,
    160375893443647397615264208783695461,7436935285850628515606354444343036223,53553051122994105931617372611,51387014834216062917255334431,48911380171145339252670466659,46280927436071215052919409303,
    43186171609950098012884896439,39936559923670345443667675843,36067883751964744221342960315,31889609196741963862210874011,26937489853805180634888604263,20747279300505197234481170967,
    11771363519283364438313077147,1706171,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,74628563022,449008506012767165407556159717539,214599010294781839942282327048440924343,
    1442753924482383052052762740831,3284826356760948365494655909,4988505160394675145361038757,8391329286363001865010060837,40245540101157,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,17806963498764862639690057911,
    25699625123340070540055480771,31735149877028549687529441883,36687344796285938751563795147,41175217725804779110175214371,45044026151452152092187691875,48758016495873877302574353299,
    52007703749248610772189186995,55102572921397696470245346243,57887881516633834998746876867,60518372030644326855201360819,62994082251585532383843421079,65160231895614916642904836975,
    67171601237352768986961677111,69028152507088346146137606903,70575180969621718855946603179,71967410258843246346040052311,73204840356306183992818371059,443643751395800298611814676892035,
    148303743712415566614212253802115942651,2314058884212909251842472357,3243420644989188425334127205,4791148008597198955157879525,6802800683116412941196393253,9432818951243985147200535333,
    3362703808800862498385201589513124517,1203650857333347438349286029605201632298430608183499,1390609467005520154943848099670484852725826919403879,22611657439005364304852009049547696844481556092342637027,87068072511460776264779425510028725415139475888052823,77782459312515091399667344669448560415419,
    76085035587739455963550921043813137322775,74388110282887536483720567713305041507179] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase77 : Segment quarter 77 0 512 148555 :=
  certificate 77 512 148555 [
    72011451011651578609603596447224830333887,69972083242953608727753238876375098561535,67762408076438544820881729371109864150067,65211952021646971430650913252097886295131,62660997445499817347935864230602976859259,60109876675288351597078471000055948285067,
    57217808822726170848172309854232820225171,54325242448818303253329034587391330325639,51091895186633926175125875683100873626735,43497356690257855924927728715,40402223065572218727186435099,37307051661952466772268420063,
    33902319681419767647862885271,2848505319353088552016859397806640693142059186066239,2556638295289857662721307970925779951598684795245275,2311447823647337845965347330996491745605743771980391,2077880567274585585337088701595494807382415594459607,3539963805800185348302713257211342400975638803,
    21780485869490885916223168229,18997236235388500137920979173,16368124652492337765347451493,13893453343015915470676222885,11573222325423992278029624485,9252386844886233520311330085,
    7240431920465371253513676133,5382917287910993139401614565,3679540706562838431018247269,2440089417697156954967434085,1509820944037362389846778405,1352660568914614077075251301,
    82112475189017933391272662602690087043,14525289857878340377246352409053531,53398384175951662911541316051,51232310099018384353272728111,48756675435946534788713908847,45971480195960611604937804447,
    43031447985283110270466689723,39627074895402255201788758727,35758379834229596600842128059,31425362764872771670559951515,26318482027558257980564671075,19973510070657172080629418507,
    10533291189167226757026843019,1280147,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,78924054678,469330524864343096155257309020327,214619766805712393641694439167637276847,
    1442753924482383052052762773559,3439266639422075429590735717,5606568513306743271594958117,9472713478053092446749105509,2365925,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,6046424,18735513040127793394803017955,
    26318651848277423709434907091,32199415198365926257287891559,37151610117622189421348260567,41484721643539927280499002155,45508272583321344283905723239,49067501524141968094276225943,
    52317188777516701014135212983,55412039060198729333636565955,58197328765968936383557241791,60827838169445359718525438895,63148786996008835334317443983,65314936630814847006768237415,
    67326287083085641972270304047,69028095847910546597083810539,70729866815353465941348354719,72122096095351620844764105287,73204764798436828578692336099,247914758440645969179118109159426415,
    289696841519929311621401233887119587,2468801389123581786204862885,3398163159123233546307140197,4945890522731244624812964581,7111983479929599525848709925,9742303979494060990637079269,
    3570932160154236674464614209471704595045,1227012136781431075416396235086102636441270465532127,1413947888187053039184335421980876632687910238720375,22564094466752568763286448823210399155435042887345345011,84793525093595382498390970669710084464304749386339,77442675466920023067743047994961617031879,
    75745085588644904845735954476341541770019,74048326437292458479209122501067255616375] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase78 : Segment quarter 78 0 512 148589 :=
  certificate 78 512 148589 [
    71671500992274617886956367835088538604487,69632133203294238400273748219574144242695,67252150699819222476960472575375797851191,64871835828488118317280175678610022929503,62320881252340954563159146200833985713275,59599453124877233342119422763721070777487,
    56877526455785415671491491242394846172307,53814652724625302279053610204540628833415,50751446645901384759994990066215280841835,43033091368921605804899077191,39937976633703025985645480983,36842786340616216652239768539,
    22033306369522669570408174731922319,2778490189629294654491149945308870935405242127848247,2509984333496810112323928994845331882639772943749839,2276463016689110349060576376513400509711697451127383,2042872879746339878139703905515690999588778984411591,6624588460261860971333435106637123784951,
    21317165012284132687080021925,18533613155950215287265223077,16059244077946711050544603941,13584572777693661342483997733,11109297014512789920252814629,8943204048109075734825428325,
    6931249123670198519762478501,5073734491115820954332488997,3525100414678338780311512229,2130604398652438749876183973,1509820934832004201745637925,692560181950282667220990713957,
    71478668969844593817649934380650219703,28290517272061213852360062224755,53398440835130588360569063911,51077624253284386017813105211,48601970700746604424917617275,45816756571294749762493549223,
    42721962957016145928494615231,39317589876357536996697541319,35448894796738134322041326267,30961097452761019487360060055,25854216706222007860536052315,19354464456253887982492092931,
    8985714959762686628461021563,624723,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,83219284158,246105895524347426018285789786903365803,214619746523305206365923999953868802211,
    2972319032210423276683008101,3748449436217247065977756517,6224631866218811398902619365,11017418508521206034822765733,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,11551992,19664062572268478012900837639,
    26937678582439274265820137959,32663699418391480442575129203,37615875438958439541376944863,41948968075409119472217033519,45817757611590560975581514607,49376986552411184236196203419,
    52626654916318859777500416951,55721505199000888097001737155,58506794895545471310186810299,60982542904645290082455980971,63458234236119438232543234955,65469622476548846441739488095,
    67480972928818514957646007079,69182781693643419582392404707,70729791266709734363957889683,72122020546706763917155502647,73359412865236712706865236435,126953110298475611060156236784745695579,
    289696841519925474698633593062738119,2468801389123581785131121061,3552603441802375008912702053,5255073319526416261200018149,7421468508179675368211512037,10051486785512605212560980645,
    1893609194407533889573469668611029526051365,1262065407027418066523973261408431788831519807213811,1437309167635136676248910016776310780186768469168515,22516578262552165091013791739004474145615815321668915711,84428684967460087940938834600783638705519475235439,77102725447552975537997827986546303603411,
    75575442906227896140711660084608043160367,73708376417915497756561894451880917308287] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase79 : Segment quarter 79 0 512 148579 :=
  certificate 79 512 148579 [
    71331550972897657164309139222952246875087,69292183183917268006219962690404454831115,66912034506650475514682585900424396018751,64531719635319352012189174606641872344163,61980598885390315210157750001581058823295,59259170757936487838026329150386242655375,
    56366936731592414697216067422562817610895,53304063020724604756156991313104269153411,49031262776760568145292512621485200491,42568844937052413063425231939,39473711312366775865683938319,36378521019279966532211117011,
    11127358772041848796050437599000928652167,2731836250139713232334301134605611399633771652715307,2463307558044146721440830607516661403581282487374531,2229763382967173946415487288972620292180508503020107,2007865214518838042838559593971279040706488773054899,6497148718569981628497626684913285402839,
    20853541932827833437914783845,18224732581404588572462375461,15595620998490411801379365797,13120949698237362093318759589,10800416449172520843795260773,8634021242090531512901494245,
    6622066326875026334693320165,4764249462865745111969686885,3215615386410249088121300133,1976164115973297287270589349,1355078429921331668456956453,692405760566292829822502854757,
    60824091027938332328549395250160617699,28290565629096880741460299172231,53243773878864773303504013815,50922938407551513032504511047,48447265965546674061054216835,45662051826870321461868497583,
    42412496827438485651714017991,39008104848090572654658357963,35139390879004112601514445499,30651593525802499830004451987,25235208879975085206212119127,18580695217182490791718488571,
    7283377326758170450097146219,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,699326709612603,246147426293316938678069022539560601771,419220319440091473594121902042400919,
    2972319032192408877099784293,4212072506468188128115563301,6842392996881333505114446949,647429915156443405157,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,15222392,20437850710031432168459831587,
    27556724196842558913713310199,33282707244639528996873046655,38080121870827632282917898983,42258472002368765579302439735,46127261529324582696175537011,49686490479368577993577859995,
    52936139944586950019446442935,56030971337801920960392956863,58661518529435831639215639483,61291990153980391467266345891,63612938971320494496313510787,65779069716659449339965279059,
    67635658774552513842861443867,69337467530152920530846223063,70884477112441481449292532359,72276668613506647495572589099,73359318417901425814091237827,137586916518884473116861251681952581959,
    565814143598392225620996446537895,2623543903257626906104101285,3707345955936420129885715045,5564558347794506502072269477,7730651304974847553280637669,10515412087236464880257792677,
    1937123051333158540112176645526548834974181,1285403850512419737460982319078578489141865830125827,1460670424779754182481876928511129300380655096041875,43791442071781444706596629989624490582676191187505679,84063844841336341061841284189998040847706038246011,76933082785418366765218070640974355206879,
    75235492907133345022896693517205133529911,73368426398538546706502390838247737955207] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase80 : Segment quarter 80 0 512 148628 :=
  certificate 80 512 148628 [
    70991434800021223327177797634933420102615,68781925807297955332524671190986408465427,66571918313491622401312424787757555553347,64021296105200556552603213214307859698791,61470341508770992865055901585129614742659,58748747207525369581886688730452719899791,
    55856513181181296441077003463312912323727,52793639450031067224959122989102705087619,48532781976114907823838593601750013031,42104579615717288843370531903,39009445991030525745655286795,35914255697942590512275622859,
    5678183781013992017905143296224485841361275771,2673490297551484589427971274659151141422147641447203,2428322773386663096437370740121286097827155081335479,2194755762346607023455246758533568085265234705224251,1961165513891945112293009708543983540667178813002147,12149414159960726552248587010969779,
    20389918853389548588332769509,17761109501948289324370879141,15131997919034112552214160421,12657024387326159186859844901,10336491138261318486018450917,8324838445295358778076554789,
    6312883530079854149624194597,4455066666070572926900561317,3061175103749121474269373669,1821421601857266564807025573,1355078420697959081846333989,354511865466820502173691752505445,
    39556458305948943127590974992208906503,55100344038065155491396749727,53089088042355272355117304327,50768233672352708568615094867,48292561230346743697190816399,45352585697293787084994742963,
    42257773193548125322752297675,38698619819822482962535254735,34675144456358291896962517691,30187347103156679125385382543,24770943549415463049328691791,17806907097868534159218772463,
    4807251602110941299106548059,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,716921043337299,256802014377670779211164586334433790123,419220319440088226967446232339368071,
    3126759305648177754168498277,4521255303263359762355133157,7769639137347186831297387493,37488170932709,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,151886355636748,21366381352705058858246965567,
    28175750921781037433243765255,33746972575199151703579429515,38544387192163882402946550511,42722718425014586283921509179,46591489071727843959001385847,49995975507636668235591027615,
    53245624972853914361485626295,56185694971692281289488894911,58970984668236863952783936439,61446713778646253309710601119,63767643715743797446787500923,65933755562392322325341014859,
    67790344620285386828170038031,69492153375885793516154817227,71039144059485050919165495927,72276593055638418531109210651,548805570317830873336439802287,137586896236477285545942625745168648499,
    1105105749215609815673087248511,2778286408168299440466491749,4016830974963123386711636517,5873741144589678138459323045,8194576615922078709150153381,10979337398165681636544117349,
    2050472896720228745241060618166412500143569317,1320457120758405396744415131217620635229430575108375,1472339668828445397670198902957999183622058533425571,44746936501235599236144600176235951038007681549327735323,81915541029202834632466104316086686735225199239,76593298939823298433294350427170995770091,
    74895709041265770606454418403133954462531,73028476379161585983855162226111446258579] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase81 : Segment quarter 81 0 512 148646 :=
  certificate 81 512 148646 [
    70651484760361853000878898598849877087199,68441809634411608303672489643734991049755,66061660957154709659861670334501059368011,63681179891759293835580805216872745047151,61130059141820343841828540652579340850311,58238323657124154846061907813402007639187,
    55345923456998198987115862685611357279375,52453190909298535481235370750071499297919,46908497230140268555836943534199907,41640333183846970201989844027,38545180669694275625626635267,35449971487140408913666116547,
    2907011324419551915687843463200645172475362905428851,2626836358061904493902969819755171274774357240779543,2381623161970916410193640119016647968043489094570667,2148078942289732305800994754807276126895833329832491,1926157781759486749096475510848158746946717177221519,11906500599213215593143151866548363,
    19926598005388152996461207973,17297788653946893732499317541,14668374848801185889659511973,12348143821985890659084363173,10027308341466145752267220517,7860913143589514059718780517,
    6003700733284681964555069029,4300626374186073275120084453,2751690075481031783152903461,1666679087723220894078198757,1355078420697959081846301285,181510119684853518880609846385991781,
    7644614488659538684755266115164981539,55100419595933385005615974835,52934402196622399369875851795,50613547826619835583306500703,47983113990236140799032134295,45197862063403426756033055419,
    41948288165281161530468960975,38389134791554392720589228751,34365659428090201654949382839,29723081781821554905330715275,24151916833702608916356794951,17033118969330079589957437923,
    489468982796198316359,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,312,2662465766228771258471,256822773423902533662039572981992966315,818789686411214310821761466845299,
    3281199588309304819338319973,4984576151264755355300371109,8696280824126604879747783461,2201573,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,173878737773276,22140188379933943942563858775,
    28794758757252459123975227923,34211237896536527723514923671,39008633624034201044394347255,43186964856883778475639540547,46900992989462991579502250871,50305460535904758477537053599,
    53555091111656073124783688631,56495179990735873594606193595,59280431908348593300739525555,61756161027980228794547014551,63922329561477796332070046579,66088460306815624725992082243,
    67945030466018259813545741063,69646820332152735022882556607,71039068510840193991556860523,72431260011904234137862965771,362118039849532618734179919235487,137586873420004419116059652592161933595,
    1105105753937976299092488276039,2932726690847440904145828197,4171271266865637435927820837,6183226163634396343550540389,8503759412717250894219278949,11288520194960854372442798629,
    1084073875904153912371822992318576773599964874831,1355510391001670128919159951032699249563201997607207,1483986099212076257095679888293199839817114185437615,44556216657646613372387183716611304660366581571868367399,81559251843524140261250270126431821586544171667,76253348920456250903548553958003378918131,
    74555759021888809884987781411783793546059,72688526359784625261207933614043874005915] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase82 : Segment quarter 82 0 512 148693 :=
  certificate 82 512 148693 [
    70311534740984882606825113069680187708391,68101859594752237976192422526113013797919,65721710917495329662156214381315365672015,63170922515130067970164673758222074451055,60619801765201011824139543135358414951559,57898041290173505821653955260065602966675,
    55005641090047540290120760468624270333071,51942601185105524834372798392419942274175,45333671627816955736019157947487,41176067862511845981868035123,38080915348359151405571935231,22439114410830032318656938193226683,
    2848665371834044205085033755011791950718372756231019,2580159582609241105616019861694209757886294301840139,2334946364214786891072546867511540562470511356351135,2113071321666444453130847200375933368160339418944031,1891150049624304795137894290211999795138537150714235,11663428582131231372959757476794447,
    19462974925931853748369711653,16833863343035690826040402917,14359494274255559174856664357,11884218511074687752625481189,9718427766902505187636995749,7551730337588984236304328421,
    5694215705034606122192266917,3991141345917983034247800357,2597249792819904168227202341,1666981309954751965834994661,1355078420697958532090487397,160740976816550906614763164270878821,
    7623857972779642974989048912130328895,54945752639667569398929295811,52779716350890652834229914147,50458843091419905219510209131,47828409245812838398313958047,44888395933825766479252425411,
    41638822035702374804025674451,38079649763286302478643202767,33901412996221009463298460343,29258835349951236813705841287,23532908998232314225110944323,16104569446415020457997044183,
    369552756469838645551,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,568,2441969528473785647219,256843532470136705964553788853558560931,1678426768786167288425016313947,
    3590382375881103868040976485,5602941735631726589072153125,10241288086049621576433048165,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,1606192551998120202422,22913976508472399611471104367,
    29413785482189811743598807587,34675522107338709871947385503,39318156440459778630060608255,43496468783842298682818071367,47210496907197013300096240507,50614945564173975169145736095,
    53864576139924163366729714615,56804646129536906457997413307,59435155542238953629768321963,61910865763181285058384366483,64231776801587273880144841579,66243146152548497711367785275,
    68099735201217064277435190011,69801506177884481558528494259,71193735467107134948528786011,72431165564570073145062918651,402762029205077976237126401591691,137586845531691211733829859498703866115,
    2158107444205206301871339621,3087469204981485475362994533,4480756285910355091263257125,6492408960429568528619666021,8813244440967326737655822949,11752445505890071128729090533,
    1145144941472585795912017823878193933147903766171763,1378871648149008567453111713626014070401759447191863,1495655343258043881524490140849076008126754998653375,44461464857560178989769299440977000604509297158345595447,81381368598176417393883010004572282555797641887,75913565074861172899037109308715546415871,
    74215809022794268437398780703578104173399,72348576340407664538560705564857535697827] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase83 : Segment quarter 83 0 512 148704 :=
  certificate 83 512 148704 [
    69971584721607921882997292273876531254255,67761743421875794467654523458110835954727,65381594724326573028471770226380612736083,62830806321971214856793936184734211085427,60109378214789903239406460195408243266699,57387617719479977961862644416116109448339,
    54495051365854539315845913109544545195151,51432011460912514187510225471818465416315,44699826956554373693562852480091,40557078916507482219514334255,37616650027022900735787437047,11340119058412692412250345608196272884659,
    2790319419245815559582555775282927699621736564462431,2533482807156577714732921474365539278827803845464835,2299938743596942227047673844780490788585414401036947,2066371665646485108294354049890548351891285268107791,1856119436919105962710843442011298973891222079344999,21782903712050858334383562981,
    18999351846493568897713955493,16370240263579392126630978661,13895568963326341869888267685,11575337945734418676167927397,9254502465214674316959114981,7242547540793812051235202853,
    5385032908239433936049399525,3681958558346182886033450597,2442507278685859048327931237,1512238795820706844861981733,1355078420697958532090454629,82299397875944529999016127812128000131,
    14890373252505030348097707243719003,54791066803159194900205275607,52779773010068452383283710515,50304138356219974855646808695,47673704510612908034450557607,44733672309159904087052356295,
    41329337007435410462053599959,37770164735018212236697209551,33591909078485861842797628087,28794570028616112593584032387,22913882282518333642476390971,15176038812965893354306210251,
    185067296385894222107,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,728,2368759012932324671611,256864288981067259958969690964031883423,1678426768786167288425016313907,
    3899565172676275503354255397,6220702857070876659502914021,601168937025650759973,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,1753780026382870122814,23533003242634251267368028551,
    30032812207127164363155311155,35294529942809004563193236139,39782402872328971371601562375,43960715206488119387437140811,47674724449600274562989230975,51079173097352737945454152611,
    54174042278725196230188043187,56959350873961334758689573815,59744602782349556528061254567,62065570507604588008858389387,64386481536787204244008242019,66397850887748428624986999599,
    68254402157484005784162929391,69801430629240750530826701475,71193659909238905984065407567,72431090015924090317547473387,226983316681413991763630602920331639,268724829980082372848786868372654311,
    2312849949097864437724248165,3242211719097516197826525541,4789939082705526727650277861,6801591757224740714762533477,9122427237762498922724948517,6254779351551382872469528377765,
    1180198234022040244490656101693746121731247973372051,1402232927597093533745682402822331231283122800922951,5616672407797803745902232446026743663885182226379346383,86467029606209373891900417221486400455237147230673475,81024905187925859502173912672204740635847695019,75743756238944691080708716538114700808971,
    73876025156916780829236241528076650943327,72008626321030703815913476952721244001199] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase84 : Segment quarter 84 0 512 148692 :=
  certificate 84 512 148692 [
    69631468528449078442214280261910453195767,67251652198755954908443345497593963975727,64871337347707250683369345349245584741463,62320382771560096600654872788502978761847,59769095847849157736493958202790826448011,56877194169078763226037863499065397187731,
    53984627815453314907433407193921967527051,50921421736719503541828244172003085751415,43187928330390937818579012695,40092813595172357999392525355,37152384696463278578904009711,5789731446029594038643865814751904667878656939,
    2743665479756235469249851178914070609374437473751895,2498498022501816348664829424162880791278199309898487,2264953981240203800574837428556959016046186867200647,2031364022722452057093583044589593226543838242542079,1821111570968565113648661944827822548448909416337747,21319280632594558535462510949,
    18535728776260641685403493221,16061359698257137448682906853,13586688388780715154011678181,11111412634823216318391117541,8945319668419502132963731301,6933364743998639316410263397,
    5075850111444261750980273957,3527216034988765728205629029,2133022250435783204891387237,1512238786615349206516655141,693798121989712162692555629157,71644822469339468966518225388143954103,
    29003580448598027147589256464755,54791142351804051827813878247,52625087164335579397975116351,50149452510487101870338214527,47364238381035247207914146479,44424206170358871773416983247,
    41019870868633251698755570395,37305937201839449460388793043,33127662646616669101323815603,28330304707279862473622522495,22294855557582107472649718323,14247489280827462185491007935,
    25875754289407,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,6750428,2295404347017342009475,256885037886094211993713373735580321939,3277875051312564929401951525,
    4208445728793171994274863077,6993206492644071301150873957,34729728055269,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,1882920755594398405022,24306791371172706386519460251,
    30497096427153844448349391423,35758776374679323754396846771,40246668193665221491563105035,44270219133446639044792781647,47984209477868364804935256963,51388658125620828187400178595,
    54483508417527354993553214387,57268817012762367622080760755,59899326416239916857090050979,62375017747715190907151289223,64541186281210506644726418267,66552536733481301610295593767,
    68409088003216878769471523559,69956116465750251479280519831,71348326865504721590819162687,72585738073500601859109784027,126849266896596444147781915870694689123,268724829980078240922229236271335627,
    2312849949097864986406320229,3396954233231561318799505765,5099424110973616968522529253,7111076785492830955634817573,9586352548709730077520755173,6413081141886778224197136087461,
    1203536677507041912834052340933061591872173285380267,1437263361877274970562329980576888544119284402819415,5604710336666643875350788604163955276277446623158735323,86279957753508265168976940513775893941242245205236303,80668616002247165130958635130922583028920982199,75403972393349613077378439970227863556887,
    73536075137539820107769605099676443415403,71668676301653743093266248340584952271799] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase85 : Segment quarter 85 0 512 148731 :=
  certificate 85 512 148731 [
    69121377325601744967521081303790364890111,66911536005587198275939492963376622343219,64531221154538494049684901194310831805535,61980266578401243487284711112817431843963,59258672297438049151760874699890701341839,56536745648628641087145797406896504018071,
    53474038091260313933157982811139985511563,50410832012526492894965671251401575306359,42723681898521745077105167443,39628567163302039358011837475,36688119375127028458875358187,2965471590654890834110325509757832604598078893462435,
    2697011540266655373724850033495100564071715797865291,2451821247049152957781731036985326039671537500361451,2218254347520990983496963204372049737011084861248119,1996356379798419005895347649823283513602595061109231,3384424809998262524375717437566474637732942139,20855657553138259287371014693,
    18072105696804342436238255077,15597736618800838199517668709,13123065318547788491457062501,10802532069482947241933563685,8636136862400957911039797157,6624181947203467131341105061,
    4766667314631075167401666405,3218033238193593543136503461,1978581967756641741212050853,1357496281704676123472159781,693798443110632997828430160485,61011013714867346787931808242971232483,
    29003619134226560658903792306567,54636456506071179392328239607,52470382429136774934085700171,49994747775287171506474814091,47209533645835316844050713271,44114740031557838910025763539,
    40710385840366287906472200927,36996433274880929803100293843,32818158728882647380796934835,27711296881034065719205431931,21675828832644754853093247531,13164178354311301103758641587,
    17628544370915,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,7536956,1203604060942258279163478151,501729166625656113347479003289634955,3432617556223237463764342053,
    4672068808249470145002182629,8074590684334161883963660453,2037157,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,16878395058710375469681838211,24925836994800489520997206447,
    31116104262624139689418164811,36223041696015573874492607167,40556172120623741698741668627,44579723051181787215049427799,48293713395603512425436089219,51698124264422986950832491427,
    54638250940883646801162898355,57578283142340028448617204655,60208773665573891792170650527,62529722482915121820770536319,64695872126944505530008996691,66707222579214174595671329563,
    68409031344039079220417727195,70110783422016067086101416587,71502993812547164610962360879,72585643626165314966335785415,126849249149488039181826978822700648783,524853183554905729544886074394795,
    2467592463231909557623486565,3551394515910702781405100389,5253864393634744033692416485,7420259582288003140703910373,9895535345504902812345694693,6810218589554788424774063589849445,
    1238589970053774102474787809991270616074141530624195,1460624619024613406500133313903084698597755860750695,5592737578349362512966217960408431512270228245139657195,85908371497500080917435861166565476053912346047945307,78430006656815278527592695323572975419857603,75064022373972662026137768275193688986399,
    73196125118162869056528933404573549368179,71328726282276782370619019728448660542399] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase86 : Segment quarter 86 0 512 148731 :=
  certificate 86 512 148731 [
    68781261152725301457802014717268425741319,66571419812428345162568755952838712431675,64020797604137288986447269378029567906915,61469843048272544507383890217463236826239,58918556104279186365803565049335612970127,56026322098217522831006156986894295340183,
    52963448387349712889947080877504432837771,48532842823334052095235892238246810739,42104674063051449836170611791,39164301832743542551279406111,22925735023140531866776030345432035,2918840487131114971439238307357923855388937689404311,
    2650334764816714244373267583141846044043107004617539,2416813648732054824114160980658747536655172627174111,2183246726900425389767253760200442620192877735613035,1961325878610557460805856570410803775814609391325663,3317609682706077762690635619342522500694675747,20392034473699974436715258533,
    17763225122258715722509149285,15134113539344538950352430565,12659140007618571186488665829,10493349263482417418519144357,8326954065605785176214857701,6314999150408294946271979493,
    4457182286380999325038864293,3063290724077562271990900453,1823839453622596621312779685,1357496281704675573716313125,355224918929522667062437169357413,39743380992875539735334440201663564039,
    56493026665271561580153866655,54481789559028735822429227527,52315696592626148085725039191,49840043040087241142611413651,47054810011946082964751682239,43960016406890851167607556823,
    40555643317008870198955674335,36686948246612839561154267859,32353912297013454639323089583,27247031559697815599176780407,21056802107707402233603918367,11926124922884466937908038051,
    1738943,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,66038235206,1165069522758459043090907275,501729166625653161868708512939460731,3587057838884363979178349861,
    5135691878500411207139989349,9464855441346506045212792805,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,17806944600074432674524661943,25699606233873013161500674495,
    31580388473427447737757469271,36687307017351823994521291463,41020418543269561853604924187,45043969483050979406767459163,48603198423871603217137961863,52007609292689951292871674787,
    54947717070461307627766451119,57733006776230388227890219947,60363497290240880084344703895,62684427227338424221488712567,64850576862143310543721368395,66861908424948173480886766355,
    68563717189771952205726321359,70110726762838266987224697471,71502918263902307683353758243,468803733011830424895140399543,126870000591051713270523920330512910647,1025103874130675253024417302659,
    2622334968142582091985909861,3860879534955420436740503845,5563349421902834275638409637,7729442379101189725356259813,10359460647210747531777210789,3611366625929973432975965837435566373,
    1273643240299759764356904662083193433035768874897623,1495677889267878138672342832517411706188187331760503,11137861419193186165707462697434212985851528411555893751,85537515992310562138123071095309215967919456890624615,78256122429605988579763732217060412107922127,74724238528377584022806915246554548310827,
    72856341272567791052017488192335763444607,70988776262899821647971791116312368812999] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase87 : Segment quarter 87 0 512 148793 :=
  certificate 87 512 148793 [
    68441311113065931131503115681184849171467,66061162456091442092525134877436603241535,63680681410978435873076531804541704541287,61129726834831272117774910143029583090819,58408132553868068110844516250050782041235,55515898527523994970034830982979693941907,
    52453024816656175358749212553502868771975,46908556651266877197033966832751727,41640427631182257094696766539,38545294006496619896955472919,11552879263634090554307092034652449967067,2860494534542886325936760327478239024745652203623311,
    2615350002462698076835798674474905829141864008586039,2370136873276669171697011355305615515120832213684947,2148239106279858466807013539246695670758210987299419,1926318213385777881846466638658257185781364394168783,3250838111559437280592680156438947746602586379,19928713625698579394599510885,
    17299602042802416473343911141,14670490459888240250943039077,12350259442296317057222698853,10029423961776572150405523429,7863028763917954856366565413,6005816353595108362693371941,
    4302741994496499674332129189,2754107927264376237094364901,1823839444417237883455792613,1357496272481303536861537381,181834638238549724539260357614789221,7810767988154413833623838597635393827,
    56493102223139791094440200627,54481846218206535371483056663,52160991857427343621835590243,49530595799976638244452731551,46745343882368422138282379975,43650550268089818304216337119,
    40246158288740779957009681123,36377444328878817290871573203,31889665874366508584553024171,26782766238361565479148128879,20283032877859377079685057047,10688052601991701843165284755,
    1312915,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,70333595782,1165220610811317547677565071,980019006733036236220040787118187,3741498121563504892028097829,
    5753755231412479333373908773,554871930647594997477,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,6046424,18735494141438489879367354595,26318632958811491681031129555,
    32199396308898868878733085283,37151572338688074114549942991,41484664975139880495052720927,45353454511320196098443250527,48912683461363065496005872523,52162351816047369000388201379,
    55257183209263465841308666799,58042472915031421091281439655,60518202025440810448208104339,62993874467449027119714503539,65005262707877309429003914051,67016594270681046466195360519,
    68718403026281453154180139715,70265393719104082594045594223,71502842706034078169134533139,361801146537520194123869788309923,126869975238039706639900553934837369123,1025103874130675253024417302599,
    2777077482276627212958890085,4015622058294823196058810661,5872532218698006460707535269,8038927416574637604573837733,10668643453229291754774853989,3825562884894451097862850965185346468069,
    1308696532846491953997640131141697316912557501059307,1519016310452133281848197353201616389116501932282247,11114056526204626645399877596741034976700897824140071427,85354463447518074892998154995350755470272300727999091,77908183750947441270213627625221598949120731,74384288509010536491880526593719600288567,
    72516391253190830329370260143149425136519,70478685060052488173278015697508696560591] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase88 : Segment quarter 88 0 512 148776 :=
  certificate 88 512 148776 [
    67931053756729018391233529309398067713043,65721046262922685460021282343219261609027,63170424034349210007660400345891033945195,60619303304702573137874088684794154161287,57897709003456949854704875830117259285651,55005308823623307119725360629294109660307,
    51942435092463174383293773010687059399815,46421758984723206548457741094229099,41021419795713087753669053511,38081028685160369776926788627,5901279068509900199207367970637584290878655443,2813840595056028491943274809700495696674392760095623,
    2568673227010036015183231373413680440180440224338735,2335129252658825839498818157443318739456105834517191,2101539472560645649729139315212901830979762994877007,1891310548158277373177169682913420043927916497310143,6073041885886119798865770238013589197039,19465090546242280146508014565,
    16835978963346117224178705765,14361307663111081915701290661,11886334131385114150763784101,9720543387212931585775298661,7553845967122782671297407141,5696633556799936177624246373,
    3993559197701327488189261797,2599365413148344965948729125,1669096930283192763556521445,1357496272481302987105690725,161065490418491677498375445548393061,7810780659708657434371461904940943679,
    56338435266873975487686412739,54327160372474788835904227879,52006306011694470636526996079,49375872166087404365153700519,46590639137945119737497094859,43341084138512158027435739875,
    39936673260473815615037606627,35913197906232997136008317647,31425400553031384364498324135,26163758402891270787969419883,19663987263456092981547764239,9140476363363789677744687491,
    657491,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,72481341606,1165296131777069304992940175,1913944880020550726890597533779,4050378677680400834266633445,
    6371516362056987042149963429,33070796805541,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,11551992,19664043682802546534319982851,26937659683748844850410555875,
    32663661630235118998761769583,37615818770558392755997739735,41794168902098400702164175655,45662958429054217819037272931,49222168489632281637858741131,52471817954849527763753372579,
    55566649348064498704699886511,58351920155143150439236996003,60827649274775911833018469263,63148579202648958033333750635,65314709947987912327162596155,67171299005879850930151918335,
    68873069982548394111152065207,70420060666146526163944573539,71657490772832836397400623619,402365907735273653772092371929491,126869947349726498962666689340765915399,2156898509072147637925705573,
    2931517764955768126882379877,4324804845884637742782642469,6182017246966096702653561189,8502852718280482324005353893,11132870986390040681255893285,2002202053996654215059567841347432566126757,
    1332057789993831721759587678651180477693730735558911,1542377567596749458850633178820105546735519210934679,11066376565304593936766120237603960301513647877728506387,84979223259010601827070362454380845906904902988601987,77560074951874630827883081195899702964460263,74044338509915985374065560589266644079423,
    72176441233813869607903623151730544743311,70138735040675527450630787085372404863959] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase89 : Segment quarter 89 0 512 148777 :=
  certificate 89 512 148777 [
    67591103717059744543439755610397920400411,65210955039802836229402971004848002634827,62830307841190356893109071151685759276143,60279187091261300748264532149539477525639,57557426636516204350611782779732384584855,54494885273212179192179162729308516357267,
    51431845368270163736430624192351918462083,44699904327811440716054619460711,40557173363842769112221256767,37616763363825245007049165835,3035646683648494142996003802175072671347239779013579,2778855855002757525535113082371333269288155091964799,
    2533665628692936552287665841656238854702083795587875,2300121654341727703235099362515137180376090545820347,2066531851940080055996894569840838543553754242454079,1856280046967693566556162666526114354654847312695723,5945602144199192216187103372573719433427,19001467466785980897342776421,
    16372355883889818524769281509,13897684583636768266952828709,11577453566044845074306230309,9256618085525101264853231781,7244663161104238449373505765,5387450760004763992555120805,
    3684074178656609284171753509,2444925130469203502269392677,1514656647604051299877184997,1357496272481302987105690725,82465551376674927040382664656818587775,15214891825506270191248204850284891,
    56183768319831532467543247319,54172474526741915850595633715,51851601276494540272730704507,49221167430887473451534486191,46281173008367459460783573715,43031599110244067785556822759,
    39627188232205725373091580647,35603712868741534857207515855,30961154121162192172780325543,25699493081555020667940768355,18890218024384695790774127107,7438119840893341471044143475,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,593769298182195,590707963469576498139047701561483,1913944880020550726890580789295,4359561474457558071070430437,
    7452900553747077075206903333,1938213,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,15222392,20437850710031432168392722723,27556686417909570056644758003,
    33127945850260673184049007227,37925341586982844441757158111,42258415324744221406783245099,46127185971457479081863121767,49531653517900371879804799887,52781302983117618005699398563,
    55721372981954859033795824555,58506643789033510218510011295,60982372899441773675462724487,63303283947072260434051926883,65469395793720785312538331955,67325984851612723915460512499,
    69027755828280141196553816747,70419985117501668686580157011,71657415214964606883181398515,226780502486461048813449121351895423,247793382021502698275473835560814831,2156898509072147637925705573,
    3086260279071798849345910885,4634289874134713036463339813,6491200043761268337966840165,8812035515075654510148221285,11442053792408584903179794661,2117113837982944181514169132173315643518974053,
    1367088246577480616042226215134173169648337237774607,1565715988781005931254483484420183133435709719679395,22037346440756725197912547208819104620409996867175846431,84609646567753747618964781759162508602411276485237391,77212136273226234626655116722244656567556847,73704554644038497765902444953012887393099,
    71836491214436918556662951456627650663323,69798785001016157124331888049288861848543] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase90 : Segment quarter 90 0 512 148827 :=
  certificate 90 512 148827 [
    67250987523900891431249609657696187847711,64870838846643983116032809892181128614991,62320050464561131027692939693035088680051,59768763540850192164712617291059054122123,57047003086105086094472142359730142352535,54154436732479647448454834592406274675859,
    50921255664359562693219721695697659303043,43033261374125122761581071459,39938165528373599771193543739,23655427328559784580160596949797895,2989015580124718277728768170356929528326149643834307,2732179079552816393587382202901780950711687338300275,
    2498680866338921713978192718056287271059746873053975,2265114056021905978808017584448385253744253370602159,2031524231319514462264649824468774967897369338286643,1809580346340800636010612781098818854615520172773787,11178552198643048740867703496478899,18537844396571068083541796069,
    16063475318567563846821209701,13588804018314514138760603557,11113528255133642716529420389,8947435288729928531102034149,6935480364309065714548566309,5077965731754688150192318693,
    3529633886772110183220832357,2290182607111785795759499109,1514656647604051299877152293,695036062029141658164120544357,71831745156266065574261690597581834423,29716633953727707065032749599091,
    56183843868476389395218958823,54017788690232414902141815363,51696915430761667287355001479,48911720190776870553308662455,46126449374477099131754777307,42876875476353707456528026347,
    39162960699026962596783164135,35139466446095714702411401935,30496888799827067952725625507,25080466365842166534968871515,18116429895847367121419635191,4962013005712043798701476191,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,593770372055115,590747543700919902217367795449987,3737871362335234481164489061,4823184544708499132134495397,
    8997605575009832476253197669,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,151886355636748,21211638847794386323884575039,28175713142848048576108104195,
    33746953676508721738346891911,38389606908319094561718733543,42567919251702741064205962035,46436689889192626702363986791,49841138546168462671573748623,53090769121918650869157727139,
    56030839120755891897187044263,58816109918610045145139612571,61291820148775749160366246787,63457988682272190797915327323,65624100528920715676334623527,67480651807879665422188251879,
    69027680279636410168852023967,70574652064545238156453120583,71812063281763365111447488991,116111602062498792522419311532770412907,247793382021498566204801015400384719,2156898518295519674780514149,
    3241002793205843970318923877,4788730156813855049898490085,6800382840574454922619189541,9121218311888841093726861605,11905979094114430172367124709,2183972730138016046379160999157585769436608549,
    1402141516823467604553654812189088507773338414813475,1600769259024269334198697217967521221572060483883443,21989736700451535022252260594817067600308283268849701419,84429151650804811361694594611257052792864268219914907,75062526830227943634777921419614084109051,73364604624661546715842365441646077514579,
    71496541195059957834015722844560078410659,69458834981639196401684659437152570119143] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase91 : Segment quarter 91 0 512 148793 :=
  certificate 91 512 148793 [
    66740896321063461475690102121057847645223,64530722653475226482348365737246375679059,61979768097620395196186418719717438985335,59258340010721483512224647295004063208587,56536579515411567906087388432814046483607,53644013182068519520908637255370634794131,
    50240524756696188966898326967000600188031,42414272428120758999227370591,39473919096503280580057009207,22522147227690426158972424255507455,2942361640635136858168067789072199534306957532107707,2697194317198801557874057817903432423168185203397483,
    2451981254923175025140848968884691785813843274470159,2218414422305415420665511177456192792913674201600675,1996516588398203670001781937560993119592605748269603,1786241813644651396733550850192891821832355158724999,10935480181561064808351735271723143,18074221317114768834376557989,
    15599852239111264597655971557,13124878707403311232301688869,10804345458338469982778190053,8638252482711384309178100069,6626297567513893529479440741,4768782934959515964049451301,
    3220148867727391978129614949,1980697588085082538933577573,1359914133488020577413621285,695036383150062493299995075685,61177167214359804085160869957755783395,29637444472120185935161423022471,
    56029158022744642309817240059,53863102844499541916900362831,51387468190651064389196319375,48756996566111008710864407231,45816983244899438854974180063,42567390448086743664311765743,
    38853475670758872354837138151,34829962528360566532154755791,30032642377180121348199746207,24461458530371871293967239767,17187880382155680576069831147,498692355382876047691,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,248,576178186141783,1153882293954313896324402692219,3892613867227892617017397605,5286505392709894175323919461,
    536245040379029853285,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,171679714517724,21985426976332841992791853399,28794739867785401195731683859,
    34211219007068344445053274767,38853853340189413203166530287,43032165674348561768825031479,46746174917460716944377121643,50305366079347225447882165135,53400254150186741111103753123,
    56340305250333552723723488167,58970814663034473995587554199,61446524883975679524229647227,63612674528006189683197905747,65778786374653588661710326559,67480595148701865873134455519,
    69182366116145911117305842319,70574576515900381228844485175,71811968834429204118580300239,116132353504062466906408273442404649303,483971449260804080663351865919663,2311641023206192209142904677,
    3395443075884985432924518501,5098215185081944741014960357,7109867868824530764981991717,9430401108684013278795987173,12215161900132974394291058853,1152425790614062308628744718861509435004189395027,
    1425502773968083784154774368426268806237622743798067,1624130538472352968667123383344425827318640317338051,21894096124665173204122908724622856997862252858371281467,84052267272955341071522197793130139030964445769276071,76690313388127584802206434294861389012179719,73024654625566995596846807253457037103967,
    71156591175682997111368494795373740102571,69118884962262235677856839204298867086319] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase92 : Segment quarter 92 0 512 148832 :=
  certificate 92 512 148832 [
    66400780127894704843186249586909225522223,64020465276855904137245940860042628240475,61469510720991159659363730343964651263099,58918223797280220795202815758321218393231,56026155965000439978541191095778440156311,52963282274415049313720933948155357402255,
    48366770453499355759578911553155798143,41795264592651589658199657563,39009653765944784323080391727,11511008825244883739557974879920365210615,2895684865185195728816485648204249983563764042240947,2650517541746138166990959430725877671561540573729635,
    2416996492569160184235227416017031240036246026720003,2183406823985595025466424874820599384879384120005271,1961486131811832521976072751754300479797576574833171,1751234081509470774601648835455465937359216445624691,10692408164479080588168340882001995,17765340742569142119573710373,
    15136229159654965347417024357,12815998132839670117915617381,10495464883774829418147965221,8329069685916212124108974501,6317114770718721344410282405,4459600138146329380470843749,
    3065708575842892327422879909,1980999810316613609616631717,1359914133488020027657774629,355858734558304011822455551452261,50543358458649741867433187691400022275,57885728181943899147491805599,
    55874491075702199289674041867,53708398109300737453010913883,51232763446227761988478143131,48602291821686580410172279495,45507517106099531891556911843,42257905429042025459220515571,
    38543971753023724734403414759,34365716096491374340436757195,29568377055844997128077937303,23842431805434519224233724495,16259349748706552922690292191,378777254956423219511,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,504,540993814118499,1153882291597737274084622254191,4046751918434115475137728869,6059009019059716230361256933,
    31958400176933,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,1606190299098794889398,22759215114095795598460750191,29259024087812081830681610783,
    34675484328404594565081959067,39318099772058605944707484407,43341669601307081426180672315,47055678844419237151421467503,50614851107615315689828191119,53709720288987773974494972835,
    56495028884223912502996503459,59280280792612134272301075347,61601229628400108374610512755,63922121768116793131179510603,65933472220386461647018920723,67635280985211366821588273875,
    69337033072411726724126739075,70729243472165070385935616551,468030058220094314047317838271,126766157187932188171932969515801463103,945256736837507970602359343239,2466383537340237330115884901,
    3704928094929703088259921957,5407397981877116927157795045,7419050665619702950051117285,9894326419613230584838093029,12679087201838819663478388837,1215137302135531993679105671858156978460996867330171,
    1460533208250987479904254462173086478475313776234819,1647468959653887182135606490721511090634450424435151,21846486384359983073663965980370771897356245291553952327,83685796272677815094425362230002466882441644794944179,74552934148716383811938083999656686523155,72684870759689507988683691617203280417639,
    70816641156306036388720689722485144982451,68608627585633019485027856846417711928311] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase93 : Segment quarter 93 0 512 148843 :=
  certificate 93 512 148843 [
    66060663934735861401222069493404713260083,63680349083687157174968053622141239399519,61129228374322929910014004568727695135871,58407800246869102539063175338319009748115,55515566261089848607918014160645966337175,52452858703721511782523066187103746725007,
    46584117316103099375510027060384891,41331018151559024330115189847,38545388444608533653363035179,5923841278218844409801009598633185603529346031,2849030947999083090757475152179821223451062816576427,2615532779394845585020705694900113364441816902439767,
    2381988894252062050567657359841568464471726946685687,2148399203365029431736715740134002377636621870862983,1926478488890521729710669254161052351344768033493511,1716203468804271939578449867472066263481734361223519,19930527014554102135444137189,17301717663112842870408504997,
    14827046362859793163421607909,12352072831151839798067325157,10031539582086999097225898405,8019886889121039389284035045,6007931973905534760831674853,4304857614806926072470432101,
    2756223547574802635232667813,1826257296182568489717327781,1359914124264647991876740645,182199721611453233538758763346158693,7997690675081010441367022297736825123,57731061225678083540805159347,
    55874547734879998838794947095,53553712263566739117484182119,51078058711027831624614742691,48292844581575976962190674639,45352793481432544149138705131,41948439290239866695922486003,
    38234486724755634492457388775,34056212178757352619909843655,29104111734508747557872208531,23223405089721664541506013767,15330800216568121753807981011,185067296935717177631,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,632,505808368287851,2253827466513427915382702175,4355934706005915073596199269,6985650696615762241956811621,
    1937381,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,1753780026382870122814,23533003242634250717612214659,29878050812749434450238081583,
    35139749649740845234866424483,39627622579260811493451860735,43805916023952902130799708995,47519906377597999927796992883,50924336135883405931774217107,54019186427789932737860144031,
    56804495023024945366387690399,59434985537035437222842174347,61910676868510711272836303727,64076826503315597595136068419,66088158066120460532301466379,67789966830944239257141054151,
    69336957523766869246762322551,70729149024830909942891383319,320840196189005973893907858426283,126766131834922599393092947532191451431,1024484899351772308195903293515,2620823810796006207184598885,
    3859670618269106397334042661,5716883010145207168030079141,7728233462414875136193984741,10203509216408402769907218597,6729065148056497628528272177189,1238475767924001119488492560189781990657909184237723,
    1495586500797719666946305891127594540451779087634775,1659115367736772840436850896818205717827154580083167,44546115433380097581838229659255734486929354033719773534803,83308181144009689747762033151979069949685570995034815,74213150303121315478833772728154555093787,72344920740312556937443020485119059268467,
    70306549953458702914027490764433776153535,68268677566256058762380051773460363744255] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase94 : Segment quarter 94 0 512 148814 :=
  certificate 94 512 148814 [
    65550572731898421774256004476851741463611,63170091707067834829865628744937491928163,60618970977421197961260485728328966214783,57897376696457984282923534918385486992531,55005142710688633870912065162125505795223,51942268999810920410718720607551604724879,
    44858457385799617305247543956599,40712029214779158504523107411,38081142012738215011915205671,3059167814851769501961143445401013567046469602055147,2814046185645068255044150767181177548002381362369443,2580525181077747451353135638724355440972118503134031,
    2346981295934963914303938874398396726736780382769899,2113391582747186096939838502469645798839691112419963,1891448010003405380558188497702638499993137155543543,1681172766893370054093538635935775821631642175050059,19466903935097802886278899045,16838094583656544170999080741,
    14363423283403493914256369765,12043192256588198683681253733,9722356785291826363474700773,7555961587415194670926228005,5698749177110362575762549285,3995674827235125924256082341,
    2601783264913675021380741349,1671514782066537767253796773,1359914124264647442120893989,161390008972187882580565204473767013,7976934159201114731600805129061943615,57731136783547438954931227079,
    55719861889147125853486385703,53399007528367934653594733171,50923353975827901260818451119,48138120956908989219839576791,45043327342631511285747485423,41638954261972902353883302647,
    37924982807021612771930508007,33591965746888159878436031175,28639846413173623337817508495,22604397254250243950286211647,14402250693651937271629449671,26425577244931,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,5963964,453029662670959,4401711622628859545469003,4664815271346182501859987749,416323185097992901349,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,1882920755594398405022,24152029976796102373509106071,30497058638996357654452079163,
    35603996081611163876381362863,40091869011130004234992814851,44115419950911421788155349831,47829391405867216069716970355,51079078659240823639357852563,54173928951146224545469827999,
    57113961152602606192924134299,59589690272235367586705607559,62065381603710641636699704167,64231512349049596480351505211,66242843911853333517610060543,67944652676677112242449615547,
    69491643360276370195216108135,70883815981096724999889324551,361404957382037065932811134175639,126766103947847332050148253204296091919,2000947069046430289445123621,2775566324912036929648129893,
    4168853405858920394302027813,6026065797717006767562356901,8192158764138734254134982821,10667434518114247490412476517,7052655374033694402269060838750181,1273529060470733309131763639933457583238332858732723,
    1518947757942335846547425447364774550685704444744039,1682476624881389020035434842369919447913017806000619,43311158937100536926243932095886311374114292245284919903,82943537020778827440851327063171504478991635184523979,73873200283744354757367135736804394177319,72004970720935596215976383493700178842491,
    69966599934081742191380262152297484424135,67928727546879098038552231540606660711431] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase95 : Segment quarter 95 0 512 148842 :=
  certificate 95 512 148842 [
    65210456538729665140571560884866941981759,62659668176939126178558827393370888639591,60108713600791962424437220891892628100227,57386953166329285301842122402313847149715,54494719139995106011120754318176012276887,51261538092147537012990769524702381905035,
    44224612695647568768362704213107,40247763884219535797883800655,22927796348388540351865915501939743,3012513875362189411628439158517166298179389315584995,2779061423293775675672580452489684567962855716885403,2545540418723732613043662515124403857329781547045699,
    2311973675314398320574229739711799719494018133627615,2078383984427365701740752509318767064245290369258095,1856440367079372329357417801886398048120763840467431,3139813495192677106327591379415441077168640311,19003280864864875673968436773,16529214018316275094541526949,
    13899800203947194665091131621,11579266954900368363832961445,9413173979273282141550766693,7246778790620022485857102501,5389566380315190390693423717,3686492030421939889359546853,
    2447040750779629900407695653,1516772267932492646280783845,1359914124264647442120894053,82631704876167384337611726371603138687,15579975220132665158309568407947611,57576450937815691869663693271,
    55565176043415379317907556919,53244321682635061668286139007,50768649240627970896955050679,47828654818109082806111013599,44733861213052725109060045555,41329469233704812661760199415,
    37460755273841724095715248871,33127719324242339723572808387,28175581082614001180934113931,21985351639846959852216027699,13318939767136901540048079287,17628611512551,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,6488332,365065511157875,2307764583204839513925241784359,5283180846489781699850670373,24811574333925,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,16723652553799702935319447679,24925818096111185455738653099,30961342859023037739646192199,
    36068261402947413996410014391,40556115442999196976466660107,44579647484091311014193531723,48138895323601238339999697783,51388544798042982402723056531,54483395080723884822317534111,
    57268665897027034493616294807,59899156411036400450096827267,62220086338910572550386060127,64386217093471772981162871599,66242787252675533968556264183,68099319632944053749177354927,
    69491567811631513267607505499,70883721533761438656871139831,205808495908021768057113170787305863,247590557913377218377470722053884147,2000947078269802326299899429,2930308839046082049547368293,
    4323595929198323153620334629,6335248594512178952631449701,8501643792388810096497784933,10976919555587695919385901093,7295887999498698047651360979416997,1308582330716720300241875967456243482697136130691275,
    1553978192225239542296905541111592511118587256803703,1694123032966996937269511764458874146276875307520507,43119877785527818723869274490720618239197972674363267695,80779213139671645188134641131513936227776381033175,73533250284649813309778135028598704837427,71665020701558635493329154881563887113095,
    69626649914704781468733033540161192694735,67418470170259775694630975307891300865035] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase96 : Segment quarter 96 0 512 148843 :=
  certificate 96 512 148843 [
    64700199162110352468056284545414003463239,62319551983780273065188089819883025273963,59768431233841323071435824692639667655815,56876529615928070567197933105980546192535,53984129436074611120182717880092042007703,50580973337983636399972319690418109584523,
    42569109389590090463151492207,39628774947439669972291750987,11766221087302578771889941137153970801691,2965837099912248282276857017649217035666571977429979,2744076660939759508135111853307754174406681445634959,2510532820406634476782479640366993835913636990980923,
    2276966076997300184310511254268627981759071536157399,2043353527843716812650410831370897436991920140063327,1821409865891510781674313594407255814545326613598679,3072998367900494879943709722502386754150371615,18694400290319248959165589157,16065288707405072188082612261,
    13590617407152022480022006053,11270386380336727249446890021,8949550909040354928166595237,6937595984601478263933201125,5080081352065114547256879781,3531749507082536581359135269,
    2292298227440226592407316773,1516772267932492097598679013,696273983179105222157104604773,71997896120457322415031949353319712951,30350459291620755880538076858739,57421783990773248849520527851,
    55410490206905878369453738563,53089616947435131304489847435,50459183111051436520148404927,47673931193442094514004101859,44579118689696433301450361591,41019984205436722419814173435,
    37151251356107702375121259239,32818196507816762137973656255,27556573256367078526543071875,21366324914910733132566399531,12080886335710067923953289643,1771715,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,55300292662,259509173534835,4661792975027720502948105317,5900941967946945619035099301,1478693,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,17806944600074432674524661943,25544844830271910662039964095,31580350694494458330865994323,
    36532526724283664116438665919,40865619369958843083552033555,44889151411049830671549172559,48448380351869328581945723767,51698029826309946744762239891,54792861219524917685708753819,
    57578132026604695320152705939,60053861146236330813960227707,62374772193867943472523381591,64540902939205771866445417255,66397473098408406953931967211,68099262973765128300149607075,
    69646234767897328324605479499,70883627086427277664071059943,116007758660617207758405761360369961327,247590557913372791158892722523850967,2155689583180474860662289957,3085051353180127170520381221,
    4632778716788137701417875429,6644733622780269194577475685,8810826589183982831322724453,11440844857293540638817417189,3860029443059093803076324336475764581,1343612787303090124231886536216080377279564194910431,
    1577339449372579307462704659504777296855947641885063,1705792277012965893522466231197741884753645212832263,43024751841022222174952635370474396417663498543828441723,82389994167778403942052622554971791529797002338573023,73193466418772325702795611013131078931259,71325070702464094045740154173426917249935,
    69286699875045411142434134504077649679319,67078520150872911451668886629784839820307] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase97 : Segment quarter 97 0 512 148888 :=
  certificate 97 512 148888 [
    64360082968941595834371840390547936449611,61809294586868637596120287937285103391855,59258007703722517940443306383272257361035,56366106065516952311058292686047023436951,53473705885663483192636520542987682649239,48699158591987523191697385169490285703,
    41795377929452808029487467631,39164509616881173715382242375,6057646004668546687611071067534228648571472915,2930875195824784196794007086402847614090812927022035,2697377071827481608587903277198996513803359839064967,2475525244390281539049384296459540370827051933045551,
    2241958478680202048044257158139989963876062807495371,2008345907223151218918166085998833861370719607984723,1786402222967477730473542589106005541292700168098247,3006183240608289834301599203213019765713113351,18230777210862949710000383781,15601665627948772938917406885,
    13126994327695723230856767909,10806461078630882531089115749,8640368112245182744171211493,6628413187806306078864075557,4770898555269942362187754213,3222566719510736432071076389,
    2137857944761085128727947557,1517074490164023168281733093,696274323189491988771559990885,61364089901286400692904053692216953055,30350497977249865571129939446151,57421859539416979877222287867,
    55255804361173005384145144403,52934912212235200940626446999,50304478366628134119430228679,47364483944108119578856426219,44269652550895400438059141883,40710499177168632177868147451,
    36841766318615114196413614823,32353950075947569946255657663,27092307935030828406581529215,20592555685061582078740728355,10842814005592804342760212891,1345687,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,57448169582,19060473963,4816233257688847568117894245,6982023918958759959017295973,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,6046424,18735494141438489879300245727,26163871564433761768113899983,32044616015830709000650459743,
    36996792045619914786223131335,41329865792604663238415289111,45198655328783852941899008851,48757865389360790860813634427,52007514854578036986708265875,55102327358327076449006816155,
    57732855660493929749274692495,60363308395570306298863750007,62529476929066747936479939407,64695588784938644851754011423,66552158944141279939240561375,68253929920808697770022570643,
    69800882825473840415923636795,71038275153226035892337150423,116028510100942942102964946297709578587,483575308424620781319982280198323,2155387351707557353541203493,3394234140769941168562108197,
    4942263745056227392534345701,6953916419575441379646601253,9120009385979155017465591845,11749725431857181203447642021,4080193528514930626913349960986880669477,1378666079849822311276473576007170446891104656494839,
    1612369883652759415048821150991594371725047557394839,5449267306450986682672672903460899848454059427148468759,83658939752626385418588698726318691465756474268457607,80049354481440765922742278806596367834517567871723,72853516399395364980148382400994787201863,70815145653116233685531068191258083464087,
    68776608672207981188055218588225473844191,66738403957714068009705282997101316903963] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase98 : Segment quarter 98 0 512 148860 :=
  certificate 98 512 148860 [
    63849825592322273489269416076294142432335,61469178393699880962435267321598047032435,58747750306810882470194336419135934796939,55855682494823424451266981842097529951383,52793141131509486099932930211654940267671,46746455830770957079560812489872519,
    41331112598894310673066298475,38700263185010854524245707843,3117628014173985115674526869596992251527135158277131,2895890433473490290788054424196038031694525338194891,2662392309473466767682281724331631115930959124009855,2440517646073183402785665811016368633092088155706147,
    2206950880360381652845171164989111229246477692244671,1973338286602585622592308212559813218482456063808071,1751371721776893923850000271518243393251821982716339,5606399754806791070176482993209406886123,17767154131406651010590959525,15292785062626518810725148901,
    12817811530900551046861384229,10497278281853724194773625573,8331185306226638522247277349,6319230391011133344039136101,4616458263367428312971537189,3067824196153319275316996709,
    1983115430627040008828676453,1362331985253350084163495973,356492559858491913499507331196517,50709509422840998413055541233425336579,59123668295016260115275942303,57267173693685232791887645195,
    55101118515440132398836583007,52780226366502327955317852831,50149773631428203205811014351,47209760319441131286749481711,43960167522628436645842914047,40401014148900541935989230335,
    36377519895970419391701420775,31889703653301749241636588219,26473300108783905202434673271,19818767556524253409453345303,9295237766964892177339615627,690263,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,57448300686,10470277219,5125113813805742959526874213,425312370491095355301,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,11551992,19509282279201444034859272451,26782898289371114937493359071,32508900235857389085844540011,
    37461038477490233427670960847,41639369719563183445526743835,45508140357053069083751877463,49067350417628881102759660411,52316980993380195750006328211,55257050992217436778035645335,
    58042302909829030584262134667,60518013130771362562633993071,62838924169177350834638654279,64850293520138575215617411859,66706844789874152924549155539,68408596877074512827087653511,
    69800807276828983488315001391,388028202015403435640920115651,116028489819771276424688962826798549315,944483024266837463522500790411,2310129865841601924758369829,3548976664109343927880415013,
    5251446541851399578677180325,7263099216388627964298950693,9583934696908371773751883749,12213650733563026472635004773,2132572985063643999806408494892179899643621,1413719350095809302386585903529661198409544203473163,
    1635731140800099180214620269384779157462425088790947,5425343894872575204648833672195401317517015839569318435,83286257370390202948320591746601833596191983161416339,79684335927565894714114685331571259160676229421815,72513732553800296648224086289457763685203,70475195633739272962883839579121791734687,
    68436658652821116943912538852420240872423,66228312754866724863605527122016550425631] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase99 : Segment quarter 99 0 512 148865 :=
  certificate 99 512 148865 [
    63509709399153516855584971921359355941975,60958754863581085501668137847794319660151,58237326756399764215235287619919823377551,55345258944412306195127341985045241140379,52112410244138425497576913051301975463063,45935139591226045437445928048104579,
    40712123662114444847474183271,23414416496414829096677509070687291,3082666087788496766558187076790289240536210657121287,2849213658023550488070854940327824897073197108827075,2627384711159090892952614786549046469468777001620343,2405510047756085269118095754840610709657574094934811,
    2171920446080200221223355746970428299589348970828463,1938307830018936733501966844096953124343778407682615,1716341198285564918698370113594924283425211939262883,5478960013114911727045526701490554245327,17303531061173723798280497189,14828859751697301504683010405,
    12354188451444251796622404197,10188095475835179973923466021,8022002509431466337178151845,6010047594215961158970010533,4306973244340724507463510821,2758339177126615469808970341,
    1828372916511009286365145445,1362331976029978047308720165,182483675345942135856561380005275237,8163844174573467443448178867528288547,59123743852885615529469086131,57112487857176858293096516123,
    54946413780240202035040291435,52625521631302397591454452395,49840307501851668829004335831,46900294180640098973114108663,43650701393049649919332518659,40091510231166520215462382335,
    36068015978235271771267697379,31425438331966625021581920951,26009015888758351566970391151,19044979437210296776953629195,7438138739583771985965386103,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,435433181069355,901203,5588434643360393379250932773,1314405,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,14960216,20437831820564374240149178659,27401925014308467557116938735,33127908062104311740235614839,
    37925303798825357647725660887,42103616142209004150212922147,45972386788921135925318847319,49376835445898097244612561791,52626447132181228613464656783,55566517121795097604572089235,
    58197026534494892976529312647,60672717865971292926497393515,62993628904377281748257868607,65004979365871448750681819915,66861530635607025909857749703,68408540217896713277966748283,
    69800731718960753974095809055,320364846551965019482510665648563,116028464466759269498917691251770181935,944483024266837463522500790347,2464872379975647045731382821,3703719178243389047779686181,
    5560931570119489819549464485,7572584244638703806661752805,9893117493721558357330491301,12522833539581570694558906213,2250570072722472267756242274324155661890025061,1437057793578088714388227453492100901895620419260699,
    1670761575080279287800736761022711959748169279017395,5413382577350497828042735117257425366025807845402677807,82913940363563363847990595685094846490517588658559647,79319495801431430934299881094159905736729627532035,72003641350962866693845170373605587850075,70135245614362312240236610966985500038059,
    68096708633444156221265310240215229666287,65888196561707881421641347028512038163495] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase100 : Segment quarter 100 0 512 148867 :=
  certificate 100 512 148867 [
    62999452022534194510482547044155608470619,60448497466669450032600335965196397778043,57726903226271065234153875103848183501967,54834835394001187938987701565042998908059,51431679336475042098668370347735341372563,44066233732431374149996812407939,
    40247877221021879519389715555,11978814895615781505550780327349777861687,3035989312338555637206604935922339689793017167254527,2814228917970280848292005267748601407424273270739899,2592377112841992756688896301106170167904570280776555,2370502449438987132854377269397734119827824063714063,
    2136912825462356886429014119991538289206040867377827,1903277373435287841815476736881964542535147587047975,1681333510757319211498450016465484596340046811206035,10288344511581706413018972497023147,16994650486628097083477649573,14365236672241002255517805029,
    12045005654649079612626987749,9724472405584238362029779877,7712819712636293602353212389,5700864797420788972827110373,3997790447545552871076457317,2603898885224101419519044261,
    1673630402376964165392099749,1362331976029978047308687397,182483714960018676386854831307122277,8143087658693572028829866843846494527,58969076896619799922715331011,56957820900909916786435885611,
    54791727934507329599487511159,52316074391191794693228661427,49685602757427240528312208095,46745570555973110680940055291,43341216364782685577360444167,39782025202898429973516356351,
    35603769546366079579549666019,30961191900096306929957046963,25390008062511428912579349095,18271191308671842207625185791,5116755519847214819648440675,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,382656623001663,67,6515378552389356347138018213,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,149687332381180,21211619949103956358719146299,28020951739245820726429256191,33592173392663934446941997695,
    38234807725785003754811067103,42413120069167523807568530215,46281871817190352067238857563,49686320474166187486558587775,52935932160449318855410682767,55721240755685457383912213391,
    58506473783829993811583863679,60982165115305268411400915811,63148314750111280633540414263,65159665211604321735990414079,67016216481339898895166343867,68563207164939156847932836459,
    69955379785759512202361866767,361008835912232743467777037371807,116028434043147279216864252888281958675,1844693406771167470698198245,2619614894109691616948549157,4012901975056575082676188901,
    5715371852780616884719351653,7881767041433875991730878373,10202300290516730542399649701,12986758841287415963746236197,2317429007412842533039742530688490110964200997,1472111063824075702899656050547016240020621596299567,
    1694099996261813498673071438981562829252064714068419,5389437266105790213639783555008480331676781090717995583,82539796301283888845010783815177307829398776757099179,78954477247556497418109984595559753198531562052367,71663691331585905972378533945205380354919,69795295594985351518769974538516573033395,
    67586617410324316663234723900415802545143,65378105338588032192204203208729226384431] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase101 : Segment quarter 101 0 512 148842 :=
  certificate 101 512 148842 [
    62489194645904968645066415585504937907295,59938240090040214495777071128691340186751,57216645829359420092498347659797195822227,54324411843580166161353186482124152378523,50580973398840768734784541788253403255955,42259699919190230285180570751,
    39783630789151560878008994911,6169149943384422472210528728099276303472987183,3001027408251091551723755004675970556447634268591095,2779221319655904970963654290013432102719520729174963,2569084385887370337659527368435958158897414807130979,2335494851121888996590658783954562670323253617988355,
    2101905227142536488633779388088235919001323234824855,1868269752814722248083231991509606107203959448244763,1646302987263267947408916740148992209505920490869119,10045272494499722480503004272300163,16531027407153783435802962213,14056356106918748127325547109,
    11581080343737876705094363941,9415289608807080575470136293,7403636915841121417284086821,5391379769170713130464308261,3843047924188135164566563749,2449156371090056299619740389,
    1519190119697822702786505125,1362331976047991896062355493,82797855840358641178381703652364306559,15904493793133609853273377325205847,58969152454488028887245818327,56957877560087716335489681975,
    54637023199308525135598062211,52161369646768491742821780159,49376136627850706151505562343,46436104417172078367304682239,43031731336514595335481559819,39317797669719667197207939839,
    35294265628630931409360128735,30496926578761182709835238059,24770981337574076842845801055,17497403180134512988514879991,507916853869460621647,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    184,329877917450311,35,2758602,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,171679714517724,21985408086865784064548342103,28639978464184299245892602383,34056438714000184566970649227,
    38699054157654196496352021223,42877366491813344512187599659,46591356845458442309184883551,49995786612967220350016916351,53090655794339679184439479183,56030688005020558768722545547,
    58661178519029924725203078011,61136869850505198775264316251,63303019494533457134351747887,65314351057338320621272959735,67016140932695041967624850095,68717874121204972454686624351,
    69955304227891282688142674431,205605681713059380373965400172595595,226618545133172388824080536406804727,1999435911681840005060588773,2774055176788833080627885605,4322386994083278889257924325,
    6024856881030692727082121061,8190949847452420213654779813,10666225601445947848441755493,13295941647305960185670170277,1250053534288664033074137871451354530748348405747799,1507141498106979398651671445493995223156109536006463,
    1717461253409151937207022892240983556162197713588687,10479678004268189062153354279762656527371502744506955,82354734191718282986153322248338647627539326847261367,76747518276814447572144039469897845324595567383,71323741312208954921137862250102486274927,69455345575608390796122169465627944326075,
    67246501237437979305788522809445445800955,65037989165701694833577410496972772414515] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase102 : Segment quarter 102 0 512 148947 :=
  certificate 102 512 148947 [
    62149078452736212011381394969817881547875,59597957743371984746427345353454350505091,56706222278948301837539875321264701871251,53643847109708578673481858758406026040475,48533065949646743519230046438631412883,41795453478097664407340223611,
    39474107972727109192316685403,3187757368331018129614287993407942733345026027131947,2966042645899797643121653913352862887237927128404975,2744236557304612391592084284806358648214705102787499,2534076787572994462929860430653373512470417023275863,2300487252804790857730791869243977118323058855908087,
    2066874792862355057011963970069257841439015160582795,1833239273927605898930750925566182434507259879068171,1622964432266373509601231358222336794498949060792683,9802200477417738259756659929124939,16067102096242581079099861413,13592430795989530821283408549,
    11272199778397608178392624037,9106106802788536354619943973,6939711614135276697852537957,5082196972375540945395182629,3533865127392962979497470885,2294716088428929234449885925,
    1519190119697822153030658469,697511923218516703229086328869,72164049619949779712260729627487258807,31063512792028069033636948068719,58814466608756282351667022315,56803191714354843900004043335,
    54482337353574526250382625423,52006664911568561378958379719,49221431892649649337979505391,46126619388905114025399716615,42722246308246505643291347723,39008293742761147539852331775,
    34830019196762865117548972767,30032661257424932589873728167,24151954612637850123196205655,16568853657219454406310300135,378777255506246175035,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    408,224321579958351,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,1587743555024951120054,22759196215405365633295354219,29259005189120525965609339419,34520704035336435236822256275,
    39163319478990446066557749999,43186870418771864169543240495,46900860772416962516296338271,50305271641235310591962942335,53400121923918465361194060687,56340154134597093695352146823,
    58970644648607585001983708023,61291574585705129139127749459,63457705340267456019567217447,65469036903071193606581553899,67170826769204542916011559587,68717798572560114977322207823,
    70109952294690040916408732139,205605647053156128564345946832603511,226618545133167961605502536876771547,1999435911681840005060588773,3083540195815536337453774373,4476827285985792388718327525,
    6334039677843879311734470437,8500132644247592399797647205,10975408398241120033510881061,13759866949011805454857500261,1285083990872311598131316233703941463805453958680703,1542194768352965057935104257633037657474050399146323,
    1752491687689333371424987048861564689823357788852703,10683463547418601564757185012184212622980852082184131159,81980590129438808045491212647703779114130715521784515,78224618567547162429667586278660381293429000805155,70983957466613876916625840577043677483895,68945254352478647717777300083629324211139,
    66906551197778608978309032152644491449347,64527897942581845602959675056403829888059] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase103 : Segment quarter 103 0 512 148959 :=
  certificate 103 512 148959 [
    61638821076116889666278970092614100522087,59087700346470243126266693135269920543879,56195798728537183581400235464212413093015,53133257385515577699205858477821694055579,46259737402065931348667565247566991,41176464532094426544893299831,
    23982007671788200306083307142220883,3141103451147627753086793434208109352715505731671079,2931035069886166969518758546373705763860077406917611,2720920994386906679800767158313354230836048085980067,2499069189255897655894137730126370114678086210687823,2265479654487692721469608685000966691485926312022767,
    2031867172241789460683570795429780739747758243549823,1798231653307040302602357750926409896680447423910395,1587933819561174674580567381954384046309784989602135,18232590608923830637872375973,15758221530920326401151789541,13283550230667276693091183397,
    10963016972397077805222390757,8642181501082691085432613989,6630528817340104512783412389,4927756680473026896178965605,3379122613258917308768611301,2139973565071511526866250469,
    1519190110492463964929517989,697357501834526865830598436901,61509471678043518223304305650713774303,30984323315142337925882980059527,58659799652490466744913234427,56648505868621970914695449171,
    54327632618375721786426067611,51851941286902699536514124495,49066708258760415458613332723,45971895764238126282981509899,42412761279979541301252164367,38698808714493056748150491903,
    34365772774117044962685717211,29568395936088682469845076643,23532946786389801019142507087,15640304134303269374375922139,194291794872545937699,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    504,16912728147,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,1735333281209648943422,23378241839033148767840209283,29723270519681274572222597675,34984969356672685356850907807,
    39627565901636266771243928307,43651116841417684874162277175,47210345800685052758242364259,50614756669503400833908968319,53709588062719498224585280395,56494877768487453474558053251,
    59125349393030887952457730927,61446279330128432089601739599,63612410075466260483523775263,65623722748804066591890148063,67325493725471483872983485079,68872465519602558547288296003,
    70109857847355879923541576155,115903897511627217733289368960639420767,442614345963282645451663621966007,2154178425815884576277787877,3238282709949581457353045541,4786312305012496195300062885,
    6643222474639051496803596069,8964057945971451517738645285,11284591195036292218580006629,7282579107075876722730315740709,1320137305722511242644429533423923947764000658428063,1565533211837966728869578014253548478528052309660003,
    1775852944833949548427422565145864605608771298202095,10659635270403844750026273988397117877630259048957022819,81608455810316624611884322259647316266289864276712143,77859600035450321165605185605819718248668029655855,70644007447236916193978612527926058652547,68605304333101686993949479850775621178315,
    66396459994931265832209276277559724971019,64017640565952629408949524617052959970367] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase104 : Segment quarter 104 0 512 148983 :=
  certificate 104 512 148983 [
    61128563699487663800862838633963429925995,58577276816341544146366448700736714871943,55685375178126074996667151961312287986839,52282551468173607787882002928136386516123,44383223782079699108930654540943,40712218100225233253663607927,
    12191491780658913755815886548501721648207,3106141524759417142441473315111456951108356514976799,2896050307532152128613137302991350187367929788732387,2685913396072530802472416180577889778226116191556507,2464061590938799519630419244683198376943139613250371,2230472056170594585205890199557794953750979680998115,
    1996836737958885770126387869703390813231175342887535,1763201174419923956043490122534953400791071337746923,1552903117650274115727503815551562227151381830799683,17923710034378203923069561125,15294598451464027150912809573,12819624919738059388122786725,
    10499091670691233085790841957,8332998704287518900363488485,6321043789090028670420610277,4618271661446323090670939301,3069939816463745673455299621,1985231050937466406966979365,
    1364447605581791430567127525,357047156996156327466927638472741,50875662922333455710284602982569625859,60516350912999293617422436763,58659875210357570359225616907,56493820032112469966241630815,
    54172927883175791422629776035,51542494046792096638288333527,48757242129182754632144030459,45662429625437093419590290191,42103276251711451059373247247,38389304796759035027623578367,
    34056268847158524755574295255,28949388109842885715427986075,22913901171986517470828104263,14557012097254165671131253199,26975333091591,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    4653212,8322596947,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,1864471758621229257110,24152011078105672408343677335,30342297244618627191779068471,35449215788543003998298737319,
    39937069828594786978355383035,43960601878910273052937063227,47674573333863815534617889639,50924222808305559597274139519,54019054201520531087976500107,56804325008599182822513609599,
    59280054128231944216295082859,61600984065328362453465140039,63767095921200259368806320915,65623666080402894456225762007,67325437066292558424022813323,68872389970957701069923879475,
    387099784709533279672124541387,115903877229217612015727723705509595467,864481144459536417454446561419,2308618699271654002028573925,3392722992628722921032381925,5095495101825682229122856613,
    6952405271452238081455945445,9273240742766623702807770853,11748516505965509524622145189,7619296120809696294197681535317477,1355190598269243432287700613167599540379591525142715,1600586482081231458445639103600756531563223155741043,
    1799191366018206020831272870745942192344146145513979,10611908541451416091395627911884216270882697687924511347,81236686866603773987093873734160462140605994741373659,75678476452671184789238343033551363014710205239,70133916244389582719285413569874689823627,68095213130264257039570563934923445375955,
    66056343822054831993896766608002430440467,63677524372783872776445672082835584816195] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase105 : Segment quarter 105 0 512 149045 :=
  certificate 105 512 149045 [
    60618140169358964820962017738677954417775,58067019419429908676117478173650438919307,55174951627714956740526935080557742331035,51431679377039861308333470335004489028763,42569279394792482069682556043,40402714173266713046619229299,
    6280610325952140079828127069357423207074794571,3059464771610222540851045402046375615170244658205719,2861065567481604747772190439169174714195202526057435,2650905797755432666211233305820479468544411078136719,2429031178959363286539227277836359268766454175077179,2195441621890413153584074781539112024093850959581911,
    1961829117338320173797994695063618275404362921316963,1728170695532807606891009056591234580189192382190043,2895115070754423622744266140687364551883657519,17460086954903890825150654885,14985415654668854966917425893,12510744354415805258856819685,
    10190211105350964009333320869,8023815898268974678439554341,6011860983071484448496708901,4309088864651151454283885797,2915197302329700002726472741,1830488536821435684503448357,
    1364447605581790880811280869,182808188947873461430746619933124645,8329997674065924740821355804748433695,60361683965956850597346347439,58505189364625823273890974235,56339115296913665502352214639,
    54018242037442918437254073007,51387789302368794237570157279,48447775990381722318508657411,45352944597170129077551106835,41793791223443360817427254035,37925058374113214872760355583,
    33592003525822274635612752595,28485122788506635595399334551,22294874447050290751178508863,13473701170738004589398854079,18178367359207,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    4915420,770119,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,16723633655109272970221160575,24771056701733455542888532395,30806562565956003761470409283,35913481109879254118327388847,
    40401316260465105619803179779,44270105796644295323286866751,47984058362133031676470758247,51233707836573649839220165503,54173777835410891417072438151,56959048642489542601786624891,
    59589501377565919701131463523,61910412415973033873110076223,63921781766933132354114915083,65778351926135767441534356171,67480104022559499930683443839,69027038028534213161242036771,
    545710738915394781608830568887,115924621064877684439755954390697265459,943709306973800755047990511695,2463361213387684174736258277,3702208011655426177858303461,5404980130075758072559367845,
    7261890299702313923818747621,9582423539561796437632710309,12057699302760681709691270757,7862528591551084494838925894448549,1378529041756967362162612479745909984617945624056019,1635616916364135154197654498396619787246899628446083,
    1834221800298386125821241242450355274257882249073163,21128363624992399700027830674109053308530287917492736639,80862177428893188166132383447233777919734650374363879,76947053628996572598633461228939318675762881272643,69793966225012631669225333495489207079827,67755263110877392796608475819835623674843,
    65546252598925088915551896663053856904215,63167266996164550431343247768581790766155] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase106 : Segment quarter 106 0 512 149051 :=
  certificate 106 512 149051 [
    60278023955907798583625326699043613217907,57556595869018790421158429937384280921231,54494386893843369252655607356839616025755,49031587334908982728369580776120128667,42105032953701041541993172107,39938467750620892342000159855,
    6191668596934823902196885364544750008670325831,3024480031559673830779567452107870779387446562460691,2826057969167228873042523501386885503903760280294355,2615921057704886611999598187112117384312083093984135,2394023580642265147681895664326230175569252819407663,2160434023570592755788840359120819475234202051842763,
    1926798660757393543645555826024207251753803935584855,1704832229744338481081622477593799386286636205347275,2828299943462241396360384484062575789389222167,16996463884670963612840192485,14521792575212555717752187749,12046819043486587953888423013,
    9881028299332419787409419557,7714633101473802493370428773,5702678186258297864918101349,3999906067837964870705311013,2606014505534528367413161061,1676048254142294220824079205,
    1364447596358418843956472293,182808233513714882045504792780105765,8309241159423969365488142580989053243,60207017009692160890499434947,58350503518892950288582380075,56184429451180792517043620475,
    53863537302242988073457781431,51233065677702931845302979303,48293052365714734026334604039,45043478458367970864008891159,41484306195175270575481228051,37615573336620626694052711163,
    33127757103176454480749529807,27866114953036340904153516687,21521105217201139697352804915,12235647739311170423481141679,1804483,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    38119899174,55,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,17652183205696702761674574007,25390083426670808712267991483,31425570401426299002539182671,36377746431215504788111854263,
    40710820187423625826914601735,44734333339047556036356934463,48293543390401121918416816999,51543173975374682702678494079,54483243964988552243608882051,57268495882600146049835371383,
    59744206112765850064994896735,62065117151171838337066666807,64076467612667131789153274623,65933018882401583048355252927,67634770969601943500649564783,69026962479889356233566292499,
    360533476603776008766759836322211,115924590641263276305919453055760484631,1843182240183204599703106469,2618103727521729295709271269,3856950535012843884368197093,5559420421978272121775584869,
    7725815601408158643250263717,9891606345580340659556611749,12521624613689898465977562661,4249752931288835224833305744285507417445,1413582312002954350676576687486291891156569456152811,1658978173508751331200090014681215139203070160769427,
    1857560221479919007465579826008028270704469326139927,21032723049206037873920514363863598822391562129954542219,80490773860589670277456078322085309132296771287128819,74787143649314165945686383558767795370335247179,69454016205635670946578104883352915350431,67415313091500432073961247207699331945443,
    65206302559265718588071829545431846130719,62827316956495276583549473506631656477775] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase107 : Segment quarter 107 0 512 149114 :=
  certificate 107 512 149114 [
    59767766579288466567116344904806434542711,57046172338890081768670459941329289974927,53813822159961878244469997153872216560795,47702338987389821000355289860282782871,41640786512608475664219933831,39628944934196440656240741483,
    3199563628166374580103654503922902598730394424480831,2989495269208381251407997446901387908923348613600267,2791073229116681489602892907247660048943880216777675,2580913459387788475738415312354411926725215807607679,2359015982327889270353544686590470575018974346416931,2125403589290411324167024941101841397671893977600703,
    1891768226474489850489689169829651904228615772541511,1669801728556476933395982968914200693873021199978939,2783785561368564438558760047166600818311958783,16687281078670433240743668325,14057867264301352811293305765,11737636246709430167328746661,
    9417102997644589466487352677,7405450304678629758545489317,5548237903597170251066142117,3845163544498561562704899365,2451271991400482696684301413,1676048254142293672141974373,
    1364447596358418845030214117,82964009339851098180462860222155737215,16229012363716998056913141605583191,60207092567560390404785736151,58195817673161203753003584055,56029743605447919531735026311,
    53554090062132385175231990467,50923618437591203047170312943,47983586226914827612673182475,44733993439324378558891592475,41174821166907180333535202067,37151326913975932439096331003,
    32663491781841330260694829775,27401849631700090784124865163,20902059593574483562360703531,10997556519727975363707210143,1378455,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    33825062998,27,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,6046424,18580732737837387379839568095,26163852665743331802948504011,31889854612228480601215830619,36841992863085823429559683775,
    41175066610069445981777857291,45043837256782704206613580611,48603028418669212710118656875,51852658994419400907702635391,54792710103789584557244255103,57423219516490506378797058931,
    59898910847965780428925406039,62219821886371769250618772271,64231153458400004774461868791,66087704728134456033663847091,67634695420957086023285148259,69026868032554069340859402755,
    184593110315408073333837933156796815,226415721022629057430963352609507579,1843182249406576636557882277,2772846241655773866926437605,4166133322602657882409924005,5868603209550071721307862629,
    8034998398203330828319389285,10355531647286185378988127845,12830807410467056802293052901,4334741095375774904638383678513329468709,1448612768586603244959215223968989723436372723732735,1694008607791655026949570108427737663535581873901987,
    1880921478624536516292159556475614904562208426758695,20937129287143996805958348905551784534809902334484222615,80116081735196196165112752636215601055042875744951035,74430854442367813499468523101029430790128081751,69114066186258710223930300373414240064423,66905221868370688995616377825700711830507,
    64696045202918902327487960694464544609319,62317059579866050718132766150178635879507] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase108 : Segment quarter 108 0 512 149166 :=
  certificate 108 512 149166 [
    59257509202659240700519621825438352643195,56365773758517977066689802673545769260179,53133257426080387236283809927202593805467,45610759677187696819545630125069463,41176540080739282922746023043,23658757078309468188706195867143271,
    3152886875017178646689082686008428926878740431868987,2954510529157833870567050892564222257130874481316871,2756065630802305612277077540197957024387189772850115,2545883047411074501582590543579154554841463261664115,2335700397109438357435455679809029101476459547824923,2090395990973314514535153501973234655585536564236979,
    1856760605853924256759979725657749639505229260493371,1634771227368616717534487674417593859892095776985515,5182209842827987962232068164564012667111,16223657999214133991578462949,13748986698961084283517824037,11428755672145789052942708005,
    9107920200849416732736155045,7096267507883457573476363749,5238752875347094407629598181,3535980756908747014907325797,2296529477284451975294512293,1521305740008248551168961381,
    698595120753035526166288853477,82943257898287424387058220659844860083,31618109967406277050762068216175,60052425611294574798031981031,58041131836651702804549765703,55875038870247989167938734739,
    53399385317709082224758000331,50768894803701969167871281911,47828862602247839320499129107,44424508411056288316945566495,40865336138639090091589176083,36841822996240784268906793719,
    32199245349971011619314174663,26782822915987236651220077187,20128290363726458408441874975,9449980281100063198286580111,690263,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    23087513710,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,11289848,19509282279200318134885320963,26782879390680684972327930331,32354119942789229207761947235,37306258184420947649614383815,
    41484570537027966188889312019,45353322285050794448626748231,48912513446937302952131791723,52007382628309761236798573439,54947433737679944886273084287,57732666756601109277089991535,
    60053615592389083379399428943,62374507732105768135901317923,64385858193598809238351317739,66242390573867329018972441255,67789362367999529593184127571,69181516099353953469032303091,
    205402827908856157745670679592733051,226415721022624335064480173726648543,1997924754317249170920272805,2927286524334915330605774053,4475618350852733176090621349,6178088237818161962180113957,
    8344181194998503014462256741,10664714444081357564057286181,13294430480717997864430892453,2284636833950166943641937998397652880651429,1483666061133334102775806478844206889205651352981779,1729039042071836461167534265199434524613369044079027,
    1904259899806069397936498140033583048878790518149683,20841488711357634977192576603736346891988205401205805731,79554317400202588511612493605598473533612561029044999,74074391010849597533995946954829159941607005023,68604141136910849863721214391314125755311,66565105695494255157303868156212136776691,
    64185953979799062768276206273126649730091,61806802203246728373030341272974888440923] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase109 : Segment quarter 109 0 512 149181 :=
  certificate 109 512 149181 [
    58747085652248132116967129943255638873215,55855350208096955291416470832061745337491,52282551488456017392714841433622105527451,43907912788213245706843435799703,40867036163004134752489344131,12149372030861157927400244038762410183779,
    3117902134969352198151655974245796508964001777751095,2919502953144203191771858667050237505222528397054975,2721058054785952677140130625557917661831413403358139,2522567462192623588667037147634295088898839274689387,2300669962829258255041636046706219075626391106753295,2055365556690410823977970576246845017299329848840871,
    1821730149270275365073489618442761345891790219514411,1599740726178032910913480658181108750165675886350747,5054770103671409819557570675855746306247,15760034928981207327950072677,13285061388049881377058909349,10964830370439944334584900965,
    8798737394830872510812220901,6787084711088285388407238181,4929570078551922222560472613,3381238233569344256662728101,2142089194605309961859361957,1521305730802890363067820901,
    698595441873956361302163352037,72309449143812884356976689410038843615,31618148653035386741388307319175,59897739774786199749552114171,58041188495829502353603562067,55720334135049184703982176927,
    53244680582509151860894599895,50459447563590239819982834431,47519396463446807006863756055,44115042272254129553647536927,40555832220903942471155452695,36377576564371592077188762359,
    31734980028635887948948179651,26318557585426488044606884475,19354502235189129739087383059,7592881253717817107005540731,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    13691174943,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,14960216,20283070416963272290377206047,27401906115618037591951542763,32973127769036151862220098159,37770504616291266291062180559,
    41948816959673786893575490327,45662807313318884690572774219,49221998475205393194077817707,52316848767111920000163744635,55256899867257605712809528187,57887390390491469606118787943,
    60363062832499686277625219911,62529212467304572599857875739,64540544039331682223659911907,66242315025223597991337790107,67789286819354672665642633799,69181421652018666576258304479,
    105166230143463887839113831170898446695,442218205122377123459137506920635,1997924754317249719602344869,3082029038450946051995563237,4630058642755247225306838437,6487271034613334148322981349,
    8653364001035061634895640101,10973897240876530298882225637,13603613286736542636110607717,2406327052655341215577681060298330472904029285,1518696495416237798527822183276195981951785721172263,1752400299219174897105337289040325709841609604239811,
    1927598320987602279580837033227381594122292146737727,21243844318564340222078764711100551002016544459721571834543,79182913831899070508695516387883151674912506518182675,73717927600588655047331780897761609762755156843,68264191117533889141073985779177834058679,66055014492646921682610669198160767947771,
    63845837786630306135772353738978027574323,61296544826617512179020766731357615494239] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase110 : Segment quarter 110 0 512 149213 :=
  certificate 110 512 149213 [
    58236828275618896580143865106750581281923,55174785474225367803544567210541269030039,50921255867223272822802932513254914888863,42259851025702189727455644819,40557532236045614545377889407,6280828234298816054508376408716850580858965087,
    3071225381820157593967615242447652199687251392435247,2884518213093655810930911803378882611596450394838007,2686050478772323327572934185110626105046417888023475,2487559863875525452403318662191123639394268828930915,2265662386812905314714927574882924270759756055614211,2032049949171214709933109998661976308867657316209307,
    1786699692686626473386999511227477616142795640443423,1564710202686703905759315199057333181536072436519303,9479108011426756338385324877385895,15450852122962662557344066533,12976180822709612849283460325,10655647564439413961414667749,
    8489554598035700325743095397,6477901914293113203338079845,4620387281738735638981864997,3072055445997544107374636453,1987346671247892804031540453,1521305730802890363067820965,
    357680982296344229143979418216933,51041816421823495155874153998387792127,61599548521160982050844117403,59897815323429931327009720843,57886502650096629368362109539,55565648289316311718673582759,
    53089956957843290018517453535,50304723929701005940616661763,47209930324645774143472536347,43805557243987165761364167459,40246347192635852229209426711,36068072646636443906999225075,
    31270733596765569307567491775,25699530869713633911634987635,18425952721497442643981765127,5116755529071713306165938539,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    6174916655,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,149687063814652,21056858554726226445869058363,27866190335644718226901436923,33437393099595774568859372155,38080008543249786498240744151,
    42258320886632306550931098395,45972311240277404897684196171,49531464614007551957442988907,52626314905912952863554964347,55411604611682034013501688695,58042095125691399969982221155,
    60517767567699616641488620355,62683898322261943521928088339,64695210995598623180698946263,66397000861731972490061843087,67943953775620487722640607799,386326091028330110896125544911,
    105166209861054282121552185950128392527,863707431888866191299825682575,2152365036978376235016352677,3391514066719036293941556389,4939543661781951031888573797,6796453831408506333392106981,
    8962546797830233819964765669,11437822551805747055168517541,14067538597665759392396932389,2473142431202745600737858004713476055911887909,1553749787962969985569873921866829592725148370637115,1787430733499356333919449875079436385219846490952143,
    1950936719871113550857915767872916218551847771804239,41300789446676689487944804163421887825338536306536192699,78808039018779152086629740989384796711539047505926943,73183058207482194095488945318657050179950254963,67754099914686555666380210360374128251839,65715064452987551356311193701256168477699,
    63335746583782972659897986699388190987319,60786287449988286313604059374904594928739] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase111 : Segment quarter 111 0 512 149244 :=
  certificate 111 512 149244 [
    57726404725207787995410781040900502754439,54664361944086765302148871089389168661655,47868553373705830060677251646537077915,41950347089520296933800578195,40248028327533838961731832955,3246308978421412493594287144644032349121778225812571,
    3036240641769608883898672593860719550159275316417579,2849510614779279933605096436329179587039759984464879,2662734893556594673592748296722653344646974904439723,2452552287861896102833586920392259896354451260379991,2230654788495807178451209089439457385119647285220087,1997019514888311019375926763450281413100826337940107,
    1751669236100255322767677197504943636567733653639695,1541371669990554666484788259866852786210849250414967,9236035994344772405306406699241599,14987229043506363308178861093,12512255511798409942824545637,10191722262733569241983151653,
    8180371801240527590918155941,6168416886043037360975277733,4310902253488659796619062885,2917312922640126400864775653,1832604157131862082641751269,1366563225892217278949583781,
    183092142682362363748548686903536101,8475379450823042271077211065849727263,61599624079029211015307528623,59743129477698184241675078171,57731816804363756932809329263,55410943554116381354877291187,
    52780509717732687120291662567,49995257800123345663903173387,46900464195066987966785096479,43650814720629748053847640867,39782100769991157974320155411,35603826214767251715281226483,
    30806468275430445087512824507,25080504144777407192052468331,17652164592958988074720397819,507917980319190419795,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,88,
    639027,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,171679446082268,21830646683265808014683179347,28485198171116139367877085707,33901658420932024688888023683,38544273864586036068446472927,
    42722548419812195776969313055,46436538773456167673992645455,49686207137363843765119781739,52935799934179917205527038839,55721070741259694840038099827,58351542375025374905129896795,
    60672472302899547555107867451,62838584167994816507303824139,64695154327197451594790374091,66551667817998913996789549695,67943859328286327279596341799,544782302720057568261614406075,
    105166184508042275195925311003792853303,863707431888866191299825682511,2307107551112421355989365669,3545954349398177757620892837,5248726458595137065711367525,7105636628221692916970714533,
    9426472099536078539396281765,11747005348600919240237643109,14531463899371604661584262309,1331692213820623400807303222913384495875576304111707,1577088209147226457976259838000962872481953534775627,1810769154683612803727151751411805009749609482260959,
    1974275141052646432499719050381248483612102897111643,41109414758988026274710316595426895696346231181778295495,78437000825884966799057720975802685427778933665471271,72826769000535841649271723561562024804872330111,67414149895309594943732981748237836522439,65204973250140217880437403122487388345351,
    62825489207163659986202119302236514096191,60276030073359060448187351455501654463591] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase112 : Segment quarter 112 0 512 149272 :=
  certificate 112 512 149272 [
    57046006165118092898262385254831691207815,53813656026754708582545279601202854827163,45610799291271318017259760809940123,41486100666875602129088318607,24064088976815837877233072208153719,3199632225274938821711231263553858908848177249522771,
    3001255901719061503057725730038544365252091431228451,2814503038765649257403517338881856754458130300179431,2627727317540241735859652952815200167825950336783263,2429236702643445189918033214811274881579762709533519,2195624354212903487894026163713067458603064384557807,1961989080608129585155427614963728210375456011948671,
    1728330770314509785124189212482660529586513956114943,1506341124193035944929264334306934841638531126727011,8992963982098491463018579021303879,14678046246711191123109702821,12203374946458141415049096613,9882841697393300165525597797,
    7716446499534682871486639845,5859234089247865175906152165,4156461961604160144838586021,2762570408506081279891729893,1677861652221188998523514085,1366563225892217278949583781,
    183092182296438904278842138205383141,8475392123612808059471266899024660795,61444957122764521858283506115,59588462521432369184609995307,57577130958630883947500735099,55256238818916450991013890751,
    52625804973309384719506377455,49840534175456357371729152787,46745721671710696159175412515,43186587187450985277539224359,39472615732498569795545402131,35139579792121431560417970927,
    30342202954094194967484172983,24461477419840055122318953059,16723615060820556905838119407,388001753992830748991,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,280,
    43,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,1587743555024951054510,22604434811804263683590457707,29104224896053491987433556503,34365904852802343880158775951,39008520296455228809987427043,
    43032052346769589534418078499,46746023801724257916005780307,49995692165631934006998698859,53090523558846904948012354423,55875794375148928719404272495,58506247110226431718655986519,
    60827177047322849955826043699,62993288903194746871100115711,64849840172930324580098968255,66551592269354057069248055923,68098526284552142336594315799,319493298092738299700717845023143,
    115799975515408411440499410941048342811,1686928577889927381372990053,2461850065246465927206532005,3855439368424881014446814373,5557909255390309251854202149,7415121656471768760407258533,
    9735654896331250724465407333,12210930659530136546279781669,14840344473917230826631296101,1355053493271430626042847632903789004397500471087239,1612141479390491187552320927348171213747500532568415,1845799566663047710186496672246605725156911160562159,
    1997613562234179314144057633939216627928684988502631,40918414307073517039207821048858534385678520299191048915,78061943325060371380303203837377980641515157333973811,72470305569017625683798506353535173282207439751,66904058692472174660760622749419058336719,64694882027020378322406240321935624246287,
    62315397984033907236450692440185789846595,59765772696729834582770643536098680444011] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase113 : Segment quarter 113 0 512 149305 :=
  certificate 113 512 149305 [
    56535582614697071121807885331877952590987,52962950109402844823494290673037789566107,43907970816654893052190608561307,41331339254051126493261139087,12319430543279527947028074101889145506935,3152955494426488089425966008157964249563266535068751,
    2966248348008898281728524463252699556291467516908575,2779495462752018578608325113367576854644622042993635,2592719719225865858533837585765201707098520049783703,2394206268363263758296217796943707967604838786667331,2172308768994453901607784512580085074567177363165923,1926981482288309187360192883060130692230374654481011,
    1693300313730860896033847534535085762007946928001523,1471310511490560698071963960147571815496117365018959,16843836981623972303394892773,14214423167254891873944464677,11894192140439596644443090469,9573658891374755943601696421,
    7407263702739510686417481509,5550051292434678592327544613,3847279174014345598114754213,2453387611710909094822637093,1678163874452720069206568229,1366563216668845243168517029,
    83109391116605797859079486224890841211,16553525984958080757979555302459731,61445032680632750822746917335,59588519189833540770585709111,57422426223432079483611286151,55101534074493148590295714503,
    52471081348642396427399432951,49531086926122382436581444375,46436255532909663295784192807,42877102159182895035593198375,39163111814764547525262674707,34830056975696979874725694187,
    29877937632757944847455521455,23842450694902702502762515035,15795065537905497773810616803,194291795422368893223,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,344,
    19,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,1735331029409700974902,23378222949566090839529589119,29568490226614240594046814755,34830170174138594000187427479,39318024214190376980244105963,
    43341556264504737704607648551,47055508829993474057858648915,50305158304434092770363870059,53399989697647937811403574131,56185241615260658067292752747,58660951845426362082519386959,
    60981862893056848841108589355,63147974748927619856475818743,65004526018663197565407562419,66706259216396500639147068003,68098431837216855993576098311,184349726351900799750494048673925523,
    226172330857355939758545415371311359,1841671082800599915735380581,2616592579380511048179544997,4009879660327394513907184741,5867394283658399492726486309,7879046958177613479838774629,
    10044837693126423459290346853,12520113456325308731348907237,7835783562195932512135643034661,1390083972158546975197864000048260008238673267232935,1647171913673394883304336322295150485148566175945071,1869160823807665219013076712048086452907890339123707,
    2009259970317064975038915168102572886217729425937011,40726946083291215015468922407291559885721370016686971615,77687068511940452802458380240092931701704894472592187,71935436175900790279443402354712954321630534543,66564108652802900814146864210383985349595,64354765854134040964960039230896581579799,
    61975281790865160274172229304482051036235,59255515320100608717353935616695706457199] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase114 : Segment quarter 114 0 512 149352 :=
  certificate 114 512 149352 [
    55855017901107902910175376569926572414095,51771961804847632996146511608390486267035,42414650199014034397415345307,41021854225781910351341161611,6347643612856607563725391901725315420972616819,3106278741280014414949296999000243446247445359400011,
    2919571594859702348316487637053377662222969263920151,2744487886738387899813132887853592102736275925177307,2557712143209514250028738336409746982881453134058383,2359198692346912147194970118169428265535139554988859,2137278334714272469985969094712223012687074087506647,1891951025707382557207754323505434053789346068861543,
    1658269834843744546878831476875920303948143290847715,1436279809579658807394756179561168130325042036314427,16379911670712769946691791909,13905240370459719688875339109,11430266838751766323521056357,9264476094597598157042020133,
    7098080896720966464493580133,5240868495639506406184677221,3692536650674942839870156517,2298645097576863973849591333,1523421360318674949307297061,699678318287536335253663968165,
    83109408863714203415474348957155707059,32251925633892768667759021082987,61290365724366935765816084967,59433833344100667785277114951,57267740377698080598328740499,54792086834383671592043875023,
    52161634108531793529173641983,49376363292232022107619756827,46126770504641573603661122347,42567617130914804793647205159,38698865392118727370466560787,34365810543827787133251848935,
    29258929806511022193131588267,23223423969965350433028966995,14711773500855268170659072467,26975400233227,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,2031708,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,1864471758621229257110,23997249674504570458638813587,30187516951550467313696442927,35294435495474844120216111775,39782270646059569721785060079,
    43805783797684626380890016555,47364993858261564299804707667,50614643332701057112403053419,53554694442072366661851548527,56339965249149892496414706531,58970399094760337567355767627,
    61136567628255653305065147171,63302660594660492841784412907,65159192974930139072135301799,66706183667751643161782651479,68253079904016739571993217527,205159443945344161219664648137967999,
    226172330857351217392062202128713955,1841368860569068295296479845,2925775366952310647711789989,4319364679354098320488952933,6021834566319526557896373477,8188229754972785664907900197,
    10354020499144967681214248229,12984038758013139052270941349,8267066196515304269849059367056357,1425137264705279164841135079640819873367251115053251,1682202347956297247229671892373671617968880038646143,1904191258087846653231040559334773492675810336444939,
    2032598391495876926975882029019527517028566912438915,41508808326518334317774790929721961095181994775282776842987,77128958109467911941356289805868488715492707874511687,69901340570686107727278096133015134274001819,66054017449965470858587357236764351632351,63844674631004288214028020748197165536287,
    61465190567735407523239634360961645646927,58745257923188973248285557836295434572915] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase115 : Segment quarter 115 0 512 149385 :=
  certificate 115 512 149385 [
    55344760504186354248205566083607672263823,47702420206159921982546811552743494811,42105146272055513640615021723,40867092822181933751720152203,3281339479611996302811442899784351969815557298132079,3071294023530210903413512792998370088984556072735815,
    2884564018846071669521295411539392910314623179691027,2709480288424012022487317520803593930274406128423891,2534373722030702300690455205960957773079220943524743,2324168258066730715575690001351202082911397538009903,2102247900434091035770540548626582727567707754205899,1856920591424478864054422659177736219079090587112023,
    1623239355956628197726350410932201771576640487002579,2694974580567669356891723254187927094159675687,15916288600479842734381329573,13441617291003420439710100965,11121084041956593588696084197,8800550792891752887854690149,
    6788898099925794279424454565,4931383467389430563821875109,3383353853861756255217807141,2143902583460833252459802213,1523421360318674949307264293,699678639408457169839782685605,
    72454830920570001887232544705483098331,32251973986206069073989629593987,61135679878635188680481442295,59279147498367794800035629655,57113054531965207613020146335,54637382099183741228180474587,
    52006910474642559649874610951,49066897162654361830839126819,45817285485597981298476714799,42258113213180783073187433259,38389380354626139191691807503,33901564121181966978388626147,
    28794664485174772073102936739,22449654740117325279110138439,13628462574339107088926673351,18178367359211,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,140,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,16568872260732668957210773631,24616276408665295664873015719,30651782272887843883454892603,35758681927345162761663908519,40091774573019215828803324663,
    44115287724642020138338814767,47674478886529655091506547543,50924109471503215875768224619,53864160571650027488387992431,56649412489261621294614481759,59125103829960267931286309699,
    61291253473989652190280616727,63457346431169993790305340131,65159136315751213623107553947,66860850614794086731748739655,68252985456681453228975000035,105041617552907805578513362791260080491,
    441742833705827919985966074415295,1996111365479740829658870373,3080517881086355767611028325,4628547476167284354311713893,6331017363114698742965466341,8497412551767957849977025829,
    10817945800850812400645797093,13292919332576780166657012837,8429010572517057242105477805699941,1460167721291650315465528305249572604560062405120219,1717255640500307175336356123256303083942407637602703,1927529679272101793810746650751269213398513047409175,
    2055936812677409808620220612577200513439969617449615,80688954815166517666926089983828656035883634061139649271,76753900608643327156425737708220951725814212590541651,71044103351265728767172375881660064916402903971,65714067430578606615625269121607810454503,63334583407884448655996857947576681927715,
    60954933191106181657822927004577344525395,58234834393060274268384736941009925510263] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase116 : Segment quarter 116 0 512 149406 :=
  certificate 116 512 149406 [
    54494054586854297529782566779157442630803,45448579609182912161287425666290847,41795642354321491370332294295,24550233755810372634846968915823751,3234685584729349795594181910290448296141768343327851,3024594479022144330639993134487690366459937206178879,
    2849556442832439664096791131425994940540843684500491,2686164725506306308102386956758327476413622427521995,2499366123713604161830588600735087182749291705144187,2300852672851002058996820073161169519379733028836131,2067240302116992896910673633915702027662333605745343,1821890134840831301595928646363335502747785536967243,
    1588208877069511848573869654473492484089454104515011,2628159453275487130507841597274872788321308943,15607105794461297962701614373,13132434494208248255714717285,10657460962482280490777210661,8491367996096580702785564581,
    6479715303130622094355328997,4622200670576243980243267493,3228611339745724984072204069,1989462300781691239024619109,1523421351095302362696641829,358235569762602085068466421033893,
    51187198198578194539343156296746780927,62837469744766285090317601175,61135755436502292294793792011,59124461652636048264389724771,56958349796766403149130730155,54482677363983810864317074147,
    51697463234530830301919054603,48757431023853328967447939879,45507819346795822535178652467,41948628184912692831241407275,37925133931981444386979613455,33437298799846842758333926111,
    28175637760238545903276264091,21830609125714041180972812863,12390390253446341444495215031,1837255,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,44,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,17497421802096726162053597367,25390064537203750783957338551,31270790108358139124523665991,36222947248680286981718608559,40556020995665035983666580219,
    44424772752911236830014606131,47983963914797745333519682391,51233575610304248189403630443,54173626710451059802023398251,56804117233684924245088471899,59279808565160198295149710139,
    61445958209188456654237174543,63612032276902866775613934295,65313803262794783092980517519,66860775066149229254384323131,306014749804594515384081156563,105041594736434939443778294851965929811,
    862778972081695156229348903059,2150853879613785950631850597,3235260395220400888584041317,4783289999506687663385867301,6640502391382788983837750437,8806595357786502072974669029,
    11127128597645984585714922661,13756844634282624886088528933,4546752636135421829216236882343999992613,1495198177875297880520171366301407354377874150691059,1740594061684563647742742039541551802920665296834975,1962560113552283228026175506171098740316298811478567,
    5126356261765616451012830463874865748788015148877615771,78237687469462181618810592755574405855315745836604159,76378843107818731581892172371010143258853656529771355,70687639919747512800461824277849261149428226987,65203810053949390422796286763726655329263,62824326051537642065638377932173063328811,
    60444675814486868984127059044406961181783,57724577016431048401787437400889540187259] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase117 : Segment quarter 117 0 512 149509 :=
  certificate 117 512 149509 [
    53813489852962912672688653427321990976659,43908009492837538987308542563487,41640899840186320349385264279,23821651418567794185234239220714627,3176316863085719294835665006742890232768398979372135,2966225757375790239121964199715244782491958438138939,
    2802856876020905631261132084919171453223271895897091,2651157149492675629307194731244047576600114170303427,2476050560795899776673653821605693344465192132842355,2265822238570821956603000440058064345624485234938651,2032209867834089206353490708189016953240571385811635,1786859700557927608442596981884226792680522021999163,
    1564870411281042722764482765991047468841829202891187,2561300771169536594933206689376952884123439351,15143482715004999263292190117,12668811414751949005475737253,10348278165687108305708052325,8182185190078036481935372261,
    6170230274880545702236712997,4467760378691744329536532453,2919126311477635291881992037,1834719786647646118051606117,1523421351113316211450277157,183416656284293689899194679134841765,
    8641532950313081421518856902315067675,62837545293412268467655969199,60981069590770545209392073243,58969775806903175279081130607,56803645061566472785334438583,54327972628783880500453673707,
    51542739600641596422619990803,48602688509720409196693031723,45198334318528858193139469111,41639143156644602589228272427,37615630014246296766545890059,32973052367976524116886162139,
    27711372438902295783247612567,21056839895866016027053951539,10997575418418405328872638887,1378459,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,46,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    5784248,18425971343459657466922371295,26009091262141103403513842119,31735074319161446623040047699,36687193680550605623166405303,40865524922623556190778034943,
    44734257781179327071960664887,48293448943065835575465708375,51388299234972362381551635303,54328350344341420131052194663,56958840858351911987506711379,59434513300360129208768957235,
    61600644054922456089275534087,63611975617725067226560137931,65468489108526529628626422403,67015423132949113382557223467,543853866524720354914331101631,105041571918724132974466107710960978235,
    862778976804061639098994116691,2305596384524458484994241125,3544443182792200488116286309,5092472787096502210109666341,6949685188177961169980617893,9115778154581674258043794597,
    11591053908575201891757028453,14066027440301169657768276901,4674192938208108680790330172663753863909,1530251470422030067567293707292954170987599764754695,1775624495967467340896073394535945839548039439880623,1985898534733816109670514089879887464214731715285555,
    5102434174673063804119760854698595751255006295806939815,77863726094865594907212616284600481922780227475905291,75820732705346190720790081936779796738147499550841703,70152944751202530775394608418672648649081265075,64693718851111960468416794387122142516215,62484376011868358546438047316070765335599,
    59934418437857643118710351687953940583519,57044178436058943700987371753823430808703] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase118 : Segment quarter 118 0 512 149589 :=
  certificate 118 512 149589 [
    52622667742471973824315790813137199895703,42414687977947022155106389151,41486138436586343200075582615,12234692664236031264025680833857154550915,3117948163740110404444407642622756156167380621464675,36080117321200691726139255748303491160820979928522057989366835,
    12121708037822834071326155314877774906749669651680289541575844859,2616149573479044950509467204529311217983612473119671,2441020126518440603987206220930843248694791080481643,2230814662554469016276291968083653813341223055364879,2008871446652556324709151815146629283389279308878503,1763521257072925940104271654531130074157328833483311,
    1529839910093182504306839042227026820560471243198883,4800389078285431599174811433456134590687,14834602149682744584270376421,12359628617956776820406611749,10039095359686577932537819109,7873002393282864296866246693,
    5861047478067359118658105445,4158275359665040522954764325,2764686028816507678030065509,1834719777424273532514725541,1523421351113316211450277221,183376136030923084230161335463504805,
    8620776435671126046185925153515587895,62682897235835756376404953535,60826402634504729602638285355,58815089970392548430720469631,56494216710921801365689502399,54018525379449905565373106931,
    51233273471063936145906502427,48293222370919376883057658671,44888849290260767951260584759,41329639238909454968794549035,37151383582377104574827858699,32508787046641400446587275991,
    27092345713966069063665126031,20283051767328687357699459623,9449999179790493163452008851,723031,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    11289816,19354520875600341535331485951,26628117987079582472800111063,32199339649721069329746397791,36996716496975057308925823679,41329771345269376345641290503,
    45043761698914474692461497143,48602915081867994338830879575,51697784263239326723523709799,54637816473919080957588638563,57268288107685886922587278159,59589218044783431609487133487,
    61755329900655329074584128255,63766661463457940211868732095,65468413559882798600924662387,67015347575080884418093845019,319017938789003931482570289187247,105041538959810942235953866354066344223,
    1685115189070432888865222885,2460338898658503605967254053,3699185706149618194626179941,5401957815346577503790396389,7413610489883805889412133989,9579703456305533375984792677,
    11900236705370374076826154021,14529952741988999977616569189,2436700682831621760951910788856294178615909,1565281927005678961849932243775651715037009734275359,1810654930247648775114037551156232113534396314030527,2020928969013997543888477937015163628590459340853827,
    5078512293104178906882317969486389056362483679513875123,77489764720290786287876907276288720156802915415759639,75445492516816939572994754379132042827018099818175343,69796481319684324949888862772767729366839565243,64353768831725086552867557734283545416703,61974284788738615468092601473319808242743,
    59424327214717996518870030619267706295395,56533921059419814315256380792152544318595] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase119 : Segment quarter 119 0 512 149627 :=
  certificate 119 512 149627 [
    47203980039629096949353155990563787927,42259926555900300382264069279,41331395922451172179128585363,6303173046120980749882733147967913453731253375,8315131658031437909265241601870210896184811936247092315,67953474744294940451907462576026119232372414951005231,
    37785549066391766314062247815312054650842409184097440405756919,2581141975164669073183651837479313045521725462942639,2406012550502087663660497748956137280275973429924703,2207476241372934808000106028877521727387991088337667,1973841012369652631555820460152530394702268924334747,1728490800489277048417781547315846344408334254412319,
    1494809408902598695089683596723127896604004739944847,4672949336588600495886713655822057541827,14370676838753527279302012517,11895703307045573913947696997,9729912562891405747468693541,7563819596487692111797121125,
    5551864681272186933588979877,3849092562851854489131970597,2609943514682462557057019813,1679977263308242810051194533,1523421351113316211450244453,93888599394941024682237466558298802299,
    16837479736333870472866245727439187,62528230279569941319407012307,60826459302905901738369813047,58660385235193743966831020683,56339511975722996901732944587,53863820644248848751847017215,
    51078568735862879332313336607,47983756232118344019666438967,44579364261992677709314558779,40865411705730692192486132523,36841879664641956404571212551,32044521725305150326625733331,
    26473337887719146409274083975,19509263648013604275537087003,7747642657318919606533360003,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    14960216,20128309013363295690823338271,27247125822551004163531573735,32663604971057319449775082087,37460962928845375950306544327,41639256382760839174265015051,
    45353246736405937521018112827,48912400110134958680870062935,52007250402040359586982038375,54792521218343509258280799071,57422992842885817836273634123,59898665284894034507712924455,
    61910034635855259438447528691,63921328419724881718596471475,65623080506925242170890783335,67169995641879642096537012747,184106342385966229218775339468720539,205159754493465994510176876794628355,
    1839857693981105423227613413,2614779181319630670063333925,4008368493739432192667906853,5711140612159764087368971237,7722793286678978074481259557,9888886253100706110809732133,
    12209419502147531863385830373,14838833316552641092002607909,2561996877766982533078569429031196656233771557,1588620348189935431660170040278792165496203948495155,1833993351429181656758376444350030658742713604084175,2044267367894785227002193379188234079805329186722383,
    5054578651036606856407351404482329784338658603394044607,77116534274918815982159051500689327020626872983296803,74883362806413988414546523665659431966673277146110839,69261611926567479404328381410271659413778275267,63843677608595343474522688352216172270599,61464027412109399274082450470950231905339,
    58743928654628301421721635959098801591399,55853356325548236498791034087734151582855] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase120 : Segment quarter 120 0 512 149717 :=
  certificate 120 512 149717 [
    45124080823879490651846527685694619,42105184041766254711535176863,41331377023760742763786112147,3234640135826971397077867874169360858114015208215675,33644118015167758928241018915342261394615353028336852055,68514873703901004199215609153344783355680531400104999,
    72645605034876609295356751935225194717201550462088944623,2619190862114694543434211017068117620624435557201320871,2382696965283638079970404527241684726187539338171223,2172468643055837998368234899082809079194873752916727,1938810578089471197337856612866138791069904431551119,1693460343905628156731291440100562902889733006922259,
    1459778885411269689935518137599352327974401290113407,8669713059773036567673760935874723,14061494041976369493816077989,11586520510250401728878571429,9265987261185560479355072613,7254636799692519376972181733,
    5242681884477014747446112485,3694350039512451181131591781,2300458486414372315110993829,1679977254084870223440572069,779989678345524853420608253285,83254790640468902798943069780537985199,
    32885750967062874258133063256427,62528286947972238805289535975,60671773457173028753061218887,58505699389460870981522426519,56184807240523066537936653011,53709097019582986909402761991,
    50769102597062972918584773415,47674271203850254327543335739,44269879233724588017124346683,40555907778773297885348629291,36377633232772764212853213959,31580256403968900206597114575,
    25854311162781794339540535935,18735475519475149706275752463,5271516932671689905786915183,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    149687063814652,20902097151125123946341239095,27711410042577684248792795639,33282593907838311175341116019,37925209360714568691847498443,42103502805406659878884084495,
    45817474269584700297393670971,49067142633492376388386589527,52161974035930719916010867555,55101987347920044184910367579,57577697578086874100043877187,60053351130628033392995470111,
    62064720481588132423756122859,64076014265457754703905065639,65777747463191057227888757339,67169901194545481653492746747,184146872545275002540307373016877443,205159754493461272143693663552030947,
    1839857693981105972983427301,2769521695453675791036346917,4163111017078834951986213669,6020323408954936273511838629,8031976083492164659133608933,10198069049895878295878857701,
    12673344813076749169427936165,15302758618258485811434156773,2628855812462545090273680059160997919294976485,1623673640736667618702221778718014900912558598328643,1869023785712085349911707799344129547464908394303967,2079297802174966661220157226474625683437693679506011,
    5275182854032760379965655077185583636904458916072290996196043,76555318003060985426428495373185201196945785860430635,74512141925793358682242194412740739323978363078810499,68726742533461018452485545240871289472234167247,63333586405757913518962603791944294732815,60953936209262056126801526514327031190595,
    58233671277999075556304928039695827604587,55172957765448628209921798905382702814343] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase121 : Segment quarter 121 0 512 149715 :=
  certificate 121 512 149715 [
    43749572491733809447295863723163,41950422638165152212074433695,24064565738624647959378027623156879,8099835134381718972440571986277339267415289921056085111,66273115021072813973073382756044541139065986885983315,69076272663485289875050958111138603419087555589250083,
    71502910589703123815271391459858116473445275384650727,2583343081440773645052576081208919492023586283957427103,2347666553306924103218431638684023073153248380556107,2137438208772934305217438845440282664993061573366507,1903802979769650799542621880962541272960007412617855,1658429887321979265047336634085735631978916239872515,
    1436440375015865649191614339944590205297522430120299,8507770681105659028060255611162747,13597870962502055845067616037,11277639935686760614492500005,8956804464390388294285947045,6945454002897347191903056165,
    5087939361137611439445700837,3385167251922636633334018213,2146018203753245251014881253,1525234749174197689078148837,779989980576979757077901929829,72620984420060041037674190507588667611,
    32806561490177719892640735086975,62373619991706423748291594743,60517087611441281667726576215,58350994654262066517633010339,56030102505323136174073219807,53399649770249011974322195211,
    50614378963172612589623085867,47364805074272593501006924607,43960394205457623675152272187,40246422750504081743428651815,35913367911437639992865622787,31115991082633775986542414535,
    25390026951979612191108106871,17806925996560090574248249859,517141352356112337239,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    169480422695628,21675885279664705515155392847,28330436767515036868349266435,33746859238397933332224543355,38234713278450842762078096083,42413006723141807499384916755,
    46126959297853916439246539583,49376608772294535151751760727,52471440165508380192791464799,55256692092344472485535419223,57887144827420849584880257851,60208055865826837856952060695,
    62219406327321005409064717023,64075938716814023676270381723,65777671914546200300280121931,67324549252120867295081138663,104917004963589663357198274686520838511,400702645495104792526442576398527,
    1994600208115150544200626405,2924264209587720912009359909,4472293804668649498710045413,6329808437205012115874640805,8341461120965612538351186917,10507251855896408119293277093,
    12982225378417017697203385125,15766381697714785060599362149,1413308035091479192043107577954753240127304886685791,1658704075019571314454237173664994172278439869649239,1904077033654604880957145747155324179946521201676779,2102636223356499542864496119517308501194182322721387,
    10013979675977589087773663607687749872108811063265399511,76182270245393692107014787619843352955545768448334647,73949829527685741316708236437444829370198848096869259,68370279101932417892057321880076858798610783191,62823495182628170440617157949193371194387,60443678832632839932791376074976127751239,
    57723413881087440087236549696345602298991,54322418001606150755894594830863048545419] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase122 : Segment quarter 122 0 512 149788 :=
  certificate 122 512 149788 [
    42414706858190706397227551899,41950422638165151662318587035,12319514512534515255884335209737448000655,16391559496383601211205940381523381081004963350438089843,67022134253371243068263004681182643914687931436014671,69637488756958947610161138955172794033491675847433243,
    72063943995472115145968280769600355723625765161540575,2608635211366428914497420048343385595920704408969240257431,2324328132125391224172776785443104910588617571603267,2114099809892145295471876047618753124236362431894243,1868772545489469367920806463094678922849545131528819,1623399430738330373360846527021567917912126459351539,
    1401386970957240692682738157465864754684380345864539,8264540207689201833903361007652935,13288688165706883659998490469,10813714633980915896134725733,8647621658371844072362045669,6635968974629256951030739237,
    4778756573547797442477682981,3230424728583233875089420453,1991275689619200130041868261,1525536971405728759761202917,358790166904979642147268200820069,51332582510636512231054024559960738043,
    64075409848615274021246896535,62373695540351280675900197383,60362401765708408682418014819,58196308808528067632417573551,55875397770123205810209819367,53244926145583149582122126099,
    50304912833594952312842455859,47210062550916301693397240639,43650909177189533433206246207,39782176327859387488539380519,35449121488791819838002399999,30651725761297525866513763011,
    24616257722131587587012201067,16878376473645031992043637239,388001754542586595651,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    1569294558051916189870,22449673417426533220917447015,28949444602985332109418039827,34211124559734183452253227655,38698978599785966982132796123,42722491760634395678159702807,
    46436444326122006681192565567,49686093800561499493790944087,52780906304309413056182684511,55566158221921007412164987727,58041849562620779948743691063,60362741711560837291923311371,
    62374092173053878394440420055,64230624553322398174994434703,65932338861588643870179134011,305086313609257302036797852119,104916982145878857183177826437967825239,782622354482626547909966874771,
    1994600208097136145691144421,3233447006382892548396380709,4781778832918724792390742757,6638991234018198699453248357,8650643917760784723420312485,10971177157602252838724825957,
    13446150689346235003245523685,16075564503733329282523296293,1448361349941677507330760703444034240822418980475019,1693734531603218876912731495964700146125553521234279,1939107467937508576706625531417132030803959137210875,2137666657636680977079924665603243934218728008847991,
    10180994924865508051556794474610518762142860582617359749859,75808126183092428429891990527007927410109517941119807,73574589339156490002749268201886669045445965889641363,69463459520050622636799358473647830106831531809759,62313237826281363850258677933720999564315,59763446426042627622714242365490613654603,
    57043015320987851141180428911010902283379,53301570921076237040169569479279197754511] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase123 : Segment quarter 123 0 512 149822 :=
  certificate 123 512 149822 [
    42414706839743961224006241435,41950403748699220183670623387,6303086274138190158736586478020471312280390795,64593120673216464025069862705854146409472686779931759,67584263963774194247480422828803420302841310011694151,70198887716543233296381080392096820364389810827729943,
    72625160267329945764016540404929882426383217164622807,5168326206080869986371643139230528935313828518667578057615,2289320533808293085312909870883635086040251456361271,2079069375611965190481907985248529284121062972527319,1833742111206567003995470583531738264494521249731175,1588368974151959222738988912098577191303677734588903,
    1366356380555510644356060615357210179845259365355847,15454478900637679239866904229,12825065086250584410833252325,10504531837203757559819235493,8338438861576671887292887397,6326786177834084764887871845,
    4469271545297721599041139045,2920939709538515669998170341,1991275680395827543431213093,1525536971405728760834911973,183660045201983695206233093267844453,8786914727067780804987577725697313051,
    63920742901572830451347917227,62219009703842906177176144407,60207715919975536246865234543,58041604073329263168461015735,55565950520789230325440547571,52935478905471420783922350875,
    49995446694793919449451268919,46900596412114142930032069443,43341424148920317291353377599,39472672400900867831183772455,35139617561833299630890945275,30032717935050603212122720955,
    23997230997194234967455730275,15949826941506600823161358823,203515168008979515687,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    1716882032436666110262,23223442656499057411176728955,29413728823012012194612152863,34675389881070434122037693071,39163225031655159723606641375,43031995678368417948509506331,
    46745929354390096923138591555,49995559939363658257156115287,52935611048733841906630658907,55720862966345435712857148235,58196554297820710312674200367,60517446446759641755879869187,
    62528778018786751379749014219,64385291509589339681722174083,65932244423477854914233862699,463542525300984758852530899395,104916956794104790296691935137838582079,861850516996890885503510825043,
    2149040490776277609370448101,3388189520516937668295651813,5090961629731911375969350373,6948174030813370335840269157,8959826714555956908489438053,11280359954397425573549765413,
    13755333486141407187240907429,8468061456224031270115587584485,1471699815727424374204780084067952544425420462067883,1728764965883400311130695652736102147598923414344059,1962445889119041458350964114974805027250563427734027,2161005056517468660193640107625198657981786387747459,
    9893949470272790374217035841599610933040675020189471471,75246909911234597832612919564363984880553469195328331,73012459628753538854685631205477219611787403652045727,68915753261509440486362412652034193413469388217315,61803146603151620771913232090970042471455,59253189049413401757297535009037593089107,
    56362782914397629157334978582304830919799,47486148925025374335555877296716630430863] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase124 : Segment quarter 124 0 512 149808 :=
  certificate 124 512 149808 [
    42259945445367356661307116703,41950403748698094283763780763,7769965278911714613142854256380796294484978431399051,65343236031742891338986512262898358904655137642716267,68146393674198923508565375993700600413858859499560003,70760286676127518982601021829021436991098270153939983,
    72999487017335875845552629032055487872151304260295631,5094909998023026177891957239511424552834153534673281065859,2254290121828856852224252895600832028194875964658475,2044038941331783756263944138113253119745335380513483,1798711654625640371246883594709628100018603504898651,1565030508366213685095500926925178645101005541904855,
    1331325678644608753678852834921922222126029829837107,14990553589708462483580579621,12515882289455412225764126757,10195349031185213337895334181,8029256064781499152467947941,6017603381038912579818746277,
    4160088748502549413972013413,2766499417654016019291468005,1836533166279796822041423909,1525536971405728211079098085,183660084813647106463780155865492837,8786927399859964740168767962214746423,
    63920818450218813828686285247,62064342747575964670515546663,60053030083466035298411416191,57886918227595264283245578947,55411245785589299961577147131,52780755271582186904623319843,
    49840723070126931157277215547,46591111383847179137815841607,43031920231186295570826496831,39008425978255047126631844643,34675352240497050060618140407,29568452613714353092094069431,
    23378204272256882347966401115,14866534904456370670254000603,27525156047115,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    1846022761648060109206,23842488270903467959110994319,30032736658482307435613817387,35139636312939626863578647191,39472728949390307344107506403,43496223211548306624724798239,
    47055414382658187165151759171,50305026078165816470698363735,53245077178311502183411288919,55875567701545366626476362567,58351259033020641226293414695,60672132292493640641162414843,
    62683463864519623815301794495,64385234850410414232761535095,66086911370520298484132842015,318542579480547196781003332290991,104916923835189181706540745997571279139,1683301791009552510749044581,
    2303783004910322730343461093,3697372308106751666337378789,5245704153071314685043471013,7257356827608542520909394725,9423752016261802177676768037,11744285265326642329836057317,
    14218956565597706437479887461,8833389566413743559753490244825445,1506730272313795527427857040144280400746109598273739,1763795400166304004286562618415667316469163189440907,1997476323399222892568928271746206740423188424921623,2196035490797650094411603954911590549809325446697615,
    9846129182379608096035846017658501587539070197414859511,74873679465862627558058984906230290283384081072888663,72637584815633620276840807608190990080286088726453159,68368047002957645281147859583377421646612634147819,61293055380021877692387771088185258021927,58743097826283658677771497545500505183319,
    55682384354298030539872300316986779833467,45874731442681477989927219798228079763] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase125 : Segment quarter 125 0 512 149855 :=
  certificate 125 512 149855 [
    42259945436143984624452308127,24307321602337583737789250450001047,16105105495203659501936382388118188034127023930287363207,65906279180690963089757682639879449939384673606311015,68708523384601885331991354137719195881150396028001343,71321868323416471042070333681555705048562559564028935,
    73560155047695534450519967421195192129395295645539271,4903755715544125110874049486966552237459817684495932283,2230951700647323970579914621528168853128524838114083,2009031343014685617404077223402372708070354563666623,1775373233441383901439181408892249654108587450274379,1530000029479097335943020170466469645844195277607367,
    2494746979421615177838696897621013141614072095,14526930519475535271270117285,12051956978526194920795730085,9731423729479368618463785317,7565330763075654433036431845,5708420584243740394749620709,
    4005346225145131707462119845,2611756903519970898318422309,1682092883600655358362087461,1525536971405728211079098085,94033981171695724360998207749109762171,17121428538367354685179585585662287,
    63766151503176370258787305939,61909656901844217585180903991,59898344237733162313102822027,57732213492396459819289021135,55256522160923438119132891907,52471289142004526078086908715,
    49531256931325898843641842499,46281626355579088895869815627,42722435202918205328880470847,38698922060519899506130979619,34211105817851229355999070963,28949444778244058400915360431,
    22604416152942925715466685007,13783223977940209588454492619,18728190314735,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    16568872251508170470693341311,24461515005064193165345229219,30497001979819684005372267063,35449159129365204449244940959,39936956491793568607067605739,43805708249039769453348522783,
    47364899410926277407097785155,50459768592298736241520380755,53399800812201862512440085331,56185033840346398940111768383,58505963777443943627011623711,60826818138226513626471009011,
    62838149710252496800610388659,64539901797453983702567389799,66086816932408383628280728079,183862958422454232692769308013922715,204916365563715064628025144165222663,1683301800232924547603820389,
    2613268023955039835923017893,3852114831446154974337757669,5554886940661129231767302821,7566539624403714705978520293,9732934813056974362745893605,12053165830666910857611506341,
    14528139362392878622549013029,9076463426106487786979041490333989,1541783564860527714472444389420380868198655426629859,1787156657313643769452361427323547421186668794974619,2020814744580757103441262640370868368128681609073191,2219351076016099680697845605893752066068187055919771,
    9774363674496360750243594005227163634442316267065348867,74312463193983018889296972643984652493572158588623711,72078378286911292637099235206306066295560972467379119,68003028427294162226956139596464724503599449840627,60782964177174534546287438752348154532911,58062699266193963580623102322450333013083,
    55001985773916022318757375729850374395007,44637283128321582356726211064667283] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase126 : Segment quarter 126 0 512 149850 :=
  certificate 126 512 149850 [
    42259945436142858724545465503,12319348845852501179665244958025014873239,63663424193163457397978170216328646522690133337644163,66656577226900268071616795033608768021673459180608611,69270835782709502905227330135093657156984440608332855,71695464144197774063123006695039840709731043920681987,
    74121554007279820105586127706907300633597872291290047,4856005442688663807808520030313314430259541903210290031,2195944102330225831720047706817583301128347222381335,1985692921830430479423054862453747260415893457277619,1740342799158480208283314752697694306618600805667391,1494946736929642889960530012282501447130317925585335,
    2427931853458660947549215828573436144399847687,14217747713456990499590402021,11742774181749037134236086501,9422240932684195884712587685,7256147966280482247967273509,5398935555993664552386818597,
    3696163437573331558174028261,2457014389385925777345409317,1682092883600654808606240805,780918114485631043546774826725,83400174952524802638870593631703189679,33440338466312735054666826959207,
    63611484546910555201856440803,61909713570245389720845322823,59743658392000289327794227863,57577508747973157418637953751,54947074920812835220907100939,52316584397580097777461857071,
    49221771903058934501669768007,45972141327310998653990898507,42258207669739442002816240447,38234675628651833214386932511,33746840496516105135944370927,28485160567441876802305854119,
    21985389418782201059055438407,12545151657047443944023034299,1837255,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    17497421792872228225291978931,25080541739226044271419165107,30961267310379306162322836035,35913405561235523090692737703,40246460409528716777324251887,44115212166774917073782278947,
    47674365549728436720218770243,50769234731099769104911600467,53709266941779523338976529231,56339738575546329853730982715,58815411017554546525237414679,60981522873426443990334409447,
    62838074152385393736120961703,64694568753719798759632439899,66241464989984895719598852603,183862923762550980306688552681802119,204916365563710342261541930939402471,1838044305143597081966210917,
    2767708306616166900019130533,4161297619035968972379517349,5864069737456300867080614501,7876024652671804947924546213,10041815378397242890521342629,12362348627462083591362736741,
    14992064673322095377761563045,4886204478967755595914227039266961256613,1576814021446898865096837305543828341875658081734907,1822187091593825206266474013362362948624541956805035,2055822342897853913070598468965419705423984890909235,2242689497197633891567644673317957234935502461571751,
    9726520002574194945582386071654241114623833013086589711,73751246922125177668578529118477737912802204834863975,71516065888803675115786229032222281773653601807014839,69095639166094990716734477687518291914982343113481211,61719251763758405992731943232438820069415987,57552608043054316980782205355961748722783,
    25656619456362298349745649661690964140997743743,42414706839742835324032257175] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem phase127 : Segment quarter 127 0 512 149867 :=
  certificate 127 512 149867 [
    42414687950276903295762631839,14508170923334909340084676157403740707714829463,64228111531431748529982209027695635959556158310095999,65644338929250972228333368698080756285514709113951,69833148180838898373398010561204360212945756076383283,72256863103782059738958354414894211783568117556616187,
    74494967140334668079246446319192980524961684387568567,4784263113282854952794257737292126580882362535222975335,2172605681148692952674392853727780866015545093788427,1950662487550249045205090705833461274695097106928295,1705289506611748021241263014258471859432622307611183,1459916235741781339681277685020660360959915204088231,
    2305735517598675185483863583317060191457523,13754124643224063837035753573,11433893607185396019850015077,9113058126665651662788686309,6946965169485310062898147941,5089752759180477968808211045,
    3541420914215914401419948517,2302574097501426126638674277,1527350369466609687633227877,780918435606551878682649358053,72745597009380601110628789380030580951,33361158660833561145421250054527,
    63611560095555412129465076211,61755027724513642635510680147,59588953656800358963997969059,57268061507862554520412162787,54792370176389532270366001939,52007118268003562850832288567,
    48912305773481274224889137995,45662656299042908412044872527,41948703742780922345460632383,37925171710916685044130286367,33282575175179855015982861035,27866152741194953598158998175,
    21211601299468244426555722299,11152336822019507828400458155,1411227,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,0,
    0,0,0,0,0,5784248,
    18425952444770353401730894043,25854310969074069425405168067,31580275136626229366469724747,36377651993104715832233691823,40555964336487236434679892723,44424697195043007315795413799,
    47829108073084728527895563075,51078700869900801968369929043,53863971686203951639668689739,56494443310746260217594415923,58970096863287419510613117711,61136208719159316975643003615,
    62992759998118266721429555867,64694493205074941832023837259,66241370551872980863679629803,94137796685254436534040294387472615795,400227276491685005914847940659395,1838044305143597631722024805,
    2922450820750212020992143525,4470782647286044266060214693,6173252534251473053223449125,8185207449466977132993671845,10350998184415787112445276773,12826273938391300347649028645,
    15300945238644350056783376741,5013644862160177332335987143337143693413,1611844478030546430151480366444547364241624000598291,1857217525876728899419805677690651367375532329505211,2090852754880012407693306991757694415355873880969795,2277719909177068795430840855249218587245474231554739,
    9654754494690946237289900004506218983407441046174012187,73377651101343885281349822384927409575138986624883571,70953936178400734601546558315743688184448511818701759,68532047954032930531962134642798050111818056450022403,61196918351273549079296690574036851656268859,56872209482954718363319527090643697603683,
    14152064602917689869210883137338884186648432632994947,42414706839742834774276377751] (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem allPhases : ∀ i < 128, ∃ u, Segment quarter i 0 512 u ∧ 147058 ≤ u := by
  intro i hi
  interval_cases i
  · exact ⟨_, phase0, by decide⟩
  · exact ⟨_, phase1, by decide⟩
  · exact ⟨_, phase2, by decide⟩
  · exact ⟨_, phase3, by decide⟩
  · exact ⟨_, phase4, by decide⟩
  · exact ⟨_, phase5, by decide⟩
  · exact ⟨_, phase6, by decide⟩
  · exact ⟨_, phase7, by decide⟩
  · exact ⟨_, phase8, by decide⟩
  · exact ⟨_, phase9, by decide⟩
  · exact ⟨_, phase10, by decide⟩
  · exact ⟨_, phase11, by decide⟩
  · exact ⟨_, phase12, by decide⟩
  · exact ⟨_, phase13, by decide⟩
  · exact ⟨_, phase14, by decide⟩
  · exact ⟨_, phase15, by decide⟩
  · exact ⟨_, phase16, by decide⟩
  · exact ⟨_, phase17, by decide⟩
  · exact ⟨_, phase18, by decide⟩
  · exact ⟨_, phase19, by decide⟩
  · exact ⟨_, phase20, by decide⟩
  · exact ⟨_, phase21, by decide⟩
  · exact ⟨_, phase22, by decide⟩
  · exact ⟨_, phase23, by decide⟩
  · exact ⟨_, phase24, by decide⟩
  · exact ⟨_, phase25, by decide⟩
  · exact ⟨_, phase26, by decide⟩
  · exact ⟨_, phase27, by decide⟩
  · exact ⟨_, phase28, by decide⟩
  · exact ⟨_, phase29, by decide⟩
  · exact ⟨_, phase30, by decide⟩
  · exact ⟨_, phase31, by decide⟩
  · exact ⟨_, phase32, by decide⟩
  · exact ⟨_, phase33, by decide⟩
  · exact ⟨_, phase34, by decide⟩
  · exact ⟨_, phase35, by decide⟩
  · exact ⟨_, phase36, by decide⟩
  · exact ⟨_, phase37, by decide⟩
  · exact ⟨_, phase38, by decide⟩
  · exact ⟨_, phase39, by decide⟩
  · exact ⟨_, phase40, by decide⟩
  · exact ⟨_, phase41, by decide⟩
  · exact ⟨_, phase42, by decide⟩
  · exact ⟨_, phase43, by decide⟩
  · exact ⟨_, phase44, by decide⟩
  · exact ⟨_, phase45, by decide⟩
  · exact ⟨_, phase46, by decide⟩
  · exact ⟨_, phase47, by decide⟩
  · exact ⟨_, phase48, by decide⟩
  · exact ⟨_, phase49, by decide⟩
  · exact ⟨_, phase50, by decide⟩
  · exact ⟨_, phase51, by decide⟩
  · exact ⟨_, phase52, by decide⟩
  · exact ⟨_, phase53, by decide⟩
  · exact ⟨_, phase54, by decide⟩
  · exact ⟨_, phase55, by decide⟩
  · exact ⟨_, phase56, by decide⟩
  · exact ⟨_, phase57, by decide⟩
  · exact ⟨_, phase58, by decide⟩
  · exact ⟨_, phase59, by decide⟩
  · exact ⟨_, phase60, by decide⟩
  · exact ⟨_, phase61, by decide⟩
  · exact ⟨_, phase62, by decide⟩
  · exact ⟨_, phase63, by decide⟩
  · exact ⟨_, phase64, by decide⟩
  · exact ⟨_, phase65, by decide⟩
  · exact ⟨_, phase66, by decide⟩
  · exact ⟨_, phase67, by decide⟩
  · exact ⟨_, phase68, by decide⟩
  · exact ⟨_, phase69, by decide⟩
  · exact ⟨_, phase70, by decide⟩
  · exact ⟨_, phase71, by decide⟩
  · exact ⟨_, phase72, by decide⟩
  · exact ⟨_, phase73, by decide⟩
  · exact ⟨_, phase74, by decide⟩
  · exact ⟨_, phase75, by decide⟩
  · exact ⟨_, phase76, by decide⟩
  · exact ⟨_, phase77, by decide⟩
  · exact ⟨_, phase78, by decide⟩
  · exact ⟨_, phase79, by decide⟩
  · exact ⟨_, phase80, by decide⟩
  · exact ⟨_, phase81, by decide⟩
  · exact ⟨_, phase82, by decide⟩
  · exact ⟨_, phase83, by decide⟩
  · exact ⟨_, phase84, by decide⟩
  · exact ⟨_, phase85, by decide⟩
  · exact ⟨_, phase86, by decide⟩
  · exact ⟨_, phase87, by decide⟩
  · exact ⟨_, phase88, by decide⟩
  · exact ⟨_, phase89, by decide⟩
  · exact ⟨_, phase90, by decide⟩
  · exact ⟨_, phase91, by decide⟩
  · exact ⟨_, phase92, by decide⟩
  · exact ⟨_, phase93, by decide⟩
  · exact ⟨_, phase94, by decide⟩
  · exact ⟨_, phase95, by decide⟩
  · exact ⟨_, phase96, by decide⟩
  · exact ⟨_, phase97, by decide⟩
  · exact ⟨_, phase98, by decide⟩
  · exact ⟨_, phase99, by decide⟩
  · exact ⟨_, phase100, by decide⟩
  · exact ⟨_, phase101, by decide⟩
  · exact ⟨_, phase102, by decide⟩
  · exact ⟨_, phase103, by decide⟩
  · exact ⟨_, phase104, by decide⟩
  · exact ⟨_, phase105, by decide⟩
  · exact ⟨_, phase106, by decide⟩
  · exact ⟨_, phase107, by decide⟩
  · exact ⟨_, phase108, by decide⟩
  · exact ⟨_, phase109, by decide⟩
  · exact ⟨_, phase110, by decide⟩
  · exact ⟨_, phase111, by decide⟩
  · exact ⟨_, phase112, by decide⟩
  · exact ⟨_, phase113, by decide⟩
  · exact ⟨_, phase114, by decide⟩
  · exact ⟨_, phase115, by decide⟩
  · exact ⟨_, phase116, by decide⟩
  · exact ⟨_, phase117, by decide⟩
  · exact ⟨_, phase118, by decide⟩
  · exact ⟨_, phase119, by decide⟩
  · exact ⟨_, phase120, by decide⟩
  · exact ⟨_, phase121, by decide⟩
  · exact ⟨_, phase122, by decide⟩
  · exact ⟨_, phase123, by decide⟩
  · exact ⟨_, phase124, by decide⟩
  · exact ⟨_, phase125, by decide⟩
  · exact ⟨_, phase126, by decide⟩
  · exact ⟨_, phase127, by decide⟩
end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro α hα
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 128 (by decide)
    (Real.pi/256) α hα.1 (by norm_num; linarith [hα.2])
  have hag : α ∈ alphaRange i := by
    change angle (2*i) ≤ α ∧ α ≤ angle (2*(i+1))
    unfold angle
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  obtain ⟨u,seg,hmin⟩ := allPhases i hi
  have area := seg.area_lower hag
  rw [show angle 0 = 0 by norm_num [angle],
    show angle 512 = Real.pi by unfold angle; norm_num] at area
  have hcast : (147058:ℝ) ≤ u := by exact_mod_cast hmin
  have target : ENNReal.ofReal (147058/512*(Real.pi/512)) ≤ ENNReal.ofReal ((u:ℝ)/512*(Real.pi/512)) := by
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hh := target.trans (area.trans (lintegral_mono_set Ioc_subset_Icc_self))
  norm_num [EHP.cubicEvenSlice,EHP.Certificates.QuinticPaired.slope] at hh ⊢
  exact hh
