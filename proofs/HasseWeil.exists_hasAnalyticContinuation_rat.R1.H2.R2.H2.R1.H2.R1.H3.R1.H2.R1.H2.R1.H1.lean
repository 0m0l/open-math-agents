import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/356750
-- Credit: @drdedge for the induction and sq_sub.
-- The three inputs are proved below using the arguments of #357224, #357180 and #357164.

open WeierstrassCurve Polynomial

namespace DivisionSequence

variable {K : Type} [CommRing K] (W : WeierstrassCurve K)

private noncomputable def w (i : ℤ) := if Even i then (1 : K[X]) else W.Ψ₂Sq^2


private lemma dbl (m : ℤ) : W.preΨ (2*m) = W.preΨ m * (W.preΨ (m-1)^2 * W.preΨ (m+2) - W.preΨ (m-2)*W.preΨ (m+1)^2) := by
  simp only [preΨ_even]
  ring

private lemma plus (m : ℤ) : W.preΨ (2*m+1) =
    w W (m+1)*W.preΨ (m+2)*W.preΨ m^3 - w W m*W.preΨ (m-1)*W.preΨ (m+1)^3 := by
  simp only [preΨ_odd, w, Int.even_add, Int.not_even_one]
  by_cases h : Even m <;> simp [h] <;> ring

private lemma algEven (a b c d e f g q r t : K)
    (u : a*e = q*b*d-t*c^2) (v : b*f = r*c*e-t*d^2) (z : c*g = q*d*f-t*e^2) :
    c*(b^2*e-a*d^2)*(e*(d^2*g-c*f^2)) =
      (r*e*c^3-q*b*d^3)*(q*f*d^3-r*c*e^3)-t*(d*(c^2*f-b*e^2))^2 := by
  linear_combination c*d^2*(c*f^2-d^2*g)*u - d^2*(-t*c^2*d^2-b^2*e^2+b*d^3*q)*z +
    (-t*c^2*d^2*e^2-b*c^2*e^2*f+b*d^3*e^2*q-c^3*e^3*r+c^2*d^3*f*q)*v

private lemma algOdd (b c d e f g q r t : K)
    (v : b*f = r*c*e-t*d^2) (z : c*g = q*d*f-t*e^2) :
    (r*e*c^3-q*b*d^3)*(r*g*e^3-q*d*f^3) =
      q*r*(d*(c^2*f-b*e^2))*(e*(d^2*g-c*f^2))-t*(q*f*d^3-r*c*e^3)^2 := by
  linear_combination -c*e*r*(q*f*d^3-r*c*e^3)*z + d*f*q*(q*f*d^3-r*c*e^3)*v

-- The Somos-4 identity follows from the binary recurrences without division.
private lemma somos (n : ℤ) (hn : 1 ≤ n) :
    W.preΨ (n-2)*W.preΨ (n+2) = w W n*W.preΨ (n-1)*W.preΨ (n+1)-W.Ψ₃*W.preΨ n^2 := by
  by_cases small : n ≤ 3
  · have five := plus W 2
    norm_num [w] at five
    interval_cases n <;> norm_num [w, five]
    ring
  let m := n / 2
  have hm : 2 ≤ m := by omega
  have u := somos (m-1) (by omega)
  have v := somos m (by omega)
  have z := somos (m+1) (by omega)
  have l := dbl W (m-1)
  have h := dbl W (m+1)
  have i := plus W (m-1)
  have j := plus W (m+1)
  rw [show m-1-2 = m-3 by omega, show m-1+2 = m+1 by omega,
    show m-1-1 = m-2 by omega, show m-1+1 = m by omega] at u l
  rw [show m-1+1 = m by omega, show m-1+2 = m+1 by omega, show m-1-1 = m-2 by omega] at i
  rw [show m+1-2 = m-1 by omega, show m+1+2 = m+3 by omega,
    show m+1-1 = m by omega, show m+1+1 = m+2 by omega] at z h
  rw [show m+1+2 = m+3 by omega, show m+1-1 = m by omega, show m+1+1 = m+2 by omega] at j
  have aw : w W (m-1) = w W (m+1) := by simp [w]
  rw [aw] at u i
  rcases show n = 2*m ∨ n = 2*m+1 by omega with en | en
  · rw [en, show 2*m-2 = 2*(m-1) by ring, show 2*m+2 = 2*(m+1) by ring,
      show 2*m-1 = 2*(m-1)+1 by ring, l, h, i, plus, dbl,
      show w W (2*m) = 1 by simp [w], one_mul]
    exact algEven _ _ _ _ _ _ _ _ _ _ u v z
  · rw [show w W (m+2) = w W m by simp [w]] at j
    have aa : w W n = w W (m+1)*w W m := by
      rw [en]; by_cases e : Even m <;> simp [w, ← Int.not_even_iff_odd, e]
    rw [aa, en, show 2*m+1-2 = 2*(m-1)+1 by ring, show 2*m+1+2 = 2*(m+1)+1 by ring,
      show 2*m+1-1 = 2*m by ring, show 2*m+1+1 = 2*(m+1) by ring, i, j, dbl, h, plus]
    exact algOdd _ _ _ _ _ _ _ _ _ v z
termination_by n.toNat
decreasing_by all_goals omega

-- The second identity propagates by Somos-4 after multiplication by preΨ (n-1).
-- Work over a characteristic-zero domain so this factor can be cancelled.
private lemma invariant [IsDomain K] [CharZero K] (n : ℤ) (hn : 1 ≤ n) :
    W.preΨ (n+2)*W.preΨ (n-1)^2 + W.preΨ (n-2)*W.preΨ (n+1)^2 =
      (6*X^2+C W.b₂*X+C W.b₄)*W.preΨ (n-1)*W.preΨ n*W.preΨ (n+1) -
        w W (n+1)*W.preΨ n^3 := by
  by_cases h : n ≤ 2
  · interval_cases n
    · norm_num [w]
    · norm_num [w, preΨ₄, Ψ₃, Ψ₂Sq, map_sub, map_mul, map_ofNat]
      have rel := congrArg (C : K →+* K[X]) W.b_relation
      simp only [map_mul, map_sub, map_pow, map_ofNat] at rel
      linear_combination X^2*rel
  let m := n-1
  have hm : 2 ≤ m := by omega
  have ih := invariant m (by omega)
  have s := somos W m (by omega)
  have t := somos W (m+1) (by omega)
  have nz : W.preΨ (m-1) ≠ 0 := W.preΨ_ne_zero (by exact_mod_cast (show m-1 ≠ 0 by omega))
  apply mul_left_cancel₀ nz
  rw [show n = m+1 by omega]
  rw [show m+1-2 = m-1 by omega, show m+1-1 = m by omega,
    show m+1+1 = m+2 by omega] at t ⊢
  rw [show w W (m+2) = w W m by simp [w]]
  linear_combination W.preΨ (m+2)*ih + W.preΨ m^2*t - W.preΨ (m+1)^2*s
termination_by n.toNat
decreasing_by omega

private lemma formulas [IsDomain K] [CharZero K] (n : ℤ) (hn : 0 ≤ n) :
    W.Φ (n + 1) * W.ΨSq (n - 1) + W.Φ (n - 1) * W.ΨSq (n + 1) =
      2 * W.Φ n * X * (W.Φ n + X * W.ΨSq n) + C W.b₂ * X * W.Φ n * W.ΨSq n +
        C W.b₄ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n + C W.b₆ * W.ΨSq n ^ 2 ∧
    W.Φ (n + 1) * W.Φ (n - 1) =
      W.Φ n ^ 2 * X ^ 2 - C W.b₄ * W.Φ n * X * W.ΨSq n -
        C W.b₆ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n - C W.b₈ * W.ΨSq n ^ 2 := by
  by_cases hz : n = 0
  · subst n; simp [Φ_neg, ΨSq_neg]; constructor <;> ring
  have i := invariant W n (by omega)
  have s := somos W n (by omega)
  have b : W.Ψ₂Sq = 4*X^3+C W.b₂*X^2+2*C W.b₄*X+C W.b₆ := by
    norm_num [Ψ₂Sq, map_ofNat]
  have d : W.Ψ₃ = 3*X^4+C W.b₂*X^3+3*C W.b₄*X^2+3*C W.b₆*X+C W.b₈ := rfl
  simp only [WeierstrassCurve.Φ, WeierstrassCurve.ΨSq, show n+1+1 = n+2 by omega,
    show n-1-1 = n-2 by omega, add_sub_cancel_right, sub_add_cancel]
  by_cases e : Even n
  · simp only [w, Int.even_add, Int.even_sub, Int.not_even_one, e, iff_false,
      not_true_eq_false, if_false, if_true, d] at s i ⊢
    constructor
    · linear_combination -W.Ψ₂Sq*W.preΨ n*i + W.Ψ₂Sq^2*W.preΨ n^4*b
    · linear_combination -X*W.Ψ₂Sq*W.preΨ n*i + W.Ψ₂Sq^2*W.preΨ n^2*s +
        (X*W.Ψ₂Sq^2*W.preΨ n^4 + W.Ψ₂Sq*W.preΨ n^2*W.preΨ (n-1)*W.preΨ (n+1))*b
  · simp only [w, Int.even_add, Int.even_sub, Int.not_even_one, e, if_false, if_true, d] at s i ⊢
    constructor
    · linear_combination -W.Ψ₂Sq*W.preΨ n*i + W.preΨ n^4*b
    · linear_combination -X*W.Ψ₂Sq*W.preΨ n*i + W.preΨ n^2*s +
        (X*W.preΨ n^4 + W.Ψ₂Sq*W.preΨ n^2*W.preΨ (n-1)*W.preΨ (n+1))*b

end DivisionSequence

private lemma HC :
  ∀ (R : Type) [CommRing R] (W : WeierstrassCurve R) (n : ℤ),
    W.Φ (n + 1) * W.ΨSq (n - 1) + W.Φ (n - 1) * W.ΨSq (n + 1) =
      2 * W.Φ n * X * (W.Φ n + X * W.ΨSq n) + C W.b₂ * X * W.Φ n * W.ΨSq n +
        C W.b₄ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n + C W.b₆ * W.ΨSq n ^ 2 ∧
    W.Φ (n + 1) * W.Φ (n - 1) =
      W.Φ n ^ 2 * X ^ 2 - C W.b₄ * W.Φ n * X * W.ΨSq n -
        C W.b₆ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n - C W.b₈ * W.ΨSq n ^ 2 := by
  intro R _ W n
  -- Specialize the polynomial identities from the free commutative ring on R.
  let U : WeierstrassCurve (MvPolynomial R ℤ) :=
    ⟨MvPolynomial.X W.a₁, MvPolynomial.X W.a₂, MvPolynomial.X W.a₃,
      MvPolynomial.X W.a₄, MvPolynomial.X W.a₆⟩
  let f : MvPolynomial R ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) id
  have hu : U.map f = W := by ext <;> simp [U, f]
  have h := DivisionSequence.formulas U |n| (abs_nonneg _)
  have s := congrArg (Polynomial.map f) h.1
  have t := congrArg (Polynomial.map f) h.2
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_C, ← map_Φ, ← map_ΨSq] at s t
  simp only [← U.map_b₂ f, ← U.map_b₄ f, ← U.map_b₆ f, ← U.map_b₈ f, hu] at s t
  rcases le_total 0 n with hn | hn
  · rw [abs_of_nonneg hn] at s t
    exact ⟨s, t⟩
  · rw [abs_of_nonpos hn, show -n+1 = -(n-1) by ring, show -n-1 = -(n+1) by ring] at s t
    simp only [Φ_neg, ΨSq_neg] at s t
    exact ⟨(add_comm _ _).trans s, (mul_comm _ _).trans t⟩

section
open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial

private lemma HP :
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K), W.IsElliptic →
    (∀ (x₁ y₁ x₂ y₂ : K) (h₁ : W.toAffine.Nonsingular x₁ y₁)
        (h₂ : W.toAffine.Nonsingular x₂ y₂), x₁ ≠ x₂ →
      ∃ (x₃ y₃ : K) (h₃ : W.toAffine.Nonsingular x₃ y₃) (x₄ y₄ : K)
        (h₄ : W.toAffine.Nonsingular x₄ y₄),
        Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ = Affine.Point.some x₃ y₃ h₃ ∧
        Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂ = Affine.Point.some x₄ y₄ h₄ ∧
        (x₁ - x₂) ^ 2 * (x₃ + x₄) =
          2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆) ∧
    ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      (W.Ψ₂Sq.eval x = 0 → (2 : ℤ) • Affine.Point.some x y h = 0) ∧
      (W.Ψ₂Sq.eval x ≠ 0 → ∃ (y' : K) (h' : W.toAffine.Nonsingular
          ((W.Φ 2).eval x / W.Ψ₂Sq.eval x) y'), (2 : ℤ) • Affine.Point.some x y h =
            Affine.Point.some _ y' h') := by
  classical
  intro K _ W _
  constructor
  · intro x y u v h k hx
    have e := (equation_iff x y).mp h.1
    have f := (equation_iff u v).mp k.1
    rw [sub_eq_add_neg (Point.some x y h), neg_some, add_of_X_ne hx, add_of_X_ne hx]
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_⟩
    simp only [slope_of_X_ne hx, addX, negY, b₂, b₄, b₆]
    have d := sub_ne_zero.mpr hx
    field_simp
    linear_combination 2*e + 2*f
  · intro x y h
    have e := (equation_iff x y).mp h.1
    have sq : W.Ψ₂Sq.eval x = (y - W.toAffine.negY x y)^2 := by
      simp only [Ψ₂Sq, eval_add, eval_mul, eval_C, eval_X, eval_pow, negY, b₂, b₄, b₆]
      linear_combination -4*e
    rw [sq, two_smul]
    constructor
    · intro hz
      exact add_self_of_Y_eq (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
    · intro hn
      have d : y - W.toAffine.negY x y ≠ 0 := fun hz => hn (by rw [hz]; ring)
      have hy := sub_ne_zero.mp d
      have xd : W.toAffine.addX x x (W.toAffine.slope x x y y) =
          (W.Φ 2).eval x / (y - W.toAffine.negY x y)^2 := by
        rw [slope_of_Y_ne rfl hy, addX, Φ_two]
        simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, b₄, b₆, b₈]
        field_simp
        simp only [negY]
        linear_combination -(W.a₁^2 + 4*W.a₂ + 8*x)*e
      rw [← xd, add_self_of_Y_ne hy]
      exact ⟨_, _, rfl⟩
end
namespace Specialization
-- Positive-index form of the argument in https://github.com/lefttosolve2/open-math-agents/pull/357154

open WeierstrassCurve Polynomial

namespace DivisionSequence

variable {K : Type} [Field K] (W : WeierstrassCurve K) (x : K)

private noncomputable def p (i : ℤ) := (W.preΨ i).eval x
private noncomputable def w (i : ℤ) := if Even i then (1 : K) else (W.Ψ₂Sq.eval x)^2


private lemma dbl (m : ℤ) : p W x (2*m) = p W x m * (p W x (m-1)^2 * p W x (m+2) - p W x (m-2)*p W x (m+1)^2) := by
  simp only [p, preΨ_even, eval_sub, eval_mul, eval_pow]
  ring

private lemma plus (m : ℤ) : p W x (2*m+1) =
    w W x (m+1)*p W x (m+2)*p W x m^3 - w W x m*p W x (m-1)*p W x (m+1)^3 := by
  simp only [p, preΨ_odd, eval_sub, eval_mul, eval_pow, w, Int.even_add, Int.not_even_one]
  by_cases h : Even m <;> simp [h] <;> ring

private lemma somos (n : ℤ) (hn : 1 ≤ n) :
    p W x (n-2)*p W x (n+2) = w W x n*p W x (n-1)*p W x (n+1)-(W.Ψ₃.eval x)*p W x n^2 := by
  have s := congrArg (eval x) (_root_.DivisionSequence.somos W n hn)
  by_cases e : Even n <;> simpa only [p, w, _root_.DivisionSequence.w, e, if_true, if_false,
    eval_mul, eval_sub, eval_pow, eval_one] using s

private lemma regular [W.IsElliptic] (h : (W.Ψ₃.eval x) = 0) : (W.Ψ₂Sq.eval x) ≠ 0 := by
  let a := W.b₂ + 12*x
  let b := W.b₄ + W.b₂*x + 6*x^2
  have rel : 4*(W.Ψ₃.eval x) = a*(W.Ψ₂Sq.eval x)-b^2 := by
    simp only [a, b, Ψ₃, Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    linear_combination W.b_relation
  have disc : W.Δ = -a^2*(W.Ψ₃.eval x) - 8*b^3 - 27*(W.Ψ₂Sq.eval x)^2 + 9*a*b*(W.Ψ₂Sq.eval x) := by
    simp only [a, b, Δ, Ψ₃, Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    linear_combination 6*x*(W.b₂+6*x)*W.b_relation
  intro hb
  have hz : b = 0 := by simpa [h, hb] using rel
  exact W.isUnit_Δ.ne_zero (by simpa [h, hb, hz] using disc)

private lemma four (h : (W.Ψ₃.eval x) = 0) (hb : (W.Ψ₂Sq.eval x) ≠ 0) : p W x 4 ≠ 0 := by
  have e : p W x 4 = (6*x^2 + W.b₂*x + W.b₄)*(W.Ψ₃.eval x)-(W.Ψ₂Sq.eval x)^2 := by
    simp only [p, preΨ_four, preΨ₄, Ψ₃, Ψ₂Sq, eval_add, eval_mul, eval_pow,
      eval_X, eval_C, eval_ofNat]
    linear_combination x^2*W.b_relation
  simp [e, h, hb]

-- At a zero of the third division polynomial the zero indices are exactly 3ℤ.
private lemma thirds (h : (W.Ψ₃.eval x) = 0) (hb : (W.Ψ₂Sq.eval x) ≠ 0) (n : ℤ) (hn : 0 ≤ n) :
    p W x n = 0 ↔ n % 3 = 0 := by
  by_cases small : n ≤ 4
  · have hf := four W x h hb
    interval_cases n <;> first | exact iff_of_false hf (by decide) | norm_num [p, h]
  let m := n / 2
  have l := thirds h hb (m-2) (by omega)
  have i := thirds h hb (m-1) (by omega)
  have j := thirds h hb m (by omega)
  have k := thirds h hb (m+1) (by omega)
  have r := thirds h hb (m+2) (by omega)
  have aw (s : ℤ) : w W x s ≠ 0 := by unfold w; split <;> simp [hb]
  rcases show m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 by omega with e | e | e
  · have jm := j.mpr e
    rcases show n = 2*m ∨ n = 2*m+1 by omega with en | en
    · rw [en, dbl]; simp [jm]; omega
    · rw [en, plus]; simp [jm, aw, i, k]; omega
  · have im := i.mpr (by omega)
    have rm := r.mpr (by omega)
    rcases show n = 2*m ∨ n = 2*m+1 by omega with en | en
    · rw [en, dbl]; simp [im, rm, j, l, k]; omega
    · rw [en, plus]; simp [im, rm]; omega
  · have lm := l.mpr (by omega)
    have km := k.mpr (by omega)
    rcases show n = 2*m ∨ n = 2*m+1 by omega with en | en
    · rw [en, dbl]; simp [lm, km, j, i, r]; omega
    · rw [en, plus]; simp [km, aw, r, j]; omega
termination_by n.toNat
decreasing_by all_goals omega

private lemma adjacent (hd : (W.Ψ₃.eval x) ≠ 0) (n : ℤ) (hn : 0 ≤ n) (h : p W x n = 0) : p W x (n+1) ≠ 0 := by
  by_cases small : n ≤ 1
  · interval_cases n <;> simp [p] at *
  intro h'
  have s := somos W x (n-1) (by omega)
  rw [show n-1+2 = n+1 by omega, show n-1+1 = n by omega, h, h'] at s
  have prev : p W x (n-1) = 0 := by simpa [hd] using s
  exact adjacent hd (n-1) (by omega) prev (by simpa using h)
termination_by n.toNat
decreasing_by omega

private lemma odd_ne (hd : (W.Ψ₃.eval x) ≠ 0) (hb : (W.Ψ₂Sq.eval x) = 0) (n : ℤ) (hn : 0 ≤ n) (ho : ¬Even n) :
    p W x n ≠ 0 := by
  by_cases small : n ≤ 2
  · interval_cases n <;> norm_num [p] at *
  intro hz
  have he : ¬Even (n-2) := by simpa using ho
  have ih := odd_ne hd hb (n-2) (by omega) he
  have s := somos W x (n-2) (by omega)
  rw [show n-2+2 = n by omega, hz, show w W x (n-2) = 0 by simp only [w, if_neg he, hb]; ring] at s
  simp [hd, ih] at s
termination_by n.toNat
decreasing_by omega

lemma coprime [W.IsElliptic] (n : ℤ) (hn : 0 < n) (hz : (W.ΨSq n).eval x = 0) :
    (W.Φ n).eval x ≠ 0 := by
  rw [WeierstrassCurve.Φ, eval_sub, eval_mul, hz, mul_zero, zero_sub, neg_ne_zero, eval_mul, eval_mul]
  rw [WeierstrassCurve.ΨSq, eval_mul, eval_pow] at hz
  change p W x n ^ 2 * eval x (if Even n then W.Ψ₂Sq else 1) = 0 at hz
  change p W x (n+1) * p W x (n-1) * eval x (if Even n then 1 else W.Ψ₂Sq) ≠ 0
  by_cases hb : (W.Ψ₂Sq.eval x) = 0
  · have hd : (W.Ψ₃.eval x) ≠ 0 := fun h => regular W x h hb
    have he : Even n := by
      by_contra ho
      rw [if_neg ho, eval_one, mul_one] at hz
      exact pow_ne_zero 2 (odd_ne W x hd hb n (by omega) ho) hz
    rw [if_pos he, eval_one, mul_one]
    exact mul_ne_zero (odd_ne W x hd hb (n+1) (by omega) (by rw [Int.even_add]; simp [he]))
      (odd_ne W x hd hb (n-1) (by omega) (by rw [Int.even_sub]; simp [he]))
  have hp : p W x n = 0 := by split at hz <;> simpa [hb] using hz
  refine mul_ne_zero ?_ (by split <;> simp [hb])
  by_cases hd : (W.Ψ₃.eval x) = 0
  · have hm := (thirds W x hd hb n (by omega)).mp hp
    rw [Ne, mul_eq_zero, thirds W x hd hb (n+1) (by omega), thirds W x hd hb (n-1) (by omega)]
    omega
  refine mul_ne_zero (adjacent W x hd n (by omega) hp) ?_
  intro hm
  exact adjacent W x hd (n-1) (by omega) hm (by simpa using hp)

end DivisionSequence

private lemma HD :
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ n : ℕ, 1 ≤ n → ∀ x : K, ¬((W.Φ n).eval x = 0 ∧ (W.ΨSq n).eval x = 0) := by
  rintro K _ W hW n hn x ⟨hφ, hψ⟩
  exact DivisionSequence.coprime W x n (by omega) hψ hφ
end Specialization

open scoped Classical
lemma sq_sub (R : Type) [CommRing R] (W : WeierstrassCurve R) (m : ℤ) :
    (W.Φ m - X * W.ΨSq m) ^ 2 = W.ΨSq (m + 1) * W.ΨSq (m - 1) := by
  simp only [WeierstrassCurve.Φ, WeierstrassCurve.ΨSq]
  have h1 : Even (m + 1) ↔ ¬Even m := Int.even_add_one
  have h2 : Even (m - 1) ↔ ¬Even m := Int.even_sub_one
  by_cases hm : Even m <;> simp only [hm, h1, h2, if_true, if_false, not_true, not_false_iff] <;> ring

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro K _ W hW n hn x y h
  set P := Affine.Point.some x y h with hPdef
  let A : ℕ → Prop := fun m => ((W.ΨSq m).eval x = 0 → (m : ℤ) • P = 0) ∧
    ((W.ΨSq m).eval x ≠ 0 → ∃ (y' : K) (h' : W.toAffine.Nonsingular
      ((W.Φ m).eval x / (W.ΨSq m).eval x) y'), (m : ℤ) • P = Affine.Point.some _ y' h')
  have xof : ∀ m : ℕ, A m → ∀ a b (hb : W.toAffine.Nonsingular a b),
      (m : ℤ) • P = Affine.Point.some a b hb →
        (W.ΨSq m).eval x ≠ 0 ∧ a = (W.Φ m).eval x / (W.ΨSq m).eval x := by
    intro m hA a b hb e
    by_cases hs : (W.ΨSq m).eval x = 0
    · exact absurd (e.symm.trans (hA.1 hs)) (Affine.Point.some_ne_zero _)
    · obtain ⟨y', h', e'⟩ := hA.2 hs
      rw [e'] at e
      exact ⟨hs, (Affine.Point.some.inj e).1.symm⟩
  have zof : ∀ m : ℕ, A m → (m : ℤ) • P = 0 → (W.ΨSq m).eval x = 0 := by
    intro m hA e
    by_contra hs
    obtain ⟨y', h', e'⟩ := hA.2 hs
    exact Affine.Point.some_ne_zero _ (e'.symm.trans e)
  have mkA0 : ∀ m : ℕ, (W.ΨSq m).eval x = 0 → (m : ℤ) • P = 0 → A m :=
    fun m hs e => ⟨fun _ => e, fun hs' => absurd hs hs'⟩
  have mkA1 : ∀ (m : ℕ) (a b : K) (hb : W.toAffine.Nonsingular a b), (W.ΨSq m).eval x ≠ 0 →
      (m : ℤ) • P = Affine.Point.some a b hb → a = (W.Φ m).eval x / (W.ΨSq m).eval x → A m := by
    intro m a b hb hs e ha
    subst ha
    exact ⟨fun hs' => absurd hs' hs, fun _ => ⟨b, hb, e⟩⟩
  have A1 : A 1 := by
    refine mkA1 1 x y h (by simp) (by simp [hPdef]) (by simp)
  have A2 : A 2 := by
    have := HP K W hW
    obtain ⟨_, hd⟩ := this
    show (_ → _) ∧ (_ → _)
    simp only [Nat.cast_ofNat, ΨSq_two]
    exact hd x y h
  have hψ2 : W.Ψ₂Sq.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
    simp [WeierstrassCurve.Ψ₂Sq]
  have hφ2 : (W.Φ 2).eval x = x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ := by
    simp [Φ_two]
  have step : ∀ m : ℕ, 1 ≤ m → A m → A (m + 1) → A (m + 2) := by
    intro m hm Am Am1
    have hc := HC K W ((m + 1 : ℕ) : ℤ)
    have i2 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have i0 : ((m + 1 : ℕ) : ℤ) - 1 = ((m : ℕ) : ℤ) := by push_cast; ring
    have hE := sq_sub K W ((m + 1 : ℕ) : ℤ)
    rw [i2, i0] at hc hE
    obtain ⟨hC, hC2⟩ := hc
    have hC' := congrArg (eval x) hC
    have hC2' := congrArg (eval x) hC2
    have hE' := congrArg (eval x) hE
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_ofNat] at hC' hC2' hE'
    have hD0 := Specialization.HD K W hW m hm x
    have hD1 := Specialization.HD K W hW (m + 1) (by omega) x
    have e2 : ((m + 2 : ℕ) : ℤ) • P = ((m + 1 : ℕ) : ℤ) • P + P := by
      rw [show ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring, add_zsmul, one_zsmul]
    have e0 : ((m : ℕ) : ℤ) • P = ((m + 1 : ℕ) : ℤ) • P - P := by
      rw [show ((m + 1 : ℕ) : ℤ) = ((m : ℕ) : ℤ) + 1 by push_cast; ring, add_zsmul, one_zsmul,
        add_sub_cancel_right]
    have e2' : ((m + 2 : ℕ) : ℤ) • P = ((m : ℕ) : ℤ) • P + (2 : ℤ) • P := by
      rw [← add_zsmul]; congr 1
    set s0 := (W.ΨSq ((m : ℕ) : ℤ)).eval x with hs0
    set s1 := (W.ΨSq ((m + 1 : ℕ) : ℤ)).eval x with hs1
    set s2 := (W.ΨSq ((m + 2 : ℕ) : ℤ)).eval x with hs2
    set f0 := (W.Φ ((m : ℕ) : ℤ)).eval x with hf0
    set f1 := (W.Φ ((m + 1 : ℕ) : ℤ)).eval x with hf1
    set f2 := (W.Φ ((m + 2 : ℕ) : ℤ)).eval x with hf2
    by_cases h1 : s1 = 0
    · have Q1 : ((m + 1 : ℕ) : ℤ) • P = 0 := Am1.1 h1
      have hf1 : f1 ≠ 0 := fun hf => hD1 ⟨hf, h1⟩
      rw [h1] at hE' hC'
      have hss : s2 * s0 = f1 ^ 2 := by linear_combination -hE'
      have hs2 : s2 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hss; exact hf1 (pow_eq_zero_iff two_ne_zero |>.1 hss.symm)
      have hs0 : s0 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hss; exact hf1 (pow_eq_zero_iff two_ne_zero |>.1 hss.symm)
      have e0n : ((m : ℕ) : ℤ) • P = Affine.Point.some x (W.toAffine.negY x y)
          ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr h) := by
        rw [e0, Q1, zero_sub]; rfl
      have hx0 : x = f0 / s0 := (xof m Am _ _ _ e0n).2
      have hf0x : f0 = x * s0 := by rw [hx0]; field_simp
      have hkey : f2 * s0 = x * s2 * s0 := by
        rw [hf0x] at hC'; linear_combination hC' - 2 * x * hss
      have hx2 : x = f2 / s2 := by
        rw [eq_div_iff hs2]; exact mul_right_cancel₀ hs0 (by linear_combination -hkey)
      refine mkA1 (m + 2) x y h hs2 ?_ hx2
      rw [e2, Q1, zero_add]
    · obtain ⟨y1, hy1, Q1⟩ := Am1.2 h1
      set x1 := f1 / s1 with hx1def
      have hf1x : f1 = x1 * s1 := by rw [hx1def]; field_simp
      by_cases hx : x1 = x
      · by_cases h0 : s0 = 0
        · have Q0 : ((m : ℕ) : ℤ) • P = 0 := Am.1 h0
          have hf0 : f0 ≠ 0 := fun hf => hD0 ⟨hf, h0⟩
          rw [h0] at hC'
          rw [hf1x, hx] at hC' hC2'
          have hc1 : f0 * s2 = s1 ^ 2 * W.Ψ₂Sq.eval x := by
            rw [hψ2]; linear_combination hC'
          have hc2 : f2 * f0 = s1 ^ 2 * (W.Φ 2).eval x := by
            rw [hφ2]; linear_combination hC2'
          rw [Q0, zero_add] at e2'
          have hA2 := A2
          simp only [A, Nat.cast_ofNat, ΨSq_two] at hA2
          by_cases hp : W.Ψ₂Sq.eval x = 0
          · have hs2 : s2 = 0 := by
              rw [hp, mul_zero] at hc1
              exact (mul_eq_zero.1 hc1).resolve_left hf0
            exact mkA0 (m + 2) hs2 (e2'.trans (hA2.1 hp))
          · obtain ⟨y', h', e2p⟩ := hA2.2 hp
            have hs2 : s2 ≠ 0 := by
              intro hz; rw [hz, mul_zero] at hc1
              exact hp ((mul_eq_zero.1 hc1.symm).resolve_left (pow_ne_zero 2 h1))
            refine mkA1 (m + 2) _ _ h' hs2 (e2'.trans e2p) ?_
            rw [div_eq_div_iff hp hs2]
            have hz : f0 * ((W.Φ 2).eval x * s2 - f2 * W.Ψ₂Sq.eval x) = 0 := by
              linear_combination (W.Φ 2).eval x * hc1 - W.Ψ₂Sq.eval x * hc2
            have := (mul_eq_zero.1 hz).resolve_left hf0
            linear_combination this
        · obtain ⟨y0, hy0, Q0⟩ := Am.2 h0
          have hs2 : s2 = 0 := by
            rw [hf1x, hx] at hE'
            have : s2 * s0 = 0 := by linear_combination -hE'
            exact (mul_eq_zero.1 this).resolve_right h0
          refine mkA0 (m + 2) hs2 ?_
          rcases (Affine.Point.X_eq_iff (h₁ := hy1) (h₂ := h)).1 hx with hq | hq
          · exfalso
            have : ((m : ℕ) : ℤ) • P = 0 := by rw [e0, Q1, hq]; exact sub_self _
            exact Affine.Point.some_ne_zero _ (Q0.symm.trans this)
          · rw [e2, Q1, hq]; exact neg_add_cancel _
      · obtain ⟨x3, y3, h3, x4, y4, h4, ep, em, hsum⟩ := (HP K W hW).1 x1 y1 x y hy1 h hx
        have e0' : ((m : ℕ) : ℤ) • P = Affine.Point.some x4 y4 h4 := by rw [e0, Q1]; exact em
        obtain ⟨h0', hx4'⟩ := xof m Am _ _ _ e0'
        have h0 : s0 ≠ 0 := h0'
        have hx4 : x4 = f0 / s0 := hx4'
        have hf0x : f0 = x4 * s0 := by rw [hx4]; field_simp
        have hD : f1 - x * s1 ≠ 0 := by
          intro hz; apply hx; rw [hx1def, div_eq_iff h1]; linear_combination hz
        have hs2 : s2 ≠ 0 := by
          intro hz; apply hD
          have : (f1 - x * s1) ^ 2 = 0 := by rw [hE', hz, zero_mul]
          exact pow_eq_zero_iff two_ne_zero |>.1 this
        have hkey : s2 * s0 * x3 = f2 * s0 := by
          rw [hf0x, hf1x] at hC'
          rw [hf1x] at hE'
          linear_combination s1 ^ 2 * hsum - (x3 + x4) * hE' - hC'
        refine mkA1 (m + 2) x3 y3 h3 hs2 ?_ ?_
        · rw [e2, Q1]; exact ep
        · rw [eq_div_iff hs2]
          exact mul_right_cancel₀ h0 (by linear_combination hkey)
  have hall : ∀ m : ℕ, 1 ≤ m → A m ∧ A (m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨A1, A2⟩
    | succ k hk ih => exact ⟨ih.2, step k hk ih.1 ih.2⟩
  have An := (hall n hn).1
  exact ⟨zof n An, An.1⟩
