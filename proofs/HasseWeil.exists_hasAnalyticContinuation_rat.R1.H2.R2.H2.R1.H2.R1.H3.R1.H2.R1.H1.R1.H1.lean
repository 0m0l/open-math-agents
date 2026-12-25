import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
-- Somos-4 argument adapted from https://github.com/lefttosolve2/open-math-agents/pull/357154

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

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
