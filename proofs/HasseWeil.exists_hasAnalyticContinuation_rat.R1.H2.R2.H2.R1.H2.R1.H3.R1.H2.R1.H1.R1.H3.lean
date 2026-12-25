import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
    p W x (n-2)*p W x (n+2) = w W x n*p W x (n-1)*p W x (n+1)-(W.Ψ₃.eval x)*p W x n^2 := by
  by_cases small : n ≤ 3
  · have five := plus W x 2
    norm_num [p, w] at five
    interval_cases n <;> norm_num [p, w, five]
    ring
  let m := n / 2
  have hm : 2 ≤ m := by omega
  have u := somos (m-1) (by omega)
  have v := somos m (by omega)
  have z := somos (m+1) (by omega)
  have l := dbl W x (m-1)
  have h := dbl W x (m+1)
  have i := plus W x (m-1)
  have j := plus W x (m+1)
  rw [show m-1-2 = m-3 by omega, show m-1+2 = m+1 by omega,
    show m-1-1 = m-2 by omega, show m-1+1 = m by omega] at u l
  rw [show m-1+1 = m by omega, show m-1+2 = m+1 by omega, show m-1-1 = m-2 by omega] at i
  rw [show m+1-2 = m-1 by omega, show m+1+2 = m+3 by omega,
    show m+1-1 = m by omega, show m+1+1 = m+2 by omega] at z h
  rw [show m+1+2 = m+3 by omega, show m+1-1 = m by omega, show m+1+1 = m+2 by omega] at j
  have aw : w W x (m-1) = w W x (m+1) := by simp [w]
  rw [aw] at u i
  rcases show n = 2*m ∨ n = 2*m+1 by omega with en | en
  · rw [en, show 2*m-2 = 2*(m-1) by ring, show 2*m+2 = 2*(m+1) by ring,
      show 2*m-1 = 2*(m-1)+1 by ring, l, h, i, plus, dbl,
      show w W x (2*m) = 1 by simp [w], one_mul]
    exact algEven _ _ _ _ _ _ _ _ _ _ u v z
  · rw [show w W x (m+2) = w W x m by simp [w]] at j
    have aa : w W x n = w W x (m+1)*w W x m := by
      rw [en]; by_cases e : Even m <;> simp [w, ← Int.not_even_iff_odd, e]
    rw [aa, en, show 2*m+1-2 = 2*(m-1)+1 by ring, show 2*m+1+2 = 2*(m+1)+1 by ring,
      show 2*m+1-1 = 2*m by ring, show 2*m+1+1 = 2*(m+1) by ring, i, j, dbl, h, plus]
    exact algOdd _ _ _ _ _ _ _ _ _ v z
termination_by n.toNat
decreasing_by all_goals omega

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

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  rintro K _ W hW n hn x ⟨hφ, hψ⟩
  exact DivisionSequence.coprime W x n (by omega) hψ hφ
