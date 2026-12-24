-- Credit: @MBimrose
import OMAReductions.R_oeis_a381464_R2
import Mathlib

/-!
# Sub-reduction `oeis-a381464.R2.H1.R2` (OEIS A381464, first-collision exclusion)

The merged step `oeis-a381464.R2.H1` (reductions/oeis-a381464.R2.lean, lines 596-603) forbids two
shapes for a first collision of the write schedule of OEIS A381464:

  D1(q,r,t) : a t = t + 1 ∧ t + 1 < q*r ∧ (2*t+1)^2 = q*(2*r)^2 + 1
  D2(q,r,t) : a t = t + 2 ∧ t + 2 < q*r ∧ (t+1)^2  = q*r^2 + 1

This file proves two infinite families of `R2.H1` outright and reduces the rest to one named
residual `H1res`:

* `not_shift_one_of_square` : if `q = c*c` then `D1` is arithmetically impossible;
* `not_shift_two_of_square` : if `q = c*c` then `D2` is arithmetically impossible;
  (these two remove every `q` that is a perfect square, `q = 4, 9, 16, ...`: infinite family)
* `not_shift_two_of_rq2` / `shift_two_rq2_no_sq` : `D2` is impossible for `r = q + 2`
  (the coprime split `q(q+2)^2+1 = (q+1)(q^2+3q+1)`; second infinite family);
* `main : H1res → R2.H1`, where `H1res` is `R2.H1` with `D1` allowed only for non-square `q` and
  `D2` allowed only for non-square `q` with `r ≠ q+2`.  Every removed case is proved in this file
  (no hypothesis is asserted because a computation measured it), and `H1res` is strictly weaker
  than `R2.H1` (it proves no instance that `R2.H1` does not).

The proofs are elementary and use no number theory beyond the ordering of `ℕ`: with `q = c*c` the two
equations become `t*(t+1) = (c*r)^2` and `(t+1)^2 = (c*r)^2 + 1`, i.e.

* a perfect square strictly between the consecutive squares `t^2` and `(t+1)^2`, and
* a perfect square strictly between the consecutive squares `(c*r)^2` and `(c*r+1)^2`,

both impossible.  Hence no collision of either shape has a square `q`: the removed family is infinite
(`q = 4, 9, 16, 25, ...`), and the residual is a strict weakening of `R2.H1` (`H1res` keeps every
instance of `R2.H1` with non-square `q`, and proves none of them).

Credit: statement `R2.H1` from `reductions/oeis-a381464.R2.lean` (merged).  The
"between consecutive squares" argument was suggested by the shape of the residual recorded in the
chain-picture frontier note for this problem.
-/

namespace OMA.R_oeis_a381464_R2_H1_R2

open OMA.S_oeis_a381464

/-! ## The two equations, in factored form -/

/-- `(2t+1)^2 = q(2r)^2 + 1` is equivalent to `t(t+1) = q r^2`. -/
lemma shift_one_eq {q r t : ℕ} (h : (2 * t + 1) ^ 2 = q * (2 * r) ^ 2 + 1) :
    t * (t + 1) = q * r ^ 2 := by
  have h4 : 4 * (t * (t + 1)) = 4 * (q * r ^ 2) := by nlinarith [h]
  exact Nat.mul_left_cancel (by norm_num : 0 < 4) h4

/-- A square strictly between two consecutive squares cannot exist. -/
lemma not_between_squares {x y : ℕ} (h1 : x ^ 2 < y ^ 2) (h2 : y ^ 2 < (x + 1) ^ 2) : False := by
  have h3 : x < y := by
    by_contra hle
    push_neg at hle
    exact absurd h1 (not_lt.mpr (pow_le_pow_left₀ (Nat.zero_le _) hle 2))
  have h4 : y < x + 1 := by
    by_contra hle
    push_neg at hle
    exact absurd h2 (not_lt.mpr (pow_le_pow_left₀ (Nat.zero_le _) hle 2))
  omega

/-! ## The square-index slice -/

/-- `D1` is impossible when `q` is a perfect square: `t(t+1) = (c*r)^2` would be a square strictly
between `t^2` and `(t+1)^2`. -/
theorem not_shift_one_of_square {q r t : ℕ} (hq : IsSquare q)
    (h : (2 * t + 1) ^ 2 = q * (2 * r) ^ 2 + 1) (ht : 1 ≤ t) : False := by
  obtain ⟨c, hc⟩ := hq
  have hq2 : q = c ^ 2 := by rw [hc]; ring
  rw [hq2] at h
  have hkey := shift_one_eq h
  have hsq : t * (t + 1) = (c * r) ^ 2 := by rw [hkey]; ring
  refine not_between_squares (x := t) (y := c * r) ?_ ?_
  · rw [← hsq]; nlinarith
  · rw [← hsq]; nlinarith

/-- `D2` is impossible when `q` is a perfect square: `(t+1)^2 = (c*r)^2 + 1` would be a square
strictly between `(c*r)^2` and `(c*r+1)^2`. -/
theorem not_shift_two_of_square {q r t : ℕ} (hq : IsSquare q) (hq2 : 2 ≤ q) (hqr : q < r)
    (h : (t + 1) ^ 2 = q * r ^ 2 + 1) : False := by
  obtain ⟨c, hc⟩ := hq
  have hq' : q = c ^ 2 := by rw [hc]; ring
  rw [hq'] at h
  have hcq : q = c * c := hc
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc
      omega
    · exact h0
  have hr : 0 < r := by omega
  have hcr : 1 ≤ c * r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hcpos.ne' hr.ne')
  have hsq : (t + 1) ^ 2 = (c * r) ^ 2 + 1 := by
    have e : c ^ 2 * r ^ 2 = (c * r) ^ 2 := by ring
    rw [e] at h
    exact h
  have h1 : (c * r) ^ 2 < (t + 1) ^ 2 := by omega
  have h2 : (t + 1) ^ 2 < (c * r + 1) ^ 2 := by
    rw [hsq]
    nlinarith
  have h3 : c * r < t + 1 := by
    by_contra hle
    push_neg at hle
    exact absurd h1 (not_lt.mpr (pow_le_pow_left₀ (Nat.zero_le _) hle 2))
  have h4 : t + 1 < c * r + 1 := by
    by_contra hle
    push_neg at hle
    exact absurd h2 (not_lt.mpr (pow_le_pow_left₀ (Nat.zero_le _) hle 2))
  omega


/-! ## The `r = q + 2` slice of `D2` (coprime split)

Copied (with credit) from the draft `O1_squeeze.lean` of this problem in the same repository,
which is not yet merged; the proof is self-contained. -/

/-- Coprime factors of a square are squares. -/
theorem sq_factor {u v w : ℕ} (c : u.Coprime v) (h : u * v = w ^ 2) : ∃ d : ℕ, u = d ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp c)) h

/-- `q^2 + 3*q + 1` is coprime to `q + 1`. -/
theorem coprime_quadratic (q : ℕ) : Nat.Coprime (q ^ 2 + 3 * q + 1) (q + 1) := by
  have h1 : q ^ 2 + 3 * q + 1 = (q + 1) * (q + 1) + q := by ring
  rw [h1, Nat.coprime_mul_left_add_left]
  exact (Nat.coprime_self_add_right (m := q) (n := 1)).mpr (Nat.coprime_one_right q)

/-- `q^2 + 3*q + 1` is never a perfect square (for `q ≥ 1`). -/
theorem quad_not_sq (q d : ℕ) (hq : 1 ≤ q) : q ^ 2 + 3 * q + 1 ≠ d ^ 2 := by
  intro hd
  have e1 : q ^ 2 + 3 * q + 1 = (q + 1) ^ 2 + q := by ring
  have e2 : (q + 2) ^ 2 = (q ^ 2 + 3 * q + 1) + (q + 3) := by ring
  have h1 : (q + 1) ^ 2 < d ^ 2 := by
    rw [← hd, e1]
    exact Nat.lt_add_of_pos_right (by omega)
  have h2 : d ^ 2 < (q + 2) ^ 2 := by
    rw [e2, hd]
    exact Nat.lt_add_of_pos_right (by omega)
  have h3 : q + 1 < d := (Nat.pow_lt_pow_iff_left two_ne_zero).mp h1
  have h4 : d < q + 2 := (Nat.pow_lt_pow_iff_left two_ne_zero).mp h2
  omega

/-- `(t+1)^2 = q*(q+2)^2 + 1` has no solution with `q ≥ 1`. -/
theorem shift_two_rq2_no_sq (q t : ℕ) (hq : 1 ≤ q) : (t + 1) ^ 2 ≠ q * (q + 2) ^ 2 + 1 := by
  intro h
  have hfac : q * (q + 2) ^ 2 + 1 = (q + 1) * (q ^ 2 + 3 * q + 1) := by ring
  have hprod : (q ^ 2 + 3 * q + 1) * (q + 1) = (t + 1) ^ 2 := by
    rw [mul_comm, ← hfac, ← h]
  obtain ⟨d, hd⟩ := sq_factor (coprime_quadratic q) hprod
  exact quad_not_sq q d hq hd

/-- `D2` is impossible when `r = q + 2` (any `q ≥ 1`, square or not). -/
theorem not_shift_two_of_rq2 {q r t : ℕ} (hq : 1 ≤ q) (hr : r = q + 2)
    (h : (t + 1) ^ 2 = q * r ^ 2 + 1) : False := by
  rw [hr] at h
  exact shift_two_rq2_no_sq q t hq h

/-! ## The residual and the reduction -/

/-- Residual 1 of `oeis-a381464.R2.H1`: the shift-one disjunct, for non-square `q` only. -/
def H1 : Prop :=
  ∀ q r t : ℕ, 2 ≤ q → q < r → r < t → a q = r → a r = q * r → st (t - 2) t = 0 →
    (∀ i : ℕ, 2 ≤ i → i < t → st (i - 2) i = 0 → a i < i + 3) →
    ¬ IsSquare q →
    ¬ (a t = t + 1 ∧ t + 1 < q * r ∧ (2 * t + 1) ^ 2 = q * (2 * r) ^ 2 + 1)

/-- Residual 2 of `oeis-a381464.R2.H1`: the shift-two disjunct, for non-square `q` and `r ≠ q+2`. -/
def H2 : Prop :=
  ∀ q r t : ℕ, 2 ≤ q → q < r → r < t → a q = r → a r = q * r → st (t - 2) t = 0 →
    (∀ i : ℕ, 2 ≤ i → i < t → st (i - 2) i = 0 → a i < i + 3) →
    ¬ IsSquare q → r ≠ q + 2 →
    ¬ (a t = t + 2 ∧ t + 2 < q * r ∧ (t + 1) ^ 2 = q * r ^ 2 + 1)

/-- `H1` and `H2` imply the merged step `oeis-a381464.R2.H1`: the removed cases (square `q`, and
`r = q+2` with shift two) are proved in this file. -/
theorem main : H1 → H2 → OMA.R_oeis_a381464_R2.H1 := by
  intro h1 h2 q r t hq hqr hrt haq har hfree hear hconj
  by_cases hsq : IsSquare q
  · rcases hconj with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
    · exact not_shift_one_of_square hsq heq (by omega)
    · exact not_shift_two_of_square hsq hq hqr heq
  · rcases hconj with ⟨hat, hlt, heq⟩ | ⟨hat, hlt, heq⟩
    · exact h1 q r t hq hqr hrt haq har hfree hear hsq ⟨hat, hlt, heq⟩
    · by_cases hrq : r = q + 2
      · exact not_shift_two_of_rq2 (by omega) hrq heq
      · exact h2 q r t hq hqr hrt haq har hfree hear hsq hrq ⟨hat, hlt, heq⟩

end OMA.R_oeis_a381464_R2_H1_R2
