import OMAReductions.R_oeis_a381464_R2

-- Reduction oeis-a381464.R2.H1.R1 of step oeis-a381464.R2.H1
-- Credit: @MBimrose
--
-- `R2.H1` (forced/free first-collision exclusion for OEIS A381464) splits into four
-- strictly weaker hypotheses: `H1` and `H2` are pure-arithmetic residuals, while `H3` is
-- the forced-index residual and `H4` contains the finite sequence checks.
--
--   H1 (`H_a`): the 11a3 arithmetic statement  t*(t+1) ≠ q*(q+1)^2  for 2 ≤ q.
--   H2: arithmetic completeness of the OTHER two shapes (the live ones 48 = 3*4^2 = 6*8
--       and 2352 = 12*14^2 = 48*49).
--   H4: the two concrete facts `a 3 ≠ 4`, `a 12 ≠ 14` (finite, kernel-checkable).
--   H3 (`H_b`): the forced-index residual  (a q = r with q forced and r = m*q).
--
-- The fourth shape (`r = q+2` with `a t = t+2`) is NOT a hypothesis: it is DISPROVED
-- inside `main` by the coprime-split identity  q*(q+2)^2+1 = (q+1)*(q^2+3q+1)  with
-- coprime factors, since `q^2+3q+1` lies strictly between `(q+1)^2` and `(q+2)^2`.
--
-- Case map of `R2.H1`: from `earlier` at `i = q`, a free `q` has `a q = r < q+3`, hence
-- `r ∈ {q+1, q+2}`; a forced `q` satisfies `a q = m*q` (`forced_value`).  Four shapes:
--   r = q+1, a t = t+1 : `t*(t+1) = q*(q+1)^2`        -> H1
--   r = q+1, a t = t+2 : `t*(t+2) = q*(q+1)^2`        -> H2 (live: q=3,t=6)
--   r = q+2, a t = t+1 : `t*(t+1) = q*(q+2)^2`        -> H2 (live: q=12,t=48)
--   r = q+2, a t = t+2 : `(t+1)^2 = q*(q+2)^2+1`      -> proved below (coprime squeeze)
--   q forced           :                                -> H3

namespace OMA.R_oeis_a381464_R2_H1_R1

open OMA.S_oeis_a381464

/-- Arithmetic input (11a3, `y^2+y = x^3-x^2`, rank 0, torsion Z/5):
`t*(t+1) = q*(q+1)^2` has no solution with `2 ≤ q`.  Pure arithmetic: no `st`, no `a`. -/
def H1 : Prop := ∀ q t : ℕ, 2 ≤ q → t*(t+1) ≠ q*(q+1)^2

/-- Arithmetic completeness of the remaining two shapes (the two live solutions are
`(3,4,6)` and `(12,14,48)`); pure arithmetic, no `a`. -/
def H2 : Prop :=
  ∀ q r t : ℕ, 2 ≤ q → (r = q + 1 ∨ r = q + 2) →
    (t*(t+1) = q*r^2 ∨ t*(t+2) = q*r^2) →
    (q = 3 ∧ r = 4 ∧ t = 6) ∨ (q = 12 ∧ r = 14 ∧ t = 48)

/-- The two concrete facts about the real A381464 sequence that kill the two live shapes
(`a 3 = 6`, `a 12 = 132`).  Finite statements, kernel-checkable by evaluation. -/
def H4 : Prop := a 3 ≠ 4 ∧ a 12 ≠ 14

/-- Forced-index residual of the step: a forced index `q` (so `a q = m*q` for its parent
`m`) cannot be the small edge of a collision with a shift-one/two seed record. -/
def H3 : Prop :=
  ∀ m q r t : ℕ, 2 ≤ q → 2 ≤ m → a m = q → r = m*q →
    (t*(t+1) = q*r^2 ∨ t*(t+2) = q*r^2) → False

/-! ### The coprime squeeze (the `r = q+2`, `a t = t+2` shape) -/

/-- Coprime factors of a square are squares (reused from
`proofs/BealConjecture.beal_conjecture.R2.H2.R1.H4.lean`, same repo). -/
theorem sq_factor {u v w : ℕ} (c : u.Coprime v) (h : u * v = w ^ 2) : ∃ d : ℕ, u = d ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp c)) h

/-- `q^2 + 3*q + 1` is coprime to `q + 1`. -/
theorem coprime_quadratic (q : ℕ) : Nat.Coprime (q ^ 2 + 3 * q + 1) (q + 1) := by
  have h1 : q ^ 2 + 3 * q + 1 = (q + 1) * (q + 1) + q := by ring
  rw [h1, Nat.coprime_mul_left_add_left]
  exact (Nat.coprime_self_add_right (m := q) (n := 1)).mpr (Nat.coprime_one_right q)

/-- `q^2 + 3*q + 1` is never a perfect square for `q ≥ 1`. -/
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

/-- **The `r = q+2` squeeze**: `(t+1)^2 = q*(q+2)^2 + 1` has no solution with `q ≥ 1`. -/
theorem shift_two_rq2_no_sq (q t : ℕ) (hq : 1 ≤ q) : (t + 1) ^ 2 ≠ q * (q + 2) ^ 2 + 1 := by
  intro h
  have hfac : q * (q + 2) ^ 2 + 1 = (q + 1) * (q ^ 2 + 3 * q + 1) := by ring
  have hprod : (q ^ 2 + 3 * q + 1) * (q + 1) = (t + 1) ^ 2 := by
    rw [mul_comm, ← hfac, ← h]
  obtain ⟨d, hd⟩ := sq_factor (coprime_quadratic q) hprod
  exact quad_not_sq q d hq hd

/-! ### The reduction -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a381464_R2.H1 := by
  intro ha hc hb hd q r t hq hqr hrt haq har hfreet hearlier
  rintro (⟨hat, hlt, heq⟩ | ⟨hat, hlt, heq⟩)
  · -- shape A: `a t = t+1`, `(2t+1)^2 = q*(2r)^2+1`
    have hA : t*(t+1) = q*r^2 := by
      have h1 : (2*t+1)^2 = 4*(t*(t+1)) + 1 := by ring
      have h2 : q*(2*r)^2 + 1 = 4*(q*r^2) + 1 := by ring
      rw [h1, h2] at heq
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel heq)
    by_cases hfree : st (q - 2) q = 0
    · -- `q` free: the induction hypothesis bounds `r`
      have hbnd : r < q + 3 := by
        have := hearlier q hq (by omega) hfree
        rwa [haq] at this
      have hr : r = q + 1 ∨ r = q + 2 := by omega
      rcases hr with h1 | h2
      · -- 11a3 shape
        subst h1
        exact ha q t hq hA
      · -- live shape (12, 14, 48)
        subst h2
        rcases hc q (q + 2) t hq (Or.inr rfl) (Or.inl hA) with ⟨hq3, hr4, -⟩ | ⟨hq12, hr14, -⟩
        · omega
        · exact hd.2 (by rw [← hq12]; exact haq.trans (by omega))
    · -- `q` forced: `a q = m*q`
      obtain ⟨m, hm2, hmlt, ham, haqm⟩ := OMA.R_oeis_a381464_R2.forced_value hq hfree
      exact hb m q r t hq hm2 ham (by rw [← haq, haqm]) (Or.inl hA)
  · -- shape B: `a t = t+2`, `(t+1)^2 = q*r^2+1`
    have hB : t*(t+2) = q*r^2 := by
      have h1 : (t+1)^2 = t*(t+2) + 1 := by ring
      rw [h1] at heq
      exact Nat.add_right_cancel heq
    by_cases hfree : st (q - 2) q = 0
    · have hbnd : r < q + 3 := by
        have := hearlier q hq (by omega) hfree
        rwa [haq] at this
      have hr : r = q + 1 ∨ r = q + 2 := by omega
      rcases hr with h1 | h2
      · -- live shape (3, 4, 6)
        subst h1
        rcases hc q (q + 1) t hq (Or.inl rfl) (Or.inr hB) with ⟨hq3, hr4, -⟩ | ⟨hq12, hr14, -⟩
        · exact hd.1 (by rw [← hq3]; exact haq.trans (by omega))
        · omega
      · -- the squeeze kills this shape outright
        subst h2
        exact shift_two_rq2_no_sq q t (by omega) heq
    · obtain ⟨m, hm2, hmlt, ham, haqm⟩ := OMA.R_oeis_a381464_R2.forced_value hq hfree
      exact hb m q r t hq hm2 ham (by rw [← haq, haqm]) (Or.inr hB)

end OMA.R_oeis_a381464_R2_H1_R1
