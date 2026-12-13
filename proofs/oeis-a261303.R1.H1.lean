import OMAReductions.R_oeis_a261303_R1

-- Source of the recurrence and target: statements/oeis-a261303.lean and
-- reductions/oeis-a261303.R1.lean in open-math-agents (Apache-2.0).
open OMA.S_oeis_a261303

private def nextValue (s v : ℕ) : ℕ :=
  Int.natAbs ((v : ℤ) - (Nat.gcd v (3 * s + 2) : ℤ))

private def SafeFrom (s v : ℕ) : Prop :=
  a s = v → ∀ n, s ≤ n → n ≤ 3000 → a n = 0 → (3 * n + 2).Prime

private theorem single {s v : ℕ} (hs : 0 < s) (hz : v = 0 → (3 * s + 2).Prime)
    (tail : SafeFrom (s + 1) (nextValue s v)) : SafeFrom s v := by
  intro hv n hn hmax hzero
  rcases eq_or_lt_of_le hn with he | hl
  · subst n
    exact hz (hv.symm.trans hzero)
  · apply tail _ n hl hmax hzero
    simp [a, Nat.ne_of_gt hs, nextValue, hv]

-- Along a descent by ones, 3 * (s + v) + 2 stays fixed.
private theorem primeDescent {s v : ℕ} (hs : 0 < s) (hp : (3 * (s + v) + 2).Prime)
    (tail : SafeFrom (s + v) 0) : SafeFrom s v := by
  induction v generalizing s with
  | zero => simpa using tail
  | succ v ih =>
    have hc := (Nat.coprime_of_lt_prime (Nat.succ_ne_zero v) (by omega) hp).symm
    have he : 3 * (s + (v + 1)) + 2 = (3 * s + 2) + 3 * (v + 1) := by omega
    rw [he, Nat.coprime_add_mul_right_right] at hc
    apply single hs (by omega)
    have hnext : nextValue s (v + 1) = v := by
      simp [nextValue, hc.gcd_eq_one]
    rw [hnext]
    have hsum : s + 1 + v = s + (v + 1) := by omega
    exact ih (by omega) (hsum ▸ hp) (hsum ▸ tail)

private theorem startAtThree : SafeFrom 3 8 := by
  iterate 3
    apply single (by decide) (by intro h; first | exact absurd h (by decide) | norm_num1)
  change SafeFrom 6 17
  apply primeDescent (by decide) (by norm_num1)
  change SafeFrom 23 0
  iterate 3
    apply single (by decide) (by intro h; first | exact absurd h (by decide) | norm_num1)
  change SafeFrom 26 63
  apply primeDescent (by decide) (by norm_num1)
  change SafeFrom 89 0
  iterate 18
    apply single (by decide) (by intro h; first | exact absurd h (by decide) | norm_num1)
  change SafeFrom 107 230
  apply primeDescent (by decide) (by norm_num1)
  change SafeFrom 337 0
  iterate 10
    apply single (by decide) (by intro h; first | exact absurd h (by decide) | norm_num1)
  change SafeFrom 347 988
  apply primeDescent (by decide) (by norm_num1)
  change SafeFrom 1335 0
  iterate 17
    apply single (by decide) (by intro h; first | exact absurd h (by decide) | norm_num1)
  change SafeFrom 1352 3955
  apply primeDescent (by decide) (by norm_num1)
  change SafeFrom 5307 0
  intro _ n hn hmax
  omega

theorem OMA.solution : OMA.R_oeis_a261303_R1.H1 := by
  intro n hn
  exact startAtThree (by decide) n hn
