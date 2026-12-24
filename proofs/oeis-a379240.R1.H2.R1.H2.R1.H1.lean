import OMAReductions.R_oeis_a379240_R1_H2_R1_H2_R1

open OMA.S_oeis_a379240

private theorem pr_zero : pr 0 = 2 := Nat.nth_prime_zero_eq_two

private theorem pr_one : pr 1 = 3 := Nat.nth_prime_one_eq_three

private theorem pr_strict : StrictMono pr :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem prime_gap {k : ℕ} (hk : k ≠ 0) : pr k + 2 ≤ pr (k + 1) := by
  have lt : pr k < pr (k + 1) := pr_strict k.lt_succ_self
  have ne {i : ℕ} (hi : i ≠ 0) : pr i ≠ 2 := by
    rw [← pr_zero]
    exact fun h => hi (pr_strict.injective h)
  have odd1 : Odd (pr k) := (Nat.prime_nth_prime k).odd_of_ne_two (ne hk)
  have odd2 : Odd (pr (k + 1)) := (Nat.prime_nth_prime (k + 1)).odd_of_ne_two (ne (by omega))
  obtain ⟨u, hu⟩ := odd1
  obtain ⟨v, hv⟩ := odd2
  omega

theorem OMA.solution : OMA.R_oeis_a379240_R1_H2_R1_H2_R1.H1 := by
  intro n
  let carry := fun k => (∑ l ∈ Finset.range k, n.factorization (pr l) * P l) / P k
  have base : carry 0 = 0 := by simp [carry]
  have step (k : ℕ) :
      carry (k + 1) = (n.factorization (pr k) + carry k) / pr k := by
    have weight : P (k + 1) = P k * pr k := by simp [P, Finset.prod_range_succ]
    have pos : 0 < P k := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
    dsimp only [carry]
    rw [weight, ← Nat.div_div_eq_div_mul, Finset.sum_range_succ,
      mul_comm (n.factorization (pr k)) (P k), Nat.add_mul_div_left _ _ pos, add_comm]
  intro k
  change (∀ l < k, n.factorization (pr l) ≤ if l = 0 then 3 else pr l ^ 2 + 1) →
    carry k ≤ pr k - 2
  induction k with
  | zero =>
    intro _
    simp [base]
  | succ k ih =>
    intro limits
    have prior := ih fun l hl => limits l (hl.trans k.lt_succ_self)
    have current := limits k k.lt_succ_self
    rw [step]
    by_cases hz : k = 0
    · subst k
      have htwo : n.factorization 2 ≤ 3 := by simpa [pr_zero] using current
      rw [pr_zero, base, Nat.add_zero, show pr (0 + 1) = 3 from pr_one]
      omega
    · simp only [if_neg hz] at current
      have hp : (pr k).Prime := Nat.prime_nth_prime k
      have hgap := prime_gap hz
      have bound : n.factorization (pr k) + carry k < (pr k + 1) * pr k := by
        have htwo := hp.two_le
        have hcarry : carry k + 2 ≤ pr k := by omega
        nlinarith
      have small := (Nat.div_lt_iff_lt_mul hp.pos).mpr bound
      omega
