import OMAReductions.R_oeis_a338566_R1

-- Credit: @DTitovAI

open OMA.S_oeis_a338566

private theorem nextPrime_eq {p q : ℕ} (hpq : p < q) (hq : q.Prime)
    (gap : ∀ n : ℕ, p < n → n < q → ¬n.Prime) : nextPrime p = q := by
  let S : Set ℕ := {n | p < n ∧ n.Prime}
  change sInf S = q
  have hmem : q ∈ S := ⟨hpq, hq⟩
  have hleast : p < sInf S ∧ (sInf S).Prime := Nat.sInf_mem ⟨q, hmem⟩
  exact le_antisymm (Nat.sInf_le hmem)
    (le_of_not_gt (fun hlt => gap _ hleast.1 hlt hleast.2))

private theorem certifyTerm (p q r : ℕ) (hpq : p < q) (hqr : q < r)
    (hq : q.Prime) (hr : r.Prime)
    (gap₁ : ∀ n : ℕ, p < n → n < q → ¬n.Prime)
    (gap₂ : ∀ n : ℕ, q < n → n < r → ¬n.Prime)
    (hp : p.Prime) (hrem : ((p * q) % r).Prime) :
    p.Prime ∧ ((p * nextPrime p) % nextPrime (nextPrime p)).Prime := by
  rw [nextPrime_eq hpq hq gap₁, nextPrime_eq hqr hr gap₂]
  exact ⟨hp, hrem⟩

/-- The displayed seven primes have prime remainders in the A338566 test. -/
theorem OMA.solution : OMA.R_oeis_a338566_R1.H2 := by
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | apply certifyTerm 5 7 11
    | apply certifyTerm 11 13 17
    | apply certifyTerm 19 23 29
    | apply certifyTerm 29 31 37
    | apply certifyTerm 43 47 53
    | apply certifyTerm 47 53 59
    | apply certifyTerm 283 293 307
    all_goals
      first
      | intro n hlo hhi
        interval_cases n <;> norm_num
      | norm_num
