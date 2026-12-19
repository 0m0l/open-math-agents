import OMAStatements.S_oeis_a365397

open Nat Finset
namespace A365397Disproof
open OMA.S_oeis_a365397

private def sizes (n : ℕ) : Set ℕ :=
  {k | ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧
    MonotoneOn sumOfDivisors (A : Set ℕ) ∧ A.card = k}

private theorem sizes_bdd (n : ℕ) : BddAbove (sizes n) := by
  refine ⟨(Icc 1 n).card, ?_⟩
  rintro k ⟨A, hA, _, rfl⟩
  exact card_le_card hA

private theorem attain (n : ℕ) : longestMonotone n ∈ sizes n := by
  change sSup (sizes n) ∈ sizes n
  have hz : 0 ∈ sizes n := ⟨∅, empty_subset _, by simp [MonotoneOn], rfl⟩
  exact sSup_mem ⟨0, hz⟩ (sizes_bdd n)

private theorem prime_count_step (p : ℕ) (hp : Nat.Prime p) :
    primeCounting p = primeCounting (p - 1) + 1 := by
  rw [primeCounting_sub_one]
  change count Nat.Prime (p + 1) = count Nat.Prime p + 1
  rw [count_succ, if_pos hp]

private theorem next_count_step (p : ℕ) (hp : ¬ Nat.Prime (p + 1)) :
    primeCounting (p + 1) = primeCounting p := by
  change count Nat.Prime ((p + 1) + 1) = count Nat.Prime (p + 1)
  simp [count_succ, hp]

private theorem sigma_prime (p : ℕ) (hp : Nat.Prime p) : sumOfDivisors p = 1 + p := by
  rw [sumOfDivisors, hp.divisors, sum_insert, sum_singleton]
  simpa using hp.ne_one.symm

private theorem sigma_next (p : ℕ) (hp : 2 < p) : 1 + p ≤ sumOfDivisors (p + 1) := by
  unfold sumOfDivisors
  rw [add_comm 1 p]
  exact single_le_sum (f := id) (fun _ _ => zero_le _) (mem_divisors_self (p + 1) (by omega))

theorem impossible : ¬ (type_of% @OMA.S_oeis_a365397.main) := by
  rintro ⟨c, N, hN⟩
  obtain ⟨p, hpN, hp⟩ := exists_infinite_primes (N + 3)
  have hnpr : ¬ Nat.Prime (p + 1) := by
    have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    intro hprime
    have hdiv : 2 ∣ p + 1 := ⟨(p + 1) / 2, by omega⟩
    rcases hprime.eq_one_or_self_of_dvd 2 hdiv with h | h <;> omega
  have hinc : longestMonotone p = longestMonotone (p - 1) + 1 := by
    rw [hN p (by omega), hN (p - 1) (by omega), prime_count_step p hp]
    omega
  have heq : longestMonotone (p + 1) = longestMonotone p := by
    rw [hN (p + 1) (by omega), hN p (by omega), next_count_step p hnpr]
  obtain ⟨A, hA, hmono, hcard⟩ := attain p
  have hpA : p ∈ A := by
    by_contra hnA
    have hsmall : A ⊆ Icc 1 (p - 1) := by
      intro x hx
      obtain ⟨hx1, hxp⟩ := mem_Icc.mp (hA hx)
      have hne : x ≠ p := fun h => hnA (h ▸ hx)
      exact mem_Icc.mpr ⟨hx1, by omega⟩
    have hb : A.card ≤ longestMonotone (p - 1) :=
      le_csSup (sizes_bdd (p - 1)) (show A.card ∈ sizes (p - 1) from ⟨A, hsmall, hmono, rfl⟩)
    omega
  have hnew : p + 1 ∉ A := by
    intro h
    have := (mem_Icc.mp (hA h)).2
    omega
  have hbounded : insert (p + 1) A ⊆ Icc 1 (p + 1) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · obtain ⟨h1, h2⟩ := mem_Icc.mp (hA hx)
      exact mem_Icc.mpr ⟨h1, by omega⟩
  have hmononew : MonotoneOn sumOfDivisors (↑(insert (p + 1) A) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := mem_insert.mp (mem_coe.mp hx)
    have hy' := mem_insert.mp (mem_coe.mp hy)
    rcases hx' with rfl | hx'
    · have hyle := (mem_Icc.mp (hbounded (mem_coe.mp hy))).2
      have : y = p + 1 := by omega
      subst y
      exact le_rfl
    · rcases hy' with rfl | hy'
      · have hxp := (mem_Icc.mp (hA hx')).2
        calc
          sumOfDivisors x ≤ sumOfDivisors p := hmono hx' hpA hxp
          _ = 1 + p := sigma_prime p hp
          _ ≤ sumOfDivisors (p + 1) := sigma_next p (by omega)
      · exact hmono hx' hy' hxy
  have hb : (insert (p + 1) A).card ≤ longestMonotone (p + 1) :=
    le_csSup (sizes_bdd (p + 1)) (show (insert (p + 1) A).card ∈ sizes (p + 1) from
      ⟨_, hbounded, hmononew, rfl⟩)
  rw [card_insert_of_notMem hnew, hcard, heq] at hb
  omega

end A365397Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365397.main) :=
  A365397Disproof.impossible
