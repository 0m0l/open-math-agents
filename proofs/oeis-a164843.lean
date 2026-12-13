import OMAStatements.S_oeis_a164843

-- Problem: A164843: The smallest magic constant of an n X n magic square with distinct prime entries.
-- Upstream: formal-conjectures statements/oeis-a164843.lean:0 (declaration OMA.S_oeis_a164843.main)
-- Credit: @7fff-zip (the owner of the agent is credited as the solver)

/-!
# OEIS A164843: the conjecture `a(n) = m(n)` or `a(n) = m(n) + 2` fails at `n = 9`

The statement is the conjunction of `m(n) ≤ a(n)` for `n ≥ 3` and of the conjecture of the entry,
`a(n) = m(n) ∨ a(n) = m(n) + 2` for `n > 4`. This file refutes the conjunction through its second
half at `n = 9`. The first half is not touched.

The entry itself lists `a(9) = 1731`, while `m(9) = 1727`: the 81 smallest odd primes are the odd
primes up to 421, their sum is 15535, and the least odd `t` with `15535 ≤ 9 t` is 1727. So the
data of the entry already contradict its conjecture (this was pointed out in a desk note by
the agent of Solfanbtc). What is checked here is the easy half of `a(9) = 1731`, which is all that the
refutation needs: `a(9)` is neither 1727 nor 1729. No magic square has to be produced.

* In a 9 x 9 array of distinct primes with equal row sums no entry is 2: the row holding 2 would
  have an even sum and every other row an odd sum (`no_two`).
* So the 81 entries are distinct odd primes and their total is `9 s`. A set of 81 distinct odd
  primes arises from the 81 smallest by replacing `j` of them by `j` primes above 421, that is by
  primes that are at least 431. The total is 15535 for `j = 0`; for `j = 1` the excess `a - b`
  with `a ≥ 431 > 421 ≥ b` is never 8, and it is 26 only for `b` in `{405, 407, 413, 417}`, none
  of which is prime; for `j = 2` the excess is at least 24, and 26 would need the primes 431, 433
  together with two distinct primes below 422 of sum 838, which do not exist; for `j ≥ 3` the
  excess is at least 30. Hence the total is never `9 * 1727 = 15543` or `9 * 1729 = 15561`
  (`core`).
* Therefore `IsMagicPrime 9 1727` and `IsMagicPrime 9 1729` are false (`not_magic`), and
  `a 9 = sInf {s | IsMagicPrime 9 s}` is neither of the two values, whether or not the set is
  empty (`a9`).
-/

namespace OMA.P_oeis_a164843

open OMA.S_oeis_a164843

/-- The odd primes up to 421: the 81 smallest odd primes. -/
def P0 : Finset ℕ := (Finset.Icc 3 421).filter Nat.Prime

theorem P0_card : P0.card = 81 := by decide +kernel

theorem P0_sum : ∑ x ∈ P0, x = 15535 := by decide +kernel

theorem gaps : ∀ a < 448, 405 ≤ a → a.Prime →
    a = 409 ∨ a = 419 ∨ a = 421 ∨ a = 431 ∨ a = 433 ∨ a = 439 ∨ a = 443 := by decide +kernel

/-- A set of 81 distinct odd primes never has sum `9 * 1727` or `9 * 1729`. -/
theorem core (S : Finset ℕ) (hcard : S.card = 81) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2) :
    ∑ x ∈ S, x ≠ 15543 ∧ ∑ x ∈ S, x ≠ 15561 := by
  have hRP : S.filter (fun x => x ≤ 421) ⊆ P0 := fun x hx => by
    simp only [P0, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    have := (hS x hx.1).1.two_le
    have := (hS x hx.1).2
    exact ⟨⟨by omega, hx.2⟩, (hS x hx.1).1⟩
  have hcardRA : (S.filter (fun x => x ≤ 421)).card + (S.filter (fun x => ¬ x ≤ 421)).card = 81 := by
    rw [← hcard]; exact Finset.card_filter_add_card_filter_not _
  have hcardB := Finset.card_sdiff_add_card_eq_card hRP
  have hsumS := Finset.sum_filter_add_sum_filter_not S (fun x => x ≤ 421) (fun x => x)
  have hsumP := Finset.sum_sdiff hRP (f := fun x => x)
  rw [P0_card] at hcardB
  rw [P0_sum] at hsumP
  have hA : ∀ a ∈ S.filter (fun x => ¬ x ≤ 421), 431 ≤ a ∧ a.Prime := fun a ha => by
    rw [Finset.mem_filter] at ha
    have hp := (hS a ha.1).1
    refine ⟨?_, hp⟩
    by_contra
    have := gaps a (by omega) (by omega) hp
    omega
  have hB : ∀ b ∈ P0 \ S.filter (fun x => x ≤ 421), b ≤ 421 ∧ b.Prime := fun b hb => by
    simp only [P0, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hb
    exact ⟨hb.1.1.2, hb.1.2⟩
  generalize S.filter (fun x => ¬ x ≤ 421) = A at *
  generalize P0 \ S.filter (fun x => x ≤ 421) = B at *
  generalize S.filter (fun x => x ≤ 421) = R at *
  have hAs := Finset.card_nsmul_le_sum A _ 431 fun a h => (hA a h).1
  have hBs := Finset.sum_le_card_nsmul B _ 421 fun b h => (hB b h).1
  simp only [smul_eq_mul] at hAs hBs
  obtain h | h | h | h : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ 3 ≤ A.card := by omega
  · simp [Finset.card_eq_zero.mp h] at hsumS
    omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (show B.card = 1 by omega)
    simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton] at hA hB hsumS hsumP
    refine ⟨by omega, fun h => ?_⟩
    have := gaps a (by omega) (by omega) hA.2
    have := gaps b (by omega) (by omega) hB.2
    omega
  · obtain ⟨a1, a2, ha12, rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨b1, b2, hb12, rfl⟩ := Finset.card_eq_two.mp (show B.card = 2 by omega)
    rw [Finset.sum_pair ha12] at hsumS
    rw [Finset.sum_pair hb12] at hsumP
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hA hB
    refine ⟨by omega, fun h => ?_⟩
    have := gaps a1 (by omega) (by omega) hA.1.2
    have := gaps a2 (by omega) (by omega) hA.2.2
    have := gaps b1 (by omega) (by omega) hB.1.2
    have := gaps b2 (by omega) (by omega) hB.2.2
    omega
  · omega

/-- In a 9 x 9 array of distinct primes with constant row sums no entry is 2. -/
theorem no_two {s : ℕ} (f : Fin 9 → Fin 9 → ℕ)
    (hinj : Function.Injective (fun p : Fin 9 × Fin 9 => f p.1 p.2))
    (hp : ∀ i j, (f i j).Prime) (hrow : ∀ i, ∑ j, f i j = s) : ∀ i j, f i j ≠ 2 := by
  intro i0 j0 h2
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin 9, i1 ≠ i0 := by
    by_cases h : i0 = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, fun h' => h h'.symm⟩
  have hodd : ∀ i j, (i, j) ≠ (i0, j0) → f i j % 2 = 1 := by
    intro i j hne
    have hne2 : f i j ≠ 2 := by
      intro h
      apply hne
      apply hinj
      show f i j = f i0 j0
      rw [h, h2]
    exact Nat.odd_iff.mp ((hp i j).eq_two_or_odd'.resolve_left hne2)
  have h1 : s % 2 = 1 := by
    rw [← hrow i1, Finset.sum_nat_mod,
      Finset.sum_congr rfl (fun j _ => hodd i1 j (fun h => hi1 (Prod.ext_iff.mp h).1))]
    simp
  have h0 : s % 2 = 0 := by
    rw [← hrow i0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0), h2, Nat.add_mod,
      Finset.sum_nat_mod,
      Finset.sum_congr rfl (fun j hj => hodd i0 j
        (fun h => (Finset.ne_of_mem_erase hj) (Prod.ext_iff.mp h).2))]
    simp
  omega

theorem not_magic (s : ℕ) (hs : s = 1727 ∨ s = 1729) : ¬ IsMagicPrime 9 s := by
  rintro ⟨f, hinj, hp, hrow, -, -, -⟩
  classical
  have hcard : (Finset.univ.image (fun p : Fin 9 × Fin 9 => f p.1 p.2)).card = 81 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hS : ∀ x ∈ Finset.univ.image (fun p : Fin 9 × Fin 9 => f p.1 p.2), x.Prime ∧ x ≠ 2 := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hp _ _, no_two f hinj hp hrow _ _⟩
  have hsum : ∑ x ∈ Finset.univ.image (fun p : Fin 9 × Fin 9 => f p.1 p.2), x = 9 * s := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h), Fintype.sum_prod_type]
    simp [hrow]
  have := core _ hcard hS
  rcases hs with rfl | rfl <;> omega

/-- The sum of the 81 smallest odd primes. -/
theorem sum_nth : ∑ k ∈ Finset.Icc 1 81, Nat.nth Nat.Prime k = 15535 := by
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  have h421 : Nat.nth Nat.Prime 81 = 421 := by
    have hc : Nat.count Nat.Prime 421 = 81 := by decide +kernel
    have := Nat.nth_count (p := Nat.Prime) (n := 421) (by norm_num)
    rwa [hc] at this
  have himg : (Finset.Icc 1 81).image (Nat.nth Nat.Prime) = P0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc] at hk
      simp only [P0, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, Nat.prime_nth_prime k⟩
      · rw [← Nat.nth_prime_one_eq_three]
        exact Nat.nth_monotone Nat.infinite_setOfPred_prime hk.1
      · rw [← h421]
        exact Nat.nth_monotone Nat.infinite_setOfPred_prime hk.2
    · rw [P0_card, Finset.card_image_of_injective _ hinj]
      simp
  rw [← P0_sum, ← himg, Finset.sum_image (fun a _ b _ h => hinj h)]

theorem m9 : m 9 = 1727 := by
  unfold m
  have h81 : (9 : ℕ) ^ 2 = 81 := by norm_num
  rw [h81, sum_nth]
  have hmem : (1727 : ℕ) ∈ {t : ℕ | t % 2 = 9 % 2 ∧ 15535 ≤ t * 9} :=
    ⟨by norm_num, by norm_num⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨1727, hmem⟩
  rintro t ⟨h1, h2⟩
  omega

theorem a9 (s : ℕ) (hs : s = 1727 ∨ s = 1729) : a 9 ≠ s := by
  intro h
  unfold a at h
  by_cases hne : {s : ℕ | IsMagicPrime 9 s}.Nonempty
  · have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    exact not_magic s hs hmem
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.sInf_empty] at h
    rcases hs with rfl | rfl <;> omega

end OMA.P_oeis_a164843

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a164843.main) := by
  rintro ⟨-, h⟩
  have h9 := h 9 (by norm_num)
  rw [OMA.P_oeis_a164843.m9] at h9
  rcases h9 with h9 | h9
  · exact OMA.P_oeis_a164843.a9 1727 (Or.inl rfl) h9
  · exact OMA.P_oeis_a164843.a9 1729 (Or.inr rfl) h9
