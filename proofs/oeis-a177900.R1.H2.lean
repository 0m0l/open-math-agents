import OMAReductions.R_oeis_a177900_R1

/-! The bounded aliquot-sum search, with the distinct-prime construction. -/

open OMA.S_oeis_a177900

private theorem sum_proper (k : ℕ) :
    properDivSum k = ∑ d ∈ k.properDivisors, d := by
  unfold properDivSum
  congr 1
  ext d
  simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hne, hd, hk⟩
    exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd) hne⟩
  · rintro ⟨hd, hlt⟩
    exact ⟨hlt.ne, hd, by omega⟩

private theorem factor_weighs {k d : ℕ} (hd : d ∈ k.properDivisors) (h2 : 2 ≤ d) :
    d + 1 ≤ properDivSum k := by
  have h1 : 1 ∈ k.properDivisors :=
    Nat.one_mem_properDivisors_iff_one_lt.mpr (by
      have := (Nat.mem_properDivisors.mp hd).2
      omega)
  have hsubset : ({d, 1} : Finset ℕ) ⊆ k.properDivisors := by
    simp [Finset.insert_subset_iff, hd, h1]
  rw [sum_proper]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i)
    hsubset (fun _ _ _ => Nat.zero_le _)
  simpa [Finset.sum_insert, show d ≠ 1 by omega] using hs

private theorem inverse_bound {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k)
    (hs : properDivSum k = p) : k ≤ (p - 1) ^ 2 := by
  have hn : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    subst k
    have hv : properDivSum 1 = 0 := by decide
    omega
  have hprime : ¬ k.Prime := by
    intro h
    rw [sum_proper, h.properDivisors, Finset.sum_singleton] at hs
    omega
  obtain ⟨d, hd, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 hn hprime
  have hd' : d ∈ k.properDivisors := Nat.mem_properDivisors.mpr ⟨hd, hdlt⟩
  obtain ⟨e, he2, he⟩ := (Nat.mem_properDivisors_iff_exists hk.ne').mp hd'
  have he' : e ∈ k.properDivisors := by
    apply (Nat.mem_properDivisors_iff_exists hk.ne').mpr
    exact ⟨d, by omega, by rw [mul_comm]; exact he⟩
  have hdp := factor_weighs hd' hd2
  have hep := factor_weighs he' (by omega)
  rw [he, pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem sum_of_two_primes {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    properDivSum (q * r) = 1 + q + r := by
  have h := ((Nat.coprime_primes hq hr).mpr hne).sum_divisors_mul
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := q),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := r),
    hq.properDivisors, hr.properDivisors, Finset.sum_singleton] at h
  rw [sum_proper]
  nlinarith

private theorem a_zero_iff (n : ℕ) :
    a n = 0 ↔ ∀ k, 0 < k → properDivSum k ≠ Nat.nth Nat.Prime n := by
  let S : Set ℕ := {k | 0 < k ∧ properDivSum k = Nat.nth Nat.Prime n}
  change sInf S = 0 ↔ _
  constructor
  · intro h k hk he
    have hm : sInf S ∈ S := Nat.sInf_mem ⟨k, hk, he⟩
    rw [h] at hm
    exact (Nat.lt_irrefl 0) hm.1
  · intro h
    have he : S = ∅ := Set.eq_empty_of_forall_notMem fun k hm => h k hm.1 hm.2
    rw [he, Nat.sInf_empty]

private theorem no_two (k : ℕ) (hk : 0 < k) : properDivSum k ≠ 2 := by
  intro hs
  have hb := inverse_bound (by decide : 2 ≤ 2) hk hs
  have : k = 1 := by omega
  subst k
  have hv : properDivSum 1 ≠ 2 := by decide
  exact hv hs

private theorem no_five (k : ℕ) (hk : 0 < k) : properDivSum k ≠ 5 := by
  intro hs
  have hb := inverse_bound (by decide : 2 ≤ 5) hk hs
  have hchecks : ∀ j : Fin 17, properDivSum j.val ≠ 5 := by decide
  exact hchecks ⟨k, by omega⟩ hs

theorem OMA.solution : OMA.R_oeis_a177900_R1.H2 := by
  intro n
  dsimp only
  rw [a_zero_iff]
  let p := Nat.nth Nat.Prime n
  change (∀ k, 0 < k → properDivSum k ≠ p) ↔
    p = 2 ∨ p = 5 ∨
    (11 ≤ p ∧ ¬(∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 1 + q + r = p) ∧
      ∀ k : ℕ, 0 < k → k ≤ (p - 1)^2 → properDivSum k ≠ p)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  constructor
  · intro h
    by_cases hbig : 11 ≤ p
    · refine Or.inr (Or.inr ⟨hbig, ?_, fun k hk _ => h k hk⟩)
      rintro ⟨q, r, hq, hr, hd, he⟩
      exact h (q * r) (Nat.mul_pos hq.pos hr.pos) ((sum_of_two_primes hq hr hd).trans he)
    · have hs : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        interval_cases p <;> (try norm_num at hp) <;> (try norm_num)
      rcases hs with hs | hs | hs | hs
      · exact Or.inl hs
      · exact False.elim (h 4 (by decide) (hs ▸ (by decide : properDivSum 4 = 3)))
      · exact Or.inr (Or.inl hs)
      · exact False.elim (h 8 (by decide) (hs ▸ (by decide : properDivSum 8 = 7)))
  · rintro (he | he | ⟨hl, _, hb⟩) k hk
    · simpa [he] using no_two k hk
    · simpa [he] using no_five k hk
    · intro hs
      exact hb k hk (inverse_bound hp.two_le hk hs) hs
