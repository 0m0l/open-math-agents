import OMAReductions.R_oeis_a379441_R1

-- Step oeis-a379441.R1.H1: hypothesis H1 of reduction oeis-a379441.R1
-- Credit: @mkahugu
-- H1 := ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k
-- Method: for a previous term h ≥ 2, m = h * rad(h) * q with q a prime above h and the list sum is
-- admissible (each exponent of a prime of h rises by one, gcd(m, h) = h) and unused, so the set is
-- nonempty and Nat.sInf_mem gives next ∉ L and Adm h next; gcd ≠ 1 forces next ≥ 2, which keeps
-- the head ≥ 2 by induction from terms 0 = [2, 1].

open OMA.S_oeis_a379441

theorem OMA.a379441_nonempty_adm (L : List ℕ) (h : ℕ) (hh : 2 ≤ h) :
    ∃ m, m ∉ L ∧ Adm h m := by
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (L.sum + h + 1)
  set r := ∏ p ∈ h.primeFactors, p with hr
  have hr0 : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hh0 : h ≠ 0 := by omega
  have hq0 : q ≠ 0 := hq.ne_zero
  refine ⟨h * r * q, ?_, ?_, ?_, ?_⟩
  · intro hm
    have h1 := List.le_sum_of_mem hm
    have h2 : q ≤ h * r * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero (mul_ne_zero hh0 hr0))
    omega
  · positivity
  · rw [show h * r * q = h * (r * q) by ring, Nat.gcd_mul_right_left]
    omega
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp : ¬ q ∣ h := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have hpq : p ≠ q := by
      rintro rfl
      exact hqp (Nat.dvd_of_mem_primeFactors hp)
    have hrp : r.factorization p = 1 := by
      rw [hr, Nat.factorization_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero,
        Finset.sum_apply']
      rw [Finset.sum_eq_single p]
      · exact hpp.factorization_self
      · intro b hb hbp
        rw [(Nat.prime_of_mem_primeFactors hb).factorization, Finsupp.single_apply, if_neg hbp]
      · intro hn; exact absurd hp hn
    rw [Nat.factorization_mul (mul_ne_zero hh0 hr0) hq0, Nat.factorization_mul hh0 hr0]
    simp only [Finsupp.add_apply, hrp, hq.factorization, Finsupp.single_apply, if_neg (Ne.symm hpq)]
    omega

theorem OMA.solution : OMA.R_oeis_a379441_R1.H1 := by
  have key : ∀ L : List ℕ, 2 ≤ L.headD 0 → 2 ≤ next L ∧ next L ∉ L := by
    intro L hL
    obtain ⟨m, hm⟩ := OMA.a379441_nonempty_adm L _ hL
    have hmem : next L ∈ {m : ℕ | m ∉ L ∧ Adm (L.headD 0) m} := Nat.sInf_mem ⟨m, hm⟩
    obtain ⟨hn, hpos, hg, -⟩ := hmem
    refine ⟨?_, hn⟩
    by_contra hlt
    interval_cases h : next L
    simp at hg
  have hd : ∀ k, 2 ≤ (terms k).headD 0 := by
    intro k
    induction k with
    | zero => show 2 ≤ 2; omega
    | succ k ih => exact (key _ ih).1
  intro k
  exact ⟨by have := (key _ (hd k)).1; omega, (key _ (hd k)).2⟩
