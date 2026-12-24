import OMAReductions.R_oeis_a132794_R1_H1_R1

private lemma square_exponent {m : ℕ} (h : IsSquare m) (p : ℕ) :
    Even (m.factorization p) := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨a.factorization p, ?_⟩
  rw [← sq, Nat.factorization_pow]
  simp [two_mul]

theorem OMA.solution : OMA.R_oeis_a132794_R1_H1_R1.H2 := by
  intro n ho hsq hcard hshape _ _ _
  have hn : 0 < n := by have := Nat.odd_iff.mp ho; omega
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let p := n.primeFactors.max' hne
  have hp : p ∈ n.primeFactors := Finset.max'_mem _ _
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 < p := by
    have hodd : p ≠ 2 := by
      intro heq
      exact ho.not_two_dvd_nat (heq ▸ Nat.dvd_of_mem_primeFactors hp)
    have := hprime.two_le
    omega
  have pos (q : ℕ) (hq : q ∈ n.primeFactors) : 1 < q :=
    (Nat.prime_of_mem_primeFactors hq).one_lt
  have hφ := Nat.totient_pos.mpr hn
  have hrad : (∏ q ∈ n.primeFactors, q).factorization p = 1 := by
    rw [Nat.factorization_prod_apply (fun q hq => by have := pos q hq; omega)]
    rw [Finset.sum_eq_single p]
    · exact hprime.factorization_self
    · intro q hq hqp
      have hle := Finset.le_max' n.primeFactors q hq
      exact Nat.factorization_eq_zero_of_lt (lt_of_le_of_ne hle hqp)
    · exact fun h => (h hp).elim
  have hpred : (∏ q ∈ n.primeFactors, (q-1)).factorization p = 0 := by
    rw [Nat.factorization_prod_apply (fun q hq => by have := pos q hq; omega)]
    apply Finset.sum_eq_zero
    intro q hq
    have hle : q ≤ p := Finset.le_max' _ _ hq
    exact Nat.factorization_eq_zero_of_lt (by have := pos q hq; omega)
  have heq := congrArg (fun a : ℕ => a.factorization p) (Nat.totient_mul_prod_primeFactors n)
  change (n.totient * _).factorization p = (n * _).factorization p at heq
  rw [Nat.factorization_mul hφ.ne' (Finset.prod_pos (fun q hq => by have := pos q hq; omega)).ne',
      Nat.factorization_mul hn.ne' (Finset.prod_pos (fun q hq => by have := pos q hq; omega)).ne'] at heq
  simp only [Finsupp.add_apply, hrad, hpred, add_zero] at heq
  have hφeven : Even (n.totient.factorization p) := by
    rcases hshape with hs | ⟨r, hr⟩
    · exact square_exponent hs p
    · have hrpos : r^2 ≠ 0 := by intro hz; rw [hr, hz, mul_zero] at hφ; omega
      rw [hr, Nat.factorization_mul (by decide) hrpos, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_lt hp2, zero_add]
      exact square_exponent ⟨r, sq r⟩ p
  obtain ⟨a, ha⟩ := square_exponent hsq p
  obtain ⟨b, hb⟩ := hφeven
  omega
