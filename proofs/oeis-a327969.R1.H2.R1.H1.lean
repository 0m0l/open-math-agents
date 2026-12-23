import OMAReductions.R_oeis_a327969_R1_H2_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

private theorem cofactor (x : ℕ) (hx : 2 ≤ x) (hodd : x % 2 = 1)
    (hnp : ¬ x.Prime) (hc : Even x.primeFactors.card) :
    ¬ (∑ p ∈ x.primeFactors, x / p).Prime := by
  classical
  have ho (p : ℕ) (hp : p ∈ x.primeFactors) : Odd (x / p) := by
    have hd : p ∣ x := (Nat.mem_primeFactors.mp hp).2.1
    have hm : x / p * p = x := Nat.div_mul_cancel hd
    have hh : Odd (x / p * p) := by rw [hm]; exact Nat.odd_iff.mpr hodd
    exact (Nat.odd_mul.mp hh).1
  have he : Even (∑ p ∈ x.primeFactors, x / p) := by
    rw [Finset.even_sum_iff_even_card_odd]
    have hf : x.primeFactors.filter (fun p => Odd (x / p)) = x.primeFactors :=
      Finset.filter_eq_self.mpr ho
    rwa [hf]
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < x)
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd : p ∣ x := (Nat.mem_primeFactors.mp hp).2.1
  have hpos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpp.pos
  have hne : x / p ≠ 1 := by
    intro heq
    have hh := Nat.div_mul_cancel hd
    rw [heq, one_mul] at hh
    exact hnp (hh ▸ hpp)
  have h3 : 3 ≤ x / p := by
    have := Nat.odd_iff.mp (ho p hp)
    omega
  have hsum : x / p ≤ ∑ q ∈ x.primeFactors, x / q :=
    Finset.single_le_sum (fun q _ => Nat.zero_le (x / q)) hp
  intro hprime
  have := hprime.even_iff.mp he
  omega

theorem OMA.solution : OMA.R_oeis_a327969_R1_H2_R1.H1 := by
  intro x hx ho hn _hs hc
  exact cofactor x hx ho hn hc
