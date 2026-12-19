import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1

/-!
Source: reductions/AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.lean (Apache-2.0).
The Giuga condition excludes semiprimes. Korselt's condition then gives oddness
and combines with the Giuga condition by coprimality.
-/

private theorem three_le_card {n : ℕ} (hc : n.Composite) (hs : Squarefree n)
    (hg : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) : 3 ≤ n.primeFactors.card := by
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hn := hc.1
  by_contra! hlt
  interval_cases h : n.primeFactors.card
  · rw [Finset.card_eq_zero.mp h] at hprod
    simp at hprod
    omega
  · obtain ⟨p, he⟩ := Finset.card_eq_one.mp h
    have hp : p ∈ n.primeFactors := by simp [he]
    rw [he] at hprod
    have heq : p = n := by simpa using hprod
    exact hc.2 (heq ▸ Nat.prime_of_mem_primeFactors hp)
  · obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp h
    have hp : p ∈ n.primeFactors := by simp [he]
    have hq : q ∈ n.primeFactors := by simp [he]
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqq := Nat.prime_of_mem_primeFactors hq
    rw [he] at hprod
    have heq : n = p * q := by simpa [hpq] using hprod.symm
    have h₁ := hg p hp
    have h₂ := hg q hq
    rw [heq, Nat.mul_div_cancel_left _ hpp.pos] at h₁
    rw [heq, Nat.mul_div_cancel _ hqq.pos] at h₂
    have hp2 := hpp.two_le
    have hq2 := hqq.two_le
    have := Nat.le_of_dvd (by omega : 0 < q - 1) h₁
    have := Nat.le_of_dvd (by omega : 0 < p - 1) h₂
    omega

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1.H1 := by
  intro h n hc hs hk hg
  have hcard := three_le_card hc hs hg
  obtain ⟨q, hq, hq2⟩ := Finset.exists_mem_ne (s := n.primeFactors) (by omega) 2
  have heven := (even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors hq).even_sub_one hq2)).trans
    (hk q hq)
  have hn := hc.1
  refine h n (by rw [Nat.odd_iff]; omega) hs hcard ?_
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 := hprime.two_le
  have hcop : p.Coprime (p - 1) := hprime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  apply hcop.mul_dvd_of_dvd_of_dvd (hg p hp)
  have hd := Nat.dvd_sub (hk p hp) (dvd_mul_right (p - 1) (n / p))
  rw [Nat.sub_mul, one_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)] at hd
  have hle := Nat.div_le_self n p
  rwa [show n - 1 - (n - n / p) = n / p - 1 by omega] at hd
