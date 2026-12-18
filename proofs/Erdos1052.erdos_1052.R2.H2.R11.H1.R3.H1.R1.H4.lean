import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1

/-
# A support prime divides at most one larger shift

If q divides both p + 1 and r + 1 with p ≠ r in P, then q (odd) divides both odd parts,
so q² divides the left side, hence 19683 * ∏ P. As q ≠ 3, q² divides ∏ P, a product of
distinct primes containing q exactly once: contradiction.
-/

theorem OMA.W1215.sqDvdProd (P : Finset ℕ) (f : ℕ → ℕ) (q p r : ℕ) (hp : p ∈ P) (hr : r ∈ P)
    (hpr : p ≠ r) (hqp : q ∣ f p) (hqr : q ∣ f r) : q * q ∣ ∏ x ∈ P, f x := by
  rw [← Finset.mul_prod_erase P f hp,
    ← Finset.mul_prod_erase (P.erase p) f (Finset.mem_erase.mpr ⟨hpr.symm, hr⟩), ← mul_assoc]
  exact Dvd.dvd.mul_right (mul_dvd_mul hqp hqr) _

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1.H4 := by
  intro a P hP hbal q hq p hp r hr _ _ hdp hdr
  by_contra hne
  obtain ⟨hqprime, hq2, hqex⟩ := hP q hq
  have hq3 : q ≠ 3 := fun h => hqex (by rw [h]; decide)
  have hcop2 : Nat.Coprime q 2 := (Nat.coprime_primes hqprime Nat.prime_two).mpr hq2
  have hoc : ∀ n, q ∣ n → q ∣ ordCompl[2] n := by
    intro n hn
    rw [← Nat.ordProj_mul_ordCompl_eq_self n 2] at hn
    exact (Nat.Coprime.pow_right _ hcop2).dvd_of_dvd_mul_left hn
  have h1 : q * q ∣ ∏ x ∈ P, ordCompl[2] (x+1) :=
    OMA.W1215.sqDvdProd P _ q p r hp hr hne (hoc _ hdp) (hoc _ hdr)
  have h2 : q * q ∣ 19683 * ∏ x ∈ P, x := by
    rw [← hbal]; exact Dvd.dvd.mul_left h1 _
  have hc3 : Nat.Coprime (q * q) 19683 := by
    have h3 : Nat.Coprime q 3 := (Nat.coprime_primes hqprime Nat.prime_three).mpr hq3
    have h9 : Nat.Coprime q (3 ^ 9) := Nat.Coprime.pow_right 9 h3
    have h9' : Nat.Coprime q 19683 := by norm_num at h9; exact h9
    exact Nat.Coprime.mul h9' h9'
  have h3 : q * q ∣ ∏ x ∈ P, x := hc3.dvd_of_dvd_mul_left h2
  rw [← Finset.mul_prod_erase P (fun x => x) hq] at h3
  have h4 : q ∣ ∏ x ∈ P.erase q, x := (mul_dvd_mul_iff_left hqprime.ne_zero).mp h3
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_finset_prod_iff hqprime.prime _).mp h4
  obtain ⟨hxq, hxP⟩ := Finset.mem_erase.mp hx
  exact hxq ((Nat.prime_dvd_prime_iff_eq hqprime (hP x hxP).1).mp hqx).symm
