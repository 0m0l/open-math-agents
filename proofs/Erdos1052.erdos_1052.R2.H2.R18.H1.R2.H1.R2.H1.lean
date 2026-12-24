import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2_H1_R2
import Mathlib

/-!
Mersenne primes in a unitary divisor sum, following the observation of
@bennybuoy in the parent reduction (#109049). The only possible Mersenne
prime dividing 1 + 2^a is 3. Every other one divides a factor contributed
by the fixed odd part, independently of a.
-/

private lemma binary_factor_mersenne {p a : ℕ} (hp : p.Prime)
    (hm : (1+p).primeFactors.erase 2 = ∅) (hd : p ∣ 1 + 2^a) : p = 3 := by
  let k := (1+p).primeFactorsList.length
  have eq : 1 + p = 2^k := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd' h
    by_contra he
    have : d ∈ (1+p).primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨he, Nat.mem_primeFactors.mpr ⟨hd', h, by omega⟩⟩
    simp [hm] at this
  have hm' : mersenne k = p := by rw [mersenne, ← eq]; omega
  have hk : k.Prime := Nat.Prime.of_mersenne (hm' ▸ hp)
  rcases hk.eq_two_or_odd' with h | h
  · rw [h] at eq
    omega
  have hsum := h.nat_add_dvd_pow_add_pow (x := 1) (y := 2^a)
  have dvd := hd.trans hsum
  rw [one_pow, ← pow_mul, mul_comm a, pow_mul] at dvd
  have two : 2^k ≡ 1 [MOD p] := by
    rw [← eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_left 1
  have small : p ∣ 2 := by
    have e := ((two.pow a).add_left 1).symm.trans dvd.modEq_zero_nat
    simpa using Nat.modEq_zero_iff_dvd.mp e
  have hodd := mersenne_odd.mpr hk.ne_zero
  rw [hm', (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp small] at hodd
  norm_num [Nat.odd_iff] at hodd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2_H1_R2.H1 := by
  intro c hc
  let v := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  refine ⟨(insert 3 v.primeFactors).card, ?_⟩
  intro a ha
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hu, hm⟩ := Finset.mem_filter.mp hp
  have pp := Nat.prime_of_mem_primeFactors hu
  obtain ⟨q, hq, hd⟩ := (pp.prime.dvd_finsetProd_iff
    (fun q : ℕ => 1 + q ^ (2^a*c).factorization q)).mp (Nat.dvd_of_mem_primeFactors hu)
  have ha' : (2:ℕ)^a ≠ 0 := by positivity
  rw [Nat.primeFactors_mul ha' hc.pos.ne', Nat.primeFactors_prime_pow
    (show a ≠ 0 by omega) Nat.prime_two, Finset.mem_union, Finset.mem_singleton] at hq
  apply Finset.mem_insert.mpr
  rcases hq with rfl | hq
  · exact Or.inl (binary_factor_mersenne pp hm hd)
  right
  have hne : 2 ≠ q := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  rw [Nat.factorization_mul ha' hc.pos.ne', Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Finsupp.single_apply, if_neg hne, zero_add] at hd
  have hv : 0 < v := Finset.prod_pos fun _ _ => by positivity
  exact Nat.mem_primeFactors.mpr ⟨pp, hd.trans (Finset.dvd_prod_of_mem _ hq), hv.ne'⟩
