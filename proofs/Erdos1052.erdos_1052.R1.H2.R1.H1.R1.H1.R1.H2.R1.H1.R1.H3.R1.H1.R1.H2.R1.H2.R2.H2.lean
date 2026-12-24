import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul zmod_ne_one)

namespace OMA.Erdos1052Class73

private theorem lucas_certificate {p : ℕ} {a : ZMod p} {factors : List ℕ}
    (hprod : p - 1 = factors.prod) (horder : a ^ (p - 1) = 1)
    (hcheck : ∀ q ∈ factors, q.Prime ∧ a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p a horder
  intro q hq hdiv
  rw [hprod] at hdiv
  obtain ⟨r, hr, hdvd⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨hprime, hroot⟩ := hcheck r hr
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp hdvd]

private theorem seed_prime : Nat.Prime 32871186029052837857 := by
  refine lucas_certificate (a := (3 : ZMod 32871186029052837857))
    (factors := [2, 2, 2, 2, 2, 13, 73, 163, 209333, 31722973]) (by norm_num) ?_ ?_
  · change (3 : ZMod 32871186029052837857) ^ 32871186029052837856 = 1
    reduce_mod_char
  · intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first | (simp only [Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide) |
      norm_num

private theorem successor_prime : Nat.Prime 126923 := by norm_num

private theorem dvd_of_component {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hc : Nat.Coprime d 2)
    (hd : d ∣ 1 + p ^ n.factorization p) : d ∣ n := by
  have h := prod_eq_two_mul hn
  have hprod := Finset.dvd_prod_of_mem (f := fun r => 1 + r ^ n.factorization r) hp
  rw [h] at hprod
  exact hc.dvd_of_dvd_mul_left (hd.trans hprod)

private theorem exponent_one {n p : ℕ} (hn : n ≠ 0)
    (hsimple : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hd : p ∣ n) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hd
  have hlt : n.factorization p < 2 := by
    by_contra! hle
    have hsq := (hp.pow_dvd_iff_le_factorization hn).mpr hle
    exact hp3 ((hsimple p).mp ⟨hp, hp2, hsq⟩)
  omega

end OMA.Erdos1052Class73

open OMA.Erdos1052Class73 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2.H2 := by
  refine ⟨0, fun n hn hsimple hmod => ?_⟩
  exfalso
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hseed : 32871186029052837857 ∣ 1 + (2 : ℕ) ^ 584 := by
    apply (ZMod.natCast_eq_zero_iff (1 + (2 : ℕ) ^ 584) 32871186029052837857).mp
    push_cast
    reduce_mod_char
  have hclass : n.factorization 2 % (2 * 584) = 584 := by
    simpa only [Nat.factorization_def n Nat.prime_two] using hmod
  have hseed_dvd : 32871186029052837857 ∣ n := by
    apply dvd_of_component hn htwo (by decide)
    exact hseed.trans (one_add_pow_dvd_of_odd_mul hclass)
  have hseed_mem : 32871186029052837857 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨seed_prime, hseed_dvd, hn.2.ne'⟩
  have hseed_simple :=
    exponent_one hn.2.ne' hsimple seed_prime (by decide) (by decide) hseed_dvd
  have hsuccessor_dvd : 126923 ∣ n := by
    apply dvd_of_component hn hseed_mem (by decide)
    rw [hseed_simple, pow_one]
    norm_num
  have hsuccessor_mem : 126923 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨successor_prime, hsuccessor_dvd, hn.2.ne'⟩
  have hsuccessor_simple :=
    exponent_one hn.2.ne' hsimple successor_prime (by decide) (by decide) hsuccessor_dvd
  have hsubset : ({32871186029052837857, 126923} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsubset
  rw [prod_eq_two_mul hn] at hprod
  have hpair : (7 : ℕ) ^ 2 ∣ (32871186029052837857 + 1) * (126923 + 1) := by norm_num
  have hpair_dvd : (32871186029052837857 + 1) * (126923 + 1) ∣ 2 * n := by
    simpa [Finset.prod_insert, hseed_simple, hsuccessor_simple, Nat.add_comm] using hprod
  have hseven : (7 : ℕ) ^ 2 ∣ n :=
    (by decide : Nat.Coprime (7 ^ 2) 2).dvd_of_dvd_mul_left (hpair.trans hpair_dvd)
  have heq := (hsimple 7).mp ⟨by decide, by decide, hseven⟩
  omega
