import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)

namespace OMA.Erdos1052Class71

private theorem lucas_certificate {p : ℕ} {a : ZMod p} {factors : List ℕ}
    (hprod : p - 1 = factors.prod) (horder : a ^ (p - 1) = 1)
    (hcheck : ∀ q ∈ factors, q.Prime ∧ a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p a horder
  intro q hq hdiv
  rw [hprod] at hdiv
  obtain ⟨r, hr, hdvd⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨hprime, hroot⟩ := hcheck r hr
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp hdvd]

private theorem aux_prime : Nat.Prime 1861971211 := by
  refine lucas_certificate (a := (2 : ZMod 1861971211))
    (factors := [2, 3, 3, 5, 11, 23, 81773]) (by norm_num) ?_ ?_
  · change (2 : ZMod 1861971211) ^ 1861971210 = 1
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first | (simp only [Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide) |
      norm_num

private theorem seed_prime : Nat.Prime 80377573236449 := by
  refine lucas_certificate (a := (3 : ZMod 80377573236449))
    (factors := [2, 2, 2, 2, 2, 19, 71, 1861971211]) (by norm_num) ?_ ?_
  · change (3 : ZMod 80377573236449) ^ 80377573236448 = 1
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> constructor
    all_goals first | exact aux_prime | (simp only [Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide) |
      norm_num

private theorem dvd_of_component {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hc : Nat.Coprime d 2)
    (hd : d ∣ 1 + p ^ n.factorization p) : d ∣ n := by
  have h := prod_eq_two_mul hn
  have hprod := Finset.dvd_prod_of_mem (f := fun r => 1 + r ^ n.factorization r) hp
  rw [h] at hprod
  exact hc.dvd_of_dvd_mul_left (hd.trans hprod)

end OMA.Erdos1052Class71

open OMA.Erdos1052Class71 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2.H1 := by
  refine ⟨0, fun n hn hsimple hmod => ?_⟩
  exfalso
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hseed : 80377573236449 ∣ 1 + (2 : ℕ) ^ 568 := by
    apply (ZMod.natCast_eq_zero_iff (1 + (2 : ℕ) ^ 568) 80377573236449).mp
    push_cast
    reduce_mod_char
  have hclass : n.factorization 2 % (2 * 568) = 568 := by
    simpa only [Nat.factorization_def n Nat.prime_two] using hmod
  have hseed_dvd : 80377573236449 ∣ n := by
    apply dvd_of_component hn htwo (by decide)
    exact hseed.trans (one_add_pow_dvd_of_odd_mul hclass)
  have hseed_mem : 80377573236449 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨seed_prime, hseed_dvd, hn.2.ne'⟩
  have hseed_simple : n.factorization 80377573236449 = 1 := by
    have hpos := seed_prime.factorization_pos_of_dvd hn.2.ne' hseed_dvd
    have hlt : n.factorization 80377573236449 < 2 := by
      by_contra! hle
      have hsq := (seed_prime.pow_dvd_iff_le_factorization hn.2.ne').mpr hle
      have heq := (hsimple 80377573236449).mp ⟨seed_prime, by decide, hsq⟩
      omega
    omega
  have hfive : (5 : ℕ) ^ 2 ∣ n := by
    apply dvd_of_component hn hseed_mem (by decide)
    rw [hseed_simple, pow_one]
    norm_num
  have heq := (hsimple 5).mp ⟨by decide, by decide, hfive⟩
  omega
