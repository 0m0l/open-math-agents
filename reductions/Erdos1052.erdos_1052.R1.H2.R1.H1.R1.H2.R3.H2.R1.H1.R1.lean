import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1

/-!
Reduction of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.
Decomposes z-divisible simple odd prime divisors p of n into:
- H1: {2, z}-smooth successors p + 1 = 2^k * z^m under global 2-adic and z-adic budgets;
- H2: mixed successors having an additional simple odd prime q in P with 2 * z * q <= p + 1,
  unique-supplier, squarefree, and seed/kernel disjointness constraints.
Both branches inherit new self-collision exclusions on n.factorization z for z = 5 and z = 7.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel fuel b (e / 2) m
      if e % 2 = 0 then (h * h) % m
      else (((h * h) % m) * (b % m)) % m

private lemma powModFuel_eq (fuel b e m : ℕ) (h : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0; simp [powModFuel]
  | succ f ih =>
    unfold powModFuel
    split_ifs with he0 hev
    · subst he0; simp
    · have hhalf : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
      rw [ih (e / 2) hhalf]
      have heq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [heq, pow_add]
      exact (Nat.mul_mod _ _ _).symm
    · have hhalf : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
      rw [ih (e / 2) hhalf]
      have heq : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [heq, pow_add, pow_add, pow_one]
      rw [Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)) b, Nat.mul_mod (b ^ (e / 2))]

private lemma dvd_one_add_pow_of_powMod {b e q : ℕ} (hq : 1 < q) (he : e < 2 ^ 20)
    (hpm : powModFuel 20 b e q = q - 1) : q ∣ 1 + b ^ e := by
  have h1 : b ^ e % q = q - 1 := by rw [← powModFuel_eq 20 b e q he, hpm]
  have h2 : (1 + b ^ e) % q = 0 := by
    rw [Nat.add_mod, h1, Nat.mod_eq_of_lt hq, show 1 + (q - 1) = q by omega, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero h2

private lemma one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  have hdiv := Nat.div_add_mod e (2 * e0)
  have he : e = e0 * (2 * (e / (2 * e0)) + 1) := by linarith
  rw [he, pow_mul]
  have hd : z ^ e0 + 1 ∣ (z ^ e0) ^ (2 * (e / (2 * e0)) + 1) + 1 := by
    simpa [one_pow] using Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 ⟨e / (2 * e0), rfl⟩
  simpa only [Nat.add_comm 1] using hd

private lemma sum_vz_le_e {a e z : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ z)
    (hE : (2 ^ a + 1) * (1 + z ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * z ^ e * (∏ p ∈ P, p)) :
    ∑ p ∈ P, (p + 1).factorization z ≤ e := by
  have hP_ne0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hP1_ne0 : ∀ p ∈ P, p + 1 ≠ 0 := fun _ _ => by omega
  have hprodP_ne0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP_ne0
  have hprodP1_ne0 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1_ne0
  have hz_pos : 0 < z := hz.pos
  have hL := congrArg (fun x => x.factorization z) hE
  rw [Nat.factorization_mul (by positivity) hprodP1_ne0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hprodP_ne0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_prod hP1_ne0,
      Nat.factorization_prod hP_ne0] at hL
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hL
  have h2f : (2 ^ (a + 1)).factorization z = 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply]
    simp [hz2.symm]
  have hzf : (z ^ e).factorization z = e := by
    rw [Nat.Prime.factorization_pow hz, Finsupp.single_apply]
    simp
  have hPf : ∑ p ∈ P, p.factorization z = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [(hP p hp).1.factorization, Finsupp.single_apply]
    simp [(hP p hp).2.2]
  rw [h2f, hzf, hPf] at hL
  omega

private lemma sum_v2_le_a_add_one {a e z : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ z)
    (hE : (2 ^ a + 1) * (1 + z ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * z ^ e * (∏ p ∈ P, p)) :
    ∑ p ∈ P, (p + 1).factorization 2 ≤ a + 1 := by
  have hP_ne0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hP1_ne0 : ∀ p ∈ P, p + 1 ≠ 0 := fun _ _ => by omega
  have hprodP_ne0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP_ne0
  have hprodP1_ne0 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1_ne0
  have hz_pos : 0 < z := hz.pos
  have hL := congrArg (fun x => x.factorization 2) hE
  rw [Nat.factorization_mul (by positivity) hprodP1_ne0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hprodP_ne0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_prod hP1_ne0,
      Nat.factorization_prod hP_ne0] at hL
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hL
  have h2f : (2 ^ (a + 1)).factorization 2 = a + 1 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply]
    simp
  have hzf : (z ^ e).factorization 2 = 0 := by
    rw [Nat.Prime.factorization_pow hz, Finsupp.single_apply]
    simp [hz2]
  have hPf : ∑ p ∈ P, p.factorization 2 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [(hP p hp).1.factorization, Finsupp.single_apply]
    simp [(hP p hp).2.1]
  rw [h2f, hzf, hPf] at hL
  omega

private lemma smooth_2z_eq {p z : ℕ} (hz2 : z ≠ 2)
    (hsub : (p + 1).primeFactors ⊆ ({2, z} : Finset ℕ)) :
    p + 1 = 2 ^ (p + 1).factorization 2 * z ^ (p + 1).factorization z := by
  have hp1_ne : p + 1 ≠ 0 := by omega
  have hprod := Nat.prod_factorization_pow_eq_self hp1_ne
  rw [Finsupp.prod] at hprod
  have hsupp : (p + 1).factorization.support ⊆ ({2, z} : Finset ℕ) := by
    rw [Nat.support_factorization]
    exact hsub
  have h1 : (∏ q ∈ (p + 1).factorization.support, q ^ (p + 1).factorization q) =
      ∏ q ∈ ({2, z} : Finset ℕ), q ^ (p + 1).factorization q :=
    Finset.prod_subset hsupp (fun q _ hq => by
      have hz0 : (p + 1).factorization q = 0 := Finsupp.notMem_support_iff.mp hq
      rw [hz0, pow_zero])
  rw [Finset.prod_pair hz2.symm] at h1
  rw [← h1]
  exact hprod.symm

private lemma two_mul_z_mul_q_le {p z q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hz : z.Prime) (hz2 : z ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hzp : z ∣ p + 1) (hqp : q ∣ p + 1) : 2 * z * q ≤ p + 1 := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k + 1, by omega⟩
  have hc2z : Nat.Coprime 2 z := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
    hz2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp hd).symm
  have h2zp : 2 * z ∣ p + 1 := hc2z.mul_dvd_of_dvd_of_dvd h2p hzp
  have hc2q : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
    hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd).symm
  have hczq : Nat.Coprime z q := (hz.coprime_iff_not_dvd).mpr fun hd =>
    hqz ((Nat.prime_dvd_prime_iff_eq hz hq).mp hd).symm
  have h2zqp : 2 * z * q ∣ p + 1 := (hc2q.mul_left hczq).mul_dvd_of_dvd_of_dvd h2zp hqp
  exact Nat.le_of_dvd (by omega) h2zqp

private lemma z_self_sq_excl {a e z d q r : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hP_odd : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hE : (2 ^ a + 1) * (1 + z ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * z ^ e * (∏ p ∈ P, p))
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ z)
    (hd : d < 2 ^ 20) (hq1 : 1 < q) (hpm : powModFuel 20 z d q = q - 1)
    (hsq : r * r ∣ q + 1) : e % (2 * d) ≠ d := by
  intro hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hdc =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdc))
  obtain ⟨_, _, _, _, _, hsqP, hfixed, _⟩ := facts hP_odd hK hE
  have hdq : q ∣ 1 + z ^ e :=
    (dvd_one_add_pow_of_powMod hq1 hd hpm).trans (one_add_pow_dvd_of_odd_mul hm)
  have hqP : q ∈ P := hfixed q hq hq2 (Finset.notMem_singleton.mpr hqz) hdq
  exact hsqP r hr hr2 (Finset.notMem_singleton.mpr hrz) q hqP hsq

/-- Cutoff for {2, z}-smooth simple primes p with z | p + 1 under global budgets and new z = 5, 7 exclusions. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38,
        47, 53, 59, 109, 116} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37,
        43, 53, 67, 89, 107, 113} : Finset ℕ), n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    ∑ r ∈ P, (r + 1).factorization z ≤ n.factorization z →
    ∑ r ∈ P, (r + 1).factorization 2 ≤ n.factorization 2 + 1 →
    ∀ p ∈ P, z ∣ p + 1 →
      p + 1 = 2 ^ (p + 1).factorization 2 * z ^ (p + 1).factorization z →
      1 ≤ (p + 1).factorization 2 → 1 ≤ (p + 1).factorization z → p ≤ B

/-- Cutoff for mixed z-divisible simple primes p having a unique-supplier simple odd prime q | p + 1. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38,
        47, 53, 59, 109, 116} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37,
        43, 53, 67, 89, 107, 113} : Finset ℕ), n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    ∑ r ∈ P, (r + 1).factorization z ≤ n.factorization z →
    ∑ r ∈ P, (r + 1).factorization 2 ≤ n.factorization 2 + 1 →
    ∀ p ∈ P, z ∣ p + 1 →
      (∃ q ∈ P, q ∣ p + 1 ∧ 2 * z * q ≤ p + 1 ∧
        (∀ p' ∈ P, q ∣ p' + 1 → p' = p) ∧ ¬ q * q ∣ p + 1 ∧
        ¬ q ∣ 2 ^ n.factorization 2 + 1 ∧ ¬ q ∣ 1 + z ^ n.factorization z) →
      p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩
  refine ⟨max B1 B2, ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7 p hpQ hzp
  obtain ⟨hpP, _⟩ := Finset.mem_filter.mp hpQ
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hzs : z ^ 2 ∣ n := ((hrep z).mpr rfl).2.2
  have hzmem : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzs, hn.2.ne'⟩
  have hsimp : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hf
    exact hrz ((hrep r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨hP_odd, hE⟩ := kernel_balance_one hn hzmem (by omega) hsimp
  have hP0 : ∀ r ∈ P, r.Prime ∧ r ≠ 2 ∧ r ≠ z := by
    intro r hr
    have h1 := hP_odd r hr
    have hne : r ≠ z := by simpa [Finset.mem_singleton] using (Finset.mem_filter.mp hr).2
    exact ⟨h1.1, h1.2, hne⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c hc hdc =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdc))
  obtain ⟨hcl, _, hun, hdisj2, _, hsqP, _, hdisjK⟩ := facts hP_odd hK hE
  have hvz := sum_vz_le_e hz (by omega) hP0 hE
  have hv2 := sum_v2_le_a_add_one hz (by omega) hP0 hE
  have h5' : z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38,
        47, 53, 59, 109, 116} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d := by
    intro hz5
    obtain ⟨h5a, h5b⟩ := h5 hz5
    refine ⟨h5a, fun d hd => ?_⟩
    subst hz5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h5b 5 (by decide)
    · exact h5b 6 (by decide)
    · exact h5b 7 (by decide)
    · exact h5b 8 (by decide)
    · exact h5b 10 (by decide)
    · exact h5b 12 (by decide)
    · exact h5b 13 (by decide)
    · exact h5b 14 (by decide)
    · exact h5b 16 (by decide)
    · exact h5b 19 (by decide)
    · exact h5b 20 (by decide)
    · exact h5b 22 (by decide)
    · exact h5b 26 (by decide)
    · exact h5b 28 (by decide)
    · exact h5b 29 (by decide)
    · exact h5b 31 (by decide)
    · exact h5b 32 (by decide)
    · exact h5b 34 (by decide)
    · exact h5b 37 (by decide)
    · exact h5b 38 (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 2069) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 107) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 827) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 19403) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 233) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7' : z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37,
        43, 53, 67, 89, 107, 113} : Finset ℕ), n.factorization 7 % (2 * d) ≠ d := by
    intro hz7
    obtain ⟨h7a, h7b⟩ := h7 hz7
    refine ⟨h7a, fun d hd => ?_⟩
    subst hz7
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h7b 2 (by decide)
    · exact h7b 3 (by decide)
    · exact h7b 4 (by decide)
    · exact h7b 5 (by decide)
    · exact h7b 7 (by decide)
    · exact h7b 8 (by decide)
    · exact h7b 11 (by decide)
    · exact h7b 13 (by decide)
    · exact h7b 16 (by decide)
    · exact h7b 17 (by decide)
    · exact h7b 19 (by decide)
    · exact h7b 23 (by decide)
    · exact h7b 29 (by decide)
    · exact h7b 31 (by decide)
    · exact h7b 32 (by decide)
    · exact h7b 37 (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 20899) (r := 5) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 107) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 20771) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 179) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 1499) (r := 5) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 1583) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases hsm : (p + 1).primeFactors ⊆ ({2, z} : Finset ℕ)
  · have hpp := hP0 p hpP
    have h2dvd : 2 ∣ p + 1 := by
      obtain ⟨k, hk⟩ := hpp.1.odd_of_ne_two hpp.2.1
      exact ⟨k + 1, by omega⟩
    have hv2p : 1 ≤ (p + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) h2dvd
    have hvzp : 1 ≤ (p + 1).factorization z :=
      hz.factorization_pos_of_dvd (by omega) hzp
    exact (hB1 n hn z hz hlo hhi hrep hmod h5' h7' hvz hv2 p hpP hzp
      (smooth_2z_eq (by omega) hsm) hv2p hvzp).trans (le_max_left _ _)
  · rw [Finset.not_subset] at hsm
    obtain ⟨q, hqpf, hqnot⟩ := hsm
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqdvd : q ∣ p + 1 := Nat.dvd_of_mem_primeFactors hqpf
    have hq2 : q ≠ 2 := fun h => hqnot (by rw [h]; simp)
    have hqz : q ≠ z := fun h => hqnot (by rw [h]; simp)
    have hqz' : q ∉ ({z} : Finset ℕ) := Finset.notMem_singleton.mpr hqz
    have hqP : q ∈ P := hcl q hqp hq2 hqz' p hpP hqdvd
    have hpp := hP0 p hpP
    have hle : 2 * z * q ≤ p + 1 :=
      two_mul_z_mul_q_le hpp.1 hpp.2.1 hz (by omega) hqp hq2 hqz hzp hqdvd
    have huniq : ∀ p' ∈ P, q ∣ p' + 1 → p' = p := fun p' hp' hq' =>
      hun q hqp hq2 hqz' p' hp' p hpP hq' hqdvd
    have hnsq : ¬ q * q ∣ p + 1 := hsqP q hqp hq2 hqz' p hpP
    have hnd2 : ¬ q ∣ 2 ^ n.factorization 2 + 1 := fun h =>
      hdisj2 q hqp hq2 hqz' h p hpP hqdvd
    have hndK : ¬ q ∣ 1 + z ^ n.factorization z := fun h =>
      hdisjK q hqp hq2 hqz' h p hpP hqdvd
    exact (hB2 n hn z hz hlo hhi hrep hmod h5' h7' hvz hv2 p hpP hzp
      ⟨q, hqP, hqdvd, hle, huniq, hnsq, hnd2, hndK⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1
