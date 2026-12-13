import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R2
-- Credit: @rudyschnare-tech
--
-- Here 53 is the only repeated odd prime and v_2(v_53(n)) = 12, so 53^4096 + 1 divides 1 + 53^e, a unitary
-- factor of 2n. Its prime factor 6279254532097 (certified below) is then a simple prime of n, so its unitary
-- factor 6279254532097 + 1 divides 2n too, and 6761 divides 6279254532097 + 1. So the prime 6761 divides n,
-- but 6761 = 2 mod 3, while the step says every prime of n other than 2, 3, 5 and 53 is 1 mod 3.

namespace OMA.P_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2_H1

theorem ud_one_add_dvd {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors) :
    1 + z ^ n.factorization z ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hz

theorem ud_pow_add_one_dvd {n z K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (hK : n.factorization z % (2 * K) = K) : z ^ K + 1 ∣ 2 * n := by
  have hdm := Nat.div_add_mod (n.factorization z) (2 * K)
  rw [hK] at hdm
  have he : n.factorization z = K * (2 * (n.factorization z / (2 * K)) + 1) := by
    nth_rewrite 1 [← hdm]
    ring
  have hodd : Odd (2 * (n.factorization z / (2 * K)) + 1) := odd_two_mul_add_one _
  have h := hodd.nat_add_dvd_pow_add_pow (z ^ K) 1
  rw [one_pow, ← pow_mul, ← he, add_comm (z ^ n.factorization z) 1] at h
  exact h.trans (ud_one_add_dvd hn hz)

-- The 3-ledger: with a = 2 mod 4, 5 | 2^a + 1 and 1 + 5 = 6 is the only unitary factor that 3
-- divides, so no simple prime r = 2 mod 3 can divide n.


-- A simple prime q of n gives the unitary factor 1 + q of 2n.
theorem chain_step {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hqd : q ∣ 2 * n) : q + 1 ∣ 2 * n := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  have hqn : q ∣ n :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).dvd_of_dvd_mul_left hqd
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
  obtain ⟨-, hsimple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hv : n.factorization q = 1 := hsimple q hqmem hq2 hqz
  have h := ud_one_add_dvd hn hqmem
  rw [hv, pow_one, add_comm] at h
  exact h


theorem pm_spec_gen (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (h0 : ∀ b e, f 0 b e = 1 % m)
    (hs : ∀ k b e, f (k + 1) b e = if e = 0 then 1 % m else
      if e % 2 = 1 then f k (b * b % m) (e / 2) * b % m else f k (b * b % m) (e / 2)) :
    ∀ fuel b e, e < 2 ^ fuel → f fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e h
    have he : e = 0 := by simpa using h
    subst he
    rw [h0, pow_zero]
  | succ k ih =>
    intro b e h
    have h2 : e / 2 < 2 ^ k := by
      rw [pow_succ] at h
      omega
    rw [hs]
    by_cases he : e = 0
    · subst he
      rw [if_pos rfl, pow_zero]
    · rw [if_neg he, ih (b * b % m) (e / 2) h2, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      by_cases ho : e % 2 = 1
      · rw [if_pos ho, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
        congr 2
        omega
      · rw [if_neg ho]
        congr 2
        omega

theorem mem_of_dvd_prod {q : ℕ} (hq : q.Prime) (l : List ℕ) (hl : ∀ r ∈ l, r.Prime)
    (h : q ∣ l.prod) : q ∈ l := by
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp h
  have := (Nat.prime_dvd_prime_iff_eq hq (hl a ha)).mp hqa
  exact this ▸ ha

-- Lucas primality test, with the modular powers evaluated by square-and-multiply.
theorem prime_of_cert (p a : ℕ) (l : List ℕ) (hp : 2 ≤ p) (hfuel : p - 1 < 2 ^ 128)
    (hl : ∀ r ∈ l, r.Prime) (hprod : l.prod = p - 1)
    (hc : (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2))
        128 a (p - 1) == 1 &&
      l.all (fun q => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2))
        128 a ((p - 1) / q) != 1)) = true) : p.Prime := by
  have hspec := pm_spec_gen p (fun fuel => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2)) fuel)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  rw [hspec 128 a (p - 1) hfuel] at h1
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd
    have hmem : q ∈ l := mem_of_dvd_prod hq l hl (hprod ▸ hqd)
    have hne := h2 q hmem
    rw [bne_iff_ne] at hne
    have hlt : (p - 1) / q < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [hspec 128 a _ hlt] at hne
    intro hcontra
    apply hne
    rw [← Nat.cast_pow] at hcontra
    have hmod := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / q)) 1 p).mp
      (by rw [hcontra, Nat.cast_one])
    rw [hmod]
    exact Nat.mod_eq_of_lt (by omega)

-- end lucas

set_option maxRecDepth 100000 in
theorem prime_6279254532097 : Nat.Prime 6279254532097 := by
  refine prime_of_cert 6279254532097 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 109, 25759]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.P_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS _ _ _ _ _ _ hmod _ _ _ _ hc
  exfalso
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  have hzn : 53 ∣ n := (dvd_pow_self 53 two_ne_zero).trans ((hS 53).mpr rfl).2.2
  have hzmem : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn0⟩
  have hK : n.factorization 53 % (2 * 4096) = 4096 := hc
  have hbig := OMA.P_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2_H1.ud_pow_add_one_dvd hn hzmem hK
  have c0 : 6279254532097 ∣ 2 * n := (show 6279254532097 ∣ 53 ^ 4096 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans hbig
  have c1 : 6761 ∣ 2 * n := (show 6761 ∣ 6279254532097 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
    (OMA.P_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2_H1.chain_step hn hS OMA.P_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2_H1.prime_6279254532097 (by norm_num) (by norm_num) c0)
  have hr : 6761 ∣ n := (by decide : Nat.Coprime 6761 2).dvd_of_dvd_mul_left c1
  have hrmem : 6761 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 6761), hr, hn0⟩
  have h3 := (hmod 6761 hrmem (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at h3
