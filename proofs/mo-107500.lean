import OMAStatements.S_mo_107500
import Mathlib

private lemma dvd_prod_primes_pow {S : Finset ℕ} {E : ℕ}
    (hS : ∀ p ∈ S, p.Prime) {N : ℕ} (hN : 1 ≤ N)
    (hsupp : ∀ q : ℕ, q.Prime → q ∣ N → q ∈ S)
    (hval : ∀ p ∈ S, padicValNat p N ≤ E) :
    N ∣ (∏ p ∈ S, p) ^ E := by
  rw [← Finset.prod_pow]
  have hprod_pos : 0 < ∏ p ∈ S, p ^ E :=
    Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos E
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q k hq hqk
  by_cases hk : k = 0
  · subst hk; simp
  · have hqN : q ∣ N := dvd_trans (dvd_pow_self q hk) hqk
    have hqS : q ∈ S := hsupp q hq hqN
    have : Fact q.Prime := ⟨hq⟩
    have hkle : k ≤ padicValNat q N := (padicValNat_dvd_iff_le (by omega : N ≠ 0)).mp hqk
    have hkE : k ≤ E := le_trans hkle (hval q hqS)
    exact dvd_trans (Nat.pow_dvd_pow q hkE) (Finset.dvd_prod_of_mem _ hqS)

private lemma card_divisors_prod_primes_pow (S : Finset ℕ) (e : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, p) ^ e).divisors.card = (e + 1) ^ S.card := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p T hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    have hcop_base : Nat.Coprime p (∏ q ∈ T, q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hqp : p ≠ q := fun heq ↦ hp (heq ▸ hq)
      exact (hp_prime.coprime_iff_not_dvd).mpr fun hdvd ↦
        hqp ((Nat.prime_dvd_prime_iff_eq hp_prime (hT q hq)).mp hdvd)
    have hcop : Nat.Coprime (p ^ e) ((∏ q ∈ T, q) ^ e) := hcop_base.pow e e
    rw [Finset.prod_cons, mul_pow, hcop.card_divisors_mul, Finset.card_cons, pow_succ',
      ih hT, (by rw [Nat.divisors_prime_pow hp_prime, Finset.card_map, Finset.card_range] : (p ^ e).divisors.card = e + 1)]

theorem OMA.solution : type_of% @OMA.S_mo_107500.main := by
  refine ⟨fun S E hS N hN hsupp hval ↦ dvd_prod_primes_pow hS hN hsupp hval, ?_, ?_, ?_⟩
  · intro S hS
    simpa using card_divisors_prod_primes_pow S 1 hS
  · intro S hS
    have hSp : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
    have hcop23 : Nat.Coprime (2 ^ 8) (3 ^ 5) := by decide
    have hcop2S : Nat.Coprime (2 ^ 8) ((∏ p ∈ S, p) ^ 2) := by
      refine Nat.Coprime.pow 8 2 (Nat.Coprime.prod_right fun p hp ↦ ?_)
      have ⟨hpp, hp5⟩ := hS p hp
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr fun hdvd ↦ by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp hdvd; omega
    have hcop3S : Nat.Coprime (3 ^ 5) ((∏ p ∈ S, p) ^ 2) := by
      refine Nat.Coprime.pow 5 2 (Nat.Coprime.prod_right fun p hp ↦ ?_)
      have ⟨hpp, hp5⟩ := hS p hp
      exact (Nat.prime_three.coprime_iff_not_dvd).mpr fun hdvd ↦ by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp hdvd; omega
    have hcop23S : Nat.Coprime (2 ^ 8 * 3 ^ 5) ((∏ p ∈ S, p) ^ 2) :=
      hcop2S.mul_left hcop3S
    have hd2 : (2 ^ 8).divisors.card = 9 := by
      rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
    have hd3 : (3 ^ 5).divisors.card = 6 := by
      rw [Nat.divisors_prime_pow Nat.prime_three, Finset.card_map, Finset.card_range]
    rw [hcop23S.card_divisors_mul, hcop23.card_divisors_mul, hd2, hd3,
      card_divisors_prod_primes_pow S 2 hSp]
  · intro α C Fiber hF
    exact C.finite_toSet.biUnion hF
