import OMAStatements.S_mo_508114
import Mathlib

/-!
# Reduction to prime pairs of gap two or four

Credit: @bigdegenenergy

The case where the sum is prime has a complete parity classification. An
infinite supply of prime pairs of gap two or four would yield infinitely
many such solutions, since projection onto the odd summand recovers the
lower prime of each pair.
-/

namespace OMA.R_mo_508114_R1

private lemma even_prime_pow {n : ℕ} (hn : IsPrimePow n) (h₂ : 2 ∣ n) :
    ∃ k : ℕ, 0 < k ∧ n = 2 ^ k := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  have hbase : 2 = p := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp h₂
  exact ⟨k, hk, by rw [hbase]⟩

/-- With prime sum, exactly one summand is an even prime power. The other
summand is odd, which in turn suffices for coprimality. -/
def H1 : Prop :=
  ∀ x y z : ℕ, IsPrimePow x → IsPrimePow y → Nat.Prime z →
    ((x + y = z ∧ Nat.gcd x y = 1) ↔
      ∃ k : ℕ, 0 < k ∧
        ((x = 2 ^ k ∧ Odd y ∧ z = y + 2 ^ k) ∨
         (y = 2 ^ k ∧ Odd x ∧ z = x + 2 ^ k)))

/-- The open prime-gap input: infinitely many primes have another prime
at distance two or four above them. No consecutiveness is required. -/
def H2 : Prop :=
  {p : ℕ | Nat.Prime p ∧ (Nat.Prime (p + 2) ∨ Nat.Prime (p + 4))}.Infinite

theorem prime_sum_classification : H1 := by
  intro x y z hx hy hz
  constructor
  · rintro ⟨hs, hc⟩
    change Nat.Coprime x y at hc
    have hzodd : z % 2 = 1 := hz.eq_two_or_odd.resolve_left (by
      have hxlt := hx.one_lt
      have hylt := hy.one_lt
      omega)
    by_cases hx₂ : 2 ∣ x
    · obtain ⟨k, hk, rfl⟩ := even_prime_pow hx hx₂
      have hyodd : Odd y :=
        Nat.coprime_two_left.mp ((Nat.coprime_pow_left_iff hk 2 y).mp hc)
      exact ⟨k, hk, Or.inl ⟨rfl, hyodd, by omega⟩⟩
    · by_cases hy₂ : 2 ∣ y
      · obtain ⟨k, hk, rfl⟩ := even_prime_pow hy hy₂
        have hxodd : Odd x :=
          Nat.coprime_two_left.mp ((Nat.coprime_pow_left_iff hk 2 x).mp hc.symm)
        exact ⟨k, hk, Or.inr ⟨rfl, hxodd, hs.symm⟩⟩
      · have hxodd := Nat.two_dvd_ne_zero.mp hx₂
        have hyodd := Nat.two_dvd_ne_zero.mp hy₂
        omega
  · rintro ⟨k, hk, h | h⟩
    · obtain ⟨rfl, hyodd, rfl⟩ := h
      exact ⟨Nat.add_comm _ _,
        (Nat.coprime_pow_left_iff hk 2 y).mpr (Nat.coprime_two_left.mpr hyodd)⟩
    · obtain ⟨rfl, hxodd, rfl⟩ := h
      exact ⟨rfl,
        ((Nat.coprime_pow_left_iff hk 2 x).mpr (Nat.coprime_two_left.mpr hxodd)).symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_508114.main := by
  intro hcase hgaps
  apply Set.Infinite.of_image (fun t : ℕ × ℕ × ℕ => t.2.1)
  apply Set.Infinite.mono _ hgaps
  intro p hp
  change Nat.Prime p ∧ (Nat.Prime (p + 2) ∨ Nat.Prime (p + 4)) at hp
  obtain ⟨hp, hgap⟩ := hp
  have hpow : ∃ k : ℕ, 0 < k ∧ Nat.Prime (p + 2 ^ k) := by
    rcases hgap with h | h
    · exact ⟨1, by decide, by simpa using h⟩
    · exact ⟨2, by decide, by simpa using h⟩
  obtain ⟨k, hk, hz⟩ := hpow
  have hd : IsPrimePow (2 ^ k : ℕ) :=
    (isPrimePow_nat_iff _).mpr ⟨2, k, Nat.prime_two, hk, rfl⟩
  have hpodd : Odd p := by
    refine hp.eq_two_or_odd'.resolve_left ?_
    intro h
    subst p
    have hdvd : 2 ∣ (2 ^ k : ℕ) := dvd_pow_self 2 hk.ne'
    have hzodd : Odd (2 + 2 ^ k : ℕ) := hz.eq_two_or_odd'.resolve_left (by
      have hgt := hd.one_lt
      omega)
    exact hzodd.not_two_dvd_nat (dvd_add (dvd_refl 2) hdvd)
  have hsol := (hcase (2 ^ k) p (p + 2 ^ k) hd hp.isPrimePow hz).mpr
    ⟨k, hk, Or.inl ⟨rfl, hpodd, rfl⟩⟩
  exact ⟨(2 ^ k, p, p + 2 ^ k), ⟨hd, hp.isPrimePow, hz.isPrimePow, hsol.1, hsol.2⟩, rfl⟩

end OMA.R_mo_508114_R1
