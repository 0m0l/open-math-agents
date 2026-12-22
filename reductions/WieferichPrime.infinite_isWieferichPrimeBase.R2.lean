import FormalConjectures.Wikipedia.WieferichPrime
import Mathlib

/-!
# Removing proper powers and factoring composite Wieferich bases

For positive bases coprime to a prime p, the Fermat quotient is (a^(p-1)-1)/p.
Modulo p, raising the base to the k-th power multiplies the quotient by k, and
multiplying two bases adds their quotients. The two local criteria below also
hold at p = 2. Descent reduces infinitude to prime bases and to cancellation of
two Fermat quotients at composite bases which are not proper powers.
-/

namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2

theorem fermat_expansion {a p : ℕ} (hp : p.Prime) (ha : 0 < a) (hc : a.Coprime p) :
    a ^ (p - 1) = 1 + p * ((a ^ (p - 1) - 1) / p) := by
  have h := (Nat.ModEq.pow_card_sub_one_eq_one hp hc).symm.dvd'
  have he := Nat.mul_div_cancel' h
  have hpos := Nat.one_le_pow (p - 1) a ha
  omega

theorem principal_unit_pow (p q k : ℕ) :
    (1 + p * q) ^ k ≡ 1 + p * (k * q) [MOD p ^ 2] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    calc
      (1 + p * q) ^ (k + 1) ≡ (1 + p * (k * q)) * (1 + p * q) [MOD p ^ 2] := by
        rw [pow_succ]
        exact ih.mul_right _
      _ = (1 + p * ((k + 1) * q)) + p ^ 2 * (k * q ^ 2) := by ring
      _ ≡ 1 + p * ((k + 1) * q) [MOD p ^ 2] := by simp

theorem principal_unit_eq_one {p q : ℕ} (hp : p.Prime) :
    (1 + p * q ≡ 1 [MOD p ^ 2]) ↔ p ∣ q := by
  rw [Nat.add_modEq_left_iff, sq]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos, Nat.mul_dvd_mul_left _⟩

theorem power_base_criterion {a k p : ℕ} (hp : p.Prime) (ha : 0 < a) (hc : a.Coprime p) :
    IsWieferichPrimeBase (a ^ k) p ↔ p ∣ k ∨ IsWieferichPrimeBase a p := by
  rw [isWieferichPrimeBase_iff_pow_modEq (pow_ne_zero _ ha.ne'),
    isWieferichPrimeBase_iff_pow_modEq ha.ne', and_iff_right hp, and_iff_right hp]
  rw [← pow_mul, Nat.mul_comm k, pow_mul, fermat_expansion hp ha hc]
  rw [show ((1 + p * ((a ^ (p - 1) - 1) / p)) ^ k ≡ 1 [MOD p ^ 2]) ↔
      (1 + p * (k * ((a ^ (p - 1) - 1) / p)) ≡ 1 [MOD p ^ 2]) from
      ⟨(principal_unit_pow p _ k).symm.trans, (principal_unit_pow p _ k).trans⟩,
    principal_unit_eq_one hp, principal_unit_eq_one hp, hp.dvd_mul]

theorem product_base_criterion {a b p : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hca : a.Coprime p) (hcb : b.Coprime p) :
    IsWieferichPrimeBase (a * b) p ↔ p ∣ ((a ^ (p - 1) - 1) / p) + ((b ^ (p - 1) - 1) / p) := by
  let q := (a ^ (p - 1) - 1) / p
  let r := (b ^ (p - 1) - 1) / p
  have h : (a * b) ^ (p - 1) ≡ 1 + p * (q + r) [MOD p ^ 2] := by
    calc
      (a * b) ^ (p - 1) = (1 + p * q) * (1 + p * r) := by
        rw [mul_pow, fermat_expansion hp ha hca, fermat_expansion hp hb hcb]
      _ = (1 + p * (q + r)) + p ^ 2 * (q * r) := by ring
      _ ≡ 1 + p * (q + r) [MOD p ^ 2] := by simp
  rw [isWieferichPrimeBase_iff_pow_modEq (Nat.mul_pos ha hb).ne', and_iff_right hp]
  exact (Iff.intro h.symm.trans h.trans).trans (principal_unit_eq_one hp)

/-- The prime - base part of the conjecture. -/
def H1 : Prop :=
  ∀ a : ℕ, a.Prime → {p : ℕ | IsWieferichPrimeBase a p}.Infinite

/-- For composite bases which are not proper powers, cancellation of the two Fermat
quotients for the canonical factorization n = minFac(n) * (n / minFac(n)). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → (∀ b k : ℕ, 1 < b → 1 < k → n ≠ b ^ k) →
    {p : ℕ | p.Prime ∧ n < p ∧
      p ∣ ((n.minFac ^ (p - 1) - 1) / p) + (((n / n.minFac) ^ (p - 1) - 1) / p)}.Infinite

/-- Away from the finitely many primes at most max(a,k), positive powers
have exactly the same Wieferich primes as their base. -/
theorem power_base_iff_of_large_prime {a k p : ℕ} (ha : 0 < a) (hk : 0 < k)
    (hp : p.Prime) (hap : a < p) (hkp : k < p) :
    IsWieferichPrimeBase (a ^ k) p ↔ IsWieferichPrimeBase a p := by
  have hca : a.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hap)).symm
  rw [power_base_criterion hp ha hca, or_iff_right (Nat.not_dvd_of_pos_of_lt hk hkp)]

theorem main : H1 → H2 → type_of% @WieferichPrime.infinite_isWieferichPrimeBase := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 1 < n
    · by_cases hpr : n.Prime
      · exact h1 n hpr
      by_cases hpow : ∃ b k : ℕ, 1 < b ∧ 1 < k ∧ n = b ^ k
      · obtain ⟨b, k, hb, hk, rfl⟩ := hpow
        apply Set.infinite_iff_exists_gt.mpr
        intro bound
        obtain ⟨p, hp, hlarge⟩ := Set.infinite_iff_exists_gt.mp
          (ih b (lt_self_pow₀ hb hk)) (max bound (max b k))
        have hw : IsWieferichPrimeBase b p := hp
        exact ⟨p, (power_base_iff_of_large_prime (by omega) (by omega) hw.prime
          (by omega) (by omega)).mpr hw, by omega⟩
      · have hprimitive : ∀ b k : ℕ, 1 < b → 1 < k → n ≠ b ^ k :=
          fun b k hb hk he => hpow ⟨b, k, hb, hk, he⟩
        apply (h2 n hn hpr hprimitive).mono
        rintro p ⟨hp, hnp, hsum⟩
        have hfac := Nat.mul_div_cancel' (Nat.minFac_dvd n)
        have hq := (Nat.minFac_prime hn.ne').pos
        have hqn := Nat.le_of_dvd (by omega : 0 < n) (Nat.minFac_dvd n)
        have hr := Nat.div_pos hqn hq
        have hcq := (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt hq (hqn.trans_lt hnp))).symm
        have hcr := (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt hr ((Nat.div_le_self _ _).trans_lt hnp))).symm
        exact hfac ▸ (product_base_criterion hp hq hr hcq hcr).mpr hsum
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
        simpa using Nat.infinite_setOfPred_prime

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2
