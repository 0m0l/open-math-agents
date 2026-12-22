import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1

/-!
Reduction `AgrawalConjecture.agrawal_conjecture.R1.H1.R2` of the prime-level step in
Agrawal's conjecture (`R1.H1`).

Unconditionally proves:
1. Complete elimination of `p = 2`: `n.Coprime 2` forces `Odd n`, and `2 ∣ n^2 - 1` for every
   odd `n`.
2. Complete elimination of `p = 3`: `n.Coprime 3` forces `n % 3 ∈ {1, 2}`, and `3 ∣ n^2 - 1`
   whenever `3 ∤ n`.
3. Composite lower bounds: `4 ≤ n` in general and `9 ≤ n` when `Odd n`, forcing `5 ≤ p`.

Splits the remaining `5 ≤ p` prime frontier by parity of `n`:
- `H1`: Even composite `n ≥ 4`.
- `H2`: Odd composite `n ≥ 9`.
-/

-- Reduction AgrawalConjecture.agrawal_conjecture.R1.H1.R2 of step AgrawalConjecture.agrawal_conjecture.R1.H1
-- Credit: @danwahl

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R2

open Polynomial

private lemma two_dvd_sq_sub_one_of_coprime {n : ℕ} (hcop : n.Coprime 2) :
    2 ∣ n ^ 2 - 1 := by
  have hodd : n % 2 = 1 := by
    by_contra h
    have h2n : 2 ∣ n := by omega
    have h2g : 2 ∣ Nat.gcd n 2 := Nat.dvd_gcd h2n (dvd_refl 2)
    rw [hcop.gcd_eq_one] at h2g
    omega
  have hsq : n ^ 2 % 2 = 1 := by
    have : n ^ 2 = n * n := sq n
    rw [this, Nat.mul_mod, hodd]
  omega

private lemma three_dvd_sq_sub_one_of_coprime {n : ℕ} (hn : 1 < n) (hcop : n.Coprime 3) :
    3 ∣ n ^ 2 - 1 := by
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by
    by_contra h
    have h3n : 3 ∣ n := by omega
    have h3g : 3 ∣ Nat.gcd n 3 := Nat.dvd_gcd h3n (dvd_refl 3)
    rw [hcop.gcd_eq_one] at h3g
    omega
  have hsq : n ^ 2 % 3 = 1 := by
    have : n ^ 2 = n * n := sq n
    rw [this, Nat.mul_mod]
    rcases hmod with hm | hm <;> simp [hm]
  have hge1 : 1 ≤ n ^ 2 := by nlinarith
  omega

/-- Even composite `n ≥ 4` and prime `p ≥ 5`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 4 ≤ n → Even n → ¬ n.Prime → 5 ≤ p → p.Prime → n.Coprime p →
    let x := (X : Polynomial (ZMod n))
    (x ^ p - 1) ^ 2 ∣ (x - 1) ^ n - (x ^ n - 1) → p ∣ n ^ 2 - 1

/-- Odd composite `n ≥ 9` and prime `p ≥ 5`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 9 ≤ n → Odd n → ¬ n.Prime → 5 ≤ p → p.Prime → n.Coprime p →
    let x := (X : Polynomial (ZMod n))
    (x ^ p - 1) ^ 2 ∣ (x - 1) ^ n - (x ^ n - 1) → p ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R1.H1 := by
  intro h1 h2 n p hn hnp hp hcop x hdiv
  by_cases hp2 : p = 2
  · subst hp2
    exact two_dvd_sq_sub_one_of_coprime hcop
  · by_cases hp3 : p = 3
    · subst hp3
      exact three_dvd_sq_sub_one_of_coprime hn hcop
    · have hp5 : 5 ≤ p := by
        have h2 := hp.two_le
        have hp4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
        omega
      rcases Nat.even_or_odd n with hev | hodd
      · have hn4 : 4 ≤ n := by
          rcases hev with ⟨k, rfl⟩
          by_contra hlt
          have hk1 : k = 1 := by omega
          subst hk1
          exact hnp (by norm_num)
        exact h1 n p hn4 hev hnp hp5 hp hcop hdiv
      · have hn9 : 9 ≤ n := by
          rcases hodd with ⟨k, rfl⟩
          by_contra hlt
          have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk with rfl | rfl | rfl <;> exact hnp (by norm_num)
        exact h2 n p hn9 hodd hnp hp5 hp hcop hdiv

end OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R2
