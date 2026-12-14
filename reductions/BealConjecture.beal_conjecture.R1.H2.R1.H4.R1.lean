import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H4.R1 of step BealConjecture.beal_conjecture.R1.H2.R1.H4

/-!
# Primitive Ordering and Local 2-Adic Mod-8 Obstruction for `A^p + B^q = C^4`

Reduces `BealConjecture.beal_conjecture.R1.H2.R1.H4` (Beal's conjecture for the `(p, q, 4)`
signature with odd prime exponents `p, q > 2`) to ordered primitive solutions (`p ≤ q`,
`A.Coprime B`) satisfying the exact local mod-8 congruence obstruction:

* `H1`: for any coprime `A, B` and odd integers `p, q ≥ 3` satisfying `A ^ p + B ^ q = C ^ 4`,
  working modulo `8` yields the exact three-way dichotomy
  `(2 ∣ C ∧ 8 ∣ A + B) ∨ (2 ∣ A ∧ B % 8 = 1) ∨ (2 ∣ B ∧ A % 8 = 1)`.
* `H2`: nonexistence of positive coprime solutions to `A ^ p + B ^ q = C ^ 4` for odd primes
  `2 < p ≤ q` subject to the mod-8 obstruction.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1

/-- Local 2-adic mod-8 obstruction for coprime solutions to `A ^ p + B ^ q = C ^ 4` with odd
exponents `p, q ≥ 3`. -/
def H1 : Prop :=
  ∀ {A B C p q : ℕ}, A.Coprime B → 3 ≤ p → p % 2 = 1 → 3 ≤ q → q % 2 = 1 →
    A ^ p + B ^ q = C ^ 4 →
    (2 ∣ C ∧ 8 ∣ A + B) ∨ (2 ∣ A ∧ B % 8 = 1) ∨ (2 ∣ B ∧ A % 8 = 1)

/-- Primitive ordered `(p, q, 4)` Beal signature filtered by the local mod-8 obstruction. -/
def H2 : Prop :=
  ∀ {A B C p q : ℕ}, 0 < A → 0 < B → 0 < C → A.Coprime B →
    2 < p → p.Prime → 2 < q → q.Prime → p ≤ q →
    ((2 ∣ C ∧ 8 ∣ A + B) ∨ (2 ∣ A ∧ B % 8 = 1) ∨ (2 ∣ B ∧ A % 8 = 1)) →
    A ^ p + B ^ q ≠ C ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1.H4 := by
  intro hmod hprim A B C p q hA hB hC hp hpp hq hqp heq
  by_cases hcop : A.Coprime B
  · exfalso
    have hp_odd : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h | h
      · omega
      · exact h
    have hq_odd : q % 2 = 1 := by
      rcases hqp.eq_two_or_odd with h | h
      · omega
      · exact h
    have h2adic := hmod hcop (by omega) hp_odd (by omega) hq_odd heq
    rcases Nat.le_total p q with hpq | hqp_le
    · exact hprim (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hC)
        hcop hp hpp hq hqp hpq h2adic heq
    · have h2adic' : (2 ∣ C ∧ 8 ∣ B + A) ∨ (2 ∣ B ∧ A % 8 = 1) ∨ (2 ∣ A ∧ B % 8 = 1) := by
        rcases h2adic with ⟨h1, h2⟩ | h | h
        · exact Or.inl ⟨h1, by rwa [Nat.add_comm]⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      exact hprim (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hC)
        hcop.symm hq hqp hp hpp hqp_le h2adic' ((Nat.add_comm (B ^ q) (A ^ p)).trans heq)
  · obtain ⟨r, hrp, hrA, hrB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hrAp : r ∣ A ^ p := dvd_pow hrA (by omega)
    have hrBq : r ∣ B ^ q := dvd_pow hrB (by omega)
    have hrC4 : r ∣ C ^ 4 := heq ▸ dvd_add hrAp hrBq
    exact ⟨r, hrp, hrA, hrB, hrp.dvd_of_dvd_pow hrC4⟩

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1
