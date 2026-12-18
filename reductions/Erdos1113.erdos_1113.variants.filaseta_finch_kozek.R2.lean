import FormalConjectures.ErdosProblems.«1113»
import Mathlib

namespace OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2

open Erdos1113

-- Credit: @bigdegenenergy.

/-- The seven Selfridge primes cover the entire residue class of 78557. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≡ 78557 [MOD 70050435] →
    (∀ p ∈ ({3, 5, 7, 13, 19, 37, 73} : Finset ℕ), p.Prime) ∧
    (∀ n : ℕ, ∃ p ∈ ({3, 5, 7, 13, 19, 37, 73} : Finset ℕ), p ∣ k * 2 ^ n + 1)

/-- The open remainder: non-perfect-power Sierpiński numbers in other residue classes. -/
def H2 : Prop :=
  ∀ k : ℕ, k.IsSierpinskiNumber → ¬ k.IsPerfectPower →
    ¬ (k ≡ 78557 [MOD 70050435]) → HasFinitePrimeCoveringSet k

/-- Check the 36 residues and lift each witness using the common period. -/
theorem progression_cover : H1 := by
  intro k hk
  refine ⟨by decide, ?_⟩
  have periods : ∀ p ∈ ({3, 5, 7, 13, 19, 37, 73} : Finset ℕ),
      p ∣ 70050435 ∧ (2 ^ 36 ≡ 1 [MOD p]) := by decide
  have residues : ∀ r : Fin 36,
      ∃ p ∈ ({3, 5, 7, 13, 19, 37, 73} : Finset ℕ),
        p ∣ 78557 * 2 ^ (r : ℕ) + 1 := by decide
  intro n
  let r : Fin 36 := ⟨n % 36, Nat.mod_lt _ (by decide)⟩
  obtain ⟨p, hp, hd⟩ := residues r
  obtain ⟨hmod, hperiod⟩ := periods p hp
  have hn : (r : ℕ) + 36 * (n / 36) = n := Nat.mod_add_div n 36
  have hpow : 2 ^ n ≡ 2 ^ (r : ℕ) [MOD p] := calc
    2 ^ n = 2 ^ (r : ℕ) * (2 ^ 36) ^ (n / 36) := by
      rw [← pow_mul, ← pow_add, hn]
    _ ≡ 2 ^ (r : ℕ) * 1 ^ (n / 36) [MOD p] :=
      (Nat.ModEq.refl _).mul (hperiod.pow (n / 36))
    _ = 2 ^ (r : ℕ) := by simp
  have hterm : k * 2 ^ n + 1 ≡ 78557 * 2 ^ (r : ℕ) + 1 [MOD p] :=
    ((hk.of_dvd hmod).mul hpow).add_right 1
  exact ⟨p, hp, Nat.modEq_zero_iff_dvd.mp (hterm.trans hd.modEq_zero_nat)⟩

theorem main : H1 → H2 → type_of% @Erdos1113.erdos_1113.variants.filaseta_finch_kozek := by
  intro h1 h2 k hk
  classical
  by_cases hpower : k.IsPerfectPower
  · exact Or.inl hpower
  · right
    by_cases hclass : k ≡ 78557 [MOD 70050435]
    · exact ⟨{3, 5, 7, 13, 19, 37, 73}, h1 k hclass⟩
    · exact h2 k hk hpower hclass

end OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2
