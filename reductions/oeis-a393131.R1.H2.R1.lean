import OMAReductions.R_oeis_a393131_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a393131.R1 at B = 863.
  For every B ≤ 863, n = 864 gives 2 * n + 1 = 1729 = 7 * 13 * 19, which is
  squarefree, composite, and has p - 1 ∣ 864 for each prime divisor p ∈ {7, 13, 19}.
  The leftover is every B > 863.
-/

namespace OMA.R_oeis_a393131_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 863 → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧
    ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

def H2 : Prop :=
  ∀ B : ℕ, 863 < B → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧
    ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨864, by omega, ?_, ?_, ?_⟩
  · have h1729 : 2 * 864 + 1 = 7 * (13 * 19) := by norm_num
    rw [h1729]
    have h7 : Squarefree (7 : ℕ) := (by norm_num : Nat.Prime 7).squarefree
    have h13 : Squarefree (13 : ℕ) := (by norm_num : Nat.Prime 13).squarefree
    have h19 : Squarefree (19 : ℕ) := (by norm_num : Nat.Prime 19).squarefree
    have h1319 : Squarefree (13 * 19 : ℕ) :=
      (Nat.squarefree_mul (by norm_num : Nat.Coprime 13 19)).mpr ⟨h13, h19⟩
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 7 (13 * 19))).mpr ⟨h7, h1319⟩
  · norm_num
  · intro p hp hdvd
    have h1729 : 2 * 864 + 1 = 7 * (13 * 19) := by norm_num
    rw [h1729] at hdvd
    rcases hp.dvd_mul.mp hdvd with h7 | h1319
    · have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7
      subst hp7; norm_num
    · rcases hp.dvd_mul.mp h1319 with h13 | h19
      · have hp13 : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13
        subst hp13; norm_num
      · have hp19 : p = 19 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h19
        subst hp19; norm_num

theorem main : H1 → H2 → OMA.R_oeis_a393131_R1.H2 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 863 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a393131_R1_H2_R1
