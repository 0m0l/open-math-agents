import OMAReductions.R_Mahler32_mahler_conjecture_R2
import Mathlib.Tactic.Linarith

/-
# Reduction of `Mahler32.mahler_conjecture.R2.H2`

Splits the unbounded 2-adic valuation hypothesis for Mahler orbits `T(m) = (3 * m + 1) / 2` into:
- `H1`: Every orbit starting from `g >= 1` hits an even integer (`K = 1`), which is elementary
  and directly provable via the descent `v_2(T(m) + 1) = v_2(m + 1) - 1` on odd `m`.
- `H2`: Every orbit starting from an even integer `2 * m >= 2` hits a multiple of `2 ^ K` for
  every `K >= 2`.
-/

namespace OMA.R_Mahler32_mahler_conjecture_R2_H2_R1

/-- Every Mahler orbit starting from `g >= 1` eventually hits an even integer. -/
def H1 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ n : ℕ, 2 ∣ (fun m => (3 * m + 1) / 2)^[n] g

/-- Every Mahler orbit starting from an even positive integer hits a multiple of `2 ^ K` for
every `K >= 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ K : ℕ, 2 ≤ K → ∃ n : ℕ, 2 ^ K ∣ (fun x => (3 * x + 1) / 2)^[n] (2 * m)

section

private lemma iterate_ge_one {g : ℕ} (hg : 1 ≤ g) (n : ℕ) :
    1 ≤ (fun m => (3 * m + 1) / 2)^[n] g := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    omega

end

theorem main : H1 → H2 → OMA.R_Mahler32_mahler_conjecture_R2.H2 := by
  intro h1 h2 g hg K
  rcases K with _ | _ | K
  · exact ⟨0, by simp⟩
  · simpa using h1 g hg
  · obtain ⟨n₁, hn₁⟩ := h1 g hg
    have hpos : 1 ≤ (fun m => (3 * m + 1) / 2)^[n₁] g := iterate_ge_one hg n₁
    obtain ⟨m, hm⟩ := hn₁
    have hm1 : 1 ≤ m := by omega
    obtain ⟨n₂, hn₂⟩ := h2 m hm1 (K + 2) (by omega)
    refine ⟨n₂ + n₁, ?_⟩
    rw [Function.iterate_add_apply, hm]
    exact hn₂

end OMA.R_Mahler32_mahler_conjecture_R2_H2_R1
