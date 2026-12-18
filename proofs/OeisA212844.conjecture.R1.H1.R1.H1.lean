import OMAReductions.R_OeisA212844_conjecture_R1_H1_R1
import Mathlib

/-! Modular certificates for the five odd remainders in `H1`. -/

open OeisA212844

-- Binary modular exponentiation as in `OMA.R_OeisA212844_conjecture_R1.finite_witnesses`.
private def binaryModPow (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | l + 1, e =>
    let t := binaryModPow n l (e / 2)
    t * t * 2 ^ (e % 2) % n

private theorem binaryModPow_correct (n l e : ℕ) (he : e < 2 ^ l) :
    binaryModPow n l e ≡ 2 ^ e [MOD n] := by
  induction l generalizing e with
  | zero =>
    obtain rfl : e = 0 := by simpa using he
    simpa [binaryModPow] using Nat.mod_modEq 1 n
  | succ l ih =>
    have hhalf : e / 2 < 2 ^ l := by rw [pow_succ] at he; omega
    have hmod := ih (e / 2) hhalf
    rw [binaryModPow]
    apply (Nat.mod_modEq ..).trans
    conv_rhs => rw [show e = (e / 2 + e / 2) + e % 2 by omega, pow_add, pow_add]
    exact (hmod.mul hmod).mul_right _

private theorem witness (n h l : ℕ) (hn : h < n) (hl : n + 2 < 2 ^ l)
    (hcalc : binaryModPow n l (n + 2) = h) : ∃ m : ℕ, 1 ≤ m ∧ a m = h := by
  refine ⟨n, by omega, Nat.mod_eq_of_modEq ?_ hn⟩
  have hmod := binaryModPow_correct n l (n + 2) hl
  rw [hcalc] at hmod
  exact hmod.symm

theorem OMA.solution : OMA.R_OeisA212844_conjecture_R1_H1_R1.H1 := by
  intro h hm _ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact witness 248470753627423 69 48 (by decide) (by decide) (by decide +kernel)
  · exact witness 384480474673 91 39 (by decide) (by decide) (by decide +kernel)
  · exact witness 16647865799 157 34 (by decide) (by decide) (by decide +kernel)
  · exact witness 72737443202759 175 47 (by decide) (by decide) (by decide +kernel)
  · exact witness 9995439539 195 34 (by decide) (by decide) (by decide +kernel)
