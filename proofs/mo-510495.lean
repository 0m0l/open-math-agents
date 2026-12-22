import OMAStatements.S_mo_510495
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510495.main := by
  intro G _ q hq hcard
  have hp : Fact (Nat.card G).Prime := ⟨hcard ▸ hq⟩
  have hcyc : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
  set ψ := zmodCyclicMulEquiv hcyc
  refine ⟨fun g h => ψ (Multiplicative.ofAdd
    (Multiplicative.toAdd (ψ.symm g) * Multiplicative.toAdd (ψ.symm h))), ?_, ?_⟩
  · intro u v a b
    simp only [map_zpow, toAdd_zpow]
    rw [← map_zpow, ← ofAdd_zsmul]
    congr 2
    simp only [zsmul_eq_mul]
    push_cast
    ring
  · intro g h he
    rw [MulEquiv.map_eq_one_iff, ofAdd_eq_one, mul_eq_zero] at he
    rcases he with h1 | h1
    · left
      rw [toAdd_eq_zero, MulEquiv.map_eq_one_iff] at h1
      exact h1
    · right
      rw [toAdd_eq_zero, MulEquiv.map_eq_one_iff] at h1
      exact h1
