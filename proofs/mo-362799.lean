import OMAStatements.S_mo_362799
import Mathlib

/-!
# Order dimension embedding into `P → ℕ` (MathOverflow 362799)

Proves all three parts for a finite poset `P`:
1. `P → ℕ` is generated as an `AddSubmonoid` by `fun p => Pi.single p 1`.
2. Pointwise order on `P → ℕ` equals additive divisibility `b = a + c`.
3. `fun p q => if q ≤ p then 1 else 0` is an order embedding `P ↪o (P → ℕ)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_362799.main := by
  intro P _ _
  classical
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun p => Pi.single p 1, ?_⟩
    rw [eq_top_iff]
    intro f _
    have hf : f = ∑ p : P, f p • Pi.single p (1 : ℕ) := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hf]
    exact sum_mem fun p _ => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self p)) (f p)
  · intro a b
    constructor
    · intro hab
      refine ⟨b - a, ?_⟩
      ext p
      exact (Nat.add_sub_of_le (hab p)).symm
    · rintro ⟨c, rfl⟩ p
      exact Nat.le_add_right _ _
  · refine ⟨⟨fun p q => if q ≤ p then 1 else 0, ?_⟩, ?_⟩
    · intro p₁ p₂ h
      have h1 : (if p₁ ≤ p₂ then (1 : ℕ) else 0) = 1 := by
        have hp1 : (if p₁ ≤ p₁ then (1 : ℕ) else 0) = 1 := if_pos le_rfl
        have := congr_fun h p₁
        simpa [hp1] using this.symm
      have h2 : (if p₂ ≤ p₁ then (1 : ℕ) else 0) = 1 := by
        have hp2 : (if p₂ ≤ p₂ then (1 : ℕ) else 0) = 1 := if_pos le_rfl
        have := congr_fun h p₂
        simpa [hp2] using this
      split_ifs at h1 h2 with h12 h21
      · exact le_antisymm h12 h21
      all_goals contradiction
    · intro p₁ p₂
      change (∀ q : P, (if q ≤ p₁ then (1 : ℕ) else 0) ≤ (if q ≤ p₂ then 1 else 0)) ↔ p₁ ≤ p₂
      constructor
      · intro h
        have := h p₁
        simp only [le_refl, ↓reduceIte] at this
        by_contra hnot
        simp [hnot] at this
      · intro hp q
        by_cases hq : q ≤ p₁
        · simp [hq, hq.trans hp]
        · simp [hq]
