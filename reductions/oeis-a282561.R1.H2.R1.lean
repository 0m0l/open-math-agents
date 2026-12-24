import OMAReductions.R_oeis_a282561_R1
import Mathlib

/-!
# Descent for the unique representations in OEIS A282561

Zhi-Wei Sun's conjecture, https://oeis.org/A282561. This refines the uniqueness
direction in @simonchenjh98's reduction (PR #163391) of @JeremyDevs' statement.

Every admissible quadruple for 16m is divisible by four coordinatewise.
Scaling induces a bijection, so the powers of sixteen in the proposed
classification can be removed exactly. Furthermore a positive final
square in a three-square representation with admissible first pair can
be placed in either of the last two positions. Such an input cannot have
a unique representation. H4 leaves only the remaining primitive cases.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a282561_R1_H2_R1

open OMA.S_oeis_a282561

/-- The first square condition excludes all four coordinates being two mod four. -/
def H1 : Prop :=
  ∀ m x y z w : ℕ, P (16*m) x y z w → 4 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w

/-- The two square conditions scale by four and sixteen respectively. -/
def H2 : Prop :=
  ∀ m x y z w : ℕ, P (16*m) (4*x) (4*y) (4*z) (4*w) ↔ P m x y z w

/-- A family with two distinct admissible quadruples. -/
def H3 : Prop :=
  ∀ n x y v : ℕ, 0 < v → IsSquare (2 * (x : ℤ) - y) → n = x^2 + y^2 + v^2 → a n ≠ 1

/-- Primitive classification outside the three-square family. -/
def H4 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 16 ∣ n →
    (∀ x y v : ℕ, 0 < v → IsSquare (2 * (x : ℤ) - y) → n ≠ x^2 + y^2 + v^2) →
    a n = 1 → n ∈ ({7, 19, 67, 191, 235, 265, 347, 888, 2559} : Finset ℕ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a282561_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n
  have scale_count (m : ℕ) : a m = a (16*m) := by
    unfold a
    refine Set.ncard_congr
      (fun t _ => (4*t.1, 4*t.2.1, 4*t.2.2.1, 4*t.2.2.2)) ?_ ?_ ?_
    · rintro ⟨x,y,z,w⟩ hp
      exact (h₂ m x y z w).mpr hp
    · rintro ⟨x,y,z,w⟩ ⟨x',y',z',w'⟩ _ _ eq
      simp only [Prod.mk.injEq] at eq ⊢
      omega
    · rintro ⟨x,y,z,w⟩ hp
      change P (16*m) x y z w at hp
      obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩,⟨l,rfl⟩⟩ := h₁ m x y z w hp
      exact ⟨(i,j,k,l), (h₂ m i j k l).mp hp, rfl⟩

  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ha
    by_cases hz : n = 0
    · exact Or.inl (Finset.mem_singleton.mpr hz)
    right
    by_cases hd : 16 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : a m = 1 := (scale_count m).trans ha
      rcases ih m (by omega) hm with zero | ⟨k, r, hr, eq⟩
      · have := Finset.mem_singleton.mp zero
        omega
      · exact ⟨k+1, r, hr, by rw [pow_succ', mul_assoc, ← eq]⟩
    · have hfree : ∀ x y v : ℕ, 0 < v → IsSquare (2 * (x : ℤ) - y) → n ≠ x^2 + y^2 + v^2 :=
        fun x y v hv hs eq => h₃ n x y v hv hs eq ha
      exact ⟨0, n, h₄ n (by omega) hd hfree ha, by simp⟩

end OMA.R_oeis_a282561_R1_H2_R1
