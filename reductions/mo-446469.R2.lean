import OMAStatements.S_mo_446469
import Mathlib

/-
Credit: @bigdegenenergy.

For a prime p ≡ 1 (mod 4), Fermat's two-squares theorem gives p = u² + v².
Multiplying by m² gives two squares for p·m². Use fourth-power witnesses
(0, 0) or (1, 1) to represent p·m² or p·m² + 2, respectively.
For odd m these are odd numbers in the two different classes modulo 4.
The remaining case is restricted to numbers with neither of these forms.
-/

namespace OMA.R_mo_446469_R2

/-- The prime-times-square family and its translate by two. -/
def H1 : Prop :=
  ∀ p m d : ℕ, p.Prime → p % 4 = 1 → Odd m → (d = 0 ∨ d = 2) →
    ∃ x y z t : ℕ, p * m ^ 2 + d = x ^ 2 + y ^ 2 + z ^ 4 + t ^ 4

/-- The complementary odd integers above 599. -/
def H2 : Prop :=
  ∀ n : ℕ, 599 < n → Odd n →
    (¬ ∃ p m : ℕ, p.Prime ∧ p % 4 = 1 ∧ Odd m ∧
      (n = p * m ^ 2 ∨ n = p * m ^ 2 + 2)) →
    ∃ x y z t : ℕ, n = x ^ 2 + y ^ 2 + z ^ 4 + t ^ 4

theorem prime_square_case : H1 := by
  intro p m d hp hp4 _ hd
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hscaled : p * m ^ 2 = (u * m) ^ 2 + (v * m) ^ 2 := by
    rw [← huv]
    ring
  rcases hd with rfl | rfl
  · exact ⟨u * m, v * m, 0, 0, by simpa using hscaled⟩
  · refine ⟨u * m, v * m, 1, 1, ?_⟩
    rw [hscaled]
    ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_446469.main := by
  intro h1 h2 a ha
  by_cases h : ∃ p m : ℕ, p.Prime ∧ p % 4 = 1 ∧ Odd m ∧
    (2 * a + 1 = p * m ^ 2 ∨ 2 * a + 1 = p * m ^ 2 + 2)
  · obtain ⟨p, m, hp, hp4, hm, he | he⟩ := h
    · rw [he]
      simpa using h1 p m 0 hp hp4 hm (Or.inl rfl)
    · rw [he]
      exact h1 p m 2 hp hp4 hm (Or.inr rfl)
  · exact h2 (2 * a + 1) (by omega) ⟨a, by omega⟩ h

end OMA.R_mo_446469_R2
