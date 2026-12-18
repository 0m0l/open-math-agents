import OMAStatements.S_oeis_a243451
import Mathlib

namespace OMA.R_oeis_a243451_R1

def H1 : Prop :=
  Function.Injective (fun m : ℕ => 4 * m ^ 2 + 4 * m + 17) ∧
    ∀ m : ℕ, 4 * m ^ 2 + 4 * m + 17 = (2 * m + 1) ^ 2 + 16

def H2 : Prop :=
  Set.Infinite {m : ℕ | (4 * m ^ 2 + 4 * m + 17).Prime}

lemma odd_sq_plus_16_subset (h1 : H1) :
    (fun m : ℕ => 4 * m ^ 2 + 4 * m + 17) '' {m : ℕ | (4 * m ^ 2 + 4 * m + 17).Prime} ⊆
      {p : ℕ | p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 16} := by
  rintro p ⟨m, hp, rfl⟩
  exact ⟨hp, 2 * m + 1, h1.2 m⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243451.main := by
  intro h1 h2
  exact (h2.image h1.1.injOn).mono (odd_sq_plus_16_subset h1)

end OMA.R_oeis_a243451_R1
