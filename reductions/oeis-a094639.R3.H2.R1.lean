import OMAReductions.R_oeis_a094639_R3

namespace OMA.R_oeis_a094639_R3_H2_R1

open Polynomial OMA.S_oeis_a094639

/-- Even-degree case: for every even `n ≥ 4`, `catalanSqPoly n` has no nontrivial factorization
into two factors of degree at least `2` over `ℚ`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∀ f g : ℚ[X],
    catalanSqPoly n = f * g → 2 ≤ f.natDegree → 2 ≤ g.natDegree → False

/-- Odd-degree case: for every odd `n ≥ 5`, `catalanSqPoly n` has no nontrivial factorization
into two factors of degree at least `2` over `ℚ`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ f g : ℚ[X],
    catalanSqPoly n = f * g → 2 ≤ f.natDegree → 2 ≤ g.natDegree → False

theorem main : H1 → H2 → OMA.R_oeis_a094639_R3.H2 := by
  intro h1 h2 n hn f g hfg hf hg
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he f g hfg hf hg
  · have hn5 : 5 ≤ n := by obtain ⟨m, hm⟩ := ho; omega
    exact h2 n hn5 ho f g hfg hf hg

end OMA.R_oeis_a094639_R3_H2_R1
