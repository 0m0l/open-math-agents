import Mathlib

/-!
# Tropical contact order for the mirror of the projective plane

Hülya Argüz, *Mock modularity of log Gromov–Witten Invariants: the mirror to ℙ²*,
Section 4.2, Equations (4.2)–(4.4).
https://arxiv.org/abs/2602.08153

The three dimension-vector entries weight the toric rays (1, 1), (-2, 1),
and (1, -2). The contact order completing the tropical balancing equation
is (r, r + 3c₁), independent of the second Chern class c₂.
-/

namespace OMA.S_arxiv_2602_08153

def eulerCharacteristic (r c₁ c₂ : ℤ) : ℤ :=
  r + c₁ * (c₁ + 3) / 2 - c₂

def contactOrder (r c₁ c₂ : ℤ) : ℤ × ℤ :=
  let χ := eulerCharacteristic r c₁ c₂
  let n₁ := -χ
  let n₂ := r + c₁ - χ
  let n₃ := r + 2 * c₁ - χ
  Neg.neg (n₁ • (1, 1) + n₂ • (-2, 1) + n₃ • (1, -2))

theorem main : ∀ (r c₁ c₂ : ℤ), contactOrder r c₁ c₂ = (r, r + 3 * c₁) := by
  sorry

end OMA.S_arxiv_2602_08153
