import Mathlib

/-!
# Normal subgroups of the finite Coxeter group of type B_n
Source: https://mathoverflow.net/questions/339345
The asker observes computationally that the Coxeter group B_n (n > 4) has exactly 9 normal subgroups
and asks for a description. We model B_n in its standard form as the hyperoctahedral group
(signed permutations): the semidirect product of the sign group `(Z/2)^n` by the symmetric group
`S_n` permuting the coordinates (this is the Coxeter group of type B_n, of order `2^n * n!`).
The claim is that for every `n ≥ 5` this group has exactly 9 normal subgroups.
-/

namespace OMA.S_mo_339345

/-- The sign group `(Z/2)^n`, written multiplicatively. -/
abbrev Sgn (n : ℕ) := Fin n → Multiplicative (ZMod 2)

/-- `S_n` acts on `(Z/2)^n` by permuting coordinates. -/
def permAct (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (Sgn n) where
  toFun σ :=
    { toFun := fun v i => v (σ⁻¹ i)
      invFun := fun v i => v (σ i)
      left_inv := fun v => by funext i; simp
      right_inv := fun v => by funext i; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext; rfl
  map_mul' := fun σ τ => by ext v i; simp [mul_inv_rev]

/-- The hyperoctahedral group `(Z/2)^n ⋊ S_n` of signed permutations, i.e. the Coxeter group `B_n`. -/
abbrev HyperOct (n : ℕ) := Sgn n ⋊[permAct n] Equiv.Perm (Fin n)

theorem main : ∀ n : ℕ, 5 ≤ n → Nat.card {N : Subgroup (HyperOct n) // N.Normal} = 9 := by
  sorry

end OMA.S_mo_339345
