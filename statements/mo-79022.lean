import Mathlib

/-!
# Strictly upper and strictly lower triangular matrices are dual under the trace pairing

Source: https://mathoverflow.net/questions/79022 (Hodge theory for Lie algebra (co)homology),
the question body and Theo Johnson-Freyd's comment on it. The question identifies the dual
`𝔫*` of the nilradical `𝔫` of a parabolic subalgebra with the nilradical of the opposite
parabolic via the Killing form; the comment makes this concrete: `𝔫` is the Lie algebra of
upper triangular matrices, `𝔫*` that of lower triangular matrices, and the two are in duality.
This file states that concrete duality for the Borel case of `𝔤𝔩ₙ`.

Conventions: `k` is any commutative ring and `n` any natural number; `nPlus k n` is the
`k`-submodule of `n × n` matrices `X` with `X i j = 0` whenever `j ≤ i` (strictly upper
triangular), `nMinus k n` the one with `Y i j = 0` whenever `i ≤ j` (strictly lower
triangular). The pairing is the trace form `(X, Y) ↦ trace (X * Y)`, which on these spaces is
the Killing form of `𝔤𝔩ₙ` up to the factor `2n` (strictly triangular matrices have trace zero).
The statement: every `k`-linear functional `φ` on `nPlus k n` is `X ↦ trace (X * Y)` for
exactly one `Y` in `nMinus k n`; that is, `Y ↦ (X ↦ trace (X * Y))` is a bijection from
`nMinus k n` onto `Module.Dual k (nPlus k n)` (it is visibly `k`-linear).

Credit: @yhay81

Not stated here: general parabolic subalgebras of a simple Lie algebra, the Killing form of
`𝔰𝔩ₙ` itself, and the question's subject (Kostant's adjointness of `d` and `δ` and the Hodge
decomposition).
-/

namespace OMA.S_mo_79022

/-- Strictly upper triangular `n × n` matrices over `k`. -/
def nPlus (k : Type) [CommRing k] (n : ℕ) : Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {X | ∀ i j, j ≤ i → X i j = 0}
  add_mem' := fun ha hb i j h => by simp [ha i j h, hb i j h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ hx i j h => by simp [hx i j h]

/-- Strictly lower triangular `n × n` matrices over `k`. -/
def nMinus (k : Type) [CommRing k] (n : ℕ) : Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {Y | ∀ i j, i ≤ j → Y i j = 0}
  add_mem' := fun ha hb i j h => by simp [ha i j h, hb i j h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ hx i j h => by simp [hx i j h]

/-- Every linear functional on `nPlus k n` is `X ↦ trace (X * Y)` for a unique `Y ∈ nMinus k n`. -/
theorem main :
    ∀ (k : Type) [CommRing k] (n : ℕ) (φ : Module.Dual k (nPlus k n)),
      ∃! Y : nMinus k n, ∀ X : nPlus k n,
        φ X = ((X : Matrix (Fin n) (Fin n) k) * (Y : Matrix (Fin n) (Fin n) k)).trace := by
  sorry

end OMA.S_mo_79022
