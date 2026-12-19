import Mathlib

/-!
# Connected Hopf algebra of infinite Gelfand–Kirillov dimension with finite-dimensional primitive space

Source: https://mathoverflow.net/questions/402754

We formalize the existence of a connected Hopf algebra `H` over `ℚ` whose primitive subspace
`{x ∈ H | Δ(x) = x ⊗ 1 + 1 ⊗ x}` is finite-dimensional while `H` has infinite Gelfand–Kirillov
dimension.
-/

namespace OMA.S_mo_402754

/-- A `k`-subspace `C` of a `k`-coalgebra `H` is a subcoalgebra if `comul` maps `C` into
`C ⊗[k] C` inside `H ⊗[k] H`. -/
def IsSubcoalgebra (k H : Type*) [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
    (C : Submodule k H) : Prop :=
  ∀ x ∈ C, Coalgebra.comul (R := k) x ∈ LinearMap.range (TensorProduct.map C.subtype C.subtype)

/-- A Hopf algebra `H` over a field `k` is connected if every nonzero subcoalgebra contains `1`,
equivalently its coradical is the one-dimensional subcoalgebra `k · 1`. -/
def IsConnectedHopfAlgebra (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    Prop :=
  ∀ C : Submodule k H, IsSubcoalgebra k H C → C ≠ ⊥ → (1 : H) ∈ C

/-- The `k`-subspace of primitive elements `{x ∈ H | Δ(x) = x ⊗ 1 + 1 ⊗ x}`. -/
def primitiveSpace (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    Submodule k H where
  carrier := {x : H | Coalgebra.comul (R := k) x = x ⊗ₜ[k] (1 : H) + (1 : H) ⊗ₜ[k] x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Coalgebra.comul (R := k) (x + y) = (x + y) ⊗ₜ[k] (1 : H) + (1 : H) ⊗ₜ[k] (x + y)
    change Coalgebra.comul (R := k) x = x ⊗ₜ[k] (1 : H) + (1 : H) ⊗ₜ[k] x at hx
    change Coalgebra.comul (R := k) y = y ⊗ₜ[k] (1 : H) + (1 : H) ⊗ₜ[k] y at hy
    rw [map_add, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  smul_mem' := by
    intro c x hx
    change Coalgebra.comul (R := k) (c • x) = (c • x) ⊗ₜ[k] (1 : H) + (1 : H) ⊗ₜ[k] (c • x)
    change Coalgebra.comul (R := k) x = x ⊗ₜ[k] (1 : H) + (1 : H) ⊗ₜ[k] x at hx
    rw [map_smul, hx, smul_add]
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul]

/-- The subspace `(k · 1 + span S)^n` spanned by products of lists of length at most `n`
whose entries lie in `S`. -/
def wordSpan (k : Type*) {H : Type*} [Field k] [Ring H] [Algebra k H]
    (S : Finset H) (n : ℕ) : Submodule k H :=
  Submodule.span k {x : H | ∃ l : List H, l.length ≤ n ∧ (∀ a ∈ l, a ∈ S) ∧ x = l.prod}

/-- A `k`-algebra `H` has infinite Gelfand–Kirillov dimension if for every exponent `d : ℕ`
there exists a finite subset `S ⊆ H` whose word-growth subspace `wordSpan k S n` has dimension
exceeding any constant multiple of `n ^ d` for all sufficiently large `n`. -/
def HasInfiniteGKDim (k H : Type*) [Field k] [Ring H] [Algebra k H] : Prop :=
  ∀ d : ℕ, ∃ S : Finset H, ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
    C * (n : ℝ) ^ d < (Module.finrank k (wordSpan k S n) : ℝ)

/-- There exists a connected Hopf algebra over `ℚ` with finite-dimensional primitive space
and infinite Gelfand–Kirillov dimension. -/
theorem main :
    ∃ (H : Type) (_ : Ring H) (_ : HopfAlgebra ℚ H),
      IsConnectedHopfAlgebra ℚ H ∧
      FiniteDimensional ℚ (primitiveSpace ℚ H) ∧
      HasInfiniteGKDim ℚ H := by
  sorry

end OMA.S_mo_402754
