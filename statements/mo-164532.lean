import Mathlib

/-!
# Algorithms to find the solutions of a homogenous matrix equations for non-commutative rings

Source: https://mathoverflow.net/questions/164532
Credit: @marcusbuffett

For matrices over the ring of linear endomorphisms, form the block
linear map B on the underlying vector spaces given by the matrix.
All left solutions of xM = 0 are precisely the linear maps from the
cokernel of B to the underlying vector space. In finite dimension this
gives a nullspace computation on an ordinary scalar block matrix.
-/

namespace OMA.S_mo_164532

open scoped BigOperators

noncomputable def operatorRow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (x : Fin m → Module.End K V) : (Fin m → V) →ₗ[K] V :=
  LinearMap.lsum K (fun _ => V) K x

noncomputable def operatorBlock {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Module.End K V)) :
    (Fin n → V) →ₗ[K] (Fin m → V) :=
  LinearMap.pi (fun i => operatorRow (M i))

def LeftSolutions {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Module.End K V)) :=
  {x : Fin m → Module.End K V // ∀ j : Fin n, ∀ v : V, ∑ i, x i (M i j v) = 0}

theorem main :
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (Module.End K V)),
      ∃ e : LeftSolutions M ≃ (((Fin m → V) ⧸ LinearMap.range (operatorBlock M)) →ₗ[K] V),
        ∀ x : LeftSolutions M,
          (e x).comp (LinearMap.range (operatorBlock M)).mkQ = operatorRow x.1 := by
  sorry

end OMA.S_mo_164532
