import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Number of generalised tilting modules

Source: https://mathoverflow.net/questions/280307 (Mare)

Let `K` be a field, `n >= 2` an integer, `A_n` the `K`-algebra of `n x n` upper triangular
matrices over `K`, `J` the Jacobson radical of `A_n`, and `B_{n, l} = A_n / J^l` for
`2 <= l <= n`, with global dimension `g`. A basic generalised tilting `B_{n, l}`-module is a
finitely generated `B_{n, l}`-module with `n` pairwise non-isomorphic indecomposable direct
summands such that `Ext^i_{B_{n, l}}(M, M) = 0` for all `1 <= i <= g`. Letting `b_{n, l}`
denote the number of isomorphism classes of basic generalised tilting `B_{n, l}`-modules, the
subdiagonal question asks whether, for every `n >= 3`, `b_{n, n - 1}` equals the OEIS `A071724`
count `3 * C(2n - 2, n - 2) / (n + 1)` (the number of standard Young tableaux of shape
`(n, n - 2)`, starting `3, 9, 28, 90, 297` for `n = 3, 4, 5, 6, 7`).
-/

namespace OMA.S_mo_280307

open CategoryTheory

universe u

/-- The `K`-algebra `A_n` of `n x n` upper triangular matrices over a field `K`. -/
def UpperTriangular (K : Type u) [Field K] (n : ℕ) :
    Subalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {M : Matrix (Fin n) (Fin n) K | ∀ i j : Fin n, j < i → M i j = 0}
  mul_mem' {A B} hA hB i j hij :=
    Finset.sum_eq_zero (s := Finset.univ) fun k _ =>
      (lt_or_ge k i).elim
        (fun hki => (congrArg (· * B k j) (hA i k hki)).trans (zero_mul (B k j)))
        (fun hik => (congrArg (A i k * ·) (hB k j (lt_of_lt_of_le hij hik))).trans (mul_zero _))
  one_mem' _ _ hij := Matrix.one_apply_ne (ne_of_gt hij)
  add_mem' hA hB i j hij := (congrArg₂ (· + ·) (hA i j hij) (hB i j hij)).trans (add_zero 0)
  zero_mem' _ _ _ := rfl
  algebraMap_mem' c _ _ hij := Matrix.diagonal_apply_ne (fun _ => c) (ne_of_gt hij)

/-- The homogeneous linear Nakayama algebra `B_{n, l} = A_n / J^l`, where `J` is the Jacobson
radical of `A_n = UpperTriangular K n`. -/
abbrev NakayamaAlgebra (K : Type u) [Field K] (n l : ℕ) : Type u :=
  UpperTriangular K n ⧸ (Ring.jacobson (UpperTriangular K n)) ^ l

/-- The left global dimension of a ring `R` of finite global dimension: the least `g : ℕ` such
that every `R`-module has projective dimension at most `g`. -/
noncomputable def globalDim (R : Type u) [Ring R] : ℕ :=
  sInf {g : ℕ | ∀ M : ModuleCat.{u} R, HasProjectiveDimensionLE M g}

/-- An `R`-module `M` is indecomposable if it is nontrivial and admits no decomposition
`M ≃ₗ[R] P × Q` with both `P` and `Q` nontrivial. -/
def IsIndecomposableModule (R : Type u) [Ring R] (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧
    ∀ (P Q : Type u) [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q],
      Nonempty ((P × Q) ≃ₗ[R] M) → Subsingleton P ∨ Subsingleton Q

/-- A finitely generated `R`-module `M` is basic with `m` summands if it is isomorphic to a
direct sum of `m` pairwise non-isomorphic finitely generated indecomposable `R`-modules. -/
def IsBasicWithSummands (R : Type u) [Ring R] (m : ℕ) (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ S : Fin m → ModuleCat.{u} R,
    (∀ i : Fin m, Module.Finite R (S i) ∧ IsIndecomposableModule R (S i)) ∧
    (∀ i j : Fin m, i ≠ j → IsEmpty ((S i : Type u) ≃ₗ[R] (S j : Type u))) ∧
    Nonempty (((i : Fin m) → (S i : Type u)) ≃ₗ[R] M)

/-- A basic generalised tilting module over `B_{n, l}`: a basic finitely generated module with
`n` pairwise non-isomorphic indecomposable direct summands and `Ext^i(M, M) = 0` for all
`1 <= i <= globalDim B_{n, l}`. -/
def IsGeneralisedTilting (K : Type u) [Field K] (n l : ℕ)
    (M : ModuleCat.{u} (NakayamaAlgebra K n l)) : Prop :=
  IsBasicWithSummands (NakayamaAlgebra K n l) n M ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ globalDim (NakayamaAlgebra K n l) →
      Subsingleton (Abelian.Ext.{u} M M i)

/-- The linear-isomorphism equivalence relation on basic generalised tilting `B_{n, l}`-modules. -/
def tiltingSetoid (K : Type u) [Field K] (n l : ℕ) :
    Setoid {M : ModuleCat.{u} (NakayamaAlgebra K n l) // IsGeneralisedTilting K n l M} where
  r X Y := Nonempty ((X.1 : Type u) ≃ₗ[NakayamaAlgebra K n l] (Y.1 : Type u))
  iseqv :=
    ⟨fun _ => ⟨LinearEquiv.refl _ _⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- The number `b_{n, l}` of isomorphism classes of basic generalised tilting modules over
`B_{n, l} = A_n / J^l`. -/
noncomputable def b (K : Type u) [Field K] (n l : ℕ) : ℕ :=
  Nat.card (Quotient (tiltingSetoid K n l))


/-- For every field `K` and every integer `n >= 3`, the number `b_{n, n - 1}` of isomorphism
classes of basic generalised tilting modules over `B_{n, n - 1} = A_n / J^{n - 1}` equals
`3 * C(2n - 2, n - 2) / (n + 1)` (OEIS `A071724`). -/
theorem main :
    ∀ (K : Type u) [Field K] (n : ℕ), 3 ≤ n →
      b K n (n - 1) = 3 * Nat.choose (2 * n - 2) (n - 2) / (n + 1) := by
  sorry

end OMA.S_mo_280307
