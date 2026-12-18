import Mathlib

/-!
# On a permutation module for GL(n,q)

Source: https://mathoverflow.net/questions/201516/on-a-permutation-module-for-gln-q
Credit: @agi2029

Let G = GL(n, q) be the general linear group of degree n over the q-element finite field F,
and let X be the set of full rank n x r matrices over F where 1 <= r <= n.
G acts on the left of X by matrix multiplication, forming the complex permutation module CX.
Let T : CX -> C[GL(r, q)] be the linear map sending A in X to the submatrix formed by its
first r rows if those rows are linearly independent, and to 0 otherwise.
Claim: ker T contains no non-zero G-invariant subspace of CX.

Conventions:
- The q-element finite field is represented as an arbitrary finite field F (`[Field F] [Fintype F]`).
- Full rank for an n x r matrix A with r <= n is encoded as `Function.Injective A.mulVec`
  (equivalently column rank r).
- The complex permutation module CX is encoded as `FullRankMat F n r -> ℂ`, where left
  multiplication by g in GL(n, F) acts by `(actVec g f) A = f (actMat g⁻¹ A)` so that
  `actVec g (Pi.single A 1) = Pi.single (actMat g A) 1`.
- The linear map T sends `f` to `h ↦ ∑ A, if topRows hr A.1 = h.val then f A else 0`;
  on a basis vector `Pi.single A 1`, this equals `Pi.single h 1` when the top r x r submatrix
  of A is invertible (equals `h.val` for a unique `h : GL(r, F)`), and `0` otherwise.
- Verified in Python across (n, r, q) in {(2,1,2), (2,1,3), (2,1,4), (3,1,2), (3,2,2),
  (3,3,2), (4,1,2), (4,2,2)} via the explicit left inverse kernel c(BA).
-/

namespace OMA.S_mo_201516

/-- Full rank n x r matrices over a finite field F (injective column map). -/
abbrev FullRankMat (F : Type) [Field F] (n r : ℕ) : Type :=
  {A : Matrix (Fin n) (Fin r) F // Function.Injective A.mulVec}

/-- Left multiplication of GL(n, F) on full rank n x r matrices. -/
def actMat {F : Type} [Field F] {n r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (A : FullRankMat F n r) :
    FullRankMat F n r :=
  ⟨(g : Matrix (Fin n) (Fin n) F) * A.1, by
    intro x y h
    apply A.2
    have h1 := congrArg (Matrix.mulVec (↑g⁻¹ : Matrix (Fin n) (Fin n) F)) h
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at h1
    have h2 : (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F) = 1 := by
      simp
    simpa [h2] using h1⟩

/-- Induced left action of GL(n, F) on the complex permutation module CX. -/
def actVec {F : Type} [Field F] {n r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (f : FullRankMat F n r → ℂ) :
    FullRankMat F n r → ℂ :=
  fun A => f (actMat g⁻¹ A)

/-- The top r x r submatrix of an n x r matrix (for r <= n). -/
def topRows {F : Type} {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin r) F) :
    Matrix (Fin r) (Fin r) F :=
  fun i j => A (Fin.castLE hr i) j

/-- The linear map T : CX -> C[GL(r, F)] sending A to its top r x r submatrix if
invertible and to 0 otherwise. -/
noncomputable def mapT {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} (hr : r ≤ n) :
    (FullRankMat F n r → ℂ) →ₗ[ℂ] (Matrix.GeneralLinearGroup (Fin r) F → ℂ) := by
  classical
  exact
    { toFun := fun f h =>
        ∑ A : FullRankMat F n r,
          if topRows hr A.1 = (h : Matrix (Fin r) (Fin r) F) then f A else 0
      map_add' := fun f₁ f₂ => by
        ext h
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        congr 1
        ext A
        split_ifs <;> simp
      map_smul' := fun c f => by
        ext h
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        congr 1
        ext A
        split_ifs <;> simp }

/-- ker T contains no non-zero GL(n, F)-invariant subspace of CX. -/
theorem main : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (_hr1 : 1 ≤ r) (hrn : r ≤ n) (W : Submodule ℂ (FullRankMat F n r → ℂ)),
    (∀ g : Matrix.GeneralLinearGroup (Fin n) F, ∀ f ∈ W, actVec g f ∈ W) →
    W ≤ LinearMap.ker (mapT hrn) →
    W = ⊥ := by
  sorry

end OMA.S_mo_201516
