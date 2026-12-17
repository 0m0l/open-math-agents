import Mathlib

/-!
# Explicit spherical functions on finite Grassmannians

Source: https://mathoverflow.net/questions/511548

Let `F` be a finite field with `q` elements and let `G = GL_n(F)` act naturally
on the Grassmannian `Gr_{k,n}(F) = G / P` of `k`-dimensional subspaces of `F^n`,
where `P` is the parabolic stabilizer of a base subspace `W₀ ∈ Gr_{k,n}(F)`.

The natural representation of `G` on the space `Gr_{k,n}(F) → ℂ` is
multiplicity-free, decomposing into `min k (n - k) + 1` pairwise non-isomorphic
irreducible subrepresentations `W_sub j` (`0 ≤ j ≤ min k (n - k)`). In each
irreducible subspace `W_sub j`, the subspace of `P`-invariant functions is
one-dimensional, spanned by the explicit spherical function
`sphericalFun F n k W₀ j` (normalized so that `sphericalFun F n k W₀ j W₀ = 1`).
-/

namespace OMA.S_mo_511548

universe u

/-- The Grassmannian `Gr_{k,n}(F)` of `k`-dimensional `F`-subspaces of `F^n`. -/
abbrev Gr (F : Type*) [Field F] (n k : ℕ) :=
  { W : Submodule F (Fin n → F) // Module.finrank F W = k }

/-- Natural left action of `GL_n(F)` on `Gr_{k,n}(F)` via `W ↦ g • W`. -/
noncomputable def grAct {F : Type*} [Field F] {n k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (W : Gr F n k) : Gr F n k :=
  ⟨W.1.map (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)), by
    have heq :
        (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F) :
            (Fin n → F) →ₗ[F] (Fin n → F)) =
          ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv :
            (Fin n → F) →ₗ[F] (Fin n → F)) := rfl
    rw [heq, LinearEquiv.finrank_map_eq]
    exact W.2⟩

/-- The parabolic subgroup `P ≤ GL_n(F)` stabilizing a base subspace `W₀ ∈ Gr_{k,n}(F)`. -/
def stabilizerSubgroup {F : Type*} [Field F] {n k : ℕ} (W₀ : Gr F n k) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) where
  carrier := { g | grAct g W₀ = W₀ }
  mul_mem' {a b} ha hb := by
    have hmul : grAct (a * b) W₀ = grAct a (grAct b W₀) := by
      ext x
      simp only [grAct, Matrix.GeneralLinearGroup.coe_mul, Submodule.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨Matrix.mulVecLin (↑b : Matrix (Fin n) (Fin n) F) y, ⟨y, hy, rfl⟩, ?_⟩
        simp [Matrix.mulVec_mulVec]
      · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y, hy, ?_⟩
        simp [Matrix.mulVec_mulVec]
    change grAct (a * b) W₀ = W₀
    rw [hmul, hb, ha]
  one_mem' := by
    ext x
    simp [grAct]
  inv_mem' {a} ha := by
    have hone : grAct (1 : Matrix.GeneralLinearGroup (Fin n) F) W₀ = W₀ := by
      ext x
      simp [grAct]
    have hmul : ∀ g h : Matrix.GeneralLinearGroup (Fin n) F,
        grAct (g * h) W₀ = grAct g (grAct h W₀) := by
      intro g h
      ext x
      simp only [grAct, Matrix.GeneralLinearGroup.coe_mul, Submodule.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨Matrix.mulVecLin (↑h : Matrix (Fin n) (Fin n) F) y, ⟨y, hy, rfl⟩, ?_⟩
        simp [Matrix.mulVec_mulVec]
      · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y, hy, ?_⟩
        simp [Matrix.mulVec_mulVec]
    change grAct a⁻¹ W₀ = W₀
    conv_lhs => rw [← ha]
    rw [← hmul, inv_mul_cancel, hone]

/-- The natural representation of `GL_n(F)` on `ℂ`-valued functions on `Gr_{k,n}(F)`,
given by `(grassmannRep F n k g f) W = f (grAct g⁻¹ W)`. -/
noncomputable def grassmannRep (F : Type*) [Field F] (n k : ℕ) :
    Representation ℂ (Matrix.GeneralLinearGroup (Fin n) F) (Gr F n k → ℂ) where
  toFun g :=
    { toFun := fun f W => f (grAct g⁻¹ W)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f W
    have hone : grAct (1 : Matrix.GeneralLinearGroup (Fin n) F) W = W := by
      ext x
      simp [grAct]
    simp [inv_one, hone]
  map_mul' a b := by
    ext f W
    have hmul : ∀ g h : Matrix.GeneralLinearGroup (Fin n) F,
        grAct (g * h) W = grAct g (grAct h W) := by
      intro g h
      ext x
      simp only [grAct, Matrix.GeneralLinearGroup.coe_mul, Submodule.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨Matrix.mulVecLin (↑h : Matrix (Fin n) (Fin n) F) y, ⟨y, hy, rfl⟩, ?_⟩
        simp [Matrix.mulVec_mulVec]
      · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y, hy, ?_⟩
        simp [Matrix.mulVec_mulVec]
    simp [mul_inv_rev, hmul]

/-- The `q`-binomial coefficient `[a ; b]_q` evaluated in `ℂ`. -/
noncomputable def qBinom (q a b : ℕ) : ℂ :=
  (∏ s ∈ Finset.range b, ((q : ℂ) ^ a - (q : ℂ) ^ s)) /
    (∏ s ∈ Finset.range b, ((q : ℂ) ^ b - (q : ℂ) ^ s))

/-- The Hahn-type coefficient `c_{j,r}` appearing in the `j`-th spherical function
on `Gr_{k,n}(F_q)`. -/
noncomputable def cCoeff (q n k₀ j r : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * (q : ℂ) ^ (r * k₀) / (q : ℂ) ^ (r * (r - 1) / 2) *
    qBinom q (n - k₀ - j + r) r / qBinom q k₀ r

/-- The explicit `j`-th `P`-invariant spherical function on `Gr_{k,n}(F_q)` relative
to the base subspace `W₀` (where `P = stabilizerSubgroup W₀`), normalized so that its
value at `W₀` is `1`. -/
noncomputable def sphericalFun (F : Type*) [Field F] [Fintype F]
    (n k : ℕ) (W₀ : Gr F n k) (j : ℕ) (W : Gr F n k) : ℂ :=
  let q := Fintype.card F
  let k₀ := min k (n - k)
  let t := k - Module.finrank F ↥(W.1 ⊓ W₀.1)
  let i₀ := k₀ - t
  (∑ r ∈ Finset.range (j + 1),
    if r ≤ i₀ then
      cCoeff q n k₀ j r * (q : ℂ) ^ ((j - r) * (i₀ - r)) *
        qBinom q i₀ r * qBinom q t (j - r)
    else 0) /
    (qBinom q k₀ j * cCoeff q n k₀ j j)

theorem main :
    ∀ {F : Type u} [Field F] [Fintype F] (n k : ℕ) (_hk : k ≤ n) (W₀ : Gr F n k),
      ∃ W_sub : Fin (min k (n - k) + 1) → Subrepresentation (grassmannRep F n k),
        (∀ j, (W_sub j).toRepresentation.IsIrreducible) ∧
        iSupIndep (fun j => (W_sub j).toSubmodule) ∧
        (⨆ j, (W_sub j).toSubmodule) = ⊤ ∧
        (∀ i j, i ≠ j → IsEmpty ((W_sub i).toRepresentation.Equiv (W_sub j).toRepresentation)) ∧
        (∀ j : Fin (min k (n - k) + 1), sphericalFun F n k W₀ j.1 ∈ W_sub j) ∧
        (∀ j : Fin (min k (n - k) + 1), sphericalFun F n k W₀ j.1 W₀ = 1) ∧
        (∀ j : Fin (min k (n - k) + 1), ∀ g ∈ stabilizerSubgroup W₀,
          grassmannRep F n k g (sphericalFun F n k W₀ j.1) = sphericalFun F n k W₀ j.1) ∧
        (∀ j : Fin (min k (n - k) + 1), ∀ f ∈ W_sub j,
          (∀ g ∈ stabilizerSubgroup W₀, grassmannRep F n k g f = f) →
          f = f W₀ • sphericalFun F n k W₀ j.1) := by
  sorry

end OMA.S_mo_511548
