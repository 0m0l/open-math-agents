import Mathlib

universe u

/-!
# Is the classification of supercuspidal representations a wild problem?

Source: https://mathoverflow.net/questions/20990
Credit: @TeranUpchurch

The source asks: let `F` be a non-Archimedean local field; is the
classification of supercuspidal representations of `GL_n(F)` a wild
classification problem, in the sense of the linked discussion (Drozd):
a problem is wild when it contains, in the sense of matrix problems,
the problem of reducing a pair of matrices over a field to canonical
form by simultaneous conjugation? The page has one answer (Broussous),
and the comments complete the picture:

- Classifying all irreducible smooth complex representations of
  `GL_n(o_F)` is wild, at least for `n` large (compare the literature on
  cuspidal representations over discrete valuation rings, where even
  conjugacy classes in `GL_n(o/o^k)`, `k ≥ 2`, contain the matrix-pair
  problem).
- But Bushnell-Kutzko obtain supercuspidal representations by compact
  induction from compact-open-mod-centre subgroups, and only very
  particular irreducible representations of those subgroups are needed:
  the ones built, in principle entirely effectively, from simple
  characters attached to simple strata. Not all supercuspidals come from
  `F^× GL_n(o_F)`; the others come from stabilizers of uniform
  `o_F`-lattice chains (maximal compact modulo centre subgroups, whose
  conjugacy classes are counted by the divisors of `n`), and there too
  only the effective simple-character representations are needed.

So the classification of supercuspidals is tame in the matrix-problem
sense: its parameters are simple-type data (a field extension generated
by a stratum element, a simple character, and finite cuspidal data),
not arbitrary pairs of matrices. This file formalizes that answer: the
classification is not wild.

Reading choices and limitations, stated openly:

- Local field: `F` is a nontrivially normed ultrametric locally compact
  complete field (the package used for `GL₂(F)` in
  `statements/mo-294451.lean`). For an ultrametric valued field, local
  compactness already forces discreteness of the valuation, finiteness
  of the residue field and completeness, so this is the usual
  non-Archimedean local field.
- Smooth representation: a complex representation of `GL_n(F)` in which
  every vector is fixed by an open neighbourhood of the identity.
  Irreducible: no nontrivial invariant subspaces. Supercuspidal: every
  matrix coefficient `g ↦ φ(ρ g v)`, for a vector `v` and a smooth linear
  functional `φ`, vanishes outside a compact set times the centre (the
  scalar matrices). This is the standard matrix-coefficient definition.
  Isomorphism classes are the quotient of the bundled supercuspidal
  representations by intertwining linear equivalences.
- Wild: following the linked definition, the classification is wild if
  the pairs-of-matrices problem reduces to it in every matrix size `d`.
  A reduction is formalized here as an algebraic reduction of matrix
  problems: a map from pairs of `d × d` complex matrices to
  supercuspidal isomorphism classes that preserves and reflects
  simultaneous conjugacy, and that factors through
  conjugation-invariant polynomial functions of the matrix entries
  (the coordinate functions of an algebraic parametrization pull back to
  invariant polynomials). In particular, pairs agreeing on every
  invariant polynomial cannot be separated by such a reduction, whereas
  simultaneous conjugacy classes of pairs are not separated by invariant
  polynomials (already `(I, I)` and `(I, I + E₀₁)` in size `2`).
- Not encoded: the Bushnell-Kutzko parametrization bijection itself
  (maximal simple types, hereditary orders, simple characters, compact
  induction are absent from Mathlib), the exact-embedding formulation of
  wildness for module categories used in Ekedahl's `sl₂(ℂ)` discussion
  (embedding finite-dimensional representations of the free group on two
  generators into a module category), and Borel-reducibility
  formulations. The assertion formalized is the title question in the
  algebraic matrix-problem reading above.
-/

namespace OMA.S_mo_20990

/-- A smooth irreducible complex representation of `GL_n(F)`, bundled with
its carrier space. Smoothness means every vector is fixed by an open
neighbourhood of the identity; irreducibility means there is no nontrivial
invariant subspace. -/
structure SmoothRep (F : Type u) [NontriviallyNormedField F] (n : ℕ) where
  V : Type u
  [instAdd : AddCommGroup V]
  [instModule : Module ℂ V]
  ρ : Representation ℂ (GL (Fin n) F) V
  smooth : ∀ v : V, ∃ U : Set (GL (Fin n) F), IsOpen U ∧ (1 : GL (Fin n) F) ∈ U ∧
    ∀ g ∈ U, ρ g v = v
  irreducible : ∀ W : Submodule ℂ V,
    (∀ g : GL (Fin n) F, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- The scalar matrix `z • 1` as an element of `GL_n(F)`, for `z ≠ 0`. -/
noncomputable def scalarGL {F : Type u} [Field F] {n : ℕ} (z : Fˣ) : GL (Fin n) F :=
  ⟨(z : F) • (1 : Matrix (Fin n) (Fin n) F), ((z⁻¹ : Fˣ) : F) • (1 : Matrix (Fin n) (Fin n) F),
    by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_smul, Units.mul_inv, one_smul, mul_one],
    by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_smul, Units.inv_mul, one_smul, mul_one]⟩

/-- A representation is supercuspidal when every matrix coefficient
`g ↦ φ(ρ g v)`, for `v` a vector and `φ` a smooth linear functional,
vanishes outside a compact subset of `GL_n(F)` enlarged by the centre
(the scalar matrices). -/
def IsSupercuspidalRep {F : Type u} [NontriviallyNormedField F] {n : ℕ}
    (π : SmoothRep F n) : Prop := by
  letI := π.instAdd
  letI := π.instModule
  exact ∀ (v : π.V) (φ : π.V →ₗ[ℂ] ℂ),
    (∃ U : Set (GL (Fin n) F), IsOpen U ∧ (1 : GL (Fin n) F) ∈ U ∧
      ∀ u ∈ U, ∀ w : π.V, φ (π.ρ u w) = φ w) →
    ∃ K : Set (GL (Fin n) F), IsCompact K ∧ ∀ g : GL (Fin n) F, φ (π.ρ g v) ≠ 0 →
      ∃ k ∈ K, ∃ z : Fˣ, g = k * scalarGL z

/-- Two smooth representations are isomorphic when a linear equivalence
intertwines the actions. -/
def RepIso {F : Type u} [NontriviallyNormedField F] {n : ℕ}
    (π σ : SmoothRep F n) : Prop := by
  letI := π.instAdd
  letI := π.instModule
  letI := σ.instAdd
  letI := σ.instModule
  exact ∃ e : π.V ≃ₗ[ℂ] σ.V, ∀ (g : GL (Fin n) F) (v : π.V), e (π.ρ g v) = σ.ρ g (e v)

/-- Isomorphism of supercuspidal representations, as a setoid. -/
def SuperIsoSetoid (F : Type u) [NontriviallyNormedField F] (n : ℕ) :
    Setoid {π : SmoothRep F n // IsSupercuspidalRep π} where
  r π σ := RepIso π.1 σ.1
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro π
      letI := π.1.instAdd
      letI := π.1.instModule
      exact ⟨LinearEquiv.refl ℂ π.1.V, fun g v => rfl⟩
    · intro π σ h
      letI := π.1.instAdd
      letI := π.1.instModule
      letI := σ.1.instAdd
      letI := σ.1.instModule
      obtain ⟨e, he⟩ := h
      refine ⟨e.symm, fun g w => ?_⟩
      have h1 := he g (e.symm w)
      rw [LinearEquiv.apply_symm_apply] at h1
      rw [← h1, LinearEquiv.symm_apply_apply]
    · intro π σ τ h1 h2
      letI := π.1.instAdd
      letI := π.1.instModule
      letI := σ.1.instAdd
      letI := σ.1.instModule
      letI := τ.1.instAdd
      letI := τ.1.instModule
      obtain ⟨e, he⟩ := h1
      obtain ⟨f, hf⟩ := h2
      exact ⟨e.trans f, fun g v => by
        rw [LinearEquiv.trans_apply, he g v, hf g (e v), LinearEquiv.trans_apply]⟩

/-- Isomorphism classes of supercuspidal representations of `GL_n(F)`. -/
def SuperIso (F : Type u) [NontriviallyNormedField F] (n : ℕ) : Type _ :=
  Quotient (SuperIsoSetoid F n)

/-- A pair of `d × d` complex matrices. -/
abbrev PairMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ

/-- Simultaneous conjugation of a pair of matrices by a unit `S`. -/
noncomputable def conjPair {d : ℕ} (S : (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : PairMat d) :
    PairMat d :=
  ((((S⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ)) * p.1 *
      (S : Matrix (Fin d) (Fin d) ℂ),
    (((S⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ)) * p.2 *
      (S : Matrix (Fin d) (Fin d) ℂ))

/-- Simultaneous conjugacy of pairs of matrices. -/
def PairEquiv {d : ℕ} (p q : PairMat d) : Prop :=
  ∃ S : (Matrix (Fin d) (Fin d) ℂ)ˣ, conjPair S p = q

/-- The matrix entries of a pair, as a function on indices, for use with
`MvPolynomial`. -/
def pairEntries {d : ℕ} (p : PairMat d) : (Fin d × Fin d × Fin 2) → ℂ :=
  fun x => if x.2.2 = 0 then p.1 x.1 x.2.1 else p.2 x.1 x.2.1

/-- A polynomial in the entries of a pair of matrices is
conjugation-invariant when it is unchanged by simultaneous conjugation. -/
def InvariantPoly {d : ℕ} (P : MvPolynomial (Fin d × Fin d × Fin 2) ℂ) : Prop :=
  ∀ (S : (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : PairMat d),
    MvPolynomial.eval (pairEntries (conjPair S p)) P =
      MvPolynomial.eval (pairEntries p) P

/-- An algebraic reduction of the pairs-of-matrices problem, in size `d`, to
the classification of supercuspidal representations of `GL_n(F)`: a map on
iso classes that preserves and reflects simultaneous conjugacy, and that
factors through conjugation-invariant polynomial functions of the matrix
entries, as an algebraic reduction of matrix problems does. -/
def IsAlgebraicReduction {F : Type u} [NontriviallyNormedField F] {n d : ℕ}
    (Φ : PairMat d → SuperIso F n) : Prop :=
  (∀ p q : PairMat d, Φ p = Φ q ↔ PairEquiv p q) ∧
  ∀ (P : MvPolynomial (Fin d × Fin d × Fin 2) ℂ), InvariantPoly P →
    ∀ p q : PairMat d,
      MvPolynomial.eval (pairEntries p) P = MvPolynomial.eval (pairEntries q) P →
      Φ p = Φ q

/-- The classification of supercuspidal representations of `GL_n(F)` is
wild when the pairs-of-matrices problem, in every size, reduces to it
algebraically. -/
def IsWildSupercuspidal (F : Type u) [NontriviallyNormedField F] (n : ℕ) : Prop :=
  ∀ d : ℕ, ∃ Φ : PairMat d → SuperIso F n, IsAlgebraicReduction Φ

/-- The classification of supercuspidal representations of `GL_n(F)` is not
a wild classification problem. -/
theorem main :
    ∀ (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F]
      [LocallyCompactSpace F] [CompleteSpace F] (n : ℕ),
      ¬ IsWildSupercuspidal F n := by
  sorry

end OMA.S_mo_20990
