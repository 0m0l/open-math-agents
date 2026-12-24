import Mathlib

namespace OMA.S_mo_237501

noncomputable section

abbrev Q (R : Type*) [Semiring R] (n : ℕ) :=
  {e : Matrix (Fin n) (Fin n) R // e * e = e}

abbrev MatrixIdempotent (R : Type*) [Semiring R] := Σ n : ℕ, Q R n

def blockSum {R : Type*} [Semiring R] {m n : ℕ} (e : Q R m) (f : Q R n) : Q R (m + n) :=
  let reindex := Matrix.reindexRingEquiv R (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))
  ⟨reindex (Matrix.fromBlocks e.val 0 0 f.val), by
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp [e.property, f.property]⟩

def zeroIdempotent (R : Type*) [Semiring R] (n : ℕ) : Q R n :=
  ⟨0, by simp⟩

def stabilize {R : Type*} [Semiring R] {n : ℕ} (e : Q R n) (k : ℕ) (h : n ≤ k) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.reindex (finCongr (Nat.add_sub_of_le h)) (finCongr (Nat.add_sub_of_le h))
    (blockSum e (zeroIdempotent R (k - n))).val

def StablySimilar {R : Type*} [Semiring R] (e f : MatrixIdempotent R) : Prop :=
  ∃ (k : ℕ) (he : e.1 ≤ k) (hf : f.1 ≤ k)
    (g : (Matrix (Fin k) (Fin k) R)ˣ),
      stabilize e.2 k he * g.val = g.val * stabilize f.2 k hf

def KZeroRelations (R : Type*) [Semiring R] : AddSubgroup (FreeAbelianGroup (MatrixIdempotent R)) :=
  AddSubgroup.closure
    {r | (∃ e f : MatrixIdempotent R, StablySimilar e f ∧
        r = FreeAbelianGroup.of e - FreeAbelianGroup.of f) ∨
      (∃ e f : MatrixIdempotent R,
        r = FreeAbelianGroup.of ⟨e.1 + f.1, blockSum e.2 f.2⟩ -
          (FreeAbelianGroup.of e + FreeAbelianGroup.of f))}

abbrev UnitalKZero (R : Type*) [Semiring R] :=
  FreeAbelianGroup (MatrixIdempotent R) ⧸ KZeroRelations R

def mapQ {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {n : ℕ} (e : Q R n) : Q S n :=
  ⟨φ.mapMatrix e.val, by rw [← map_mul, e.property]⟩

def mapIdempotent {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (e : MatrixIdempotent R) : MatrixIdempotent S :=
  ⟨e.1, mapQ φ e.2⟩

def unitalKZeroMap {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    UnitalKZero R →+ UnitalKZero S := by
  have mapBlockSum {m n : ℕ} (e : Q R m) (f : Q R n) :
      mapQ φ (blockSum e f) = blockSum (mapQ φ e) (mapQ φ f) := by
    apply Subtype.ext
    simp only [mapQ, blockSum, Matrix.coe_reindexRingEquiv, RingHom.mapMatrix_apply,
      Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero, map_zero]
  have mapStablySimilar {e f : MatrixIdempotent R} (h : StablySimilar e f) :
      StablySimilar (mapIdempotent φ e) (mapIdempotent φ f) := by
    rcases h with ⟨k, he, hf, g, h⟩
    have mapStabilize {n : ℕ} (p : Q R n) (hn : n ≤ k) :
        φ.mapMatrix (stabilize p k hn) = stabilize (mapQ φ p) k hn := by
      have hz : mapQ φ (zeroIdempotent R (k - n)) = zeroIdempotent S (k - n) := by
        apply Subtype.ext
        simp [mapQ, zeroIdempotent]
      have hb := congrArg Subtype.val (mapBlockSum p (zeroIdempotent R (k - n)))
      rw [hz] at hb
      simpa only [stabilize, mapQ, Matrix.reindex_apply, RingHom.mapMatrix_apply, Matrix.submatrix_map]
        using congrArg (Matrix.reindex (finCongr (Nat.add_sub_of_le hn))
          (finCongr (Nat.add_sub_of_le hn))) hb
    refine ⟨k, he, hf, Units.map (φ.mapMatrix (m := Fin k)).toMonoidHom g, ?_⟩
    change stabilize (mapQ φ e.2) k he * φ.mapMatrix g.val =
      φ.mapMatrix g.val * stabilize (mapQ φ f.2) k hf
    simpa only [map_mul, mapStabilize] using congrArg (φ.mapMatrix (m := Fin k)) h
  refine QuotientAddGroup.map (KZeroRelations R) (KZeroRelations S)
    (FreeAbelianGroup.map (mapIdempotent φ)) ((AddSubgroup.closure_le _).2 ?_)
  intro r hr
  change _ ∈ KZeroRelations S
  apply AddSubgroup.subset_closure
  rcases hr with ⟨e, f, h, rfl⟩ | ⟨e, f, rfl⟩
  · exact Or.inl ⟨mapIdempotent φ e, mapIdempotent φ f, mapStablySimilar h, by simp⟩
  · refine Or.inr ⟨mapIdempotent φ e, mapIdempotent φ f, ?_⟩
    simp [mapIdempotent, mapBlockSum]

section Unitization

variable {B A : Type*}
  [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

abbrev unitizationMap (i : B →ₙₐ[ℂ] A) : Unitization ℂ B →ₐ[ℂ] Unitization ℂ A :=
  Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ A).comp i)

def SpectralInvariant (i : B →ₙₐ[ℂ] A) : Prop :=
  ∀ b : Unitization ℂ B, IsUnit (unitizationMap i b) → IsUnit b

abbrev scalarKZero (B : Type*) [NonUnitalRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] :=
  unitalKZeroMap (Unitization.fstHom (R := ℂ) (A := B)).toRingHom

abbrev KZero (B : Type*) [NonUnitalRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] :=
  (scalarKZero B).ker

def kZeroMap (i : B →ₙₐ[ℂ] A) : KZero B →+ KZero A where
  toFun x := ⟨unitalKZeroMap (unitizationMap i).toRingHom x.val, by
    have hScalar : (Unitization.fstHom (R := ℂ) (A := A)).toRingHom.comp
        (unitizationMap i).toRingHom = (Unitization.fstHom (R := ℂ) (A := B)).toRingHom := by
      apply RingHom.ext
      intro b
      change (unitizationMap i b).fst = b.fst
      simp [unitizationMap, Unitization.lift_apply, Unitization.algebraMap_eq_inl]
    have hKScalar :
        (scalarKZero A).comp (unitalKZeroMap (unitizationMap i).toRingHom) =
          scalarKZero B := by
      change _ = unitalKZeroMap (Unitization.fstHom (R := ℂ) (A := B)).toRingHom
      rw [← hScalar]
      apply QuotientAddGroup.addMonoidHom_ext
      apply FreeAbelianGroup.lift_ext
      intro e
      rfl
    exact (DFunLike.congr_fun hKScalar x.val).trans x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)

end Unitization

/--
Adam Wegert asked this question at https://mathoverflow.net/questions/237501.
Formalization credit @evnsnclr.

The inclusion of a norm-dense Fréchet pre-C⋆ subalgebra into its ambient C⋆-algebra
induces an isomorphism on K₀.

The first paragraph's complex subalgebra is the image of an injective nonunital
complex algebra homomorphism. The finer topology is expressed by continuity of
that map. The Fréchet topology is locally convex over the underlying reals,
metrizable, and complete for the additive group uniformity. Jointly continuous
ring operations and continuous complex scalar multiplication express the
topological algebra condition. Density refers to the ambient norm topology.
The first paragraph's holomorphic closure condition is expressed as spectral
invariance, using the equivalent formulation for Fréchet subalgebras of Banach
algebras in Schweitzer, Lemma 1.2 (https://arxiv.org/abs/funct-an/9211005).
Both algebras are externally unitized by ℂ, also when they already have units.
In the unital case external unitization adds a separate scalar factor, so
reflecting invertibility there is the same as reflecting it in the original
unital inclusion.

In the question's second numbered paragraph, Q consists of matrix idempotents.
Stable similarity uses exactly the displayed intertwining equation after padding
both matrices with zeros. The empty matrix represents the zero summand. The
free abelian presentation identifies stably similar idempotents and makes block
sum into addition, so it gives the Grothendieck group of their monoid. For an
arbitrary algebra K₀ is the kernel of the scalar map on the unitization, as in
the answer (https://mathoverflow.net/a/239594). For an already unital algebra
this kernel recovers the usual unital K₀ by the splitting of external unitization.
The inclusion in the display acts entrywise on matrices and preserves the scalar
coordinate. Its induced additive map is an isomorphism precisely when it is
bijective.

Not stated here: The reduction to unital algebras, the final deduction from
homotopy equivalences of idempotent spaces, and the implication from homotopy
to stable similarity are proof steps for the central isomorphism claim.

Small-matrix controls over ℂ checked the displayed intertwining equation
between a non-self-adjoint two by two idempotent and a padded one by one
idempotent. Both had rank one, and their block sum had rank two. The empty
matrix acted as a zero summand. In the external unitization of ℂ × ℂ, swapping
the two algebra coordinates took the rank difference (0, 1, 0) to (1, 0, 0)
and preserved the zero scalar component.
-/
theorem main : ∀ {B A : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [UniformSpace B] [IsUniformAddGroup B] [CompleteSpace B] [TopologicalSpace.MetrizableSpace B]
    [LocallyConvexSpace ℝ B] [IsTopologicalRing B] [ContinuousSMul ℂ B]
    (i : B →ₙₐ[ℂ] A) (hi : Function.Injective i) (hc : Continuous i)
    (hd : DenseRange i) (hs : SpectralInvariant i),
    Function.Bijective (kZeroMap i) := by
  sorry

end

end OMA.S_mo_237501
