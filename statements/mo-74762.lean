import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.RepresentationTheory.Irreducible

/-!
# Low dimensional representations of the alternating group
Source: https://mathoverflow.net/questions/74762

For every natural number \(n\), the answer is given by a finite spectral construction.
Use the real space with orthonormal basis \((e_x)_{x\in A_n}\), acted on by left
translation. For each \(a\in A_n\) form the symmetric operator
\(e_x\mapsto e_{xa}+e_{xa^{-1}}\). Starting with the entire space, compress these
operators to the current subspace using orthogonal projection. If every compression
is scalar, record the subspace. Otherwise branch over the nonzero eigenspaces of
the nonscalar compressions. The construction allows at most \(|A_n|\) splits
on each path. Keep the recorded spaces of real dimension strictly less than \(n^2\).
The restrictions of the left action to these spaces give all the desired
representations up to real linear equivalence. Two entries give the same class
exactly when their space of intertwining maps contains a nonzero element, which
can be tested by solving the linear intertwining equations.
-/

noncomputable section

namespace OMA.S_mo_74762

open scoped BigOperators

universe u

abbrev Alt (n : ℕ) := alternatingGroup (Fin n)

abbrev RegularSpace (G : Type*) [Fintype G] := EuclideanSpace ℝ G

def leftShift {G : Type*} [Group G] [Fintype G] (a : G) :
    RegularSpace G ≃ₗᵢ[ℝ] RegularSpace G :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft a)

def regular (G : Type*) [Group G] [Fintype G] :
    Representation ℝ G (RegularSpace G) where
  toFun a := (leftShift a).toLinearEquiv.toLinearMap
  map_one' := by
    ext v x
    change v ((1 : G)⁻¹ * x) = v x
    simp
  map_mul' a b := by
    ext v x
    change v ((a * b)⁻¹ * x) = v (b⁻¹ * (a⁻¹ * x))
    simp [mul_assoc]

def rightShift {G : Type*} [Group G] [Fintype G] (a : G) :
    RegularSpace G ≃ₗᵢ[ℝ] RegularSpace G :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulRight a)

def symmetricShift {G : Type*} [Group G] [Fintype G] (a : G) :
    Module.End ℝ (RegularSpace G) :=
  (rightShift a).toLinearEquiv.toLinearMap + (rightShift a⁻¹).toLinearEquiv.toLinearMap

def compress {G : Type*} [Group G] [Fintype G]
    (W : Submodule ℝ (RegularSpace G)) (a : G) : Module.End ℝ W :=
  W.orthogonalProjectionOnto.toLinearMap ∘ₗ symmetricShift a ∘ₗ W.subtype

def scalarOperator {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Module.End ℝ V) : Prop :=
  ∃ c : ℝ, T = c • LinearMap.id

def finished {G : Type*} [Group G] [Fintype G] (W : Submodule ℝ (RegularSpace G)) : Prop :=
  ∀ a : G, scalarOperator (compress W a)

def eigenblock {G : Type*} [Group G] [Fintype G]
    (W : Submodule ℝ (RegularSpace G)) (a : G) (c : ℝ) :
    Submodule ℝ (RegularSpace G) :=
  (Module.End.eigenspace (compress W a) c).map W.subtype

def spectralLeaves {G : Type*} [Group G] [Fintype G]
    (W : Submodule ℝ (RegularSpace G)) : ℕ → Finset (Submodule ℝ (RegularSpace G))
  | 0 => by
      classical
      exact if finished W then {W} else ∅
  | k + 1 => by
      classical
      exact if finished W then {W} else
        (Finset.univ.filter fun a => ¬ scalarOperator (compress W a)).biUnion fun a =>
          letI := Fintype.ofFinite (Module.End.Eigenvalues (compress W a))
          Finset.univ.biUnion fun c : Module.End.Eigenvalues (compress W a) =>
            spectralLeaves (eigenblock W a c.val) k

def lowDimensionalSpaces (n : ℕ) : Finset (Submodule ℝ (RegularSpace (Alt n))) := by
  classical
  exact (spectralLeaves ⊤ (Fintype.card (Alt n))).filter
    fun W => Module.finrank ℝ W < n ^ 2

theorem main :
    (∀ (n : ℕ) (W : Submodule ℝ (RegularSpace (Alt n))),
      W ∈ lowDimensionalSpaces n → ∃ S : Subrepresentation (regular (Alt n)),
        S.toSubmodule = W ∧ S.toRepresentation.IsIrreducible) ∧
    (∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (ρ : Representation ℝ (Alt n) V),
      (ρ.IsIrreducible ∧ Module.finrank ℝ V < n ^ 2) ↔
        ∃ S : Subrepresentation (regular (Alt n)),
          S.toSubmodule ∈ lowDimensionalSpaces n ∧ Nonempty (S.toRepresentation.Equiv ρ)) ∧
    (∀ (n : ℕ) (S T : Subrepresentation (regular (Alt n))),
      S.toSubmodule ∈ lowDimensionalSpaces n → T.toSubmodule ∈ lowDimensionalSpaces n →
      (Nonempty (S.toRepresentation.Equiv T.toRepresentation) ↔
        ∃ f : S.toRepresentation.IntertwiningMap T.toRepresentation, f ≠ 0)) := by
  sorry

end OMA.S_mo_74762
