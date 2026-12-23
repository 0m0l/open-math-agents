import Mathlib

namespace OMA.S_mo_321346

universe u

variable {n : ℕ} {F Ω : Type u} [Field F] [Field Ω]

abbrev InvertibleMatrix (n : ℕ) (Ω : Type u) [Field Ω] :=
  Matrix.GeneralLinearGroup (Fin n) Ω

/-- Common zero locus inside the open variety of invertible matrices. -/
def zeroLocus (f : F →+* Ω) (I : Set (MvPolynomial (Fin n × Fin n) F)) :
    Set (InvertibleMatrix n Ω) :=
  {g | ∀ p ∈ I, MvPolynomial.eval₂ f
    (fun ij => (g.val : Matrix (Fin n) (Fin n) Ω) ij.1 ij.2) p = 0}

def DefinedOver (f : F →+* Ω) (H : Subgroup (InvertibleMatrix n Ω)) : Prop :=
  ∃ I : Set (MvPolynomial (Fin n × Fin n) F), (H : Set (InvertibleMatrix n Ω)) = zeroLocus f I

/-- Irreducibility of the geometric points in the relative Zariski topology. -/
def GeometricallyIrreducible (H : Subgroup (InvertibleMatrix n Ω)) : Prop :=
  ∀ I J : Set (MvPolynomial (Fin n × Fin n) Ω),
    (H : Set (InvertibleMatrix n Ω)) ⊆ zeroLocus (RingHom.id Ω) I ∪ zeroLocus (RingHom.id Ω) J →
    (H : Set (InvertibleMatrix n Ω)) ⊆ zeroLocus (RingHom.id Ω) I ∨
      (H : Set (InvertibleMatrix n Ω)) ⊆ zeroLocus (RingHom.id Ω) J

def Semisimple (G : Subgroup (InvertibleMatrix n Ω)) : Prop :=
  GeometricallyIrreducible G ∧
    ∀ H : Subgroup (InvertibleMatrix n Ω), H ≤ G → DefinedOver (RingHom.id Ω) H →
      GeometricallyIrreducible H → Group.IsSolvable H →
      (∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) → H = ⊥

def MaximalSubgroupWith (P : Subgroup (InvertibleMatrix n Ω) → Prop)
    (G H : Subgroup (InvertibleMatrix n Ω)) : Prop :=
  H ≤ G ∧ P H ∧ ∀ U : Subgroup (InvertibleMatrix n Ω), H ≤ U → U ≤ G → P U → U ≤ H

def QuasiSplit (f : F →+* Ω) (G : Subgroup (InvertibleMatrix n Ω)) : Prop :=
  ∃ B : Subgroup (InvertibleMatrix n Ω), DefinedOver f B ∧
    MaximalSubgroupWith
      (fun H => DefinedOver (RingHom.id Ω) H ∧ GeometricallyIrreducible H ∧
        Group.IsSolvable H) G B

/-- A connected closed subgroup of a split diagonal group is a split torus.
    Conversely, a representation of a split torus admits a weight basis over the base field. -/
def SplitTorus (f : F →+* Ω) (H : Subgroup (InvertibleMatrix n Ω)) : Prop :=
  DefinedOver f H ∧ GeometricallyIrreducible H ∧
    ∃ c : InvertibleMatrix n F, ∀ h ∈ H, ∀ i j : Fin n, i ≠ j →
      ((Matrix.GeneralLinearGroup.map f c * h *
        (Matrix.GeneralLinearGroup.map f c)⁻¹).val : Matrix (Fin n) (Fin n) Ω) i j = 0

def Split (f : F →+* Ω) (G : Subgroup (InvertibleMatrix n Ω)) : Prop :=
  ∃ T : Subgroup (InvertibleMatrix n Ω), SplitTorus f T ∧
    MaximalSubgroupWith (SplitTorus (RingHom.id Ω)) G T

/--
MathOverflow 321346, asked by Not a grad student.
https://mathoverflow.net/questions/321346

For a quasisplit, nonsplit semisimple group over a number field, does every
maximal split torus remain maximal split over every nonarchimedean completion?

The opening sentence uses a Mathlib number field. For the sentence specifying
the group, use any faithful matrix realization and its geometric points in an
algebraic closure of the completion. In characteristic zero, geometric
connectedness of an algebraic group is equivalent to irreducibility. Semisimple
means connected with trivial connected solvable radical. Quasisplit means a
Borel subgroup is defined over the number field. Nonsplit means that no
geometric maximal torus is split over the number field.

The sentence specifying S uses maximality by inclusion among split subtori.
A split torus is represented as a closed geometrically connected subgroup
diagonalizable by a basis change over the field in question. The completion
in the question is the adic completion at any finite place. Equations over
the number field describe the same geometric points after scalar extension,
so the same S represents the base-changed torus in the conclusion. The
sentence identifying its centralizer T describes an auxiliary torus.

As a control, for restriction of scalars of SL₂ from ℚ(i), the swap of the two
diagonal factors gives global split rank 1. The roots 2 and 3 of X² + 1
modulo 5 are simple, giving two factors over ℚ₅ and split rank 2. Modulo 3
there are no roots and the split rank stays 1 over ℚ₃. The residues and
nonzero derivatives at the two roots were checked by enumeration.
-/
theorem main : ∀ (k : Type u) [Field k] [NumberField k]
    (v : NumberField.FinitePlace k) (n : ℕ),
    let prime := NumberField.FinitePlace.maximalIdeal v
    let localField := IsDedekindDomain.HeightOneSpectrum.adicCompletion k prime
    let Ω := AlgebraicClosure localField
    let localEmbedding := algebraMap localField Ω
    let globalEmbedding := localEmbedding.comp (NumberField.FinitePlace.embedding prime)
    ∀ G S : Subgroup (InvertibleMatrix n Ω),
      DefinedOver globalEmbedding G →
      Semisimple G →
      QuasiSplit globalEmbedding G →
      ¬ Split globalEmbedding G →
      MaximalSubgroupWith (SplitTorus globalEmbedding) G S →
      MaximalSubgroupWith (SplitTorus localEmbedding) G S := by
  sorry

end OMA.S_mo_321346
