import Mathlib

/-!
Source: https://mathoverflow.net/questions/183064

Given a semisimple Lie group already realized as a matrix group, can one choose
an embedding in a real or complex special linear group so that its Bruhat cells
are exactly the nonempty intersections with the matrix Bruhat cells?

We use the real Bruhat decomposition, with double cosets of a minimal
parabolic. In particular, we do not replace the real group by its
complexification. A connected complex linear group can also be viewed as a real
linear group. We use the connected linear semisimple Lie group convention under
which the group has a closed transpose-stable real matrix realization. The
quantifier ranges over such realizations. Here (L) is the matrix Lie algebra,
specified by the usual matrix exponential test. Semisimplicity is zero
solvable radical.

In a transpose-stable realization the symmetric part of (L) is the
noncompact space of the Cartan decomposition. A regular element of that space
has minimum centralizer dimension among its elements. Its one-parameter
subgroup defines a minimal parabolic by the conjugation limit. The sign in the
limit chooses one of two opposite minimal parabolics. We test the claim for
each choice, which is equivalent to testing it for one since the minimal
parabolics are conjugate. The double-coset relation compares all pairs of
points and therefore expresses equality of the two cell partitions.
-/

namespace OMA.S_mo_183064

open Filter Matrix NormedSpace

abbrev SL (n : ℕ) (F : Type) [CommRing F] := SpecialLinearGroup (Fin n) F
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

scoped instance (priority := 100) (n : ℕ) : LieRing (Mat n) := LieRing.ofAssociativeRing

def IsMatrixLieAlgebra {n : ℕ} (G : Subgroup (SL n ℝ))
    (L : LieSubalgebra ℝ (Mat n)) : Prop :=
  ∀ X : Mat n, X ∈ L ↔ ∀ t : ℝ, ∃ g : G, ((g : SL n ℝ) : Mat n) = exp (t • X)

noncomputable def CentralizerDim {n : ℕ} {L : LieSubalgebra ℝ (Mat n)} (X : L) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (LieAlgebra.ad ℝ L X))

def IsRegularSymmetric {n : ℕ} {L : LieSubalgebra ℝ (Mat n)} (X : L) : Prop :=
  (X : Mat n)ᵀ = X ∧
    ∀ Y : L, (Y : Mat n)ᵀ = Y → CentralizerDim X ≤ CentralizerDim Y

def MinimalParabolic {n : ℕ} (G : Subgroup (SL n ℝ)) (X : Mat n) : Set G :=
  {g | ∃ h : G, Tendsto (fun t : ℝ =>
      exp (t • X) * ((g : SL n ℝ) : Mat n) * exp (-(t • X)))
      atTop (nhds (((h : SL n ℝ) : Mat n)))}

def DoubleCosetRel {G : Type} [Group G] (P : Set G) (g h : G) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, h = a * g * b

def UpperTriangular (n : ℕ) (F : Type) [Field F] : Set (SL n F) :=
  {g | (g : Matrix (Fin n) (Fin n) F).IsUpperTriangular}

def Compatible {G : Type} [Group G] [TopologicalSpace G]
    (P : Set G) (n : ℕ) (F : Type) [Field F] [TopologicalSpace F] : Prop :=
  ∃ f : G →* SL n F, Topology.IsEmbedding f ∧
    ∀ g h : G, DoubleCosetRel P g h ↔ DoubleCosetRel (UpperTriangular n F) (f g) (f h)

theorem main :
    ∀ (n : ℕ) (G : Subgroup (SL (n + 1) ℝ)) (L : LieSubalgebra ℝ (Mat (n + 1))),
      IsClosed (G : Set (SL (n + 1) ℝ)) → ConnectedSpace G →
      (∀ g : G, ∃ h : G, ((h : SL (n + 1) ℝ) : Mat (n + 1)) =
        (((g : SL (n + 1) ℝ) : Mat (n + 1)))ᵀ) →
      IsMatrixLieAlgebra G L → LieAlgebra.HasTrivialRadical ℝ L →
      ∀ X : L, IsRegularSymmetric X →
        ∃ m : ℕ, Compatible (MinimalParabolic G X) (m + 1) ℝ ∨
          Compatible (MinimalParabolic G X) (m + 1) ℂ := by
  sorry

end OMA.S_mo_183064
