import Mathlib

/-!
# Ample completions of COMs

Source: https://arxiv.org/abs/2007.12527
Credit: Sudharsan Rajendiran

arXiv:2007.12527 (Ample completions of OMs and CUOMs) shows that oriented matroids and complexes of
uniform oriented matroids can be completed to ample partial cubes of the same VC-dimension, and
conjectures: every COM (complex of oriented matroids) can be completed to an ample partial cube
without increasing the VC-dimension.

Conventions. The ground set is Fin n. A COM is a nonempty set L of sign vectors Fin n → SignType
satisfying face symmetry (FS): X ∘ (-Y) ∈ L for X, Y ∈ L, and strong elimination (SE): for X, Y ∈ L
and e ∈ Sep(X, Y) there is Z ∈ L with Z e = 0 and Z f = (X ∘ Y) f for all f ∉ Sep(X, Y). Here
(X ∘ Y) e = X e if X e ≠ 0 and Y e otherwise, and Sep(X, Y) = {e | X e ≠ 0, Y e = -X e}.
The topes of L (its sign vectors without zero entries) are identified with subsets of Fin n
(the set of + coordinates); they form the partial cube of L, and the VC-dimension of L is the
VC-dimension (Mathlib Finset.vcDim) of this family. A family A of subsets of Fin n is ample if every
set it shatters is strongly shattered, i.e. A contains a full cube {Y ∪ Z | Z ⊆ X} with Y disjoint
from X. A completion is an ample family on the same ground set containing all topes; since A contains
the topes, not increasing the VC-dimension means vcDim A ≤ vcDim (topes L).
-/

namespace OMA.S_arxiv_2007_12527

/-- Composition of sign vectors. -/
def comp {n : ℕ} (X Y : Fin n → SignType) : Fin n → SignType :=
  fun e => if X e ≠ 0 then X e else Y e

/-- e separates X and Y. -/
def Sep {n : ℕ} (X Y : Fin n → SignType) (e : Fin n) : Prop :=
  X e ≠ 0 ∧ Y e = -X e

/-- L is a COM: nonempty, face symmetry and strong elimination. -/
def IsCOM {n : ℕ} (L : Set (Fin n → SignType)) : Prop :=
  L.Nonempty ∧
  (∀ X ∈ L, ∀ Y ∈ L, comp X (-Y) ∈ L) ∧
  (∀ X ∈ L, ∀ Y ∈ L, ∀ e : Fin n, Sep X Y e →
    ∃ Z ∈ L, Z e = 0 ∧ ∀ f : Fin n, ¬ Sep X Y f → Z f = comp X Y f)

open Classical in
/-- The topes of L, as subsets of Fin n (the + coordinates of the sign vectors without zeros). -/
noncomputable def topes {n : ℕ} (L : Set (Fin n → SignType)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun s : Finset (Fin n) => (fun e => if e ∈ s then (1 : SignType) else -1) ∈ L)

/-- X is strongly shattered by A: A contains a cube whose free coordinates are X. -/
def StronglyShatters {n : ℕ} (A : Finset (Finset (Fin n))) (X : Finset (Fin n)) : Prop :=
  ∃ Y : Finset (Fin n), Disjoint X Y ∧ ∀ Z ⊆ X, Z ∪ Y ∈ A

/-- A is ample: every shattered set is strongly shattered. -/
def IsAmple {n : ℕ} (A : Finset (Finset (Fin n))) : Prop :=
  ∀ X : Finset (Fin n), A.Shatters X → StronglyShatters A X

/-- Conjecture: every COM has an ample completion of the same VC-dimension. -/
theorem main : ∀ (n : ℕ) (L : Set (Fin n → SignType)), IsCOM L →
    ∃ A : Finset (Finset (Fin n)), IsAmple A ∧ topes L ⊆ A ∧ A.vcDim ≤ (topes L).vcDim := by
  sorry

end OMA.S_arxiv_2007_12527
