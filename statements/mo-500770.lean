import Mathlib

/-!
# Extended Dynkin quivers and their regular modules

Source: https://mathoverflow.net/questions/500770

For an acyclic extended Dynkin quiver over an algebraically closed field, let
`δ` be the minimal positive imaginary root and let `e` be any extending
vertex, so `δ e = 1`. Write `P_e` for its indecomposable projective.
The question asks whether there is a unique preinjective indecomposable `I`,
up to isomorphism, with `dim P_e + dim I = δ`, and whether taking the middle
term gives a bijection from `ℙ Ext¹(I, P_e)` to Crawley-Boevey's `Ω`.
Here `Ω` consists of the isomorphism classes of indecomposables of dimension
`δ` whose regular top is nonzero at `e`. This is the same set used in the
cokernel parametrization by `ℙ Hom(P_e, L)` in §9, Theorem 1 of
https://www.math.uni-bielefeld.de/~wcrawley/quivlecs.pdf.

A topological ordering labels the vertices by `Fin n`. The connected
underlying multigraph is of extended Dynkin type precisely when its
symmetric Cartan matrix has a strictly positive null vector. The extending
vertex condition makes that vector primitive. We use the positive-defect
characterization of preinjective indecomposables from §7, Lemma 2.
-/

namespace OMA.S_mo_500770

open scoped BigOperators

abbrev Arrows (n : ℕ) := Fin n → Fin n → ℕ

def toQuiver {n : ℕ} (Q : Arrows n) : Quiver (Fin n) where
  Hom i j := Fin (Q i j)

/-- The arrow multiplicities respect the chosen topological ordering. -/
def Acyclic {n : ℕ} (Q : Arrows n) : Prop :=
  ∀ i j, 0 < Q i j → i < j

def IsAffineRoot {n : ℕ} (Q : Arrows n) (δ : Fin n → ℕ) : Prop :=
  (∀ i, 0 < δ i) ∧
  (∀ i, 2 * δ i = ∑ j, (Q i j + Q j i) * δ j) ∧
  (∀ i j, Relation.EqvGen (fun i j => 0 < Q i j + Q j i) i j)

structure Rep (K : Type) [Field K] {n : ℕ} (Q : Arrows n) where
  space : Fin n → Type
  [addGroup : ∀ i, AddCommGroup (space i)]
  [module : ∀ i, Module K (space i)]
  action : ∀ {i j}, Fin (Q i j) → (space i →ₗ[K] space j)

variable {K : Type} [Field K] {n : ℕ} {Q : Arrows n}

instance (X : Rep K Q) (i : Fin n) : AddCommGroup (X.space i) := X.addGroup i

instance (X : Rep K Q) (i : Fin n) : Module K (X.space i) := X.module i

def FiniteRep (X : Rep K Q) : Prop := ∀ i, FiniteDimensional K (X.space i)

noncomputable def dim (X : Rep K Q) (i : Fin n) : ℕ :=
  Module.finrank K (X.space i)

/-- The projective at `e` has the paths from `e` as its vertexwise bases. -/
noncomputable def projective (K : Type) [Field K] {n : ℕ} (Q : Arrows n)
    (e : Fin n) : Rep K Q :=
  letI := toQuiver Q
  { space := fun i => Quiver.Path e i →₀ K
    action := fun a => Finsupp.lmapDomain K K (fun p => p.cons a) }

structure Hom (X Y : Rep K Q) where
  component : ∀ i, X.space i →ₗ[K] Y.space i
  commutes : ∀ i j (a : Fin (Q i j)),
    (component j).comp (X.action a) = (Y.action a).comp (component i)

structure Iso (X Y : Rep K Q) where
  component : ∀ i, X.space i ≃ₗ[K] Y.space i
  commutes : ∀ i j (a : Fin (Q i j)),
    (component j).toLinearMap.comp (X.action a) =
      (Y.action a).comp (component i).toLinearMap

def Indecomposable (X : Rep K Q) : Prop :=
  (∃ i, 0 < dim X i) ∧
  ∀ f : Hom X X, (∀ i, (f.component i).comp (f.component i) = f.component i) →
    (∀ i, f.component i = 0) ∨ (∀ i, f.component i = LinearMap.id)

def defect (Q : Arrows n) (δ d : Fin n → ℕ) : ℤ :=
  (∑ i, (δ i : ℤ) * d i) - ∑ i, ∑ j, (Q i j : ℤ) * δ i * d j

structure Subrep (X : Rep K Q) where
  subspace : ∀ i, Submodule K (X.space i)
  closed : ∀ i j (a : Fin (Q i j)) (x : X.space i),
    x ∈ subspace i → X.action a x ∈ subspace j

/-- In a regular indecomposable, defect-zero subrepresentations are regular.
For dimension `δ`, the regular top is nonzero at `e` exactly when all
proper regular subrepresentations have zero space there. -/
def InOmega (δ : Fin n → ℕ) (e : Fin n) (X : Rep K Q) : Prop :=
  FiniteRep X ∧ Indecomposable X ∧ dim X = δ ∧
    ∀ U : Subrep X, (∃ i, U.subspace i ≠ ⊤) →
      defect Q δ (fun i => Module.finrank K (U.subspace i)) = 0 →
      Module.finrank K (U.subspace e) = 0

/-- Nonzero Yoneda extension classes are represented by nonsplit short
exact sequences. Exactness for quiver representations is vertexwise. -/
structure NonsplitExtension (P I : Rep K Q) where
  middle : Rep K Q
  inclusion : Hom P middle
  projection : Hom middle I
  injective : ∀ i, Function.Injective (inclusion.component i)
  surjective : ∀ i, Function.Surjective (projection.component i)
  exactness : ∀ i, LinearMap.range (inclusion.component i) =
    LinearMap.ker (projection.component i)
  nonsplit : ¬ ∃ s : Hom I middle,
    ∀ i, (projection.component i).comp (s.component i) = LinearMap.id

/-- Two sequences represent the same projective extension class when
they are isomorphic with the identity at `I` and a nonzero scalar at `P`. -/
def SameExtensionLine {P I : Rep K Q} (E F : NonsplitExtension P I) : Prop :=
  ∃ a : Kˣ, ∃ f : Iso E.middle F.middle,
    (∀ i, (f.component i).toLinearMap.comp (E.inclusion.component i) =
      (a : K) • F.inclusion.component i) ∧
    ∀ i, (F.projection.component i).comp (f.component i).toLinearMap =
      E.projection.component i

/-- The middle-term assignment is a bijection modulo the two stated
equivalence relations. -/
def ExtensionParametrization (δ : Fin n → ℕ) (e : Fin n) (P I : Rep K Q) : Prop :=
  (∀ E : NonsplitExtension P I, InOmega δ e E.middle) ∧
  (∀ X : Rep K Q, InOmega δ e X →
    ∃ E : NonsplitExtension P I, Nonempty (Iso E.middle X)) ∧
  ∀ E F : NonsplitExtension P I,
    Nonempty (Iso E.middle F.middle) ↔ SameExtensionLine E F

def IsComplement (δ : Fin n → ℕ) (P I : Rep K Q) : Prop :=
  FiniteRep I ∧ Indecomposable I ∧ 0 < defect Q δ (dim I) ∧
  ∀ i, dim P i + dim I i = δ i

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (Q : Arrows n)
      (δ : Fin n → ℕ) (e : Fin n),
      Acyclic Q → IsAffineRoot Q δ → δ e = 1 →
      let P := projective K Q e
      ∃ I : Rep K Q, IsComplement δ P I ∧
        (∀ J : Rep K Q, IsComplement δ P J → Nonempty (Iso J I)) ∧
        ExtensionParametrization δ e P I := by
  sorry

end OMA.S_mo_500770
