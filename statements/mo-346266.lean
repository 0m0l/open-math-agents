import Mathlib

/-!
# Injective morphisms between preprojective representations

Source: https://mathoverflow.net/questions/346266

Let Q be an acyclic quiver. For every preprojective representation P of Q and every
integer r ≥ 0, does there exist an integer s ≥ r and a preprojective representation P'
with an injective morphism P → τ⁻ˢ P', where τ and τ⁻ are the Auslander–Reiten translates?

We use finite acyclic quivers and finite-dimensional representations over a field.
The arrow multiplicity from i to j is q i j, and its arrows are indexed by Fin (q i j).
We include every finite acyclic quiver, including those of finite representation type,
as in the question's stated hypothesis. We use the total translates, which send
projectives to zero for τ and injectives to zero for τ⁻.

For the translate relations we use the dual Ext¹ characterization for hereditary
quiver representations. The two natural identifications are
Hom(Z, τ X) ≃ D Ext¹(X, Z) and Hom(τ⁻ X, Z) ≃ D Ext¹(Z, X).
A universal functional encodes each identification by evaluation on the pullback
or pushforward of an extension. In vertex coordinates, Ext¹ is the cokernel of
the usual differential from vertex maps to arrow maps.

References for these characterizations:
https://www-fourier.univ-grenoble-alpes.fr/~mbrion/notes_quivers_rev.pdf
https://www-fourier.ujf-grenoble.fr/sites/ifmaquette.ujf-grenoble.fr/files/schiffmann2_rev.pdf
-/

namespace OMA.S_mo_346266

/-- The arrow multiplicities of a finite quiver. -/
abbrev QuiverData (n : ℕ) := Fin n → Fin n → ℕ

def Acyclic {n : ℕ} (q : QuiverData n) : Prop :=
  ∀ i, ¬ Relation.TransGen (fun i j => 0 < q i j) i i

/-- A finite-dimensional representation in a choice of vertex bases. -/
structure Rep (K : Type) [Field K] {n : ℕ} (q : QuiverData n) where
  dim : Fin n → ℕ
  arrow : ∀ {i j : Fin n}, Fin (q i j) → (Fin (dim i) → K) →ₗ[K] (Fin (dim j) → K)

variable {K : Type} [Field K] {n : ℕ} {q : QuiverData n}

/-- The coordinate space at a vertex. -/
abbrev Rep.space (X : Rep K q) (i : Fin n) := Fin (X.dim i) → K

/-- A family of linear maps at the vertices that commutes with the arrow maps. -/
structure Hom (X Y : Rep K q) where
  vertex : ∀ i, X.space i →ₗ[K] Y.space i
  comm : ∀ {i j : Fin n} (a : Fin (q i j)),
    (Y.arrow a).comp (vertex i) = (vertex j).comp (X.arrow a)

abbrev ArrowMaps (X Y : Rep K q) :=
  ∀ (i j : Fin n), Fin (q i j) → (X.space i →ₗ[K] Y.space j)

/-- The differential whose cokernel is Ext¹(X,Y). -/
def boundary (X Y : Rep K q) (h : ∀ i, X.space i →ₗ[K] Y.space i) :
    ArrowMaps X Y :=
  fun i j a => (Y.arrow a).comp (h i) - (h j).comp (X.arrow a)

/-- A functional on Ext¹(X,Y), specified on arrow maps and vanishing on boundaries. -/
def ExtFunctional (X Y : Rep K q) :=
  {ℓ : ArrowMaps X Y →ₗ[K] K // ∀ h, ℓ (boundary X Y h) = 0}

/-- Y represents the forward Auslander–Reiten translate of X. -/
def Tau (X Y : Rep K q) : Prop :=
  ∃ ℓ : ExtFunctional X Y,
    ∀ (Z : Rep K q) (targetFunctional : ExtFunctional X Z),
      ∃! f : Hom Z Y, ∀ e : ArrowMaps X Z,
        ℓ.val (fun i j a => (f.vertex j).comp (e i j a)) = targetFunctional.val e

/-- Y represents the inverse Auslander–Reiten translate of X. -/
def InvTau (X Y : Rep K q) : Prop :=
  ∃ ℓ : ExtFunctional Y X,
    ∀ (Z : Rep K q) (targetFunctional : ExtFunctional Z X),
      ∃! f : Hom Y Z, ∀ e : ArrowMaps Z X,
        ℓ.val (fun i j a => (e i j a).comp (f.vertex i)) = targetFunctional.val e

def Iterates (T : Rep K q → Rep K q → Prop) : ℕ → Rep K q → Rep K q → Prop
  | 0, X, Y => X = Y
  | t + 1, X, Y => ∃ Z, Iterates T t X Z ∧ T Z Y

/-- A representation is preprojective if a forward iterate is zero. -/
def Preprojective (X : Rep K q) : Prop :=
  ∃ (t : ℕ) (Y : Rep K q), Iterates Tau t X Y ∧ ∀ i, Subsingleton (Y.space i)

theorem main :
    ∀ (K : Type) [Field K] (n : ℕ) (q : QuiverData n), Acyclic q →
      ∀ P : Rep K q, Preprojective P →
        ∀ r : ℕ, ∃ (s : ℕ) (P' Y : Rep K q),
          r ≤ s ∧ Preprojective P' ∧ Iterates InvTau s P' Y ∧
            ∃ f : Hom P Y, ∀ i, Function.Injective (f.vertex i) := by
  sorry

end OMA.S_mo_346266
