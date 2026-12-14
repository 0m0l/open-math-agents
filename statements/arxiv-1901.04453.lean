import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.ModelTheory.Definability

/-!
# Deloro and Wiscons's A₁ conjecture

Source is Deloro and Wiscons, *The geometry of involutions in ranked groups
with a TI-subgroup*, §1.1, https://arxiv.org/html/1901.04453#S1.SS1.
The characteristic assumption means that there is no infinite elementary
abelian 2-subgroup, as defined immediately after the conjecture and made
explicit in Altınel, Corredor and Deloro, https://arxiv.org/html/2305.00830#S1.
The field convention and the finite Morley rank axioms are spelled out in
Zamour, https://arxiv.org/html/2403.04375#S1.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_1901_04453

open FirstOrder

universe u v w

variable {G : Type w} (L : Language.{u, v}) [L.Structure G]

/-- Definability with parameters in finite powers of the underlying set. -/
abbrev IsDefinable {n : ℕ} (A : Set (Fin n → G)) : Prop :=
  (Set.univ : Set G).Definable L A

/-- The graph of a map between subsets of finite powers. -/
def IsDefinableMap {m n : ℕ} {A : Set (Fin m → G)} {B : Set (Fin n → G)}
    (f : A → B) : Prop :=
  (Set.univ : Set G).Definable L
    {z : (Fin m ⊕ Fin n) → G | ∃ a : A,
      (∀ i, a.val i = z (.inl i)) ∧ (∀ j, (f a).val j = z (.inr j))}

def fiberSet {m n : ℕ} {A : Set (Fin m → G)} {B : Set (Fin n → G)}
    (f : A → B) (b : B) : Set (Fin m → G) :=
  {a | ∃ x : A, x.val = a ∧ f x = b}

/-- The finite Morley rank axioms on definable sets of tuples. The empty set
has rank ⊥. The four axioms concern disjoint families, definability in
families, additivity under surjections, and a uniform bound on finite fibers. -/
structure MorleyRanking where
  rank : {n : ℕ} → Set (Fin n → G) → WithBot ℕ
  empty_rank {n : ℕ} {A : Set (Fin n → G)} :
    IsDefinable L A → (rank A = ⊥ ↔ A = ∅)
  disjoint_family {n : ℕ} {A : Set (Fin n → G)} :
    IsDefinable L A → ∀ k : ℕ,
      (↑(k + 1) : WithBot ℕ) ≤ rank A ↔
        ∃ pieces : ℕ → Set (Fin n → G), Pairwise (fun i j => Disjoint (pieces i) (pieces j)) ∧
          ∀ i, IsDefinable L (pieces i) ∧ pieces i ⊆ A ∧ (↑k : WithBot ℕ) ≤ rank (pieces i)
  definability {m n : ℕ} {A : Set (Fin m → G)} {B : Set (Fin n → G)} (f : A → B) :
    IsDefinable L A → IsDefinable L B → IsDefinableMap L f → ∀ k : ℕ,
      IsDefinable L {b | ∃ y : B, y.val = b ∧ rank (fiberSet f y) = ↑k}
  additivity {m n : ℕ} {A : Set (Fin m → G)} {B : Set (Fin n → G)} (f : A → B) :
    IsDefinable L A → IsDefinable L B → IsDefinableMap L f → Function.Surjective f →
      ∀ k : ℕ, (∀ b : B, rank (fiberSet f b) = ↑k) → rank A = rank B + ↑k
  finite_fiber_bound {m n : ℕ} {A : Set (Fin m → G)} {B : Set (Fin n → G)} (f : A → B) :
    IsDefinable L A → IsDefinable L B → IsDefinableMap L f →
      ∃ bound : ℕ, ∀ b : B, (fiberSet f b).Finite → Nat.card (fiberSet f b) ≤ bound

variable [Group G]

def IsDefinableSubgroup (H : Subgroup G) : Prop :=
  IsDefinable L {x : Fin 1 → G | x 0 ∈ H}

/-- Connectedness in the induced structure on the subgroup. -/
def IsDefinablyConnected (H : Subgroup G) : Prop :=
  ∀ K : Subgroup H, IsDefinableSubgroup L (K.map H.subtype) → K.FiniteIndex → K = ⊤

/-- Exponent dividing two implies commutativity, so the subgroups tested
here are precisely the elementary abelian 2-subgroups and the trivial group. -/
def HasNoInfiniteElementaryAbelianTwoSubgroup : Prop :=
  ∀ U : Subgroup G, (∀ u : U, u ^ 2 = 1) → Finite U

def HasTrivialIntersections (C : Subgroup G) : Prop :=
  ∀ g : G, ∀ C' : Subgroup G,
    C' = C.map (MulAut.conj g).toMonoidHom → C' ≠ C → C ⊓ C' = ⊥

theorem main :
    ∀ (G : Type w) [Group G] (L : Language.{u, v}) [L.Structure G]
      (hrank : Nonempty (MorleyRanking (G := G) L))
      (hmul : IsDefinable L {x : Fin 3 → G | x 0 * x 1 = x 2})
      (hconnected : IsDefinablyConnected L (⊤ : Subgroup G))
      (hinvolution : ∃ g : G, orderOf g = 2)
      (hodd : HasNoInfiniteElementaryAbelianTwoSubgroup (G := G))
      (C : Subgroup G) (hproper : C < ⊤)
      (hdef : IsDefinableSubgroup L C) (hconn : IsDefinablyConnected L C)
      (hti : HasTrivialIntersections C)
      (hindex : C.IsFiniteRelIndex (Subgroup.normalizer (C : Set G)))
      (heven : Even (C.relIndex (Subgroup.normalizer (C : Set G)))),
    ∃ (K : Type w) (_ : Field K), IsAlgClosed K ∧ (2 : K) ≠ 0 ∧
      Nonempty (G ≃* Matrix.ProjGenLinGroup (Fin 2) K) := by
  sorry

end OMA.S_arxiv_1901_04453
