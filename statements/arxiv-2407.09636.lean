import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.ModelTheory.Definability

/-!
# The Borovik–Cherlin conjecture on generic transitivity

Source: Altınel and Wiscons, *Bounding the degree of generic sharp transitivity*,
§1.1, Main Problem, https://arxiv.org/html/2407.09636#S1.SS1.
This is their formulation for transitive faithful actions, with t ≥ r+2.
The projective field is algebraically closed, as in Borovik and Cherlin's
original Problem 9.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2407_09636

open FirstOrder

universe u v w

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- Work in an ambient model saturated over countable parameter sets, so Morley rank
can be computed there using definable subsets with parameters. -/
def IsCountablySaturated : Prop :=
  ∀ (A : Set M), A.Countable →
    ∀ (n : ℕ) (p : Set (L[[A]].Formula (Fin n))),
      (∀ s : Finset (L[[A]].Formula (Fin n)), (↑s : Set _) ⊆ p →
        ∃ x : Fin n → M, ∀ φ ∈ s, φ.Realize x) →
      ∃ x : Fin n → M, ∀ φ ∈ p, φ.Realize x

/-- A sort interpreted as a definable quotient of a definable set of tuples.
The fibers of the surjection are the classes of the definable equivalence relation. -/
structure InterpretedSort (X : Type w) where
  arity : ℕ
  domain : Set (Fin arity → M)
  decode : domain → X
  onto : Function.Surjective decode
  definableDomain : (Set.univ : Set M).Definable L domain
  definableEquality : (Set.univ : Set M).Definable L
    {z : (Fin arity ⊕ Fin arity) → M |
      ∃ a b : domain, (∀ i, a.val i = z (.inl i)) ∧
        (∀ i, b.val i = z (.inr i)) ∧ decode a = decode b}

variable {L M}

/-- A subset of a finite power of an interpreted sort is definable when its full
preimage on representatives is definable. -/
def IsDefinablePower {X : Type w} (I : InterpretedSort L M X) {n : ℕ}
    (S : Set (Fin n → X)) : Prop :=
  (Set.univ : Set M).Definable L
    {z : (Fin n × Fin I.arity) → M |
      ∃ a : Fin n → I.domain, (∀ i j, (a i).val j = z (i, j)) ∧
        (fun i => I.decode (a i)) ∈ S}

/-- The pullback of a ternary relation on interpreted sorts. -/
def IsDefinableRelation {X Y Z : Type w} (I : InterpretedSort L M X)
    (J : InterpretedSort L M Y) (K : InterpretedSort L M Z) (R : X → Y → Z → Prop) : Prop :=
  (Set.univ : Set M).Definable L
    {z : (Fin I.arity ⊕ (Fin J.arity ⊕ Fin K.arity)) → M |
      ∃ a : I.domain, ∃ b : J.domain, ∃ c : K.domain,
        (∀ i, a.val i = z (.inl i)) ∧ (∀ i, b.val i = z (.inr (.inl i))) ∧
          (∀ i, c.val i = z (.inr (.inr i))) ∧ R (I.decode a) (J.decode b) (K.decode c)}

/-- The finite stages of Morley rank. For an interpreted sort the disjoint sets
are subsets of the quotient. The empty set fails rank at least zero. -/
def RankAtLeast {X : Type w} (definable : Set X → Prop) : ℕ → Set X → Prop
  | 0, S => S.Nonempty
  | k + 1, S =>
      ∃ A : ℕ → Set X, Pairwise (fun i j => Disjoint (A i) (A j)) ∧
        ∀ i, A i ⊆ S ∧ definable (A i) ∧ RankAtLeast definable k (A i)

/-- Each finite power of the home sort has finite Morley rank. Every definable
subset and interpreted quotient of such a power then has finite rank. -/
def HasFiniteMorleyRank (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ n : ℕ, ∃ d : ℕ, ¬ RankAtLeast ((Set.univ : Set M).Definable L) (d + 1)
    (Set.univ : Set (Fin n → M))

/-- Via the bijection of one-tuples with their entries, definability on one interpreted sort. -/
def IsDefinableSubset {X : Type w} (I : InterpretedSort L M X) (S : Set X) : Prop :=
  IsDefinablePower I {x : Fin 1 → X | x 0 ∈ S}

/-- The complement of a diagonal orbit has strictly smaller Morley rank than
the full tuple sort. The finite-rank comparison also covers empty complements. -/
def IsGenericallyTransitive {G X : Type w} [Group G] (ρ : G →* Equiv.Perm X)
    (I : InterpretedSort L M X) (t : ℕ) : Prop :=
  ∃ a : Fin t → X, ∃ d : ℕ,
    RankAtLeast (IsDefinablePower I) d (Set.univ : Set (Fin t → X)) ∧
    ¬ RankAtLeast (IsDefinablePower I) d
      {b : Fin t → X | ¬ ∃ g : G, ∀ i, ρ g (a i) = b i}

/-- The projective linear group as the image of the linear automorphisms in the
permutations of projective space. The kernel consists of the nonzero scalars. -/
abbrev ProjectiveLinearGroup (F : Type w) [Field F] (r : ℕ) :=
  (MulAction.toPermHom ((Fin (r + 1) → F) ≃ₗ[F] (Fin (r + 1) → F))
    (Projectivization F (Fin (r + 1) → F))).range

theorem main :
    ∀ (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (hsat : IsCountablySaturated L M) (hfinite : HasFiniteMorleyRank L M)
    (G X : Type w) [Group G] (I : InterpretedSort L M G) (J : InterpretedSort L M X)
    (ρ : G →* Equiv.Perm X)
    (hgroup : IsDefinableRelation I I I (fun a b c => a * b = c))
    (haction : IsDefinableRelation I J J (fun g a b => ρ g a = b))
    (hfaithful : Function.Injective ρ) (htrans : ∀ a b : X, ∃ g : G, ρ g a = b)
    (r t : ℕ) (hr : 1 ≤ r)
    (hrank : RankAtLeast (IsDefinableSubset J) r Set.univ ∧
      ¬ RankAtLeast (IsDefinableSubset J) (r + 1) Set.univ)
    (ht : r + 2 ≤ t) (hgeneric : IsGenericallyTransitive ρ J t),
    t = r + 2 ∧ ∃ (F : Type w) (_ : Field F), IsAlgClosed F ∧
      ∃ (φ : G ≃* ProjectiveLinearGroup F r) (e : X ≃ Projectivization F (Fin (r + 1) → F)),
        ∀ g x, e (ρ g x) = (φ g).val (e x) := by
  sorry

end OMA.S_arxiv_2407_09636
