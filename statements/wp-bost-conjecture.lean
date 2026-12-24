import Mathlib

universe bU

/-!
# Bost conjecture: the ℓ¹ assembly map is an isomorphism

Source: https://en.wikipedia.org/wiki/Farrell%E2%80%93Jones_conjecture#Bost_conjecture
Credit: @Tister

## The source

Lead: the Bost conjecture is a specific case of the Farrell–Jones conjecture.
For a countable discrete group $G$, the $\ell^1$ assembly map
$H^G_*(E_{\mathcal{FIN}}(G); K^{top}_{\ell^1}) \to K_*^{top}(\ell^1(G))$, from the
equivariant K-homology of the classifying space for proper actions to the
topological K-theory of the Banach algebra $\ell^1(G)$, is an isomorphism.
Composed with $K_*^{top}(\ell^1(G)) \to K_*(C^*_r(G))$ it gives the
Baum–Connes assembly map.

## Formalization notes

Mathlib provides countable types, discrete topological spaces, group actions,
CW complexes, coset spaces, the stabilizer of a point in a group action, and
summable function spaces (`lp`). It does not provide classifying spaces for
the family of finite subgroups, equivariant K-homology with $\ell^1$
coefficients, the convolution multiplication on the $\ell^1$ group algebra, or
topological K-theory of Banach algebras. The missing notions are therefore
defined below in the sense used by the source:

* `IsFiniteSubgroup H`: the family $\mathcal{FIN}$ of finite subgroups of $G$.
* `IsGComplex G X`: a CW complex $X$ with a $G$-action sending cells to cells.
* `IsGMap`: a continuous $G$-equivariant map.
* `IsModelForFiniteSubgroups G X`: a model for $E_{\mathcal{FIN}}(G)$, i.e. a
  $G$-CW complex with finite isotropy groups and contractible fixed point sets
  for finite subgroups; this is the usual model for the classifying space for
  proper actions of a discrete group.
* `EquivariantHomologyTheory G`: an equivariant homology theory assigning
  abelian groups to every $G$-space and group homomorphisms to $G$-maps.
* `BostContext G`: the source's coefficient situation, an equivariant homology
  theory whose value at a point is identified with the topological K-theory
  groups $K^{top}_*(\ell^1(G))$. The family of K-theory groups and the point
  identification are taken as data, as algebraic/topological K-theory of the
  $\ell^1$ group algebra is not in Mathlib.

`main` states the Bost conjecture with the source's quantifier structure:
every countable discrete group $G$, every such Bost context (the Farrell–Jones
coefficient theory for $\ell^1$), every model for $E_{\mathcal{FIN}}(G)$, and
every degree. The assembly map is the map induced by the projection to a point,
composed with the point identification.
-/

namespace OMA.S_wp_bost_conjecture

open Set

/-- A subgroup in the family $\mathcal{FIN}$ used by the Bost conjecture. -/
def IsFiniteSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop := Finite H

/-- $X$ is a $G$-CW complex: a CW complex on which $G$ acts continuously and
permutes the closed cells. -/
def IsGComplex (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] : Prop :=
  ∃ _st : Topology.RelCWComplex (univ : Set X) (∅ : Set X),
    (∀ g : G, Continuous (fun x : X => g • x)) ∧
    (∀ g : G, ∀ n : ℕ,
      ∀ i : Topology.RelCWComplex.cell (univ : Set X) n,
      ∃ j : Topology.RelCWComplex.cell (univ : Set X) n,
        (fun x : X => g • x) '' Topology.RelCWComplex.closedCell (C := univ) n i =
          Topology.RelCWComplex.closedCell (C := univ) n j)

/-- A continuous $G$-equivariant map of $G$-spaces. -/
def IsGMap (G : Type*) [Group G] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (f : X → Y) : Prop :=
  Continuous f ∧ ∀ (g : G) (x : X), f (g • x) = g • f x

/-- A model for $E_{\mathcal{FIN}}(G)$: the classifying space for proper
actions of a discrete group, i.e. a $G$-CW complex with finite isotropy and
contractible fixed point sets for finite subgroups. -/
def IsModelForFiniteSubgroups (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] : Prop :=
  IsGComplex G X ∧
    (∀ x : X, IsFiniteSubgroup (MulAction.stabilizer G x)) ∧
    (∀ H : Subgroup G, IsFiniteSubgroup H →
      ContractibleSpace {x : X // ∀ h ∈ H, h • x = x})

/-- An equivariant homology theory: to every $G$-space $X$ it assigns abelian
groups $H_n^G(X)$, and to every $G$-map $f : X \to Y$ a group homomorphism
$H_n^G(f)$, functorially. -/
structure EquivariantHomologyTheory (G : Type bU) [Group G] where
  groups (X : Type bU) [TopologicalSpace X] [MulAction G X] : ℕ → Type bU
  addGroup (X : Type bU) [TopologicalSpace X] [MulAction G X] (n : ℕ) :
    AddGroup (groups X n)
  map (X Y : Type bU) [TopologicalSpace X] [TopologicalSpace Y]
      [MulAction G X] [MulAction G Y] (f : X → Y) (hf : IsGMap G f) (n : ℕ) :
    groups X n → groups Y n
  map_id (X : Type bU) [TopologicalSpace X] [MulAction G X] (n : ℕ) :
    map X X (fun x => x) ⟨continuous_id, fun g _ => rfl⟩ n = id
  map_comp (X Y Z : Type bU) [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z]
      (f : X → Y) (g : Y → Z) (hf : IsGMap G f) (hg : IsGMap G g) (n : ℕ) :
    map X Z (g ∘ f) ⟨Continuous.comp hg.1 hf.1, fun a x => by
      rw [show (g ∘ f) (a • x) = g (f (a • x)) from rfl,
        hf.2 a x, hg.2 a (f x), show (g ∘ f) x = g (f x) from rfl]⟩ n =
      map Y Z g hg n ∘ map X Y f hf n

/-- The trivial $G$-action on the point $\{\cdot\}$ of the source. -/
instance trivialMulActionPUnit {G : Type*} [Group G] : MulAction G PUnit :=
  { smul := fun _ _ => PUnit.unit, mul_smul := fun _ _ _ => rfl,
    one_smul := fun _ => rfl }

/-- The source's $\ell^1$ Bost context: an equivariant homology theory whose
point value is identified with the topological K-theory groups of $\ell^1(G)$.
The topological K-theory groups are taken as data because topological K-theory
of the $\ell^1$ Banach algebra of a countable discrete group is not available
in Mathlib. -/
structure BostContext (G : Type bU) [Group G] where
  H : EquivariantHomologyTheory G
  KTopL1 : ℕ → Type
  addGroupK : ∀ n, AddGroup (KTopL1 n)
  pointIdent : ∀ n, Equiv (H.groups PUnit n) (KTopL1 n)

/-- A bijective map, the source's isomorphism. -/
def IsIso {α β : Type*} (f : α → β) : Prop := Function.Bijective f

/-- The $\ell^1$ assembly map for a Bost context and a model of $E_{\mathcal{FIN}}(G)$:
the map induced by the projection $X \to \{\cdot\}$, followed by the point
identification with $K^{top}_*(\ell^1(G))$. -/
def BostAssemblyMap
    (G : Type bU) [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    (ctx : BostContext G)
    (X : Type bU) [TopologicalSpace X] [MulAction G X] (n : ℕ) :
    ctx.H.groups X n → ctx.KTopL1 n :=
  fun x => ctx.pointIdent n (ctx.H.map X PUnit (fun _ => PUnit.unit)
    ⟨continuous_const, fun _ _ => rfl⟩ n x)

/-- The Bost conjecture: for a countable discrete group $G$, the $\ell^1$
assembly map induced by $E_{\mathcal{FIN}}(G) \to \{\cdot\}$ is an isomorphism.
-/
theorem main :
    ∀ (G : Type bU) [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
        (ctx : BostContext G)
        (X : Type bU) [TopologicalSpace X] [MulAction G X]
        (hX : IsModelForFiniteSubgroups G X) (n : ℕ),
      IsIso (BostAssemblyMap G ctx X n) := by
  sorry

end OMA.S_wp_bost_conjecture
