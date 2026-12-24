import Mathlib

/-!
# Classifying spaces of a profinite group

Source: https://mathoverflow.net/questions/95911/classifying-spaces-of-a-profinite-groups

Question 1 asks whether the inverse limit of the spaces `B(G/U)` can be a classifying
space for `G`. For the Milnor construction with its coordinate topology, the
canonical comparison map is a homeomorphism. The statement uses a nonempty directed
inverse system of finite discrete groups to present `G`. In the question the stages
are the quotients by open normal subgroups, with the index ordered by reverse inclusion.
The inverse limits on both sides have the subspace topology from the respective products.

We use the left diagonal action in Milnor's join. A point of the orbit space is a
finitely supported probability vector together with ratios `g_i⁻¹ * g_j` on pairs
of positive coordinates. The cocycle law gives the converse: choose any positive
coordinate `a` and use labels `g_i = r(a,i)` at the positive coordinates. The
normalized labels give a local section on the open set where the weight at `a` is
positive, so the weight and partial ratio topology below is the Milnor quotient
topology. At a pair with a zero weight, the stored value is a placeholder.
-/

namespace OMA.S_mo_95911

/-- Milnor's classifying space in weight and relative label coordinates. -/
structure MilnorBG (G : Type) [Group G] where
  weight : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  finite_support : {i | weight i ≠ 0}.Finite
  total : ∑' i, weight i = 1
  ratio : ℕ → ℕ → G
  inactive : ∀ i j, ¬ (0 < weight i ∧ 0 < weight j) → ratio i j = 1
  cocycle : ∀ i j k, 0 < weight i → 0 < weight j → 0 < weight k →
    ratio i j * ratio j k = ratio i k

def MilnorBG.weightSet {G : Type} [Group G] (i : ℕ) (U : Set ℝ) :
    Set (MilnorBG G) := {x | x.weight i ∈ U}

def MilnorBG.ratioSet {G : Type} [Group G] (i j : ℕ) (U : Set G) :
    Set (MilnorBG G) := {x | (0 < x.weight i ∧ 0 < x.weight j) ∧ x.ratio i j ∈ U}

instance {G : Type} [Group G] [TopologicalSpace G] : TopologicalSpace (MilnorBG G) :=
  TopologicalSpace.generateFrom
    ({V | ∃ i U, IsOpen U ∧ V = MilnorBG.weightSet i U} ∪
      {V | ∃ i j U, IsOpen U ∧ V = MilnorBG.ratioSet i j U})

def MilnorBG.map {G K : Type} [Group G] [Group K] (f : G →* K)
    (x : MilnorBG G) : MilnorBG K where
  weight := x.weight
  nonneg := x.nonneg
  finite_support := x.finite_support
  total := x.total
  ratio i j := f (x.ratio i j)
  inactive i j h := by rw [x.inactive i j h, map_one]
  cocycle i j k hi hj hk := by rw [← map_mul, x.cocycle i j k hi hj hk]

section Limits

variable {I : Type} [Preorder I] {H : I → Type} [∀ i, Group (H i)]

abbrev BondingMaps (H : I → Type) [∀ i, Group (H i)] :=
  ∀ i j : I, i ≤ j → H j →* H i

/-- The inverse limit group, with the subgroup topology on the product. -/
def groupLimit (bond : BondingMaps H) : Subgroup (∀ i, H i) where
  carrier := {g | ∀ i j h, bond i j h (g j) = g i}
  one_mem' := by
    intro i j h
    exact map_one (bond i j h)
  mul_mem' := by
    intro a b ha hb i j h
    change bond i j h (a j * b j) = a i * b i
    rw [map_mul, ha i j h, hb i j h]
  inv_mem' := by
    intro a ha i j h
    change bond i j h (a j)⁻¹ = (a i)⁻¹
    rw [map_inv, ha i j h]

def limitProj (bond : BondingMaps H) (i : I) : groupLimit bond →* H i where
  toFun x := x.val i
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inverse limit of the Milnor classifying spaces, as a subspace of a product. -/
def SpaceLimit (bond : BondingMaps H) :=
  {x : ∀ i, MilnorBG (H i) | ∀ i j h, (x j).map (bond i j h) = x i}

instance [∀ i, TopologicalSpace (H i)] (bond : BondingMaps H) :
    TopologicalSpace (SpaceLimit bond) :=
  inferInstanceAs (TopologicalSpace
    {x : ∀ i, MilnorBG (H i) | ∀ i j h, (x j).map (bond i j h) = x i})

end Limits

theorem main :
    ∀ {I : Type} [Preorder I] [Nonempty I] {H : I → Type} [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (H i)] [∀ i, DiscreteTopology (H i)] [∀ i, Finite (H i)]
    (directed : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k)
    (bond : BondingMaps H)
    (refl_law : ∀ i, bond i i le_rfl = MonoidHom.id (H i))
    (comp_law : ∀ i j k (h : i ≤ j) (h' : j ≤ k),
      (bond i j h).comp (bond j k h') = bond i k (h.trans h')),
    ∃ e : MilnorBG (groupLimit bond) ≃ₜ SpaceLimit bond,
      ∀ x i, (e x).val i = x.map (limitProj bond i) := by
  sorry

end OMA.S_mo_95911
