import Mathlib

/-!
# The totalization of the two-sided cobar construction

Source: https://mathoverflow.net/questions/228442

We formalize the second question: "Is the limit of the cobar construction defining the
Eilenberg-Moore spectral sequence always equivalent to the homotopy pullback of that cospan?"

In simplicial sets, the totalization of the two-sided cobar construction of
`X ⟶ Z ⟵ Y` is isomorphic to the mapping-path pullback
`(X × Y) ×_{Z × Z} Z^{Δ[1]}`, with the endpoint map `(ev₁, ev₀)`.
This mapping-path pullback models the homotopy pullback for Kan complexes.
The comparison of the two explicit simplicial sets holds before any fibrant
replacement and needs no convergence hypotheses.

Here is the coordinate convention for the cobar construction. In degree `n` label the
`n` interior `Z`-coordinates by the nonconstant monotone maps `[n] ⟶ [1]`
in order of increasing number of zeros. The constant maps with values `1` and `0`
index the endpoints prescribed by `X ⟶ Z` and `Y ⟶ Z`, respectively.
A cosimplicial operator acts on the coordinates by precomposition of their indices.
The first coface inserts the image of the `X`-coordinate, the last inserts the image
of the `Y`-coordinate, and the inner cofaces duplicate interior coordinates. The totalization uses maps out of `K × Δ[n]`, compatible with these
operators and with the two endpoint prescriptions, with `K = Δ[m]` in degree `m`.
-/

namespace OMA.S_mo_228442

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Simplicial Opposite

abbrev simplex (n : SimplexCategory) : SSet.{0} :=
  SSet.stdSimplex.obj n

abbrev along (K : SSet.{0}) {m n : SimplexCategory} (a : m ⟶ n) :
    K ⊗ simplex m ⟶ K ⊗ simplex n :=
  K ◁ SSet.stdSimplex.map a

abbrev endpoint (n : SimplexCategory) (i : Fin 2) : n ⟶ ⦋1⦌ :=
  SimplexCategory.const n ⦋1⦌ i

/-- The section of the first projection from the product with the point simplex. -/
noncomputable def pointSection (K : SSet.{0}) : K ⟶ K ⊗ simplex ⦋0⦌ :=
  lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K)

noncomputable def pathEndpoint (K : SSet.{0}) (i : Fin 2) : K ⟶ K ⊗ simplex ⦋1⦌ :=
  pointSection K ≫ along K (endpoint ⦋0⦌ i)

variable {X Y Z K L : SSet.{0}}

/-- The components of a map with parameter `K` into the cobar totalization. -/
structure CobarCone (f : X ⟶ Z) (g : Y ⟶ Z) (K : SSet.{0}) where
  left : ∀ n, K ⊗ simplex n ⟶ X
  right : ∀ n, K ⊗ simplex n ⟶ Y
  coord : ∀ n, (n ⟶ ⦋1⦌) → (K ⊗ simplex n ⟶ Z)
  left_natural : ∀ {m n} (a : m ⟶ n), along K a ≫ left n = left m
  right_natural : ∀ {m n} (a : m ⟶ n), along K a ≫ right n = right m
  coord_natural : ∀ {m n} (a : m ⟶ n) (b : n ⟶ ⦋1⦌),
    along K a ≫ coord n b = coord m (a ≫ b)
  coord_left : ∀ n, coord n (endpoint n 1) = left n ≫ f
  coord_right : ∀ n, coord n (endpoint n 0) = right n ≫ g

/-- The components of a map with parameter `K` into the mapping-path pullback. -/
structure PathCone (f : X ⟶ Z) (g : Y ⟶ Z) (K : SSet.{0}) where
  left : K ⟶ X
  right : K ⟶ Y
  path : K ⊗ simplex ⦋1⦌ ⟶ Z
  path_left : pathEndpoint K 1 ≫ path = left ≫ f
  path_right : pathEndpoint K 0 ≫ path = right ≫ g

variable {f : X ⟶ Z} {g : Y ⟶ Z}

def CobarCone.precomp (u : L ⟶ K) (c : CobarCone f g K) : CobarCone f g L where
  left n := (u ▷ simplex n) ≫ c.left n
  right n := (u ▷ simplex n) ≫ c.right n
  coord n b := (u ▷ simplex n) ≫ c.coord n b
  left_natural a := by simp only [whisker_exchange_assoc, c.left_natural]
  right_natural a := by simp only [whisker_exchange_assoc, c.right_natural]
  coord_natural a b := by simp only [whisker_exchange_assoc, c.coord_natural]
  coord_left n := by rw [c.coord_left, Category.assoc]
  coord_right n := by rw [c.coord_right, Category.assoc]

def PathCone.precomp (u : L ⟶ K) (c : PathCone f g K) : PathCone f g L := by
  have h₀ : pointSection L ≫ u ▷ simplex ⦋0⦌ = u ≫ pointSection K := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [pointSection]
    · exact SSet.stdSimplex.ext₀
  have h (i : Fin 2) : pathEndpoint L i ≫ u ▷ simplex ⦋1⦌ = u ≫ pathEndpoint K i := by
    rw [pathEndpoint, pathEndpoint, Category.assoc, whisker_exchange, ← Category.assoc, h₀,
      Category.assoc]
  exact
    { left := u ≫ c.left
      right := u ≫ c.right
      path := (u ▷ simplex ⦋1⦌) ≫ c.path
      path_left := by rw [← Category.assoc, h, Category.assoc, c.path_left, Category.assoc]
      path_right := by rw [← Category.assoc, h, Category.assoc, c.path_right, Category.assoc] }

/-- The simplicial totalization of the two-sided cobar construction. -/
noncomputable def cobarTotalization (f : X ⟶ Z) (g : Y ⟶ Z) : SSet.{0} where
  obj n := CobarCone f g (simplex n.unop)
  map a := TypeCat.ofHom (CobarCone.precomp (SSet.stdSimplex.map a.unop))
  map_id n := by
    ext c
    change CobarCone.precomp (SSet.stdSimplex.map (𝟙 n).unop) c = c
    rw [unop_id, CategoryTheory.Functor.map_id SSet.stdSimplex.{0}]
    cases c
    simp [CobarCone.precomp]
  map_comp a b := by
    ext c
    change CobarCone.precomp (SSet.stdSimplex.map (a ≫ b).unop) c =
      CobarCone.precomp (SSet.stdSimplex.map b.unop)
        (CobarCone.precomp (SSet.stdSimplex.map a.unop) c)
    rw [unop_comp, CategoryTheory.Functor.map_comp SSet.stdSimplex.{0}]
    cases c
    simp [CobarCone.precomp, Category.assoc]

/-- The simplicial mapping-path model of the homotopy pullback. -/
noncomputable def mappingPathPullback (f : X ⟶ Z) (g : Y ⟶ Z) : SSet.{0} where
  obj n := PathCone f g (simplex n.unop)
  map a := TypeCat.ofHom (PathCone.precomp (SSet.stdSimplex.map a.unop))
  map_id n := by
    ext c
    change PathCone.precomp (SSet.stdSimplex.map (𝟙 n).unop) c = c
    rw [unop_id, CategoryTheory.Functor.map_id SSet.stdSimplex.{0}]
    cases c
    simp [PathCone.precomp]
  map_comp a b := by
    ext c
    change PathCone.precomp (SSet.stdSimplex.map (a ≫ b).unop) c =
      PathCone.precomp (SSet.stdSimplex.map b.unop)
        (PathCone.precomp (SSet.stdSimplex.map a.unop) c)
    rw [unop_comp, CategoryTheory.Functor.map_comp SSet.stdSimplex.{0}]
    cases c
    simp [PathCone.precomp, Category.assoc]

theorem main : ∀ (X Y Z : SSet.{0}) (f : X ⟶ Z) (g : Y ⟶ Z),
    Nonempty (cobarTotalization f g ≅ mappingPathPullback f g) := by
  sorry

end OMA.S_mo_228442
