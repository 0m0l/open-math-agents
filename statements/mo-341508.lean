import Mathlib

/-!
# Is the inclusion $\Delta^{op} \to \Gamma^{op} = Fin_\ast$ homotopy cofinal?

Source: https://mathoverflow.net/questions/341508 (Tim Campion, 13 September 2019)
Credit: @sobrien032

Question (MathOverflow 341508).

> Question: Is the functor $i$ homotopy cofinal?

> That is, can I compute the homotopy colimit of a $\Gamma$-space, viewed as a functor $Fin_\ast \to Top$, by precomposing with $i$ and taking the geometric realization of the resulting simplicial space? Equivalently (by the $\infty$-categorical Quillen's Theorem A), are the coslice categories $\langle n \rangle \downarrow i$ weakly contractible for each $\langle n \rangle \in Fin_\ast$?

`main` states the affirmative answer, in the coslice formulation given in the question.

* The source is Mathlib's simplex category opposite, with `[n]` having `n + 1` vertices.
  The target is the full subcategory of Mathlib's pointed types on finite underlying types.
* An edge of `[n]` is encoded by the surjective monotone map `[n] → [1]` that takes
  value zero on the vertices up to its left endpoint and value one thereafter. A disjoint
  basepoint is adjoined using `Option`. For a monotone map `f : [m] → [n]`, precompose
  the cut with `f` and send constant composites to the basepoint. In edge indices from
  zero, target edge `j` pulls back to source edge `k` precisely if
  `f(k) ≤ j < f(k + 1)`. This is the stratum pullback in the question, including when
  an edge maps across several target edges.
* The coslice is Mathlib's `StructuredArrow`, with objects the maps from the chosen
  finite pointed set into a value of `i`. Weak contractibility means that the geometric
  realization of its nerve is simply connected and has trivial homotopy groups in all
  degrees at least two, at every basepoint. Simple connectedness includes nonemptiness,
  path connectedness and trivial fundamental group.
* The equivalent homotopy-colimit wording, the delooping motivation and the historical
  attribution for the stratified description do not add separate assertions.
-/

namespace OMA.S_mo_341508

open CategoryTheory Opposite
open scoped Simplicial

/-- The category of finite pointed sets and basepoint-preserving maps. -/
abbrev FinPointed := ObjectProperty.FullSubcategory (C := Pointed.{0}) (fun X => Finite X)

/-- An edge encoded by its monotone cut into the two-element ordinal. -/
abbrev Edge (d : SimplexCategory) :=
  { e : d ⟶ ⦋1⦌ // Function.Surjective e.toOrderHom }

/-- The pointed set of edges, with a disjoint basepoint. -/
def pointedEdges (d : SimplexCategory) : FinPointed :=
  ⟨Pointed.of (none : Option (Edge d)), by
    have : Finite (d ⟶ ⦋1⦌) :=
      Finite.of_injective
        (fun e : d ⟶ ⦋1⦌ => (e.toOrderHom : Fin (d.len + 1) → Fin 2))
        (fun _ _ h => SimplexCategory.Hom.ext' _ _ (DFunLike.coe_injective h))
    exact inferInstanceAs (Finite (Option (Edge d)))⟩

open Classical in
/-- Precompose the cut and collapse a constant cut to the basepoint. -/
noncomputable def pullEdge {a b : SimplexCategory} (f : a ⟶ b) :
    Option (Edge b) → Option (Edge a) := fun e =>
  e.elim none (fun c =>
    if h : Function.Surjective (f ≫ c.val).toOrderHom then some ⟨f ≫ c.val, h⟩ else none)

/-- The functor from the opposite simplex category in the question. -/
noncomputable def i : SimplexCategoryᵒᵖ ⥤ FinPointed where
  obj d := pointedEdges d.unop
  map f := ⟨⟨pullEdge f.unop, rfl⟩⟩
  map_id d := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext e
    change pullEdge (𝟙 d.unop) e = e
    rcases e with _ | e
    · rfl
    · simp [pullEdge, e.property]
  map_comp {a b c} f g := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext e
    change pullEdge (g.unop ≫ f.unop) e = pullEdge g.unop (pullEdge f.unop e)
    rcases e with _ | e
    · rfl
    · by_cases h : Function.Surjective (f.unop ≫ e.val).toOrderHom
      · simp only [pullEdge, Option.elim, dif_pos h, Category.assoc]
      · have h' : ¬ Function.Surjective (g.unop ≫ f.unop ≫ e.val).toOrderHom :=
          fun hs => h (Function.Surjective.of_comp hs)
        simp only [pullEdge, Option.elim, Category.assoc, dif_neg h, dif_neg h']

/-- Weak contractibility of the classifying space of the coslice. -/
def WeaklyContractible (X : TopCat.{0}) : Prop :=
  SimplyConnectedSpace X ∧
    ∀ (n : ℕ) (x : X), 2 ≤ n → Subsingleton (HomotopyGroup (Fin n) X x)

/-- All coslices of the specified functor are weakly contractible. -/
theorem main :
    ∀ A : FinPointed, WeaklyContractible (SSet.toTop.obj (nerve (StructuredArrow A i))) := by
  sorry

end OMA.S_mo_341508
