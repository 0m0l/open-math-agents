import Mathlib

/-!
# Counterexample to the weak approximation in Higher Algebra, Remark 2.4.3.6

Source: https://mathoverflow.net/questions/435498

The question asks why the canonical diagonal map
`γ : C × N(Fin_*) → C^∐` is a weak approximation. The claim fails for
`C = N([1])`, the nerve of the ordered set `0 < 1`. The counterexample
is the arrow `(0, 1) → (1, 1)` over the identity of the two-input pointed
set. Its inert factorization category in Higher Algebra, Definition
2.3.3.6(2′), is empty, so it cannot be weakly contractible. See also
Krannich and Kupers, Remark 2.3, https://arxiv.org/abs/2409.10991.

Here `Arity` is the skeleton of finite pointed sets with `size` nonbasepoint
elements. `Operator` is the ordinary category whose nerve is `C^∐` for
`C = N([1])`. Its arrows are pointed maps with one inequality in `[1]`
for each input sent to a nonbasepoint. An arrow is inert exactly when
each nonbasepoint of its target has a unique preimage and the corresponding
color arrow is an isomorphism, which in `[1]` means equality.
The diagonal functor lifts isomorphisms out of its image: an isomorphism
out of a constant tuple only permutes its entries, preserving all colors.
Thus its nerve is a categorical fibration, and the objects of (2′) are
the strict factorizations recorded by `InertFactorization`.
-/

namespace OMA.S_mo_435498

open CategoryTheory

structure Arity where
  size : ℕ

instance : SmallCategory Arity where
  Hom a b := Fin a.size → Option (Fin b.size)
  id _ := some
  comp f g := fun i => (f i).bind g
  id_comp _ := rfl
  comp_id f := by
    funext i
    change (f i).bind some = f i
    cases f i <;> rfl
  assoc f g h := by
    funext i
    change ((f i).bind g).bind h = (f i).bind (fun j => (g j).bind h)
    cases f i <;> rfl

structure Operator where
  arity : Arity
  color : Fin arity.size → Fin 2

namespace Operator

structure Hom (x y : Operator) where
  base : x.arity ⟶ y.arity
  color_le : ∀ i j, base i = some j → x.color i ≤ y.color j

private def Hom.ext_base {x y : Operator} {f g : Hom x y} (h : f.base = g.base) : f = g := by
  cases f
  cases g
  cases h
  rfl

def Hom.id (x : Operator) : Hom x x :=
  ⟨some, fun i j h => by cases h; exact le_rfl⟩

def Hom.comp {x y z : Operator} (f : Hom x y) (g : Hom y z) : Hom x z where
  base := f.base ≫ g.base
  color_le i k h := by
    change (f.base i).bind g.base = some k at h
    cases hfi : f.base i with
    | none => simp [hfi] at h
    | some j =>
      have hg : g.base j = some k := by simpa [hfi] using h
      exact (f.color_le i j hfi).trans (g.color_le j k hg)

instance : SmallCategory Operator where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext_base (Category.id_comp f.base)
  comp_id f := Hom.ext_base (Category.comp_id f.base)
  assoc f g h := Hom.ext_base (Category.assoc f.base g.base h.base)

def IsInert {x y : Operator} (f : Hom x y) : Prop :=
  (∀ j, ∃! i, f.base i = some j) ∧
  (∀ i j, f.base i = some j → x.color i = y.color j)

end Operator

def constant (d : Fin 2 × Arity) : Operator :=
  ⟨d.2, fun _ => d.1⟩

def diagonal : (Fin 2 × Arity) ⥤ Operator where
  obj := constant
  map f := (⟨f.2, fun _ _ _ => leOfHom f.1⟩ : Operator.Hom _ _)
  map_id _ := Operator.Hom.ext_base rfl
  map_comp _ _ := Operator.Hom.ext_base rfl

/-- Objects of the factorization category in Definition 2.3.3.6(2′). -/
structure InertFactorization {x : Operator} {d : Fin 2 × Arity}
    (edge : x ⟶ diagonal.obj d) where
  middle : Fin 2 × Arity
  left : Operator.Hom x (diagonal.obj middle)
  right : middle ⟶ d
  inert : Operator.IsInert left
  factors : left ≫ diagonal.map right = edge

def twoInputs : Arity := ⟨2⟩

def mixed : Operator := ⟨twoInputs, id⟩

def twoOnes : Fin 2 × Arity := (1, twoInputs)

def mixedEdge : Operator.Hom mixed (diagonal.obj twoOnes) :=
  ⟨some, fun i _ _ => show i ≤ (1 : Fin 2) from Fin.le_last i⟩

/-- The arrow over the identity from the mixed tuple to the constant tuple has
an empty inert factorization category for the diagonal map. -/
theorem main : IsEmpty (InertFactorization mixedEdge) := by
  sorry

end OMA.S_mo_435498
