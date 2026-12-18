import Mathlib

/-!
# Question 2 of mo-490553: the envelope need not be presentable

Source: https://mathoverflow.net/questions/490553

Scope: the complete negative answer to Question 2, exhibited by the
nontrivial, presentable two-element lattice 0 < 1 with meet as tensor.
The base is cocomplete (colimits are joins) and both objects are compact.
Meeting with 1 is the identity and meeting with 0 is constant at the
initial object, so both tensoring functors preserve all colimits.

For this ordinary symmetric monoidal poset the underlying infinity
category of Lurie's envelope is the nerve of its classical envelope.
The model below represents that envelope, with finite label sets replaced
by their canonical skeleton. The tensor on objects is concatenation.
Finite lists of colors form its classical envelope. For a map of indexing
sets, a target of color false must receive some source of color false, since
the monoidal operation in the base is meet and the empty meet is true.
-/

namespace OMA.S_mo_490553

open CategoryTheory CategoryTheory.Limits

structure Obj where
  width : ℕ
  color : Fin width → Bool

structure Arrow (A B : Obj) where
  label : Fin A.width → Fin B.width
  cover : ∀ j, B.color j = false → ∃ i, A.color i = false ∧ label i = j

def Arrow.eqOfLabels {A B : Obj} {f g : Arrow A B} (h : f.label = g.label) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category Obj where
  Hom := Arrow
  id A := ⟨id, fun j hj => ⟨j, hj, rfl⟩⟩
  comp f g := ⟨g.label ∘ f.label, fun j hj => by
    obtain ⟨i, hi, hij⟩ := g.cover j hj
    obtain ⟨k, hk, hki⟩ := f.cover i hi
    exact ⟨k, hk, (congrArg g.label hki).trans hij⟩⟩
  id_comp f := Arrow.eqOfLabels rfl
  comp_id f := Arrow.eqOfLabels rfl
  assoc f g h := Arrow.eqOfLabels rfl

def labels {A B : Obj} (f : A ⟶ B) : Fin A.width → Fin B.width := Arrow.label f

abbrev ones (n : ℕ) : Obj := ⟨n, fun _ => true⟩

def intoOnes (A : Obj) (n : ℕ) (f : Fin A.width → Fin n) : A ⟶ ones n :=
  ⟨f, fun j hj => by simp at hj⟩

def first : ones 1 ⟶ ones 2 := intoOnes _ _ (fun _ => 0)
def second : ones 1 ⟶ ones 2 := intoOnes _ _ (fun _ => 1)

def doubleCofan : BinaryCofan (ones 1) (ones 1) := BinaryCofan.mk first second

def countDiagram : Discrete ℕ ⥤ Obj := Discrete.functor (fun _ => ones 1)

abbrev prependObj (A : Obj) : Obj := ⟨A.width + 1, Fin.cases true A.color⟩

def prependMap {A B : Obj} (f : A ⟶ B) : prependObj A ⟶ prependObj B := by
  refine ⟨Fin.cases 0 (fun i => (labels f i).succ), ?_⟩
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · intro hj
    simp at hj
  · intro hj
    have hj' : B.color j = false := by simpa [prependObj] using hj
    obtain ⟨i, hi, hij⟩ := (show Arrow A B from f).cover j hj'
    refine ⟨i.succ, by simpa [prependObj] using hi, ?_⟩
    simpa only [Fin.cases_succ, labels] using congrArg Fin.succ hij

/-- Left tensor by the one-term list colored with the unit. -/
def prependOne : Obj ⥤ Obj where
  obj := prependObj
  map f := prependMap f
  map_id A := by
    apply Arrow.eqOfLabels
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  map_comp f g := by
    apply Arrow.eqOfLabels
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- The two assertions of Question 2 fail for the symmetric monoidal
envelope of the two-element lattice. It lacks the countable coproduct of
the one-label unit families, and concatenating with that family on the
left fails to preserve their existing binary coproduct. -/
theorem main :
    (¬ HasColimit countDiagram) ∧
    HasColimit (pair (ones 1) (ones 1)) ∧
    ¬ PreservesColimit (pair (ones 1) (ones 1)) prependOne := by
  sorry

end OMA.S_mo_490553
