import Mathlib

/-!
# Many-sorted nominal sets as sheaves

Source: https://mathoverflow.net/questions/224882

For a name sorting `s : A → S` as in Pitts, the category of `s`-sorted nominal sets is
equivalent to the category of set-valued atomic sheaves on the opposite of the category
of finite `S`-sorted atom contexts and sort-preserving injections.

A context is a finite set with a sort assignment. Morphisms are injections preserving
that assignment. A sieve covers exactly when it is nonempty. Each sort has infinitely
many atoms, as in Pitts's name sorting. This formulation allows larger atom sets as well,
since the construction uses only finite contexts.
-/

namespace OMA.S_mo_224882

open CategoryTheory

universe u v

variable {A : Type u} {S : Type v}

/-- Finite atom contexts. -/
structure Context (s : A → S) where
  atoms : Finset A

instance (s : A → S) : CoeSort (Context s) (Type u) := ⟨fun U => ↥U.atoms⟩

/-- Sort-preserving injections. -/
def Ren (s : A → S) (U V : Context s) :=
  {f : U ↪ V // ∀ x : U, s (f x).val = s x.val}

instance (s : A → S) : Category (Context s) where
  Hom := Ren s
  id U := ⟨Function.Embedding.refl U, fun _ => rfl⟩
  comp f g := ⟨f.val.trans g.val, fun x => (g.property (f.val x)).trans (f.property x)⟩
  id_comp _ := Subtype.ext (Function.Embedding.ext fun _ => rfl)
  comp_id _ := Subtype.ext (Function.Embedding.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (Function.Embedding.ext fun _ => rfl)

/-- The subgroup of finitely supported, sort-preserving permutations. -/
def SortedPerm (s : A → S) : Subgroup (Equiv.Perm A) where
  carrier := {p | (∀ a, s (p a) = s a) ∧ ∃ U : Finset A, ∀ a ∉ U, p a = a}
  one_mem' := ⟨fun _ => rfl, ∅, fun _ _ => rfl⟩
  mul_mem' := by
    rintro p q ⟨hp, U, hU⟩ ⟨hq, V, hV⟩
    classical
    refine ⟨fun a => (hp (q a)).trans (hq a), U ∪ V, fun a ha => ?_⟩
    change p (q a) = a
    have h := Finset.notMem_union.mp ha
    rw [hV a h.2, hU a h.1]
  inv_mem' := by
    rintro p ⟨hp, U, hU⟩
    refine ⟨fun a => ?_, U, fun a ha => ?_⟩
    · simpa using (hp (p.symm a)).symm
    · apply p.injective
      simpa using (hU a ha).symm

/-- An action element is supported by `U` if its pointwise stabilizer fixes the element. -/
def Supports {s : A → S} (X : Action (Type u) (SortedPerm s))
    (U : Finset A) (x : X.V) : Prop :=
  ∀ p : SortedPerm s, (∀ a ∈ U, p.val a = a) → X.ρ p x = x

/-- The full subcategory of finitely supported actions. -/
abbrev Nominal (s : A → S) :=
  ObjectProperty.FullSubcategory (fun X : Action (Type u) (SortedPerm s) =>
    ∀ x : X.V, ∃ U, Supports X U x)

/-- Covariant functors on contexts, or presheaves on opposite contexts. -/
abbrev Presheaf (s : A → S) := Context s ⥤ Type u

/-- The sheaf condition for the singleton covers of the atomic topology. -/
def Atomic {s : A → S} (F : Presheaf s) : Prop :=
  ∀ (U V : Context s) (f : U ⟶ V) (y : F.obj V),
    (∀ (W : Context s) (g h : V ⟶ W), f ≫ g = f ≫ h → F.map g y = F.map h y) →
      ∃! x : F.obj U, F.map f x = y

/-- The full subcategory of atomic sheaves. -/
abbrev AtomicSheaves (s : A → S) :=
  ObjectProperty.FullSubcategory (fun F : Presheaf s => Atomic (s := s) F)

/-- All finite contexts over the set of sorts, independently of the choice of atoms. -/
structure SortedContext (S : Type v) where
  Carrier : Type u
  finite : Finite Carrier
  sort : Carrier → S

instance : CoeSort (SortedContext.{u, v} S) (Type u) := ⟨SortedContext.Carrier⟩

/-- Injections that preserve the assigned sort. -/
def SortedRen (U V : SortedContext.{u, v} S) :=
  {f : U ↪ V // ∀ x : U, V.sort (f x) = U.sort x}

instance : Category (SortedContext.{u, v} S) where
  Hom := SortedRen
  id U := ⟨Function.Embedding.refl U, fun _ => rfl⟩
  comp f g := ⟨f.val.trans g.val, fun x => (g.property (f.val x)).trans (f.property x)⟩
  id_comp _ := Subtype.ext (Function.Embedding.ext fun _ => rfl)
  comp_id _ := Subtype.ext (Function.Embedding.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (Function.Embedding.ext fun _ => rfl)

theorem main :
    ∀ (s : A → S), (∀ t : S, Set.Infinite {a : A | s a = t}) →
    ∃ h : GrothendieckTopology.RightOreCondition (SortedContext.{u, v} S)ᵒᵖ,
      Nonempty (Nominal s ≌ Sheaf (GrothendieckTopology.atomic h) (Type u)) := by
  sorry

end OMA.S_mo_224882
