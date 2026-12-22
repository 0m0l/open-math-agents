import Mathlib

/-!
# Orthogonal factorization systems on the category of sets
Source: https://mathoverflow.net/questions/509602
The asker lists four orthogonal factorization systems on `Set` (hedged with "as long as I didn't
forget to verify some condition") and asks for the analogous classification on infinity groupoids.
Here we settle the `Set` (0-truncated) case that the asker states as an unverified claim:
the classes of maps `(L, R)` of an orthogonal factorization system on `Type` (isomorphisms in both
classes, both closed under composition, every map factors as `R` after `L`, unique lifting of `L`
against `R`) are exactly the four pairs
`(all, iso)`, `(iso, all)`, `(surjective, injective)` and
`(reflects nonemptiness, bijective or empty source)`,
and each of these four pairs is indeed an orthogonal factorization system.
This does not treat the infinity-groupoid case.
-/

namespace OMA.S_mo_509602

/-- A class of maps between types. -/
abbrev MapClass := ∀ {A B : Type}, (A → B) → Prop

/-- `l` has the unique left lifting property against `r`. -/
def Lifts {A B X Y : Type} (l : A → B) (r : X → Y) : Prop :=
  ∀ (u : A → X) (v : B → Y), r ∘ u = v ∘ l → ∃! d : B → X, d ∘ l = u ∧ r ∘ d = v

/-- `(L, R)` is an orthogonal factorization system on `Type`. -/
def IsOFS (L R : MapClass) : Prop :=
  (∀ {A B : Type} (f : A → B), Function.Bijective f → L f ∧ R f) ∧
  (∀ {A B C : Type} (f : A → B) (g : B → C), L f → L g → L (g ∘ f)) ∧
  (∀ {A B C : Type} (f : A → B) (g : B → C), R f → R g → R (g ∘ f)) ∧
  (∀ {A B : Type} (f : A → B), ∃ (X : Type) (l : A → X) (r : X → B), L l ∧ R r ∧ r ∘ l = f) ∧
  (∀ {A B X Y : Type} (l : A → B) (r : X → Y), L l → R r → Lifts l r)

theorem main :
    (∀ L R : MapClass, IsOFS L R →
      (∀ (A B : Type) (f : A → B), L f ∧ (R f ↔ Function.Bijective f)) ∨
      (∀ (A B : Type) (f : A → B), (L f ↔ Function.Bijective f) ∧ R f) ∨
      (∀ (A B : Type) (f : A → B),
        (L f ↔ Function.Surjective f) ∧ (R f ↔ Function.Injective f)) ∨
      (∀ (A B : Type) (f : A → B),
        (L f ↔ (Nonempty B → Nonempty A)) ∧ (R f ↔ (Function.Bijective f ∨ IsEmpty A)))) ∧
    IsOFS (fun {A B : Type} (_ : A → B) => True) (fun {A B : Type} (f : A → B) => Function.Bijective f) ∧
    IsOFS (fun {A B : Type} (f : A → B) => Function.Bijective f) (fun {A B : Type} (_ : A → B) => True) ∧
    IsOFS (fun {A B : Type} (f : A → B) => Function.Surjective f)
      (fun {A B : Type} (f : A → B) => Function.Injective f) ∧
    IsOFS (fun {A B : Type} (_ : A → B) => Nonempty B → Nonempty A)
      (fun {A B : Type} (f : A → B) => Function.Bijective f ∨ IsEmpty A) := by
  sorry

end OMA.S_mo_509602
