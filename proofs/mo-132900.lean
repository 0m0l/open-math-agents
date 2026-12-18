import OMAStatements.S_mo_132900
import Mathlib

open CategoryTheory OMA.S_mo_132900

lemma OMA.post_bij_132900 {U : Type*} [Category U] {A B B' : U} (u : B ⟶ B') [IsIso u] :
    Function.Bijective (fun h : A ⟶ B => h ≫ u) := by
  constructor
  · intro h1 h2 e
    exact (cancel_mono u).mp e
  · intro k
    exact ⟨k ≫ inv u, by simp⟩

lemma OMA.detect_132900 {C : Type*} [Category C] {I : Type*} (P : I → C)
    (U : I → Type*) [∀ i, Category (U i)] (r : ∀ i, C ⥤ U i)
    (hr : ∀ i (X : C), Function.Bijective (fun g : P i ⟶ X => (r i).map g))
    {X Y : C} (f : X ⟶ Y) (hf : ∀ i, IsIso ((r i).map f)) (i : I) :
    Function.Bijective (fun g : P i ⟶ X => g ≫ f) := by
  have h1 : (fun g : P i ⟶ Y => (r i).map g) ∘ (fun g : P i ⟶ X => g ≫ f) =
      (fun h => h ≫ (r i).map f) ∘ (fun g : P i ⟶ X => (r i).map g) := by
    funext g; simp
  have h2 : Function.Bijective ((fun h => h ≫ (r i).map f) ∘ (fun g : P i ⟶ X => (r i).map g)) :=
    (OMA.post_bij_132900 ((r i).map f)).comp (hr i X)
  rw [← h1] at h2
  exact (Function.Bijective.of_comp_iff' (hr i Y) _).mp h2

theorem OMA.solution : type_of% @OMA.S_mo_132900.main := by
  intro C D _ _ I J P Q hp hq U V _ _ r s hr hs F G a hu hc
  have hunit : ∀ X, IsIso (a.unit.app X) := fun X =>
    hp _ (OMA.detect_132900 P U r hr _ (fun i => hu i X))
  have hcounit : ∀ Y, IsIso (a.counit.app Y) := fun Y =>
    hq _ (OMA.detect_132900 Q V s hs _ (fun j => hc j Y))
  exact a.toEquivalence.isEquivalence_functor
