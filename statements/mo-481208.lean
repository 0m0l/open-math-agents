import Mathlib

/-!
# Necessity of closedness for definable Whitney stratification
Source: https://mathoverflow.net/questions/481208

Reduction of the arbitrary-domain theorem to the closed-domain theorem (4.8).
The unary tests can require connected definable locally closed C^p manifolds,
ordered-pair tests the frontier and Whitney conditions. The map test sees the
graph on one source stratum and a target stratum (e.g. surjective submersion).
-/
namespace OMA.S_mo_481208

abbrev Space (m : ℕ) := Fin m → ℝ

def GraphOn {X Y : Type*} (f : X → Y) (s : Set X) : Set (X × Y) :=
  {p | p.1 ∈ s ∧ p.2 = f p.1}

def Strat {X : Type*} (A : Set X) (C : Set (Set X)) (P : Set X → Prop)
    (W : Set X → Set X → Prop) (adapt : Set (Set X)) : Prop :=
  C.Finite ∧ ⋃₀ C = A ∧ (∀ s ∈ C, s.Nonempty ∧ P s) ∧
  (∀ s ∈ C, ∀ t ∈ C, s ≠ t → Disjoint s t ∧ W s t) ∧
  (∀ s ∈ C, ∀ a ∈ adapt, s ⊆ a ∨ Disjoint s a)

def HasStrat {X Y : Type*} (A : Set X) (f : X → Y) (P : Set X → Prop)
    (W : Set X → Set X → Prop) (Q : Set Y → Prop) (V : Set Y → Set Y → Prop)
    (M : Set (X × Y) → Set Y → Prop) (U : Set (Set X)) (T : Set (Set Y)) : Prop :=
  ∃ C D, Strat A C P W U ∧ Strat Set.univ D Q V T ∧
    ∀ s ∈ C, ∃ t ∈ D, M (GraphOn f s) t

theorem main : ∀ (m n : ℕ) (DX : Set (Space m) → Prop) (DY : Set (Space n) → Prop)
    (DG : Set (Space m × Space n) → Prop),
    DX Set.univ → (∀ A f, DG (GraphOn f A) → DX A) →
    (∀ A, DX A → DG (Aᶜ ×ˢ ({0} : Set (Space n)))) →
    (∀ g h, DG g → DG h → DG (g ∪ h)) →
    ∀ (P : Set (Space m) → Prop) (W : Set (Space m) → Set (Space m) → Prop)
    (Q : Set (Space n) → Prop) (V : Set (Space n) → Set (Space n) → Prop)
    (M : Set (Space m × Space n) → Set (Space n) → Prop),
    (∀ A f (U : Set (Set (Space m))) (T : Set (Set (Space n))), IsClosed A → DX A → DG (GraphOn f A) →
      U.Finite → (∀ a ∈ U, DX a) → T.Finite → (∀ b ∈ T, DY b) →
      HasStrat A f P W Q V M U T) →
    ∀ A f (U : Set (Set (Space m))) (T : Set (Set (Space n))), DG (GraphOn f A) → U.Finite → (∀ a ∈ U, DX a) →
      T.Finite → (∀ b ∈ T, DY b) → HasStrat A f P W Q V M U T := by
  sorry

end OMA.S_mo_481208
