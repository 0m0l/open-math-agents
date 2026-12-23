import Mathlib

namespace OMA.S_mo_320318

variable {V : Type*}

def simplex (s : Finset V) : Set (V → ℝ) :=
  {p | (∀ v, 0 ≤ p v) ∧ (∀ v, v ∉ s → p v = 0) ∧ ∑ v ∈ s, p v = 1}

def carrier (K : PreAbstractSimplicialComplex V) : Set (V → ℝ) :=
  {p | ∃ s ∈ K.faces, p ∈ simplex s}

def Realization (K : PreAbstractSimplicialComplex V) := ↥(carrier K)

-- A set is open exactly when its preimage in every closed simplex is open.
instance (priority := high) realizationTopology (K : PreAbstractSimplicialComplex V) :
    TopologicalSpace (Realization K) :=
  ⨆ s : K.faces, TopologicalSpace.coinduced
    (fun p : simplex s.val => (⟨p.val, s.val, s.property, p.property⟩ : Realization K))
    inferInstance

def subspace (K L : PreAbstractSimplicialComplex V) : Set (Realization K) :=
  {p | Subtype.val p ∈ carrier L}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def induced (f : C(X, Y)) (k : ℕ) (x : X) :
    HomotopyGroup (Fin k) X x → HomotopyGroup (Fin k) Y (f x) :=
  Quotient.map
    (fun p : GenLoop (Fin k) X x =>
      (⟨f.comp p.val, fun t ht => congrArg f (p.property t ht)⟩ : GenLoop (Fin k) Y (f x)))
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f)

def nEquiv (n : ℕ) (f : C(X, Y)) : Prop :=
  (∀ y : Y, ∃ x : X, Joined (f x) y) ∧
  (∀ x x' : X, Joined (f x) (f x') → Joined x x') ∧
  ∀ k : ℕ, 0 < k → k ≤ n → ∀ x : X, Function.Bijective (induced f k x)

theorem main : ∀ {V W : Type*} (X : PreAbstractSimplicialComplex V)
    (Y A B : PreAbstractSimplicialComplex W)
    (f : C(Realization X, Realization Y)) (n : ℕ),
    Y.faces = A.faces ∪ B.faces →
    nEquiv n (f.restrictPreimage (subspace Y A)) →
    nEquiv n (f.restrictPreimage (subspace Y B)) →
    nEquiv n (f.restrictPreimage (subspace Y A ∩ subspace Y B)) →
    nEquiv n f := by sorry

end OMA.S_mo_320318
