import Mathlib

namespace OMA.S_mo_136745

open FirstOrder FirstOrder.Language Cardinal

universe u

variable {L : FirstOrder.Language.{u, u}}

def StableAt (T : L.Theory) (κ : Cardinal.{u}) : Prop :=
  ∀ (M : Theory.ModelType.{u, u, u} T) (A : Set M), #A ≤ κ →
    letI := constantsOn.structure (Subtype.val : A → M)
    #((L[[A]].completeTheory M).CompleteType Unit) ≤ κ

def SaturatedAt (L : FirstOrder.Language.{u, u}) (M : Type u)
    [L.Structure M] [Nonempty M] (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Set M), #A < κ →
    letI := constantsOn.structure (Subtype.val : A → M)
    (L[[A]].completeTheory M).realizedTypes M Unit = Set.univ

def Indiscernible (L : FirstOrder.Language.{u, u}) {M I : Type u}
    [L.Structure M] [LinearOrder I] (a : I → M) : Prop :=
  Function.Injective a ∧
  ∀ (n : ℕ) (s t : Fin n ↪o I) (φ : L.Formula (Fin n)),
    φ.Realize (a ∘ s) ↔ φ.Realize (a ∘ t)

def GeneratesSkolemHull (L : FirstOrder.Language.{u, u}) {M : Type u}
    [L.Structure M] (A : Set M) : Prop :=
  ∃ f : ∀ n : ℕ, L.Formula (Option (Fin n)) → (Fin n → M) → M,
    (∀ (n : ℕ) (φ : L.Formula (Option (Fin n))) (v : Fin n → M),
      (∃ x : M, φ.Realize (fun i => i.elim x v)) →
        φ.Realize (fun i => i.elim (f n φ v) v)) ∧
    ∀ S : L.Substructure M, A ⊆ S →
      (∀ n φ (v : Fin n → M), (∀ i, v i ∈ S) → f n φ v ∈ S) → S = ⊤

theorem main : ∀ (L : FirstOrder.Language.{u, u}) (T : L.Theory) (κ : Cardinal.{u}),
    T.IsComplete → ℵ₀ ≤ κ → κ.ord.cof < κ → StableAt T κ →
    ∃ (M : Theory.ModelType.{u, u, u} T) (γ : Ordinal.{u}) (a : γ.ToType → M),
      SaturatedAt L M κ ∧ γ.card < κ ∧ Indiscernible L a ∧
      GeneratesSkolemHull L (Set.range a) := by sorry

end OMA.S_mo_136745
