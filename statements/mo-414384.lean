import Mathlib

/-! # What are proofs of the consistency of the propositional calculus?
https://mathoverflow.net/questions/414384
-/
namespace OMA.S_mo_414384

inductive F where
  | atom : Nat → F
  | bot | top
  | neg : F → F
  | conj : F → F → F
  | disj : F → F → F

inductive PK : List F → List F → Prop where
  | bot : PK [.bot] []
  | top : PK [] [.top]
  | id (n : Nat) : PK [.atom n] [.atom n]
  | exL {Γ Γ' Δ : List F} : Γ.Perm Γ' → PK Γ Δ → PK Γ' Δ
  | exR {Γ Δ Δ' : List F} : Δ.Perm Δ' → PK Γ Δ → PK Γ Δ'
  | wkL {Γ Δ a} : PK Γ Δ → PK (a :: Γ) Δ
  | wkR {Γ Δ a} : PK Γ Δ → PK Γ (a :: Δ)
  | ctrL {Γ Δ a} : PK (a :: a :: Γ) Δ → PK (a :: Γ) Δ
  | ctrR {Γ Δ a} : PK Γ (a :: a :: Δ) → PK Γ (a :: Δ)
  | negL {Γ Δ a} : PK Γ (a :: Δ) → PK (.neg a :: Γ) Δ
  | negR {Γ Δ a} : PK (a :: Γ) Δ → PK Γ (.neg a :: Δ)
  | andL₁ {Γ Δ a b} : PK (a :: Γ) Δ → PK (.conj a b :: Γ) Δ
  | andL₂ {Γ Δ a b} : PK (b :: Γ) Δ → PK (.conj a b :: Γ) Δ
  | andR {Γ Δ a b} : PK Γ (a :: Δ) → PK Γ (b :: Δ) → PK Γ (.conj a b :: Δ)
  | orL {Γ Δ a b} : PK (a :: Γ) Δ → PK (b :: Γ) Δ → PK (.disj a b :: Γ) Δ
  | orR₁ {Γ Δ a b} : PK Γ (a :: Δ) → PK Γ (.disj a b :: Δ)
  | orR₂ {Γ Δ a b} : PK Γ (b :: Δ) → PK Γ (.disj a b :: Δ)
  | cut {Γ Δ Ξ Λ a} : PK Γ (a :: Δ) → PK (a :: Ξ) Λ → PK (Γ ++ Ξ) (Δ ++ Λ)

theorem main : ¬ PK [] [] := by sorry
end OMA.S_mo_414384
