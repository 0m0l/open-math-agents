import Mathlib
/-! # Non-algebraic Robinson consistency for infinite-valued Łukasiewicz logic
https://mathoverflow.net/questions/498107 -/
namespace OMA.S_mo_498107
inductive F (A : Type) where
 | atom : A → F A
 | bot : F A
 | neg : F A → F A
 | plus : F A → F A → F A
abbrev Val (A : Type) := A → Set.Icc (0:ℝ) 1
noncomputable def ev {A : Type} (v : Val A) : F A → ℝ
 | .atom a => v a
 | .bot => 0
 | .neg p => 1 - ev v p
 | .plus p q => min 1 (ev v p + ev v q)
def models {A : Type} (T : Set (F A)) : Set (Val A) := {v | ∀ p ∈ T, ev v p = 1}
theorem main : ∀ (A B C : Type) (T : Set (F (A ⊕ B))) (U : Set (F (A ⊕ C))),
 (models T).Nonempty → (models U).Nonempty →
 (¬ ∃ p : F A, (∀ v ∈ models T, ev (v ∘ Sum.inl) p = 1) ∧
 (∀ w ∈ models U, ev (w ∘ Sum.inl) p = 0)) →
 ∃ v : Val (A ⊕ (B ⊕ C)), (fun x => v (Sum.map id Sum.inl x)) ∈ models T ∧
 (fun x => v (Sum.map id Sum.inr x)) ∈ models U := by sorry
end OMA.S_mo_498107
