import OMAStatements.S_mo_355655
import Mathlib

namespace OMA.MO355655

open OMA.S_mo_355655

open OMA.S_mo_355655

theorem main' : 
    ∀ (K : Type),
    (∀ seq : Nat → Nat → K, ∃ a : K, ∀ i j, a ≠ seq i j) →
    (∀ (n : Nat) (V : Nat → Coeff K n → Prop),
      (∀ i, thin n (V i)) → (∀ i, ∃ x, ¬V i x) →
      ∃ x, ∀ i, ¬V i x) ∧
    (∀ n, ∀ S : K × Coeff K n, ∃ a : K, S.1 = a ∧ ∃ T : K × Coeff K n, T.1 ≠ a)
    := by
  intro K hK
  refine ⟨?_, ?_⟩
  · intro n
    induction n with
    | zero =>
      intro V _ hV
      refine ⟨(), fun i => ?_⟩
      obtain ⟨x, hx⟩ := hV i
      exact hx
    | succ n ih =>
      intro V hthin hV
      choose p hp using hV
      obtain ⟨xs, hxs⟩ := ih (fun i x => V i ((p i).1, x)) (fun i => (hthin i).1 (p i).1) (fun i => ⟨(p i).2, hp i⟩)
      have h2 : ∀ i, ∃ roots : Nat → K, ∀ t : K, V i (t, xs) → ∃ j, t = roots j := fun i => (hthin i).2 xs ⟨(p i).1, hxs i⟩
      choose roots hroots using h2
      obtain ⟨a, ha⟩ := hK roots
      refine ⟨(a, xs), fun i hVi => ?_⟩
      obtain ⟨j, hj⟩ := hroots i a hVi
      exact ha i j hj
  · intro n S
    obtain ⟨c, hc⟩ := hK (fun _ _ => S.1)
    exact ⟨S.1, rfl, ⟨(c, S.2), hc 0 0⟩⟩

end OMA.MO355655

theorem OMA.solution : type_of% @OMA.S_mo_355655.main := by
  exact OMA.MO355655.main'
