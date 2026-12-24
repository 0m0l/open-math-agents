import OMAStatements.S_mo_60829
import Mathlib

open OMA.S_mo_60829

private def splitT {V : Type*} [DecidableEq V] (E s : Finset (V × V)) (v : V) (hv : ¬ ∀ w, (v,w) ∉ E) : Trail E s v ≃ (Σ w : Outgoing s v, Trail E (s.erase (v,w.val)) w.val) where
  toFun t := match t with
    | .stop h => (hv h).elim
    | .step w h t => ⟨⟨w,h⟩,t⟩
  invFun p := .step p.1.val p.1.property p.2
  left_inv t := by cases t with
                    | stop h => exact (hv h).elim
                    | step => rfl
  right_inv p := by rcases p with ⟨⟨w,h⟩,t⟩; rfl

theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  classical
  intro V _ _ E
  constructor
  · intro s hs v
    induction h : s.card using Nat.strong_induction_on generalizing s v with
    | h n ih =>
      by_cases hv : ∀ w, (v,w) ∉ E
      · let e : Trail E s v ≃ Unit := { toFun := fun _ => (), invFun := fun _ => .stop hv, left_inv := by intro t; cases t with | stop => rfl | step w hm => exact (hv w (hs hm)).elim, right_inv := by intro u; cases u; rfl }
        exact ⟨Finite.of_equiv _ e.symm, by simpa [hv] using Nat.card_congr e⟩
      · haveI f (w : Outgoing s v) : Finite (Trail E (s.erase (v,w.val)) w.val) := (ih _ (h ▸ Finset.card_erase_lt_of_mem w.property) _ (Finset.Subset.trans (Finset.erase_subset _ _) hs) w.val rfl).1
        let e := splitT E s v hv
        exact ⟨Finite.of_equiv _ e.symm, by simpa [hv, Nat.card_sigma] using Nat.card_congr e⟩
  · rw [Finset.card_powerset]
