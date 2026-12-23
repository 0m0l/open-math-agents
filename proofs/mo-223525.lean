import OMAStatements.S_mo_223525
import Mathlib

namespace W251
open OMA.S_mo_223525

def ev : ℕ → Formula → Prop
  | _, .atom _ => True
  | _, .falsum => False
  | n, .imp p q => ev n p → ev n q
  | n, .conj p q => ev n p ∧ ev n q
  | n, .box p => ∀ m < n, ev m p

theorem pv (n : ℕ) (p : Formula) : propositionalValue (fun q => ev n q) p ↔ ev n p := by
  induction p with
  | atom k => exact Iff.rfl
  | falsum => exact Iff.rfl
  | imp p q hp hq => simp only [propositionalValue, ev, hp, hq]
  | conj p q hp hq => simp only [propositionalValue, ev, hp, hq]
  | box p _ => exact Iff.rfl

theorem sound {c : Bool} {p : Formula} (h : Derivable c p) : ∀ n, ev n p := by
  induction h with
  | tautology p hp => intro n; exact (pv n p).1 (hp _)
  | distribution p q => intro n h1 h2 m hm; exact h1 m hm (h2 m hm)
  | loeb p =>
    intro n h m
    induction m using Nat.strong_induction_on with
    | _ m ih => intro hm; exact h m hm (fun k hk => ih k hk (lt_trans hk hm))
  | modusPonens _ _ ih1 ih2 => intro n; exact ih1 n (ih2 n)
  | necessitation _ ih => intro n m _; exact ih m
  | coNecessitation _ _ ih => intro n; exact ih (n+1) n (Nat.lt_succ_self n)

end W251

theorem OMA.solution : type_of% @OMA.S_mo_223525.main := by
  intro Γ h
  have e0 := W251.sound h 0
  have e1 := W251.sound h 1
  simp only [OMA.S_mo_223525.Formula.equiv, OMA.S_mo_223525.Formula.neg, W251.ev] at e0 e1
  have n0 : ¬ W251.ev 0 Γ := fun g => e0.1 g (fun m hm => absurd hm (Nat.not_lt_zero m))
  have y1 : W251.ev 1 Γ := e1.2 (fun hb => n0 (hb 0 Nat.zero_lt_one))
  refine ⟨fun d => n0 (W251.sound d 0), fun d => ?_⟩
  have := W251.sound d 1
  simp only [OMA.S_mo_223525.Formula.neg, W251.ev] at this
  exact this y1
