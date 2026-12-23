import OMAStatements.S_mo_281899
import Mathlib

-- Problem: mo-281899
-- Upstream: https://mathoverflow.net/questions/281899
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_281899

namespace OMA.Aux_mo_281899

def weyl : BuildingAction (Int × Bool) Int where
  one := (0, false)
  mul := affMul
  inv := affInv
  act := affAct
  mul_assoc := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    cases b <;> cases d <;> cases f <;> simp [affMul] <;> omega
  one_mul := by
    rintro ⟨a, b⟩
    cases b <;> simp [affMul]
  mul_left_inv := by
    rintro ⟨a, b⟩
    cases b <;> simp [affMul, affInv]
  act_one := by simp [affAct]
  act_mul := by
    rintro ⟨a, b⟩ ⟨c, d⟩ x
    cases b <;> cases d <;> simp [affAct, affMul] <;> omega

theorem depth {r : Int} {a b : Option Int} (ha : leVal (some r) a)
    (hab : leVal a b) : leVal (some r) b := by
  cases a <;> cases b <;> simp [leVal] at *
  omega

end OMA.Aux_mo_281899

open OMA.Aux_mo_281899

theorem OMA.solution : type_of% @OMA.S_mo_281899.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro G B H C A D f m he
    refine ⟨?_, ?_, ?_⟩
    · exact fun x g hx => (he g x).symm.trans (congrArg m hx)
    · rintro F g hg _ ⟨x, hx, rfl⟩
      exact (he g x).symm.trans (congrArg m (hg x hx))
    · exact fun _ _ _ h hg x hx => hg x (h x hx)
  · intro G B H C J D A A' A'' f k m n hm hn g x
    exact (congrArg n (hm g x)).trans (hn (f g) (m x))
  · rintro G B H C K L A D f m k l e e' b he hb hk x g ⟨hx, hg⟩
    exact ⟨(he g x).symm.trans (congrArg m hx), (hk g).trans ((congrArg b hg).trans hb)⟩
  · intro U V r
    refine ⟨?_, V.val_add_ge r, ?_⟩
    · simp [mpSub, V.val_zero, leVal]
    · intro u hu
      simpa only [mpSub, V.val_neg] using hu
  · intro U V r s u hrs hu
    exact depth (a := some s) hrs hu
  · intro U T V W f r u hf hu
    exact depth hu (hf u)
  · refine ⟨weyl, rfl, rfl, rfl, rfl, ?_, ?_, ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩,
      fun _ _ => rfl⟩
    · rintro ⟨a, b⟩
      cases b <;> simp [ptStab, weyl, affAct]
    · intro p
      constructor
      · intro h
        have h0 : affAct p 0 = 0 := h 0 (.inl rfl)
        have h1 : affAct p 1 = 1 := h 1 (.inr rfl)
        rcases p with ⟨a, b⟩
        cases b <;> simp [affAct] at h0 h1 ⊢ <;> omega
      · rintro rfl x _
        exact weyl.act_one x
  · intro G B H C T A D f m c he
    refine ⟨fun g x => congrArg (fun y => (y, c)) (he g x), ?_⟩
    intro y h
    simp [ptStab, enlargedAction]
