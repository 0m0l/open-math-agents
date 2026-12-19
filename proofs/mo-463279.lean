import OMAStatements.S_mo_463279
import Mathlib

def OMA.freeEquiv (X : Type) (A : OMA.S_mo_463279.Act) :
    OMA.S_mo_463279.Map (OMA.S_mo_463279.Free X) A ≃ (X → A.X) where
  toFun f := fun x => f.1 (true, x)
  invFun g := ⟨fun t => if t.1 then g t.2 else A.p (g t.2), by
    intro t
    show (if (false : Bool) then g t.2 else A.p (g t.2)) = A.p (if t.1 then g t.2 else A.p (g t.2))
    cases t.1 <;> simp [A.idem]⟩
  left_inv f := by
    apply Subtype.ext
    funext t
    obtain ⟨b, x⟩ := t
    cases b
    · have h := f.2 (true, x)
      show A.p (f.1 (true, x)) = f.1 (false, x)
      rw [← h]; rfl
    · rfl
  right_inv g := rfl

theorem OMA.solution : type_of% @OMA.S_mo_463279.main := by
  refine ⟨fun X A => ⟨OMA.freeEquiv X A⟩, fun X Y => ⟨?_⟩, ?_, ?_⟩
  · exact (Equiv.arrowCongr (Equiv.prodComm Bool X) (Equiv.refl Y)).trans (Equiv.curry X Bool Y)
  · intro h
    obtain ⟨u⟩ := h (OMA.S_mo_463279.Free Unit)
    have e1 := u.uniq ⟨id, fun _ => rfl⟩
    have e2 := u.uniq ⟨fun _ => (false, ()), fun _ => rfl⟩
    have := congrArg (fun f => f.1 (true, ())) (e1.trans e2.symm)
    exact Bool.noConfusion (congrArg Prod.fst this : (true : Bool) = false)
  · intro Ω hΩ ⟨eΩ⟩
    obtain ⟨eS⟩ := hΩ (OMA.S_mo_463279.Free Unit)
    let e : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) ≃ Set Unit :=
      eS.symm.trans ((OMA.freeEquiv Unit Ω).trans ((Equiv.funUnique Unit Ω.X).trans eΩ))
    let a : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) := ⟨∅, fun _ h => h.elim⟩
    let b : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) :=
      ⟨{t : Bool × Unit | t.1 = false}, fun _ _ => rfl⟩
    let c : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) := ⟨Set.univ, fun _ _ => trivial⟩
    have key : ∀ s : Set Unit, s = ∅ ∨ s = Set.univ := by
      intro s
      by_cases h : () ∈ s
      · right; ext x; cases x; simpa using h
      · left; ext x; cases x; simpa using h
    have hab : a ≠ b := by
      intro h
      have := congrArg (fun s : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) => ((false, ()) : Bool × Unit) ∈ s.1) h
      exact this.mpr rfl
    have hac : a ≠ c := by
      intro h
      have := congrArg (fun s : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) => ((false, ()) : Bool × Unit) ∈ s.1) h
      exact this.mpr trivial
    have hbc : b ≠ c := by
      intro h
      have := congrArg (fun s : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) => ((true, ()) : Bool × Unit) ∈ s.1) h
      exact Bool.noConfusion (this.mpr trivial : (true : Bool) = false)
    rcases key (e a) with ha | ha <;> rcases key (e b) with hb | hb <;>
      rcases key (e c) with hc | hc
    all_goals first
      | exact hab (e.injective (ha.trans hb.symm))
      | exact hac (e.injective (ha.trans hc.symm))
      | exact hbc (e.injective (hb.trans hc.symm))
