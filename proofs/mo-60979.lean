import OMAStatements.S_mo_60979
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_60979.main := by
  intro K _
  have part1 : ∀ f : OMA.S_mo_60979.Model K → K,
      (∀ (W V : OMA.S_mo_60979.Model K) (C : WeierstrassCurve.VariableChange K),
        C • W.val = V.val → f W = f V) ↔
      ∃! g : OMA.S_mo_60979.Classes K → K, ∀ W, g (OMA.S_mo_60979.classOf W) = f W := by
    intro f
    constructor
    · intro hf
      refine ⟨Quotient.lift f (fun W V ⟨C, h⟩ => hf W V C h), fun W => rfl, fun g hg => ?_⟩
      funext q
      induction q using Quotient.ind with
      | _ W => exact hg W
    · rintro ⟨g, hg, -⟩ W V C h
      rw [← hg W, ← hg V]
      congr 1
      exact Quotient.sound ⟨C, h⟩
  refine ⟨part1, (part1 _).mp ?_⟩
  rintro ⟨W, hW⟩ ⟨V, hV⟩ C h
  simp only at h
  subst h
  unfold OMA.S_mo_60979.jValue
  exact (WeierstrassCurve.variableChange_j W C).symm
