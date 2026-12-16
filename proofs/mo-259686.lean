import OMAStatements.S_mo_259686
import Mathlib

/-- Empty index type forces X nonempty, a two-point index with a characteristic map forces X subsingleton; conversely for a one-point X everything is determined by the value at the point. -/
theorem OMA.solution : type_of% @OMA.S_mo_259686.main := by
  intro X
  constructor
  · intro h
    have hne : Nonempty X := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      obtain ⟨p, _⟩ := (h Empty (fun _ => Unit)).2 (fun x => isEmptyElim x)
      exact p.1.elim
    refine ⟨hne, ⟨fun a b => ?_⟩⟩
    classical
    obtain ⟨p, hp⟩ := (h Bool (fun _ => Unit)).2 (fun x => ⟨decide (x = a), ()⟩)
    have ha := congrArg Sigma.fst (congrFun hp a)
    have hb := congrArg Sigma.fst (congrFun hp b)
    simp only at ha hb
    rw [ha] at hb
    have hba : b = a := by simpa using hb
    exact hba.symm
  · rintro ⟨⟨a⟩, hs⟩ ι Y
    constructor
    · rintro ⟨i, f⟩ ⟨j, g⟩ hfg
      have h1 := congrFun hfg a
      simp only at h1
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h1
      have h3 := eq_of_heq h2
      congr 1
      funext x
      rw [Subsingleton.elim x a]
      exact h3
    · intro f
      refine ⟨⟨(f a).1, fun _ => (f a).2⟩, ?_⟩
      funext x
      rw [Subsingleton.elim x a]
