import OMAStatements.S_mo_340111
import Mathlib


open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340111.main) := by
  rintro (h | h)
  · have h1 := h (Discrete Bool) ⊤ ⟨true⟩
    have h2 := h1 (⊥ : Sieve (⟨false⟩ : Discrete Bool)) (by simp)
    obtain ⟨t, -, -⟩ := h2 (fun _ _ hf => False.elim hf) (by intro _ _ _ _ _ _ _ h₁; exact h₁.elim)
    exact Bool.false_ne_true (Discrete.eq_of_hom t)
  · have h1 := h (Discrete Bool) ⊤ ⟨true⟩
    let D : (OMA.S_mo_340111.fibresOfOver (⟨true⟩ : Discrete Bool)).DescentData
        (fun (i : PEmpty.{1}) => (PEmpty.elim i : (PEmpty.elim i : Discrete Bool) ⟶ ⟨false⟩)) :=
      { obj := fun i => i.elim
        hom := fun _ _ i => i.elim
        pullHom_hom := fun _ _ _ _ _ _ i => i.elim
        hom_self := fun _ _ i => i.elim
        hom_comp := fun _ _ i => i.elim }
    have := (OMA.S_mo_340111.fibresOfOver (⟨true⟩ : Discrete Bool)).isEquivalence_toDescentData
      (J := ⊤) (fun (i : PEmpty.{1}) => (PEmpty.elim i : (PEmpty.elim i : Discrete Bool) ⟶ ⟨false⟩)) (by simp)
    obtain ⟨t⟩ := ((OMA.S_mo_340111.fibresOfOver (⟨true⟩ : Discrete Bool)).toDescentData _).objPreimage D
    exact Bool.false_ne_true t.down.down
