import OMAStatements.S_mo_40866

open OMA.S_mo_40866

namespace OMA.P_mo_40866

abbrev T : Type := {l : List (Fin 2) // (1 : Fin 2) ∈ l}

lemma lex_cons_zero (u : List (Fin 2)) (hu : (1 : Fin 2) ∈ u) :
    List.Lex (· < ·) ((0 : Fin 2) :: u) u := by
  induction u with
  | nil => simp at hu
  | cons a r ih =>
    by_cases ha : a = 1
    · subst ha
      exact List.Lex.rel (by decide)
    · have ha0 : a = 0 := by omega
      subst ha0
      have hr : (1 : Fin 2) ∈ r := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h (by decide)
        · exact h
      exact List.Lex.cons (ih hr)

lemma inf_T : Infinite T := by
  refine Infinite.of_injective
    (fun n : ℕ => (⟨List.replicate n (0 : Fin 2) ++ [1], by simp⟩ : T)) ?_
  intro a b h
  have h2 := congrArg (fun x : T => x.1.length) h
  simpa using h2

def rho (e : T ≃ ℤ) : Multiplicative ℤ →* Equiv.Perm (List (Fin 2)) :=
  Equiv.Perm.ofSubtype.comp
    { toFun := fun g => e.trans ((Equiv.addRight (Multiplicative.toAdd g)).trans e.symm)
      map_one' := by ext x; simp
      map_mul' := by
        intro a b
        refine Equiv.ext fun x => ?_
        simp [Equiv.Perm.mul_apply]
        ring }

end OMA.P_mo_40866

open OMA.P_mo_40866 in
theorem OMA.solution : type_of% @OMA.S_mo_40866.main := by
  have : Infinite T := inf_T
  have : Denumerable T := Denumerable.ofEncodableOfInfinite T
  let e : T ≃ ℤ := (Denumerable.eqv T).trans Equiv.intEquivNat.symm
  refine ⟨rho e, [1], ?_⟩
  rintro ⟨u, ⟨g, hg⟩, hmin⟩
  have hw : (1 : Fin 2) ∈ ([1] : List (Fin 2)) := by simp
  have hu : (1 : Fin 2) ∈ u := by
    rw [← hg]
    simp only [rho, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun l : List (Fin 2) => (1 : Fin 2) ∈ l) _ hw]
    exact Subtype.property _
  have hu' : (1 : Fin 2) ∈ (0 : Fin 2) :: u := List.mem_cons_of_mem _ hu
  have hlex := lex_cons_zero u hu
  have hmem : ∃ h : Multiplicative ℤ, rho e h [1] = (0 : Fin 2) :: u := by
    refine ⟨Multiplicative.ofAdd (e ⟨(0 : Fin 2) :: u, hu'⟩ - e ⟨[1], hw⟩), ?_⟩
    simp only [rho, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun l : List (Fin 2) => (1 : Fin 2) ∈ l) _ hw]
    simp
  have hne : (0 : Fin 2) :: u ≠ u := fun h => by
    have := congrArg List.length h
    simp at this
  have h1 := hmin _ hmem hne
  exact lt_asymm (show u < (0 : Fin 2) :: u from h1) hlex
