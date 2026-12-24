import OMAStatements.S_mo_266241
import Mathlib
open OMA.S_mo_266241

private lemma reach {V : Type} [DecidableEq V] (k : Bool) (g : List (Finset (Finset V))) (s t : Finset V × ℕ) : t ∈ reachable k g s ↔ ∃ cs, valid k g cs ∧ applyChoices s cs = t := by
  induction g generalizing s with
  | nil =>
    constructor
    · intro h
      exact ⟨[], trivial, (Finset.mem_singleton.mp h).symm⟩
    · rintro ⟨cs,h,e⟩
      cases cs with
      | nil => exact Finset.mem_singleton.mpr e.symm
      | cons => contradiction
  | cons A g ih =>
    constructor
    · intro h
      have take : t ∈ A.biUnion (fun B => reachable k g (s.1 ∪ B,s.2+1)) → ∃ cs, valid k (A::g) cs ∧ applyChoices s cs = t := by
        intro ht
        obtain ⟨B,hB,hr⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨cs,hc,e⟩ := (ih _).mp hr
        exact ⟨some B :: cs, ⟨hB,hc⟩,e⟩
      cases k with
      | false => exact take h
      | true =>
        rcases Finset.mem_union.mp h with ht | hr
        · exact take ht
        · obtain ⟨cs,hc,e⟩ := (ih s).mp hr
          exact ⟨none :: cs, ⟨rfl,hc⟩,e⟩
    · rintro ⟨cs,h,e⟩
      cases cs with
      | nil => contradiction
      | cons c cs =>
        cases c with
        | none =>
          obtain ⟨hk,hc⟩ := h
          subst k
          exact Finset.mem_union_right _ ((ih s).mpr ⟨cs,hc,e⟩)
        | some B =>
          obtain ⟨hb,hc⟩ := h
          have hr := (ih (s.1 ∪ B,s.2+1)).mpr ⟨cs,hc,e⟩
          cases k <;> simp [reachable, Finset.mem_biUnion, hb, hr] <;> aesop

theorem OMA.solution : type_of% @OMA.S_mo_266241.main := by
  intro V _ U g _
  constructor
  · intro n
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hp,he⟩ := Finset.mem_image.mp h
      obtain ⟨hr,ha⟩ := Finset.mem_filter.mp hp
      change a = U at ha
      change b = n at he
      subst a
      subst b
      exact (reach _ _ _ _).mp hr
    · intro h
      exact Finset.mem_image.mpr ⟨(U,n), Finset.mem_filter.mpr ⟨(reach _ _ _ _).mpr h,rfl⟩,rfl⟩
  · intro n
    constructor
    · intro h
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
      obtain ⟨cs,hc,e⟩ := (reach _ _ _ _).mp hp
      exact ⟨cs,hc,by rw [e]; exact he⟩
    · rintro ⟨cs,hc,e⟩
      exact Finset.mem_image.mpr ⟨_,(reach _ _ _ _).mpr ⟨cs,hc,rfl⟩,e⟩
