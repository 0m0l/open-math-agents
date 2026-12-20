import OMAStatements.S_mo_180148
import Mathlib
open CategoryTheory Limits OMA.S_mo_180148

theorem OMA.solution : type_of% @OMA.S_mo_180148.main := by
  intro C _ _ A n
  refine ⟨fun h => (Nat.eq_zero_or_pos n).symm.imp_right fun e => ?_, ?_⟩
  · subst e
    have E (s : Face 0) : False := s.2.2 (s.2.1.eq_univ (α := Fin 1))
    choose d _ u using fun X => h X (fun s => (E s).elim) fun s => (E s).elim
    exact ⟨IsInitial.ofUniqueHom (fun X => Sigma.ι (fun _ => A) 0 ≫ d X) fun X f => by rw [← u X (Sigma.desc fun _ => f) fun s => (E s).elim, Sigma.ι_desc]⟩
  rintro (hn | h) X legs compat
  · let v i : Face n := ⟨{i}, by simp, fun e => by have := congr(Finset.card $e); simp at this; omega⟩
    exact ⟨Sigma.desc fun i => legs (v i) ⟨i, by simp [v]⟩, fun s i => by rw [Sigma.ι_desc]; exact compat (v i) s (Finset.singleton_subset_iff.2 i.2) _, fun m hm => Sigma.hom_ext _ _ fun i => by rw [Sigma.ι_desc]; exact hm (v i) ⟨i, _⟩⟩
  · exact ⟨Sigma.desc fun _ => h.some.to X, fun _ _ => h.some.hom_ext _ _, fun _ _ => Sigma.hom_ext _ _ fun _ => h.some.hom_ext _ _⟩
