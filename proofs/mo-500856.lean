import OMAStatements.S_mo_500856
import Mathlib

-- Problem: mo-500856
-- Upstream: https://mathoverflow.net/questions/500856
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_500856 Denumerable Encodable Nat.Partrec

namespace OMA.Aux_mo_500856

lemma indexFamily (s : ℕ → ℕ →. ℕ) (hs : Partrec₂ s) :
    ∃ i : ℕ → ℕ, Computable i ∧ ∀ n, program (i n) = s n := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec₂.unpaired'.mpr hs)
  refine ⟨fun n => encode (c.curry n),
    (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)).to_comp, ?_⟩
  intro n
  funext x
  simp [program, Code.eval_curry, hc, Nat.unpaired]

lemma universal : Partrec₂ program :=
  Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd

end OMA.Aux_mo_500856

open OMA.Aux_mo_500856

theorem OMA.solution : type_of% @OMA.S_mo_500856.main := by
  intro A B hA _
  constructor
  · rintro ⟨ρ, hr, ht⟩ P ⟨s, hs, hp⟩
    obtain ⟨i, hi, he⟩ := indexFamily s hs
    refine ⟨fun n x => (ρ (i n)).bind fun d => program d x, ?_, ?_⟩
    · exact Partrec.bind (g := fun p : ℕ × ℕ => fun d => program d p.2)
        (hr.comp (hi.comp Computable.fst))
        (universal.comp Computable.snd (Computable.snd.comp Computable.fst))
    intro n hn
    obtain ⟨ha, sub⟩ := hp n hn
    rw [← he n] at ha sub
    obtain ⟨d, hd, hb, hsub⟩ := ht (i n) ha
    simpa only [Part.eq_some_iff.mpr hd, Part.bind_some] using And.intro hb (hsub.trans sub)
  · intro H
    let P : ℕ → Set ℕ := fun e => {y | Terminates A (program e) ∧ y ∈ Results A (program e)}
    have hp : BelowConstant P A := by
      refine ⟨program, universal, ?_⟩
      rintro e ⟨_, ht, _⟩
      exact ⟨ht, fun _ hy => ⟨ht, hy⟩⟩
    obtain ⟨s, hs, hb⟩ := H P hp
    obtain ⟨i, hi, he⟩ := indexFamily s hs
    refine ⟨fun e => Part.some (i e), hi.partrec, ?_⟩
    intro e ht
    obtain ⟨f, hf⟩ := hA
    obtain ⟨y, hy⟩ := ht f hf
    obtain ⟨htb, sub⟩ := hb e ⟨y, ht, f, hf, hy⟩
    refine ⟨i e, Part.mem_some _, ?_⟩
    rw [he]
    exact ⟨htb, fun _ hz => (sub hz).2⟩
