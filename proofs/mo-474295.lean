import OMAStatements.S_mo_474295
import Mathlib

-- Problem: mo-474295
-- Upstream: https://mathoverflow.net/questions/474295
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_474295

open OMA.S_mo_474295

def single (x p : List Bool) : Part (List Bool) :=
  ((if p = [] then some x else none : Option (List Bool)) : Part (List Bool))

lemma machine (f : Set ℕ → List Bool) :
    OraclePrefixMachine (fun A => single (f A)) := by
  intro A
  constructor
  · apply Partrec.recursiveIn
    apply Computable.ofOption
    apply Primrec.to_comp
    exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
      (Primrec.const _) (Primrec.const _)
  · intro p q hp hq _
    have empty : ∀ r, (single (f A) r).Dom → r = [] := by
      intro r hr
      by_contra h
      simp [single, h] at hr
    exact (empty p hp).trans (empty q hq).symm

end OMA.Aux_mo_474295

open OMA.Aux_mo_474295 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474295.main) := by
  classical
  rintro ⟨⟨U, _, opt⟩, _⟩
  let val (A : Set ℕ) (p : List Bool) :=
    if h : (U A p).Dom then (U A p).get h else []
  have miss (A : Set ℕ) : ∃ x, x ∉ val A '' {p | p.length ≤ sSup A} :=
    ((List.finite_length_le Bool (sSup A)).image (val A)).exists_notMem
  choose f hf using miss
  obtain ⟨c, hc⟩ := opt _ (machine f)
  obtain ⟨q, hq, hl⟩ := hc {c} [] (f {c}) (by simp [single])
  apply hf {c}
  refine ⟨q, by simpa using hl, ?_⟩
  obtain ⟨h, he⟩ := hq
  simpa [val, h] using he
