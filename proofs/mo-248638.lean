import OMAStatements.S_mo_248638
import Mathlib

/-!
Forward: two elements of a fibre with the same image under d are both the unique t over (m, d t1),
and any u in the target fibre has a preimage. Backward: surjectivity of the fibre map gives the
existence, injectivity gives the uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_248638.main := by
  intro M N T U f p q d comm
  constructor
  · intro h m
    constructor
    · rintro ⟨t1, h1⟩ ⟨t2, h2⟩ he
      have he' : d t1 = d t2 := congrArg Subtype.val he
      obtain ⟨t, _, ht⟩ := h m (d t1) (by rw [comm, h1])
      have e1 := ht t1 ⟨h1, rfl⟩
      have e2 := ht t2 ⟨h2, he'.symm⟩
      exact Subtype.ext (e1.trans e2.symm)
    · rintro ⟨u, hu⟩
      obtain ⟨t, ⟨ht1, ht2⟩, _⟩ := h m u hu
      exact ⟨⟨t, ht1⟩, Subtype.ext ht2⟩
  · intro h m u hu
    obtain ⟨⟨t, ht⟩, he⟩ := (h m).2 ⟨u, hu⟩
    have hdt : d t = u := congrArg Subtype.val he
    refine ⟨t, ⟨ht, hdt⟩, fun t' ht' => ?_⟩
    have key : (⟨t', ht'.1⟩ : {s // p s = m}) = ⟨t, ht⟩ :=
      (h m).1 (Subtype.ext (ht'.2.trans hdt.symm))
    exact congrArg Subtype.val key
