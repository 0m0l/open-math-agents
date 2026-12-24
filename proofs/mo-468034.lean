import OMAStatements.S_mo_468034
import Mathlib

open OMA.S_mo_468034

theorem OMA.solution : type_of% @OMA.S_mo_468034.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y G inst strict ox oy K H L hv hs hart hk hw
    have diff (D : Y) (f g : G) : oy D (f / g) = oy D f - oy D g := by
      have h := hv D (f / g) g
      rw [div_mul_cancel] at h
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      refine ⟨v / u, fun D => ?_⟩
      rw [diff]
      dsimp only
      omega
    · obtain ⟨w, ⟨f, hf⟩, hw⟩ := hw
      refine ⟨fun D => w D - H D, ?_, f, fun D => ?_⟩
      · rintro _ ⟨P, rfl⟩
        exact sub_eq_zero.mpr ((hw P).trans (hk P).symm)
      · rw [← hf D]
        dsimp only
        omega
    · rintro A B ha hb ⟨f, hf⟩ ⟨g, hg⟩
      have hz : ∀ D, oy D (f / g) = 0 := by
        apply hart
        intro P
        rw [← hs, diff, ← hf, ← hg, ha _ ⟨P, rfl⟩, hb _ ⟨P, rfl⟩, sub_self]
      funext D
      have h := hz D
      rw [diff, ← hf, ← hg] at h
      omega
  · intro R inst d hd ω u h
    let z : Fin d := ⟨0, hd⟩
    let F (s : Finset (Fin d)) (j : Fin d) :=
      if j ∈ s then blowupPullback u j else stdBasis d j
    have aux (s : Finset (Fin d)) (hz : z ∉ s) :
        ω (F s) = u z ^ s.card * ω (stdBasis d) := by
      induction s using Finset.induction_on with
      | empty => simp [F]
      | @insert i s hi ih =>
        have iz : i ≠ z := by
          rintro rfl
          exact hz (Finset.mem_insert_self _ _)
        have iv : i.val ≠ 0 := fun e => iz (Fin.ext e)
        have zs : z ∉ s := fun e => hz (Finset.mem_insert_of_mem e)
        have step : F (insert i s) = updateSlot (F s) i
            (vecAdd (vecSmul (u i) (stdBasis d z)) (vecSmul (u z) (stdBasis d i))) := by
          funext j
          by_cases e : j = i
          · subst j
            simp [F, updateSlot, blowupPullback, iv, z]
          · simp [F, updateSlot, e]
        have van : ω (updateSlot (F s) i (stdBasis d z)) = 0 := by
          apply h.2.2 _ i z iz
          simp [updateSlot, iz.symm, F, zs]
        have same : updateSlot (F s) i (stdBasis d i) = F s := by
          funext j
          by_cases e : j = i
          · subst j
            simp [updateSlot, F, hi]
          · simp [updateSlot, e]
        rw [step, h.1, h.2.1, h.2.1, van, same, ih zs, Finset.card_insert_of_notMem hi,
          pow_succ', mul_zero, zero_add, mul_assoc]
    have full : F (Finset.univ.erase z) = blowupPullback u := by
      funext j
      by_cases e : j = z
      · subst j
        simp [F, blowupPullback, z]
      · simp [F, e]
    have res := aux (Finset.univ.erase z) (Finset.notMem_erase _ _)
    rw [full, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
      Fintype.card_fin] at res
    exact res
  · rintro R M N instR instN act actN η hzero ⟨hl, hr, ha⟩ ⟨g, hg⟩ x y
    obtain ⟨r, rfl⟩ := hg x
    obtain ⟨s, rfl⟩ := hg y
    rw [hl, hr, ha, hzero, hzero]
