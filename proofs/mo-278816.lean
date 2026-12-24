import OMAStatements.S_mo_278816
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_278816

theorem OMA.solution : type_of% @OMA.S_mo_278816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      constructor
      · intro hxy
        exact (h x y hxy).symm
      · rintro (rfl | rfl) <;> simp
    · intro x y
      simp [Prod.mk.injEq, and_comm]
    · intro t u htu
      have hut : u * t = 1 := by rw [mul_comm, htu]
      refine ⟨fun p => (p.1, p.2 * u), fun q => (q.1, q.2 * t), ?_, ?_, ?_, ?_⟩
      · intro p hp
        change p.1 * (p.2 * u) = 1
        rw [← mul_assoc, hp, htu]
      · intro q hq
        change q.1 * (q.2 * t) = t
        rw [← mul_assoc, hq, one_mul]
      · rintro ⟨a, b⟩ _
        change (a, b * u * t) = (a, b)
        rw [mul_assoc, hut, mul_one]
      · rintro ⟨a, b⟩ _
        change (a, b * t * u) = (a, b)
        rw [mul_assoc, htu, mul_one]
  · intro K _
    dsimp only
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_,
      fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
    · intro h he
      exact h (congrArg Prod.snd he)
    · rintro ⟨a, b⟩
      simp
    · intro a
      simp
    · intro b
      simp
    · rintro ⟨a, b⟩
      constructor
      · rintro ⟨q, hq⟩
        exact (congrArg Prod.fst hq).symm
      · intro ha
        change a = 0 at ha
        subst a
        exact ⟨(b, 0), rfl⟩
    · intro p
      simp [Prod.mk.injEq]
    · intro p h
      exact ⟨h, h⟩
  · intro R V _ _ _ N Wm1 W0 _ hIm hKer hInj hSurj
    refine ⟨fun w => ⟨hSurj w, ?_⟩, fun v => ⟨hKer v, ?_⟩⟩
    · rintro ⟨v, rfl⟩
      exact hIm v
    · intro hv
      simpa using hInj v 0 (hv.trans N.map_zero.symm)
  · intro K _ h2 h3 Gr H F E addGr subGr smulGr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v
      simp [H, F, E, subGr, smulGr, Prod.mk.injEq, sub_eq_add_neg, ← two_mul, ← neg_add, neg_mul]
    · intro v
      simp [H, F, E, subGr, smulGr, Prod.mk.injEq, sub_eq_add_neg, ← two_mul, ← neg_add, neg_mul]
    · intro v
      simp [H, F, E, subGr, Prod.mk.injEq]
    · rintro ⟨a, ⟨b, c⟩, d⟩
      simp [H, F, E, addGr]
    · intro E' hadd hmul hHE hEF
      have hzero : E' (0, (0, 0), 0) = (0, (0, 0), 0) := by
        simpa [smulGr] using hmul 0 (0, (0, 0), 0)
      have hplus (a : K) : E' (a, (0, 0), 0) = (0, (0, 0), 0) := by
        have h := hHE (a, (0, 0), 0)
        simp only [H, subGr, smulGr, neg_zero] at h
        have ha := congrArg (fun v : Gr => v.1) h
        have hb := congrArg (fun v : Gr => v.2.1.1) h
        have hc := congrArg (fun v : Gr => v.2.1.2) h
        have hd := congrArg (fun v : Gr => v.2.2) h
        dsimp only at ha hb hc hd
        have ha' : (E' (a, (0, 0), 0)).1 = 0 := h2 _ (by linear_combination -ha)
        have hb' : (E' (a, (0, 0), 0)).2.1.1 = 0 := h3 _ (by linear_combination -hb)
        have hc' : (E' (a, (0, 0), 0)).2.1.2 = 0 := h3 _ (by linear_combination -hc)
        have hd' : (E' (a, (0, 0), 0)).2.2 = 0 := h2 _ (h2 _ (by linear_combination -hd))
        exact Prod.ext ha' (Prod.ext (Prod.ext hb' hc') hd')
      have hmid (b c : K) : E' (0, (b, c), 0) = (0, (0, 0), 0) := by
        have h := hHE (0, (b, c), 0)
        simp only [H, subGr, smulGr, neg_zero, hzero] at h
        have ha := congrArg (fun v : Gr => v.1) h
        have hb := congrArg (fun v : Gr => v.2.1.1) h
        have hc := congrArg (fun v : Gr => v.2.1.2) h
        have hd := congrArg (fun v : Gr => v.2.2) h
        dsimp only at ha hb hc hd
        have ha' : (E' (0, (b, c), 0)).1 = 0 := by linear_combination -ha
        have hb' : (E' (0, (b, c), 0)).2.1.1 = 0 := h2 _ (by linear_combination -hb)
        have hc' : (E' (0, (b, c), 0)).2.1.2 = 0 := h2 _ (by linear_combination -hc)
        have hd' : (E' (0, (b, c), 0)).2.2 = 0 := h3 _ (by linear_combination -hd)
        exact Prod.ext ha' (Prod.ext (Prod.ext hb' hc') hd')
      have hminus (d : K) : E' (0, (0, 0), d) = (d, (0, 0), 0) := by
        simpa [H, F, subGr, hplus] using hEF (d, (0, 0), 0)
      rintro ⟨a, ⟨b, c⟩, d⟩
      have hv : addGr (addGr (a, (0, 0), 0) (0, (b, c), 0)) (0, (0, 0), d) =
          (a, (b, c), d) := by simp [addGr]
      calc
        E' (a, (b, c), d) = E' (addGr (addGr (a, (0, 0), 0) (0, (b, c), 0))
            (0, (0, 0), d)) := congrArg E' hv.symm
        _ = E (a, (b, c), d) := by rw [hadd, hadd, hplus, hmid, hminus]; simp [addGr, E]
