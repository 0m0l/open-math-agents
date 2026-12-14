import OMAStatements.S_mo_411871
open OMA.S_mo_411871 Finset
theorem OMA.solution : type_of% @OMA.S_mo_411871.main := by
  refine fun n _ f _ => ⟨fun h L c a b hab => ?_, fun h P hp a b hab A hA => ?_⟩
  · refine h {{x | L x < c}, {x | c ≤ L x}} ⟨fun S hS => ?_, fun x => ?_⟩ a b hab {x | L x < c} (by simp)
    · rcases mem_insert.1 hS with rfl | hS
      exacts [.lt L c, mem_singleton.1 hS ▸ .ge L c]
    · by_cases hx : L x < c <;>
      refine ⟨if L x < c then {x | L x < c} else {x | c ≤ L x}, by simp [*]; try linarith, ?_⟩ <;>
      rintro B ⟨hB, hxB⟩ <;>
      rcases show B = {x | L x < c} ∨ B = {x | c ≤ L x} by simpa using hB with rfl | rfl <;>
      simp_all [hx] <;> try linarith
  · have hc := hp.1 A hA; clear hA; induction hc with
    | whole => exact ⟨∅, fun _ _ _ _ _ _ => .rfl⟩
    | lt L c => exact h L c a b hab
    | ge L c =>
      let ⟨D, d⟩ := h L c a b hab
      exact ⟨D, fun s t hs hst ht hu => not_lt.symm.trans ((d s t hs hst ht hu).not.trans not_lt)⟩
    | meet _ _ i j =>
      let ⟨D, d⟩ := i; let ⟨F, e⟩ := j
      exact ⟨D ∪ F, fun s t hs hst ht hu =>
        (d s t hs hst ht (fun u h => hu u (by simp [h]))).and
        (e s t hs hst ht (fun u h => hu u (by simp [h])))⟩
