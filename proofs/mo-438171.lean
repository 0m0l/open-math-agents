import OMAStatements.S_mo_438171
open OMA.S_mo_438171

-- Converse: t m is the point mass at g m = F (m mod p) + m div p, with F r = f r for r nonzero and F 0 = 0;
-- each axiom is a short simp, and the zero residue case uses nsmul_nonneg_iff.
theorem OMA.solution : type_of% @OMA.S_mo_438171.main := by
  intro n p _ hp _ _ _ _ _
  refine ⟨fun ⟨t, ht, _, hreg, hs⟩ m => let ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hs m).trans_ne one_ne_zero); ⟨b, fun a C hC hm => hreg C hC _ hm _ (by rwa [ht])⟩, fun h => ?_⟩
  choose f hf using h
  let R (m : M n) := (m · % p)
  let Q (m : M n) := (m · / p)
  let g (m : M n) := (if R m = 0 then 0 else f (R m)) + Q m
  have hd (m : M n) : R m + p • Q m = m := funext fun i => by simp [R, Q, Int.emod_add_mul_ediv]
  have hg (m a : M n) : g (m + p • a) = g m + a := by
    funext i
    simp [g, R, Q, Int.add_mul_ediv_left, hp.ne_zero, add_assoc]
  refine ⟨fun m => .single (g m) 1, fun m a b => by simp only [Finsupp.single_apply, hg, add_left_inj], by simp [g, R, Q, ← Pi.zero_def], fun C hC m hm b hb => ?_, fun _ => Finsupp.sum_single_index rfl⟩
  obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hb
  by_cases hz : R m = 0 <;> simp [g, hz]
  · rw [← hd m, hz, zero_add] at hm
    exact fun v hv => (nsmul_nonneg_iff hp.ne_zero).1 (map_nsmul v p _ ▸ hm v hv)
  · exact hf _ _ C hC (by rwa [hd])
