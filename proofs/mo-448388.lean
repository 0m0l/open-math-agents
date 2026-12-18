import OMAStatements.S_mo_448388

-- T is LinearEquiv.arrowCongr g h, so most clauses are one simp; the descent law is checked
-- after scaling by c and rewriting with the cocycle of g, and the last clause cancels s in c s = s.
theorem OMA.solution : type_of% @OMA.S_mo_448388.main := fun K X _ I W V _ _ _ _ c g h gg hh gc hc =>
  ⟨fun x i j => (g x i j).arrowCongr (h x i j), by simp, fun x i f => by ext; simp [gg, hh],
   fun x i j k f => by ext u; rw [← (g x i k).apply_symm_apply u, ← smul_right_inj (c x i j k).ne_zero, ← map_smul, ← gc]; simp [hc],
   fun s => ⟨fun hs x i j w => by simp [← hs x i j], fun hs x i j => by ext; simp [← hs]⟩,
   fun s hs x i j k hn => by_contra fun hz => hn (Units.ext (smul_left_injective K hz (by simpa [hs] using (hc x i j k (s x k)).symm)))⟩
