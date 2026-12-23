import OMAStatements.S_mo_285625
-- Backward: z is 1 on all of s (ZMod 2 case check by decide), which gives both parts at once.

theorem OMA.solution : type_of% @OMA.S_mo_285625.main := by
  intro V _ C hC s ⟨i, hi⟩
  have F : ∀ a b : ZMod 2, b ≠ 0 → (a = b ∨ a + b = 0) → a = 1 := by decide
  refine ⟨fun ⟨h, h'⟩ => ⟨fun j => if j ∈ s then 1 else 0, fun e => by simpa [hi] using congrFun e i, fun j hj => have e : j ∈ s := by_contra fun e => hj (if_neg e); ⟨e, h' _ (Finset.erase_ssubset e)⟩, fun j hj k hk _ => by simp [hj, hk]; rfl, fun e => (h e).elim⟩, fun ⟨z, hz, hs, hc, hn⟩ => ?_⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hz
  have key (j) (hj : j ∈ s) : z j = 1 := F _ _ hk (if e : j = k then .inl (congrArg z e) else .inr (hc j hj k (hs k hk).1 e))
  exact ⟨fun e => hn e (funext fun j => by split_ifs with h; exacts [key j h, by_contra fun e => h (hs j e).1]), fun t ht => let ⟨j, hjs, hjt⟩ := Finset.exists_of_ssubset ht; hC (hs j (by simp [key j hjs])).2 (Finset.subset_erase.2 ⟨ht.le, hjt⟩)⟩
