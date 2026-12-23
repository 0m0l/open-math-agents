import OMAStatements.S_mo_206579
open OMA.S_mo_206579

-- Strengthen the induction on xs: unpacking out for xs.length + n steps first peels xs, then continues
-- exactly as unpacking the seed for n steps; this replaces the separate extension lemma.
theorem OMA.solution : type_of% @OMA.S_mo_206579.main := by
  intro _ _ m xs
  suffices ∀ s o g r, pack m s xs = some (o,g,r) → (∀ n a b, unpack m s n = some (a,b) → unpack m o (xs.length + n) = some (a ++ xs, b)) ∧ o.length + r = s.length + g from
    fun s _ _ _ h => (this _ _ _ _ h).imp_left (· 0 [] s rfl)
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp [pack, Option.bind_eq_some_iff]
    intro _ _ _ _ _ _ hq _ _ he _ _
    obtain ⟨h1, h2⟩ := ih _ _ _ _ he
    obtain rfl := (m.post x).sound _ _ _ hq
    exact ⟨fun n a b hk => by simpa [add_assoc, add_comm 1] using h1 (n+1) (a ++ [x]) b (by simp [unpack, Code.undo, hk]), by simp at *; omega⟩
