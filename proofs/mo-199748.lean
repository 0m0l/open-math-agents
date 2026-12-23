import OMAStatements.S_mo_199748

/-!
If s is a bisimulation equivalence, use the worlds themselves as letters, letter p being true on
the block of p: by induction on sentences related worlds satisfy the same sentences, and the
letter v separates v from every world outside its block. Conversely, if s is the modal
equivalence of some valuation, pick a sentence true at u' whose truth set is minimal (the frame is
finite); every world satisfying it is equivalent to u'. It is possible at u, hence at v.
-/

open OMA.S_mo_199748 in
theorem OMA.solution : type_of% @OMA.S_mo_199748.main := by
  intro K i R _ s
  refine ⟨fun ⟨P, _, V, e⟩ u v a h r => ?_, fun b => ⟨K, i, flip s, fun u v => ⟨fun h φ => ?_, fun h => (h (.var v)).2 (s.refl' v)⟩⟩⟩
  · obtain ⟨ψ, q, m⟩ := (InvImage.wf (Sat R V) wellFounded_lt).has_min (Sat R V · a) ⟨.neg .fls, id⟩
    have H : ∀ φ, Sat R V φ a → ∀ w, Sat R V ψ w → Sat R V φ w := fun φ h w y => by_contra fun g => m (.and ψ φ) ⟨q, h⟩ ⟨fun x z => z.1, fun z => g (z w y).2⟩
    by_contra n
    exact ((e u v).1 h (.neg (.box (.neg ψ)))).1 (fun h => h a r q) fun w y z => n ⟨w, y, (e a w).2 fun φ => ⟨(H φ · w z), not_imp_not.1 (H (.neg φ) · w z)⟩⟩
  · induction φ generalizing u v with
    | var p => exact ⟨s.trans' (s.symm' h), s.trans' h⟩
    | fls => rfl
    | neg _ i => exact not_congr (i _ _ h)
    | and _ _ i j => exact and_congr (i _ _ h) (j _ _ h)
    | box φ i => exact ⟨fun g w y => let ⟨x, z, t⟩ := b v u w (s.symm' h) y; (i _ _ t).2 (g x z), fun g w y => let ⟨x, z, t⟩ := b u v w h y; (i _ _ t).2 (g x z)⟩
