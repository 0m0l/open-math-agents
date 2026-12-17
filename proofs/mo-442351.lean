import OMAStatements.S_mo_442351

open OMA.S_mo_442351

private theorem relTrans (a b c : Vertex) : ZigzagLE a b → ZigzagLE b c → ZigzagLE a c := by
  revert a b c
  decide

private theorem chainHomotopy (f g : Vertex → Vertex)
    (hf : ∀ a b, ZigzagLE a b → ZigzagLE (f a) (f b))
    (hg : ∀ a b, ZigzagLE a b → ZigzagLE (g a) (g b))
    (hfg : ∀ a, ZigzagLE (f a) (g a)) :
    HasHomotopy
      (fun _ x => ⟨f ∘ x.val, fun i j h => hf _ _ (x.property _ _ h)⟩)
      (fun _ x => ⟨g ∘ x.val, fun i j h => hg _ _ (x.property _ _ h)⟩) := by
  refine ⟨fun n x s => ⟨fun i => if s i = 0 then f (x.val i) else g (x.val i), ?_⟩,
    ?_, ?_, ?_⟩
  · intro i j hij
    have h := x.property i j hij
    by_cases hi : s i = 0 <;> by_cases hj : s j = 0
    · simpa [hi, hj] using hf _ _ h
    · simpa [hi, hj] using relTrans _ _ _ (hfg (x.val i)) (hg _ _ h)
    · have hle := s.monotone hij
      rw [hj] at hle
      exact (hi (le_antisymm hle (Fin.zero_le _))).elim
    · simpa [hi, hj] using hg _ _ h
  · intros
    rfl
  · intros
    rfl
  · intros
    apply Subtype.ext
    funext i
    simp

private def point (v : Vertex) : Chain 0 :=
  ⟨fun _ => v, fun _ _ _ => Or.inl rfl⟩

private def edge (v w : Vertex) (h : ZigzagLE v w) : Chain 1 := by
  refine ⟨fun i => if i = 0 then v else w, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [ZigzagLE]

private theorem noSection : ¬ HasTailSection := by
  rintro ⟨S, hs, hnat⟩
  let apex (v : Vertex) := (S 0 (point v)).val 0
  have ha (v : Vertex) : ZigzagLE (apex v) v := by
    have hv := congrArg (fun z : Chain 0 => z.val 0) (hs 0 (point v))
    change (S 0 (point v)).val 1 = v at hv
    exact (congrArg (ZigzagLE (apex v)) hv).mp
      ((S 0 (point v)).property 0 1 (by decide))
  have same (v w : Vertex) (h : ZigzagLE v w) : apex v = apex w := by
    have atVertex (j : Fin 2) :=
      congrArg (fun z : Chain 1 => z.val 0)
        (hnat 0 1 (OrderHom.const _ j) (edge v w h))
    have h0 := atVertex 0
    have h1 := atVertex 1
    change (S 1 (edge v w h)).val 0 = apex v at h0
    change (S 1 (edge v w h)).val 0 = apex w at h1
    exact h0.symm.trans h1
  have h01 := same 0 1 (by decide)
  have h21 := same 2 1 (by decide)
  have h23 := same 2 3 (by decide)
  have hh : apex 0 = apex 3 := h01.trans (h21.symm.trans h23)
  have impossible : ∀ a : Vertex, ¬ (ZigzagLE a 0 ∧ ZigzagLE a 3) := by decide
  exact impossible (apex 0) ⟨ha 0, hh.symm ▸ ha 3⟩

theorem OMA.solution : type_of% @OMA.S_mo_442351.main := by
  let f : Vertex → Vertex := fun v => if v = 0 then 1 else v
  let g : Vertex → Vertex := fun v => if v = 0 ∨ v = 1 then 2 else v
  have hf : ∀ a b, ZigzagLE a b → ZigzagLE (f a) (f b) := by dsimp [f]; decide
  have hg : ∀ a b, ZigzagLE a b → ZigzagLE (g a) (g b) := by dsimp [g]; decide
  have hif : ∀ a, ZigzagLE a (f a) := by dsimp [f]; decide
  have hgf : ∀ a, ZigzagLE (g a) (f a) := by dsimp [f, g]; decide
  have hgc : ∀ a, ZigzagLE (g a) 3 := by dsimp [g]; decide
  refine ⟨⟨fun _ x => ⟨f ∘ x.val, fun i j h => hf _ _ (x.property _ _ h)⟩,
    fun _ x => ⟨g ∘ x.val, fun i j h => hg _ _ (x.property _ _ h)⟩,
    ?_, ?_, ?_, ?_, ?_⟩, noSection⟩
  · unfold SequenceMap
    intros
    rfl
  · unfold SequenceMap
    intros
    rfl
  · exact chainHomotopy id f (fun _ _ h => h) hf hif
  · exact chainHomotopy g f hg hf hgf
  · exact chainHomotopy g (fun _ => 3) hg (fun _ _ _ => Or.inl rfl) hgc
