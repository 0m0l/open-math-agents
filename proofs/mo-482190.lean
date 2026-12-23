import OMAStatements.S_mo_482190
open OMA.S_mo_482190

-- Sections pull back by composing with f; each separation property of a very ample
-- power then transfers by composing the separating section with f.
theorem OMA.solution : type_of% @OMA.S_mo_482190.main := by
  intro m n X Y A _ _ _ _ _ _ _ _ _ _ L f e d J P
  have S {k s} (h : IsSection L k s) : IsSection P k (s · ∘ f) :=
    ⟨fun i x a => (h.1 i _ a).comp x (d x), fun i j x => h.2 i j _⟩
  have V k (h : VeryAmplePower L k) : VeryAmplePower P k :=
    ⟨fun i x a => let ⟨s, b, c⟩ := h.1 i _ a; ⟨_, S b, c⟩,
     fun i j x y a b c => let ⟨s, u, v⟩ := h.2.1 i j _ _ a b (e.injective.ne c); ⟨_, S u, v⟩,
     fun i x a v c => let ⟨s, u, w, z⟩ := h.2.2 i _ a _ (by simpa using (J x).ne c);
      ⟨_, S u, w, (mfderiv_comp_apply _ (u.1 i _ a) (d x) _).trans_ne z⟩⟩
  exact ⟨@S, V, fun ⟨k, a, h⟩ => ⟨k, a, V k h⟩⟩
