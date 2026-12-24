import OMAStatements.S_mo_331197

open OMA.S_mo_331197

theorem OMA.solution : type_of% @OMA.S_mo_331197.main := by
  classical
  have lift {A B X Y : Type} {i : A → B} {p : X → Y}
      (hi : Function.Injective i) (hp : Function.Surjective p) : HasLLP i p := by
    intro u v comm
    have point (b : B) : ∃ x : X, p x = v b ∧ ∀ a, i a = b → x = u a := by
      by_cases h : ∃ a, i a = b
      · obtain ⟨a, rfl⟩ := h
        exact ⟨u a, congrFun comm a, fun a' e => congrArg u (hi e.symm)⟩
      · obtain ⟨x, hx⟩ := hp (v b)
        exact ⟨x, hx, fun a e => (h ⟨a, e⟩).elim⟩
    exact ⟨fun b => (point b).choose,
      funext fun a => (point (i a)).choose_spec.2 a rfl,
      funext fun b => (point b).choose_spec.1⟩
  have factor (X Y : Type) (f : X → Y) :
      ∃ (Z : Type) (i : X → Z) (p : Z → Y),
        Function.Injective i ∧ Function.Surjective p ∧ p ∘ i = f := by
    exact ⟨X ⊕ Y, Sum.inl, Sum.elim f id, fun _ _ => Sum.inl.inj,
      fun y => ⟨Sum.inr y, rfl⟩, rfl⟩
  refine ⟨?_, ?_, factor⟩
  · intro A B i
    refine ⟨fun hi _ _ _ hp => lift hi hp, ?_⟩
    intro h
    obtain ⟨Z, j, q, hj, hq, eq⟩ := factor A B i
    obtain ⟨l, hl, _⟩ := h Z B q hq j id eq
    intro a b e
    apply hj
    rw [← hl]
    exact congrArg l e
  · intro X Y p
    refine ⟨fun hp _ _ _ hi => lift hi hp, ?_⟩
    intro h
    obtain ⟨Z, j, q, hj, hq, eq⟩ := factor X Y p
    obtain ⟨l, _, hl⟩ := h X Z j hj id q eq.symm
    intro y
    obtain ⟨z, rfl⟩ := hq y
    exact ⟨l z, congrFun hl z⟩
