import OMAStatements.S_mo_117083

open OMA.S_mo_117083

theorem OMA.solution : type_of% @OMA.S_mo_117083.main := by
  intro X H _ _ _ eval k hk hkk f V A
  have hA : ∀ (h : V) x, A h x = inner ℝ (k (f x)) (h : H) := by
    intro h x
    show eval (h : H) (f x) = _
    exact hk _ _
  have hmem : ∀ x, k (f x) ∈ V := fun x =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)
  refine ⟨?_, inferInstance, fun x => ⟨k (f x), hmem x⟩, fun x => rfl, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    rw [LinearMap.mem_ker] at ha
    have h0 : ∀ x, inner ℝ (k (f x)) (a : H) = 0 := by
      intro x
      rw [← hA a x, ha]
      rfl
    have hle : V ≤ (ℝ ∙ (a : H))ᗮ := by
      apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left).2 (h0 x)
    have h1 := (Submodule.mem_orthogonal_singleton_iff_inner_left).1 (hle a.2)
    have h2 : (a : H) = 0 := inner_self_eq_zero.1 h1
    exact Subtype.ext h2
  · intro x y
    show eval (k (f x)) (f y) = _
    exact hkk _ _
  · intro h x
    rw [hA]
    rfl
  · intro x
    have : (fun h : V => A h x) = fun h : V => inner ℝ (k (f x)) (h : H) := funext fun h => hA h x
    rw [this]
    exact continuous_const.inner continuous_subtype_val
