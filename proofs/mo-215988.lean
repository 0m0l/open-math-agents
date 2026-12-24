import OMAStatements.S_mo_215988

open OMA.S_mo_215988

theorem OMA.solution : type_of% @OMA.S_mo_215988.main := by
  intro k U V _ _ _ _ _
  have classify (W : Submodule k (U × V)) : Compatible W ↔
      ∃! f : U →ₗ[k] V, ∀ x y, (x, y) ∈ W ↔ y = f x := by
    constructor
    · rintro ⟨hzero, hex⟩
      choose f hf using hex
      have eq (x : U) (y : V) (hy : (x, y) ∈ W) : y = f x := by
        apply sub_eq_zero.mp
        apply hzero
        simpa using W.sub_mem hy (hf x)
      let F : U →ₗ[k] V :=
        { toFun := f
          map_add' := fun x z => (eq _ _ (W.add_mem (hf x) (hf z))).symm
          map_smul' := fun c x => (eq _ _ (W.smul_mem c (hf x))).symm }
      refine ⟨F, ?_, ?_⟩
      · intro x y
        exact ⟨eq x y, fun h => h.symm ▸ hf x⟩
      · intro g hg
        apply LinearMap.ext
        intro x
        exact ((hg x (f x)).mp (hf x)).symm
    · rintro ⟨f, hf, _⟩
      exact ⟨fun y hy => ((hf 0 y).mp hy).trans (map_zero f),
        fun x => ⟨f x, (hf x _).mpr rfl⟩⟩
  refine ⟨classify, ?_, ?_⟩
  · intro f
    let W := LinearMap.ker (LinearMap.snd k U V - f.comp (LinearMap.fst k U V))
    have hw (x : U) (y : V) : (x, y) ∈ W ↔ y = f x := by
      exact sub_eq_zero
    exact ⟨W, ⟨fun y hy => ((hw 0 y).mp hy).trans (map_zero f),
      fun x => ⟨f x, (hw x _).mpr rfl⟩⟩, hw⟩
  · intro W Z hW hZ
    obtain ⟨f, hf, _⟩ := (classify W).mp hW
    obtain ⟨g, hg, _⟩ := (classify Z).mp hZ
    refine ⟨g - f, ?_, ?_⟩
    · intro x y
      rw [hf, hg, LinearMap.sub_apply, ← add_sub_assoc, sub_eq_iff_eq_add,
        add_comm (g x), add_left_inj]
    · intro h hh
      apply LinearMap.ext
      intro x
      have e := (hg x _).mp ((hh x (f x)).mp ((hf x _).mpr rfl))
      rw [LinearMap.sub_apply, eq_sub_iff_add_eq, add_comm]
      exact e
