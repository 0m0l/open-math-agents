import OMAStatements.S_mo_515535
open OMA.S_mo_515535

theorem OMA.solution : type_of% @OMA.S_mo_515535.main := by
  refine ⟨fun a b f _ i k => ⟨fun h _ d g _ m => ⟨fun y z e => ?_, ?_⟩, fun h y e => ?_⟩, fun u => AlgHom.ext fun x => star_star (u x), fun u => rfl, fun h => ?_⟩
  · exact e.elim (fun e => ⟨y, z, .inl rfl, .inl rfl, e.symm⟩) fun e => ⟨b y, z, .inr rfl, .inl rfl, (k y).trans e.symm⟩
  · rintro y z _ _ e h (rfl | rfl) (rfl | rfl) <;> grind
  · exact ((h b f i k).2 y y (b y) y rfl ((k y).trans e) (.inr rfl) (.inl rfl)).elim And.left fun p => p.2.symm
  · have := (h (.id ℝ ℂ) (.id ℝ ℂ) (bar (.id ℝ ℂ)) (.id ℝ ℂ) rfl (Subsingleton.elim _ _) (.inr rfl) (.inl rfl)).elim And.left fun p => p.2.symm
    exact absurd (DFunLike.congr_fun this Complex.I) (by norm_num [bar, Complex.ext_iff])
