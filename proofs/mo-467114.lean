import OMAStatements.S_mo_467114

open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_467114.main := by
  intro E _ _ G l m v u lv mv lu mu line
  let h := fun x => expNegInvGlue (l x)
  let f := fun x => x + h x • v
  let g := fun x => x - h x • v
  have hd : ContDiff ℝ ∞ h := expNegInvGlue.contDiff.comp l.contDiff
  refine ⟨f, g, ?_, ?_, contDiff_id.add (hd.smul contDiff_const),
    contDiff_id.sub (hd.smul contDiff_const), ?_, ?_⟩
  · intro x
    simp [f, g, h, lv]
  · intro x
    simp [f, g, h, lv]
  · intro x
    have de := (expNegInvGlue.contDiff (n := ⊤)).differentiable
      (by simp) (l x)
    have d := de.hasDerivAt.comp_hasFDerivAt x l.hasFDerivAt
    have df := (hasFDerivAt_id x (𝕜 := ℝ)).add (d.smul_const v)
    rw [show fderiv ℝ f x = _ from df.fderiv]
    exact line _
  · intro ha
    have hu := ha.comp_of_eq (u.analyticAt 0) (map_zero u)
    have he : (m ∘ f ∘ u) = expNegInvGlue := by
      funext t
      simp [f, h, lu, mu, mv]
    apply expNegInvGlue.not_analyticAt_zero
    rw [← he]
    exact (m.analyticAt _).comp hu
