import OMAReductions.R_mo_406703_R1

/-!
Proof of `OMA.R_mo_406703_R1.H1`:
If `f p θ` does not depend on `p`, then `transform f x y` equals `transform f 0 0`
for all `x, y : ℝ`, because every evaluation `f (y * cos φ - x * sin φ) φ` and
`f (y * cos θ - x * sin θ) θ` equals `f 0 φ` and `f 0 θ` respectively.
-/

theorem OMA.solution : OMA.R_mo_406703_R1.H1 := by
  intro f _ _ _ _ hindep
  refine ⟨OMA.S_mo_406703.transform f 0 0, fun x y => ?_⟩
  unfold OMA.S_mo_406703.transform
  have h1 : ∀ a b θ : ℝ, f (b * Real.cos θ - a * Real.sin θ) θ = f 0 θ :=
    fun a b θ => hindep _ 0 θ
  simp_rw [h1]
