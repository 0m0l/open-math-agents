import OMAStatements.S_mo_402441

open OMA.S_mo_402441

private def flipPoint {K : Type} [Field K] {σ τ : K →+* ℂ}
    (h : ∀ k, τ k = star (σ k)) {A : Type} [CommRing A] [Algebra K A]
    (x : Points σ A) : Points τ A :=
  ⟨fun a => star (x.val a), by
    obtain ⟨z, o, s, m, k⟩ := x.property
    refine ⟨by simp [z], by simp [o], ?_, ?_, ?_⟩
    · intro a b
      simp only [s, star_add]
    · intro a b
      simp only [m, star_mul, mul_comm]
    · intro a
      simp only [k, h]⟩

private theorem contFlip {K : Type} [Field K] {σ τ : K →+* ℂ}
    (h : ∀ k, τ k = star (σ k)) {A : Type} [CommRing A] [Algebra K A] :
    Continuous (flipPoint h (A := A)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  exact ((continuous_apply a).comp continuous_subtype_val).star

theorem OMA.solution : type_of% @OMA.S_mo_402441.main := by
  intro K _ σ τ h
  have k : ∀ x, σ x = star (τ x) := by intro x; rw [h, star_star]
  refine ⟨fun A _ _ => {
    toFun := flipPoint h
    invFun := flipPoint k
    left_inv := fun x => Subtype.ext (funext fun a => star_star (x.val a))
    right_inv := fun x => Subtype.ext (funext fun a => star_star (x.val a))
    continuous_toFun := contFlip h
    continuous_invFun := contFlip k }, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
