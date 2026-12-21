import OMAStatements.S_mo_361249

-- Problem: General construction of enveloping C*-algebra, left/right-regular representation, etc (MathOverflow 361249)
-- Constructs the unitary left and right regular representations on EuclideanSpace ℂ G and proves they commute.

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_361249.main := by
  intro G _ _
  let leftEquiv (g : G) : G ≃ G :=
    { toFun := fun x => g⁻¹ * x
      invFun := fun x => g * x
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  let rightEquiv (g : G) : G ≃ G :=
    { toFun := fun x => x * g
      invFun := fun x => x * g⁻¹
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  let Lfun (g : G) : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (leftEquiv g).symm)
  let Rfun (g : G) : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (rightEquiv g).symm)
  have hL_apply : ∀ (g : G) (f : EuclideanSpace ℂ G) (x : G), (Lfun g f) x = f (g⁻¹ * x) := by
    intro g f x
    simp [Lfun, leftEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]
  have hR_apply : ∀ (g : G) (f : EuclideanSpace ℂ G) (x : G), (Rfun g f) x = f (x * g) := by
    intro g f x
    simp [Rfun, rightEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]
  let L : G →* (EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G) :=
    { toFun := Lfun
      map_one' := by
        ext f x
        simp [hL_apply]
      map_mul' := fun g h => by
        ext f x
        simp [hL_apply, mul_inv_rev, mul_assoc] }
  let R : G →* (EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G) :=
    { toFun := Rfun
      map_one' := by
        ext f x
        simp [hR_apply]
      map_mul' := fun g h => by
        ext f x
        simp [hR_apply, mul_assoc] }
  refine ⟨L, R, hL_apply, hR_apply, ?_, ?_⟩
  · intro g f₁ f₂
    exact ⟨(L g).inner_map_map f₁ f₂, (R g).inner_map_map f₁ f₂⟩
  · intro g h f
    ext x
    simp [L, R, hL_apply, hR_apply, mul_assoc]
