import OMAStatements.S_mo_248273

namespace OMA.S_mo_248273

universe u

/-- The nilpotent operator `(a, b) ↦ (b, 0)` on a universe-lifted `ℝ²`. -/
def d294_N : ULift.{u} (ℝ × ℝ) →ₗ[ℝ] ULift.{u} (ℝ × ℝ) where
  toFun x := ULift.up (x.down.2, 0)
  map_add' x y := by
    apply ULift.ext
    simp
  map_smul' c x := by
    apply ULift.ext
    simp

theorem d294_NN : d294_N.{u} ∘ₗ d294_N.{u} = 0 := by
  apply LinearMap.ext
  intro x
  apply ULift.ext
  simp [d294_N]

end OMA.S_mo_248273

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248273.main) := by
  intro h
  have hX := h PUnit PUnit (ULift (ℝ × ℝ)) PUnit
    { dX := OMA.S_mo_248273.d294_N
      partX := 0
      partbX := OMA.S_mo_248273.d294_N
      dY := 0
      partY := 0
      partbY := 0
      pull := 0
      dX_eq := (zero_add _).symm
      dY_eq := (add_zero _).symm
      partX_sq := by simp
      partbX_sq := OMA.S_mo_248273.d294_NN
      partX_partbX := by simp
      partY_sq := by simp
      partbY_sq := by simp
      partY_partbY := by simp
      pull_d := by simp
      pull_part := by simp
      pull_partb := by simp }
    (fun α _ _ _ => ⟨0, Subsingleton.elim _ _⟩)
  obtain ⟨γ, hγ⟩ := hX (ULift.up (1, 0)) rfl
    (by apply ULift.ext; simp [OMA.S_mo_248273.d294_N])
    ⟨ULift.up (0, 1), by apply ULift.ext; simp [OMA.S_mo_248273.d294_N]⟩
  have h1 := congrArg (fun v : ULift (ℝ × ℝ) => v.down.1) hγ
  simp at h1
