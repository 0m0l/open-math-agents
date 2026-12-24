import OMAStatements.S_mo_284165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284165.main := by
  let act : MulAction (Multiplicative ℚ) ℚ :=
    { smul := fun g t => Multiplicative.toAdd g + t
      one_smul := fun t => by simp
      mul_smul := fun g h t => by
        show Multiplicative.toAdd (g * h) + t = Multiplicative.toAdd g + (Multiplicative.toAdd h + t)
        simp [toAdd_mul, add_assoc] }
  refine ⟨Multiplicative ℚ, ℚ, inferInstance, inferInstance, act, ⟨0⟩,
    ⟨fun t u v _ _ => le_total u v, fun u v => ⟨min u v, min_le_left _ _, min_le_right _ _⟩⟩,
    ?_, ?_, ?_⟩
  · intro g u v
    show u ≤ v ↔ Multiplicative.toAdd g + u ≤ Multiplicative.toAdd g + v
    exact (add_le_add_iff_left _).symm
  · intro g t h
    have h' : Multiplicative.toAdd g + t = t := h
    have h0 : Multiplicative.toAdd g = 0 := by linarith
    have : g = Multiplicative.ofAdd 0 := by rw [← h0]; rfl
    rw [this]; rfl
  · intro hG
    let e := IsFreeGroup.toFreeGroup (Multiplicative ℚ)
    by_cases hX : Nonempty (IsFreeGroup.Generators (Multiplicative ℚ))
    · obtain ⟨x0⟩ := hX
      classical
      let φ : FreeGroup (IsFreeGroup.Generators (Multiplicative ℚ)) →* Multiplicative ℤ :=
        FreeGroup.lift (fun x => if x = x0 then Multiplicative.ofAdd (1 : ℤ) else 1)
      let g := e.symm (FreeGroup.of x0)
      let h : Multiplicative ℚ := Multiplicative.ofAdd (Multiplicative.toAdd g / 2)
      have hg : g = h * h := by
        show g = Multiplicative.ofAdd (Multiplicative.toAdd g / 2 + Multiplicative.toAdd g / 2)
        rw [add_halves]; rfl
      have h1 := congrArg (fun x => φ (e x)) hg
      simp only [g, MulEquiv.apply_symm_apply, map_mul, φ, FreeGroup.lift_apply_of,
        if_true] at h1
      have h2 := congrArg Multiplicative.toAdd h1
      simp only [toAdd_ofAdd, toAdd_mul] at h2
      omega
    · have hE : IsEmpty (IsFreeGroup.Generators (Multiplicative ℚ)) := not_nonempty_iff.1 hX
      have htop := FreeGroup.closure_range_of (IsFreeGroup.Generators (Multiplicative ℚ))
      rw [Set.range_eq_empty, Subgroup.closure_empty] at htop
      have h1 : e (Multiplicative.ofAdd 1) ∈ (⊥ : Subgroup _) := htop ▸ Subgroup.mem_top _
      rw [Subgroup.mem_bot] at h1
      have h2 : (Multiplicative.ofAdd (1 : ℚ)) = 1 := e.injective (by rw [h1, map_one])
      have h3 := congrArg Multiplicative.toAdd h2
      simp at h3
