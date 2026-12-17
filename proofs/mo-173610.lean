import OMAStatements.S_mo_173610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173610.main := by
  intro K V W _ _ _ _ _ _ _ _ G _ S hS ρ _
  have hinv : ∀ g : (V ≃ₗᵢ[K] V), ρ g⁻¹ * ρ g = 1 ∧ ρ g * ρ g⁻¹ = 1 := by
    intro g
    constructor
    · rw [← map_mul, inv_mul_cancel, map_one]
    · rw [← map_mul, mul_inv_cancel, map_one]
  constructor
  · intro hirr A hcomm hA0
    have hG : ∀ g : G, Commute A (ρ g.val) := by
      intro g
      have hg : g ∈ Subgroup.closure (↑S : Set G) := by rw [hS]; trivial
      induction hg using Subgroup.closure_induction with
      | mem x hx => exact hcomm x hx
      | one => simp
      | mul x y _ _ hx hy =>
        rw [Subgroup.coe_mul, map_mul]
        exact hx.mul_right hy
      | inv x _ hx =>
        rw [Subgroup.coe_inv]
        obtain ⟨h1, h2⟩ := hinv x.val
        show A * ρ (x.val)⁻¹ = ρ (x.val)⁻¹ * A
        calc A * ρ (x.val)⁻¹ = (ρ (x.val)⁻¹ * ρ x.val) * A * ρ (x.val)⁻¹ := by rw [h1, one_mul]
          _ = ρ (x.val)⁻¹ * (A * ρ x.val) * ρ (x.val)⁻¹ := by rw [hx.eq]; noncomm_ring
          _ = ρ (x.val)⁻¹ * A * (ρ x.val * ρ (x.val)⁻¹) := by noncomm_ring
          _ = ρ (x.val)⁻¹ * A := by rw [h2, mul_one]
    have hker := hirr (LinearMap.ker A) (by
      intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have := congrArg (fun f => f x) (hG g).eq
      simp only [Module.End.mul_apply] at this
      rw [this, hx, map_zero])
    rcases hker with h | h
    · have hu : IsUnit A := (LinearMap.isUnit_iff_ker_eq_bot A).2 h
      exact (LinearMap.isUnit_iff_isUnit_det A).1 hu |>.ne_zero
    · exact absurd (LinearMap.ker_eq_top.1 h) hA0
  · intro hdet U hU
    by_contra hne
    push Not at hne
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
    let P : W →ₗ[K] W := U.subtype ∘ₗ Submodule.linearProjOfIsCompl U C hC
    have hPU : ∀ w, P w ∈ U := fun w => (Submodule.linearProjOfIsCompl U C hC w).2
    have hPfix : ∀ u ∈ U, P u = u := by
      intro u hu
      show ((Submodule.linearProjOfIsCompl U C hC u : U) : W) = u
      have := Submodule.linearProjOfIsCompl_apply_left hC ⟨u, hu⟩
      exact congrArg Subtype.val this
    let A : W →ₗ[K] W := ∑ g : G, ρ g.val * P * ρ (g⁻¹).val
    have hAU : ∀ w, A w ∈ U := by
      intro w
      simp only [A, LinearMap.sum_apply, Module.End.mul_apply]
      exact Submodule.sum_mem _ (fun g _ => hU g _ (hPU _))
    have hcommG : ∀ h : G, Commute A (ρ h.val) := by
      intro h
      show A * ρ h.val = ρ h.val * A
      simp only [A, Finset.sum_mul, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun g => ?_)
      simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, mul_inv_rev, inv_inv]
      obtain ⟨h1, h2⟩ := hinv h.val
      simp only [← mul_assoc, h2, one_mul]
    have hA0 : A ≠ 0 := by
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.1
      intro hA
      have hAu : A u = (Fintype.card G : K) • u := by
        simp only [A, LinearMap.sum_apply, Module.End.mul_apply]
        have : ∀ g : G, ρ g.val (P (ρ (g⁻¹).val u)) = u := by
          intro g
          rw [hPfix _ (hU g⁻¹ u hu)]
          rw [← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one,
            map_one, Module.End.one_apply]
        simp only [this, Finset.sum_const, Finset.card_univ]
        rw [Nat.cast_smul_eq_nsmul]
      rw [hA, LinearMap.zero_apply] at hAu
      have hc : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      exact hu0 ((smul_eq_zero.1 hAu.symm).resolve_left hc)
    have hd := hdet A (fun s _ => hcommG s) hA0
    have hu : IsUnit A := (LinearMap.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hd)
    apply hne.2
    rw [eq_top_iff]
    intro w _
    obtain ⟨v, rfl⟩ := ((Module.End.isUnit_iff A).1 hu).2 w
    exact hAU v
