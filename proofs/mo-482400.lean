import OMAStatements.S_mo_482400
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

theorem OMA.solution : type_of% @OMA.S_mo_482400.main := by
  intro V _ _ _ _ c hc_inv W W' hcompl hc_swap hc_swap' π₀₁ hπ_W hπ_W' V_R
  have hdisj : ∀ x : V, x ∈ W → x ∈ W' → x = 0 := by
    intro x hxW hxW'
    have hmem : x ∈ W ⊓ W' := ⟨hxW, hxW'⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  let e : V_R ≃ₗ[ℝ] W' :=
    { toFun := fun v => π₀₁ v.1
      map_add' := fun u v => map_add π₀₁ u.1 v.1
      map_smul' := fun r v => map_smul π₀₁ r v.1
      invFun := fun w' =>
        ⟨w'.1 + c w'.1, by
          show c (w'.1 + c w'.1) = w'.1 + c w'.1
          rw [map_add, hc_inv, add_comm]⟩
      left_inv := fun v => by
        ext
        have hsum : v.1 ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
        rw [Submodule.mem_sup] at hsum
        obtain ⟨u, hu, w', hw', huv⟩ := hsum
        have hπ : π₀₁ v.1 = ⟨w', hw'⟩ := by
          rw [← huv, map_add, hπ_W u hu, zero_add]
          exact hπ_W' ⟨w', hw'⟩
        have hcv : c v.1 = v.1 := v.2
        have hdiff : (u - c w') = (c u - w') := by
          have h1 : c u + c w' = u + w' := by
            rw [← map_add, huv, hcv, ← huv]
          exact sub_eq_sub_iff_add_eq_add.mpr h1.symm
        have hmemW : u - c w' ∈ W := W.sub_mem hu (hc_swap' w' hw')
        have hmemW' : c u - w' ∈ W' := W'.sub_mem (hc_swap u hu) hw'
        have hzero : u - c w' = 0 := hdisj _ hmemW (hdiff ▸ hmemW')
        have hu_eq : u = c w' := sub_eq_zero.mp hzero
        show (π₀₁ v.1).1 + c (π₀₁ v.1).1 = v.1
        rw [hπ, ← huv, hu_eq, add_comm]
      right_inv := fun w' => by
        show π₀₁ (w'.1 + c w'.1) = w'
        rw [map_add, hπ_W' w', hπ_W (c w'.1) (hc_swap' w'.1 w'.2), add_zero] }
  refine ⟨e, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro Λ
    let eZ : V_R ≃ₗ[ℤ] W' :=
      { toFun := e
        map_add' := e.map_add
        map_smul' := fun n v => map_zsmul e n v
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv }
    let Λ' : Submodule ℤ W' := Λ.map (e.toLinearMap.restrictScalars ℤ)
    let fwd : (V_R ⧸ Λ) →ₗ[ℤ] (W' ⧸ Λ') :=
      Submodule.liftQ Λ (Λ'.mkQ.comp eZ.toLinearMap) (by
        intro v hv
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨v, hv, rfl⟩)
    let bwd : (W' ⧸ Λ') →ₗ[ℤ] (V_R ⧸ Λ) :=
      Submodule.liftQ Λ' (Λ.mkQ.comp eZ.symm.toLinearMap) (by
        rintro w' ⟨v, hv, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        change e.symm (e v) ∈ Λ
        rwa [e.symm_apply_apply])
    refine ⟨LinearEquiv.ofLinearMap fwd bwd ?_ ?_⟩
    · apply Submodule.linearMap_qext
      ext w'
      change Submodule.Quotient.mk (e (e.symm w')) = Submodule.Quotient.mk w'
      rw [e.apply_symm_apply]
    · apply Submodule.linearMap_qext
      ext v
      change Submodule.Quotient.mk (e.symm (e v)) = Submodule.Quotient.mk v
      rw [e.symm_apply_apply]
  · intro v
    let vR : V_R := e.symm (π₀₁ v)
    have hsum : v ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at hsum
    obtain ⟨u, hu, w', hw', huv⟩ := hsum
    have hπv : π₀₁ v = ⟨w', hw'⟩ := by
      rw [← huv, map_add, hπ_W u hu, zero_add]
      exact hπ_W' ⟨w', hw'⟩
    let φ : W := ⟨u - c w', W.sub_mem hu (hc_swap' w' hw')⟩
    refine ⟨(vR, φ), ?_, ?_⟩
    · show v = (e.symm (π₀₁ v)).1 + (u - c w')
      rw [hπv]
      change v = (w' + c w') + (u - c w')
      rw [← huv]
      abel
    · rintro ⟨a, b⟩ hab
      have hπa : π₀₁ a.1 = π₀₁ v := by
        rw [hab, map_add, hπ_W b.1 b.2, add_zero]
      have ha : a = vR := by
        apply e.injective
        change π₀₁ a.1 = e (e.symm (π₀₁ v))
        rw [e.apply_symm_apply, hπa]
      have hb : b = φ := by
        ext
        have h1 : a.1 + b.1 = vR.1 + φ.1 := by
          rw [← hab]
          show v = (e.symm (π₀₁ v)).1 + (u - c w')
          rw [hπv]
          change v = (w' + c w') + (u - c w')
          rw [← huv]
          abel
        rw [ha] at h1
        exact add_left_cancel h1
      exact Prod.ext ha hb
