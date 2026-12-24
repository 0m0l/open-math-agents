import OMAStatements.S_mo_325011

open OMA.S_mo_325011 ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_325011.main := by
  intro 𝕜 H _ _ _ _ _ ζ η Z E hz he _ hr
  have synth (v : ℕ → H) (V : H →L[𝕜] Coeff 𝕜) (hv : ∀ x i, (V x) i = inner 𝕜 (v i) x) (c : Coeff 𝕜) :
      HasSum (fun i => c i • v i) (adjoint V c) := by
    have ht (i) : adjoint V (lp.single 2 i (c i)) = c i • v i :=
      ext_inner_right 𝕜 fun x => by
        rw [adjoint_inner_left, lp.inner_single_left, hv, inner_smul_left, RCLike.inner_apply, mul_comm]
    simpa only [ht] using (adjoint V).hasSum (lp.hasSum_single (by norm_num) c)
  have h : (adjoint Z).comp E = ContinuousLinearMap.id 𝕜 H :=
    ext fun x => (synth ζ Z hz (E x)).unique (by simpa only [he, id_apply] using hr x)
  have h' : (adjoint E).comp Z = ContinuousLinearMap.id 𝕜 H := by
    simpa only [adjoint_comp, adjoint_adjoint, adjoint_id] using congrArg adjoint h
  exact ⟨h', fun x => by
    simpa only [hz, show adjoint E (Z x) = x from DFunLike.congr_fun h' x] using synth η E he (Z x)⟩
