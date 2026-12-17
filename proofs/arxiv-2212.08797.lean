import OMAStatements.S_arxiv_2212_08797

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_08797.main := by
  intro E F _ _ _ _ _ _ A b x solution hsol
  set e : E := x - solution
  let p : (LinearMap.ker A)ᗮ := ((LinearMap.ker A)ᗮ).orthogonalProjectionOnto e
  have hep_orth : e - (p : E) ∈ (LinearMap.ker A)ᗮᗮ := by
    change e - ((LinearMap.ker A)ᗮ).starProjection e ∈ (LinearMap.ker A)ᗮᗮ
    exact Submodule.sub_starProjection_mem_orthogonal e
  have hep_ker : e - (p : E) ∈ LinearMap.ker A := by
    simpa [Submodule.orthogonal_orthogonal] using hep_orth
  have hAp : A (p : E) = A e := by
    have h0 : A (e - (p : E)) = 0 := hep_ker
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hf_inj : Function.Injective (fun z : A.kerᗮ => A z) := by
    intro z₁ z₂ hz
    dsimp at hz
    have hsub : (z₁ : E) - (z₂ : E) ∈ LinearMap.ker A := by
      rw [LinearMap.mem_ker, map_sub, hz, sub_self]
    have horth : (z₁ : E) - (z₂ : E) ∈ A.kerᗮ := Submodule.sub_mem _ z₁.2 z₂.2
    have hzero : (z₁ : E) - (z₂ : E) = 0 :=
      inner_self_eq_zero.mp (horth _ hsub)
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hpinv1 : OMA.S_arxiv_2212_08797.pseudoinverse A (A e) = (p : E) := by
    dsimp [OMA.S_arxiv_2212_08797.pseudoinverse]
    have hrange : A e ∈ LinearMap.range A := ⟨e, rfl⟩
    rw [Submodule.starProjection_eq_self_iff.mpr hrange, ← hAp]
    exact congrArg Subtype.val (Function.leftInverse_invFun hf_inj p)
  have hbx : b - A x = A (- (p : E)) := by
    rw [← hsol, map_neg, hAp, ← map_sub, ← map_neg]
    congr 1
    dsimp [e]
    abel
  have hpinv2 : OMA.S_arxiv_2212_08797.pseudoinverse A (b - A x) = - (p : E) := by
    dsimp [OMA.S_arxiv_2212_08797.pseudoinverse]
    rw [hbx]
    have hrange : A (- (p : E)) ∈ LinearMap.range A := ⟨- (p : E), rfl⟩
    rw [Submodule.starProjection_eq_self_iff.mpr hrange]
    change ((Function.invFun (fun z : A.kerᗮ => A z) (A (-p : A.kerᗮ)) : A.kerᗮ) : E) = _
    rw [Function.leftInverse_invFun hf_inj (-p)]
    rfl
  rw [hpinv1, hpinv2]
  have hinner : @inner ℝ E _ (e - (p : E)) (p : E) = 0 := by
    rw [real_inner_comm]
    exact hep_orth (p : E) p.2
  have hpyth : ‖(e - (p : E)) + (p : E)‖ ^ 2 = ‖e - (p : E)‖ ^ 2 + ‖(p : E)‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
  have he_eq : (e - (p : E)) + (p : E) = e := sub_add_cancel e (p : E)
  rw [he_eq] at hpyth
  have h_lhs : x + (- (p : E)) - solution = e - (p : E) := by
    dsimp [e]
    abel
  rw [h_lhs]
  linarith
