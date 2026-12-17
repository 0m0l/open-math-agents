import OMAStatements.S_mo_422230

namespace OMA.S_mo_422230

theorem jac_eq (R : Type*) [Ring R] : Ring.jacobson R = Ideal.jacobson (⊥ : Ideal R) := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.jacobson]
  simp

theorem fitting {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    [IsArtinian R M]
    (hind : ∀ S T : Submodule R M, IsCompl S T → S = ⊥ ∨ T = ⊥) (f : Module.End R M) :
    IsUnit f ∨ IsNilpotent f := by
  obtain ⟨n, hn⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow f).and
    (Filter.eventually_ge_atTop 1)).exists
  rcases hind _ _ hn.1 with h | h
  · left
    have hr : LinearMap.range (f ^ n) = ⊤ := by
      have := hn.1; rw [h] at this; exact eq_top_of_bot_isCompl this
    rw [← isUnit_pow_iff (n := n) (by omega), Module.End.isUnit_iff]
    exact ⟨LinearMap.ker_eq_bot.mp h, LinearMap.range_eq_top.mp hr⟩
  · right
    exact ⟨n, LinearMap.range_eq_bot.mp h⟩

end OMA.S_mo_422230

theorem OMA.solution : type_of% @OMA.S_mo_422230.main := by
  intro K A M _ _ _ _ _ _ _ _ _ _ _ hind r s rb sb
  have : IsNoetherian Aᵐᵒᵖ M := isNoetherian_of_tower K inferInstance
  have : IsArtinian Aᵐᵒᵖ M := isArtinian_of_tower K inferInstance
  have hfit := OMA.S_mo_422230.fitting hind
  have nilM : ∀ f : Module.End Aᵐᵒᵖ M, IsNilpotent f → ¬ Function.Injective f := by
    rintro f ⟨n, hn⟩ hs
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have : Function.Injective (f ^ n) := by
      rw [Module.End.coe_pow]; exact hs.iterate n
    apply hx
    apply this
    rw [hn]; simp
  have J1 : ∀ f ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M), IsNilpotent f := by
    intro f hf
    rcases hfit f with h | h
    · exfalso
      have : Ring.jacobson (Module.End Aᵐᵒᵖ M) = ⊤ := Ideal.eq_top_of_isUnit_mem _ hf h
      exact (Ring.jacobson_lt_top (R := Module.End Aᵐᵒᵖ M)).ne this
    · exact h
  have J2 : ∀ f : Module.End Aᵐᵒᵖ M, IsNilpotent f → f ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M) := by
    intro f hf
    rw [OMA.S_mo_422230.jac_eq, Ideal.mem_jacobson_iff]
    intro y
    rcases hfit (y * f) with h | h
    · exfalso
      apply nilM f hf
      have := ((Module.End.isUnit_iff _).mp h).1
      rw [Module.End.mul_eq_comp, LinearMap.coe_comp] at this
      exact this.of_comp
    · obtain ⟨u, hu⟩ := h.isUnit_add_one
      refine ⟨(↑u⁻¹ : Module.End Aᵐᵒᵖ M), ?_⟩
      rw [Submodule.mem_bot]
      calc (↑u⁻¹ : Module.End Aᵐᵒᵖ M) * y * f + ↑u⁻¹ - 1
          = (↑u⁻¹ : Module.End Aᵐᵒᵖ M) * (y * f + 1) - 1 := by noncomm_ring
        _ = 0 := by rw [← hu]; simp
  constructor
  · intro H i j
    exact H _ (J1 _ (rb i).2) (sb j).2
  · intro H f hf x hx
    let B : ((Ring.jacobson (Module.End Aᵐᵒᵖ M)).restrictScalars K) →ₗ[K]
        ((OMA.S_mo_422230.moduleSocle Aᵐᵒᵖ M).restrictScalars K) →ₗ[K] M :=
      LinearMap.mk₂ K (fun g x => (g : Module.End Aᵐᵒᵖ M) (x : M))
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    have hB : B = 0 := rb.ext fun i => sb.ext fun j => by simpa [B] using H i j
    have := congrArg (fun B => B ⟨f, J2 f hf⟩ ⟨x, hx⟩) hB
    simpa [B] using this
