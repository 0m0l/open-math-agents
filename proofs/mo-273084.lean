import OMAStatements.S_mo_273084

open OMA.S_mo_273084

theorem OMA.solution : type_of% @OMA.S_mo_273084.main := by
  intro Γ _ n ρ hsplit N hclosure hnormal huni
  have hrange (γ : Γ) : InClosure ρ (ρ γ) := fun _ h => h γ
  -- The common fixed subspace is invariant under the image by normality.
  let W : Submodule ℂ (V n) := ⨅ u : N, LinearMap.ker (((u : GenLin n) : E n) - 1)
  have mem_fixed (v : V n) : v ∈ W ↔ ∀ u ∈ N, (u : E n) v = v := by
    simp [W, LinearMap.sub_apply, sub_eq_zero, Subtype.forall]
  have hW : Invariant (Set.range ρ) W := by
    rintro g ⟨γ, rfl⟩ v hv
    apply (mem_fixed _).2
    intro u hu
    have hInv : InClosure ρ (ρ γ)⁻¹ := by
      rw [← map_inv]
      exact hrange γ⁻¹
    have hconj : (ρ γ)⁻¹ * u * ρ γ ∈ N := by
      simpa using hnormal (ρ γ)⁻¹ hInv u hu
    have hmul : u * ρ γ = ρ γ * ((ρ γ)⁻¹ * u * ρ γ) := by
      simp [← mul_assoc]
    have hfixed := (mem_fixed v).1 hv _ hconj
    calc
      (u : E n) ((ρ γ : E n) v) = ((u * ρ γ : GenLin n) : E n) v := rfl
      _ = ((ρ γ * ((ρ γ)⁻¹ * u * ρ γ) : GenLin n) : E n) v := by rw [hmul]
      _ = (ρ γ : E n) v := by
        change (ρ γ : E n) ((((ρ γ)⁻¹ * u * ρ γ : GenLin n) : E n) v) = _
        rw [hfixed]
  obtain ⟨U, hWU, hU⟩ := hsplit W hW
  -- The coordinates of the projection of `a v` onto `W` vanish on the image.
  have hUClosure : Invariant {g | InClosure ρ g} U := by
    intro g hg v hv
    change InClosure ρ g at hg
    apply (W.projection_apply_eq_zero_iff hWU).1
    funext j
    let l : Module.Dual ℂ (E n) :=
      LinearMap.proj j ∘ₗ W.projection U hWU ∘ₗ LinearMap.applyₗ v
    have heval (a : E n) :
        MvPolynomial.eval (fun l => l a) (MvPolynomial.X l) = W.projection U hWU (a v) j := by
      rw [MvPolynomial.eval_X]
      rfl
    have hz := hg (MvPolynomial.X l) (by
      intro γ
      rw [heval]
      rw [W.projection_apply_of_mem_right hWU (hU _ ⟨γ, rfl⟩ v hv)]
      rfl)
    simpa only [heval, Pi.zero_apply] using hz
  obtain ⟨r, F, hF0, hFr, _, hF⟩ := huni
  -- Each filtration step meets the invariant complement only at zero.
  have hzero : ∀ i, ∀ v ∈ U, v ∈ F i → v = 0 := by
    intro i
    induction i with
    | zero =>
        intro v _ hv
        rwa [hF0, Submodule.mem_bot] at hv
    | succ i ih =>
        intro v hvU hvF
        apply Submodule.disjoint_def.mp hWU.disjoint v _ hvU
        apply (mem_fixed v).2
        intro u hu
        have huv := hUClosure u (hclosure u hu) v hvU
        exact sub_eq_zero.mp (ih _ (U.sub_mem huv hvU) (hF i u hu v hvF))
  have hUbot : U = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    exact hzero r v hv (hFr ▸ Submodule.mem_top)
  have hWtop : W = ⊤ := by simpa [hUbot] using hWU.sup_eq_top
  rw [Subgroup.eq_bot_iff_forall]
  intro u hu
  apply Units.ext
  apply LinearMap.ext
  intro v
  exact (mem_fixed v).1 (hWtop ▸ Submodule.mem_top) u hu
