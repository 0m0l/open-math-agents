import OMAStatements.S_mo_436269
open OMA.S_mo_436269
open Module
namespace OMAAux_S_mo_436269
open Module
theorem main_aux : ∀ (P K V G : Type)
    [Field P] [Fintype P] [Field K] [Fintype K] [Algebra P K]
    [FiniteDimensional P K] [Algebra.IsSeparable P K]
    [AddCommGroup V] [Module K V] [Module P V] [IsScalarTower P K V] [Finite V]
    [Group G] [Fintype G]
    (ρ : G →* (V ≃ₗ[P] V)) (σ : G →* (K ≃ₐ[P] K)),
    (∀ g a v, ρ g (a • v) = σ g a • ρ g v) →
    (∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g, ρ g u = v) →
    ∀ f h : Dual K V, f ≠ 0 → h ≠ 0 →
      ∃ g, ∀ v, σ g (f (ρ g⁻¹ v)) = h v  := by
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hsemi htrans f h hf hh
  classical
  have : Module.Finite P V := Module.Finite.of_finite
  let W := Dual P V
  have : Finite W := Finite.of_injective (fun φ : W => (φ : V → P)) DFunLike.coe_injective
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  letI actV : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by show ρ 1 v = v; rw [map_one]; rfl
      mul_smul := fun a b v => by show ρ (a*b) v = ρ a (ρ b v); rw [map_mul]; rfl }
  letI actW : MulAction G W :=
    { smul := fun g φ => φ.comp (ρ g⁻¹).toLinearMap
      one_smul := fun φ => by
        refine LinearMap.ext (fun v => ?_)
        show φ (ρ 1⁻¹ v) = φ v
        rw [inv_one, map_one]; rfl
      mul_smul := fun a b φ => by
        refine LinearMap.ext (fun v => ?_)
        show φ (ρ (a*b)⁻¹ v) = φ (ρ b⁻¹ (ρ a⁻¹ v))
        rw [mul_inv_rev, map_mul]; rfl }
  have hsV : ∀ (g : G) (v : V), g • v = ρ g v := fun _ _ => rfl
  have hsW : ∀ (g : G) (φ : W) (v : V), (g • φ) v = φ (ρ g⁻¹ v) := fun _ _ _ => rfl
  have hinv : ∀ (g : G) (v : V), ρ g (ρ g⁻¹ v) = v := by
    intro g v
    rw [← hsV, ← hsV, smul_inv_smul]
  have hfix : ∀ g : G, Fintype.card (MulAction.fixedBy W g) = Fintype.card (MulAction.fixedBy V g) := by
    intro g
    let T : V →ₗ[P] V := (ρ g⁻¹).toLinearMap - LinearMap.id
    have h1 : MulAction.fixedBy V g = (LinearMap.ker T : Set V) := by
      ext v
      rw [MulAction.mem_fixedBy, SetLike.mem_coe, LinearMap.mem_ker]
      simp only [T, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, sub_eq_zero]
      rw [← hsV g⁻¹, inv_smul_eq_iff]
      exact eq_comm
    have h2 : MulAction.fixedBy W g = ((LinearMap.range T).dualAnnihilator : Set W) := by
      ext φ
      rw [MulAction.mem_fixedBy, SetLike.mem_coe, Submodule.mem_dualAnnihilator]
      constructor
      · rintro hφ _ ⟨v, rfl⟩
        have := LinearMap.congr_fun hφ v
        rw [hsW] at this
        simp only [T, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub, this, sub_self]
      · intro hφ
        refine LinearMap.ext (fun v => ?_)
        have := hφ (T v) ⟨v, rfl⟩
        simp only [T, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub, sub_eq_zero] at this
        rw [hsW]; exact this
    have hr : finrank P (LinearMap.range T).dualAnnihilator = finrank P (LinearMap.ker T) := by
      have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range T)
      have b := LinearMap.finrank_range_add_finrank_ker T
      omega
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h1, h2]
    show Nat.card (LinearMap.range T).dualAnnihilator = Nat.card (LinearMap.ker T)
    rw [Module.natCard_eq_pow_finrank (K := P), Module.natCard_eq_pow_finrank (K := P) (V := LinearMap.ker T), hr]
  have : Fintype (Quotient (MulAction.orbitRel G V)) := Fintype.ofFinite _
  have : Fintype (Quotient (MulAction.orbitRel G W)) := Fintype.ofFinite _
  have hburnV := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G V
  have hburnW := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G W
  have horb : Fintype.card (Quotient (MulAction.orbitRel G W))
      = Fintype.card (Quotient (MulAction.orbitRel G V)) := by
    have := Finset.sum_congr rfl (fun g (_ : g ∈ Finset.univ) => hfix g)
    rw [hburnW, hburnV] at this
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos this
  have hV2 : Fintype.card (Quotient (MulAction.orbitRel G V)) ≤ 2 := by
    obtain ⟨v0, hv0⟩ : ∃ v : V, v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf (LinearMap.ext fun v => by rw [hc v, map_zero, map_zero])
    let q : Fin 2 → Quotient (MulAction.orbitRel G V) := ![Quotient.mk _ 0, Quotient.mk _ v0]
    have hq : Function.Surjective q := by
      intro y
      induction y using Quotient.inductionOn with
      | h v =>
        by_cases hv : v = 0
        · exact ⟨0, by simp [q, hv]⟩
        · refine ⟨1, ?_⟩
          refine Quotient.sound ?_
          obtain ⟨g, hg⟩ := htrans v v0 hv hv0
          exact ⟨g, hg⟩
    simpa using Fintype.card_le_of_surjective q hq
  have htrW : ∀ φ ψ : W, φ ≠ 0 → ψ ≠ 0 → ∃ g : G, g • φ = ψ := by
    intro φ ψ hφ hψ
    by_contra hc
    have h0 : ∀ χ : W, χ ≠ 0 → (Quotient.mk (MulAction.orbitRel G W) χ) ≠ Quotient.mk _ 0 := by
      intro χ hχ he
      obtain ⟨g, hg⟩ := Quotient.exact he
      apply hχ
      rw [← hg]
      exact LinearMap.ext (fun v => rfl)
    have h12 : (Quotient.mk (MulAction.orbitRel G W) ψ) ≠ Quotient.mk _ φ := by
      intro he
      obtain ⟨g, hg⟩ := Quotient.exact he
      exact hc ⟨g, hg⟩
    have h3 : ({Quotient.mk _ 0, Quotient.mk _ φ, Quotient.mk _ ψ} :
        Finset (Quotient (MulAction.orbitRel G W))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · rw [Finset.mem_singleton]; exact h12.symm
      · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(h0 φ hφ).symm, (h0 ψ hψ).symm⟩
    have := Finset.card_le_univ ({Quotient.mk _ 0, Quotient.mk _ φ, Quotient.mk _ ψ} :
        Finset (Quotient (MulAction.orbitRel G W)))
    omega
  let tr : K →ₗ[P] P := Algebra.trace P K
  have htr : ∀ F : Dual K V, F ≠ 0 → tr.comp (F.restrictScalars P) ≠ 0 := by
    intro F hF h0
    obtain ⟨v, hv⟩ : ∃ v, F v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hF (LinearMap.ext hc)
    obtain ⟨c, hc⟩ := Algebra.trace_surjective P K 1
    have := LinearMap.congr_fun h0 ((c * (F v)⁻¹) • v)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul, smul_eq_mul,
      LinearMap.zero_apply] at this
    rw [inv_mul_cancel_right₀ hv] at this
    exact one_ne_zero (hc.symm.trans this)
  obtain ⟨g, hg⟩ := htrW _ _ (htr f hf) (htr h hh)
  refine ⟨g, fun v => ?_⟩
  have heq : ∀ u : V, tr (σ g (f (ρ g⁻¹ u))) = tr (h u) := by
    intro u
    have h1 := LinearMap.congr_fun hg u
    rw [hsW] at h1
    have h2 : tr (σ g (f (ρ g⁻¹ u))) = tr (f (ρ g⁻¹ u)) := Algebra.trace_eq_of_algEquiv (σ g) _
    rw [h2]
    exact h1
  have hlin : ∀ (a : K) (u : V), σ g (f (ρ g⁻¹ (a • u))) = a * σ g (f (ρ g⁻¹ u)) := by
    intro a u
    rw [hsemi, map_smul, smul_eq_mul, map_mul]
    congr 1
    show (σ g * σ g⁻¹) a = a
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate P K).1 _ (fun a => ?_)
  rw [Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, sub_eq_zero]
  have := heq (a • v)
  rw [hlin, map_smul, smul_eq_mul] at this
  exact this
end OMAAux_S_mo_436269

theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by exact @OMAAux_S_mo_436269.main_aux
