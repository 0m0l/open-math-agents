import OMAStatements.S_mo_436269
import Mathlib

open Module

namespace OMA.E12b

theorem core {P V G : Type} [Field P] [Fintype P] [AddCommGroup V] [Module P V] [Finite V]
    [Group G] [Fintype G] (ρ : G →* (V ≃ₗ[P] V))
    (htr : ∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g, ρ g u = v)
    (f h : Module.Dual P V) (hf : f ≠ 0) (hh : h ≠ 0) :
    ∃ g, f.comp (ρ g⁻¹).toLinearMap = h := by
  classical
  have hρ : ∀ g k : G, ∀ v : V, ρ g (ρ k v) = ρ (g * k) v := by
    intro g k v; rw [map_mul]; rfl
  have hρ1 : ∀ v : V, ρ 1 v = v := by intro v; rw [map_one]; rfl
  let A1 : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => hρ1 v
      mul_smul := fun g k v => (hρ g k v).symm }
  let A2 : MulAction G (Module.Dual P V) :=
    { smul := fun g φ => φ.comp (ρ g⁻¹).toLinearMap
      one_smul := fun φ => by
        ext v
        show φ (ρ 1⁻¹ v) = φ v
        rw [inv_one, hρ1]
      mul_smul := fun g k φ => by
        ext v
        show φ (ρ (g * k)⁻¹ v) = φ (ρ k⁻¹ (ρ g⁻¹ v))
        rw [hρ, mul_inv_rev] }
  have hsmulV : ∀ g : G, ∀ v : V, g • v = ρ g v := fun _ _ => rfl
  have hsmulD : ∀ g : G, ∀ φ : Module.Dual P V, g • φ = φ.comp (ρ g⁻¹).toLinearMap :=
    fun _ _ => rfl
  haveI : Fintype V := Fintype.ofFinite V
  haveI : Finite (Module.Dual P V) :=
    Finite.of_injective (fun φ : Module.Dual P V => (φ : V → P)) DFunLike.coe_injective
  haveI : Fintype (Module.Dual P V) := Fintype.ofFinite _
  haveI : FiniteDimensional P V := Module.Finite.of_finite
  -- fixed point counts agree
  have hfix : ∀ g : G, Nat.card (MulAction.fixedBy V g) =
      Nat.card (MulAction.fixedBy (Module.Dual P V) g) := by
    intro g
    let T : V →ₗ[P] V := (ρ g).toLinearMap - LinearMap.id
    have e1 : Nat.card (MulAction.fixedBy V g) = Nat.card (LinearMap.ker T) := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro v
      rw [MulAction.mem_fixedBy, hsmulV, LinearMap.mem_ker]
      simp only [T, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      exact sub_eq_zero.symm
    have e2 : Nat.card (MulAction.fixedBy (Module.Dual P V) g) =
        Nat.card (LinearMap.ker T.dualMap) := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro φ
      rw [MulAction.mem_fixedBy, hsmulD, LinearMap.mem_ker]
      constructor
      · intro hφ
        ext v
        simp only [T, LinearMap.dualMap_apply, LinearMap.sub_apply, LinearEquiv.coe_coe,
          LinearMap.id_apply, map_sub, LinearMap.zero_apply]
        have := LinearMap.congr_fun hφ (ρ g v)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hρ, inv_mul_cancel, hρ1] at this
        rw [this, sub_self]
      · intro hφ
        ext v
        have := LinearMap.congr_fun hφ (ρ g⁻¹ v)
        simp only [T, LinearMap.dualMap_apply, LinearMap.sub_apply, LinearEquiv.coe_coe,
          LinearMap.id_apply, map_sub, LinearMap.zero_apply, hρ, mul_inv_cancel, hρ1,
          sub_eq_zero] at this
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        exact this.symm
    rw [e1, e2, Module.natCard_eq_pow_finrank (K := P) (V := LinearMap.ker T),
      Module.natCard_eq_pow_finrank (K := P) (V := LinearMap.ker T.dualMap)]
    congr 1
    have r1 := LinearMap.finrank_range_add_finrank_ker T
    have r2 := LinearMap.finrank_range_add_finrank_ker T.dualMap
    rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at r2
    omega
  -- Burnside
  have hB1 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G V
  have hB2 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Module.Dual P V)
  simp only [Fintype.card_eq_nat_card] at hB1 hB2
  simp only [hfix] at hB1
  have hG : 0 < Nat.card G := Nat.card_pos
  have hQ : Nat.card (Quotient (MulAction.orbitRel G V)) =
      Nat.card (Quotient (MulAction.orbitRel G (Module.Dual P V))) := by
    rw [hB1] at hB2
    exact Nat.eq_of_mul_eq_mul_right hG hB2
  -- a nonzero vector
  obtain ⟨v0, hv0⟩ : ∃ v0 : V, f v0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf (LinearMap.ext hc)
  have hv0' : v0 ≠ 0 := by rintro rfl; exact hv0 (map_zero f)
  -- at most two orbits on V
  have hle : Nat.card (Quotient (MulAction.orbitRel G V)) ≤ 2 := by
    let F : Bool → Quotient (MulAction.orbitRel G V) :=
      fun b => if b then Quotient.mk'' v0 else Quotient.mk'' 0
    have hF : Function.Surjective F := by
      intro q
      induction q using Quotient.inductionOn' with
      | h v =>
        by_cases hv : v = 0
        · exact ⟨false, by simp [F, hv]⟩
        · refine ⟨true, ?_⟩
          simp only [F, if_true]
          apply Quotient.sound'
          rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
          obtain ⟨g, hg⟩ := htr v v0 hv hv0'
          exact ⟨g, hg⟩
    have := Nat.card_le_card_of_surjective F hF
    simpa using this
  -- conclude by contradiction
  by_contra hno
  push Not at hno
  have hge : 3 ≤ Nat.card (Quotient (MulAction.orbitRel G (Module.Dual P V))) := by
    let F : Fin 3 → Quotient (MulAction.orbitRel G (Module.Dual P V)) :=
      ![Quotient.mk'' 0, Quotient.mk'' f, Quotient.mk'' h]
    have h0 : ∀ φ : Module.Dual P V, φ ≠ 0 →
        (Quotient.mk'' 0 : Quotient (MulAction.orbitRel G (Module.Dual P V))) ≠
          Quotient.mk'' φ := by
      intro φ hφ heq
      have := Quotient.exact' heq
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at this
      obtain ⟨g, hg⟩ := this
      apply hφ
      rw [← inv_smul_smul g φ, hg, hsmulD]
      ext v; simp
    have hfh : (Quotient.mk'' f : Quotient (MulAction.orbitRel G (Module.Dual P V))) ≠
        Quotient.mk'' h := by
      intro heq
      have := Quotient.exact' heq
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at this
      obtain ⟨g, hg⟩ := this
      -- g • h = f, so g⁻¹ • f = h
      apply hno g⁻¹
      rw [← hg, hsmulD]
      ext v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, inv_inv, hρ, inv_mul_cancel, hρ1]
    have hF : Function.Injective F := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [F] at hij ⊢
      · exact h0 f hf hij
      · exact h0 h hh hij
      · exact h0 f hf hij.symm
      · exact hfh hij
      · exact h0 h hh hij.symm
      · exact hfh hij.symm
    have := Nat.card_le_card_of_injective F hF
    simpa using this
  omega

end OMA.E12b

open OMA.E12b in
theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hsemi htr f h hf hh
  classical
  obtain ⟨b, hb⟩ := Algebra.trace_surjective P K 1
  let Φ : Module.Dual K V → Module.Dual P V :=
    fun φ => (Algebra.trace P K).comp (φ.restrictScalars P)
  have hΦ : ∀ φ : Module.Dual K V, ∀ v, Φ φ v = Algebra.trace P K (φ v) := fun _ _ => rfl
  have hΦne : ∀ φ : Module.Dual K V, φ ≠ 0 → Φ φ ≠ 0 := by
    intro φ hφ hc
    obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
      by_contra hc'
      push Not at hc'
      exact hφ (LinearMap.ext hc')
    have := LinearMap.congr_fun hc ((b / φ v) • v)
    rw [hΦ, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, hb] at this
    exact one_ne_zero this
  obtain ⟨g, hg⟩ := core ρ htr (Φ f) (Φ h) (hΦne f hf) (hΦne h hh)
  refine ⟨g, ?_⟩
  have hσ : ∀ a : K, σ g (σ g⁻¹ a) = a := by
    intro a
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  let D : V → K := fun v => σ g (f (ρ g⁻¹ v)) - h v
  have hDlin : ∀ (a : K) (v : V), D (a • v) = a * D v := by
    intro a v
    simp only [D]
    rw [hsemi, map_smul, smul_eq_mul, map_mul, hσ, map_smul, smul_eq_mul, mul_sub]
  have hDtr : ∀ v, Algebra.trace P K (D v) = 0 := by
    intro v
    have := LinearMap.congr_fun hg v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hΦ] at this
    simp only [D, map_sub, Algebra.trace_eq_of_algEquiv, this, sub_self]
  intro v
  by_contra hne
  have hD : D v ≠ 0 := sub_ne_zero.mpr hne
  have := hDtr ((b / D v) • v)
  rw [hDlin, div_mul_cancel₀ _ hD, hb] at this
  exact one_ne_zero this
