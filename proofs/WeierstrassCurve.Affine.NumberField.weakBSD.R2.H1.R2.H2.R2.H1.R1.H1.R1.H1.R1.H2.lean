import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Finite Generation of the Integral Cusp-Form Coefficient Lattice at Fixed Level

Proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1.H1`:
for every positive integer `N`, the `ℤ`-module of sequences `c : ℕ → ℤ` realized as the
positive-index `q`-expansion coefficients `(qExpansion 1 g).coeff (n + 1)` of weight-2 cusp forms
`g : CuspForm (Γ₀(N)) 2` is finitely generated.

The proof combines:
1. Period-scaling of `q`-expansions (`qExpansion N f` vs. `qExpansion 1 f` via
   `ModularFormClass.qExpansion_coeff_unique`).
2. Factorization of `qExpansion N (ModularForm.norm 𝒮ℒ g)` as the product of `qExpansion N`
   of the coset translates over `𝒮ℒ ⧸ Γ₀(N)`, each a modular form for the normal subgroup `Γ(N)`.
3. Level-1 Sturm bound `ModularForm.sturm_bound_levelOne_nat` and `ModularForm.norm_eq_zero_iff`
   to show that truncation to `Fin (B + 1) → ℤ` is injective, whence Noetherianity of
   `Fin (B + 1) → ℤ` over `ℤ` yields a finite generating set.
-/

namespace CuspFormLattice

open UpperHalfPlane ModularForm SlashInvariantForm MatrixGroups CongruenceSubgroup
open scoped Pointwise

/-- The `q`-coordinate satisfies `qParam 1 τ = (qParam N τ) ^ N` for `N > 0`. -/
private lemma qParam_one_eq_pow (N : ℕ) (hN : 0 < N) (τ : ℍ) :
    Function.Periodic.qParam 1 τ = Function.Periodic.qParam (N : ℝ) τ ^ N := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hN0]

/-- Period-scaling identity for `q`-expansions: if `f` is a modular form for `Γ` with both `1`
and `N` (`N > 0`) in `Γ.strictPeriods`, then `(qExpansion N f).coeff r` equals
`(qExpansion 1 f).coeff (r / N)` when `N ∣ r` and `0` otherwise. -/
private lemma qExpansion_nat_coeff {Γ : Subgroup (GL (Fin 2) ℝ)} {F : Type*} [FunLike F ℍ ℂ]
    {k : ℤ} [ModularFormClass F Γ k] {N : ℕ} (hN : 0 < N)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hN_per : (N : ℝ) ∈ Γ.strictPeriods) (f : F) (r : ℕ) :
    (qExpansion (N : ℝ) f).coeff r =
      if N ∣ r then (qExpansion 1 f).coeff (r / N) else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos h1⟩
  let c : ℕ → ℂ := fun r => if N ∣ r then (qExpansion 1 f).coeff (r / N) else 0
  have hhasSum : ∀ τ : ℍ, HasSum (fun r => c r • Function.Periodic.qParam (N : ℝ) τ ^ r) (f τ) := by
    intro τ
    have h1_sum : HasSum (fun m => (qExpansion 1 f).coeff m * Function.Periodic.qParam 1 τ ^ m) (f τ) :=
      ModularForm.hasSum_qExpansion f one_pos h1 τ
    have hinj : Function.Injective (fun m : ℕ => N * m) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_left hN hab
    rw [← hinj.hasSum_iff (f := fun r => c r • Function.Periodic.qParam (N : ℝ) τ ^ r)]
    · refine h1_sum.congr_fun fun m => ?_
      simp only [Function.comp_apply, c, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m hN,
        smul_eq_mul, qParam_one_eq_pow N hN τ, ← pow_mul]
    · intro r hr
      have hndvd : ¬ N ∣ r := by
        rintro ⟨m, rfl⟩
        exact hr ⟨m, rfl⟩
      simp [c, hndvd]
  exact (ModularFormClass.qExpansion_coeff_unique hN_pos hN_per hhasSum r).symm

/-- Every `SL(2, ℤ)`-translate of a `Γ₀(N)` modular form is a modular form for `Γ(N)`. -/
private noncomputable def translateToGamma {N : ℕ} [NeZero N] {k : ℤ}
    (g : CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    (r : 𝒮ℒ) :
    ModularForm ((Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k where
  toFun := (g : ℍ → ℂ) ∣[k] r.val⁻¹
  slash_action_eq' := by
    rintro _ ⟨γ₀, hγ₀, rfl⟩
    obtain ⟨r₀, hr₀⟩ := r.property
    have hconj_mem : r₀⁻¹ * γ₀ * r₀ ∈ Gamma0 N := by
      have hnorm : r₀⁻¹ * γ₀ * r₀ ∈ Gamma N := by
        have := (Gamma_normal N).conj_mem' γ₀ hγ₀ r₀
        simpa [mul_assoc] using this
      simp only [Gamma0_mem, Gamma_mem] at hnorm ⊢
      exact hnorm.2.2.1
    have hconj_gl : r.val⁻¹ * Matrix.SpecialLinearGroup.mapGL ℝ γ₀ * r.val ∈
        (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) := by
      refine ⟨r₀⁻¹ * γ₀ * r₀, hconj_mem, ?_⟩
      simp [← hr₀]
    have hmul : r.val⁻¹ * Matrix.SpecialLinearGroup.mapGL ℝ γ₀ =
        (r.val⁻¹ * Matrix.SpecialLinearGroup.mapGL ℝ γ₀ * r.val) * r.val⁻¹ := by
      group
    rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq g _ hconj_gl]
  holo' := (ModularForm.translate g r.val⁻¹).holo'
  bdd_at_cusps' := by
    intro c hc
    obtain ⟨r₀, hr₀⟩ := r.property
    have hle : (Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ) ≤
        ConjAct.toConjAct (r : GL (Fin 2) ℝ) • ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) := by
      rintro _ ⟨γ₀, hγ₀, rfl⟩
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      have hnorm : r₀⁻¹ * γ₀ * r₀ ∈ Gamma N := by
        have := (Gamma_normal N).conj_mem' γ₀ hγ₀ r₀
        simpa [mul_assoc] using this
      have hmem0 : r₀⁻¹ * γ₀ * r₀ ∈ Gamma0 N := by
        simp only [Gamma0_mem, Gamma_mem] at hnorm ⊢
        exact hnorm.2.2.1
      refine ⟨r₀⁻¹ * γ₀ * r₀, hmem0, ?_⟩
      simp [ConjAct.smul_def, ← hr₀]
    exact (ModularForm.translate g r.val⁻¹).bdd_at_cusps' (hc.mono hle)

/-- `qExpansion` of a finite product of functions with analytic cusp functions at `0` equals
the product of their `q`-expansions. -/
private lemma qExpansion_finset_prod {ι : Type*} [DecidableEq ι] {h : ℝ}
    (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (f i)) 0) :
    AnalyticAt ℂ (cuspFunction h (∏ i ∈ s, f i)) 0 ∧
      qExpansion h (∏ i ∈ s, f i) = ∏ i ∈ s, qExpansion h (f i) := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨?_, ?_⟩
      · have h1 : cuspFunction h (1 : ℍ → ℂ) = 1 := by
          ext q
          rcases eq_or_ne q 0 with rfl | hq
          · simpa [cuspFunction, Function.Periodic.cuspFunction] using! tendsto_const_nhds.limUnder_eq
          · simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero h _ hq]
        simp only [Finset.prod_empty, h1]
        exact analyticAt_const
      · simp [qExpansion_one]
  | insert a s ha ih =>
      have ha_an : AnalyticAt ℂ (cuspFunction h (f a)) 0 := hf a (Finset.mem_insert_self a s)
      have hs_an : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (f i)) 0 :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      obtain ⟨hprod_an, hprod_q⟩ := ih hs_an
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine ⟨?_, ?_⟩
      · rw [cuspFunction_mul ha_an.continuousAt hprod_an.continuousAt]
        exact ha_an.mul hprod_an
      · rw [qExpansion_mul ha_an hprod_an, hprod_q]

/-- Sturm bound for weight-2 cusp forms of level `Γ₀(N)`: if all `q`-expansion coefficients
`(qExpansion 1 g).coeff (n + 1)` vanish for `n ≤ B` (where `B = (2 * [SL(2, ℤ) : Γ₀(N)]) / 12`),
then `g = 0`. -/
theorem cuspForm_eq_zero_of_qExpansion_vanishes {N : ℕ} (hN : 0 < N) :
    let Γ := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    ∃ B : ℕ, ∀ g : CuspForm Γ 2,
      (∀ n ≤ B, (qExpansion 1 g).coeff (n + 1) = 0) → g = 0 := by
  classical
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  dsimp only
  set Γ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  set ΓN : Subgroup (GL (Fin 2) ℝ) := (Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have : Γ.IsArithmetic := by
    have := Gamma0_is_congruence N
    infer_instance
  have : ΓN.IsArithmetic := by
    have := Gamma_is_cong_sub N
    infer_instance
  let 𝒬 := 𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ
  let : Fintype 𝒬 := Fintype.ofFinite 𝒬
  let k : ℕ := 2 * Nat.card 𝒬
  let B : ℕ := k / 12
  refine ⟨B, fun g hg => ?_⟩
  have h1_Γ : (1 : ℝ) ∈ Γ.strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  have hN_Γ : (N : ℝ) ∈ Γ.strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact ⟨(N : ℤ), by simp⟩
  have hN_ΓN : (N : ℝ) ∈ ΓN.strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  have h1_SL : (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    one_mem_strictPeriods_SL
  have hN_SL : (N : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [← CongruenceSubgroup.Gamma_one_coe_eq_SL, CongruenceSubgroup.strictPeriods_Gamma]
    exact ⟨(N : ℤ), by simp⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Step 1: Vanishing of `qExpansion 1 g` up to `B + 1` implies `(N * (B + 1)) ≤ order (qExpansion N g)`
  have hg_coeff0 : (qExpansion 1 g).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero g one_pos h1_Γ
  have hg_vanish_le : ∀ m ≤ B + 1, (qExpansion 1 g).coeff m = 0 := by
    intro m hm
    rcases m with _ | n
    · exact hg_coeff0
    · exact hg n (by omega)
  have hg_N_vanish : ∀ r < N * (B + 1), (qExpansion (N : ℝ) g).coeff r = 0 := by
    intro r hr
    rw [qExpansion_nat_coeff hN h1_Γ hN_Γ g r]
    split_ifs with hdvd
    · apply hg_vanish_le
      have hdiv : r / N < B + 1 := Nat.div_lt_of_lt_mul hr
      omega
    · rfl
  -- Step 2: Factor `qExpansion N (ModularForm.norm 𝒮ℒ g)` over cosets in `𝒬`
  let F := ModularForm.norm 𝒮ℒ g
  have hq_an : ∀ q : 𝒬, AnalyticAt ℂ (cuspFunction (N : ℝ) (quotientFunc g q)) 0 := by
    intro q
    induction q using Quotient.inductionOn with
    | h r =>
        have htr : (translateToGamma g r : ℍ → ℂ) = quotientFunc g ⟦r⟧ := rfl
        rw [← htr]
        exact ModularFormClass.analyticAt_cuspFunction_zero (translateToGamma g r) hN_pos hN_ΓN
  have hF_qN : qExpansion (N : ℝ) F = ∏ q : 𝒬, qExpansion (N : ℝ) (quotientFunc g q) := by
    have hcoe : (F : ℍ → ℂ) = ∏ q : 𝒬, quotientFunc g q := by
      ext τ
      simp only [F, ModularForm.coe_norm, Finset.prod_apply]
      convert rfl
    rw [hcoe]
    exact (qExpansion_finset_prod Finset.univ (fun q => quotientFunc g q) (fun q _ => hq_an q)).2
  have h1_factor : quotientFunc g (⟦1⟧ : 𝒬) = (g : ℍ → ℂ) := by
    simp [quotientFunc_mk]
  have hdvd_qN : qExpansion (N : ℝ) g ∣ qExpansion (N : ℝ) F := by
    rw [hF_qN, ← h1_factor]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  obtain ⟨Q, hQ⟩ := hdvd_qN
  have hF_N_vanish : ∀ r < N * (B + 1), (qExpansion (N : ℝ) F).coeff r = 0 := by
    have hg_ord : (↑(N * (B + 1)) : ℕ∞) ≤ (qExpansion (N : ℝ) g).order := by
      by_contra hlt
      push Not at hlt
      have hne : qExpansion (N : ℝ) g ≠ 0 := by
        intro h0
        rw [h0, PowerSeries.order_zero] at hlt
        exact not_lt_of_ge le_top hlt
      have hlt_top : (qExpansion (N : ℝ) g).order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hne
      set ord := (qExpansion (N : ℝ) g).order.toNat
      have hord_lt : ord < N * (B + 1) := by
        rw [← ENat.natCast_toNat hlt_top] at hlt
        exact Nat.cast_lt.mp hlt
      exact PowerSeries.coeff_order hne (hg_N_vanish ord hord_lt)
    have hF_ord_N : (↑(N * (B + 1)) : ℕ∞) ≤ (qExpansion (N : ℝ) F).order := by
      rw [hQ, PowerSeries.order_mul]
      exact le_trans hg_ord le_self_add
    intro r hr
    exact PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.mpr hr) hF_ord_N)
  -- Step 3: Pull back to `qExpansion 1 F` and apply level-1 Sturm bound
  have hF_1_vanish : ∀ m ≤ B, (qExpansion 1 F).coeff m = 0 := by
    intro m hm
    have hmul_lt : N * m < N * (B + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hN
    have h0 := hF_N_vanish (N * m) hmul_lt
    rw [qExpansion_nat_coeff hN h1_SL hN_SL F (N * m)] at h0
    simpa [Nat.mul_div_cancel_left m hN] using h0
  have hF_order : (↑B : ℕ∞) < (qExpansion 1 F).order := by
    by_contra hle
    push Not at hle
    have hne : qExpansion 1 F ≠ 0 := by
      intro h0
      rw [h0, PowerSeries.order_zero] at hle
      exact absurd hle (not_le_of_gt (ENat.natCast_lt_top B))
    have hlt_top : (qExpansion 1 F).order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hne
    set ord := (qExpansion 1 F).order.toNat
    have hord_eq : (qExpansion 1 F).order = (ord : ℕ∞) := (ENat.natCast_toNat hlt_top).symm
    have hord_le : ord ≤ B := by
      rw [hord_eq] at hle
      exact Nat.cast_le.mp hle
    have hcoeff_ne : (qExpansion 1 F).coeff ord ≠ 0 :=
      PowerSeries.coeff_order hne
    exact hcoeff_ne (hF_1_vanish ord hord_le)
  have hF_zero : F = 0 := by
    have hk_eq : (2 : ℤ) * ↑(Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ)) = (k : ℤ) := by
      dsimp only [k, 𝒬]
      push_cast
      rfl
    let F' : ModularForm 𝒮ℒ (k : ℤ) := ModularForm.mcast hk_eq F rfl
    have hF'_order : (↑(k / 12) : ℕ∞) < (qExpansion 1 F').order := by
      simpa [F', B] using hF_order
    have hF'_zero : F' = 0 := ModularForm.sturm_bound_levelOne_nat hF'_order
    exact (ModularForm.mcast_eq_zero_iff hk_eq rfl F).mp hF'_zero
  have hg_coe_zero : (g : ℍ → ℂ) = 0 := (ModularForm.norm_eq_zero_iff 𝒮ℒ g).mp hF_zero
  exact DFunLike.coe_injective hg_coe_zero

end CuspFormLattice

theorem oma_aux_3489d2e1ff :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro N
  dsimp only
  intro hN
  set Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have h1_Γ : (1 : ℝ) ∈ Γ.strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨B, hSturm⟩ := CuspFormLattice.cuspForm_eq_zero_of_qExpansion_vanishes hN
  -- Define the `ℤ`-submodule of integral positive-index `q`-expansion coefficient sequences
  let M : Submodule ℤ (ℕ → ℤ) :=
    { carrier := { c | ∃ g : CuspForm Γ 2, ∀ n, (UpperHalfPlane.qExpansion 1 g).coeff (n + 1) = (c n : ℂ) }
      zero_mem' := ⟨0, fun n => by simp [UpperHalfPlane.qExpansion_zero]⟩
      add_mem' := by
        rintro c₁ c₂ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
        refine ⟨g₁ + g₂, fun n => ?_⟩
        change (UpperHalfPlane.qExpansion 1 (⇑g₁ + ⇑g₂)).coeff (n + 1) = ((c₁ n + c₂ n : ℤ) : ℂ)
        rw [ModularForm.qExpansion_add one_pos h1_Γ g₁ g₂, map_add, hg₁ n, hg₂ n]
        push_cast
        rfl
      smul_mem' := by
        rintro r c ⟨g, hg⟩
        refine ⟨(r : ℂ) • g, fun n => ?_⟩
        change (UpperHalfPlane.qExpansion 1 ((r : ℂ) • ⇑g)).coeff (n + 1) = ((r * c n : ℤ) : ℂ)
        rw [ModularForm.qExpansion_smul one_pos h1_Γ (r : ℂ) g, PowerSeries.coeff_smul, hg n]
        simp [smul_eq_mul] }
  -- Truncation map `M →ₗ[ℤ] (Fin (B + 1) → ℤ)` is injective by Sturm's bound
  let π : M →ₗ[ℤ] (Fin (B + 1) → ℤ) :=
    { toFun := fun x k => x.1 k.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ_inj : Function.Injective π := by
    intro ⟨c₁, ⟨g₁, hg₁⟩⟩ ⟨c₂, ⟨g₂, hg₂⟩⟩ hEq
    have hdiff_vanish : ∀ n ≤ B, (UpperHalfPlane.qExpansion 1 (g₁ - g₂)).coeff (n + 1) = 0 := by
      intro n hn
      have hkn : c₁ n = c₂ n := congr_fun hEq ⟨n, Nat.lt_succ_of_le hn⟩
      change (UpperHalfPlane.qExpansion 1 (⇑g₁ - ⇑g₂)).coeff (n + 1) = 0
      rw [ModularForm.qExpansion_sub one_pos h1_Γ g₁ g₂, map_sub, hg₁ n, hg₂ n, hkn, sub_self]
    have hg_eq : g₁ = g₂ := sub_eq_zero.mp (hSturm (g₁ - g₂) hdiff_vanish)
    apply Subtype.ext
    ext n
    have hcast : (c₁ n : ℂ) = (c₂ n : ℂ) := by
      rw [← hg₁ n, ← hg₂ n, hg_eq]
    exact Int.cast_injective hcast
  -- `Fin (B + 1) → ℤ` is Noetherian over `ℤ`, hence `M` is finitely generated
  have hrange_fg : (LinearMap.range π).FG := IsNoetherian.noetherian (LinearMap.range π)
  have hM_fin : Module.Finite ℤ M := by
    have : Module.Finite ℤ (LinearMap.range π) := Module.Finite.iff_fg.mpr hrange_fg
    exact Module.Finite.equiv (LinearEquiv.ofInjective π hπ_inj).symm
  obtain ⟨d, v, hv⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
  choose f hf using fun i : Fin d => (v i).2
  refine ⟨d, f, fun i => (v i).1, hf, fun g c hg => ?_⟩
  have hmem : (⟨c, ⟨g, hg⟩⟩ : M) ∈ Submodule.span ℤ (Set.range v) := by
    rw [hv]
    trivial
  obtain ⟨x, hx⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.mp hmem
  refine ⟨x, fun n => ?_⟩
  have hxn := congr_arg (fun y : M => y.1 n) hx
  simpa [Finset.sum_apply, smul_eq_mul] using hxn.symm

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1.H2]
  intros
  have aux2 := oma_aux_3489d2e1ff
  dsimp only [OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1.H1] at aux2
  apply aux2
  all_goals assumption
