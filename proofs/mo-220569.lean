import OMAStatements.S_mo_220569
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.Petersson

namespace Mo220569

open OMA.S_mo_220569 CongruenceSubgroup MeasureTheory
open Complex hiding Gamma
open UpperHalfPlane hiding I
open Finset (range Ico mem_range mem_Ico sum_congr mul_sum sum_mul sum_eq_zero sum_insert
  sum_singleton sum_empty sum_add_distrib sum_sub_distrib sum_range_succ sum_range_zero
  sum_bij sum_filter sum_subset mem_filter mem_insert mem_univ sum_div sum_comm card_fin)
open Filter (Tendsto atTop Eventually frequently_iff mem_atTop_sets Ici_mem_atTop)
open Matrix (mul_apply of_apply cons_val_zero cons_val_one det_fin_two adjugate_fin_two)
open Nat (Coprime divisors mem_divisors dvd_of_mem_divisors pos_of_mem_divisors
  mul_div_cancel_left div_div_eq_div_mul)
open SlashAction (slash_mul slash_one map)
open SlashInvariantForm (quotientFunc)
open Fin (sum_univ_two)
open Function (comp_apply)
open ModularGroup (coe_T_zpow)
open ZMod (unitOfCoprime intCast_zmod_eq_zero_iff_dvd natCast_zmod_val val_natCast_of_lt
  natCast_eq_zero_iff val_lt natCast_self)

private abbrev GL2R : Type := Matrix.GeneralLinearGroup (Fin 2) ℝ
private abbrev M2 (R : Type*) : Type _ := Matrix (Fin 2) (Fin 2) R
private noncomputable abbrev mGL : SL2Z →* GL2R :=
  Matrix.SpecialLinearGroup.mapGL ℝ
private abbrev MDiff (f : ℍ → ℂ) : Prop :=
  MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f
private noncomputable abbrev mT : SL2Z := ModularGroup.T
private noncomputable abbrev mS : SL2Z := ModularGroup.S
private abbrev S2 (N : ℕ) : Type := S2Gamma1 N
private abbrev IsDM : ℕ → ℤ → SL2Z → Prop := IsDiamondMatrix
private abbrev DC (N : ℕ) : Type := DirichletCharacter ℂ N

private noncomputable abbrev gamma1Sub (N : ℕ) : Subgroup GL2R := (Gamma1 N).map mGL

private noncomputable abbrev slGL : Subgroup (GL2R) := MonoidHom.range (mGL :
    SL2Z →* GL2R)

private lemma sl_app (k : ℤ) (γ : SL2Z) (f : ℍ → ℂ)
    (z : ℍ) :
    map k (mGL γ) f z =
      f (γ • z) * (((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) ^ (-k)) := by
  have h : map k γ f z =
      f (γ • z) * (((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) ^ (-k)) := by
    rw [ModularForm.SL_slash_apply]; simp [UpperHalfPlane.denom, zpow_neg]
  exact h

private lemma sl_det_two (γ : SL2Z) :
    γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
  have h := γ.2
  rw [det_fin_two] at h; exact h

private lemma sl_neg_smul (γ : SL2Z) (z : ℍ) :
    (-γ) • z = γ • z := by
  ext
  rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  have h00 : ((-γ).1 0 0 : ℂ) = -(γ.1 0 0 : ℂ) := by simp
  have h01 : ((-γ).1 0 1 : ℂ) = -(γ.1 0 1 : ℂ) := by simp
  have h10 : ((-γ).1 1 0 : ℂ) = -(γ.1 1 0 : ℂ) := by simp
  have h11 : ((-γ).1 1 1 : ℂ) = -(γ.1 1 1 : ℂ) := by simp
  change (((-γ).1 0 0 : ℂ) * (z : ℂ) + ((-γ).1 0 1 : ℂ)) /
    (((-γ).1 1 0 : ℂ) * (z : ℂ) + ((-γ).1 1 1 : ℂ)) =
    ((γ.1 0 0 : ℂ) * (z : ℂ) + (γ.1 0 1 : ℂ)) / ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ))
  rw [h00, h01, h10, h11]
  have hnd : -(γ.1 1 0 : ℂ) * (z : ℂ) + -(γ.1 1 1 : ℂ) =
      -((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) := by ring
  have hnn : -(γ.1 0 0 : ℂ) * (z : ℂ) + -(γ.1 0 1 : ℂ) =
      -((γ.1 0 0 : ℂ) * (z : ℂ) + (γ.1 0 1 : ℂ)) := by ring
  rw [hnd, hnn, neg_div_neg_eq]

private lemma sl_mk (a b c d : ℤ) (h : a * d - b * c = 1) :
    (Matrix.of ![![a, b], ![c, d]]).det = 1 := by
  simpa [det_fin_two] using h

private def mkSL (a b c d : ℤ) (h : a * d - b * c = 1) : SL2Z :=
  ⟨Matrix.of ![![a, b], ![c, d]], sl_mk a b c d h⟩

private lemma s2_qExp_per (N : ℕ) (f : S2 N) :
    Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + (1 : ℝ)).im := by simp [hw]
    have hT : mT ∈ Gamma1 N := by rw [Gamma1_mem]; simp [mT]
    have hinv : map (2 : ℤ) (mGL mT)
        (f : ℍ → ℂ) ⟨w, hw⟩ = f ⟨w, hw⟩ :=
      congr_fun (f.slash_action_eq' _ ⟨mT, hT, rfl⟩) ⟨w, hw⟩
    rw [sl_app] at hinv
    have hden : ((mT.1 1 0 : ℂ) * w + (mT.1 1 1 : ℂ)) = 1 := by simp [mT]
    have hTz : mT • (⟨w, hw⟩ : ℍ) = ⟨w + (1 : ℝ), hw1⟩ := by
      ext
      have h1 := congr_arg (fun u : ℍ => (u : ℂ))
        (modular_T_zpow_smul (⟨w, hw⟩ : ℍ) 1)
      simpa [coe_vadd, add_comm] using h1
    simp only [comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw1]
    rw [← hTz, ← hinv, hden]
    simp
  · have hle : w.im ≤ 0 := not_lt.mp hw
    have hle1 : (w + (1 : ℝ)).im ≤ 0 := by simpa using hle
    simp only [comp_apply, ofComplex_apply_of_im_nonpos hle,
      ofComplex_apply_of_im_nonpos hle1]

private lemma s2_zeroAtInf_sl {N : ℕ} [NeZero N] (f : S2 N) (γ : SL2Z) :
    IsZeroAtImInfty
      (map (2 : ℤ) (mGL γ)
        (f : ℍ → ℂ)) := by
  have hc : IsCusp (mGL γ • (OnePoint.infty : OnePoint ℝ))
      (gamma1Sub N) :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (gamma1Sub N)).mpr
      (isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩)
  exact f.zero_at_cusps' hc (mGL γ) rfl

private lemma s2_isBoundedAtImInfty {N : ℕ} [NeZero N] (f : S2 N) :
    IsBoundedAtImInfty (f : ℍ → ℂ) := by
  simpa using (s2_zeroAtInf_sl f 1).isBoundedAtImInfty

private lemma qExpansion_coeff_nat_scale {N : ℕ} [NeZero N] (g : ℍ → ℂ)
    (h1per : Function.Periodic (g ∘ ofComplex) (1 : ℝ))
    (hhol : MDiff g)
    (hbdd : IsBoundedAtImInfty g) (m : ℕ) :
    (qExpansion (N : ℝ) g).coeff m =
      if N ∣ m then (qExpansion (1 : ℝ) g).coeff (m / N) else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNper : Function.Periodic (g ∘ ofComplex) (N : ℝ) := by
    intro w
    have h := h1per.nat_mul N w
    simpa only [ofReal_one, mul_one, ofReal_natCast] using h
  have han1 : AnalyticAt ℂ (cuspFunction (1 : ℝ) g) 0 :=
    analyticAt_cuspFunction_zero zero_lt_one h1per hhol hbdd
  have hanN : AnalyticAt ℂ (cuspFunction (N : ℝ) g) 0 :=
    analyticAt_cuspFunction_zero hNpos hNper hhol hbdd
  have heq : cuspFunction (N : ℝ) g =ᶠ[nhds (0 : ℂ)]
      fun q : ℂ => cuspFunction (1 : ℝ) g (q ^ N) := by
    have hcont : ContinuousAt
        (fun q : ℂ => cuspFunction (N : ℝ) g q -
          cuspFunction (1 : ℝ) g (q ^ N)) 0 := by
      refine hanN.continuousAt.sub ?_
      have h0 : (0 : ℂ) ^ N = 0 := zero_pow (NeZero.ne N)
      have han1' : ContinuousAt (cuspFunction (1 : ℝ) g) ((0 : ℂ) ^ N) :=
        h0.symm ▸ han1.continuousAt
      exact ContinuousAt.comp han1' (continuous_pow N).continuousAt
    have hne0_eq : ∀ q : ℂ, q ≠ 0 → cuspFunction (N : ℝ) g q =
          cuspFunction (1 : ℝ) g (q ^ N) := by
      intro q hq0
      have hpow_ne : q ^ N ≠ 0 := pow_ne_zero N hq0
      rw [cuspFunction, cuspFunction,
        Function.Periodic.cuspFunction_eq_of_nonzero (N : ℝ) _ hq0,
        Function.Periodic.cuspFunction_eq_of_nonzero (1 : ℝ) _ hpow_ne]
      have hqeq : Function.Periodic.qParam (1 : ℝ)
          (Function.Periodic.invQParam (N : ℝ) q) =
          Function.Periodic.qParam (1 : ℝ)
            (Function.Periodic.invQParam (1 : ℝ) (q ^ N)) := by
        rw [Function.Periodic.qParam_right_inv one_ne_zero hpow_ne]
        have hqN : Function.Periodic.qParam (N : ℝ)
            (Function.Periodic.invQParam (N : ℝ) q) = q :=
          Function.Periodic.qParam_right_inv hNpos.ne' hq0
        conv_rhs => rw [← hqN]
        simp only [Function.Periodic.qParam, ← exp_nat_mul]; congr 1
        have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        simp only [ofReal_one, div_one, ofReal_natCast]; field_simp
      simp only [Function.Periodic.qParam, ofReal_one, div_one] at hqeq
      obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp hqeq
      have h2pi : (2 : ℂ) * ↑Real.pi * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
          (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hk' : Function.Periodic.invQParam (N : ℝ) q =
          Function.Periodic.invQParam (1 : ℝ) (q ^ N) + (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        linear_combination hk
      have hper_k : (g ∘ ofComplex)
          (Function.Periodic.invQParam (1 : ℝ) (q ^ N) + (k : ℂ)) =
          (g ∘ ofComplex)
            (Function.Periodic.invQParam (1 : ℝ) (q ^ N)) := by
        simpa using h1per.int_mul k (Function.Periodic.invQParam (1 : ℝ) (q ^ N))
      rw [hk', hper_k]
    filter_upwards [Filter.univ_mem] with q _
    by_cases hq0 : q = 0
    · subst hq0
      have hlim : Tendsto
          (fun z : ℂ => cuspFunction (N : ℝ) g z -
            cuspFunction (1 : ℝ) g (z ^ N))
          (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
          (nhds (cuspFunction (N : ℝ) g 0 -
            cuspFunction (1 : ℝ) g ((0 : ℂ) ^ N))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hev0 : ∀ᶠ z : ℂ in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ,
          cuspFunction (N : ℝ) g z -
            cuspFunction (1 : ℝ) g (z ^ N) = 0 := by
        filter_upwards [self_mem_nhdsWithin] with z hzne
        rw [hne0_eq z (Set.mem_compl_singleton_iff.mp hzne), sub_self]
      exact sub_eq_zero.mp (tendsto_nhds_unique (hlim.congr' hev0) tendsto_const_nhds)
    · exact hne0_eq q hq0
  have hsum_ball : ∀ᶠ q : ℂ in nhds (0 : ℂ), HasSum (fun k : ℕ =>
        (if N ∣ k then (qExpansion (1 : ℝ) g).coeff (k / N) else 0) * q ^ k)
        (cuspFunction (N : ℝ) g q) := by
    have hcont_pow : ContinuousAt (fun q : ℂ => q ^ N) 0 := (continuous_pow N).continuousAt
    have hev1 : ∀ᶠ w : ℂ in nhds (0 : ℂ),
        HasSum (fun t : ℕ => (qExpansion (1 : ℝ) g).coeff t * w ^ t)
          (cuspFunction (1 : ℝ) g w) := by
      filter_upwards [han1.hasFPowerSeriesAt.eventually_hasSum] with w hw
      have h0 : (0 : ℂ) + w = w := zero_add w
      rw [h0] at hw
      refine hw.congr_fun fun t => ?_
      simp [qExpansion_coeff, div_eq_inv_mul, mul_comm]
    have hmem : ∀ᶠ q : ℂ in nhds (0 : ℂ),
        HasSum (fun t : ℕ => (qExpansion (1 : ℝ) g).coeff t * (q ^ N) ^ t)
          (cuspFunction (1 : ℝ) g (q ^ N)) :=
      hcont_pow.eventually (by simpa [zero_pow (NeZero.ne N)] using hev1)
    filter_upwards [heq, hmem] with q hqeq hs
    rw [hqeq]
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ (NeZero.ne N)) ?_).mp ?_
    · intro k hk
      have hnd : ¬ N ∣ k := fun ⟨t, ht⟩ => hk ⟨t, ht.symm⟩
      simp [hnd]
    · refine hs.congr_fun fun t => ?_
      simp [comp_apply, mul_div_cancel_left t (NeZero.pos N), pow_mul]
  have hfp2 : HasFPowerSeriesAt (cuspFunction (N : ℝ) g)
      (FormalMultilinearSeries.ofScalars ℂ fun k : ℕ =>
        if N ∣ k then (qExpansion (1 : ℝ) g).coeff (k / N) else 0) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hsum_ball] with q hq
    rw [zero_add]
    refine hq.congr_fun fun k => ?_
    simp [smul_eq_mul, mul_comm]
  have hfpN : HasFPowerSeriesAt (cuspFunction (N : ℝ) g)
      (FormalMultilinearSeries.ofScalars ℂ fun k : ℕ =>
        (qExpansion (N : ℝ) g).coeff k) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hanN.hasFPowerSeriesAt.eventually_hasSum] with q hq
    refine hq.congr_fun fun k => ?_
    simp [qExpansion_coeff, div_eq_inv_mul]
  have heq_ser := hfpN.eq_formalMultilinearSeries hfp2
  simpa using congr_arg (fun p => FormalMultilinearSeries.coeff p m) heq_ser

private lemma s2_zero_prefix {N : ℕ} [NeZero N] (f : S2 N) :
    let idx := Nat.card (slGL ⧸ (gamma1Sub N).subgroupOf slGL)
    (∀ m : ℕ, m ≤ (2 * idx) / 12 → (qExpansion (1 : ℝ) (f : ℍ → ℂ)).coeff m = 0) →
    f = 0 := by
  intro idx hcoeff
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let F : ModularForm slGL ((2 : ℤ) * (idx : ℤ)) := ModularForm.norm slGL f
  suffices hF : F = 0 by
    have h0 : (f : ℍ → ℂ) = 0 :=
      (ModularForm.norm_eq_zero_iff slGL (f := f)).mp hF
    exact CuspForm.ext (congr_fun h0)
  apply ModularForm.sturm_bound_levelOne
  have hto : ((2 : ℤ) * (idx : ℤ)).toNat = 2 * idx := by omega
  rw [hto]
  refine lt_of_lt_of_le
    (show ((2 * idx / 12 : ℕ) : ENat) < ((2 * idx / 12 + 1 : ℕ) : ENat) from
      by exact_mod_cast Nat.lt_succ_self (2 * idx / 12)) ?_
  refine PowerSeries.le_order _ _ fun m hm => ?_
  have hm' : m ≤ (2 * idx) / 12 := Nat.lt_succ_iff.mp (by exact_mod_cast hm)
  have hscale : (qExpansion (N : ℝ) (F : ℍ → ℂ)).coeff (N * m) =
      (qExpansion (1 : ℝ) (F : ℍ → ℂ)).coeff m := by
    have h1per : Function.Periodic ((F : ℍ → ℂ) ∘ ofComplex)
        (1 : ℝ) := by
      intro w
      by_cases hw : 0 < w.im
      · have hw1 : 0 < (w + (1 : ℝ)).im := by simp [hw]
        have hinv : map ((2 : ℤ) * (idx : ℤ))
            (mGL mT)
            (F : ℍ → ℂ) ⟨w, hw⟩ = F ⟨w, hw⟩ :=
          congr_fun (F.slash_action_eq' _ ⟨mT, rfl⟩) ⟨w, hw⟩
        rw [sl_app] at hinv
        have hTz : mT • (⟨w, hw⟩ : ℍ) = ⟨w + (1 : ℝ), hw1⟩ := by
          ext
          have h1 := congr_arg (fun u : ℍ => (u : ℂ))
            (modular_T_zpow_smul (⟨w, hw⟩ : ℍ) 1)
          simpa [coe_vadd, add_comm] using h1
        simp only [comp_apply, ofComplex_apply_of_im_pos hw,
          ofComplex_apply_of_im_pos hw1]
        rw [← hTz, ← hinv]; simp [mT]
      · have hle : w.im ≤ 0 := not_lt.mp hw
        have hle1 : (w + (1 : ℝ)).im ≤ 0 := by simpa using hle
        simp only [comp_apply, ofComplex_apply_of_im_nonpos hle,
          ofComplex_apply_of_im_nonpos hle1]
    have hFbdd : IsBoundedAtImInfty (F : ℍ → ℂ) := by
      simpa using F.bdd_at_cusps' (isCusp_SL2Z_iff'.mpr ⟨1, rfl⟩) 1 (by simp)
    rw [qExpansion_coeff_nat_scale (N := N) (F : ℍ → ℂ) h1per F.holo' hFbdd (N * m)]
    simp [mul_div_cancel_left m (NeZero.pos N)]
  rw [← hscale]
  classical
  let Q := slGL ⧸ (gamma1Sub N).subgroupOf slGL
  have : Subgroup.FiniteIndex ((gamma1Sub N).subgroupOf slGL) := inferInstance
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  have hfactor : ∀ q : Q, AnalyticAt ℂ (cuspFunction (N : ℝ)
        (quotientFunc (f := f.1) q)) 0 ∧
      Function.Periodic (quotientFunc (f := f.1) q ∘
        ofComplex) (N : ℝ) := by
    intro q
    obtain ⟨rsub, rfl⟩ := Quotient.exists_rep q
    rcases rsub with ⟨r, hr⟩
    have hr' := hr
    obtain ⟨γ, hγ⟩ := hr'
    have hper : Function.Periodic
        (quotientFunc (f := f.1) ⟦⟨r, hr⟩⟧ ∘ ofComplex)
        (N : ℝ) := by
      intro w
      by_cases hw : 0 < w.im
      · have hwN : 0 < (w + (N : ℝ)).im := by simp [hw]
        have hTN : mT ^ (N : ℤ) ∈ Gamma N := ModularGroup_T_pow_mem_Gamma N N dvd_rfl
        have hconj : γ⁻¹ * mT ^ (N : ℤ) * γ⁻¹⁻¹ ∈ Gamma1 N := by
          have hn : γ⁻¹ * mT ^ (N : ℤ) * γ⁻¹⁻¹ ∈ Gamma N := (Gamma_normal N).conj_mem _ hTN γ⁻¹
          rw [Gamma_mem] at hn; rw [Gamma1_mem]; exact ⟨hn.1, hn.2.2.2, hn.2.2.1⟩
        simp only [comp_apply, ofComplex_apply_of_im_pos hw,
          ofComplex_apply_of_im_pos hwN,
          quotientFunc, Quotient.lift_mk]
        have hstep : (⟨w + (N : ℝ), hwN⟩ : ℍ) =
            mT ^ (N : ℤ) • (⟨w, hw⟩ : ℍ) := by
          ext
          have h1 := congr_arg (fun u : ℍ => (u : ℂ))
            (modular_T_zpow_smul (⟨w, hw⟩ : ℍ) (N : ℤ))
          simpa [coe_vadd, add_comm] using h1.symm
        have hr_inv : (r⁻¹ : GL2R) =
            mGL γ⁻¹ := by
          rw [← hγ, ← map_inv]
        change map (2 : ℤ) r⁻¹ (f : ℍ → ℂ) ⟨w + (N : ℝ), hwN⟩ = map (2 : ℤ)
          r⁻¹ (f
          : ℍ → ℂ) ⟨w, hw⟩
        rw [hr_inv, hstep]
        have htsl : map (2 : ℤ)
            (mGL (mT ^ (N : ℤ)))
            (map (2 : ℤ) (mGL γ⁻¹)
              (f : ℍ → ℂ)) ⟨w, hw⟩ =
            map (2 : ℤ) (mGL γ⁻¹)
              (f : ℍ → ℂ) ⟨w, hw⟩ := by
          rw [← slash_mul, ← map_mul]
          have hmul : γ⁻¹ * mT ^ (N : ℤ) =
              (γ⁻¹ * mT ^ (N : ℤ) * γ⁻¹⁻¹) * γ⁻¹ := by group
          rw [hmul, map_mul, slash_mul]
          have hf0 : map (2 : ℤ)
              (mGL (γ⁻¹ * mT ^ (N : ℤ) * γ⁻¹⁻¹))
              (f : ℍ → ℂ) = (f : ℍ → ℂ) :=
            f.slash_action_eq' _ ⟨_, hconj, rfl⟩
          rw [hf0]
        rw [← htsl, sl_app 2 (mT ^ (N : ℤ))
            (map (2 : ℤ) (mGL γ⁻¹)
              (f : ℍ → ℂ)) ⟨w, hw⟩]
        have hTNmat : (mT ^ (N : ℤ)).1 = Matrix.of ![![1, (N : ℤ)], ![0, 1]] := by
          simpa using coe_T_zpow (N : ℤ)
        have h10 : ((mT ^ (N : ℤ)).1 1 0 : ℂ) = 0 := by rw [hTNmat]; simp
        have h11 : ((mT ^ (N : ℤ)).1 1 1 : ℂ) = 1 := by rw [hTNmat]; simp
        rw [h10, h11]; simp
      · have hle : w.im ≤ 0 := not_lt.mp hw
        have hleN : (w + (N : ℝ)).im ≤ 0 := by simpa using hle
        simp only [comp_apply, ofComplex_apply_of_im_nonpos hle,
          ofComplex_apply_of_im_nonpos hleN]
    have hhol : MDiff
        (quotientFunc (f := f.1) ⟦⟨r, hr⟩⟧) := by
      simpa [quotientFunc] using f.holo'.slash (k := (2 : ℤ)) r⁻¹
    have hbdd : IsBoundedAtImInfty
        (quotientFunc (f := f.1) ⟦⟨r, hr⟩⟧) := by
      have hr_inv : (r⁻¹ : GL2R) =
          mGL γ⁻¹ := by rw [← hγ, ← map_inv]
      have hz := s2_zeroAtInf_sl f γ⁻¹
      simpa [quotientFunc, hr_inv] using hz.isBoundedAtImInfty
    exact ⟨analyticAt_cuspFunction_zero hNpos hper hhol hbdd, hper⟩
  have hprod_q : ∀ s : Finset Q, qExpansion (N : ℝ)
        (fun τ : ℍ => ∏ q ∈ s, quotientFunc (f := f.1) q τ) =
      ∏ q ∈ s, qExpansion (N : ℝ)
        (quotientFunc (f := f.1) q) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa [Pi.one_def] using qExpansion_one (N : ℝ)
    | insert a s ha ih =>
      have hmul_fn : (fun τ : ℍ =>
          ∏ q ∈ insert a s, quotientFunc (f := f.1) q τ) =
          (quotientFunc (f := f.1) a) *
          (fun τ : ℍ =>
            ∏ q ∈ s, quotientFunc (f := f.1) q τ) := by
        ext τ; simp [Finset.prod_insert ha]
      have hps_per : Function.Periodic
          ((fun τ : ℍ =>
            ∏ q ∈ s, quotientFunc (f := f.1) q τ) ∘
            ofComplex) (N : ℝ) := by
        intro w
        simp only [comp_apply]
        exact Finset.prod_congr rfl fun q _ => (hfactor q).2 w
      have hps_an : AnalyticAt ℂ (cuspFunction (N : ℝ)
          (fun τ : ℍ =>
            ∏ q ∈ s, quotientFunc (f := f.1) q τ)) 0 := by
        have hhol : MDiff (fun τ : ℍ =>
            ∏ q ∈ s, quotientFunc (f := f.1) q τ) := by
          have hp : MDiff
              (∏ q ∈ s, quotientFunc (f := f.1) q) :=
            MDifferentiable.prod fun q _ => by
              induction q using Quotient.inductionOn with
              | h rsub =>
                rcases rsub with ⟨r, hr⟩
                simpa [quotientFunc] using f.holo'.slash (k := (2 : ℤ)) r⁻¹
          have hfeq : (∏ q ∈ s, quotientFunc (f := f.1) q) = fun τ : ℍ =>
                ∏ q ∈ s, quotientFunc (f := f.1) q τ := by
            ext τ; simp [Finset.prod_apply]
          rwa [hfeq] at hp
        have hbdd : IsBoundedAtImInfty (fun τ : ℍ =>
            ∏ q ∈ s, quotientFunc (f := f.1) q τ) := by
          rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
          have h1eq : (1 : ℍ → ℝ) = fun _ => ∏ _q ∈ s, (1 : ℝ) := by ext; simp
          rw [h1eq]
          refine Asymptotics.IsBigO.finsetProd fun q _ => ?_
          induction q using Quotient.inductionOn with
          | h rsub =>
            rcases rsub with ⟨r, hr⟩
            have hr0 := hr
            obtain ⟨γ, hγ⟩ := hr0
            have hr_inv : (r⁻¹ : GL2R) =
                mGL γ⁻¹ := by rw [← hγ, ← map_inv]
            have hb : Asymptotics.IsBigO atImInfty
                (map (2 : ℤ) (mGL γ⁻¹)
                  (f : ℍ → ℂ)) (1 : ℍ → ℝ) :=
              (s2_zeroAtInf_sl f γ⁻¹).isBoundedAtImInfty
            have hqeq : quotientFunc (f := f.1) ⟦⟨r, hr⟩⟧ = map (2 :
              ℤ)
              (mGL γ⁻¹)
                  (f : ℍ → ℂ) := by
              ext τ; simp [quotientFunc, hr_inv]
            rwa [hqeq]
        exact analyticAt_cuspFunction_zero hNpos hps_per hhol hbdd
      rw [hmul_fn, qExpansion_mul (hfactor a).1 hps_an, ih, Finset.prod_insert ha]
  have hFcoe : (F : ℍ → ℂ) = fun τ => ∏ q ∈ (Finset.univ : Finset Q),
        quotientFunc (f := f.1) q τ := by
    ext τ
    have hfn := congr_fun (ModularForm.coe_norm slGL f) τ
    rw [hfn, Finset.prod_apply]
    rfl
  rw [hFcoe, hprod_q]
  let q1 : Q := ⟦(1 : slGL)⟧
  have hq1_eq : quotientFunc (f := f.1) q1 = (f : ℍ → ℂ) := by
    ext τ; simp [q1, quotientFunc]
  have hq1_coeff : ∀ j : ℕ, j ≤ N * m → (qExpansion (N : ℝ)
        (quotientFunc (f := f.1) q1)).coeff j = 0 := by
    intro j hj
    rw [hq1_eq, qExpansion_coeff_nat_scale (N := N) (f : ℍ → ℂ)
      (s2_qExp_per N f) f.holo' (s2_isBoundedAtImInfty f) j]
    by_cases hd : N ∣ j
    · obtain ⟨r, rfl⟩ := hd
      have hr : r ≤ (2 * idx) / 12 := le_trans (Nat.le_of_mul_le_mul_left hj (NeZero.pos N)) hm'
      simp [mul_div_cancel_left r (NeZero.pos N), hcoeff r hr]
    · simp [hd]
  rw [PowerSeries.coeff_prod]
  refine sum_eq_zero fun l hl => ?_
  have hle : l q1 ≤ N * m := by
    have hlsum : (Finset.univ : Finset Q).sum l = N * m := (Finset.mem_finsuppAntidiag.mp hl).1
    rw [← hlsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ q1)
  exact Finset.prod_eq_zero (mem_univ q1) (hq1_coeff (l q1) hle)

private theorem finDim_s2 (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ (S2 N) := by
  let B : ℕ := (2 * Nat.card (slGL ⧸ (gamma1Sub N).subgroupOf slGL)) / 12 + 1
  let L : S2 N →ₗ[ℂ] (Fin B → ℂ) :=
    { toFun := fun f i => (qExpansion (1 : ℝ) (f : ℍ → ℂ)).coeff i.1
      map_add' := fun f g => by
        ext i
        have hf := analyticAt_cuspFunction_zero zero_lt_one
          (s2_qExp_per N f) f.holo' (s2_isBoundedAtImInfty f)
        have hg := analyticAt_cuspFunction_zero zero_lt_one
          (s2_qExp_per N g) g.holo' (s2_isBoundedAtImInfty g)
        change (qExpansion (1 : ℝ)
          ((f : ℍ → ℂ) + (g : ℍ → ℂ))).coeff i.1 = _
        rw [qExpansion_add hf hg]
        simp
      map_smul' := fun c f => by
        ext i
        have hf := analyticAt_cuspFunction_zero zero_lt_one
          (s2_qExp_per N f) f.holo' (s2_isBoundedAtImInfty f)
        change (qExpansion (1 : ℝ) (c • (f : ℍ → ℂ))).coeff i.1 = _; rw [qExpansion_smul hf c]
        simp }
  have hinj : Function.Injective L := by
    intro f g hfg
    have h0 : L (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    have hsub : f - g = 0 := s2_zero_prefix (f - g) fun m hm =>
      congr_fun h0 ⟨m, Nat.lt_succ_of_le hm⟩
    exact sub_eq_zero.mp hsub
  exact FiniteDimensional.of_injective L hinj

private noncomputable def rhoC : ℂ := ((-1 : ℂ) + (Real.sqrt 3 : ℂ) * I) / 2

private lemma rhoC_im : rhoC.im = Real.sqrt 3 / 2 := by
  simp [rhoC, add_div]

private lemma rhoC_re : rhoC.re = -1 / 2 := by
  simp [rhoC, add_div]

private lemma rhoC_sq_add_add_one : rhoC ^ 2 + rhoC + 1 = 0 := by
  have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = (3 : ℂ) := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hI : I ^ 2 = -1 := I_sq
  simp only [rhoC]
  linear_combination (1 / 4 : ℂ) * I ^ 2 * h3 + (3 / 4 : ℂ) * hI

private lemma rhoC_cubed : rhoC ^ 3 = 1 := by
  linear_combination (rhoC - 1) * rhoC_sq_add_add_one

private lemma rhoC_ne_one : rhoC ≠ 1 := by
  intro h
  have := congr_arg Complex.re h
  rw [rhoC_re] at this; norm_num at this

private lemma rhoC_sq_ne_rhoC : rhoC ^ 2 ≠ rhoC := by
  intro h
  have h0 : rhoC * (rhoC - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with hr | hr
  · have := congr_arg Complex.re hr; rw [rhoC_re] at this; norm_num at this
  · exact rhoC_ne_one (sub_eq_zero.mp hr)

private lemma star_rhoC_eq_sq : star rhoC = rhoC ^ 2 := by
  apply Complex.ext
  · have : (rhoC ^ 2).re = -1 / 2 := by
      have h0 := congr_arg Complex.re rhoC_sq_add_add_one
      simp [rhoC_re] at h0; linarith
    simp [this, rhoC_re]
  · have : (rhoC ^ 2).im = -(Real.sqrt 3 / 2) := by
      have h0 := congr_arg Complex.im rhoC_sq_add_add_one
      simp [rhoC_im] at h0; linarith
    simp [this, rhoC_im]

private lemma star_rhoC_sq_eq : star (rhoC ^ 2) = rhoC := by
  rw [← star_rhoC_eq_sq, star_star]

private noncomputable def rhoH : ℍ := ⟨rhoC, by rw [rhoC_im]; positivity⟩

private noncomputable def s1Rho : X1Point 1 := Quot.mk (x1Rel 1) (Sum.inl rhoH)

private lemma sl_trace_neg_one_in_rho_orbit (γ : SL2Z) (htr : γ.1 0 0 + γ.1 1 1 = -1)
    (z : ℍ) (hfix : γ • z = z) :
    ∃ σ : SL2Z, σ • rhoH = z := by
  obtain ⟨g, hfd⟩ := ModularGroup.exists_smul_mem_fd z
  let w : ℍ := g • z
  let δ : SL2Z := g * γ * g⁻¹
  have hwfix : δ • w = w := by simp [δ, w, mul_smul, hfix]
  have hdtr : δ.1 0 0 + δ.1 1 1 = -1 := by
    have h1 : Matrix.trace δ.1 = Matrix.trace γ.1 := by
      change Matrix.trace (g.1 * γ.1 * (g⁻¹).1) = Matrix.trace γ.1
      rw [Matrix.trace_mul_cycle, show (g⁻¹ : SL2Z).1 * g.1 = 1 from by
        exact_mod_cast congr_arg Subtype.val (inv_mul_cancel g), one_mul]
    simpa [Matrix.trace_fin_two] using h1.trans (by simpa [Matrix.trace_fin_two] using htr)
  have hddet : δ.1 0 0 * δ.1 1 1 - δ.1 0 1 * δ.1 1 0 = 1 := sl_det_two δ
  let a : ℤ := δ.1 0 0
  let b : ℤ := δ.1 0 1
  let c : ℤ := δ.1 1 0
  let d : ℤ := δ.1 1 1
  have had_det : a * d - b * c = 1 := hddet
  have hsum : a + d = -1 := hdtr
  have hc_ne : c ≠ 0 := by
    intro hc0
    have had : a * d = 1 := by rw [hc0, mul_zero, sub_zero] at had_det; exact had_det
    have : (a - d) ^ 2 = -3 := by nlinarith
    nlinarith [sq_nonneg (a - d)]
  have him_eq : normSq ((c : ℂ) * (w : ℂ) + (d : ℂ)) = 1 := by
    have him := congr_arg UpperHalfPlane.im hwfix
    rw [ModularGroup.im_smul_eq_div_normSq] at him
    have hpos : 0 < w.im := w.im_pos
    have hden : normSq (UpperHalfPlane.denom δ w) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at him; exact hpos.ne him
    have h1 : normSq (UpperHalfPlane.denom δ w) = 1 := by
      have := (div_eq_iff hden).mp him
      nlinarith
    simpa [UpperHalfPlane.denom, c, d] using h1
  have hnsq_ge : (1 : ℝ) ≤ normSq (w : ℂ) := hfd.1
  have hre_le : |(w : ℂ).re| ≤ (1 : ℝ) / 2 := hfd.2
  have hquad : (c : ℂ) * (w : ℂ) ^ 2 + ((d : ℂ) - (a : ℂ)) * (w : ℂ) - (b : ℂ) = 0 := by
    have hco := congr_arg (fun u : ℍ => (u : ℂ)) hwfix
    rw [coe_specialLinearGroup_apply] at hco
    have hden : (c : ℂ) * (w : ℂ) + (d : ℂ) ≠ 0 := by
      intro h0; rw [h0, map_zero] at him_eq; norm_num at him_eq
    have hco' : ((a : ℂ) * (w : ℂ) + (b : ℂ)) / ((c : ℂ) * (w : ℂ) + (d : ℂ)) = (w : ℂ) := by
      simpa [a, b, c, d] using hco
    linear_combination -((div_eq_iff hden).mp hco')
  have hre_eq : (w : ℂ).re = -(((d : ℝ) - (a : ℝ)) / (2 * (c : ℝ))) := by
    have hq_im := congr_arg Complex.im hquad
    have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
    have hwim : (w : ℂ).im ≠ 0 := w.im_pos.ne'
    simp only [sq, add_im, sub_im, mul_im, intCast_re,
      intCast_im, zero_im, zero_mul, add_zero, sub_zero] at hq_im
    have h2 : (2 * (c : ℝ) * (w : ℂ).re + ((d : ℝ) - (a : ℝ))) * (w : ℂ).im = 0 := by
      simp only [sub_re, intCast_re] at hq_im; linarith
    have h3 := (mul_eq_zero.mp h2).resolve_right hwim
    field_simp; linarith
  have hexp : (c : ℝ) ^ 2 * normSq (w : ℂ) + 2 * (c : ℝ) * (d : ℝ) * (w : ℂ).re +
      (d : ℝ) ^ 2 = 1 := by
    have hns : normSq ((c : ℂ) * (w : ℂ) + (d : ℂ)) =
        ((c : ℝ) * (w : ℂ).re + (d : ℝ)) ^ 2 + ((c : ℝ) * (w : ℂ).im) ^ 2 := by
      simp only [normSq_apply, add_re, add_im, mul_re,
        mul_im, intCast_re, intCast_im, zero_mul, sub_zero, add_zero]
      ring
    have hwn : normSq (w : ℂ) = (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 := by
      simp only [normSq_apply]; ring
    nlinarith
  have hc2 : c ^ 2 = 1 := by
    have hlow : (c : ℝ) ^ 2 * normSq (w : ℂ) + 2 * (c : ℝ) * (d : ℝ) * (w : ℂ).re +
        (d : ℝ) ^ 2 ≥ (c : ℝ) ^ 2 - |(c : ℝ) * (d : ℝ)| + (d : ℝ) ^ 2 := by
      have habs : -|(c : ℝ) * (d : ℝ)| ≤ 2 * (c : ℝ) * (d : ℝ) * (w : ℂ).re := by
        have h1 : |2 * (c : ℝ) * (d : ℝ) * (w : ℂ).re| ≤ |(c : ℝ) * (d : ℝ)| := by
          calc |2 * (c : ℝ) * (d : ℝ) * (w : ℂ).re|
              = 2 * |(c : ℝ) * (d : ℝ)| * |(w : ℂ).re| := by
                rw [show 2 * (c : ℝ) * (d : ℝ) * (w : ℂ).re =
                  (2 : ℝ) * ((c : ℝ) * (d : ℝ)) * (w : ℂ).re by ring,
                  abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |(c : ℝ) * (d : ℝ)| * (1 / 2) := by
                gcongr
            _ = |(c : ℝ) * (d : ℝ)| := by ring
        linarith [neg_abs_le (2 * (c : ℝ) * (d : ℝ) * (w : ℂ).re)]
      nlinarith [sq_nonneg (c : ℝ)]
    have h34 : (3 : ℝ) / 4 * (c : ℝ) ^ 2 ≤
        (c : ℝ) ^ 2 - |(c : ℝ) * (d : ℝ)| + (d : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (|(d : ℝ)| - |(c : ℝ)| / 2), sq_abs (c : ℝ), sq_abs (d : ℝ),
        abs_mul (c : ℝ) (d : ℝ)]
    have hc2_le : (c : ℝ) ^ 2 ≤ 4 / 3 := by linarith
    have hc2_int : c ^ 2 ≤ 1 := by
      by_contra hgt
      have : (2 : ℤ) ≤ c ^ 2 := by omega
      have : (2 : ℝ) ≤ (c : ℝ) ^ 2 := by exact_mod_cast this
      linarith
    have hc2_pos : 1 ≤ c ^ 2 := by
      have : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
      have : 0 ≤ c ^ 2 := sq_nonneg c
      omega
    omega
  have hw_cases : w = rhoH ∨ w = mT • rhoH := by
    have had_sum : (a : ℝ) + (d : ℝ) = -1 := by exact_mod_cast hsum
    have hd_sub : (d : ℝ) - (a : ℝ) = 2 * (d : ℝ) + 1 := by linarith
    have hc_cases : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc2
    have hd_val : (2 * d + 1) ^ 2 = 1 := by
      have hre_bound : |(2 * (d : ℝ) + 1)| ≤ 1 := by
        rcases hc_cases with hc1 | hc1
        · have : (w : ℂ).re = -((2 * (d : ℝ) + 1) / 2) := by
            rw [hre_eq, hd_sub, hc1]; norm_num
          rw [this, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hre_le; linarith
        · have : (w : ℂ).re = (2 * (d : ℝ) + 1) / 2 := by
            rw [hre_eq, hd_sub, hc1]; push_cast; ring
          rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hre_le; linarith
      have hint : (2 * d + 1) ^ 2 ≤ 1 := by
        have h1 := abs_le.mp hre_bound
        have hsq : (2 * (d : ℝ) + 1) ^ 2 ≤ 1 := by nlinarith
        exact_mod_cast hsq
      have hodd : 2 * d + 1 ≠ 0 := by omega
      have hpos : 1 ≤ (2 * d + 1) ^ 2 := by
        have := sq_nonneg (2 * d + 1); have := pow_ne_zero 2 hodd; omega
      omega
    have h2d : d = 0 ∨ d = -1 := by
      rcases sq_eq_one_iff.mp hd_val with h1 | h1 <;> omega
    have hw_re_cases : (w : ℂ).re = -1 / 2 ∨ (w : ℂ).re = 1 / 2 := by
      rcases hc_cases with hc1 | hc1 <;> rcases h2d with hd1 | hd1
      · left; rw [hre_eq, hd_sub, hc1, hd1]; norm_num
      · right; rw [hre_eq, hd_sub, hc1, hd1]; norm_num
      · right; rw [hre_eq, hd_sub, hc1, hd1]; norm_num
      · left; rw [hre_eq, hd_sub, hc1, hd1]; norm_num
    have hnsq_one : normSq (w : ℂ) = 1 := by
      rcases hc_cases with hc1 | hc1 <;> rcases h2d with hd1 | hd1
      · rw [hc1, hd1] at hexp; norm_num at hexp; linarith
      · have hwr : (w : ℂ).re = 1 / 2 := by rw [hre_eq, hd_sub, hc1, hd1]; norm_num
        rw [hc1, hd1, hwr] at hexp; norm_num at hexp; linarith
      · rw [hc1, hd1] at hexp; norm_num at hexp; linarith
      · have hwr : (w : ℂ).re = -1 / 2 := by rw [hre_eq, hd_sub, hc1, hd1]; norm_num
        rw [hc1, hd1, hwr] at hexp; norm_num at hexp; linarith
    have hw_im : (w : ℂ).im = Real.sqrt 3 / 2 := by
      have hsq : (w : ℂ).im ^ 2 = 3 / 4 := by
        have hwn : normSq (w : ℂ) = (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 := by
          simp only [normSq_apply]; ring
        rcases hw_re_cases with hr | hr <;> nlinarith
      have hpos : 0 < (w : ℂ).im := w.im_pos
      have hrt : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    rcases hw_re_cases with hr | hr
    · left
      ext
      exact Complex.ext (by rw [hr]; exact rhoC_re.symm) (by rw [hw_im]; exact rhoC_im.symm)
    · right
      ext
      have hT : ((mT • rhoH : ℍ) : ℂ) = (rhoH : ℂ) + 1 := by
        have h1 := congr_arg (fun u : ℍ => (u : ℂ))
          (modular_T_zpow_smul rhoH 1)
        simpa [coe_vadd, add_comm] using h1
      rw [hT]
      have hrho : ((rhoH : ℍ) : ℂ) = rhoC := rfl
      rw [hrho]
      exact Complex.ext (by rw [hr, add_re, rhoC_re, one_re]; norm_num)
        (by rw [hw_im, add_im, rhoC_im, one_im, add_zero])
  rcases hw_cases with hw | hw
  · exact ⟨g⁻¹, by simp [← hw, w]⟩
  · exact ⟨g⁻¹ * mT, by simp [mul_smul, ← hw, w]⟩

private lemma sl_fix_gamma1_eq_one {N : ℕ} (hN : 5 ≤ N) (h : SL2Z)
    (hh : h ∈ Gamma1 N) (z : ℍ) (hhz : h • z = z) :
    h = 1 := by
  let a : ℤ := h.1 0 0
  let b : ℤ := h.1 0 1
  let c : ℤ := h.1 1 0
  let d : ℤ := h.1 1 1
  have hdet : a * d - b * c = 1 := sl_det_two h
  have htr_small : |a + d| ≤ 2 := by
    by_cases hc : c = 0
    · have had : a * d = 1 := by rw [hc, mul_zero, sub_zero] at hdet; exact hdet
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨d, had.symm⟩) with ha | ha
      · have hd : d = 1 := by rw [ha, one_mul] at had; exact had
        rw [ha, hd]; norm_num
      · have hd : d = -1 := by rw [ha, neg_one_mul] at had; linarith
        rw [ha, hd]; norm_num
    · have hcd_ne : (c : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
        simpa [UpperHalfPlane.denom, c, d] using UpperHalfPlane.denom_ne_zero h z
      have hco := congr_arg (fun u : ℍ => (u : ℂ)) hhz
      rw [coe_specialLinearGroup_apply] at hco
      have hco' : ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) = (z : ℂ) := by
        simpa [a, b, c, d] using hco
      have hq : (c : ℂ) * (z : ℂ) ^ 2 + ((d : ℂ) - (a : ℂ)) * (z : ℂ) - (b : ℂ) = 0 := by
        linear_combination -((div_eq_iff hcd_ne).mp hco')
      have hqim := congr_arg Complex.im hq
      simp only [sq, add_im, sub_im, sub_re, mul_im,
        intCast_re, intCast_im, zero_im, zero_mul, add_zero,
        sub_zero] at hqim
      have hre : 2 * (c : ℝ) * (z : ℂ).re + ((d : ℝ) - (a : ℝ)) = 0 := by
        have : (2 * (c : ℝ) * (z : ℂ).re + ((d : ℝ) - (a : ℝ))) * (z : ℂ).im = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right z.im_pos.ne'
      have hqre := congr_arg Complex.re hq
      simp only [sq, add_re, sub_re, sub_im, mul_re,
        intCast_re, intCast_im, zero_re, zero_mul, sub_zero] at hqre
      have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
      have hdisc : ((a : ℝ) + (d : ℝ)) ^ 2 - 4 = -(4 * (c : ℝ) ^ 2 * (z : ℂ).im ^ 2) := by
        linear_combination 4 * hdetR - 4 * (c : ℝ) * hqre +
          (2 * (c : ℝ) * (z : ℂ).re + ((d : ℝ) - (a : ℝ))) * hre
      have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
      have hpos : 0 < 4 * (c : ℝ) ^ 2 * (z : ℂ).im ^ 2 :=
        mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hcR)) (sq_pos_of_pos z.im_pos)
      have hltZ : (a + d) ^ 2 < 4 := by
        have : ((a : ℝ) + (d : ℝ)) ^ 2 < 4 := by linarith
        exact_mod_cast this
      have : -2 < a + d ∧ a + d < 2 := by constructor <;> nlinarith
      rw [abs_le]; omega
  have hmem := (Gamma1_mem N h).mp hh
  have htrN : ((a + d - 2 : ℤ) : ZMod N) = 0 := by
    change ((h.1 0 0 + h.1 1 1 - 2 : ℤ) : ZMod N) = 0; push_cast; rw [hmem.1, hmem.2.1]; ring
  obtain ⟨k, hk⟩ := (intCast_zmod_eq_zero_iff_dvd _ N).mp htrN
  have htr2 : a + d = 2 := by
    have habs : |a + d - 2| ≤ 4 := by rw [abs_le] at htr_small ⊢; omega
    have hN5 : (5 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    by_cases hk0 : k = 0
    · rw [hk0, mul_zero] at hk; omega
    · have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      have : (5 : ℤ) ≤ |(N : ℤ) * k| := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (N : ℤ))]; nlinarith
      rw [← hk] at this; linarith
  have hhc : c = 0 := by
    by_contra hne
    have hcd_ne : (c : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
      simpa [UpperHalfPlane.denom, c, d] using UpperHalfPlane.denom_ne_zero h z
    have hco := congr_arg (fun u : ℍ => (u : ℂ)) hhz
    rw [coe_specialLinearGroup_apply] at hco
    have hco' : ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) = (z : ℂ) := by
      simpa [a, b, c, d] using hco
    have hq : (c : ℂ) * (z : ℂ) ^ 2 + ((d : ℂ) - (a : ℂ)) * (z : ℂ) - (b : ℂ) = 0 := by
      linear_combination -((div_eq_iff hcd_ne).mp hco')
    have hqim := congr_arg Complex.im hq
    simp only [sq, add_im, sub_im, sub_re, mul_im,
      intCast_re, intCast_im, zero_im, zero_mul, add_zero,
      sub_zero] at hqim
    have hre : 2 * (c : ℝ) * (z : ℂ).re + ((d : ℝ) - (a : ℝ)) = 0 := by
      have : (2 * (c : ℝ) * (z : ℂ).re + ((d : ℝ) - (a : ℝ))) * (z : ℂ).im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right z.im_pos.ne'
    have hqre := congr_arg Complex.re hq
    simp only [sq, add_re, sub_re, sub_im, mul_re,
      intCast_re, intCast_im, zero_re, zero_mul, sub_zero] at hqre
    have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
    have htrR : (a : ℝ) + (d : ℝ) = 2 := by exact_mod_cast htr2
    have h0 : 4 * (c : ℝ) ^ 2 * (z : ℂ).im ^ 2 = 0 := by
      linear_combination -((a : ℝ) + (d : ℝ) + 2) * htrR + 4 * hdetR -
        4 * (c : ℝ) * hqre + (2 * (c : ℝ) * (z : ℂ).re + ((d : ℝ) - (a : ℝ))) * hre
    have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    exact (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hcR))
      (sq_pos_of_pos z.im_pos)).ne' h0
  have hdet_h : a * d = 1 := by rw [hhc, mul_zero, sub_zero] at hdet; exact hdet
  have ha_eq : a = 1 := by nlinarith [sq_nonneg (a - 1)]
  have hd_eq : d = 1 := by linarith
  have hb_eq : b = 0 := by
    have hco := congr_arg (fun u : ℍ => (u : ℂ)) hhz
    rw [coe_specialLinearGroup_apply] at hco
    change ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) = (z : ℂ) at hco
    rw [ha_eq, hd_eq, hhc] at hco
    simp at hco
    exact_mod_cast hco
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha_eq
  · exact hb_eq
  · exact hhc
  · exact hd_eq

private lemma sl_fix_upper_eq_pm_one_of_gamma1 {N : ℕ} (hN : 5 ≤ N) (g : SL2Z)
    (hg : InProjGamma1 N g) (z : ℍ) (hfix : g • z = z) :
    g = 1 ∨ g = -1 := by
  rcases hg with hg1 | hg2
  · exact Or.inl (sl_fix_gamma1_eq_one hN g hg1 z hfix)
  · have := sl_fix_gamma1_eq_one hN (-g) hg2 z ((sl_neg_smul g z).trans hfix)
    exact Or.inr (neg_eq_iff_eq_neg.mp this)

private lemma ellipticPeriod_eq_one {N : ℕ} (hN : 5 ≤ N) (z : ℍ) :
    ellipticPeriod N z = 1 := by
  let S := {g : SL2Z | InProjGamma1 N g ∧ g • z = z}
  have hS : S = ({1, -1} : Set SL2Z) := by
    ext g
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    change (InProjGamma1 N g ∧ g • z = z) ↔ g = 1 ∨ g = -1
    refine ⟨fun ⟨hg, hfz⟩ => sl_fix_upper_eq_pm_one_of_gamma1 hN g hg z hfz, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨Or.inl (Subgroup.one_mem _), one_smul _ z⟩
    · exact ⟨Or.inr (by simp), (sl_neg_smul 1 z).trans (one_smul _ z)⟩
  have hne : (1 : SL2Z) ≠ -1 := by
    intro h
    have := congr_arg (fun m : SL2Z => m.1 0 0) h
    norm_num at this
  unfold ellipticPeriod
  change Nat.card S / 2 = 1; rw [hS, Nat.card_coe_set_eq, Set.ncard_pair hne]

private lemma hasDiffZero_of_eq0 {N : ℕ} (hN : 5 ≤ N)
    (f : S2 N) (z : ℍ) (hfz : f z = 0) :
    HasDifferentialZero N f (Quot.mk (x1Rel N) (Sum.inl z)) := by
  refine ⟨Sum.inl z, rfl, ?_⟩
  intro k hk
  rw [ellipticPeriod_eq_one hN z] at hk
  have hk0 : k = 0 := Nat.lt_one_iff.mp hk
  subst hk0; simp [iteratedDeriv_zero, extendToComplex, z.im_pos, hfz]

private lemma exists_rho_fiber {N : ℕ} (hNp : Nat.Prime N) (hN5 : 5 ≤ N)
    (hmod : N % 3 = 1) :
    ∃ (d₀ : ℕ) (γ : SL2Z) (z : ℍ), Coprime d₀ N ∧ ((d₀ : ZMod N) ^ 3 = 1) ∧ IsDM N (d₀ : ℤ) γ ∧
      γ • z = z ∧
      ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) ^ (-2 : ℤ) = rhoC ^ 2 ∧
      forgetfulMap N (Quot.mk (x1Rel N) (Sum.inl z)) = s1Rho := by
  have : Fact (Nat.Prime N) := ⟨hNp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod N)ˣ)
  have h3dvd : 3 ∣ N - 1 := by omega
  let m : ℕ := (N - 1) / 3
  have hm_mul : 3 * m = N - 1 := Nat.mul_div_cancel' h3dvd
  have hm_pos : 0 < m := by omega
  have hcard : Fintype.card (ZMod N)ˣ = N - 1 := ZMod.card_units N
  have hord : orderOf g = N - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  let u : (ZMod N)ˣ := g ^ m
  have hu3 : u ^ 3 = 1 := by
    simp only [u, ← pow_mul, mul_comm m 3, hm_mul, ← hord, pow_orderOf_eq_one]
  have hu_ne : u ≠ 1 := by
    intro h1
    have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one h1
    have hle : N - 1 ≤ m := hord ▸ Nat.le_of_dvd hm_pos hdvd
    omega
  let d₀ : ℕ := (u : ZMod N).val
  have hd₀_cast : (d₀ : ZMod N) = (u : ZMod N) := natCast_zmod_val (u : ZMod N)
  have hd₀_lt : d₀ < N := val_lt (u : ZMod N)
  have hd₀_pos : 0 < d₀ := by
    by_contra h0
    have hz : d₀ = 0 := by omega
    have : (u : ZMod N) = 0 := by rw [← hd₀_cast, hz, Nat.cast_zero]
    exact Units.ne_zero u this
  have hd₀_cop : Coprime d₀ N :=
    (hNp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd₀_pos hd₀_lt)).symm
  have hd₀_cube : (d₀ : ZMod N) ^ 3 = 1 := by
    rw [hd₀_cast, ← Units.val_pow_eq_pow_val, hu3, Units.val_one]
  have hd₀_ne1 : (d₀ : ZMod N) ≠ 1 := by
    intro h1
    apply hu_ne
    ext
    rw [← hd₀_cast, h1, Units.val_one]
  have hd₀_cyclo : (d₀ : ZMod N) ^ 2 + (d₀ : ZMod N) + 1 = 0 := by
    have hfac : ((d₀ : ZMod N) - 1) * ((d₀ : ZMod N) ^ 2 + (d₀ : ZMod N) + 1) = 0 := by
      linear_combination hd₀_cube
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hd₀_ne1)
  have hdvdN : N ∣ d₀ ^ 2 + d₀ + 1 := by rw [← natCast_eq_zero_iff]; push_cast; exact hd₀_cyclo
  obtain ⟨k, hk⟩ := hdvdN
  have hk_pos : 0 < k := by
    by_contra h0
    have hz : k = 0 := by omega
    rw [hz, mul_zero] at hk; omega
  have hdet : (-(d₀ : ℤ) - 1) * (d₀ : ℤ) - (1 : ℤ) * (-(N * k : ℤ)) = 1 := by
    have hkZ : (d₀ : ℤ) ^ 2 + (d₀ : ℤ) + 1 = (N : ℤ) * (k : ℤ) := by exact_mod_cast hk
    linarith
  let γ : SL2Z := mkSL (-(d₀ : ℤ) - 1) 1 (-(N * k : ℤ)) (d₀ : ℤ) hdet
  have hdiam : IsDM N (d₀ : ℤ) γ := by
    refine ⟨?_, ?_⟩
    · rw [Gamma0_mem]; simp [γ, mkSL]
    · simp [γ, mkSL]
  have hNk_pos : (0 : ℝ) < 2 * (N : ℝ) * (k : ℝ) :=
    mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hNp.pos)) (Nat.cast_pos.mpr hk_pos)
  let zC : ℂ := ((2 * (d₀ : ℂ) + 1) + (Real.sqrt 3 : ℂ) * I) / (2 * (N : ℂ) * (k : ℂ))
  have hzC_im : 0 < zC.im := by
    have heq : zC = (((2 * (d₀ : ℝ) + 1) : ℂ) + (Real.sqrt 3 : ℂ) * I) /
        (((2 * (N : ℝ) * (k : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, div_ofReal_im]
    have hnum : (((2 * (d₀ : ℝ) + 1) : ℂ) + (Real.sqrt 3 : ℂ) * I).im =
        Real.sqrt 3 := by
      norm_cast
      simp
    rw [hnum]; exact div_pos (Real.sqrt_pos.mpr (by norm_num)) hNk_pos
  let z : ℍ := ⟨zC, hzC_im⟩
  have hNkC_ne : (2 : ℂ) * (N : ℂ) * (k : ℂ) ≠ 0 := by exact_mod_cast hNk_pos.ne'
  have hsq_rho : rhoC ^ 2 = ((-1 : ℂ) - (Real.sqrt 3 : ℂ) * I) / 2 := by
    have : rhoC ^ 2 = -rhoC - 1 := by linear_combination rhoC_sq_add_add_one
    rw [this, rhoC]; ring
  have hNC_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne_zero
  have hkC_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hden : (γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ) = rhoC ^ 2 := by
    have h10 : (γ.1 1 0 : ℂ) = -((N : ℂ) * (k : ℂ)) := by simp [γ, mkSL]
    have h11 : (γ.1 1 1 : ℂ) = (d₀ : ℂ) := by simp [γ, mkSL]
    rw [h10, h11, hsq_rho]; change -((N : ℂ) * (k : ℂ)) * zC + (d₀ : ℂ) = _; simp only [zC]
    field_simp; ring
  have hfix : γ • z = z := by
    ext
    rw [coe_specialLinearGroup_apply]
    have hr2_ne : rhoC ^ 2 ≠ 0 := by
      intro h0
      have : rhoC ^ 3 = 0 := by rw [pow_succ', h0, mul_zero]
      rw [rhoC_cubed] at this; exact one_ne_zero this
    have h00 : (γ.1 0 0 : ℂ) = -(d₀ : ℂ) - 1 := by simp [γ, mkSL]
    have h01 : (γ.1 0 1 : ℂ) = 1 := by simp [γ, mkSL]
    change ((γ.1 0 0 : ℂ) * (z : ℂ) + (γ.1 0 1 : ℂ)) /
      ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) = (z : ℂ)
    rw [h00, h01, hden, div_eq_iff hr2_ne]; change (-(d₀ : ℂ) - 1) * zC + 1 = zC * rhoC ^ 2
    have hkC : (d₀ : ℂ) ^ 2 + (d₀ : ℂ) + 1 = (N : ℂ) * (k : ℂ) := by exact_mod_cast hk
    have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    have hI : I ^ 2 = -1 := I_sq
    have hNC_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne_zero
    have hkC_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    simp only [zC, hsq_rho]; field_simp
    linear_combination -(4 : ℂ) * hkC + I ^ 2 * h3 + (3 : ℂ) * hI
  have hpow : ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) ^ (-2 : ℤ) = rhoC ^ 2 := by
    rw [hden, zpow_neg, zpow_two]
    exact inv_eq_of_mul_eq_one_right (by
      linear_combination (rhoC ^ 3 + 1) * rhoC_cubed)
  have htr : γ.1 0 0 + γ.1 1 1 = -1 := by change -(d₀ : ℤ) - 1 + (d₀ : ℤ) = -1; ring
  obtain ⟨σ, hσ⟩ := sl_trace_neg_one_in_rho_orbit γ htr z hfix
  have hforg : forgetfulMap N (Quot.mk (x1Rel N) (Sum.inl z)) = s1Rho := by
    symm
    refine Quot.sound ⟨σ, (Gamma1_mem 1 σ).mpr
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_⟩
    simp [slExtAction, hσ]
  exact ⟨d₀, γ, z, hd₀_cop, hd₀_cube, hdiam, hfix, hpow, hforg⟩

private lemma exists_diam {N d : ℕ} [NeZero N] (hcop : Coprime d N) :
    ∃ γ : SL2Z, IsDM N (d : ℤ) γ := by
  have hbez : ((d : ℤ).gcd (N : ℤ) : ℤ) = 1 := by
    exact_mod_cast hcop
  let a : ℤ := (d : ℤ).gcdA (N : ℤ)
  let b : ℤ := -(d : ℤ).gcdB (N : ℤ)
  have hdet : a * (d : ℤ) - b * (N : ℤ) = 1 := by
    have := Int.gcd_eq_gcd_ab (d : ℤ) (N : ℤ)
    rw [hbez] at this; simp only [a, b]; linarith
  refine ⟨mkSL a b (N : ℤ) (d : ℤ) hdet, ?_, ?_⟩
  · rw [Gamma0_mem]; simp [mkSL]
  · simp [mkSL]

private lemma diam_unique {N : ℕ} {d : ℤ} {γ₁ γ₂ : SL2Z}
    (h1 : IsDM N d γ₁) (h2 : IsDM N d γ₂) (f : S2 N) :
    map (2 : ℤ) (mGL γ₁) (f : ℍ → ℂ) = map (2 : ℤ) (mGL γ₂)
        (f : ℍ → ℂ) := by
  have hmem : γ₁ * γ₂⁻¹ ∈ Gamma1 N := by
    have hg0 : γ₁ * γ₂⁻¹ ∈ Gamma0 N := Subgroup.mul_mem _ h1.1 (Subgroup.inv_mem _ h2.1)
    have hc1 : ((γ₁.1 1 0 : ℤ) : ZMod N) = 0 := (Gamma0_mem.mp h1.1)
    have hc2 : ((γ₂.1 1 0 : ℤ) : ZMod N) = 0 := (Gamma0_mem.mp h2.1)
    have hc : (((γ₁ * γ₂⁻¹).1 1 0 : ℤ) : ZMod N) = 0 := (Gamma0_mem.mp hg0)
    have hinv_mat : (γ₂⁻¹ : SL2Z).1 =
        Matrix.of ![![γ₂.1 1 1, -γ₂.1 0 1], ![-γ₂.1 1 0, γ₂.1 0 0]] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    have hdet2 : ((γ₂.1 0 0 : ℤ) : ZMod N) * ((γ₂.1 1 1 : ℤ) : ZMod N) = 1 := by
      have hdZ : ((γ₂.1 0 0 * γ₂.1 1 1 - γ₂.1 0 1 * γ₂.1 1 0 : ℤ) : ZMod N) =
          ((1 : ℤ) : ZMod N) := congr_arg Int.cast (sl_det_two γ₂)
      push_cast at hdZ; rw [hc2, mul_zero, sub_zero] at hdZ; exact hdZ
    have hdet1 : ((γ₁.1 0 0 : ℤ) : ZMod N) * ((γ₁.1 1 1 : ℤ) : ZMod N) = 1 := by
      have hdZ : ((γ₁.1 0 0 * γ₁.1 1 1 - γ₁.1 0 1 * γ₁.1 1 0 : ℤ) : ZMod N) =
          ((1 : ℤ) : ZMod N) := congr_arg Int.cast (sl_det_two γ₁)
      push_cast at hdZ; rw [hc1, mul_zero, sub_zero] at hdZ; exact hdZ
    have hd_eq : ((γ₁.1 1 1 : ℤ) : ZMod N) = ((γ₂.1 1 1 : ℤ) : ZMod N) := h1.2.trans h2.2.symm
    have hd11 : (((γ₁ * γ₂⁻¹).1 1 1 : ℤ) : ZMod N) = 1 := by
      have hm : (γ₁ * γ₂⁻¹).1 1 1 = γ₁.1 1 0 * (-γ₂.1 0 1) + γ₁.1 1 1 * γ₂.1 0 0 := by
        change (γ₁.1 * (γ₂⁻¹).1) 1 1 = _; rw [hinv_mat, mul_apply, sum_univ_two]; simp
      rw [hm]; push_cast; rw [hc1, zero_mul, zero_add, hd_eq, mul_comm]; exact hdet2
    have ha00 : (((γ₁ * γ₂⁻¹).1 0 0 : ℤ) : ZMod N) = 1 := by
      have hm : (γ₁ * γ₂⁻¹).1 0 0 = γ₁.1 0 0 * γ₂.1 1 1 + γ₁.1 0 1 * (-γ₂.1 1 0) := by
        change (γ₁.1 * (γ₂⁻¹).1) 0 0 = _; rw [hinv_mat, mul_apply, sum_univ_two]; simp
      rw [hm]; push_cast; rw [hc2, neg_zero, mul_zero, add_zero, ← hd_eq]; exact hdet1
    exact (Gamma1_mem N _).mpr ⟨ha00, hd11, hc⟩
  have heq : γ₁ = (γ₁ * γ₂⁻¹) * γ₂ := by group
  have h1eq : map (2 : ℤ) (mGL γ₁)
      (f : ℍ → ℂ) =
      map (2 : ℤ) (mGL γ₂)
        (map (2 : ℤ) (mGL (γ₁ * γ₂⁻¹))
          (f : ℍ → ℂ)) := by
    rw [← slash_mul, ← map_mul, ← heq]
  rw [h1eq]
  have hf0 : map (2 : ℤ) (mGL (γ₁ * γ₂⁻¹))
      (f : ℍ → ℂ) = (f : ℍ → ℂ) :=
    f.slash_action_eq' _ ⟨γ₁ * γ₂⁻¹, hmem, rfl⟩
  rw [hf0]

private lemma diam_mul {N : ℕ} {d₁ d₂ : ℤ} {γ₁ γ₂ : SL2Z}
    (h1 : IsDM N d₁ γ₁) (h2 : IsDM N d₂ γ₂) :
    IsDM N (d₁ * d₂) (γ₁ * γ₂) := by
  refine ⟨Subgroup.mul_mem _ h1.1 h2.1, ?_⟩
  have hc1 : ((γ₁.1 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.mp h1.1
  have hm : (γ₁ * γ₂).1 1 1 = γ₁.1 1 0 * γ₂.1 0 1 + γ₁.1 1 1 * γ₂.1 1 1 := by
    change (γ₁.1 * γ₂.1) 1 1 = _; rw [mul_apply, sum_univ_two]
  rw [hm]; push_cast; rw [hc1, zero_mul, zero_add, h1.2, h2.2]

private def conjSL (γ : SL2Z) : SL2Z := mkSL (γ.1 0 0) (-γ.1 0 1) (-γ.1 1 0) (γ.1 1 1) (by
    have h := sl_det_two γ; linarith)

private noncomputable def reflH (z : ℍ) : ℍ := ⟨-star (z : ℂ), by simp [z.im_pos]⟩

private noncomputable def conjFun (f : ℍ → ℂ) (z : ℍ) : ℂ := star (f (reflH z))

private lemma reflH_sl_smul (γ : SL2Z) (z : ℍ) :
    reflH (γ • z) = conjSL γ • reflH z := by
  ext
  change -star (((γ • z : ℍ) : ℂ)) = ((conjSL γ • reflH z : ℍ) : ℂ)
  rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  have h00 : ((conjSL γ).1 0 0 : ℂ) = (γ.1 0 0 : ℂ) := by simp [conjSL, mkSL]
  have h01 : ((conjSL γ).1 0 1 : ℂ) = -(γ.1 0 1 : ℂ) := by simp [conjSL, mkSL]
  have h10 : ((conjSL γ).1 1 0 : ℂ) = -(γ.1 1 0 : ℂ) := by simp [conjSL, mkSL]
  have h11 : ((conjSL γ).1 1 1 : ℂ) = (γ.1 1 1 : ℂ) := by simp [conjSL, mkSL]
  have hr : ((reflH z : ℍ) : ℂ) = -star (z : ℂ) := rfl
  change -star (((γ.1 0 0 : ℂ) * (z : ℂ) + (γ.1 0 1 : ℂ)) /
      ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ))) =
    (((conjSL γ).1 0 0 : ℂ) * ((reflH z : ℍ) : ℂ) + ((conjSL γ).1 0 1 : ℂ)) /
      (((conjSL γ).1 1 0 : ℂ) * ((reflH z : ℍ) : ℂ) + ((conjSL γ).1 1 1 : ℂ))
  rw [h00, h01, h10, h11, hr, star_div₀, star_add, star_add, star_mul, star_mul,
    star_intCast, star_intCast, star_intCast, star_intCast]
  have hden2 : -(γ.1 1 0 : ℂ) * -star (z : ℂ) + (γ.1 1 1 : ℂ) =
      (γ.1 1 0 : ℂ) * star (z : ℂ) + (γ.1 1 1 : ℂ) := by ring
  have hnum2 : (γ.1 0 0 : ℂ) * -star (z : ℂ) + -(γ.1 0 1 : ℂ) =
      -(star (z : ℂ) * (γ.1 0 0 : ℂ) + (γ.1 0 1 : ℂ)) := by ring
  have hden3 : star (z : ℂ) * (γ.1 1 0 : ℂ) + (γ.1 1 1 : ℂ) =
      (γ.1 1 0 : ℂ) * star (z : ℂ) + (γ.1 1 1 : ℂ) := by ring
  simp only [hden2, hnum2, hden3, neg_div]

private lemma conjFun_slash (γ : SL2Z) (f : ℍ → ℂ) :
    map (2 : ℤ) (mGL γ) (conjFun f) =
      conjFun (map (2 : ℤ) (mGL (conjSL γ)) f) := by
  ext z
  rw [sl_app]
  change star (f (reflH (γ • z))) * ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) ^ (-2 : ℤ) =
    star (map (2 : ℤ) (mGL (conjSL γ)) f (reflH z))
  rw [sl_app, reflH_sl_smul, star_mul, star_zpow₀]
  have hbase : star (((conjSL γ).1 1 0 : ℂ) * ((reflH z : ℍ) : ℂ) +
      ((conjSL γ).1 1 1 : ℂ)) = (γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ) := by
    have h10 : ((conjSL γ).1 1 0 : ℂ) = -(γ.1 1 0 : ℂ) := by simp [conjSL, mkSL]
    have h11 : ((conjSL γ).1 1 1 : ℂ) = (γ.1 1 1 : ℂ) := by simp [conjSL, mkSL]
    have hr : ((reflH z : ℍ) : ℂ) = -star (z : ℂ) := rfl
    rw [h10, h11, hr]; simp only [star_add, star_mul, star_neg, star_intCast, star_star]; ring
  rw [hbase]; ring

private lemma conjFun_mdiff {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (conjFun f) := by
  intro z
  rw [mdifferentiableAt_iff]
  let g : ℂ → ℂ := extendToComplex f
  have hdiff : DifferentiableAt ℂ g (-star (z : ℂ)) := by
    have h1 := mdifferentiableAt_iff.mp (hf (reflH z))
    refine h1.congr_of_eventuallyEq ?_
    have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds (reflH z).im_pos] with w hw
    simp [g, extendToComplex, hw, ofComplex_apply_of_im_pos hw]
  let f' : ℂ := deriv g (-star (z : ℂ))
  have hf' : HasDerivAt g f' (-star (z : ℂ)) := hdiff.hasDerivAt
  have hconj : HasDerivAt (fun w : ℂ => star (g (-star w))) (-star f') (z : ℂ) := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hf' ⊢
    have hcont : Continuous (fun t : ℂ => -star t) := continuous_neg.comp continuous_star
    have htend : Tendsto (fun t : ℂ => -star t) (nhdsWithin 0 {(0 : ℂ)}ᶜ)
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun t : ℂ => -star t) (nhds 0) (nhds 0) := by
          simpa using hcont.tendsto 0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Set.mem_compl_singleton_iff.mpr
          (neg_ne_zero.mpr (star_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht)))
    have hcomp := (continuous_star.tendsto f').comp (hf'.comp htend)
    have hneg_f : Tendsto (fun x : ℂ => -x) (nhds (star f')) (nhds (-star f')) :=
      continuous_neg.tendsto (star f')
    refine (hneg_f.comp hcomp).congr fun t => ?_
    simp only [comp_apply, smul_eq_mul, star_mul, star_inv₀, star_neg, star_add,
      star_sub, star_star]
    ring
  refine hconj.differentiableAt.congr_of_eventuallyEq ?_
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hopen.mem_nhds z.im_pos] with w hw
  have hw' : 0 < (-star w).im := by simp [hw]
  simp only [comp_apply, ofComplex_apply_of_im_pos hw, conjFun,
    reflH, g, extendToComplex, dif_pos hw']

private noncomputable def conjS2 {N : ℕ} [NeZero N] (f : S2 N) : S2 N where
  toFun := conjFun (f : ℍ → ℂ)
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [conjFun_slash]
    have hγ' := (Gamma1_mem N γ).mp hγ
    have hc : conjSL γ ∈ Gamma1 N := by
      rw [Gamma1_mem]
      refine ⟨hγ'.1, hγ'.2.1, ?_⟩
      simp [conjSL, mkSL, hγ'.2.2]
    have hf0 : map (2 : ℤ) (mGL (conjSL γ))
        (f : ℍ → ℂ) = (f : ℍ → ℂ) :=
      f.slash_action_eq' _ ⟨conjSL γ, hc, rfl⟩
    rw [hf0]
  holo' := conjFun_mdiff f.holo'
  zero_at_cusps' := by
    intro c hc
    have hcSL : IsCusp c slGL :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (gamma1Sub N)).mp hc
    obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hcSL
    rw [OnePoint.isZeroAt_iff_exists_SL2Z hcSL]
    refine ⟨γ, rfl, ?_⟩
    change IsZeroAtImInfty
      (map (2 : ℤ) (mGL γ)
        (conjFun (f : ℍ → ℂ)))
    rw [conjFun_slash]
    have hz := s2_zeroAtInf_sl f (conjSL γ)
    rw [IsZeroAtImInfty, Filter.ZeroAtFilter] at hz ⊢
    have hrt : Tendsto reflH atImInfty atImInfty := by
      rw [atImInfty, Filter.tendsto_comap_iff]
      have him_eq : UpperHalfPlane.im ∘ reflH = UpperHalfPlane.im := by
        ext z; change (-star (z : ℂ)).im = (z : ℂ).im; simp
      rw [him_eq]; exact Filter.tendsto_comap
    have hcomp := (continuous_star.tendsto (0 : ℂ)).comp (hz.comp hrt)
    rw [star_zero] at hcomp; exact hcomp

private noncomputable def mkGLPos (a b c d : ℝ) (h : 0 < a * d - b * c) :
    GL2R :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![a, b], ![c, d]])
    (isUnit_iff_ne_zero.mpr (by simpa [det_fin_two] using h.ne'))

private lemma mkGLPos_det (a b c d : ℝ) (h : 0 < a * d - b * c) :
    (mkGLPos a b c d h).det.val = a * d - b * c := by
  simp [mkGLPos, det_fin_two]

private lemma gl_app (k : ℤ) (g : GL2R)
    (hg : 0 < g.det.val) (f : ℍ → ℂ) (z : ℍ) :
    map k g f z = f (g • z) * ((g.det.val : ℂ) ^ (k - 1)) *
        (((g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)) ^ (-k)) := by
  rw [ModularForm.slash_def]
  have hd : 0 < g.1.det := hg
  have habs : |g.1.det| = g.1.det := abs_of_pos hd
  simp [UpperHalfPlane.σ, hd, habs, UpperHalfPlane.denom, zpow_neg]

private lemma glpos_smul_coe (g : GL2R)
    (hg : 0 < g.det.val) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g.1 0 0 : ℂ) * (z : ℂ) + (g.1 0 1 : ℂ)) /
        ((g.1 1 0 : ℂ) * (z : ℂ) + (g.1 1 1 : ℂ)) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos hg]; simp [UpperHalfPlane.num, UpperHalfPlane.denom]

private lemma int_mat_hermite (a b c d : ℤ) (hdet : 0 < a * d - b * c) :
    ∃ (γ : SL2Z) (A B D : ℤ), 0 < A ∧ 0 < D ∧
      Matrix.of ![![a, b], ![c, d]] = γ.1 * Matrix.of ![![A, B], ![0, D]] := by
  let g : ℤ := (a.gcd c : ℤ)
  have hg_pos : 0 < g := by
    have hne : a.gcd c ≠ 0 := by
      intro h0
      have ha : a = 0 := (Int.gcd_eq_zero_iff.mp h0).1
      have hc : c = 0 := (Int.gcd_eq_zero_iff.mp h0).2
      rw [ha, hc] at hdet; norm_num at hdet
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
  let u : ℤ := a.gcdA c
  let v : ℤ := a.gcdB c
  have huv : g = a * u + c * v := Int.gcd_eq_gcd_ab a c
  have hga : g ∣ a := Int.gcd_dvd_left a c
  have hgc : g ∣ c := Int.gcd_dvd_right a c
  let a' : ℤ := a / g
  let c' : ℤ := c / g
  have ha' : a = g * a' := (Int.mul_ediv_cancel' hga).symm
  have hc' : c = g * c' := (Int.mul_ediv_cancel' hgc).symm
  have hdet_γ : a' * u - (-v) * c' = 1 := by
    have : g * (a' * u - (-v) * c') = g * 1 := by
      calc g * (a' * u - (-v) * c')
          = (g * a') * u + (g * c') * v := by ring
        _ = a * u + c * v := by rw [← ha', ← hc']
        _ = g * 1 := by linarith
    exact mul_left_cancel₀ hg_pos.ne' this
  let γ : SL2Z := mkSL a' (-v) c' u hdet_γ
  let B : ℤ := u * b + v * d
  let D : ℤ := a' * d - c' * b
  have hD_pos : 0 < D := by
    have : g * D = a * d - b * c := by
      calc g * D = (g * a') * d - b * (g * c') := by simp only [D]; ring
        _ = a * d - b * c := by rw [← ha', ← hc']
    nlinarith
  refine ⟨γ, g, B, D, hg_pos, hD_pos, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [γ, mkSL, mul_apply, sum_univ_two, mul_comm] using ha'
  · simp only [γ, mkSL, mul_apply, sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, of_apply, cons_val_zero, cons_val_one, B, D]
    linear_combination -b * hdet_γ
  · simpa [γ, mkSL, mul_apply, sum_univ_two, mul_comm] using hc'
  · simp only [γ, mkSL, mul_apply, sum_univ_two, Fin.mk_one,
      Fin.isValue, of_apply, cons_val_zero, cons_val_one, B, D]
    linear_combination -d * hdet_γ

private lemma zeroAtInf_glpos {N : ℕ} [NeZero N] (f : S2 N)
    (a b c d : ℤ) (hdet : 0 < a * d - b * c) (γ : SL2Z) :
    let β := mkGLPos (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) (by exact_mod_cast hdet)
    IsZeroAtImInfty
      (map (2 : ℤ) (mGL γ)
        (map (2 : ℤ) β (f : ℍ → ℂ))) := by
  intro β
  let M : M2 ℤ := Matrix.of ![![a, b], ![c, d]] * γ.1
  have hMdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    have hd : M.det = a * d - b * c := by
      rw [show M = Matrix.of ![![a, b], ![c, d]] * γ.1 from rfl, Matrix.det_mul, γ.2, mul_one,
        det_fin_two]
      simp
    rw [det_fin_two] at hd; linarith
  obtain ⟨σ, A, B, D, hA, hD, hfac⟩ := int_mat_hermite (M 0 0) (M 0 1) (M 1 0) (M 1 1) hMdet
  have hAD : (0 : ℝ) < (A : ℝ) * (D : ℝ) - (B : ℝ) * 0 := by
    simp; exact mul_pos (Int.cast_pos.mpr hA) (Int.cast_pos.mpr hD)
  let U := mkGLPos (A : ℝ) (B : ℝ) 0 (D : ℝ) hAD
  have hmul : β * mGL γ =
      mGL σ * U := by
    apply Units.ext
    ext i j
    have hMij : M i j = (σ.1 * Matrix.of ![![A, B], ![0, D]]) i j := by
      have := congr_arg (fun X : M2 ℤ => X i j) hfac
      fin_cases i <;> fin_cases j <;> simpa using this
    have hMl : (Matrix.of ![![a, b], ![c, d]] * γ.1) i j =
        (σ.1 * Matrix.of ![![A, B], ![0, D]]) i j := hMij
    have hR : (((Matrix.of ![![a, b], ![c, d]] * γ.1) i j : ℤ) : ℝ) =
        (((σ.1 * Matrix.of ![![A, B], ![0, D]]) i j : ℤ) : ℝ) :=
      congr_arg Int.cast hMl
    simp only [mul_apply, sum_univ_two, Int.cast_add, Int.cast_mul] at hR
    fin_cases i <;> fin_cases j <;>
      simpa [β, U, mkGLPos, mul_apply, sum_univ_two] using hR
  rw [← slash_mul, hmul, slash_mul]
  have hz := s2_zeroAtInf_sl f σ
  rw [IsZeroAtImInfty, Filter.ZeroAtFilter] at hz ⊢
  have hUdet : 0 < U.det.val := by rw [mkGLPos_det]; exact hAD
  have hUtend : Tendsto (fun z : ℍ => U • z)
      atImInfty atImInfty := by
    rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_atTop]
    intro R
    have hApos : (0 : ℝ) < (A : ℝ) := Int.cast_pos.mpr hA
    have hDpos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
    filter_upwards [Filter.preimage_mem_comap (Ici_mem_atTop (R * (D : ℝ) / (A : ℝ)))]
      with z hz
    have him : (U • z).im = (A : ℝ) * z.im / (D : ℝ) := by
      change ((U • z : ℍ) : ℂ).im = _; rw [glpos_smul_coe U hUdet z]
      have h00 : (U.1 0 0 : ℂ) = (A : ℝ) := by simp [U, mkGLPos]
      have h01 : (U.1 0 1 : ℂ) = (B : ℝ) := by simp [U, mkGLPos]
      have h10 : (U.1 1 0 : ℂ) = 0 := by simp [U, mkGLPos]
      have h11 : (U.1 1 1 : ℂ) = (D : ℝ) := by simp [U, mkGLPos]
      rw [h00, h01, h10, h11, zero_mul, zero_add, div_ofReal_im]
      simp
    simp only [comp_apply, him]; rw [le_div_iff₀ hDpos]
    have hz' : R * (D : ℝ) / (A : ℝ) ≤ z.im := hz
    have := (div_le_iff₀ hApos).mp hz'
    linarith
  have hconst : ∀ z : ℍ, map (2 : ℤ) U
        (map (2 : ℤ) (mGL σ)
          (f : ℍ → ℂ)) z =
      (((A : ℂ) * (D : ℂ)) * ((D : ℂ) ^ (-2 : ℤ))) * map (2 : ℤ) (mGL σ)
          (f : ℍ → ℂ) (U • z) := by
    intro z
    rw [gl_app 2 U hUdet]
    have hdetC : (U.det.val : ℂ) = (A : ℂ) * (D : ℂ) := by rw [mkGLPos_det]; push_cast; ring
    have h10 : (U.1 1 0 : ℂ) = 0 := by simp [U, mkGLPos]
    have h11 : (U.1 1 1 : ℂ) = (D : ℂ) := by simp [U, mkGLPos]
    rw [hdetC, h10, h11]
    simp only [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one, zero_mul, zero_add]
    ring
  have hmul0 := (hz.comp hUtend).const_mul (((A : ℂ) * (D : ℂ)) * ((D : ℂ) ^ (-2 : ℤ)))
  rw [mul_zero] at hmul0
  exact hmul0.congr fun z => (hconst z).symm

private lemma s2_zero_nonmult {N : ℕ} (hNp : Nat.Prime N)
    (f : S2 N)
    (hvan : ∀ m : ℕ, ¬ N ∣ m → (qExpansion (1 : ℝ) (f : ℍ → ℂ)).coeff m = 0) :
    f = 0 := by
  have : NeZero N := ⟨hNp.ne_zero⟩
  have hper1 : Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex)
      (1 : ℝ) := by
    intro w
    by_cases hw : 0 < w.im
    · have hw1 : 0 < (w + (1 : ℝ)).im := by simp [hw]
      have hT : mT ∈ Gamma1 N := by rw [Gamma1_mem]; simp [mT]
      have hinv : map (2 : ℤ) (mGL mT)
          (f : ℍ → ℂ) ⟨w, hw⟩ = f ⟨w, hw⟩ :=
        congr_fun (f.slash_action_eq' _ ⟨mT, hT, rfl⟩) ⟨w, hw⟩
      rw [sl_app] at hinv
      have hTz : mT • (⟨w, hw⟩ : ℍ) = ⟨w + (1 : ℝ), hw1⟩ := by
        ext
        have h1 := congr_arg (fun u : ℍ => (u : ℂ))
          (modular_T_zpow_smul (⟨w, hw⟩ : ℍ) 1)
        simpa [coe_vadd, add_comm] using h1
      simp only [comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw1]
      rw [← hTz, ← hinv]; simp [mT]
    · have hle : w.im ≤ 0 := not_lt.mp hw
      have hle1 : (w + (1 : ℝ)).im ≤ 0 := by simpa using hle
      simp only [comp_apply, ofComplex_apply_of_im_nonpos hle,
        ofComplex_apply_of_im_nonpos hle1]
  have hbdd : IsBoundedAtImInfty (f : ℍ → ℂ) := by
    simpa using (s2_zeroAtInf_sl f 1).isBoundedAtImInfty
  have hsum := hasSum_qExpansion (f := (f : ℍ → ℂ)) zero_lt_one
    hper1 f.holo' hbdd
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNp.pos
  let shiftInvN := mkGLPos 1 ((1 : ℝ) / (N : ℝ)) 0 1 (by norm_num)
  have hshift_eq : map (2 : ℤ) shiftInvN (f : ℍ → ℂ) =
      (f : ℍ → ℂ) := by
    ext z
    have hdet : 0 < shiftInvN.det.val := by rw [mkGLPos_det]; norm_num
    rw [gl_app 2 shiftInvN hdet]
    have hd1 : shiftInvN.det.val = 1 := by rw [mkGLPos_det]; norm_num
    have h10 : (shiftInvN.1 1 0 : ℂ) = 0 := by simp [shiftInvN, mkGLPos]
    have h11 : (shiftInvN.1 1 1 : ℂ) = 1 := by simp [shiftInvN, mkGLPos]
    rw [hd1, h10, h11]; simp only [ofReal_one, one_zpow, mul_one, zero_mul, zero_add]
    have h1 := hsum (shiftInvN • z)
    have h2 := hsum z
    have hterm : ∀ m : ℕ, (qExpansion (1 : ℝ) (f : ℍ → ℂ)).coeff m *
          Function.Periodic.qParam (1 : ℝ) ((shiftInvN • z : ℍ) : ℂ) ^ m =
        (qExpansion (1 : ℝ) (f : ℍ → ℂ)).coeff m *
          Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ m := by
      intro m
      by_cases hd : N ∣ m
      · obtain ⟨k, rfl⟩ := hd
        congr 1
        have hco : ((shiftInvN • z : ℍ) : ℂ) = (z : ℂ) + (1 : ℂ) / (N : ℂ) := by
          rw [glpos_smul_coe shiftInvN hdet z]; simp [shiftInvN, mkGLPos]
        simp only [Function.Periodic.qParam, ← exp_nat_mul]; rw [hco]
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne_zero
        have hexp : ((N * k : ℕ) : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * I * ((z : ℂ) + 1 / (N : ℂ)) /
          ((1 : ℝ) :
          ℂ)) =
            ((N * k : ℕ) : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ) / ((1 : ℝ) : ℂ)) +
              (k : ℤ) * ((2 : ℂ) * (Real.pi : ℂ) * I) := by
          push_cast; field_simp
        rw [hexp, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      · simp [hvan m hd]
    have hterm' : ∀ m : ℕ, (qExpansion (1 : ℝ) (f : ℍ → ℂ)).coeff m •
          Function.Periodic.qParam (1 : ℝ) ((shiftInvN • z : ℍ) : ℂ) ^ m =
        (qExpansion (1 : ℝ) (f : ℍ → ℂ)).coeff m •
          Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ m := by
      intro m; simpa [smul_eq_mul] using hterm m
    exact (h1.congr_fun fun m => (hterm' m).symm).unique h2
  have hwdet : (0 : ℝ) < 0 * 0 - (-1) * (N : ℝ) := by linarith
  let wN := mkGLPos 0 (-1) (N : ℝ) 0 hwdet
  let Gfun : ℍ → ℂ := map (2 : ℤ) wN (f : ℍ → ℂ)
  have hGT : map (2 : ℤ) (mGL mT) Gfun =
      Gfun := by
    let γN : SL2Z := mkSL 1 0 (-(N : ℤ)) 1 (by ring)
    have hγN : γN ∈ Gamma1 N := by rw [Gamma1_mem]; simp [γN, mkSL]
    have hmat : wN * mGL mT =
        mGL γN * wN := by
      apply Units.ext; change wN.1 * (mGL mT).1 = (mGL γN).1 * wN.1
      ext i j
      have hTij : ∀ a b, (mGL mT).1 a b =
          (mT.1 a b : ℝ) := fun _ _ => rfl
      have hγij : ∀ a b, (mGL γN).1 a b =
          (γN.1 a b : ℝ) := fun _ _ => rfl
      fin_cases i <;> fin_cases j <;>
        (simp only [wN, mkGLPos, mul_apply, sum_univ_two, hTij, hγij];
         simp [mT, γN, mkSL])
    change map (2 : ℤ) (mGL mT)
      (map (2 : ℤ) wN (f : ℍ → ℂ)) =
      map (2 : ℤ) wN (f : ℍ → ℂ)
    rw [← slash_mul, hmat, slash_mul]
    have hf0 : map (2 : ℤ) (mGL γN)
        (f : ℍ → ℂ) = (f : ℍ → ℂ) :=
      f.slash_action_eq' _ ⟨γN, hγN, rfl⟩
    rw [hf0]
  let Lmat : SL2Z := mkSL 1 0 (-1) 1 (by ring)
  have hGL : map (2 : ℤ) (mGL Lmat) Gfun = Gfun := by
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hmat : wN * mGL Lmat = shiftInvN * wN := by
      apply Units.ext; change wN.1 * (mGL Lmat).1 = shiftInvN.1 * wN.1
      ext i j
      have hLij : ∀ a b, (mGL Lmat).1 a b =
          (Lmat.1 a b : ℝ) := fun _ _ => rfl
      fin_cases i <;> fin_cases j <;>
        (simp only [wN, shiftInvN, mkGLPos, mul_apply, sum_univ_two, hLij];
         simp [Lmat, mkSL, hNne])
    change map (2 : ℤ) (mGL Lmat)
      (map (2 : ℤ) wN (f : ℍ → ℂ)) =
      map (2 : ℤ) wN (f : ℍ → ℂ)
    rw [← slash_mul, hmat, slash_mul, hshift_eq]
  have hGS : map (2 : ℤ) (mGL mS) Gfun =
      Gfun := by
    have hS_eq : mS =
        -(mT * Lmat * mT) := by
      apply Subtype.ext; change mS.1 = -(mT.1 * Lmat.1 * mT.1)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mS, mT, Lmat, mkSL]
    have hneg1 : map (2 : ℤ) (mGL (-1 : SL2Z)) Gfun =
        Gfun := by
      ext z; rw [sl_app]
      have hsm : (-1 : SL2Z) • z = z := by
        ext; rw [coe_specialLinearGroup_apply]; simp
      rw [hsm]; simp
    have hS_mul : mS = (-1 : SL2Z) * mT * Lmat * mT := by
      apply Subtype.ext; change mS.1 = (-1 : M2 ℤ) * mT.1 * Lmat.1 * mT.1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mS, mT, Lmat, mkSL]
    rw [hS_mul, map_mul, map_mul, map_mul, slash_mul, slash_mul, slash_mul, hneg1, hGT, hGL, hGT]
  have hG_inv : ∀ γ : SL2Z,
      map (2 : ℤ) (mGL γ) Gfun = Gfun := by
    let H : Subgroup SL2Z :=
      { carrier := {γ | map (2 : ℤ) (mGL γ) Gfun = Gfun}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change map (2 : ℤ) _ Gfun = Gfun at ha hb ⊢; rw [map_mul, slash_mul, ha, hb]
        inv_mem' := fun {a} ha => by
          change map (2 : ℤ) _ Gfun = Gfun at ha ⊢
          have := congr_arg (map (2 : ℤ)
            (mGL a⁻¹)) ha
          simpa [← slash_mul, ← map_mul] using this.symm }
    have hle : Subgroup.closure ({mS, mT} : Set SL2Z) ≤ H := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact hGS
      · exact hGT
    rw [SpecialLinearGroup.SL2Z_generators] at hle
    exact fun γ => hle (Subgroup.mem_top γ)
  let G : ModularForm slGL 2 :=
    { toFun := Gfun
      slash_action_eq' := by rintro _ ⟨γ, rfl⟩; exact hG_inv γ
      holo' := f.holo'.slash (k := (2 : ℤ)) wN
      bdd_at_cusps' := by
        intro c hc
        obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc
        rw [OnePoint.isBoundedAt_iff_exists_SL2Z hc]
        refine ⟨γ, rfl, ?_⟩
        have hz := zeroAtInf_glpos f 0 (-1) (N : ℤ) 0
          (by simpa using (Int.natCast_pos.mpr hNp.pos)) γ
        have hwN_eq : mkGLPos ((0 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) ((N : ℤ) : ℝ) ((0 : ℤ) : ℝ)
            (by exact_mod_cast (show (0 : ℤ) < 0 * 0 - (-1) * (N : ℤ) from
              by simpa using (Int.natCast_pos.mpr hNp.pos))) = wN := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [wN, mkGLPos]
        change IsBoundedAtImInfty
          (map (2 : ℤ) (mGL γ)
            (map (2 : ℤ) wN (f : ℍ → ℂ)))
        rw [← hwN_eq]; exact hz.isBoundedAtImInfty }
  have hG0 : G = 0 := rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero G
  have hGfun0 : Gfun = 0 := congr_arg (fun F : ModularForm slGL 2 => (F : ℍ → ℂ)) hG0
  have hf0 : (f : ℍ → ℂ) = 0 := by
    have := congr_arg (map (2 : ℤ) wN⁻¹) hGfun0
    simpa [Gfun, ← slash_mul] using this
  exact CuspForm.ext (congr_fun hf0)

private def fdOpen : Set ℂ := {w : ℂ | 0 < w.im ∧ 1 < normSq w ∧ |w.re| < 1 / 2}

private lemma isOpen_fdOpen : IsOpen fdOpen := by
  refine (isOpen_lt continuous_const Complex.continuous_im).inter ?_
  refine (isOpen_lt continuous_const Complex.continuous_normSq).inter ?_
  exact isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

private lemma meas_fdOpen : MeasurableSet fdOpen := isOpen_fdOpen.measurableSet

private lemma fdOpen_im_gt {w : ℂ} (hw : w ∈ fdOpen) : Real.sqrt 3 / 2 < w.im := by
  have hns : w.re ^ 2 + w.im ^ 2 = normSq w := by simp only [normSq_apply]; ring
  have hre : w.re ^ 2 < 1 / 4 := by
    have h1 := abs_lt.mp hw.2.2
    nlinarith
  have him2 : (3 : ℝ) / 4 < w.im ^ 2 := by linarith [hw.2.1]
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [hw.1, Real.sqrt_nonneg 3]

private noncomputable def moebC (g : GL2R) (w : ℂ) : ℂ :=
  ((g.1 0 0 : ℂ) * w + (g.1 0 1 : ℂ)) / ((g.1 1 0 : ℂ) * w + (g.1 1 1 : ℂ))

private lemma moebiusC_eq_smul (g : GL2R)
    (hg : 0 < g.det.val) {w : ℂ} (hw : 0 < w.im) :
    moebC g w = ((g • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) :=
  (glpos_smul_coe g hg ⟨w, hw⟩).symm

private lemma moebiusC_im_pos (g : GL2R)
    (hg : 0 < g.det.val) {w : ℂ} (hw : 0 < w.im) :
    0 < (moebC g w).im := by
  rw [moebiusC_eq_smul g hg hw]; exact (g • (⟨w, hw⟩ : ℍ)).im_pos

private lemma moebiusC_mul (g₁ g₂ : GL2R)
    (h1 : 0 < g₁.det.val) (h2 : 0 < g₂.det.val) {w : ℂ} (hw : 0 < w.im) :
    moebC (g₁ * g₂) w = moebC g₁ (moebC g₂ w) := by
  have h12 : 0 < (g₁ * g₂).det.val := by
    change 0 < (g₁.1 * g₂.1).det; rw [Matrix.det_mul]; exact mul_pos h1 h2
  rw [moebiusC_eq_smul (g₁ * g₂) h12 hw, mul_smul,
    ← moebiusC_eq_smul g₁ h1 (g₂ • (⟨w, hw⟩ : ℍ)).im_pos,
    ← moebiusC_eq_smul g₂ h2 hw]

private lemma moebiusC_denom_ne_zero (g : GL2R)
    (hg : 0 < g.det.val) {w : ℂ} (hw : 0 < w.im) :
    (g.1 1 0 : ℂ) * w + (g.1 1 1 : ℂ) ≠ 0 := by
  intro h0
  have him := congr_arg Complex.im h0
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at him
  have hc : g.1 1 0 = 0 := (mul_eq_zero.mp him).resolve_right hw.ne'
  have hre := congr_arg Complex.re h0
  simp only [hc, ofReal_zero, zero_mul, zero_add, ofReal_re, zero_re] at hre
  have hdet : g.det.val = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := by
    change g.1.det = _; rw [det_fin_two]
  rw [hc, hre] at hdet; linarith

private lemma moebiusC_hasDerivAt (g : GL2R)
    (hg : 0 < g.det.val) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (moebC g)
      ((g.det.val : ℂ) / ((g.1 1 0 : ℂ) * w + (g.1 1 1 : ℂ)) ^ 2) w := by
  have hden := moebiusC_denom_ne_zero g hg hw
  have hnum : HasDerivAt (fun z : ℂ => (g.1 0 0 : ℂ) * z + (g.1 0 1 : ℂ)) (g.1 0 0 : ℂ) w := by
    simpa using ((hasDerivAt_id w).const_mul (g.1 0 0 : ℂ)).add_const (g.1 0 1 : ℂ)
  have hd : HasDerivAt (fun z : ℂ => (g.1 1 0 : ℂ) * z + (g.1 1 1 : ℂ)) (g.1 1 0 : ℂ) w := by
    simpa using ((hasDerivAt_id w).const_mul (g.1 1 0 : ℂ)).add_const (g.1 1 1 : ℂ)
  have hq := hnum.div hd hden
  refine hq.congr_deriv ?_
  have hdet : (g.det.val : ℂ) = (g.1 0 0 : ℂ) * (g.1 1 1 : ℂ) - (g.1 0 1 : ℂ) * (g.1 1 0 : ℂ) := by
    have : g.det.val = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := by
      change g.1.det = _; rw [det_fin_two]
    rw [this]; push_cast; ring
  rw [hdet]; ring

private lemma complex_det_mulLeft (c : ℂ) :
    LinearMap.det ((ContinuousLinearMap.mul ℝ ℂ c).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) =
      normSq c := by
  let b := Complex.basisOneI
  rw [← LinearMap.det_toMatrix b]; rw [det_fin_two]
  have h00 : LinearMap.toMatrix b b
      ((ContinuousLinearMap.mul ℝ ℂ c).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) 0 0 = c.re := by
    simp [b, LinearMap.toMatrix_apply]
  have h10 : LinearMap.toMatrix b b
      ((ContinuousLinearMap.mul ℝ ℂ c).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) 1 0 = c.im := by
    simp [b, LinearMap.toMatrix_apply]
  have h01 : LinearMap.toMatrix b b
      ((ContinuousLinearMap.mul ℝ ℂ c).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) 0 1 = -c.im := by
    simp [b, LinearMap.toMatrix_apply]
  have h11 : LinearMap.toMatrix b b
      ((ContinuousLinearMap.mul ℝ ℂ c).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) 1 1 = c.re := by
    simp [b, LinearMap.toMatrix_apply]
  rw [h00, h01, h10, h11, normSq_apply]; ring

private noncomputable def extH (f : ℍ → ℂ) (w : ℂ) : ℂ := if hw : 0 < w.im then f ⟨w, hw⟩ else 0

private noncomputable def petInt (f g : ℍ → ℂ) (w : ℂ) : ℂ :=
  extH f w * star (extH g w)

private lemma petIntegrand_slash_eq (α : GL2R)
    (hα : 0 < α.det.val) (f g : ℍ → ℂ) {w : ℂ} (hw : 0 < w.im) :
    petInt (map (2 : ℤ) α f) (map (2 : ℤ) α g) w =
      (normSq ((α.det.val : ℂ) / ((α.1 1 0 : ℂ) * w + (α.1 1 1 : ℂ)) ^ 2) : ℝ) •
        petInt f g (moebC α w) := by
  have hw' : 0 < (moebC α w).im := moebiusC_im_pos α hα hw
  have hsm : (⟨moebC α w, hw'⟩ : ℍ) = α • ⟨w, hw⟩ := by
    ext; exact moebiusC_eq_smul α hα hw
  simp only [petInt, extH, dif_pos hw, dif_pos hw', hsm, gl_app 2 α hα, real_smul]
  simp only [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one, zpow_neg, zpow_two,
    map_div₀, normSq_ofReal, map_pow, ofReal_div,
    ofReal_pow, star_mul, star_inv₀, star_def, conj_ofReal]
  simp only [normSq_eq_conj_mul_self]; push_cast
  have hden := moebiusC_denom_ne_zero α hα hw
  have hcd : (starRingEnd ℂ) ((α.1 1 0 : ℂ) * w + (α.1 1 1 : ℂ)) ≠ 0 := (star_ne_zero).mpr hden
  field_simp

private lemma setInt_pet_img (α : GL2R)
    (hα : 0 < α.det.val) (f g : ℍ → ℂ) {E : Set ℂ}
    (hEm : MeasurableSet E) (hE : ∀ w ∈ E, 0 < w.im) :
    ∫ u in moebC α '' E, petInt f g u =
      ∫ w in E, petInt (map (2 : ℤ) α f) (map (2 : ℤ) α g) w := by
  have hfderiv : ∀ w ∈ E, HasFDerivWithinAt (moebC α)
      (((ContinuousLinearMap.mul ℝ ℂ
        ((α.det.val : ℂ) / ((α.1 1 0 : ℂ) * w + (α.1 1 1 : ℂ)) ^ 2)).restrictScalars ℝ))
      E w := by
    intro w hw
    have hd := (moebiusC_hasDerivAt α hα (hE w hw)).hasFDerivAt.restrictScalars ℝ
    refine hd.hasFDerivWithinAt.congr_fderiv ?_
    ext x
    simp [mul_comm]
  have hinj : Set.InjOn (moebC α) E := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hαinv : 0 < (α⁻¹).det.val := by
      have hmul : (α⁻¹).det.val * α.det.val = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      nlinarith
    have h1 := (moebiusC_mul α⁻¹ α hαinv hα (hE w₁ hw₁)).symm
    have h2 := (moebiusC_mul α⁻¹ α hαinv hα (hE w₂ hw₂)).symm
    have hid : ∀ z : ℂ, moebC 1 z = z := fun z => by simp [moebC]
    rw [inv_mul_cancel, hid] at h1 h2; rw [← h1, heq, h2]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hEm hfderiv hinj]
  refine setIntegral_congr_fun hEm fun w hw => ?_
  have hdet := complex_det_mulLeft
    ((α.det.val : ℂ) / ((α.1 1 0 : ℂ) * w + (α.1 1 1 : ℂ)) ^ 2)
  change |LinearMap.det _| • petInt f g (moebC α w) = _
  rw [hdet, abs_of_nonneg (normSq_nonneg _)]
  exact (petIntegrand_slash_eq α hα f g (hE w hw)).symm

private lemma fdOpen_disjoint_sl (γ : SL2Z) {w : ℂ} (hw : w ∈ fdOpen)
    (hγw : moebC (mGL γ) w ∈ fdOpen) :
    γ = 1 ∨ γ = -1 := by
  let z : ℍ := ⟨w, hw.1⟩
  have hdet : 0 < (mGL γ).det.val := by simp
  have hgz_coe : ((γ • z : ℍ) : ℂ) = moebC (mGL γ) w := (moebiusC_eq_smul _ hdet hw.1).symm
  have h1 : 1 < normSq ((γ • z : ℍ) : ℂ) := hgz_coe ▸ hγw.2.1
  have h2 : |((γ • z : ℍ) : ℂ).re| < 1 / 2 := hgz_coe ▸ hγw.2.2
  let c : ℤ := γ.1 1 0
  let d : ℤ := γ.1 1 1
  have him1 : (γ • z).im = z.im / normSq ((c : ℂ) * w + (d : ℂ)) := by
    simpa [UpperHalfPlane.denom, z, c, d] using ModularGroup.im_smul_eq_div_normSq γ z
  have hc0 : c = 0 := by
    by_contra hne
    have hns_gt : 1 < normSq ((c : ℂ) * w + (d : ℂ)) := by
      have hexp : normSq ((c : ℂ) * w + (d : ℂ)) =
          (c : ℝ) ^ 2 * normSq w + 2 * (c : ℝ) * (d : ℝ) * w.re + (d : ℝ) ^ 2 := by
        simp only [normSq_apply, add_re, add_im, mul_re,
          mul_im, intCast_re, intCast_im, zero_mul, sub_zero, add_zero]
        ring
      have habs : -|(c : ℝ) * (d : ℝ)| ≤ 2 * (c : ℝ) * (d : ℝ) * w.re := by
        have hle : |w.re| ≤ 1 / 2 := hw.2.2.le
        have hmul : |2 * (c : ℝ) * (d : ℝ) * w.re| ≤ |(c : ℝ) * (d : ℝ)| := by
          calc |2 * (c : ℝ) * (d : ℝ) * w.re|
              = 2 * |(c : ℝ) * (d : ℝ)| * |w.re| := by
                rw [show 2 * (c : ℝ) * (d : ℝ) * w.re =
                  (2 : ℝ) * ((c : ℝ) * (d : ℝ)) * w.re by ring, abs_mul, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |(c : ℝ) * (d : ℝ)| * (1 / 2) := by gcongr
            _ = |(c : ℝ) * (d : ℝ)| := by ring
        linarith [neg_abs_le (2 * (c : ℝ) * (d : ℝ) * w.re)]
      have hc2 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ c ^ 2 := by
          have := sq_nonneg c; have := pow_ne_zero 2 hne; omega
        exact_mod_cast this
      have hstrict : (c : ℝ) ^ 2 < (c : ℝ) ^ 2 * normSq w :=
        lt_mul_of_one_lt_right (by linarith) hw.2.1
      by_cases hd0 : d = 0
      · have hd0' : (d : ℝ) = 0 := by exact_mod_cast hd0
        rw [hd0'] at hexp; linarith
      · have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ d ^ 2 := by
            have := sq_nonneg d; have := pow_ne_zero 2 hd0; omega
          exact_mod_cast this
        have hcd : (c : ℝ) ^ 2 - |(c : ℝ) * (d : ℝ)| + (d : ℝ) ^ 2 ≥ 1 := by
          have hsq : 0 ≤ (|(c : ℝ)| - |(d : ℝ)|) ^ 2 := sq_nonneg _
          have hge1 : 1 ≤ |(c : ℝ)| * |(d : ℝ)| := by
            have hc1 : 1 ≤ |(c : ℝ)| := by nlinarith [sq_abs (c : ℝ), abs_nonneg (c : ℝ)]
            have hd1 : 1 ≤ |(d : ℝ)| := by nlinarith [sq_abs (d : ℝ), abs_nonneg (d : ℝ)]
            nlinarith
          nlinarith [sq_abs (c : ℝ), sq_abs (d : ℝ), abs_mul (c : ℝ) (d : ℝ)]
        linarith
    have him_lt : (γ • z).im < z.im := by rw [him1]; exact div_lt_self hw.1 hns_gt
    have hc_inv : (γ⁻¹ : SL2Z).1 1 0 ≠ 0 := by
      rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
      simpa [c] using hne
    let c' : ℤ := (γ⁻¹ : SL2Z).1 1 0
    let d' : ℤ := (γ⁻¹ : SL2Z).1 1 1
    have hns_gt' : 1 < normSq ((c' : ℂ) * ((γ • z : ℍ) : ℂ) + (d' : ℂ)) := by
      have hexp : normSq ((c' : ℂ) * ((γ • z : ℍ) : ℂ) + (d' : ℂ)) =
          (c' : ℝ) ^ 2 * normSq ((γ • z : ℍ) : ℂ) +
          2 * (c' : ℝ) * (d' : ℝ) * ((γ • z : ℍ) : ℂ).re + (d' : ℝ) ^ 2 := by
        simp only [normSq_apply, add_re, add_im, mul_re,
          mul_im, intCast_re, intCast_im, zero_mul, sub_zero, add_zero]
        ring
      have habs : -|(c' : ℝ) * (d' : ℝ)| ≤
          2 * (c' : ℝ) * (d' : ℝ) * ((γ • z : ℍ) : ℂ).re := by
        have hmul : |2 * (c' : ℝ) * (d' : ℝ) * ((γ • z : ℍ) : ℂ).re| ≤
            |(c' : ℝ) * (d' : ℝ)| := by
          calc |2 * (c' : ℝ) * (d' : ℝ) * ((γ • z : ℍ) : ℂ).re|
              = 2 * |(c' : ℝ) * (d' : ℝ)| * |((γ • z : ℍ) : ℂ).re| := by
                rw [show 2 * (c' : ℝ) * (d' : ℝ) * ((γ • z : ℍ) : ℂ).re =
                  (2 : ℝ) * ((c' : ℝ) * (d' : ℝ)) * ((γ • z : ℍ) : ℂ).re by ring,
                  abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |(c' : ℝ) * (d' : ℝ)| * (1 / 2) := by gcongr
            _ = |(c' : ℝ) * (d' : ℝ)| := by ring
        linarith [neg_abs_le (2 * (c' : ℝ) * (d' : ℝ) * ((γ • z : ℍ) : ℂ).re)]
      have hc2 : (1 : ℝ) ≤ (c' : ℝ) ^ 2 := by
        have hsq' : 0 ≤ c' ^ 2 := sq_nonneg c'
        have hne' : c' ^ 2 ≠ 0 := pow_ne_zero 2 hc_inv
        have : (1 : ℤ) ≤ c' ^ 2 := by omega
        exact_mod_cast this
      have hstrict : (c' : ℝ) ^ 2 < (c' : ℝ) ^ 2 * normSq ((γ • z : ℍ) : ℂ) :=
        lt_mul_of_one_lt_right (by linarith) h1
      by_cases hd0 : d' = 0
      · have hd0' : (d' : ℝ) = 0 := by exact_mod_cast hd0
        rw [hd0'] at hexp; linarith
      · have hd2 : (1 : ℝ) ≤ (d' : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ d' ^ 2 := by
            have := sq_nonneg d'; have := pow_ne_zero 2 hd0; omega
          exact_mod_cast this
        have hcd : (c' : ℝ) ^ 2 - |(c' : ℝ) * (d' : ℝ)| + (d' : ℝ) ^ 2 ≥ 1 := by
          have hc1 : 1 ≤ |(c' : ℝ)| := by nlinarith [sq_abs (c' : ℝ), abs_nonneg (c' : ℝ)]
          have hd1 : 1 ≤ |(d' : ℝ)| := by nlinarith [sq_abs (d' : ℝ), abs_nonneg (d' : ℝ)]
          nlinarith [sq_nonneg (|(c' : ℝ)| - |(d' : ℝ)|), sq_abs (c' : ℝ), sq_abs (d' : ℝ),
            abs_mul (c' : ℝ) (d' : ℝ)]
        linarith
    have him2 : (γ⁻¹ • (γ • z)).im < (γ • z).im := by
      have hi : (γ⁻¹ • (γ • z)).im = (γ • z).im /
          normSq ((c' : ℂ) * ((γ • z : ℍ) : ℂ) + (d' : ℂ)) := by
        let δ : SL2Z := γ⁻¹
        have h0 := UpperHalfPlane.im_smul_eq_div_normSq
          (mGL δ) (γ • z)
        have hdet1 : (mGL δ).det.val = 1 := by simp
        have h10 : ((mGL δ).1 1 0 : ℂ) = (c' : ℂ) := rfl
        have h11 : ((mGL δ).1 1 1 : ℂ) = (d' : ℂ) := rfl
        change (mGL δ • (γ • z)).im = _; rw [h0, hdet1, abs_one, one_mul]
        simp only [UpperHalfPlane.denom, h10, h11]
      rw [hi]; exact div_lt_self (γ • z).im_pos hns_gt'
    rw [inv_smul_smul] at him2; linarith
  have hdetγ := sl_det_two γ
  have had : γ.1 0 0 * d = 1 := by
    change γ.1 0 0 * γ.1 1 1 = 1; rw [show γ.1 1 0 = 0 from hc0] at hdetγ; linarith
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨d, had.symm⟩) with ha | ha
  · have hd : d = 1 := by rw [ha, one_mul] at had; exact had
    have hre : ((γ • z : ℍ) : ℂ).re = w.re + (γ.1 0 1 : ℝ) := by
      rw [coe_specialLinearGroup_apply]
      change (((γ.1 0 0 : ℂ) * w + (γ.1 0 1 : ℂ)) / ((c : ℂ) * w + (d : ℂ))).re = _
      rw [ha, hc0, hd]; simp
    have hb0 : γ.1 0 1 = 0 := by
      have : |(γ.1 0 1 : ℝ)| < 1 := by
        rw [hre] at h2
        have h1' := abs_lt.mp hw.2.2
        have h2' := abs_lt.mp h2
        rw [abs_lt]; constructor <;> linarith
      have hZ : |γ.1 0 1| < 1 := by exact_mod_cast this
      have hZ' := abs_lt.mp hZ; omega
    left; ext i j; fin_cases i <;> fin_cases j
    · exact ha
    · exact hb0
    · exact hc0
    · exact hd
  · have hd : d = -1 := by rw [ha, neg_one_mul] at had; linarith
    have hre : ((γ • z : ℍ) : ℂ).re = w.re - (γ.1 0 1 : ℝ) := by
      rw [coe_specialLinearGroup_apply]
      change (((γ.1 0 0 : ℂ) * w + (γ.1 0 1 : ℂ)) / ((c : ℂ) * w + (d : ℂ))).re = _
      rw [ha, hc0, hd]; simp [div_neg]; ring
    have hb0 : γ.1 0 1 = 0 := by
      have : |(γ.1 0 1 : ℝ)| < 1 := by
        rw [hre] at h2
        have h1' := abs_lt.mp hw.2.2
        have h2' := abs_lt.mp h2
        rw [abs_lt]; constructor <;> linarith
      have hZ : |γ.1 0 1| < 1 := by exact_mod_cast this
      have hZ' := abs_lt.mp hZ; omega
    right; ext i j; fin_cases i <;> fin_cases j
    · exact ha
    · simp [hb0]
    · simpa using hc0
    · exact hd

private def fdBdry : Set ℂ := {w : ℂ | 0 < w.im ∧ (normSq w = 1 ∨ w.re = 1 / 2 ∨ w.re = -(1 / 2))}

private lemma volume_fdBdry_eq_zero : volume fdBdry = 0 := by
  let e : ℂ ≃ᵐ (ℝ × ℝ) := Complex.measurableEquivRealProd
  have hmp : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod
  have hsub : fdBdry ⊆
      e ⁻¹' ({p : ℝ × ℝ | p.1 = 1 / 2} ∪ {p : ℝ × ℝ | p.1 = -(1 / 2)} ∪
        {p : ℝ × ℝ | p.2 = Real.sqrt (1 - p.1 ^ 2)}) := by
    intro w ⟨hwim, hcases⟩
    rcases hcases with hns | hr1 | hr2
    · right
      change w.im = Real.sqrt (1 - w.re ^ 2)
      have h1 : w.im ^ 2 = 1 - w.re ^ 2 := by rw [normSq_apply] at hns; nlinarith
      rw [← h1, Real.sqrt_sq hwim.le]
    · left; left; exact hr1
    · left; right; exact hr2
  refine measure_mono_null hsub ?_
  have hnull_graph : ∀ g : ℝ → ℝ, Measurable g →
      (volume.prod volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = g p.1} = 0 := by
    intro g hg
    have hms : MeasurableSet {p : ℝ × ℝ | p.2 = g p.1} :=
      measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)
    rw [Measure.prod_apply hms]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = g p.1} = {g x} := by ext y; simp
    change volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = g p.1}) = 0; rw [hpre, Real.volume_singleton]
  have hnull_vert : ∀ c : ℝ, (volume.prod volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = c} = 0 := by
    intro c
    have : {p : ℝ × ℝ | p.1 = c} = ({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by ext p; simp
    rw [this, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hms_all : MeasurableSet ({p : ℝ × ℝ | p.1 = 1 / 2} ∪ {p : ℝ × ℝ | p.1 = -(1 / 2)} ∪
      {p : ℝ × ℝ | p.2 = Real.sqrt (1 - p.1 ^ 2)}) := by
    refine ((isClosed_eq continuous_fst continuous_const).measurableSet.union
      (isClosed_eq continuous_fst continuous_const).measurableSet).union ?_
    exact (isClosed_eq continuous_snd (by continuity)).measurableSet
  rw [hmp.measure_preimage hms_all.nullMeasurableSet]
  have hvol_eq : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hvol_eq]
  refine measure_union_null (measure_union_null (hnull_vert _) (hnull_vert _)) ?_
  exact hnull_graph (fun x => Real.sqrt (1 - x ^ 2)) (by fun_prop)

private lemma vol_diff_fdOpen :
    volume ({w : ℂ | 0 < w.im} \
      ⋃ γ : SL2Z, moebC (mGL γ) '' fdOpen) = 0 := by
  have hsub : {w : ℂ | 0 < w.im} \
      ⋃ γ : SL2Z, moebC (mGL γ) '' fdOpen ⊆
      ⋃ γ : SL2Z, moebC (mGL γ) '' fdBdry := by
    intro w ⟨hwim, hnot⟩
    obtain ⟨g, hfd⟩ := ModularGroup.exists_smul_mem_fd ⟨w, hwim⟩
    let u : ℂ := ((g • (⟨w, hwim⟩ : ℍ) : ℍ) : ℂ)
    have hu_im : 0 < u.im := (g • (⟨w, hwim⟩ : ℍ)).im_pos
    have hw_eq : moebC (mGL g⁻¹) u = w := by
      have hd1 : 0 < (mGL g⁻¹).det.val := by simp
      have hd2 : 0 < (mGL g).det.val := by simp
      have hu' : u = moebC (mGL g) w := (moebiusC_eq_smul _ hd2 hwim).symm
      rw [hu', ← moebiusC_mul _ _ hd1 hd2 hwim, ← map_mul, inv_mul_cancel, map_one]
      simp [moebC]
    have hu_bdry : u ∈ fdBdry := by
      refine ⟨hu_im, ?_⟩
      by_contra hnb
      have hns : 1 < normSq u := lt_of_le_of_ne hfd.1 fun h => hnb (Or.inl h.symm)
      have hre : |u.re| < 1 / 2 := lt_of_le_of_ne hfd.2 fun h => by
        rcases eq_or_eq_neg_of_abs_eq h with h1 | h2
        · exact hnb (Or.inr (Or.inl h1))
        · exact hnb (Or.inr (Or.inr h2))
      exact hnot (Set.mem_iUnion.mpr ⟨g⁻¹, u, ⟨hu_im, hns, hre⟩, hw_eq⟩)
    exact Set.mem_iUnion.mpr ⟨g⁻¹, u, hu_bdry, hw_eq⟩
  have hcnt : Countable SL2Z :=
    Function.Injective.countable (f := fun γ : SL2Z => (γ.1 0 0, γ.1 0 1, γ.1 1 0, γ.1 1 1))
      fun γ₁ γ₂ h => by
        rcases Prod.mk.inj h with ⟨h00, hrest⟩
        rcases Prod.mk.inj hrest with ⟨h01, hrest2⟩
        rcases Prod.mk.inj hrest2 with ⟨h10, h11⟩
        ext i j; fin_cases i <;> fin_cases j
        · exact h00
        · exact h01
        · exact h10
        · exact h11
  refine measure_mono_null hsub (measure_iUnion_null fun γ => ?_)
  have hdet : 0 < (mGL γ).det.val := by simp
  have hdiff' : DifferentiableOn ℝ (moebC (mGL γ)) fdBdry :=
    fun w hw => ((moebiusC_hasDerivAt _ hdet hw.1).differentiableAt.restrictScalars
      ℝ).differentiableWithinAt
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hdiff' volume_fdBdry_eq_zero

private lemma exists_eigbasis {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (B : V → V → ℂ)
    (hB_add_right : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hB_smul_right : ∀ x (c : ℂ) y, B x (c • y) = c * B x y)
    (hB_symm : ∀ x y, B x y = star (B y x))
    (hB_pos : ∀ x, x ≠ 0 → B x x ≠ 0)
    (ℱ : Set (V →ₗ[ℂ] V))
    (hcomm : ∀ T ∈ ℱ, ∀ S ∈ ℱ, T.comp S = S.comp T)
    (hadj : ∀ S ∈ ℱ, ∃ S' ∈ ℱ, ∀ x y, B (S' x) y = B x (S y)) :
    ∃ (b : Fin (Module.finrank ℂ V) → V), LinearIndependent ℂ b ∧
      ∀ (i : Fin (Module.finrank ℂ V)) (T : V →ₗ[ℂ] V), T ∈ ℱ →
        ∃ μ : ℂ, T (b i) = μ • b i := by
  have hB_add_left : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y => by
    rw [hB_symm, hB_add_right, star_add, ← hB_symm, ← hB_symm]
  have hB_smul_left : ∀ (c : ℂ) x y, B (c • x) y = star c * B x y := fun c x y => by
    rw [hB_symm, hB_smul_right, star_mul, ← hB_symm, mul_comm]
  have hB_zero_right : ∀ x, B x 0 = 0 := fun x => by
    have := hB_smul_right x 0 0; simpa using this
  have hB_sub_right : ∀ x y₁ y₂, B x (y₁ - y₂) = B x y₁ - B x y₂ := fun x y₁ y₂ => by
    have hneg : B x (-y₂) = -B x y₂ := by
      have := hB_smul_right x (-1) y₂; simpa using this
    rw [sub_eq_add_neg, hB_add_right, hneg, sub_eq_add_neg]
  suffices hgen : ∀ (n : ℕ) (W : Submodule ℂ V), Module.finrank ℂ W = n →
      (∀ T ∈ ℱ, ∀ w ∈ W, T w ∈ W) →
      ∃ (b : Fin n → V), (∀ i, b i ∈ W) ∧ LinearIndependent ℂ b ∧
        ∀ (i : Fin n) (T : V →ₗ[ℂ] V), T ∈ ℱ → ∃ μ : ℂ, T (b i) = μ • b i by
    obtain ⟨b, _, hli, heig⟩ := hgen (Module.finrank ℂ V) ⊤ (finrank_top ℂ V)
      (fun _ _ _ _ => Submodule.mem_top)
    exact ⟨b, hli, heig⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hdim hinv
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
    · by_cases hscalar : ∀ T ∈ ℱ, ∃ μ : ℂ, ∀ w ∈ W, T w = μ • w
      · let bW := Module.finBasisOfFinrankEq ℂ W hdim
        refine ⟨fun i => (bW i : V), fun i => (bW i).2,
          bW.linearIndependent.map' W.subtype W.ker_subtype, fun i T hT => ?_⟩
        obtain ⟨μ, hμ⟩ := hscalar T hT
        exact ⟨μ, hμ (bW i) (bW i).2⟩
      · simp only [not_forall] at hscalar
        obtain ⟨T₀, hT₀, hnotsc⟩ := hscalar
        let T₀W : Module.End ℂ W := T₀.restrict (hinv T₀ hT₀)
        have hpos : 0 < Module.finrank ℂ W := by omega
        have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
        obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue T₀W
        let E : Submodule ℂ V :=
          { carrier := {w ∈ W | T₀ w = μ₀ • w}
            zero_mem' := ⟨W.zero_mem, by simp⟩
            add_mem' := fun {x y} hx hy =>
              ⟨W.add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, smul_add]⟩
            smul_mem' := fun c {x} hx => ⟨W.smul_mem c hx.1, by rw [map_smul, hx.2, smul_comm]⟩ }
        have hE_le : E ≤ W := fun _ hx => hx.1
        have hE_pos : 0 < Module.finrank ℂ E := by
          obtain ⟨⟨v, hvW⟩, hveig⟩ := hμ₀.exists_hasEigenvector
          have hvE : v ∈ E := ⟨hvW, congr_arg Subtype.val hveig.apply_eq_smul⟩
          have hv0 : (⟨v, hvE⟩ : E) ≠ 0 :=
            fun h => hveig.2 (Subtype.ext (show v = 0 from congr_arg Subtype.val h))
          exact Module.finrank_pos_iff.mpr ⟨⟨⟨v, hvE⟩, 0, hv0⟩⟩
        have hE_lt : Module.finrank ℂ E < n := by
          by_contra hge
          have hle : Module.finrank ℂ E ≤ n := hdim ▸ Submodule.finrank_mono hE_le
          have heq_dim : Module.finrank ℂ E = Module.finrank ℂ W := by omega
          have hEW : E = W := Submodule.eq_of_le_of_finrank_eq hE_le heq_dim
          exact hnotsc ⟨μ₀, fun w hw => (hEW.symm ▸ hw).2⟩
        have hE_inv : ∀ S ∈ ℱ, ∀ w ∈ E, S w ∈ E := by
          intro S hS w ⟨hwW, hwT⟩
          refine ⟨hinv S hS w hwW, ?_⟩
          have hc := LinearMap.congr_fun (hcomm T₀ hT₀ S hS) w
          simp only [LinearMap.comp_apply] at hc; rw [hc, hwT, map_smul]
        let E' : Submodule ℂ V :=
          { carrier := {w ∈ W | ∀ u ∈ E, B u w = 0}
            zero_mem' := ⟨W.zero_mem, fun u _ => hB_zero_right u⟩
            add_mem' := fun {x y} hx hy =>
              ⟨W.add_mem hx.1 hy.1, fun u hu => by rw [hB_add_right, hx.2 u hu, hy.2 u hu,
                add_zero]⟩
            smul_mem' := fun c {x} hx =>
              ⟨W.smul_mem c hx.1, fun u hu => by rw [hB_smul_right, hx.2 u hu, mul_zero]⟩ }
        have hE'_le : E' ≤ W := fun _ hx => hx.1
        have hE'_inv : ∀ S ∈ ℱ, ∀ w ∈ E', S w ∈ E' := by
          intro S hS w ⟨hwW, hwO⟩
          obtain ⟨S', hS', hSadj⟩ := hadj S hS
          refine ⟨hinv S hS w hwW, fun u hu => ?_⟩
          rw [← hSadj u w]; exact hwO (S' u) (hE_inv S' hS' u hu)
        have hdisj : Disjoint E E' := by
          rw [Submodule.disjoint_def]
          intro x hxE hxE'
          by_contra hx0
          exact hB_pos x hx0 (hxE'.2 x hxE)
        let n₁ := Module.finrank ℂ E
        let n₂ := Module.finrank ℂ E'
        have hn_sum : n₁ + n₂ = n := by
          let bE := Module.finBasis ℂ E
          let φE : E →ₗ[ℂ] (Fin n₁ → ℂ) :=
            { toFun := fun u i => B (bE i : V) (u : V)
              map_add' := fun x y => by ext i; exact hB_add_right _ _ _
              map_smul' := fun c x => by ext i; exact hB_smul_right _ _ _ }
          have hmem_orth : ∀ w : V, (∀ i : Fin n₁, B (bE i : V) w = 0) → ∀ u ∈ E, B u w = 0 := by
            intro w hw u hu
            have hrep := (bE.sum_repr ⟨u, hu⟩).symm
            have hu_eq : u = ∑ i : Fin n₁, (bE.repr ⟨u, hu⟩ i) • (bE i : V) := by
              have hval := congr_arg (fun x : E => (x : V)) hrep
              simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hval
            rw [hu_eq]
            have hsum_left : ∀ s : Finset (Fin n₁),
                B (∑ i ∈ s, (bE.repr ⟨u, hu⟩ i) • (bE i : V)) w =
                  ∑ i ∈ s, star (bE.repr ⟨u, hu⟩ i) * B (bE i : V) w := by
              intro s
              induction s using Finset.induction_on with
              | empty =>
                simp only [sum_empty]; rw [hB_symm, hB_zero_right, star_zero]
              | insert a s ha ihs =>
                rw [sum_insert ha, hB_add_left, hB_smul_left, ihs, sum_insert ha]
            rw [hsum_left]
            exact sum_eq_zero fun i _ => by rw [hw i, mul_zero]
          have hφE_inj : Function.Injective φE := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro u hu
            have huE' : (u : V) ∈ E' := ⟨hE_le u.2, hmem_orth (u : V) (fun i => congr_fun hu i)⟩
            exact Subtype.ext (Submodule.disjoint_def.mp hdisj (u : V) u.2 huE')
          have hφE_surj : Function.Surjective φE :=
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              (show Module.finrank ℂ E = Module.finrank ℂ (Fin n₁ → ℂ) by
                simp [n₁])).mp hφE_inj
          have hsup : E ⊔ E' = W := by
            refine le_antisymm (sup_le hE_le hE'_le) fun w hw => ?_
            obtain ⟨u, hu⟩ := hφE_surj (fun i => B (bE i : V) w)
            have hdiff_E' : w - (u : V) ∈ E' := by
              refine ⟨W.sub_mem hw (hE_le u.2), hmem_orth _ fun i => ?_⟩
              rw [hB_sub_right, sub_eq_zero]; exact (congr_fun hu i).symm
            have hadd : (u : V) + (w - (u : V)) = w := add_sub_cancel (u : V) w
            exact hadd ▸ Submodule.add_mem_sup u.2 hdiff_E'
          have hfr := Submodule.finrank_sup_add_finrank_inf_eq E E'
          rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, hdim] at hfr; exact hfr.symm
        have hn₂_lt : n₂ < n := by omega
        obtain ⟨b₁, hb₁E, hli₁, heig₁⟩ := ih n₁ hE_lt E rfl hE_inv
        obtain ⟨b₂, hb₂E, hli₂, heig₂⟩ := ih n₂ hn₂_lt E' rfl hE'_inv
        let b : Fin n → V := fun i => if h : i.1 < n₁ then b₁ ⟨i.1, h⟩
          else b₂ ⟨i.1 - n₁, by omega⟩
        refine ⟨b, ?_, ?_, ?_⟩
        · intro i
          simp only [b]
          split_ifs with h
          · exact hE_le (hb₁E ⟨i.1, h⟩)
          · exact hE'_le (hb₂E ⟨i.1 - n₁, by omega⟩)
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          let e : Fin n₁ ⊕ Fin n₂ ≃ Fin n :=
            (finSumFinEquiv (m := n₁) (n := n₂)).trans (finCongr hn_sum)
          have hsplit : (∑ i : Fin n₁, c (e (Sum.inl i)) • b₁ i) +
              (∑ j : Fin n₂, c (e (Sum.inr j)) • b₂ j) = 0 := by
            have hsum_e : ∑ s : Fin n₁ ⊕ Fin n₂, c (e s) • b (e s) = 0 := by
              rw [Equiv.sum_comp e (fun k => c k • b k)]; exact hc
            rw [Fintype.sum_sum_type] at hsum_e
            have hl : ∑ i : Fin n₁, c (e (Sum.inl i)) • b (e (Sum.inl i)) =
                ∑ i : Fin n₁, c (e (Sum.inl i)) • b₁ i :=
              sum_congr rfl fun i _ => by
                have hval : (e (Sum.inl i)).1 = i.1 := rfl
                simp [b, hval, i.2]
            have hr : ∑ j : Fin n₂, c (e (Sum.inr j)) • b (e (Sum.inr j)) =
                ∑ j : Fin n₂, c (e (Sum.inr j)) • b₂ j :=
              sum_congr rfl fun j _ => by
                have hval : (e (Sum.inr j)).1 = n₁ + j.1 := rfl
                have hnot : ¬ n₁ + j.1 < n₁ := by omega
                simp [b, hval, hnot]
            rwa [hl, hr] at hsum_e
          have hs1 : (∑ i : Fin n₁, c (e (Sum.inl i)) • b₁ i) ∈ E :=
            Submodule.sum_mem E fun i _ => E.smul_mem _ (hb₁E i)
          have hs2 : (∑ j : Fin n₂, c (e (Sum.inr j)) • b₂ j) ∈ E' :=
            Submodule.sum_mem E' fun j _ => E'.smul_mem _ (hb₂E j)
          have h10 : ∑ i : Fin n₁, c (e (Sum.inl i)) • b₁ i = 0 := by
            have hmem : (∑ i : Fin n₁, c (e (Sum.inl i)) • b₁ i) ∈ E' := by
              rw [eq_neg_of_add_eq_zero_left hsplit]; exact E'.neg_mem hs2
            exact Submodule.disjoint_def.mp hdisj _ hs1 hmem
          have h20 : ∑ j : Fin n₂, c (e (Sum.inr j)) • b₂ j = 0 := by
            rwa [h10, zero_add] at hsplit
          intro k
          rcases e.surjective k with ⟨i | j, rfl⟩
          · exact Fintype.linearIndependent_iff.mp hli₁ _ h10 i
          · exact Fintype.linearIndependent_iff.mp hli₂ _ h20 j
        · intro i T hT
          simp only [b]
          split_ifs with h
          · exact heig₁ ⟨i.1, h⟩ T hT
          · exact heig₂ ⟨i.1 - n₁, by omega⟩ T hT

private lemma countable_sl2z : Countable SL2Z :=
  Function.Injective.countable (f := fun γ : SL2Z => (γ.1 0 0, γ.1 0 1, γ.1 1 0, γ.1 1 1))
    fun γ₁ γ₂ h => by
      rcases Prod.mk.inj h with ⟨h00, hrest⟩
      rcases Prod.mk.inj hrest with ⟨h01, hrest2⟩
      rcases Prod.mk.inj hrest2 with ⟨h10, h11⟩
      ext i j; fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact h10
      · exact h11

private def CuspGood (f : ℍ → ℂ) : Prop := MDiff f ∧ (∀ γ : SL2Z, IsZeroAtImInfty
      (map (2 : ℤ) (mGL γ) f)) ∧
  ∃ M : ℕ, 0 < M ∧ ∀ γ : SL2Z, Function.Periodic
      ((map (2 : ℤ) (mGL γ) f) ∘
        ofComplex) (M : ℝ)

private lemma mapGL_det_pos (γ : SL2Z) :
    0 < (mGL γ).det.val := by
  have h : (mGL γ).det.val = 1 := by simp
  linarith

private lemma mul_mapGL_det_pos {α : GL2R}
    (hα : 0 < α.det.val) (γ : SL2Z) :
    0 < (α * mGL γ).det.val := by
  have h1 : (mGL γ).det.val = 1 := by simp
  have h2 : (α * mGL γ).det.val =
      α.det.val * (mGL γ).det.val := by
    rw [map_mul, Units.val_mul]
  rw [h2, h1, mul_one]; exact hα

private lemma inv_gl_det_pos {g : GL2R}
    (hg : 0 < g.det.val) : 0 < (g⁻¹).det.val := by
  have hm : (g⁻¹).det.val * g.det.val = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  nlinarith

private lemma continuousAt_extH {F : ℍ → ℂ} (hcont : Continuous F)
    {w : ℂ} (hw : 0 < w.im) : ContinuousAt (extH F) w := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
  intro s hs
  have hF : F ⁻¹' s ∈ nhds (⟨w, hw⟩ : ℍ) :=
    hcont.continuousAt (by simpa only [extH, dif_pos hw] using hs)
  rw [nhds_induced] at hF
  obtain ⟨t, ht, hts⟩ := hF
  filter_upwards [ht, hopen.mem_nhds hw] with z hzt hzim
  simp only [extH, dif_pos hzim]; exact hts hzt

private lemma integrableOn_fdOpen_of_exp_decay (F : ℍ → ℂ)
    (hcont : Continuous F) (hzero : IsZeroAtImInfty F)
    {M : ℕ} (hM : 0 < M)
    (hper : Function.Periodic (F ∘ ofComplex) (M : ℝ))
    (hhol : MDiff F) :
    IntegrableOn (fun w : ℂ => ‖extH F w‖ ^ 2) fdOpen volume := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdec := hzero.exp_decay_atImInfty hMpos hper hhol hzero.isBoundedAtImInfty
  rw [Asymptotics.isBigO_iff] at hdec
  obtain ⟨C, hCev⟩ := hdec
  rw [atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hCev
  obtain ⟨Y₀, hY₀⟩ := hCev
  let Y : ℝ := max Y₀ 1
  let c0 : ℝ := Real.sqrt 3 / 2
  have hc0 : 0 < c0 := by positivity
  have hY_ge : c0 ≤ Y := by
    have : Real.sqrt 3 < 2 := by
      have : (Real.sqrt 3) ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have : c0 < 1 := by simp only [c0]; linarith
    exact le_trans this.le (le_max_right Y₀ 1)
  have hcont_ext : ContinuousOn (fun w : ℂ => ‖extH F w‖)
      {w : ℂ | w.re ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ w.im ∈ Set.Icc c0 Y} :=
    ContinuousOn.norm fun _ hw =>
      (continuousAt_extH hcont (lt_of_lt_of_le hc0 hw.2.1)).continuousWithinAt
  let K : Set ℂ := {w : ℂ | w.re ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ w.im ∈ Set.Icc c0 Y}
  have hK_compact : IsCompact K := by
    let e := Complex.equivRealProdCLM
    have heq : K = e.symm '' (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc c0 Y) := by
      ext w; simp only [K, Set.mem_image, Set.mem_prod]
      refine ⟨fun h => ⟨(w.re, w.im), h, by apply Complex.ext <;> simp [e]⟩, ?_⟩
      rintro ⟨⟨x, y⟩, hx, rfl⟩; simpa [e] using hx
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  have hK_ne : K.Nonempty := ⟨⟨0, Y⟩, by simp [K, hY_ge]⟩
  obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn hK_ne hcont_ext
  let B : ℝ := max (‖extH F w₀‖) (|C|) + 1
  have hB_pos : 0 < B := by positivity
  let α : ℝ := 4 * Real.pi / (M : ℝ)
  have hα_pos : 0 < α := div_pos (by positivity) hMpos
  have hbound : ∀ w ∈ fdOpen,
      ‖extH F w‖ ^ 2 ≤ B ^ 2 * Real.exp (α * Y) * Real.exp (-α * w.im) := by
    intro w hw
    have him : c0 < w.im := fdOpen_im_gt hw
    have hre := abs_lt.mp hw.2.2
    by_cases hle : w.im ≤ Y
    · have hwK : w ∈ K := ⟨⟨by linarith, by linarith⟩, ⟨him.le, hle⟩⟩
      have h1 : ‖extH F w‖ ≤ B := by
        have hmx : ‖extH F w‖ ≤ ‖extH F w₀‖ := hw₀ hwK
        have hle0 : ‖extH F w₀‖ ≤ max (‖extH F w₀‖) (|C|) := le_max_left _ _
        linarith
      have h2 : ‖extH F w‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (1 : ℝ) ≤ Real.exp (α * Y) * Real.exp (-α * w.im) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
      calc ‖extH F w‖ ^ 2 ≤ B ^ 2 * 1 := by linarith
        _ ≤ B ^ 2 * (Real.exp (α * Y) * Real.exp (-α * w.im)) := by gcongr
        _ = B ^ 2 * Real.exp (α * Y) * Real.exp (-α * w.im) := by ring
    · have hgt : Y < w.im := lt_of_not_ge hle
      have hY0 : Y₀ ≤ (⟨w, hw.1⟩ : ℍ).im := le_trans (le_max_left Y₀ 1) hgt.le
      have hdec_w := hY₀ _ hY0 ⟨w, hw.1⟩ rfl
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hdec_w
      have hCB : C ≤ B :=
        le_trans (le_abs_self C) (by linarith [le_max_right (‖extH F w₀‖) (|C|)])
      have h1 : ‖extH F w‖ ≤ B * Real.exp (-2 * Real.pi * w.im / (M : ℝ)) := by
        simp only [extH, dif_pos hw.1]
        exact le_trans hdec_w (mul_le_mul_of_nonneg_right hCB (Real.exp_pos _).le)
      have h2 : ‖extH F w‖ ^ 2 ≤ B ^ 2 * Real.exp (-α * w.im) := by
        calc ‖extH F w‖ ^ 2
            ≤ (B * Real.exp (-2 * Real.pi * w.im / (M : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg
              _) h1 2
          _ = B ^ 2 * Real.exp (-α * w.im) := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 1; congr 1; simp only [α]; push_cast; ring
      have h3 : (1 : ℝ) ≤ Real.exp (α * Y) :=
        Real.one_le_exp (mul_nonneg hα_pos.le (le_trans (by norm_num) (le_max_right Y₀ 1)))
      calc ‖extH F w‖ ^ 2 ≤ B ^ 2 * 1 * Real.exp (-α * w.im) := by linarith
        _ ≤ B ^ 2 * Real.exp (α * Y) * Real.exp (-α * w.im) := by gcongr
  let e : ℂ ≃ᵐ (ℝ × ℝ) := Complex.measurableEquivRealProd
  have hmp : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ => B ^ 2 * Real.exp (α * Y) * Real.exp (-α * p.2))
      (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) := by
    have h1 : IntegrableOn (fun _ : ℝ => B ^ 2 * Real.exp (α * Y))
        (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) volume :=
      integrableOn_const (by simp)
    have h2 : IntegrableOn (fun y : ℝ => Real.exp (-α * y)) (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα_pos) 0
    have h12 := h1.integrable.mul_prod h2.integrable
    rw [IntegrableOn, ← Measure.prod_restrict]; exact h12
  have hint_dom : IntegrableOn
      (fun w : ℂ => B ^ 2 * Real.exp (α * Y) * Real.exp (-α * w.im)) fdOpen volume := by
    have hint_S : IntegrableOn
        (fun w : ℂ => B ^ 2 * Real.exp (α * Y) * Real.exp (-α * w.im))
        (e ⁻¹' (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Ioi (0 : ℝ))) volume := by
      have hms : MeasurableSet (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Ioi (0 : ℝ)) :=
        measurableSet_Ioo.prod measurableSet_Ioi
      have hp : IntegrableOn
          ((fun p : ℝ × ℝ => B ^ 2 * Real.exp (α * Y) * Real.exp (-α * p.2)) ∘ e)
          (e ⁻¹' (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Ioi (0 : ℝ))) volume :=
        (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hint_prod
      exact hp
    refine hint_S.mono_set fun w hw => ?_
    exact ⟨abs_lt.mp hw.2.2, hw.1⟩
  have hasm : AEStronglyMeasurable (fun w : ℂ => ‖extH F w‖ ^ 2) (volume.restrict fdOpen) :=
    ((ContinuousOn.norm fun _ hw =>
      (continuousAt_extH hcont hw.1).continuousWithinAt).pow 2).aestronglyMeasurable
      meas_fdOpen
  refine hint_dom.mono' hasm ?_
  filter_upwards [ae_restrict_mem meas_fdOpen] with w hw
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound w hw

private lemma intOn_pet_fd {f g : ℍ → ℂ}
    (hf : CuspGood f) (hg : CuspGood g) (γ : SL2Z) :
    IntegrableOn
      (petInt (map (2 : ℤ) (mGL γ) f)
        (map (2 : ℤ) (mGL γ) g))
      fdOpen volume := by
  let F := map (2 : ℤ) (mGL γ) f
  let G := map (2 : ℤ) (mGL γ) g
  obtain ⟨Mf, hMf, hperf⟩ := hf.2.2
  obtain ⟨Mg, hMg, hperg⟩ := hg.2.2
  have hholF : MDiff F := hf.1.slash (k := (2 : ℤ)) _
  have hholG : MDiff G := hg.1.slash (k := (2 : ℤ)) _
  have hiF := integrableOn_fdOpen_of_exp_decay F hholF.continuous (hf.2.1 γ) hMf (hperf γ) hholF
  have hiG := integrableOn_fdOpen_of_exp_decay G hholG.continuous (hg.2.1 γ) hMg (hperg γ) hholG
  have hdom : IntegrableOn (fun w : ℂ => ‖extH F w‖ ^ 2 + ‖extH G w‖ ^ 2) fdOpen volume :=
    hiF.add hiG
  have hco_ext : ∀ H : ℍ → ℂ, Continuous H → ContinuousOn (extH H) fdOpen :=
    fun _ hH _ hw => (continuousAt_extH hH hw.1).continuousWithinAt
  have hasm : AEStronglyMeasurable (petInt F G) (volume.restrict fdOpen) :=
    ((hco_ext F hholF.continuous).mul
      (continuous_star.comp_continuousOn (hco_ext G hholG.continuous))).aestronglyMeasurable
      meas_fdOpen
  refine hdom.mono' hasm ?_
  filter_upwards [ae_restrict_mem meas_fdOpen] with w _
  simp only [petInt, norm_mul, norm_star]
  nlinarith [sq_nonneg (‖extH F w‖ - ‖extH G w‖), norm_nonneg (extH F w), norm_nonneg (extH G w)]

private def SlashInvOn (H : Subgroup SL2Z) (f : ℍ → ℂ) : Prop := ∀ h ∈ H, map (2 : ℤ)
  (mGL
  h) f = f

private noncomputable def petTerm (H : Subgroup SL2Z)
    (f g : ℍ → ℂ) (hf : SlashInvOn H f) (hg : SlashInvOn H g)
    (q : SL2Z ⧸ H) : ℂ :=
  Quotient.liftOn' q
    (fun γ : SL2Z => ∫ w in fdOpen, petInt (map (2 : ℤ) (mGL γ⁻¹) f)
          (map (2 : ℤ) (mGL γ⁻¹) g) w)
    (fun γ₁ γ₂ hrel => by
      have hm : γ₁⁻¹ * γ₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
      have hm' : γ₂⁻¹ * γ₁ ∈ H := by simpa [mul_inv_rev] using H.inv_mem hm
      have heq : γ₂⁻¹ = (γ₂⁻¹ * γ₁) * γ₁⁻¹ := by group
      have hf' : map (2 : ℤ) (mGL γ₂⁻¹) f =
          map (2 : ℤ) (mGL γ₁⁻¹) f := by
        rw [heq, map_mul, slash_mul, hf _ hm']
      have hg' : map (2 : ℤ) (mGL γ₂⁻¹) g =
          map (2 : ℤ) (mGL γ₁⁻¹) g := by
        rw [heq, map_mul, slash_mul, hg _ hm']
      rw [hf', hg'])

private noncomputable def petSub (H : Subgroup SL2Z)
    (f g : ℍ → ℂ) (hf : SlashInvOn H f) (hg : SlashInvOn H g) : ℂ :=
  ∑ᶠ q : SL2Z ⧸ H, petTerm H f g hf hg q

private def isPosSL (γ : SL2Z) : Prop := 0 < γ.1 1 0 ∨ (γ.1 1 0 = 0 ∧ 0 < γ.1 1 1)

private lemma isPosSL_xor (γ : SL2Z) :
    (isPosSL γ ∧ ¬ isPosSL (-γ)) ∨ (¬ isPosSL γ ∧ isPosSL (-γ)) := by
  have hne : ¬ (γ.1 1 0 = 0 ∧ γ.1 1 1 = 0) := by
    rintro ⟨hc, hd⟩
    have hdet := sl_det_two γ
    rw [hc, hd] at hdet; norm_num at hdet
  have hn10 : (-γ : SL2Z).1 1 0 = -γ.1 1 0 := rfl
  have hn11 : (-γ : SL2Z).1 1 1 = -γ.1 1 1 := rfl
  simp only [isPosSL, hn10, hn11]; omega

private noncomputable def sl2zSignEquiv : Bool × {γ : SL2Z // isPosSL γ} ≃ SL2Z := by
  classical
  exact
    { toFun := fun bp => if bp.1 then bp.2.1 else -bp.2.1
      invFun := fun γ => if h : isPosSL γ then (true, ⟨γ, h⟩)
        else (false, ⟨-γ, ((isPosSL_xor γ).resolve_left fun h1 => h h1.1).2⟩)
      left_inv := by
        rintro ⟨b, ⟨γ, hγ⟩⟩
        cases b
        · have hn : ¬ isPosSL (-γ) := ((isPosSL_xor γ).resolve_right fun h => h.1 hγ).2
          simp [hn]
        · simp [hγ]
      right_inv := fun γ => by by_cases h : isPosSL γ <;> simp [h] }

private lemma moebiusC_mul_mapGL_neg (α : GL2R)
    (γ : SL2Z) (w : ℂ) :
    moebC (α * mGL (-γ)) w =
      moebC (α * mGL γ) w := by
  have hent : ∀ i j : Fin 2, (α * mGL (-γ)).1 i j =
      -(α * mGL γ).1 i j := fun i j => by
    change (α.1 * (mGL (-γ)).1) i j = _
    simp [mul_apply, sum_univ_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  simp only [moebC, hent, ofReal_neg]
  have hnum : -(((α * mGL γ).1 0 0 : ℝ) : ℂ) * w + -(((α * mGL γ).1 0 1 : ℝ) : ℂ) =
      -((((α * mGL γ).1 0 0 : ℝ) : ℂ) * w +
        (((α * mGL γ).1 0 1 : ℝ) : ℂ)) := by ring
  have hden : -(((α * mGL γ).1 1 0 : ℝ) : ℂ) * w + -(((α * mGL γ).1 1 1 : ℝ) : ℂ) =
      -((((α * mGL γ).1 1 0 : ℝ) : ℂ) * w +
        (((α * mGL γ).1 1 1 : ℝ) : ℂ)) := by ring
  rw [hnum, hden, neg_div_neg_eq]

private lemma double_hasSum_via_sign {F : SL2Z → ℂ} {I : ℂ}
    (hneg : ∀ γ : SL2Z, F (-γ) = F γ)
    (hpos : HasSum (fun p : {γ : SL2Z // isPosSL γ} => F p.1) I)
    (hnorm : Summable (fun p : {γ : SL2Z // isPosSL γ} => ‖F p.1‖)) :
    (2 : ℂ) * I = ∑' γ : SL2Z, F γ := by
  let PosT := {γ : SL2Z // isPosSL γ}
  have htrue : HasSum (fun p : PosT => F (sl2zSignEquiv (true, p))) I := hpos
  have hfalse : HasSum (fun p : PosT => F (sl2zSignEquiv (false, p))) I :=
    hpos.congr_fun fun p => hneg p.1
  have hnorm2 : Summable (fun bp : Bool × PosT => ‖F (sl2zSignEquiv bp)‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun b => ?_, (hasSum_fintype _).summable⟩
    cases b
    · exact hnorm.congr fun p => congr_arg norm (hneg p.1).symm
    · exact hnorm
  have hsc : Summable (fun bp : Bool × PosT => F (sl2zSignEquiv bp)) := hnorm2.of_norm
  have hts : (∑' bp : Bool × PosT, F (sl2zSignEquiv bp)) = (2 : ℂ) * I := by
    rw [Summable.tsum_prod' hsc (fun b => by cases b; exact hfalse.summable; exact htrue.summable),
      tsum_fintype, Fintype.sum_bool, htrue.tsum_eq, hfalse.tsum_eq, two_mul]
  exact ((Equiv.hasSum_iff sl2zSignEquiv).mp (hts ▸ hsc.hasSum)).tsum_eq.symm

private lemma integral_cut_by_sl_fdOpen
    (hdisj : ∀ (γ : SL2Z) {w : ℂ}, w ∈ fdOpen → moebC (mGL γ) w ∈ fdOpen → γ = 1 ∨ γ = -1)
    (hcov : volume ({w : ℂ | 0 < w.im} \
      ⋃ γ : SL2Z, moebC (mGL γ) '' fdOpen) = 0)
    (hmoeb_mul : ∀ (g₁ g₂ : GL2R), 0 < g₁.det.val → 0 < g₂.det.val → ∀ {w : ℂ}, 0 < w.im →
      moebC (g₁ * g₂) w = moebC g₁ (moebC g₂ w))
    (hmoeb_im : ∀ (g : GL2R), 0 < g.det.val → ∀ {w : ℂ}, 0 < w.im → 0 < (moebC g w).im)
    (hmoeb_deriv : ∀ (g : GL2R), 0 < g.det.val → ∀ {w : ℂ}, 0 < w.im →
      DifferentiableAt ℝ (moebC g) w)
    (α : GL2R) (hα : 0 < α.det.val)
    {E : Set ℂ} (hEm : MeasurableSet E) (hE : ∀ u ∈ E, 0 < u.im)
    {Φ : ℂ → ℂ} (hΦ : IntegrableOn Φ E volume) :
    (2 : ℂ) * ∫ u in E, Φ u = ∑' γ : SL2Z,
        ∫ u in E ∩ (moebC (α * mGL γ) '' fdOpen), Φ u := by
  have : Countable SL2Z := countable_sl2z
  let S : SL2Z → Set ℂ := fun γ => moebC (α * mGL γ) '' fdOpen
  have hSm : ∀ γ : SL2Z, MeasurableSet (S γ) := by
    intro γ
    let g := α * mGL γ
    have hg : 0 < g.det.val := mul_mapGL_det_pos hα γ
    have hginv : 0 < (g⁻¹).det.val := inv_gl_det_pos hg
    have heq : S γ = {u : ℂ | 0 < u.im ∧ moebC g⁻¹ u ∈ fdOpen} := by
      ext u; constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨hmoeb_im g hg hw.1, ?_⟩
        rw [← hmoeb_mul g⁻¹ g hginv hg hw.1, inv_mul_cancel]
        simpa [moebC] using hw
      · rintro ⟨hu, hmem⟩
        refine ⟨moebC g⁻¹ u, hmem, ?_⟩
        rw [← hmoeb_mul g g⁻¹ hg hginv hu, mul_inv_cancel]; simp [moebC]
    rw [heq]
    have hopen : IsOpen {u : ℂ | 0 < u.im ∧ moebC g⁻¹ u ∈ fdOpen} := by
      have hoH : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
      have hco : ContinuousOn (moebC g⁻¹) {u : ℂ | 0 < u.im} := fun u hu =>
        (hmoeb_deriv g⁻¹ hginv hu).continuousAt.continuousWithinAt
      simpa [Set.inter_def] using hco.isOpen_inter_preimage hoH isOpen_fdOpen
    exact hopen.measurableSet
  have hS_neg : ∀ γ : SL2Z, S (-γ) = S γ := fun γ => by
    ext u; simp only [S, Set.mem_image, moebiusC_mul_mapGL_neg]
  let PosT := {γ : SL2Z // isPosSL γ}
  have hdisj_pos : Pairwise fun p₁ p₂ : PosT => Disjoint (E ∩ S p₁.1) (E ∩ S p₂.1) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    rintro u ⟨_, w₁, hw₁, heq₁⟩ ⟨_, w₂, hw₂, heq₂⟩
    have hαinv : 0 < (α⁻¹).det.val := inv_gl_det_pos hα
    have hd1 : 0 < (mGL p₁.1).det.val := mapGL_det_pos p₁.1
    have hd2 : 0 < (mGL p₂.1).det.val := mapGL_det_pos p₂.1
    have hd1i : 0 < (mGL p₁.1⁻¹).det.val := mapGL_det_pos p₁.1⁻¹
    have heq : moebC (mGL (p₁.1⁻¹ * p₂.1)) w₂ = w₁ := by
      have h1 : moebC (mGL p₁.1) w₁ =
          moebC (mGL p₂.1) w₂ := by
        have h' := congr_arg (moebC α⁻¹) (heq₁.trans heq₂.symm)
        rw [hmoeb_mul α _ hα hd1 hw₁.1, hmoeb_mul α _ hα hd2 hw₂.1,
          ← hmoeb_mul α⁻¹ α hαinv hα (hmoeb_im _ hd1 hw₁.1),
          ← hmoeb_mul α⁻¹ α hαinv hα (hmoeb_im _ hd2 hw₂.1), inv_mul_cancel] at h'
        simpa [moebC] using h'
      rw [map_mul, hmoeb_mul _ _ hd1i hd2 hw₂.1, ← h1,
        ← hmoeb_mul _ _ hd1i hd1 hw₁.1, ← map_mul, inv_mul_cancel, map_one]
      simp [moebC]
    rcases hdisj (p₁.1⁻¹ * p₂.1) hw₂ (heq.symm ▸ hw₁) with h1 | hm1
    · exact hne (Subtype.ext (inv_mul_eq_one.mp h1))
    · have hp2 : p₂.1 = -p₁.1 := by
        have := congr_arg (p₁.1 * ·) hm1
        simpa [mul_assoc] using this
      have hp2_pos := p₂.2
      rw [hp2] at hp2_pos
      rcases isPosSL_xor p₁.1 with ⟨_, hn⟩ | ⟨hn, _⟩
      · exact hn hp2_pos
      · exact hn p₁.2
  have hnull_diff : volume (E \ ⋃ p : PosT, (E ∩ S p.1)) = 0 := by
    let N0 : Set ℂ := {w : ℂ | 0 < w.im} \
      ⋃ γ : SL2Z, moebC (mGL γ) '' fdOpen
    have hsub : E \ ⋃ p : PosT, (E ∩ S p.1) ⊆ moebC α '' N0 := by
      intro u ⟨huE, hunot⟩
      have hαinv : 0 < (α⁻¹).det.val := inv_gl_det_pos hα
      refine ⟨moebC α⁻¹ u, ⟨hmoeb_im α⁻¹ hαinv (hE u huE), ?_⟩, ?_⟩
      · intro hmem
        obtain ⟨γ, w, hw, hw_eq⟩ := Set.mem_iUnion.mp hmem
        have hdγ : 0 < (mGL γ).det.val := mapGL_det_pos γ
        have hu_S : u ∈ S γ := by
          refine ⟨w, hw, ?_⟩
          rw [hmoeb_mul α _ hα hdγ hw.1, hw_eq,
            ← hmoeb_mul α α⁻¹ hα hαinv (hE u huE), mul_inv_cancel]
          simp [moebC]
        rcases isPosSL_xor γ with ⟨hp, _⟩ | ⟨_, hnp⟩
        · exact hunot (Set.mem_iUnion.mpr ⟨⟨γ, hp⟩, huE, hu_S⟩)
        · exact hunot (Set.mem_iUnion.mpr ⟨⟨-γ, hnp⟩, huE, (hS_neg γ).symm ▸ hu_S⟩)
      · rw [← hmoeb_mul α α⁻¹ hα hαinv (hE u huE), mul_inv_cancel]; simp [moebC]
    have hdiff_N0 : DifferentiableOn ℝ (moebC α) N0 := fun w hw =>
      (hmoeb_deriv α hα hw.1).differentiableWithinAt
    exact measure_mono_null hsub
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff_N0 hcov)
  have hsum_pos : HasSum (fun p : PosT => ∫ u in E ∩ S p.1, Φ u) (∫ u in E, Φ u) := by
    have hU_sub : (⋃ p : PosT, E ∩ S p.1) ⊆ E := Set.iUnion_subset fun _ => Set.inter_subset_left
    have hae : (⋃ p : PosT, E ∩ S p.1 : Set ℂ) =ᵐ[volume] E :=
      Filter.EventuallyEq.symm (ae_eq_set.mpr
        ⟨hnull_diff, by rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]⟩)
    have hintU : IntegrableOn Φ (⋃ p : PosT, E ∩ S p.1) volume := hΦ.mono_set hU_sub
    have hts := hasSum_integral_iUnion
      (fun p : PosT => hEm.inter (hSm p.1)) hdisj_pos hintU
    rwa [setIntegral_congr_set hae] at hts
  have hpos_norm : Summable (fun p : PosT => ‖∫ u in E ∩ S p.1, Φ u‖) := by
    have hU_sub : (⋃ p : PosT, E ∩ S p.1) ⊆ E := Set.iUnion_subset fun _ => Set.inter_subset_left
    have hΦn : IntegrableOn (fun u => ‖Φ u‖) (⋃ p : PosT, E ∩ S p.1) volume :=
      (IntegrableOn.mono_set hΦ hU_sub).norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_integral_le_integral_norm _)
      (hasSum_integral_iUnion (fun p : PosT => hEm.inter (hSm p.1))
        hdisj_pos hΦn).summable
  exact double_hasSum_via_sign
    (fun γ => by change ∫ u in E ∩ S (-γ), Φ u = ∫ u in E ∩ S γ, Φ u; rw [hS_neg])
    hsum_pos hpos_norm

private lemma petSub_conj
    (hdisj : ∀ (γ : SL2Z) {w : ℂ}, w ∈ fdOpen → moebC (mGL γ) w ∈ fdOpen → γ = 1 ∨ γ = -1)
    (hcov : volume ({w : ℂ | 0 < w.im} \
      ⋃ γ : SL2Z, moebC (mGL γ) '' fdOpen) = 0)
    (hmoeb_mul : ∀ (g₁ g₂ : GL2R), 0 < g₁.det.val → 0 < g₂.det.val → ∀ {w : ℂ}, 0 < w.im →
      moebC (g₁ * g₂) w = moebC g₁ (moebC g₂ w))
    (hmoeb_im : ∀ (g : GL2R), 0 < g.det.val → ∀ {w : ℂ}, 0 < w.im → 0 < (moebC g w).im)
    (hmoeb_deriv : ∀ (g : GL2R), 0 < g.det.val → ∀ {w : ℂ}, 0 < w.im →
      DifferentiableAt ℝ (moebC g) w)
    (hjac : ∀ (β : GL2R), 0 < β.det.val →
      ∀ (f g : ℍ → ℂ) {E : Set ℂ}, MeasurableSet E → (∀ w ∈ E, 0 < w.im) →
      ∫ u in moebC β '' E, petInt f g u = ∫ w in E, petInt (map (2 : ℤ) β f)
        (map (2 : ℤ) β g) w)
    (hint_img : ∀ (β : GL2R), 0 < β.det.val → ∀ (f g : ℍ → ℂ),
      IntegrableOn (petInt (map (2 : ℤ) β f) (map (2 : ℤ) β g))
        fdOpen volume →
      IntegrableOn (petInt f g) (moebC β '' fdOpen) volume)
    (H₁ H₂ : Subgroup SL2Z) [H₁.FiniteIndex] [H₂.FiniteIndex]
    (α : GL2R) (hα : 0 < α.det.val)
    (eH : H₁ ≃ H₂)
    (heH : ∀ h : H₁, mGL h.1 * α = α * mGL (eH h).1)
    {f g : ℍ → ℂ}
    (hf : SlashInvOn H₁ f) (hg : SlashInvOn H₁ g)
    (hf_int : CuspGood f) (hg_int : CuspGood g)
    (hfα_int : CuspGood (map (2 : ℤ) α f))
    (hgα_int : CuspGood (map (2 : ℤ) α g)) :
    have hfα : SlashInvOn H₂ (map (2 : ℤ) α f) := fun h₂ hh₂ => by
      let h₁ := eH.symm ⟨h₂, hh₂⟩
      have hrel : α * mGL h₂ =
          mGL h₁.1 * α := by
        simpa [h₁] using (heH h₁).symm
      rw [← slash_mul, hrel, slash_mul, hf h₁.1 h₁.2]
    have hgα : SlashInvOn H₂ (map (2 : ℤ) α g) := fun h₂ hh₂ => by
      let h₁ := eH.symm ⟨h₂, hh₂⟩
      have hrel : α * mGL h₂ =
          mGL h₁.1 * α := by
        simpa [h₁] using (heH h₁).symm
      rw [← slash_mul, hrel, slash_mul, hg h₁.1 h₁.2]
    (∑ᶠ r : SL2Z ⧸ H₂, petTerm H₂ (map (2 : ℤ) α f) (map (2 : ℤ) α g) hfα
      hgα r) =
    (∑ᶠ q : SL2Z ⧸ H₁, petTerm H₁ f g hf hg q) := by
  classical
  have : Countable SL2Z := countable_sl2z
  intro hfα hgα
  have hfin1 : Finite (SL2Z ⧸ H₁) := Subgroup.finite_quotient_of_finiteIndex
  have hfin2 : Finite (SL2Z ⧸ H₂) := Subgroup.finite_quotient_of_finiteIndex
  let ft1 : Fintype (SL2Z ⧸ H₁) := Fintype.ofFinite _
  let ft2 : Fintype (SL2Z ⧸ H₂) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let rep1 : SL2Z ⧸ H₁ → SL2Z := fun q => Quotient.out q
  let rep2 : SL2Z ⧸ H₂ → SL2Z := fun r => Quotient.out r
  have hrep1 : ∀ q : SL2Z ⧸ H₁, (QuotientGroup.mk (rep1 q) : SL2Z ⧸ H₁) = q := Quotient.out_eq
  have hrep2 : ∀ r : SL2Z ⧸ H₂, (QuotientGroup.mk (rep2 r) : SL2Z ⧸ H₂) = r := Quotient.out_eq
  let dec1 : (SL2Z ⧸ H₁) × H₁ ≃ SL2Z :=
    { toFun := fun p => p.2.1⁻¹ * (rep1 p.1)⁻¹
      invFun := fun γ =>
        let q : SL2Z ⧸ H₁ := QuotientGroup.mk γ⁻¹
        have hmem : (rep1 q)⁻¹ * γ⁻¹ ∈ H₁ := by
          apply QuotientGroup.leftRel_apply.mp; exact Quotient.exact' (hrep1 q)
        (q, ⟨(rep1 q)⁻¹ * γ⁻¹, hmem⟩)
      left_inv := by
        rintro ⟨q, ⟨h, hh⟩⟩
        have hq : (QuotientGroup.mk ((h⁻¹ * (rep1 q)⁻¹)⁻¹) : SL2Z ⧸ H₁) = q := by
          rw [mul_inv_rev, inv_inv, inv_inv]
          have hrel : (QuotientGroup.mk (rep1 q * h) : SL2Z ⧸ H₁) = QuotientGroup.mk (rep1 q) :=
            Quotient.sound' (QuotientGroup.leftRel_apply.mpr (by simpa using hh))
          rw [hrel, hrep1 q]
        refine Prod.ext hq (Subtype.ext ?_)
        dsimp only
        have hq' : (QuotientGroup.mk ((h⁻¹ * (rep1 q)⁻¹)⁻¹) : SL2Z ⧸ H₁) = q := hq
        rw [hq', mul_inv_rev, inv_inv, inv_inv, inv_mul_cancel_left]
      right_inv := fun γ => by simp [mul_assoc] }
  let dec2 : (SL2Z ⧸ H₂) × H₂ ≃ SL2Z :=
    { toFun := fun p => p.2.1⁻¹ * (rep2 p.1)⁻¹
      invFun := fun γ =>
        let r : SL2Z ⧸ H₂ := QuotientGroup.mk γ⁻¹
        have hmem : (rep2 r)⁻¹ * γ⁻¹ ∈ H₂ :=
          QuotientGroup.leftRel_apply.mp (Quotient.exact' (hrep2 r))
        (r, ⟨(rep2 r)⁻¹ * γ⁻¹, hmem⟩)
      left_inv := by
        rintro ⟨r, ⟨h, hh⟩⟩
        have hr : (QuotientGroup.mk ((h⁻¹ * (rep2 r)⁻¹)⁻¹) : SL2Z ⧸ H₂) = r := by
          rw [mul_inv_rev, inv_inv, inv_inv]
          have hrel : (QuotientGroup.mk (rep2 r * h) : SL2Z ⧸ H₂) = QuotientGroup.mk (rep2 r) :=
            Quotient.sound' (QuotientGroup.leftRel_apply.mpr (by simpa using hh))
          rw [hrel, hrep2 r]
        refine Prod.ext hr (Subtype.ext ?_)
        dsimp only
        have hr' : (QuotientGroup.mk ((h⁻¹ * (rep2 r)⁻¹)⁻¹) : SL2Z ⧸ H₂) = r := hr
        rw [hr', mul_inv_rev, inv_inv, inv_inv, inv_mul_cancel_left]
      right_inv := fun γ => by simp [mul_assoc] }
  have hopen_im : ∀ (g : GL2R), 0 < g.det.val → MeasurableSet (moebC g '' fdOpen) ∧
      (∀ u ∈ moebC g '' fdOpen, 0 < u.im) := by
    intro g hg
    have hginv : 0 < (g⁻¹).det.val := by
      have hm : (g⁻¹).det.val * g.det.val = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      nlinarith
    refine ⟨?_, ?_⟩
    · have heq : moebC g '' fdOpen = {u : ℂ | 0 < u.im ∧ moebC g⁻¹ u ∈ fdOpen} := by
        ext u; constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨hmoeb_im g hg hw.1, ?_⟩
          rw [← hmoeb_mul g⁻¹ g hginv hg hw.1, inv_mul_cancel]; simpa [moebC] using hw
        · rintro ⟨hu, hmem⟩
          refine ⟨moebC g⁻¹ u, hmem, ?_⟩
          rw [← hmoeb_mul g g⁻¹ hg hginv hu, mul_inv_cancel]; simp [moebC]
      rw [heq]
      have hoH : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
      have hco : ContinuousOn (moebC g⁻¹) {u : ℂ | 0 < u.im} := fun u hu =>
        (hmoeb_deriv g⁻¹ hginv hu).continuousAt.continuousWithinAt
      exact (by simpa [Set.inter_def] using hco.isOpen_inter_preimage hoH isOpen_fdOpen :
        IsOpen _).measurableSet
    · rintro _ ⟨w, hw, rfl⟩; exact hmoeb_im g hg hw.1
  let Fset : SL2Z ⧸ H₁ → Set ℂ := fun q => moebC (mGL (rep1 q)⁻¹) '' fdOpen
  let Gset : SL2Z ⧸ H₂ → Set ℂ := fun r => moebC (α * mGL (rep2 r)⁻¹) '' fdOpen
  have hdet_αr : ∀ r : SL2Z ⧸ H₂,
      0 < (α * mGL (rep2 r)⁻¹).det.val := fun r => by
    have h1 : (mGL (rep2 r)⁻¹).det.val = 1 := by simp
    have h2 : (α * mGL (rep2 r)⁻¹).det.val =
        α.det.val * (mGL (rep2 r)⁻¹).det.val := by simp
    rw [h2, h1, mul_one]; exact hα
  have hdet_q : ∀ q : SL2Z ⧸ H₁,
      0 < (mGL (rep1 q)⁻¹).det.val := fun _ => by simp
  have hint_F : ∀ q : SL2Z ⧸ H₁, IntegrableOn (petInt f g) (Fset q) volume := fun q =>
    hint_img _ (hdet_q q) f g (intOn_pet_fd hf_int hg_int (rep1 q)⁻¹)
  have hint_G : ∀ r : SL2Z ⧸ H₂, IntegrableOn (petInt f g) (Gset r) volume := fun r => by
    have hi := intOn_pet_fd hfα_int hgα_int (rep2 r)⁻¹
    simp only [← slash_mul] at hi; exact hint_img _ (hdet_αr r) f g hi
  suffices h2 : (2 : ℂ) * (∑ r : SL2Z ⧸ H₂, petTerm H₂ (map (2 : ℤ) α f)
    (map
    2 α g) hfα hgα r) =
      (2 : ℂ) * (∑ q : SL2Z ⧸ H₁, petTerm H₁ f g hf hg q) from
    mul_left_cancel₀ two_ne_zero h2
  have hlhs_G : ∀ r : SL2Z ⧸ H₂, petTerm H₂ (map (2 : ℤ) α f) (map (2 : ℤ)
    α g) hfα
    hgα r =
        ∫ u in Gset r, petInt f g u := by
    intro r
    conv_lhs => rw [← hrep2 r]
    change ∫ w in fdOpen, petInt
      (map (2 : ℤ) (mGL (rep2 r)⁻¹)
        (map (2 : ℤ) α f))
      (map (2 : ℤ) (mGL (rep2 r)⁻¹)
        (map (2 : ℤ) α g)) w = _
    simp only [← slash_mul]
    exact (hjac _ (hdet_αr r) f g meas_fdOpen (fun _ h => h.1)).symm
  have hrhs_F : ∀ q : SL2Z ⧸ H₁,
      petTerm H₁ f g hf hg q = ∫ u in Fset q, petInt f g u := by
    intro q
    conv_lhs => rw [← hrep1 q]
    exact (hjac _ (hdet_q q) f g meas_fdOpen (fun _ h => h.1)).symm
  simp_rw [hlhs_G, hrhs_F, mul_sum]
  have hcell : ∀ (q : SL2Z ⧸ H₁) (r : SL2Z ⧸ H₂) (h₁ : H₁), ∫ u in Gset r ∩
          (moebC (1 * mGL (dec1 (q, h₁))) '' fdOpen),
        petInt f g u =
      ∫ v in Fset q ∩
          (moebC (α * mGL (dec2 (r, (eH h₁)⁻¹))) '' fdOpen),
        petInt f g v := by
    intro q r h₁
    let g₁ := mGL h₁.1
    have hg₁ : 0 < g₁.det.val := by simp [g₁]
    have hg₁i : 0 < (g₁⁻¹).det.val := by simp [g₁]
    let Ecell : Set ℂ := Fset q ∩
      (moebC (α * mGL (dec2 (r, (eH h₁)⁻¹))) '' fdOpen)
    have hdet_d2 : 0 < (α * mGL (dec2 (r, (eH h₁)⁻¹))).det.val := by
      have h1 : (mGL (dec2 (r, (eH h₁)⁻¹))).det.val = 1 := by simp
      have h2 : (α * mGL (dec2 (r, (eH h₁)⁻¹))).det.val =
          α.det.val * (mGL (dec2 (r, (eH h₁)⁻¹))).det.val := by simp
      rw [h2, h1, mul_one]; exact hα
    have hEm : MeasurableSet Ecell := (hopen_im _ (hdet_q q)).1.inter (hopen_im _ hdet_d2).1
    have hEim : ∀ v ∈ Ecell, 0 < v.im := fun v hv => (hopen_im _ (hdet_q q)).2 v hv.1
    have himg : moebC g₁⁻¹ '' Ecell =
        Gset r ∩ (moebC (1 * mGL (dec1 (q, h₁))) '' fdOpen) := by
      have h1eq : moebC g₁⁻¹ '' Fset q =
          moebC (1 * mGL (dec1 (q, h₁))) '' fdOpen := by
        have hd1 : dec1 (q, h₁) = h₁.1⁻¹ * (rep1 q)⁻¹ := rfl
        simp only [Fset, hd1, one_mul, ← Set.image_comp]
        refine Set.image_congr fun w hw => ?_
        rw [comp_apply, ← hmoeb_mul g₁⁻¹ _ hg₁i (hdet_q q) hw.1, map_mul, map_inv,
          map_inv]
      have h2eq : moebC g₁⁻¹ ''
            (moebC (α * mGL (dec2 (r, (eH h₁)⁻¹))) '' fdOpen) =
          Gset r := by
        have hmat : g₁⁻¹ * (α * mGL (dec2 (r, (eH h₁)⁻¹))) =
            α * mGL (rep2 r)⁻¹ := by
          have hc : g₁ * α = α * mGL (eH h₁).1 := heH h₁
          have hc' : g₁⁻¹ * α = α * (mGL (eH h₁).1)⁻¹ := by
            apply mul_left_cancel (a := g₁); simp [← mul_assoc, hc]
          have hd2 : mGL (dec2 (r, (eH h₁)⁻¹)) = mGL (eH h₁).1 *
                mGL (rep2 r)⁻¹ := by
            change mGL ((((eH h₁)⁻¹).1)⁻¹ * (rep2 r)⁻¹) = _
            rw [map_mul, InvMemClass.coe_inv, inv_inv]
          rw [hd2, ← mul_assoc, hc', mul_assoc, inv_mul_cancel_left]
        simp only [Gset, ← Set.image_comp]
        refine Set.image_congr fun w hw => ?_
        rw [comp_apply, ← hmoeb_mul g₁⁻¹ _ hg₁i hdet_d2 hw.1, hmat]
      have hinj : Set.InjOn (moebC g₁⁻¹) {v : ℂ | 0 < v.im} := by
        intro v₁ hv₁ v₂ hv₂ heq
        have h1 := (hmoeb_mul g₁ g₁⁻¹ hg₁ hg₁i hv₁).symm
        have h2 := (hmoeb_mul g₁ g₁⁻¹ hg₁ hg₁i hv₂).symm
        have hid : ∀ w : ℂ, moebC 1 w = w := fun w => by simp [moebC]
        rw [mul_inv_cancel, hid] at h1 h2; rw [← h1, heq, h2]
      have hsub1 : Fset q ⊆ {v : ℂ | 0 < v.im} := (hopen_im _ (hdet_q q)).2
      have hsub2 : moebC (α * mGL (dec2 (r, (eH h₁)⁻¹))) '' fdOpen
          ⊆ {v : ℂ | 0 < v.im} := (hopen_im _ hdet_d2).2
      rw [← h1eq, ← h2eq]
      exact (Set.InjOn.image_inter hinj hsub1 hsub2).trans (Set.inter_comm _ _)
    rw [← himg, hjac g₁⁻¹ hg₁i f g hEm hEim]
    have hf1 : map (2 : ℤ) g₁⁻¹ f = f := by
      simpa [g₁, map_inv] using hf h₁.1⁻¹ (H₁.inv_mem h₁.2)
    have hg1 : map (2 : ℤ) g₁⁻¹ g = g := by
      simpa [g₁, map_inv] using hg h₁.1⁻¹ (H₁.inv_mem h₁.2)
    rw [hf1, hg1]
  have hsumm1 : ∀ r : SL2Z ⧸ H₂, Summable (fun p : (SL2Z ⧸ H₁) × H₁ => ‖∫ u in Gset r ∩
            (moebC (1 * mGL (dec1 p)) '' fdOpen),
          petInt f g u‖) := by
    intro r
    refine (dec1.summable_iff (f := fun γ : SL2Z =>
      ‖∫ u in Gset r ∩ (moebC (1 * mGL γ) '' fdOpen), petInt f g u‖)).mpr ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_integral_le_integral_norm _) ?_
    have hnorm_eq := integral_cut_by_sl_fdOpen hdisj hcov hmoeb_mul hmoeb_im hmoeb_deriv
      1 (by simp) (hopen_im _ (hdet_αr r)).1 (hopen_im _ (hdet_αr r)).2
      (Φ := fun u => ((‖petInt f g u‖ : ℝ) : ℂ)) (hint_G r).norm.ofReal
    by_contra hns
    have hreal : ¬ Summable (fun γ : SL2Z => ((∫ u in Gset r ∩ (moebC (1 * mGL γ) '' fdOpen),
          ‖petInt f g u‖ : ℝ) : ℂ)) := by
      intro hs
      exact hns (by simpa using Complex.reCLM.summable hs)
    have hts0 : ∑' γ : SL2Z, ∫ u in Gset r ∩ (moebC (1 * mGL γ) '' fdOpen),
          ((‖petInt f g u‖ : ℝ) : ℂ) = 0 := by
      have hconv : ∀ γ : SL2Z, ∫ u in Gset r ∩ (moebC (1 * mGL γ) '' fdOpen),
            ((‖petInt f g u‖ : ℝ) : ℂ) =
          ((∫ u in Gset r ∩ (moebC (1 * mGL γ) '' fdOpen),
            ‖petInt f g u‖ : ℝ) : ℂ) := fun _ => integral_ofReal
      simp_rw [hconv]; exact tsum_eq_zero_of_not_summable hreal
    rw [hts0] at hnorm_eq
    have hc0 : ∫ u in Gset r, ((‖petInt f g u‖ : ℝ) : ℂ) = 0 :=
      mul_left_cancel₀ two_ne_zero (hnorm_eq.trans (mul_zero 2).symm)
    have hzero : ∫ u in Gset r, ‖petInt f g u‖ = 0 :=
      ofReal_eq_zero.mp (integral_ofReal.symm.trans hc0)
    refine hns ?_
    have hall0 : ∀ γ : SL2Z, ∫ u in Gset r ∩ (moebC (1 * mGL γ) '' fdOpen),
          ‖petInt f g u‖ = 0 := fun γ =>
      le_antisymm
        (hzero ▸ setIntegral_mono_set (hint_G r).norm
          (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun _ h => h.1))
        (setIntegral_nonneg
          ((hopen_im _ (hdet_αr r)).1.inter (by
            simpa only [one_mul] using (hopen_im _ (by simp : 0 < (mGL γ).det.val)).1))
          fun _ _ => norm_nonneg _)
    simp_rw [hall0]; exact summable_zero
  have hsumm2 : ∀ q : SL2Z ⧸ H₁, Summable (fun p : (SL2Z ⧸ H₂) × H₂ => ‖∫ v in Fset q ∩
            (moebC (α * mGL (dec2 p)) '' fdOpen),
          petInt f g v‖) := by
    intro q
    refine (dec2.summable_iff (f := fun γ : SL2Z =>
      ‖∫ v in Fset q ∩ (moebC (α * mGL γ) '' fdOpen), petInt f g v‖)).mpr ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_integral_le_integral_norm _) ?_
    have hnorm_eq := integral_cut_by_sl_fdOpen hdisj hcov hmoeb_mul hmoeb_im hmoeb_deriv
      α hα (hopen_im _ (hdet_q q)).1 (hopen_im _ (hdet_q q)).2
      (Φ := fun v => ((‖petInt f g v‖ : ℝ) : ℂ)) (hint_F q).norm.ofReal
    by_contra hns
    have hreal : ¬ Summable (fun γ : SL2Z => ((∫ v in Fset q ∩ (moebC (α * mGL γ) '' fdOpen),
          ‖petInt f g v‖ : ℝ) : ℂ)) := fun hs =>
      hns (by simpa using Complex.reCLM.summable hs)
    have hts0 : ∑' γ : SL2Z, ∫ v in Fset q ∩ (moebC (α * mGL γ) '' fdOpen),
          ((‖petInt f g v‖ : ℝ) : ℂ) = 0 := by
      have hconv : ∀ γ : SL2Z, ∫ v in Fset q ∩ (moebC (α * mGL γ) '' fdOpen),
            ((‖petInt f g v‖ : ℝ) : ℂ) =
          ((∫ v in Fset q ∩ (moebC (α * mGL γ) '' fdOpen),
            ‖petInt f g v‖ : ℝ) : ℂ) := fun _ => integral_ofReal
      simp_rw [hconv]; exact tsum_eq_zero_of_not_summable hreal
    rw [hts0] at hnorm_eq
    have hc0 : ∫ v in Fset q, ((‖petInt f g v‖ : ℝ) : ℂ) = 0 :=
      mul_left_cancel₀ two_ne_zero (hnorm_eq.trans (mul_zero 2).symm)
    have hzero : ∫ v in Fset q, ‖petInt f g v‖ = 0 :=
      ofReal_eq_zero.mp (integral_ofReal.symm.trans hc0)
    refine hns ?_
    have hall0 : ∀ γ : SL2Z, ∫ v in Fset q ∩ (moebC (α * mGL γ) '' fdOpen),
          ‖petInt f g v‖ = 0 := fun γ =>
      le_antisymm
        (hzero ▸ setIntegral_mono_set (hint_F q).norm
          (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun _ h => h.1))
        (setIntegral_nonneg
          ((hopen_im _ (hdet_q q)).1.inter (hopen_im _ (by
            have h1 : (mGL γ).det.val = 1 := by simp
            have h2 : (α * mGL γ).det.val =
                α.det.val * (mGL γ).det.val := by simp
            rw [h2, h1, mul_one]; exact hα)).1)
          fun _ _ => norm_nonneg _)
    simp_rw [hall0]; exact summable_zero
  have hlhs_exp : ∑ r : SL2Z ⧸ H₂, (2 : ℂ) * ∫ u in Gset r, petInt f g u =
      ∑ r : SL2Z ⧸ H₂, ∑ q : SL2Z ⧸ H₁, ∑' h₁ : H₁, ∫ u in Gset r ∩
            (moebC (1 * mGL (dec1 (q, h₁))) '' fdOpen),
          petInt f g u := by
    refine sum_congr rfl fun r _ => ?_
    rw [integral_cut_by_sl_fdOpen hdisj hcov hmoeb_mul hmoeb_im hmoeb_deriv 1 (by simp)
      (hopen_im _ (hdet_αr r)).1 (hopen_im _ (hdet_αr r)).2 (hint_G r),
      ← dec1.tsum_eq]
    have hs := (hsumm1 r).of_norm
    rw [hs.tsum_prod' fun q => hs.comp_injective (Prod.mk_right_injective q), tsum_fintype]
  have hrhs_exp : ∑ q : SL2Z ⧸ H₁, (2 : ℂ) * ∫ v in Fset q, petInt f g v =
      ∑ q : SL2Z ⧸ H₁, ∑ r : SL2Z ⧸ H₂, ∑' h₂ : H₂, ∫ v in Fset q ∩
            (moebC (α * mGL (dec2 (r, h₂))) '' fdOpen),
          petInt f g v := by
    refine sum_congr rfl fun q _ => ?_
    rw [integral_cut_by_sl_fdOpen hdisj hcov hmoeb_mul hmoeb_im hmoeb_deriv α hα
      (hopen_im _ (hdet_q q)).1 (hopen_im _ (hdet_q q)).2 (hint_F q),
      ← dec2.tsum_eq]
    have hs := (hsumm2 q).of_norm
    rw [hs.tsum_prod' fun r => hs.comp_injective (Prod.mk_right_injective r), tsum_fintype]
  rw [hlhs_exp, hrhs_exp, sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  simp_rw [hcell q r]
  let eInv : H₁ ≃ H₂ := eH.trans (Equiv.inv H₂)
  exact eInv.tsum_eq fun h₂ => ∫ v in Fset q ∩ (moebC (α * mGL (dec2 (r, h₂))) '' fdOpen),
      petInt f g v

private def OddDC (N : ℕ) (χ : DC N) : Prop := χ (-1 : ZMod N) = -1

private noncomputable def oddChars (N : ℕ) [NeZero N] : Finset (DC N) :=
  Finset.univ.filter fun χ => χ (-1 : ZMod N) = -1

private lemma sum_oddChar_apply {N : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN3 : 3 ≤ N) (x : ZMod N)
    (hx : IsUnit x) :
    ∑ χ ∈ oddChars N, χ x = if x = 1 then (((N - 1) / 2 : ℕ) : ℂ)
      else if x = -1 then -(((N - 1) / 2 : ℕ) : ℂ)
      else 0 := by
  have : Fact (Nat.Prime N) := ⟨hNp⟩
  have hneg1_ne1 : (-1 : ZMod N) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod N) = 0 := by
      have : (1 : ZMod N) + 1 = 0 := by linear_combination -h
      simpa [one_add_one_eq_two] using this
    have hdvd : N ∣ 2 := (natCast_eq_zero_iff 2 N).mp h2
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hpm : ∀ χ : DC N,
      χ (-1 : ZMod N) = 1 ∨ χ (-1 : ZMod N) = -1 := by
    intro χ
    refine sq_eq_one_iff.mp ?_
    rw [← map_pow, neg_one_sq, map_one]
  have hproj : ∀ χ : DC N, (if χ (-1 : ZMod N) = -1 then χ x else 0) =
        ((1 - χ (-1 : ZMod N)) / 2) * χ x := by
    intro χ
    rcases hpm χ with h1 | hm1
    · have hne : (1 : ℂ) ≠ -1 := by norm_num
      simp [h1, hne]
    · simp [hm1]
  have hsum : ∑ χ ∈ oddChars N, χ x = ((∑ χ : DC N, χ x) -
        (∑ χ : DC N, χ (-x))) / 2 := by
    rw [oddChars, sum_filter]
    have h1 : ∑ χ : DC N, (if χ (-1 : ZMod N) = -1 then χ x else 0) =
        ∑ χ : DC N, (((1 - χ (-1 : ZMod N)) / 2) * χ x) :=
      sum_congr rfl fun χ _ => hproj χ
    rw [h1]
    have h2 : ∀ χ : DC N,
        ((1 - χ (-1 : ZMod N)) / 2) * χ x = (χ x - χ (-x)) / 2 := by
      intro χ
      have hm : χ (-1 : ZMod N) * χ x = χ (-x) := by rw [← map_mul, neg_one_mul]
      linear_combination -(1 / 2 : ℂ) * hm
    simp_rw [h2, ← sum_div, sum_sub_distrib]
  rw [hsum]
  obtain ⟨ux, rfl⟩ := hx
  have horth : ∀ u : (ZMod N)ˣ, ∑ χ : DC N, χ (u : ZMod N) =
        if (u : ZMod N) = 1 then ((N - 1 : ℕ) : ℂ) else 0 := by
    intro u
    have htot : Nat.totient N = N - 1 := Nat.totient_prime hNp
    by_cases hu : u = 1
    · subst hu
      simp only [Units.val_one, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, ↓reduceIte]
      have hc : Fintype.card (DC N) = N - 1 := by
        rw [← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, htot]
      exact_mod_cast hc
    · have huval : (u : ZMod N) ≠ 1 := fun hv => hu (Units.ext hv)
      rw [if_neg huval]; exact DirichletCharacter.sum_characters_eq_zero (R := ℂ) huval
  have h1 := horth ux
  have h2 := horth (-ux)
  have hneg_val : ((-ux : (ZMod N)ˣ) : ZMod N) = -(ux : ZMod N) := Units.val_neg ux
  rw [hneg_val] at h2; rw [h1, h2]
  have heven : 2 * ((N - 1) / 2) = N - 1 := by
    have hodd : N % 2 = 1 := hNp.eq_two_or_odd.resolve_left (by omega)
    omega
  have hcast : ((N - 1 : ℕ) : ℂ) = 2 * (((N - 1) / 2 : ℕ) : ℂ) := by
    have hc : ((2 * ((N - 1) / 2) : ℕ) : ℂ) = ((N - 1 : ℕ) : ℂ) := congr_arg Nat.cast heven
    simpa [Nat.cast_mul] using hc.symm
  by_cases hx1 : (ux : ZMod N) = 1
  · have hnx : -(ux : ZMod N) ≠ 1 := by rw [hx1]; exact hneg1_ne1
    rw [if_pos hx1, if_neg hnx, if_pos hx1, hcast]; ring
  · by_cases hxm1 : (ux : ZMod N) = -1
    · have hnx : -(ux : ZMod N) = 1 := by rw [hxm1, neg_neg]
      rw [if_neg hx1, if_pos hnx, if_neg hx1, if_pos hxm1, hcast]; ring
    · have hnx : -(ux : ZMod N) ≠ 1 := fun h => hxm1 (by linear_combination -h)
      simp [hx1, hxm1, hnx]

private noncomputable def charL0 (N : ℕ) (χ : DC N) : ℂ :=
  -(1 / (N : ℂ)) * ∑ r ∈ Ico 1 N, (r : ℂ) * χ (r : ZMod N)

private lemma avg_oddChar_L0 {N : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN3 : 3 ≤ N)
    (y : ZMod N) (hy : IsUnit y) :
    (2 / ((N - 1 : ℕ) : ℂ)) * ∑ χ ∈ oddChars N, charL0 N χ * star (χ y) =
      1 - (2 : ℂ) * ((y.val : ℂ) / (N : ℂ)) := by
  have : Fact (1 < N) := ⟨hNp.one_lt⟩
  obtain ⟨uy, rfl⟩ := hy
  have hy_pos : 0 < (uy : ZMod N).val :=
    Nat.pos_of_ne_zero fun h0 => Units.ne_zero uy ((ZMod.val_eq_zero _).mp h0)
  have hy_lt : (uy : ZMod N).val < N := val_lt _
  have hy_mem : (uy : ZMod N).val ∈ Ico 1 N := mem_Ico.mpr ⟨hy_pos, hy_lt⟩
  have hny_mem : N - (uy : ZMod N).val ∈ Ico 1 N := mem_Ico.mpr ⟨by omega, by omega⟩
  have hny_ne : N - (uy : ZMod N).val ≠ (uy : ZMod N).val := by
    intro heq
    have : 2 * (uy : ZMod N).val = N := by omega
    have h2 : 2 ∣ N := ⟨(uy : ZMod N).val, this.symm⟩
    rcases (Nat.dvd_prime hNp).mp h2 with h | h <;> omega
  have hstar : ∀ χ : DC N, star (χ (uy : ZMod N)) = χ ((uy⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    intro χ
    have h1 : χ (uy : ZMod N) * χ ((uy⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hnorm : ‖χ (uy : ZMod N)‖ = 1 := by
      have hpow : χ (uy : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_pos.ne'
    have hsc : χ (uy : ZMod N) * star (χ (uy : ZMod N)) = 1 := by
      rw [star_def, mul_conj, normSq_eq_norm_sq, hnorm, one_pow, ofReal_one]
    exact mul_left_cancel₀ (fun h0 => by rw [h0, norm_zero] at hnorm; norm_num at hnorm)
      (hsc.trans h1.symm)
  have hexpand : ∑ χ ∈ oddChars N, charL0 N χ * star (χ (uy : ZMod N)) = -(1 / (N : ℂ)) *
        ∑ r ∈ Ico 1 N, (r : ℂ) *
          ∑ χ ∈ oddChars N, χ ((r : ZMod N) * ((uy⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
    simp only [charL0, sum_mul, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    refine sum_congr rfl fun χ _ => ?_
    rw [hstar χ, mul_assoc, mul_assoc (r : ℂ), ← map_mul]
  rw [hexpand]
  have hterm : ∀ r ∈ Ico 1 N, ∑ χ ∈ oddChars N, χ ((r : ZMod N) * ((uy⁻¹ : (ZMod N)ˣ) : ZMod N)) =
        if r = (uy : ZMod N).val then (((N - 1) / 2 : ℕ) : ℂ)
        else if r = N - (uy : ZMod N).val then -(((N - 1) / 2 : ℕ) : ℂ)
        else 0 := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Ico.mp hr).1
    have hrN : r < N := (mem_Ico.mp hr).2
    have hr_ne : (r : ZMod N) ≠ 0 := fun h0 =>
      Nat.not_dvd_of_pos_of_lt hr1 hrN ((natCast_eq_zero_iff r N).mp h0)
    have : Fact (Nat.Prime N) := ⟨hNp⟩
    have hru : IsUnit ((r : ZMod N) * ((uy⁻¹ : (ZMod N)ˣ) : ZMod N)) :=
      (isUnit_iff_ne_zero.mpr hr_ne).mul (Units.isUnit uy⁻¹)
    rw [sum_oddChar_apply hNp hN3 _ hru]
    have hc1 : (r : ZMod N) * ((uy⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 ↔ r = (uy : ZMod N).val := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hm := congr_arg (· * (uy : ZMod N)) h
        simp only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
          one_mul] at hm
        have := congr_arg ZMod.val hm
        rwa [val_natCast_of_lt hrN] at this
      · rw [h, natCast_zmod_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hc2 : (r : ZMod N) * ((uy⁻¹ : (ZMod N)ˣ) : ZMod N) = -1 ↔
        r = N - (uy : ZMod N).val := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hm := congr_arg (· * (uy : ZMod N)) h
        simp only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
          neg_one_mul] at hm
        have hsum0 : ((r + (uy : ZMod N).val : ℕ) : ZMod N) = 0 := by
          push_cast; rw [hm, natCast_zmod_val]; ring
        obtain ⟨k, hk⟩ := (natCast_eq_zero_iff _ N).mp hsum0
        have hk1 : k = 1 := by
          have : 0 < r + (uy : ZMod N).val := by omega
          have : r + (uy : ZMod N).val < 2 * N := by omega
          nlinarith
        rw [hk1, mul_one] at hk; omega
      · have hcast : (r : ZMod N) = -(uy : ZMod N) := by
          have hadd : ((r + (uy : ZMod N).val : ℕ) : ZMod N) = 0 := by
            have : r + (uy : ZMod N).val = N := by omega
            rw [this, natCast_self]
          push_cast at hadd; rw [natCast_zmod_val] at hadd
          linear_combination hadd
        rw [hcast, neg_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    by_cases h1' : r = (uy : ZMod N).val
    · rw [if_pos (hc1.mpr h1'), if_pos h1']
    · have hn1 : (r : ZMod N) * ((uy⁻¹ : (ZMod N)ˣ) : ZMod N) ≠ 1 := mt hc1.mp h1'
      by_cases h2' : r = N - (uy : ZMod N).val
      · rw [if_neg hn1, if_pos (hc2.mpr h2'), if_neg h1', if_pos h2']
      · rw [if_neg hn1, if_neg (mt hc2.mp h2'), if_neg h1', if_neg h2']
  have hsum_r : ∑ r ∈ Ico 1 N, (r : ℂ) *
      ∑ χ ∈ oddChars N, χ ((r : ZMod N) * ((uy⁻¹ : (ZMod N)ˣ) : ZMod N)) =
      (((uy : ZMod N).val : ℂ) - ((N - (uy : ZMod N).val : ℕ) : ℂ)) *
        (((N - 1) / 2 : ℕ) : ℂ) := by
    have hcongr : ∑ r ∈ Ico 1 N, (r : ℂ) *
        ∑ χ ∈ oddChars N, χ ((r : ZMod N) * ((uy⁻¹ : (ZMod N)ˣ) : ZMod N)) =
        ∑ r ∈ Ico 1 N, ((if r = (uy : ZMod N).val then (r : ℂ) * (((N - 1) / 2 : ℕ) : ℂ) else 0) +
           (if r = N - (uy : ZMod N).val then -(r : ℂ) * (((N - 1) / 2 : ℕ) : ℂ) else 0)) := by
      refine sum_congr rfl fun r hr => ?_
      rw [hterm r hr]
      by_cases h1 : r = (uy : ZMod N).val
      · simp [h1, hny_ne.symm]
      · by_cases h2 : r = N - (uy : ZMod N).val
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; ring
        · simp [h1, h2]
    rw [hcongr, sum_add_distrib]; simp only [Finset.sum_ite_eq', hy_mem, hny_mem, ↓reduceIte]
    ring
  rw [hsum_r]
  have heven : 2 * ((N - 1) / 2) = N - 1 := by
    have hodd : N % 2 = 1 := hNp.eq_two_or_odd.resolve_left (by omega)
    omega
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne_zero
  have hN1ne : ((N - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((N - (uy : ZMod N).val : ℕ) : ℂ) = (N : ℂ) - ((uy : ZMod N).val : ℂ) :=
    Nat.cast_sub hy_lt.le
  have hhalf : (2 / ((N - 1 : ℕ) : ℂ)) * (((N - 1) / 2 : ℕ) : ℂ) = 1 := by
    have hc : ((N - 1 : ℕ) : ℂ) = 2 * (((N - 1) / 2 : ℕ) : ℂ) := by
      have h0 : ((2 * ((N - 1) / 2) : ℕ) : ℂ) = ((N - 1 : ℕ) : ℂ) := congr_arg Nat.cast heven
      simpa [Nat.cast_mul] using h0.symm
    field_simp; linear_combination -hc
  rw [hsub]
  calc (2 / ((N - 1 : ℕ) : ℂ)) * (-(1 / (N : ℂ)) *
          ((((uy : ZMod N).val : ℂ) - ((N : ℂ) - ((uy : ZMod N).val : ℂ))) *
            (((N - 1) / 2 : ℕ) : ℂ)))
      = ((2 / ((N - 1 : ℕ) : ℂ)) * (((N - 1) / 2 : ℕ) : ℂ)) *
          ((-(1 : ℂ) / (N : ℂ)) * (2 * ((uy : ZMod N).val : ℂ) - (N : ℂ))) := by ring
    _ = 1 - (2 : ℂ) * (((uy : ZMod N).val : ℂ) / (N : ℂ)) := by
        rw [hhalf, one_mul]; field_simp; ring

private lemma sum_odd_L0_pos {N : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN5 : 5 ≤ N) :
    0 < ∑ χ ∈ oddChars N, ‖charL0 N χ‖ ^ 2 := by
  have : Fact (1 < N) := ⟨hNp.one_lt⟩
  have havg := avg_oddChar_L0 hNp (by omega) 1 isUnit_one
  have hval1 : (1 : ZMod N).val = 1 := ZMod.val_one N
  rw [hval1] at havg
  have hrhs_ne : (1 : ℂ) - (2 : ℂ) * (1 / (N : ℂ)) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, div_natCast_re, zero_re] at hre
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNp.pos
    have : (N : ℝ) = 2 := by field_simp at hre; linarith
    have : N = 2 := by exact_mod_cast this
    omega
  have hex : ∃ χ ∈ oddChars N, charL0 N χ ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_and, Classical.not_not] at hall
    have h0 : ∑ χ ∈ oddChars N, charL0 N χ * star (χ 1) = 0 :=
      sum_eq_zero fun χ hχ => by rw [hall χ hχ, zero_mul]
    rw [h0, mul_zero] at havg; exact hrhs_ne (by simpa using havg.symm)
  obtain ⟨χ₀, hχ₀, hne⟩ := hex
  exact Finset.sum_pos' (fun χ _ => sq_nonneg ‖charL0 N χ‖)
    ⟨χ₀, hχ₀, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩

private noncomputable def sigmaChar (N : ℕ) (χ : DC N) (n : ℕ) : ℂ :=
  ∑ d ∈ divisors n, χ (d : ZMod N)

private noncomputable def prodCoeff (N : ℕ) (χ : DC N) (n : ℕ) : ℂ :=
  if n = 0 then (charL0 N χ * charL0 N (star χ)) / 4
  else (charL0 N χ * sigmaChar N (star χ) n + charL0 N (star χ) * sigmaChar N χ n) / 2 +
    ∑ j ∈ Ico 1 n, sigmaChar N χ j * sigmaChar N (star χ) (n - j)

private noncomputable def avgPC (N : ℕ) [NeZero N] (q n : ℕ) : ℂ := (2 / ((N - 1 : ℕ) : ℂ)) *
    ∑ χ ∈ oddChars N, (((χ (q : ZMod N)).re : ℝ) : ℂ) * prodCoeff N χ n

private noncomputable def rowComb (i : ℕ) (a : ℕ → ℂ) : ℂ :=
  a (2 ^ (i + 2)) - a 1 + ((2 ^ (i + 2) - 1 : ℕ) : ℂ) * (a 1 - a 2)

private lemma sigma1_two_pow (k : ℕ) :
    ∑ d ∈ divisors (2 ^ k), (d : ℂ) = 2 ^ (k + 1) - 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  induction k with
  | zero => simp; norm_num
  | succ m ih =>
    rw [sum_range_succ, ih]; simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, Nat.cast_ofNat]
    ring

private lemma rowComb_sigma1 (i : ℕ) :
    rowComb i (fun n => ∑ d ∈ divisors n, (d : ℂ)) = 0 := by
  dsimp only [rowComb]
  have h0 := sigma1_two_pow 0; have h1 := sigma1_two_pow 1; have hi := sigma1_two_pow (i + 2)
  simp only [pow_zero, pow_one, Nat.cast_sub (Nat.one_le_two_pow (n := i + 2)),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0 h1 ⊢
  rw [hi, h1, h0]; ring

private lemma zmod_nat_ne {N a : ℕ} (ha : 0 < a) (hlt : a < N) : (a : ZMod N) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt ha hlt ((natCast_eq_zero_iff a N).mp h)

private lemma avgPC_eq {N q n : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN5 : 5 ≤ N)
    (hn : 1 ≤ n) (hq1 : 1 ≤ q) (hb : 2 * n * q < N) :
    avgPC N q n =
      (∑ d ∈ divisors n,
        (1 - ((d * q : ℕ) : ℂ) / N - (((d : ZMod N) * (q : ZMod N)⁻¹).val : ℂ) / N)) +
      ∑ j ∈ Ico 1 n, ∑ d₁ ∈ divisors j, ∑ d₂ ∈ divisors (n - j),
        ((if d₁ * q = d₂ then (1 / 2 : ℂ) else 0) +
         (if d₁ = d₂ * q then (1 / 2 : ℂ) else 0)) := by
  have : Fact (Nat.Prime N) := ⟨hNp⟩
  have hq_ne : (q : ZMod N) ≠ 0 := zmod_nat_ne hq1 (by nlinarith)
  have hre : ∀ χ : DC N, ((χ q).re : ℂ) = (χ q + star (χ q)) / 2 := fun χ => by
    rw [star_def, add_conj]; push_cast; ring
  have hinv : ∀ (χ : DC N) {z : ZMod N}, z ≠ 0 → star (χ z) = χ z⁻¹ := fun χ {z} hz => by
    let u : (ZMod N)ˣ := Units.mk0 z hz
    have hp : χ z ^ Fintype.card (ZMod N)ˣ = 1 := by
      change χ u ^ _ = 1; rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one]; simp
    have hn1 := norm_eq_one_of_pow_eq_one hp Fintype.card_pos.ne'
    have h2 : χ z * star (χ z) = χ z * χ z⁻¹ := by
      rw [star_def, mul_conj, normSq_eq_norm_sq, hn1, ← map_mul, mul_inv_cancel₀ hz]; simp
    exact mul_left_cancel₀ (fun h0 => by simp [h0] at hn1) h2
  have hsm : ∀ {χ : DC N}, χ ∈ oddChars N → star χ ∈ oddChars N := fun {χ} hχ => by
    simp only [oddChars, mem_filter, mem_univ, true_and] at hχ ⊢
    change star (χ (-1)) = -1; simp [hχ]
  unfold avgPC; simp only [prodCoeff, if_neg (by omega : n ≠ 0), mul_add]
  rw [sum_add_distrib, mul_add]; congr 1
  · have hsym : ∑ χ ∈ oddChars N, ((χ q).re : ℂ) *
        ((charL0 N χ * sigmaChar N (star χ) n + charL0 N (star χ) * sigmaChar N χ n) / 2) =
        ∑ χ ∈ oddChars N, ((χ q).re : ℂ) * (charL0 N χ * sigmaChar N (star χ) n) := by
      have hbij : ∑ χ ∈ oddChars N, ((χ q).re : ℂ) * (charL0 N (star χ) * sigmaChar N χ n) =
          ∑ χ ∈ oddChars N, ((χ q).re : ℂ) * (charL0 N χ * sigmaChar N (star χ) n) :=
        sum_bij (fun χ _ => star χ) (fun _ => hsm) (fun _ _ _ _ h => star_injective h)
          (fun χ hχ => ⟨star χ, hsm hχ, star_star χ⟩)
          (fun χ _ => by rw [star_star, show ((star χ : DC N) q).re = (χ q).re from conj_re _])
      simp_rw [mul_div_assoc', ← sum_div, mul_add, sum_add_distrib, hbij]; ring
    rw [hsym]; simp only [sigmaChar, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    have hd_le := Nat.le_of_dvd hn (dvd_of_mem_divisors hd)
    have hd_ne : (d : ZMod N) ≠ 0 := zmod_nat_ne (pos_of_mem_divisors hd) (by nlinarith)
    have hsp : (2 / ((N - 1 : ℕ) : ℂ)) * ∑ χ ∈ oddChars N,
        ((χ q).re : ℂ) * (charL0 N χ * (star χ : DC N) d) =
        (1 / 2) * ((2 / ((N - 1 : ℕ) : ℂ)) *
          ∑ χ ∈ oddChars N, charL0 N χ * star (χ ((d : ZMod N) * (q : ZMod N)⁻¹))) +
        (1 / 2) * ((2 / ((N - 1 : ℕ) : ℂ)) *
          ∑ χ ∈ oddChars N, charL0 N χ * star (χ ((d : ZMod N) * (q : ZMod N)))) := by
      simp only [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun χ _ => ?_
      have hsd : (star χ : DC N) d = star (χ d) := rfl
      rw [hsd, map_mul, map_mul, star_mul, star_mul, hinv χ (inv_ne_zero hq_ne), inv_inv, hre χ]
      ring
    rw [← mul_sum, hsp, avg_oddChar_L0 hNp (by omega) _
        (isUnit_iff_ne_zero.mpr (mul_ne_zero hd_ne (inv_ne_zero hq_ne))),
      avg_oddChar_L0 hNp (by omega) _ (isUnit_iff_ne_zero.mpr (mul_ne_zero hd_ne hq_ne)),
      ← Nat.cast_mul, val_natCast_of_lt (by nlinarith)]; ring
  · have hev : ∀ {A B : ℕ}, 0 < A → 0 < B → A + B < N →
        (2 / ((N - 1 : ℕ) : ℂ)) * ((1 / 2) * ∑ χ ∈ oddChars N, χ ((A : ZMod N) * (B : ZMod N)⁻¹)) =
          if A = B then (1 / 2 : ℂ) else 0 := fun {A B} hA hB hAB => by
      have hAz : (A : ZMod N) ≠ 0 := zmod_nat_ne hA (by omega)
      have hBz : (B : ZMod N) ≠ 0 := zmod_nat_ne hB (by omega)
      rw [sum_oddChar_apply hNp (by omega) _
        (isUnit_iff_ne_zero.mpr (mul_ne_zero hAz (inv_ne_zero hBz)))]
      by_cases h : A = B
      · rw [if_pos (by rw [h, mul_inv_cancel₀ hBz]), if_pos h]
        have he : 2 * ((N - 1) / 2) = N - 1 := by
          have := hNp.eq_two_or_odd.resolve_left (by omega); omega
        have hc : ((N - 1 : ℕ) : ℂ) = 2 * (((N - 1) / 2 : ℕ) : ℂ) := by exact_mod_cast he.symm
        have : ((N - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp; linear_combination -hc
      · have h1 : (A : ZMod N) * (B : ZMod N)⁻¹ ≠ 1 := fun e => h (by
          have hm := congr_arg (· * (B : ZMod N)) e
          simp only [mul_assoc, inv_mul_cancel₀ hBz, mul_one, one_mul] at hm
          have hv := congr_arg ZMod.val hm
          rwa [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at hv)
        have h2 : (A : ZMod N) * (B : ZMod N)⁻¹ ≠ -1 := fun e =>
          zmod_nat_ne (N := N) (by omega) hAB (by
            have hm := congr_arg (· * (B : ZMod N)) e
            simp only [mul_assoc, inv_mul_cancel₀ hBz, mul_one, neg_one_mul] at hm
            push_cast; linear_combination hm)
        simp [h, h1, h2]
    have hsw : (2 / ((N - 1 : ℕ) : ℂ)) * ∑ χ ∈ oddChars N, ((χ q).re : ℂ) *
          ∑ j ∈ Ico 1 n, sigmaChar N χ j * sigmaChar N (star χ) (n - j) =
        ∑ j ∈ Ico 1 n, ∑ d₁ ∈ divisors j, ∑ d₂ ∈ divisors (n - j),
          (2 / ((N - 1 : ℕ) : ℂ)) * ∑ χ ∈ oddChars N,
            ((χ q).re : ℂ) * (χ d₁ * (star χ : DC N) d₂) := by
      simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
      simp_rw [sigmaChar, sum_mul, mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [hsw]; refine sum_congr rfl fun j hj => sum_congr rfl fun d₁ hd₁ =>
      sum_congr rfl fun d₂ hd₂ => ?_
    obtain ⟨hj1, hjn⟩ := mem_Ico.mp hj
    have hd1p := pos_of_mem_divisors hd₁; have hd1l := Nat.le_of_dvd hj1 (dvd_of_mem_divisors hd₁)
    have hd2p := pos_of_mem_divisors hd₂
    have hd2l := Nat.le_of_dvd (by omega) (dvd_of_mem_divisors hd₂)
    have hd2n : d₂ < n := by omega
    have hd2z : (d₂ : ZMod N) ≠ 0 := zmod_nat_ne hd2p (by nlinarith)
    rw [show ∑ χ ∈ oddChars N, ((χ q).re : ℂ) * (χ d₁ * (star χ : DC N) d₂) =
        (1 / 2) * ∑ χ ∈ oddChars N, χ (((d₁ * q : ℕ) : ZMod N) * (d₂ : ZMod N)⁻¹) +
        (1 / 2) * ∑ χ ∈ oddChars N, χ ((d₁ : ZMod N) * ((d₂ * q : ℕ) : ZMod N)⁻¹) by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun χ _ => ?_
      change _ * (_ * star (χ d₂)) = _; push_cast
      rw [hinv χ hd2z, hre χ, hinv χ hq_ne, mul_inv]; simp only [map_mul]; ring,
      mul_add, hev (mul_pos hd1p hq1) hd2p (by nlinarith),
      hev hd1p (mul_pos hd2p hq1) (by nlinarith)]

private lemma rowComb_avgPC_one {N i : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN5 : 5 ≤ N)
    (hbound : 2 * 2 ^ (i + 2) < N) :
    rowComb i (avgPC N 1) = 0 := by
  have hpow : ∀ k, 2 * 2 ^ k < N →
      avgPC N 1 (2 ^ k) = (1 - (2 : ℂ) / N) * ∑ d ∈ divisors (2 ^ k), (d : ℂ) := fun k hk => by
    have : Fact (Nat.Prime N) := ⟨hNp⟩
    rw [avgPC_eq hNp hN5 Nat.one_le_two_pow le_rfl (by simpa using hk)]
    have hp1 : ∑ d ∈ divisors (2 ^ k),
        (1 - ((d * 1 : ℕ) : ℂ) / N - (((d : ZMod N) * ((1 : ℕ) : ZMod N)⁻¹).val : ℂ) / N) =
        (k + 1 : ℂ) - (2 / (N : ℂ)) * ∑ d ∈ divisors (2 ^ k), (d : ℂ) := by
      rw [sum_congr rfl fun d hd => show (1 : ℂ) - ((d * 1 : ℕ) : ℂ) / N -
          (((d : ZMod N) * ((1 : ℕ) : ZMod N)⁻¹).val : ℂ) / N = 1 - (2 / (N : ℂ)) * d by
        have := Nat.le_of_dvd Nat.one_le_two_pow (dvd_of_mem_divisors hd)
        simp only [Nat.cast_one, inv_one, mul_one]; rw [val_natCast_of_lt (by omega)]; ring,
        sum_sub_distrib, ← mul_sum]; simp [Nat.divisors_prime_pow Nat.prime_two]
    have hp2 : ∑ j ∈ Ico 1 (2 ^ k), ∑ d₁ ∈ divisors j, ∑ d₂ ∈ divisors (2 ^ k - j),
        ((if d₁ * 1 = d₂ then (1 / 2 : ℂ) else 0) + (if d₁ = d₂ * 1 then (1 / 2 : ℂ) else 0)) =
        (∑ d ∈ divisors (2 ^ k), (d : ℂ)) - (k + 1 : ℂ) := by
      have hs : ∀ j ∈ Ico 1 (2 ^ k), ∑ d₁ ∈ divisors j, ∑ d₂ ∈ divisors (2 ^ k - j),
          ((if d₁ * 1 = d₂ then (1 / 2 : ℂ) else 0) + (if d₁ = d₂ * 1 then (1 / 2 : ℂ) else 0)) =
          ∑ d ∈ divisors (2 ^ k), if d ∣ j then (1 : ℂ) else 0 := fun j hj => by
        obtain ⟨hj1, hjk⟩ := mem_Ico.mp hj
        have hi2 : ∀ a b : ℕ, (if a * 1 = b then (1 / 2 : ℂ) else 0) +
            (if a = b * 1 then (1 / 2 : ℂ) else 0) = if b = a then 1 else 0 := fun a b => by
          by_cases h : b = a
          · subst h; simp; norm_num
          · simp [mul_one, h, Ne.symm h]
        simp_rw [hi2, Finset.sum_ite_eq', ← sum_filter]
        congr 1; ext d; simp only [mem_filter, mem_divisors]
        exact ⟨fun ⟨⟨h1, _⟩, h2, _⟩ => ⟨⟨by simpa [Nat.add_sub_of_le hjk.le] using dvd_add h1 h2,
            by positivity⟩, h1⟩,
          fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨h2, by omega⟩, Nat.dvd_sub h1 h2, by omega⟩⟩
      have hcm : ∀ d ∈ divisors (2 ^ k), (∑ j ∈ Ico 1 (2 ^ k), if d ∣ j then (1 : ℂ) else 0) =
          ((2 ^ k / d : ℕ) : ℂ) - 1 := fun d hd => by
        obtain ⟨m, hm⟩ := dvd_of_mem_divisors hd; have hdp := pos_of_mem_divisors hd
        have hmp : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm
        rw [← sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          show ((Ico 1 (2 ^ k)).filter (d ∣ ·)).card = (Ico 1 m).card from
            Finset.card_bij (fun j _ => j / d)
              (fun j hj => by
                obtain ⟨hI, r, rfl⟩ := mem_filter.mp hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hI
                rw [mul_div_cancel_left r hdp, mem_Ico]
                exact ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h1,
                  (mul_lt_mul_iff_right₀ hdp).mp (hm ▸ h2)⟩)
              (fun _ h1 _ h2 e => by
                obtain ⟨_, r₁, rfl⟩ := mem_filter.mp h1; obtain ⟨_, r₂, rfl⟩ := mem_filter.mp h2
                rw [mul_div_cancel_left _ hdp, mul_div_cancel_left _ hdp] at e; rw [e])
              (fun t ht => ⟨d * t, mem_filter.mpr ⟨mem_Ico.mpr
                ⟨(mem_Ico.mp ht).1.trans (Nat.le_mul_of_pos_left t hdp),
                  hm ▸ (mul_lt_mul_iff_right₀ hdp).mpr (mem_Ico.mp ht).2⟩, dvd_mul_right d t⟩,
                mul_div_cancel_left t hdp⟩),
          Nat.card_Ico, hm, mul_div_cancel_left m hdp, Nat.cast_sub hmp, Nat.cast_one]
      rw [sum_congr rfl hs, sum_comm, sum_congr rfl hcm, sum_sub_distrib,
        show ∑ d ∈ divisors (2 ^ k), ((2 ^ k / d : ℕ) : ℂ) = ∑ d ∈ divisors (2 ^ k), (d : ℂ) by
          rw [← Nat.sum_divisorsAntidiagonal' (f := fun x _ => (x : ℂ)),
            Nat.sum_divisorsAntidiagonal (f := fun x _ => (x : ℂ))]]
      simp [Nat.divisors_prime_pow Nat.prime_two]
    rw [hp1, hp2]; ring
  have : 2 ≤ 2 ^ (i + 2) := le_self_pow₀ (by norm_num) (by omega)
  have h0 := hpow 0 (by omega); have h1 := hpow 1 (by omega)
  simp only [pow_zero, pow_one] at h0 h1
  have hs := rowComb_sigma1 i; dsimp only [rowComb] at hs
  unfold rowComb; rw [hpow (i + 2) hbound, h1, h0]
  linear_combination (1 - (2 : ℂ) / N) * hs

private lemma zmod_inv_mod2 {N q s : ℕ} (hNp : Nat.Prime N) (hN5 : 5 ≤ N) (hq : 3 ≤ q)
    (hqodd : q % 2 = 1) (hNq : N % q = 2) (hlt : 2 ^ s < 2 * q) (hN : 2 ^ s < N) :
    (((2 ^ s : ℕ) : ZMod N) * (q : ZMod N)⁻¹).val / (N : ℂ) =
      if s = 0 then ((q - 1 : ℕ) : ℂ) / ((2 * q : ℕ) : ℂ) + 1 / ((q : ℂ) * N)
      else 1 - ((2 ^ (s - 1) : ℕ) : ℂ) / q + ((2 ^ s : ℕ) : ℂ) / ((q : ℂ) * N) := by
  have : Fact (Nat.Prime N) := ⟨hNp⟩
  have hql : q < N := by
    by_contra h; rcases eq_or_lt_of_le (show N ≤ q by omega) with rfl | hl
    · simp at hNq
    · rw [Nat.mod_eq_of_lt hl] at hNq; omega
  let r : ℕ := if s = 0 then (q + 1) / 2 else 2 ^ (s - 1)
  have h2r : 2 * r = if s = 0 then q + 1 else 2 ^ s := by
    rcases s with _ | m; · simp [r]; omega
    · simp [r, pow_succ']
  have hr1 : 1 ≤ r := by rcases s with _ | m <;> simp [r, Nat.one_le_two_pow]; omega
  have hrq : r < q := by split_ifs at h2r <;> omega
  have hdN : 2 ^ s < r * N := by
    rcases s with _ | m; · simp only [pow_zero]; nlinarith
    · have : 2 ^ (m + 1) = 2 * r := (if_neg m.succ_ne_zero ▸ h2r).symm; nlinarith
  have hmod : r * N % q = 2 ^ s % q := by
    rw [Nat.mul_mod, hNq, mul_comm, show 2 * (r % q) % q = 2 * r % q by
      rw [Nat.mul_mod 2 r q, Nat.mod_eq_of_lt (by omega : 2 < q)], h2r]
    rcases s with _ | m <;> simp [Nat.add_mod_left]
  obtain ⟨t, ht⟩ := Nat.dvd_iff_mod_eq_zero.mpr (Nat.sub_mod_eq_zero_of_mod_eq hmod)
  have htp : 0 < t := Nat.pos_of_ne_zero fun h => by simp [h] at ht; omega
  have htN : t < N := (mul_lt_mul_iff_right₀ (show 0 < q by omega)).mp
    (ht.symm.trans_lt ((Nat.sub_lt (by nlinarith) Nat.one_le_two_pow).trans
      ((mul_lt_mul_iff_left₀ hNp.pos).mpr hrq)))
  have hqz : (q : ZMod N) ≠ 0 := zmod_nat_ne (by omega) hql
  have hv : (((2 ^ s : ℕ) : ZMod N) * (q : ZMod N)⁻¹).val = N - t := by
    rw [show ((2 ^ s : ℕ) : ZMod N) * (q : ZMod N)⁻¹ = ((N - t : ℕ) : ZMod N) by
      rw [← div_eq_mul_inv, div_eq_iff hqz, Nat.cast_sub htN.le]
      have h0 : ((q * t : ℕ) : ZMod N) = ((r * N - 2 ^ s : ℕ) : ZMod N) := by rw [ht]
      rw [Nat.cast_sub hdN.le] at h0; push_cast at h0 ⊢
      rw [natCast_self, mul_zero, zero_sub] at h0
      rw [natCast_self, zero_sub, neg_mul, mul_comm (t : ZMod N), h0, neg_neg],
      val_natCast_of_lt (by omega)]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne_zero
  have htC : (t : ℂ) = ((r : ℂ) * N - ((2 ^ s : ℕ) : ℂ)) / q := (eq_div_iff hqC).mpr (by
    have hc : ((r * N - 2 ^ s : ℕ) : ℂ) = ((q * t : ℕ) : ℂ) := by rw [ht]
    rw [Nat.cast_sub hdN.le] at hc; push_cast at hc ⊢; linear_combination -hc)
  rw [hv, Nat.cast_sub htN.le, htC]
  have h2rC : 2 * (r : ℂ) = ((if s = 0 then q + 1 else 2 ^ s : ℕ) : ℂ) := by exact_mod_cast h2r
  rcases s with _ | m
  · simp only [↓reduceIte, pow_zero, Nat.cast_one, Nat.cast_sub (show 1 ≤ q by omega),
      Nat.cast_add] at h2rC ⊢
    push_cast; field_simp; linear_combination -(N : ℂ) * h2rC
  · simp only [r, if_neg m.succ_ne_zero, Nat.add_sub_cancel]; push_cast; field_simp; ring

private lemma rowComb_avgPC_tri {N i q : ℕ} [NeZero N] (hNp : Nat.Prime N)
    (hN5 : 5 ≤ N) (hq : 5 ≤ q) (hqodd : q % 2 = 1) (hNq : N % q = 2)
    (h2lt : 2 ^ (i + 1) < q) (hbound : 2 * 2 ^ (i + 2) * q < N) :
    rowComb i (avgPC N q) = if q < 2 ^ (i + 2) then 1 else 0 := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne_zero
  have hrec : ∀ n, (∑ s ∈ range (n + 1),
      if s = 0 then 1 / 2 + 1 / (2 * (q : ℂ)) else (2 : ℂ) ^ (s - 1) / q) =
      1 / 2 + ((2 : ℂ) ^ n - 1 / 2) / q := fun n => by
    induction n with
    | zero => simp; field_simp; ring
    | succ m ih =>
      rw [sum_range_succ, ih, if_neg m.succ_ne_zero, Nat.add_sub_cancel]; field_simp; ring
  have hbd : ∀ k ≤ i + 2, ∑ d ∈ divisors (2 ^ k),
      (1 - ((d * q : ℕ) : ℂ) / N - (((d : ZMod N) * (q : ZMod N)⁻¹).val : ℂ) / N) =
      (1 / 2 + ((2 : ℂ) ^ k - 1 / 2) / q) -
        ((q + 1 / (q : ℂ)) / N) * ∑ d ∈ divisors (2 ^ k), (d : ℂ) := fun k hk => by
    have hkle : 2 ^ k ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by norm_num) hk
    have h2q : 2 ^ k < 2 * q := by rw [pow_succ'] at hkle; omega
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have ht : ∀ s ∈ range (k + 1),
        (1 - ((2 ^ s * q : ℕ) : ℂ) / N -
          ((((2 ^ s : ℕ) : ZMod N) * (q : ZMod N)⁻¹).val : ℂ) / N) =
        (if s = 0 then 1 / 2 + 1 / (2 * (q : ℂ)) else (2 : ℂ) ^ (s - 1) / q) -
          ((q + 1 / (q : ℂ)) / N) * ((2 ^ s : ℕ) : ℂ) := fun s hs => by
      have hsl : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by simp at hs; omega)
      rw [zmod_inv_mod2 hNp hN5 (by omega) hqodd hNq (by omega) (by nlinarith)]
      rcases s with _ | m
      · simp only [↓reduceIte, pow_zero, one_mul, Nat.cast_one,
          Nat.cast_sub (show 1 ≤ q by omega)]; push_cast; field_simp; ring
      · simp only [if_neg m.succ_ne_zero, Nat.add_sub_cancel]; push_cast; field_simp; ring
    rw [sum_congr rfl ht, sum_sub_distrib, ← mul_sum, hrec k]
  have hhalf : ∀ n, n < 2 * q →
      ∑ j ∈ Ico 1 n, ∑ d₁ ∈ divisors j, ∑ d₂ ∈ divisors (n - j),
        (if d₁ = d₂ * q then (1 / 2 : ℂ) else 0) = if q < n then 1 / 2 else 0 := fun n hn2 => by
    have hjf : ∀ j ∈ Ico 1 n, ∑ d₁ ∈ divisors j, ∑ d₂ ∈ divisors (n - j),
        (if d₁ = d₂ * q then (1 / 2 : ℂ) else 0) = if j = q then 1 / 2 else 0 := fun j hj => by
      obtain ⟨hj1, hjn⟩ := mem_Ico.mp hj
      by_cases h : j = q
      · rw [h, if_pos rfl, sum_comm, sum_congr rfl fun d₂ hd₂ =>
          show ∑ d₁ ∈ divisors q, (if d₁ = d₂ * q then (1 / 2 : ℂ) else 0) =
            if d₂ = 1 then 1 / 2 else 0 by
          by_cases h1 : d₂ = 1
          · rw [h1]; simp [mem_divisors.mpr ⟨dvd_rfl, show q ≠ 0 by omega⟩]
          · have : 2 ≤ d₂ := by have := pos_of_mem_divisors hd₂; omega
            rw [if_neg h1]; exact sum_eq_zero fun d₁ hd₁ => if_neg (by
              have := Nat.le_of_dvd (by omega) (dvd_of_mem_divisors hd₁); nlinarith)]
        simp [mem_divisors.mpr ⟨one_dvd _, show n - q ≠ 0 by omega⟩]
      · rw [if_neg h]
        refine sum_eq_zero fun d₁ hd₁ => sum_eq_zero fun d₂ _ => if_neg fun e => h ?_
        obtain ⟨m, hm⟩ := (dvd_mul_left q d₂).trans (e ▸ dvd_of_mem_divisors hd₁)
        have : m = 1 := by nlinarith
        simpa [this] using hm
    rw [sum_congr rfl hjf, Finset.sum_ite_eq']; simp [mem_Ico, show 1 ≤ q by omega]
  have hcv : ∀ n, n < 2 * q →
      ∑ j ∈ Ico 1 n, ∑ d₁ ∈ divisors j, ∑ d₂ ∈ divisors (n - j),
        ((if d₁ * q = d₂ then (1 / 2 : ℂ) else 0) + (if d₁ = d₂ * q then (1 / 2 : ℂ) else 0)) =
      if q < n then 1 else 0 := fun n hn2 => by
    simp_rw [sum_add_distrib]
    have hsym : ∑ j ∈ Ico 1 n, ∑ d₁ ∈ divisors j, ∑ d₂ ∈ divisors (n - j),
        (if d₁ * q = d₂ then (1 / 2 : ℂ) else 0) =
        ∑ j ∈ Ico 1 n, ∑ d₁ ∈ divisors j, ∑ d₂ ∈ divisors (n - j),
          (if d₁ = d₂ * q then (1 / 2 : ℂ) else 0) :=
      sum_bij (fun j _ => n - j) (fun j hj => by simp only [mem_Ico] at hj ⊢; omega)
        (fun a ha b hb e => by simp only [mem_Ico] at ha hb; omega)
        (fun j hj => ⟨n - j, by simp only [mem_Ico] at hj ⊢; omega,
          by simp only [mem_Ico] at hj; omega⟩)
        (fun j hj => by
          rw [Nat.sub_sub_self (mem_Ico.mp hj).2.le, sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [eq_comm])
    rw [hsym, hhalf n hn2]; split_ifs <;> norm_num
  have h2q : 2 ^ (i + 2) < 2 * q := by rw [pow_succ']; omega
  have hf : ∀ k ≤ i + 2, avgPC N q (2 ^ k) = (1 / 2 + ((2 : ℂ) ^ k - 1 / 2) / q) -
      ((q + 1 / (q : ℂ)) / N) * (∑ d ∈ divisors (2 ^ k), (d : ℂ)) +
      if q < 2 ^ k then 1 else 0 := fun k hk => by
    have hkl : 2 ^ k ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by norm_num) hk
    rw [avgPC_eq hNp hN5 Nat.one_le_two_pow (by omega) (by nlinarith), hbd k hk, hcv _ (by omega)]
  have hf0 := hf 0 (by omega); have hf1 := hf 1 (by omega)
  rw [if_neg (by omega)] at hf0 hf1; simp only [pow_zero, pow_one, add_zero] at hf0 hf1
  unfold rowComb; rw [hf (i + 2) le_rfl, hf1, hf0]
  have hs := rowComb_sigma1 i; dsimp only [rowComb] at hs
  have hsub : ((2 ^ (i + 2) - 1 : ℕ) : ℂ) = (2 : ℂ) ^ (i + 2) - 1 := by
    simp [Nat.cast_sub (Nat.one_le_two_pow (n := i + 2))]
  rw [hsub] at hs ⊢
  linear_combination -((q + 1 / (q : ℂ)) / N) * hs

private lemma exists_bert_lvl (M N₀ : ℕ) :
    ∃ (q : Fin M → ℕ) (N : ℕ), N₀ ≤ N ∧ 5 ≤ N ∧ Nat.Prime N ∧ N % 3 = 1 ∧ (∀ j : Fin M, 5 ≤ q j ∧
        (q j) % 2 = 1 ∧
        N % (q j) = 2 ∧
        2 ^ (j.1 + 2) < q j ∧
        q j < 2 ^ (j.1 + 3) ∧
        2 * 2 ^ (j.1 + 3) * (q j) < N) := by
  have hq_ex : ∀ j : Fin M, ∃ p : ℕ, Nat.Prime p ∧ 2 ^ (j.1 + 2) < p ∧ p < 2 ^ (j.1 + 3) := by
    intro j
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (j.1 + 2))
      (Nat.ne_of_gt Nat.one_le_two_pow)
    have hne : p ≠ 2 * 2 ^ (j.1 + 2) := by
      intro heq
      have h2dvd : 2 ∣ p := ⟨2 ^ (j.1 + 2), heq⟩
      have hp2 : 2 = p := (hp.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by norm_num)
      have : 4 ≤ 2 ^ (j.1 + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (j.1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h23 : 2 * 2 ^ (j.1 + 2) = 2 ^ (j.1 + 3) := by rw [pow_succ]; ring
    exact ⟨p, hp, h1, by omega⟩
  let q : Fin M → ℕ := fun j => Classical.choose (hq_ex j)
  have hq_spec : ∀ j : Fin M, Nat.Prime (q j) ∧ 2 ^ (j.1 + 2) < q j ∧ q j < 2 ^ (j.1 + 3) :=
    fun j => Classical.choose_spec (hq_ex j)
  have hq5 : ∀ j : Fin M, 5 ≤ q j := fun j => by
    have h4 : 4 ≤ 2 ^ (j.1 + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (j.1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := (hq_spec j).2.1; omega
  have hq_odd : ∀ j : Fin M, (q j) % 2 = 1 := fun j =>
    (hq_spec j).1.eq_two_or_odd.resolve_left (by have := hq5 j; omega)
  let P : ℕ := ∏ j : Fin M, q j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ => (hq_spec j).1.pos
  have h3_cop : Coprime 3 P := Coprime.prod_right fun j _ =>
      (Nat.prime_three.coprime_iff_not_dvd).mpr fun h => by
        have := ((hq_spec j).1.eq_one_or_self_of_dvd 3 h).resolve_left (by norm_num)
        have := hq5 j; omega
  have hr_ex : ∃ r : ℕ, 1 ≤ r ∧ r % 3 = 1 ∧ r % P = 2 % P := by
    have hP3 : P % 3 = 1 ∨ P % 3 = 2 := by
      have : ¬ 3 ∣ P := fun h => by
        have := h3_cop.gcd_eq_one
        have : 3 ∣ Nat.gcd 3 P := Nat.dvd_gcd dvd_rfl h; omega
      omega
    rcases hP3 with h1 | h2
    · refine ⟨2 * P + 2, by omega, by omega, ?_⟩
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    · refine ⟨P + 2, by omega, by omega, ?_⟩
      rw [Nat.add_comm, Nat.add_mod_right]
  obtain ⟨r, hr_pos, hr3, hrP⟩ := hr_ex
  have hmod_ne : 3 * P ≠ 0 := by omega
  have hr_cop : Coprime r (3 * P) := by
    refine Coprime.mul_right ?_ ?_
    · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)).symm
    · refine Coprime.prod_right fun j _ => ?_
      have hqdvd : q j ∣ P := Finset.dvd_prod_of_mem _ (mem_univ j)
      have hrq : r % q j = 2 := by
        have h1 : r % q j = (r % P) % q j := (Nat.mod_mod_of_dvd r hqdvd).symm
        have h2 : (2 % P) % q j = 2 % q j := Nat.mod_mod_of_dvd 2 hqdvd
        rw [h1, hrP, h2, Nat.mod_eq_of_lt (by have := hq5 j; omega)]
      exact ((hq_spec j).1.coprime_iff_not_dvd.mpr (by omega)).symm
  let B : ℕ := max (max N₀ 5) (2 * 2 ^ (M + 3) * 2 ^ (M + 3))
  obtain ⟨N, hNB, hNp, hNmod⟩ := Nat.forall_exists_prime_gt_and_modEq B hmod_ne hr_cop
  have hN3 : N % 3 = 1 := by
    have h1 : N % 3 = r % 3 := Nat.ModEq.of_dvd (dvd_mul_right 3 P) hNmod
    rw [h1, hr3]
  refine ⟨q, N, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNB.le,
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNB.le, hNp, hN3, fun j => ?_⟩
  have hqdvd : q j ∣ 3 * P := (Finset.dvd_prod_of_mem _ (mem_univ j)).trans (dvd_mul_left P 3)
  have hNq : N % q j = 2 := by
    have h1 : N % q j = r % q j := Nat.ModEq.of_dvd hqdvd hNmod
    have hqdP : q j ∣ P := Finset.dvd_prod_of_mem _ (mem_univ j)
    rw [h1, ← Nat.mod_mod_of_dvd r hqdP, hrP, Nat.mod_mod_of_dvd 2 hqdP,
      Nat.mod_eq_of_lt (by have := hq5 j; omega)]
  have hbig : 2 * 2 ^ (j.1 + 3) * q j < N := by
    have h1 : 2 ^ (j.1 + 3) ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : q j < 2 ^ (M + 3) := lt_of_lt_of_le (hq_spec j).2.2 h1
    have h3 : 2 * 2 ^ (j.1 + 3) * q j ≤ 2 * 2 ^ (M + 3) * 2 ^ (M + 3) := by nlinarith
    exact lt_of_le_of_lt h3 (lt_of_le_of_lt (le_max_right _ _) hNB)
  exact ⟨hq5 j, hq_odd j, hNq, (hq_spec j).2.1, (hq_spec j).2.2, hbig⟩

private lemma complex_cot_neg (w : ℂ) : cot (-w) = -cot w := by
  simp [Complex.cot_eq_cos_div_sin, div_neg]

private lemma tendsto_exp_neg_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun y : ℝ => Real.exp (-α * y)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    ((Filter.tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hα)).mpr Filter.tendsto_id)

private noncomputable def symZSum (f : ℤ → ℂ) (K : ℕ) : ℂ :=
  f 0 + ∑ k ∈ range K, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1)))

private def SymZ (f : ℤ → ℂ) (S : ℂ) : Prop := Tendsto (symZSum f) atTop (nhds S)

private lemma symZ_summ {f : ℤ → ℂ} (hf : Summable f) :
    SymZ f (∑' n : ℤ, f n) := by
  have hpos : Summable (fun k : ℕ => f ((k : ℤ) + 1)) := hf.comp_injective fun a b h => by omega
  have hneg : Summable (fun k : ℕ => f (-((k : ℤ) + 1))) :=
    hf.comp_injective fun a b h => by omega
  have hsplit : ∑' n : ℤ, f n =
      f 0 + ∑' k : ℕ, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1))) := by
    rw [tsum_int_eq_zero_add_tsum_pnat hf, hpos.tsum_add hneg]
    have h1 : (∑' n : ℕ+, f (n : ℤ)) = ∑' k : ℕ, f ((k : ℤ) + 1) := by
      simpa [Nat.cast_add] using (tsum_pnat_eq_tsum_succ (f := fun k : ℕ => f (k : ℤ)))
    have h2 : (∑' n : ℕ+, f (-(n : ℤ))) = ∑' k : ℕ, f (-((k : ℤ) + 1)) := by
      simpa [Nat.cast_add] using (tsum_pnat_eq_tsum_succ (f := fun k : ℕ => f (-(k : ℤ))))
    rw [h1, h2, add_assoc]
  rw [SymZ, hsplit]; exact tendsto_const_nhds.add (hpos.add hneg).hasSum.tendsto_sum_nat

private lemma hasSymZSum_add {f g : ℤ → ℂ} {A B : ℂ}
    (hf : SymZ f A) (hg : SymZ g B) :
    SymZ (fun n => f n + g n) (A + B) := by
  refine (hf.add hg).congr fun K => ?_
  simp only [symZSum, sum_add_distrib]; ring

private lemma hasSymZSum_sub {f g : ℤ → ℂ} {A B : ℂ}
    (hf : SymZ f A) (hg : SymZ g B) :
    SymZ (fun n => f n - g n) (A - B) := by
  refine (hf.sub hg).congr fun K => ?_
  change (f 0 + ∑ k ∈ range K, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1)))) -
      (g 0 + ∑ k ∈ range K, (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1)))) =
    (f 0 - g 0) + ∑ k ∈ range K,
      ((f ((k : ℤ) + 1) - g ((k : ℤ) + 1)) + (f (-((k : ℤ) + 1)) - g (-((k : ℤ) + 1))))
  have heq : ∑ k ∈ range K,
      ((f ((k : ℤ) + 1) - g ((k : ℤ) + 1)) + (f (-((k : ℤ) + 1)) - g (-((k : ℤ) + 1)))) =
      (∑ k ∈ range K, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1)))) -
      (∑ k ∈ range K, (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1)))) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [heq]; ring

private lemma hasSymZSum_const_mul {f : ℤ → ℂ} {A : ℂ} (c : ℂ) (hf : SymZ f A) :
    SymZ (fun n => c * f n) (c * A) := by
  refine (hf.const_mul c).congr fun K => ?_
  change c * (f 0 + ∑ k ∈ range K, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1)))) =
    c * f 0 + ∑ k ∈ range K, (c * f ((k : ℤ) + 1) + c * f (-((k : ℤ) + 1)))
  rw [mul_add, mul_sum]
  congr 1; exact sum_congr rfl fun _ _ => by ring

private lemma hasSymZSum_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℤ → ℂ} {A : ι → ℂ}
    (hf : ∀ i ∈ s, SymZ (f i) (A i)) :
    SymZ (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [SymZ]
    refine tendsto_const_nhds.congr fun K => ?_
    simp [symZSum]
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact hasSymZSum_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasSymZSum_inv_add {x : ℂ} (hx : ∀ n : ℤ, x + (n : ℂ) ≠ 0) :
    SymZ (fun n : ℤ => 1 / (x + (n : ℂ))) (↑Real.pi * cot (↑Real.pi * x)) := by
  have hmem : x ∈ (Set.range (Int.cast : ℤ → ℂ))ᶜ := by
    rintro ⟨n, rfl⟩
    exact hx (-n) (by simp)
  have hsum := (summable_cotTerm hmem).hasSum.tendsto_sum_nat
  have hrep := cot_series_rep' hmem
  have hadd := tendsto_const_nhds (x := 1 / x).add hsum
  have hval : 1 / x + ∑' n : ℕ, (1 / (x - ((n : ℂ) + 1)) + 1 / (x + ((n : ℂ) + 1))) =
      ↑Real.pi * cot (↑Real.pi * x) := by
    rw [← hrep]; ring
  rw [hval] at hadd
  refine hadd.congr fun K => ?_
  simp only [symZSum, cotTerm, Int.cast_zero, add_zero, Int.cast_add, Int.cast_natCast,
    Int.cast_one, Int.cast_neg]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [sub_eq_add_neg, add_comm (1 / (x + -((k : ℂ) + 1)))]

private lemma lattice_norm_lower_bound (z : ℍ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x y : ℝ), c * (|x| + |y|) ≤ ‖(x : ℂ) * (z : ℂ) + (y : ℂ)‖ := by
  let c : ℝ := min z.im 1 / (2 * (|(z : ℂ).re| + 1))
  have hc : 0 < c := div_pos (lt_min z.im_pos zero_lt_one) (by positivity)
  refine ⟨c, hc, fun x y => ?_⟩
  have him : |x| * z.im ≤ ‖(x : ℂ) * (z : ℂ) + (y : ℂ)‖ := by
    have h1 : ((x : ℂ) * (z : ℂ) + (y : ℂ)).im = x * z.im := by simp
    have h2 := Complex.abs_im_le_norm ((x : ℂ) * (z : ℂ) + (y : ℂ))
    rwa [h1, abs_mul, abs_of_pos z.im_pos] at h2
  have hre : |y| - |x| * |(z : ℂ).re| ≤ ‖(x : ℂ) * (z : ℂ) + (y : ℂ)‖ := by
    have h1 : ((x : ℂ) * (z : ℂ) + (y : ℂ)).re = x * (z : ℂ).re + y := by simp
    have h2 := Complex.abs_re_le_norm ((x : ℂ) * (z : ℂ) + (y : ℂ))
    rw [h1] at h2
    have h3 : |y| - |x * (z : ℂ).re| ≤ |x * (z : ℂ).re + y| := by
      have := abs_add_le (x * (z : ℂ).re + y) (-(x * (z : ℂ).re))
      simp only [add_neg_cancel_comm, abs_neg] at this; linarith
    rw [abs_mul] at h3; linarith
  by_cases hcase : |y| ≤ (|(z : ℂ).re| + 1) * |x|
  · have hc2 : c ≤ z.im / (2 * (|(z : ℂ).re| + 1)) :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    have hpos : (0 : ℝ) < 2 * (|(z : ℂ).re| + 1) := by positivity
    calc c * (|x| + |y|)
        ≤ (z.im / (2 * (|(z : ℂ).re| + 1))) * (|x| + (|(z : ℂ).re| + 1) * |x|) := by
          gcongr
      _ ≤ (z.im / (2 * (|(z : ℂ).re| + 1))) * (2 * (|(z : ℂ).re| + 1) * |x|) := by
          gcongr; nlinarith [abs_nonneg x, abs_nonneg (z : ℂ).re]
      _ = |x| * z.im := by field_simp
      _ ≤ ‖(x : ℂ) * (z : ℂ) + (y : ℂ)‖ := him
  · have hgt : (|(z : ℂ).re| + 1) * |x| < |y| := lt_of_not_ge hcase
    have hpos : (0 : ℝ) < |(z : ℂ).re| + 1 := by positivity
    have hx_le : |x| ≤ |y| / (|(z : ℂ).re| + 1) := (le_div_iff₀ hpos).mpr (by linarith)
    have hsub_le : |y| / (|(z : ℂ).re| + 1) ≤ ‖(x : ℂ) * (z : ℂ) + (y : ℂ)‖ := by
      have h1 : |x| * |(z : ℂ).re| ≤ (|y| / (|(z : ℂ).re| + 1)) * |(z : ℂ).re| := by gcongr
      have h2 : |y| - (|y| / (|(z : ℂ).re| + 1)) * |(z : ℂ).re| =
          |y| / (|(z : ℂ).re| + 1) := by field_simp; ring
      linarith
    have hc1 : c ≤ 1 / (2 * (|(z : ℂ).re| + 1)) :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have hc2 : c ≤ 1 / 2 := le_trans hc1
      ((one_div_le_one_div (by positivity) (by positivity)).mpr
        (by linarith [abs_nonneg (z : ℂ).re]))
    have hcy : c * |y| ≤ (1 / 2) * ‖(x : ℂ) * (z : ℂ) + (y : ℂ)‖ := by
      calc c * |y|
          ≤ (1 / (2 * (|(z : ℂ).re| + 1))) * |y| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg y)
        _ = (1 / 2) * (|y| / (|(z : ℂ).re| + 1)) := by field_simp
        _ ≤ (1 / 2) * ‖(x : ℂ) * (z : ℂ) + (y : ℂ)‖ := by gcongr
    have hcx : c * |x| ≤ (1 / 2) * ‖(x : ℂ) * (z : ℂ) + (y : ℂ)‖ := by
      have : |x| ≤ ‖(x : ℂ) * (z : ℂ) + (y : ℂ)‖ := le_trans hx_le hsub_le
      calc c * |x| ≤ (1 / 2) * |x| := mul_le_mul_of_nonneg_right hc2 (abs_nonneg x)
        _ ≤ (1 / 2) * ‖(x : ℂ) * (z : ℂ) + (y : ℂ)‖ := by gcongr
    linarith

private lemma summable_int_prod_inv_cube :
    Summable (fun p : ℤ × ℤ => if p = (0, 0) then (0 : ℝ)
      else ((|(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 3)⁻¹) := by
  have hp : Summable (fun k : ℕ => ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
    simpa [Real.rpow_neg] using (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  have hp1 : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
  have hz : Summable (fun m : ℤ => ((1 + |(m : ℝ)|) ^ ((3 : ℝ) / 2))⁻¹) := by
    refine Summable.of_nat_of_neg
      (hp1.congr fun k => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), add_comm])
      (hp1.congr fun k => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), add_comm])
  have hprod : Summable (fun p : ℤ × ℤ => (8 : ℝ) * (((1 + |(p.1 : ℝ)|) ^ ((3 : ℝ) / 2))⁻¹ *
        ((1 + |(p.2 : ℝ)|) ^ ((3 : ℝ) / 2))⁻¹)) :=
    (hz.mul_of_nonneg hz (fun _ => by positivity) (fun _ => by positivity)).mul_left 8
  refine Summable.of_nonneg_of_le
    (fun p => by split_ifs <;> positivity)
    (fun p => ?_) hprod
  by_cases hp0 : p = (0, 0)
  · simp only [if_pos hp0]; positivity
  · rw [if_neg hp0]
    have hge1 : (1 : ℝ) ≤ |(p.1 : ℝ)| + |(p.2 : ℝ)| := by
      have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
        by_contra hall; simp only [not_or, Classical.not_not] at hall
        exact hp0 (Prod.ext hall.1 hall.2)
      have hz1 : (1 : ℤ) ≤ |p.1| + |p.2| := by
        rcases hne with h1 | h2
        · have := abs_pos.mpr h1; have := abs_nonneg p.2; omega
        · have := abs_nonneg p.1; have := abs_pos.mpr h2; omega
      have hcast : (1 : ℝ) ≤ ((|p.1| : ℤ) : ℝ) + ((|p.2| : ℤ) : ℝ) := by exact_mod_cast hz1
      simpa only [Int.cast_abs] using hcast
    have h1 : 1 + |(p.1 : ℝ)| ≤ 2 * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) := by
      linarith [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)]
    have h2 : 1 + |(p.2 : ℝ)| ≤ 2 * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) := by
      linarith [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)]
    have hmul : (1 + |(p.1 : ℝ)|) ^ ((3 : ℝ) / 2) * (1 + |(p.2 : ℝ)|) ^ ((3 : ℝ) / 2) ≤
        8 * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 3 := by
      let S := |(p.1 : ℝ)| + |(p.2 : ℝ)|
      have hS : 0 < S := lt_of_lt_of_le zero_lt_one hge1
      calc (1 + |(p.1 : ℝ)|) ^ ((3 : ℝ) / 2) * (1 + |(p.2 : ℝ)|) ^ ((3 : ℝ) / 2)
          ≤ (2 * S) ^ ((3 : ℝ) / 2) * (2 * S) ^ ((3 : ℝ) / 2) := by
            gcongr
        _ = (2 * S) ^ ((3 : ℝ) / 2 + (3 : ℝ) / 2) := (Real.rpow_add (by positivity) _ _).symm
        _ = (2 * S) ^ (3 : ℕ) := by norm_num
        _ = 8 * S ^ 3 := by ring
    have hposL : 0 < (1 + |(p.1 : ℝ)|) ^ ((3 : ℝ) / 2) * (1 + |(p.2 : ℝ)|) ^ ((3 : ℝ) / 2) := by
      positivity
    have hposS : 0 < (|(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 3 := by positivity
    rw [← mul_inv, show (8 : ℝ) *
        ((1 + |(p.1 : ℝ)|) ^ ((3 : ℝ) / 2) * (1 + |(p.2 : ℝ)|) ^ ((3 : ℝ) / 2))⁻¹ =
        8 / ((1 + |(p.1 : ℝ)|) ^ ((3 : ℝ) / 2) * (1 + |(p.2 : ℝ)|) ^ ((3 : ℝ) / 2)) from
      div_eq_mul_inv _ _, inv_eq_one_div, div_le_div_iff₀ hposS hposL]
    linarith

private noncomputable def g2Term (z : ℍ) (m a : ℤ) : ℂ :=
  if m = 0 ∧ a = 0 then 0 else 1 / ((m : ℂ) * (z : ℂ) + (a : ℂ)) ^ 2

private lemma g2Term_row_summable (z : ℍ) (m : ℤ) :
    Summable (fun a : ℤ => g2Term z m a) := by
  have hp : Summable (fun k : ℕ => ((k : ℝ) ^ (2 : ℕ))⁻¹) := by simp [Real.summable_nat_pow_inv]
  have hz : Summable (fun a : ℤ => if a = 0 then (0 : ℝ) else (|(a : ℝ)| ^ 2)⁻¹) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · refine hp.congr fun k => ?_
      by_cases hk : k = 0 <;> simp [hk]
    · refine hp.congr fun k => ?_
      by_cases hk : k = 0 <;> simp [hk]
  obtain ⟨c, hc, hlb⟩ := lattice_norm_lower_bound z
  refine Summable.of_norm_bounded (g := fun a : ℤ =>
      if a = 0 then ‖g2Term z m 0‖ else (c ^ 2)⁻¹ * (|(a : ℝ)| ^ 2)⁻¹) ?_ fun a => ?_
  · have h1 := hz.mul_left (c ^ 2)⁻¹
    refine (h1.add (hasSum_ite_eq (0 : ℤ) ‖g2Term z m 0‖).summable).congr fun a => ?_
    by_cases ha : a = 0 <;> simp [ha]
  · by_cases ha : a = 0
    · simp [ha]
    · have hna : ¬ (m = 0 ∧ a = 0) := fun h => ha h.2
      simp only [if_neg ha, g2Term, if_neg hna, one_div, norm_inv, norm_pow]
      have ha_pos : 0 < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
      have h1 : c * |(a : ℝ)| ≤ ‖(m : ℂ) * (z : ℂ) + (a : ℂ)‖ := by
        have h0 : c * (|(m : ℝ)| + |(a : ℝ)|) ≤ ‖(m : ℂ) * (z : ℂ) + (a : ℂ)‖ := by
          simpa only [ofReal_intCast] using hlb m a
        linarith [mul_nonneg hc.le (abs_nonneg (m : ℝ))]
      rw [← mul_inv, ← mul_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2)

private lemma g2Term_col_summable (z : ℍ) (a : ℤ) :
    Summable (fun m : ℤ => g2Term z m a) := by
  have hp : Summable (fun k : ℕ => ((k : ℝ) ^ (2 : ℕ))⁻¹) := by simp [Real.summable_nat_pow_inv]
  have hz : Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else (|(m : ℝ)| ^ 2)⁻¹) := by
    refine Summable.of_nat_of_neg
      (hp.congr fun k => by by_cases hk : k = 0 <;> simp [hk])
      (hp.congr fun k => by by_cases hk : k = 0 <;> simp [hk])
  obtain ⟨c, hc, hlb⟩ := lattice_norm_lower_bound z
  refine Summable.of_norm_bounded (g := fun m : ℤ =>
      if m = 0 then ‖g2Term z 0 a‖ else (c ^ 2)⁻¹ * (|(m : ℝ)| ^ 2)⁻¹) ?_ fun m => ?_
  · refine ((hz.mul_left (c ^ 2)⁻¹).add
      (hasSum_ite_eq (0 : ℤ) ‖g2Term z 0 a‖).summable).congr fun m => ?_
    by_cases hm : m = 0 <;> simp [hm]
  · by_cases hm : m = 0
    · simp [hm]
    · have hnm : ¬ (m = 0 ∧ a = 0) := fun h => hm h.1
      simp only [if_neg hm, g2Term, if_neg hnm, one_div, norm_inv, norm_pow]
      have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
      have h1 : c * |(m : ℝ)| ≤ ‖(m : ℂ) * (z : ℂ) + (a : ℂ)‖ := by
        have h0 : c * (|(m : ℝ)| + |(a : ℝ)|) ≤ ‖(m : ℂ) * (z : ℂ) + (a : ℂ)‖ := by
          simpa only [ofReal_intCast] using hlb m a
        linarith [mul_nonneg hc.le (abs_nonneg (a : ℝ))]
      rw [← mul_inv, ← mul_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2)

private lemma g2_diff_summable (z : ℍ) :
    Summable (fun p : ℤ × ℤ => if p.1 = 0 then (0 : ℂ)
      else g2Term z p.1 p.2 -
        1 / (((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ) - 1) * ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)))) := by
  have hmz_ne : ∀ (m a : ℤ), m ≠ 0 → (m : ℂ) * (z : ℂ) + (a : ℂ) ≠ 0 := fun m a hm h0 => by
    have him := congr_arg Complex.im h0
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at him
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hm) z.im_pos.ne') him
  obtain ⟨c, hc, hlb⟩ := lattice_norm_lower_bound z
  refine Summable.of_norm_bounded
    (g := fun p : ℤ × ℤ => (2 / c ^ 3) *
      (if p = (0, 0) then (0 : ℝ) else ((|(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 3)⁻¹))
    (summable_int_prod_inv_cube.mul_left (2 / c ^ 3)) fun p => ?_
  rcases p with ⟨m, a⟩
  by_cases hm : m = 0
  · simp only [if_pos hm, norm_zero]
    split_ifs <;> positivity
  · have hp0 : (m, a) ≠ (0, 0) := fun h => hm (Prod.mk.inj h).1
    have hna : ¬ (m = 0 ∧ a = 0) := fun h => hm h.1
    have hd1 := hmz_ne m a hm
    have hd2 : (m : ℂ) * (z : ℂ) + (a : ℂ) - 1 ≠ 0 := fun h0 =>
      hmz_ne m (a - 1) hm (by push_cast; linear_combination h0)
    have halg : g2Term z m a -
        1 / (((m : ℂ) * (z : ℂ) + (a : ℂ) - 1) * ((m : ℂ) * (z : ℂ) + (a : ℂ))) =
        -1 / (((m : ℂ) * (z : ℂ) + (a : ℂ)) ^ 2 * ((m : ℂ) * (z : ℂ) + (a : ℂ) - 1)) := by
      simp only [g2Term, if_neg hna]; field_simp; ring
    rw [if_neg hm, halg, if_neg hp0]
    simp only [neg_div, norm_neg, one_div, norm_inv, norm_mul, norm_pow]
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
      simpa only [Int.cast_abs] using (show (1 : ℝ) ≤ ((|m| : ℤ) : ℝ) by exact_mod_cast this)
    have hhalf : (|(m : ℝ)| + |(a : ℝ)|) / 2 ≤ |(m : ℝ)| + |(a : ℝ) - 1| := by
      have htr := abs_sub_abs_le_abs_sub (a : ℝ) 1
      rw [abs_of_pos (zero_lt_one' ℝ)] at htr
      linarith [abs_nonneg ((a : ℝ) - 1), abs_nonneg (a : ℝ)]
    have hb1 : c * (|(m : ℝ)| + |(a : ℝ)|) ≤ ‖(m : ℂ) * (z : ℂ) + (a : ℂ)‖ := by
      simpa only [ofReal_intCast] using hlb m a
    have hb2 : (c / 2) * (|(m : ℝ)| + |(a : ℝ)|) ≤ ‖(m : ℂ) * (z : ℂ) + (a : ℂ) - 1‖ := by
      have h0 := hlb m ((a : ℝ) - 1)
      have heq : ((m : ℝ) : ℂ) * (z : ℂ) + (((a : ℝ) - 1 : ℝ) : ℂ) =
          (m : ℂ) * (z : ℂ) + (a : ℂ) - 1 := by push_cast; ring
      rw [heq] at h0; nlinarith
    have hposS : 0 < |(m : ℝ)| + |(a : ℝ)| := by linarith [abs_nonneg (a : ℝ)]
    have hprod : (c ^ 3 / 2) * (|(m : ℝ)| + |(a : ℝ)|) ^ 3 ≤
        ‖(m : ℂ) * (z : ℂ) + (a : ℂ)‖ ^ 2 * ‖(m : ℂ) * (z : ℂ) + (a : ℂ) - 1‖ := by
      calc (c ^ 3 / 2) * (|(m : ℝ)| + |(a : ℝ)|) ^ 3
          = (c * (|(m : ℝ)| + |(a : ℝ)|)) ^ 2 * ((c / 2) * (|(m : ℝ)| + |(a : ℝ)|)) := by ring
        _ ≤ ‖(m : ℂ) * (z : ℂ) + (a : ℂ)‖ ^ 2 * ‖(m : ℂ) * (z : ℂ) + (a : ℂ) - 1‖ :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hb1 2) hb2 (by positivity) (by positivity)
    have hrhs_eq : (2 / c ^ 3) * ((|(m : ℝ)| + |(a : ℝ)|) ^ 3)⁻¹ =
        ((c ^ 3 / 2) * (|(m : ℝ)| + |(a : ℝ)|) ^ 3)⁻¹ := by field_simp
    rw [hrhs_eq]; exact inv_anti₀ (by positivity) hprod

private lemma g2_col_tel_tendsto (z : ℍ) :
    Tendsto
      (fun K : ℕ => -((↑Real.pi / (z : ℂ)) * cot (↑Real.pi * (-(K : ℂ) / (z : ℂ)))) - (1 : ℂ) / (K
        : ℂ))
      atTop (nhds (↑Real.pi * I / (z : ℂ))) := by
  have hcot_lim : Tendsto
      (fun K : ℕ => cot (↑Real.pi * (-(K : ℂ) / (z : ℂ))))
      atTop (nhds (-I)) := by
    have him_neg : (-(1 : ℂ) / (z : ℂ)).im > 0 := by
      have h : (-(1 : ℂ) / (z : ℂ)).im = z.im / normSq (z : ℂ) := by
        rw [neg_div, neg_im, Complex.div_im]; simp
      rw [h]; exact div_pos z.im_pos (normSq_pos.mpr z.ne_zero)
    have hexp0 : Tendsto
        (fun K : ℕ => cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (-(K : ℂ) / (z : ℂ))))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ K : ℕ, ‖cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (-(K : ℂ) / (z : ℂ)))‖ =
            Real.exp (-(2 * Real.pi * (-(1 : ℂ) / (z : ℂ)).im) * (K : ℝ)) := fun K => by
        rw [norm_exp]; congr 1
        have hre : ((2 : ℂ) * (Real.pi : ℂ) * I * (-(K : ℂ) / (z : ℂ))).re =
            -2 * Real.pi * (-(K : ℂ) / (z : ℂ)).im := by
          have : (2 : ℂ) * (Real.pi : ℂ) * I * (-(K : ℂ) / (z : ℂ)) =
              ((2 * Real.pi : ℝ) : ℂ) * (I * (-(K : ℂ) / (z : ℂ))) := by push_cast; ring
          rw [this, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.I_mul_re]; ring
        have himK : (-(K : ℂ) / (z : ℂ)).im = (K : ℝ) * (-(1 : ℂ) / (z : ℂ)).im := by
          have : -(K : ℂ) / (z : ℂ) = ((K : ℝ) : ℂ) * (-(1 : ℂ) / (z : ℂ)) := by push_cast; ring
          rw [this, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        rw [hre, himK]; ring
      simp_rw [hnorm]
      have hα : 0 < 2 * Real.pi * (-(1 : ℂ) / (z : ℂ)).im := by positivity
      exact (tendsto_exp_neg_mul_atTop hα).comp tendsto_natCast_atTop_atTop
    have hnum_t : Tendsto
        (fun K : ℕ => cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (-(K : ℂ) / (z : ℂ))) + 1)
        atTop (nhds (0 + 1)) := hexp0.add tendsto_const_nhds
    have hden_t : Tendsto
        (fun K : ℕ => I * (1 - cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (-(K : ℂ) / (z : ℂ)))))
        atTop (nhds (I * (1 - 0))) :=
      (tendsto_const_nhds.sub hexp0).const_mul I
    have hrat0 : Tendsto
        (fun K : ℕ => (cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (-(K : ℂ) / (z : ℂ))) + 1) / (I *
              (1 - cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (-(K : ℂ) / (z : ℂ))))))
        atTop (nhds (((0 : ℂ) + 1) / (I * (1 - 0)))) :=
      Tendsto.div hnum_t hden_t (by simp [I_ne_zero])
    have hrat := hrat0.congr fun K : ℕ => (Complex.cot_pi_eq_exp_ratio (-(K : ℂ) / (z : ℂ))).symm
    have hval : ((0 : ℂ) + 1) / (I * (1 - 0)) = -I := by simp
    rwa [hval] at hrat
  have hinv : Tendsto (fun K : ℕ => (1 : ℂ) / (K : ℂ)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun K : ℕ => ((K : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    exact h0.congr fun K => by simp
  have h1 := (hcot_lim.const_mul (↑Real.pi / (z : ℂ))).neg.sub hinv
  have hv : -((↑Real.pi / (z : ℂ)) * (-I)) - 0 =
      ↑Real.pi * I / (z : ℂ) := by ring
  rwa [hv] at h1

private lemma g2_tel_row_hasSymZSum (z : ℍ) {m : ℤ} (hm : m ≠ 0) :
    SymZ (fun a : ℤ =>
      (1 : ℂ) / (((m : ℂ) * (z : ℂ) + (a : ℂ) - 1) * ((m : ℂ) * (z : ℂ) + (a : ℂ)))) 0 := by
  have hmz_ne : ∀ a : ℤ, (m : ℂ) * (z : ℂ) + (a : ℂ) ≠ 0 := fun a h0 => by
    have him := congr_arg Complex.im h0
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at him
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hm) z.im_pos.ne') him
  let f : ℤ → ℂ := fun a =>
    (1 : ℂ) / (((m : ℂ) * (z : ℂ) + (a : ℂ) - 1) * ((m : ℂ) * (z : ℂ) + (a : ℂ)))
  have hpf : ∀ a : ℤ, f a =
      1 / ((m : ℂ) * (z : ℂ) + (a : ℂ) - 1) - 1 / ((m : ℂ) * (z : ℂ) + (a : ℂ)) := fun a => by
    have h1 := hmz_ne a
    have h2 : (m : ℂ) * (z : ℂ) + (a : ℂ) - 1 ≠ 0 := fun h0 =>
      hmz_ne (a - 1) (by push_cast; linear_combination h0)
    dsimp only [f]; field_simp; ring
  have htel_K : ∀ K : ℕ, symZSum f K =
      1 / ((m : ℂ) * (z : ℂ) - (K : ℂ) - 1) - 1 / ((m : ℂ) * (z : ℂ) + (K : ℂ)) := fun K => by
    induction K with
    | zero =>
      change f 0 + ∑ k ∈ range 0, _ = _; rw [sum_range_zero, add_zero, hpf 0]; push_cast; ring
    | succ K ih =>
      have hss : symZSum f (K + 1) =
          symZSum f K + (f ((K : ℤ) + 1) + f (-((K : ℤ) + 1))) := by
        dsimp only [symZSum]; rw [sum_range_succ, add_assoc]
      rw [hss, ih, hpf ((K : ℤ) + 1), hpf (-((K : ℤ) + 1))]; push_cast; ring
  rw [SymZ]
  refine Tendsto.congr (fun K => (htel_K K).symm) ?_
  obtain ⟨c, hc, hlb⟩ := lattice_norm_lower_bound z
  have hgen : ∀ (s b : ℝ), |s| = 1 → Tendsto (fun K : ℕ =>
        1 / ((m : ℂ) * (z : ℂ) + (s : ℂ) * (K : ℂ) + (b : ℂ)))
        atTop (nhds 0) := fun s b hs => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (c * ε) + |b| + 1)
    refine ⟨N₀, fun K hK => ?_⟩
    rw [dist_zero_right, one_div, norm_inv]
    have hKN : (N₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
    have hK_gt : 1 / (c * ε) < |s * (K : ℝ) + b| := by
      have h1 := abs_add_le (s * (K : ℝ) + b) (-b)
      simp only [add_neg_cancel_right, abs_neg, abs_mul, hs, one_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K)] at h1
      linarith
    have h0 := hlb m (s * (K : ℝ) + b)
    have heq : ((m : ℝ) : ℂ) * (z : ℂ) + ((s * (K : ℝ) + b : ℝ) : ℂ) =
        (m : ℂ) * (z : ℂ) + (s : ℂ) * (K : ℂ) + (b : ℂ) := by push_cast; ring
    rw [heq] at h0
    have hmul : 1 / ε < c * |s * (K : ℝ) + b| := by
      have hm1 := mul_lt_mul_of_pos_left hK_gt hc
      have hce : c * (1 / (c * ε)) = 1 / ε := by field_simp
      rwa [hce] at hm1
    have hng : 1 / ε < ‖(m : ℂ) * (z : ℂ) + (s : ℂ) * (K : ℂ) + (b : ℂ)‖ := by
      linarith [mul_nonneg hc.le (abs_nonneg (m : ℝ))]
    rw [inv_lt_comm₀ (lt_trans (by positivity) hng) hε, ← one_div]; exact hng
  have h1 : Tendsto
      (fun K : ℕ => 1 / ((m : ℂ) * (z : ℂ) - (K : ℂ) - 1)) atTop (nhds 0) := by
    simpa [sub_eq_add_neg] using hgen (-1) (-1) (by norm_num)
  have h2 : Tendsto
      (fun K : ℕ => 1 / ((m : ℂ) * (z : ℂ) + (K : ℂ))) atTop (nhds 0) := by
    simpa using hgen 1 0 (by norm_num)
  simpa using h1.sub h2

private noncomputable def g2Fcol (z : ℍ) (a : ℤ) : ℂ :=
  ∑' k : ℕ, (1 / ((a : ℂ) + (((k : ℂ) + 1) * (z : ℂ))) +
    1 / ((a : ℂ) - (((k : ℂ) + 1) * (z : ℂ))))

private lemma g2_fcol_props (z : ℍ) :
    (∀ a : ℤ, Summable (fun k : ℕ => 1 / ((a : ℂ) + (((k : ℂ) + 1) * (z : ℂ))) +
        1 / ((a : ℂ) - (((k : ℂ) + 1) * (z : ℂ))))) ∧
    (∀ a : ℤ, a ≠ 0 → g2Fcol z a = (↑Real.pi / (z : ℂ)) * cot (↑Real.pi * ((a : ℂ) / (z : ℂ))) -
        1 / (a : ℂ)) ∧
    (∀ a : ℤ, g2Fcol z (-a) = -g2Fcol z a) := by
  have hmz_ne : ∀ (m a : ℤ), m ≠ 0 → (m : ℂ) * (z : ℂ) + (a : ℂ) ≠ 0 := fun m a hm h0 => by
    have him := congr_arg Complex.im h0
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at him
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hm) z.im_pos.ne') him
  have hmem_of : ∀ {a : ℤ}, a ≠ 0 → (a : ℂ) / (z : ℂ) ∈ (Set.range (Int.cast : ℤ → ℂ))ᶜ := by
    intro a ha ⟨m, hm⟩
    have h1 : (a : ℂ) = (m : ℂ) * (z : ℂ) := (div_eq_iff z.ne_zero).mp hm.symm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [ha] at h1
    · exact hmz_ne m (-a) hm0 (by push_cast; linear_combination -h1)
  have hdiv : ∀ (a : ℤ) (w : ℂ), (1 / (z : ℂ)) * (1 / ((a : ℂ) / (z : ℂ) + w)) =
      1 / ((a : ℂ) + w * (z : ℂ)) := fun a w => by
    rw [one_div_mul_one_div, mul_add, mul_div_cancel₀ _ z.ne_zero, mul_comm (z : ℂ) w]
  refine ⟨fun a => ?_, fun a ha => ?_, fun a => ?_⟩
  · by_cases ha : a = 0
    · subst ha; exact summable_zero.congr fun _ => by simp
    · refine ((summable_cotTerm (hmem_of ha)).mul_left (1 / (z : ℂ))).congr fun k => ?_
      simp only [cotTerm, mul_add]
      rw [sub_eq_add_neg ((a : ℂ) / (z : ℂ)), hdiv, hdiv, neg_mul, ← sub_eq_add_neg, add_comm]
  · have h1 := congr_arg ((1 / (z : ℂ)) * ·) (cot_series_rep' (hmem_of ha))
    rw [← tsum_mul_left] at h1
    have h2 : ∑' k : ℕ, (1 / (z : ℂ)) * (1 / ((a : ℂ) / (z : ℂ) - ((k : ℂ) + 1)) +
          1 / ((a : ℂ) / (z : ℂ) + ((k : ℂ) + 1))) = g2Fcol z a :=
      tsum_congr fun k => by
        simp only [mul_add]
        rw [sub_eq_add_neg ((a : ℂ) / (z : ℂ)), hdiv, hdiv, neg_mul, ← sub_eq_add_neg, add_comm]
    rw [h2] at h1; rw [← h1]; have := z.ne_zero; field_simp
  · simp only [g2Fcol, ← tsum_neg, Int.cast_neg]
    refine tsum_congr fun k => ?_
    rw [show -(a : ℂ) + ((k : ℂ) + 1) * (z : ℂ) = -((a : ℂ) - ((k : ℂ) + 1) * (z : ℂ)) by ring,
      show -(a : ℂ) - ((k : ℂ) + 1) * (z : ℂ) = -((a : ℂ) + ((k : ℂ) + 1) * (z : ℂ)) by ring,
      div_neg, div_neg]; ring

private noncomputable def g2Tel (z : ℍ) (m a : ℤ) : ℂ := if m = 0 then 0
  else 1 / (((m : ℂ) * (z : ℂ) + (a : ℂ) - 1) * ((m : ℂ) * (z : ℂ) + (a : ℂ)))

private noncomputable def g2Diff (z : ℍ) (m a : ℤ) : ℂ :=
  if m = 0 then 0 else g2Term z m a - g2Tel z m a

private lemma g2_tel_col_hasSymZSum (z : ℍ)
    (htel_col_summ : ∀ a : ℤ, Summable (fun m : ℤ => g2Tel z m a)) :
    SymZ (fun a : ℤ => ∑' m : ℤ, g2Tel z m a)
      (-((2 : ℂ) * (Real.pi : ℂ) * I / (z : ℂ))) := by
  let tel : ℤ → ℤ → ℂ := g2Tel z
  have hmz_ne : ∀ (m a : ℤ), m ≠ 0 → (m : ℂ) * (z : ℂ) + (a : ℂ) ≠ 0 := by
    intro m a hm h0
    have him := congr_arg Complex.im h0
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at him
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hm) z.im_pos.ne') him
  obtain ⟨hFcol_summ, hFcol_eq, hFcol_neg⟩ := g2_fcol_props z
  have htel_col_eq : ∀ a : ℤ, ∑' m : ℤ, tel m a = g2Fcol z (a - 1) - g2Fcol z a := fun a => by
    have hhs := symZ_summ (htel_col_summ a)
    have hsub := ((hFcol_summ (a - 1)).sub (hFcol_summ a)).hasSum.tendsto_sum_nat
    rw [(hFcol_summ (a - 1)).tsum_sub (hFcol_summ a)] at hsub
    have hcongr : ∀ K : ℕ, symZSum (fun m => tel m a) K = ∑ k ∈ range K,
          ((1 / (((a - 1 : ℤ) : ℂ) + (((k : ℂ) + 1) * (z : ℂ))) +
            1 / (((a - 1 : ℤ) : ℂ) - (((k : ℂ) + 1) * (z : ℂ)))) -
           (1 / ((a : ℂ) + (((k : ℂ) + 1) * (z : ℂ))) +
            1 / ((a : ℂ) - (((k : ℂ) + 1) * (z : ℂ))))) := fun K => by
      have hpf_col : ∀ (m : ℤ), m ≠ 0 → tel m a = 1 / (((a - 1 : ℤ) : ℂ) + (m : ℂ) * (z : ℂ)) -
            1 / ((a : ℂ) + (m : ℂ) * (z : ℂ)) := fun m hm => by
        have h1 : (a : ℂ) + (m : ℂ) * (z : ℂ) ≠ 0 := fun h =>
          hmz_ne m a hm (by linear_combination h)
        have h2 : ((a - 1 : ℤ) : ℂ) + (m : ℂ) * (z : ℂ) ≠ 0 := fun h =>
          hmz_ne m (a - 1) hm (by linear_combination h)
        simp only [tel, g2Tel, if_neg hm]; rw [div_sub_div _ _ h2 h1]
        congr 1 <;> (push_cast; ring)
      simp only [symZSum, tel, g2Tel, ↓reduceIte, zero_add]
      refine sum_congr rfl fun k _ => ?_
      have e1 := hpf_col ((k : ℤ) + 1) (by omega)
      have e2 := hpf_col (-((k : ℤ) + 1)) (by omega)
      change tel ((k : ℤ) + 1) a + tel (-((k : ℤ) + 1)) a = _; rw [e1, e2]
      have c1 : (((k : ℤ) + 1 : ℤ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
      have c2 : ((-((k : ℤ) + 1) : ℤ) : ℂ) = -((k : ℂ) + 1) := by push_cast; ring
      rw [c1, c2]; simp only [neg_mul, ← sub_eq_add_neg]; ring
    exact tendsto_nhds_unique hhs (hsub.congr fun K => (hcongr K).symm)
  have hFcol_tend : Tendsto (fun K : ℕ => g2Fcol z (K : ℤ)) atTop
      (nhds (↑Real.pi * I / (z : ℂ))) := by
    refine (g2_col_tel_tendsto z).congr' ?_
    filter_upwards [Ici_mem_atTop 1] with K (hK : 1 ≤ K)
    rw [hFcol_eq (K : ℤ) (by omega), Int.cast_natCast]
    have hneg_cot : cot (↑Real.pi * (-(K : ℂ) / (z : ℂ))) =
        -cot (↑Real.pi * ((K : ℂ) / (z : ℂ))) := by
      rw [show ↑Real.pi * (-(K : ℂ) / (z : ℂ)) = -(↑Real.pi * ((K : ℂ) / (z : ℂ))) by
        ring, complex_cot_neg]
    rw [hneg_cot]; ring
  have htel_K : ∀ K : ℕ, symZSum (fun a : ℤ => ∑' m : ℤ, tel m a) K =
      -g2Fcol z ((K + 1 : ℕ) : ℤ) - g2Fcol z (K : ℤ) := fun K => by
    induction K with
    | zero =>
      change (∑' m : ℤ, tel m 0) + ∑ k ∈ range 0, _ = _
      rw [sum_range_zero, add_zero, htel_col_eq 0, zero_sub]
      simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero]; rw [hFcol_neg 1]
    | succ K ih =>
      have hss : ∀ G : ℤ → ℂ, symZSum G (K + 1) =
          symZSum G K + (G ((K : ℤ) + 1) + G (-((K : ℤ) + 1))) := fun G => by
        dsimp only [symZSum]; rw [sum_range_succ, add_assoc]
      rw [hss, ih, htel_col_eq ((K : ℤ) + 1), htel_col_eq (-((K : ℤ) + 1))]
      have h1 : (K : ℤ) + 1 - 1 = (K : ℤ) := by omega
      have h2 : -((K : ℤ) + 1) = -(((K + 1 : ℕ) : ℤ)) := by push_cast; ring
      have h3 : -((K : ℤ) + 1) - 1 = -(((K + 1 + 1 : ℕ) : ℤ)) := by push_cast; ring
      have h4 : (K : ℤ) + 1 = ((K + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h3, h2, h4, hFcol_neg, hFcol_neg]; ring
  rw [SymZ]
  refine Tendsto.congr (fun K => (htel_K K).symm) ?_
  have h1 := (hFcol_tend.comp (Filter.tendsto_add_atTop_nat 1)).neg.sub hFcol_tend
  have hv : -(↑Real.pi * I / (z : ℂ)) - ↑Real.pi * I / (z : ℂ) =
      -((2 : ℂ) * (Real.pi : ℂ) * I / (z : ℂ)) := by ring
  rwa [hv] at h1

private lemma int_prod_fubini {F : ℤ → ℤ → ℂ} (h : Summable (fun p : ℤ × ℤ => F p.1 p.2)) :
    Summable (fun k : ℤ => ∑' a : ℤ, F k a) ∧
    Summable (fun k : ℤ => ∑' m : ℤ, F m k) ∧
    (∑' k : ℤ, ∑' a : ℤ, F k a) - (∑' k : ℤ, ∑' m : ℤ, F m k) = 0 := by
  have hr : ∀ k : ℤ, Summable (fun a : ℤ => F k a) := fun k =>
    h.comp_injective (Prod.mk_right_injective k)
  have hc : ∀ k : ℤ, Summable (fun m : ℤ => F m k) := fun k =>
    h.comp_injective (Prod.mk_left_injective k)
  have hs : Summable (fun p : ℤ × ℤ => F p.2 p.1) := (Equiv.prodComm ℤ ℤ).summable_iff.mpr h
  have hf1 := h.hasSum.prod_fiberwise (fun k => (hr k).hasSum)
  have hf2 := hs.hasSum.prod_fiberwise (fun k => (hc k).hasSum)
  refine ⟨hf1.summable, hf2.summable, ?_⟩
  have heq : (∑' p : ℤ × ℤ, F p.2 p.1) = ∑' p : ℤ × ℤ, F p.1 p.2 :=
    Equiv.tsum_eq (Equiv.prodComm ℤ ℤ) (fun p : ℤ × ℤ => F p.1 p.2)
  rw [hf1.tsum_eq, hf2.tsum_eq, heq, sub_self]

private lemma g2_swap_decomp (z : ℍ)
    (hd_row : ∀ m : ℤ, Summable (fun a : ℤ => g2Diff z m a))
    (hd_col : ∀ a : ℤ, Summable (fun m : ℤ => g2Diff z m a))
    (htel_row_summ : ∀ m : ℤ, Summable (fun a : ℤ => g2Tel z m a))
    (htel_row_zero : ∀ m : ℤ, ∑' a : ℤ, g2Tel z m a = 0)
    (htel_col_summ : ∀ a : ℤ, Summable (fun m : ℤ => g2Tel z m a)) (k : ℤ) :
    (∑' a : ℤ, g2Term z k a) - (∑' m : ℤ, g2Term z m k) =
      ((∑' a : ℤ, g2Diff z k a) - (∑' m : ℤ, g2Diff z m k)) +
      ((if k = 0 then ∑' a : ℤ, g2Term z 0 a else 0) - g2Term z 0 k) -
      (∑' m : ℤ, g2Tel z m k) := by
  have hrow : ∑' a : ℤ, g2Term z k a =
      (∑' a : ℤ, g2Diff z k a) + (if k = 0 then ∑' a : ℤ, g2Term z 0 a else 0) := by
    by_cases hk : k = 0
    · rw [if_pos hk, show (fun a => g2Diff z k a) = fun _ => 0 from funext fun _ => if_pos hk,
        tsum_zero, zero_add, hk]
    · rw [if_neg hk, ← htel_row_zero k, ← (hd_row k).tsum_add (htel_row_summ k)]
      exact tsum_congr fun a => by dsimp only [g2Diff]; rw [if_neg hk, sub_add_cancel]
  have hcol : ∑' m : ℤ, g2Term z m k =
      (∑' m : ℤ, g2Diff z m k) + g2Term z 0 k + (∑' m : ℤ, g2Tel z m k) := by
    have hh0 := hasSum_ite_eq (0 : ℤ) (g2Term z 0 k)
    have h0eq : g2Term z 0 k = ∑' m : ℤ, (if m = 0 then g2Term z 0 k else 0) := hh0.tsum_eq.symm
    rw [h0eq, ← (hd_col k).tsum_add hh0.summable,
      ← ((hd_col k).add hh0.summable).tsum_add (htel_col_summ k)]
    exact tsum_congr fun m => by
      dsimp only [g2Diff]
      by_cases hm : m = 0
      · rw [if_pos hm, if_pos hm, zero_add, g2Tel, if_pos hm, add_zero, hm]
      · rw [if_neg hm, if_neg hm, add_zero, sub_add_cancel]
  rw [hrow, hcol]; ring

private lemma g2_diff_summable' (z : ℍ) :
    Summable (fun p : ℤ × ℤ => g2Diff z p.1 p.2) :=
  (g2_diff_summable z).congr fun p => by
    dsimp only [g2Diff, g2Tel]
    by_cases hp : p.1 = 0
    · rw [if_pos hp, if_pos hp]
    · rw [if_neg hp, if_neg hp, if_neg hp]

private lemma g2_tel_summ (z : ℍ) :
    (∀ m : ℤ, Summable (fun a : ℤ => g2Tel z m a)) ∧
    (∀ m : ℤ, ∑' a : ℤ, g2Tel z m a = 0) ∧
    (∀ a : ℤ, Summable (fun m : ℤ => g2Tel z m a)) := by
  have hds := g2_diff_summable' z
  have hrs : ∀ m : ℤ, Summable (fun a : ℤ => g2Tel z m a) := fun m => by
    by_cases hm : m = 0
    · exact summable_zero.congr fun _ => (if_pos hm).symm
    · exact ((g2Term_row_summable z m).sub
        (hds.comp_injective (Prod.mk_right_injective m))).congr fun _ => by
          dsimp only [comp_apply, g2Diff]; rw [if_neg hm, sub_sub_cancel]
  refine ⟨hrs, fun m => ?_, fun a => ?_⟩
  · by_cases hm : m = 0
    · subst hm; simp only [g2Tel, ↓reduceIte, tsum_zero]
    · have hfn : (fun a : ℤ =>
          (1 : ℂ) / (((m : ℂ) * (z : ℂ) + (a : ℂ) - 1) * ((m : ℂ) * (z : ℂ) + (a : ℂ)))) =
          g2Tel z m := funext fun _ => (if_neg hm).symm
      have h0 := g2_tel_row_hasSymZSum z hm; rw [hfn] at h0
      exact tendsto_nhds_unique (symZ_summ (hrs m)) h0
  · have hh0 := hasSum_ite_eq (0 : ℤ) (g2Term z 0 a)
    exact (((g2Term_col_summable z a).sub
      (hds.comp_injective (Prod.mk_left_injective a))).sub hh0.summable).congr fun m => by
        dsimp only [comp_apply, g2Diff]
        by_cases hm : m = 0
        · rw [if_pos hm, sub_zero, if_pos hm, hm, sub_self, g2Tel, if_pos rfl]
        · rw [if_neg hm, if_neg hm, sub_zero, sub_sub_cancel]

private lemma hasSymZSum_ite_zero (c : ℂ) :
    SymZ (fun k : ℤ => if k = 0 then c else 0) c :=
  tendsto_const_nhds.congr fun K => by
    dsimp only [symZSum]; rw [if_pos rfl]
    have hz : ∑ k ∈ range K,
        ((if ((k : ℤ) + 1) = 0 then c else 0) + (if (-((k : ℤ) + 1)) = 0 then c else 0)) = 0 :=
      sum_eq_zero fun _ _ => by rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [hz, add_zero]

private lemma hasSymZSum_congr' {F G : ℤ → ℂ} {L : ℂ} (h : ∀ k, G k = F k)
    (hF : SymZ F L) : SymZ G L := by
  have heq : G = F := funext h; rwa [heq]

private lemma g2_double_sum_swap (z : ℍ) :
    SymZ
      (fun k : ℤ => (∑' a : ℤ, g2Term z k a) - (∑' m : ℤ, g2Term z m k))
      ((2 : ℂ) * (Real.pi : ℂ) * I / (z : ℂ)) := by
  have hds := g2_diff_summable' z
  obtain ⟨hrs, hrz, hcs⟩ := g2_tel_summ z
  obtain ⟨hfr, hfc, hfz⟩ := int_prod_fubini hds
  have h1 := hasSymZSum_sub (symZ_summ hfr) (symZ_summ hfc)
  rw [hfz] at h1
  have h2 := hasSymZSum_sub (hasSymZSum_ite_zero (∑' a : ℤ, g2Term z 0 a))
    (symZ_summ (g2Term_row_summable z 0))
  rw [sub_self] at h2
  have h3 := hasSymZSum_sub (hasSymZSum_add h1 h2) (g2_tel_col_hasSymZSum z hcs)
  rw [zero_add, zero_sub, neg_neg] at h3
  have hdr : ∀ m : ℤ, Summable (fun a : ℤ => g2Diff z m a) := fun m =>
    (hds.comp_injective (Prod.mk_right_injective m)).congr fun _ => rfl
  have hdc : ∀ a : ℤ, Summable (fun m : ℤ => g2Diff z m a) := fun a =>
    (hds.comp_injective (Prod.mk_left_injective a)).congr fun _ => rfl
  exact hasSymZSum_congr' (g2_swap_decomp z hdr hdc hrs hrz hcs) h3

private def IsOddPhi (N : ℕ) (ϕ : ZMod N × ZMod N → ℂ) : Prop :=
  ∀ x y : ZMod N, ϕ (-x, -y) = -ϕ (x, y)

private lemma oddPhi_zero_zero {N : ℕ} {ϕ : ZMod N × ZMod N → ℂ} (hϕ : IsOddPhi N ϕ) :
    ϕ (0, 0) = 0 := by
  have h := hϕ 0 0; simp only [neg_zero] at h
  exact mul_left_cancel₀ two_ne_zero (by linear_combination h)

private lemma oddPhi_sum_all_zero {N : ℕ} [NeZero N] {ϕ : ZMod N × ZMod N → ℂ}
    (hϕ : IsOddPhi N ϕ) :
    ∑ u ∈ range N, ∑ r ∈ range N, ϕ ((u : ZMod N), (r : ZMod N)) = 0 := by
  have heq : ∑ u ∈ range N, ∑ r ∈ range N, ϕ ((u : ZMod N), (r : ZMod N)) =
      ∑ p : ZMod N × ZMod N, ϕ p := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ f : ZMod N → ℂ, ∑ x ∈ range N, f (x : ZMod N) = ∑ x : ZMod N, f x := by
      intro f
      refine sum_bij (fun x _ => (x : ZMod N)) (fun _ _ => mem_univ _)
        (fun a ha b hb h => by
          have hv := congr_arg ZMod.val h
          rwa [val_natCast_of_lt (mem_range.mp ha), val_natCast_of_lt (mem_range.mp hb)] at hv)
        (fun x _ => ⟨x.val, mem_range.mpr (val_lt x), natCast_zmod_val x⟩)
        (fun _ _ => rfl)
    rw [h1 (fun x => ∑ r ∈ range N, ϕ (x, (r : ZMod N)))]
    exact sum_congr rfl fun x _ => h1 (fun y => ϕ (x, y))
  rw [heq]
  have hneg : ∑ p : ZMod N × ZMod N, ϕ p = -(∑ p : ZMod N × ZMod N, ϕ p) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod N × ZMod N)) ϕ]
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun p _ => hϕ p.1 p.2
  exact mul_left_cancel₀ two_ne_zero (by linear_combination hneg)

private noncomputable def actPhi (N : ℕ) (γ : SL2Z) (ϕ : ZMod N × ZMod N → ℂ) :
    ZMod N × ZMod N → ℂ :=
  fun p => ϕ ((γ.1 1 1 : ZMod N) * p.1 - (γ.1 1 0 : ZMod N) * p.2,
    -(γ.1 0 1 : ZMod N) * p.1 + (γ.1 0 0 : ZMod N) * p.2)

private lemma actPhi_odd {N : ℕ} (γ : SL2Z) {ϕ : ZMod N × ZMod N → ℂ} (hϕ : IsOddPhi N ϕ) :
    IsOddPhi N (actPhi N γ ϕ) := fun x y => by
  simp only [actPhi]
  rw [show (γ.1 1 1 : ZMod N) * (-x) - (γ.1 1 0 : ZMod N) * (-y) =
      -((γ.1 1 1 : ZMod N) * x - (γ.1 1 0 : ZMod N) * y) by ring,
    show -(γ.1 0 1 : ZMod N) * (-x) + (γ.1 0 0 : ZMod N) * (-y) =
      -(-(γ.1 0 1 : ZMod N) * x + (γ.1 0 0 : ZMod N) * y) by ring,
    hϕ]

private lemma actPhi_mul (N : ℕ) (γ₁ γ₂ : SL2Z) (ϕ : ZMod N × ZMod N → ℂ) :
    actPhi N (γ₁ * γ₂) ϕ = actPhi N γ₂ (actPhi N γ₁ ϕ) := by
  ext ⟨x, y⟩
  have hm : ∀ i j, (γ₁ * γ₂).1 i j = γ₁.1 i 0 * γ₂.1 0 j + γ₁.1 i 1 * γ₂.1 1 j := fun i j => by
    change (γ₁.1 * γ₂.1) i j = _; simp [mul_apply, sum_univ_two]
  simp only [actPhi, hm, Int.cast_add, Int.cast_mul]
  congr 1; ext <;> ring

private noncomputable def zetaN (N : ℕ) : ℂ := cexp ((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ))

private lemma zetaN_pow_self (N : ℕ) (hN : N ≠ 0) : zetaN N ^ N = 1 := by
  simp only [zetaN, ← exp_nat_mul]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have : (N : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) = (2 : ℂ) * (Real.pi : ℂ) * I := by
    field_simp
  rw [this, exp_two_pi_mul_I]

private lemma zetaN_zmod_periodic {N : ℕ} (hN : N ≠ 0) (k : ℕ) {a b : ℕ}
    (hab : (a : ZMod N) = (b : ZMod N)) :
    zetaN N ^ (k * a) = zetaN N ^ (k * b) := by
  have hz : ∀ n : ℕ, zetaN N ^ n = cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (n : ℂ) / (N : ℂ)) :=
    fun n => by simp only [zetaN, ← exp_nat_mul]; ring_nf
  rw [hz, hz]
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a : ℤ) (b : ℤ) N).mp (by simpa using hab)
  rw [exp_eq_exp_iff_exists_int]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have htC : ((b : ℂ) - (a : ℂ)) = (N : ℂ) * (t : ℂ) := by
    have h1 : ((b : ℤ) : ℂ) - ((a : ℤ) : ℂ) = ((N : ℤ) : ℂ) * (t : ℂ) := by
      exact_mod_cast ht
    simpa using h1
  rw [Nat.cast_mul, Nat.cast_mul]
  refine ⟨-(k : ℤ) * t, ?_⟩
  push_cast
  have h1 : (k : ℂ) * (a : ℂ) = (k : ℂ) * (b : ℂ) - (k : ℂ) * (N : ℂ) * (t : ℂ) := by
    linear_combination -(k : ℂ) * htC
  rw [show (2 : ℂ) * (Real.pi : ℂ) * I * ((k : ℂ) * (a : ℂ)) =
    (2 : ℂ) * (Real.pi : ℂ) * I * ((k : ℂ) * (b : ℂ) - (k : ℂ) * (N : ℂ) * (t : ℂ)) by rw [h1]]
  field_simp; ring

private noncomputable def phiF2 (N : ℕ) (ϕ : ZMod N × ZMod N → ℂ) (m k : ℕ) : ℂ :=
  ∑ r ∈ range N, ϕ ((m : ZMod N), (r : ZMod N)) * zetaN N ^ (k * r)

private noncomputable def eisC0 (N : ℕ) (ϕ : ZMod N × ZMod N → ℂ) : ℂ :=
  ((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) * ∑ r ∈ Ico 1 N, ((r : ℂ) / (N : ℂ)) * phiF2 N ϕ 0 r

private lemma summable_tsum_fst {α β : Type*} {f : α × β → ℂ} (hf : Summable f) :
    Summable (fun a : α => ∑' b : β, f (a, b)) :=
  Summable.of_norm_bounded ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hf.norm).2
    fun a => norm_tsum_le_tsum_norm
      (((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hf.norm).1 a)

private noncomputable def eisB1 (N : ℕ) (ϕ : ZMod N × ZMod N → ℂ) : ℂ :=
  ((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) * ∑ u ∈ Ico 1 N, ((u : ℂ) / (N : ℂ)) *
      ∑ r ∈ range N, ϕ ((u : ZMod N), (r : ZMod N))

private noncomputable def eisCoeff (N : ℕ) (ϕ : ZMod N × ZMod N → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then eisC0 N ϕ + eisB1 N ϕ
  else -((4 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) * ∑ m ∈ divisors n, phiF2 N ϕ m (n / m)

private noncomputable def eisGen (N : ℕ) (ϕ : ZMod N × ZMod N → ℂ) (z : ℍ) : ℂ :=
  ∑' n : ℕ, eisCoeff N ϕ n * cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (n : ℂ) * (z : ℂ) / (N : ℂ))

private lemma phiFourier2_bound (N : ℕ) (ϕ : ZMod N × ZMod N → ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m k : ℕ, ‖phiF2 N ϕ m k‖ ≤ M := by
  refine ⟨∑ u ∈ range N, ∑ r ∈ range N, ‖ϕ ((u : ZMod N), (r : ZMod N))‖,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun m k => ?_⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [phiF2]
  · have : NeZero N := ⟨hN0⟩
    have hzn : ‖zetaN N‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (zetaN_pow_self N hN0) hN0
    have heq0 : ∑ r ∈ range N, ‖ϕ ((m : ZMod N), (r : ZMod N)) * zetaN N ^ (k * r)‖ =
        ∑ r ∈ range N, ‖ϕ ((m : ZMod N), (r : ZMod N))‖ := sum_congr rfl fun r _ => by
      rw [norm_mul, norm_pow, hzn, one_pow, mul_one]
    refine (norm_sum_le _ _).trans (heq0.le.trans ?_)
    rw [show ∑ r ∈ range N, ‖ϕ ((m : ZMod N), (r : ZMod N))‖ =
          ∑ r ∈ range N, ‖ϕ ((((m : ZMod N).val : ℕ) : ZMod N), (r : ZMod N))‖ by
        simp only [natCast_zmod_val]]
    exact Finset.single_le_sum
      (f := fun u : ℕ => ∑ r ∈ range N, ‖ϕ ((u : ZMod N), (r : ZMod N))‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (mem_range.mpr (val_lt _))

private lemma eisenGenCoeff_bound (N : ℕ) (ϕ : ZMod N × ZMod N → ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → ‖eisCoeff N ϕ n‖ ≤ B * (n : ℝ) := by
  obtain ⟨M, hM, hfour⟩ := phiFourier2_bound N ϕ
  refine ⟨‖(4 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)‖ * M, mul_nonneg (norm_nonneg _) hM, fun n hn =>
    ?_⟩
  have hcardN : (divisors n).card ≤ n :=
    (Finset.card_le_card (s := divisors n) (t := Finset.Icc 1 n) fun d hd =>
      Finset.mem_Icc.mpr ⟨pos_of_mem_divisors hd, Nat.le_of_dvd hn (dvd_of_mem_divisors hd)⟩).trans
      (by rw [Nat.card_Icc]; omega)
  have hcs : ‖∑ m ∈ divisors n, phiF2 N ϕ m (n / m)‖ ≤ (n : ℝ) * M :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => hfour m (n / m)).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardN) hM))
  rw [eisCoeff, if_neg (by omega : n ≠ 0), norm_mul, norm_neg, mul_right_comm _ M (n : ℝ)]
  exact (mul_le_mul_of_nonneg_left hcs (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm

private lemma summable_nat_mul_exp_neg {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => (n : ℝ) * Real.exp (-α * (n : ℝ))) := by
  have hr : ‖Real.exp (-α)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (r := Real.exp (-α)) 1 hr
  refine h1.congr fun n => ?_
  rw [pow_one, ← Real.exp_nat_mul]; congr 2; ring

private lemma eisenGen_summable {N : ℕ} (hN : 0 < N) (ϕ : ZMod N × ZMod N → ℂ)
    {w : ℂ} (hw : 0 < w.im) :
    Summable (fun n : ℕ => eisCoeff N ϕ n *
      cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (n : ℂ) * w / (N : ℂ))) := by
  obtain ⟨B, hB, hbound⟩ := eisenGenCoeff_bound N ϕ
  have hα : 0 < 2 * Real.pi * w.im / (N : ℝ) := div_pos (by positivity) (Nat.cast_pos.mpr hN)
  have hdom : Summable (fun n : ℕ => (if n = 0 then ‖eisCoeff N ϕ 0‖ else 0) +
        B * ((n : ℝ) * Real.exp (-(2 * Real.pi * w.im / (N : ℝ)) * (n : ℝ)))) :=
    (hasSum_ite_eq 0 ‖eisCoeff N ϕ 0‖).summable.add
      ((summable_nat_mul_exp_neg hα).mul_left B)
  refine Summable.of_norm_bounded hdom fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [if_neg hn0, zero_add, norm_mul, norm_exp]
    have hre : ((2 : ℂ) * (Real.pi : ℂ) * I * (n : ℂ) * w / (N : ℂ)).re =
        -(2 * Real.pi * w.im / (N : ℝ)) * (n : ℝ) := by
      have : (2 : ℂ) * (Real.pi : ℂ) * I * (n : ℂ) * w / (N : ℂ) =
          ((2 * Real.pi * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * (I * w) := by push_cast; ring
      rw [this, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.I_mul_re]; ring
    rw [hre, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound n (Nat.pos_of_ne_zero hn0)) (Real.exp_pos _).le

private lemma eisenGen_holo {N : ℕ} (hN : 0 < N) (ϕ : ZMod N × ZMod N → ℂ) :
    MDiff (eisGen N ϕ) := by
  intro z₀
  rw [mdifferentiableAt_iff]
  let ε : ℝ := z₀.im / 2
  have hε : 0 < ε := half_pos z₀.im_pos
  let U : Set ℂ := {w : ℂ | ε < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let fn : ℕ → ℂ → ℂ := fun n w => eisCoeff N ϕ n * cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (n : ℂ) *
    w /
    (N : ℂ))
  obtain ⟨B, _, hbound⟩ := eisenGenCoeff_bound N ϕ
  have hα : 0 < 2 * Real.pi * ε / (N : ℝ) := div_pos (by positivity) (Nat.cast_pos.mpr hN)
  let u : ℕ → ℝ := fun n => (if n = 0 then ‖eisCoeff N ϕ 0‖ else 0) +
      B * ((n : ℝ) * Real.exp (-(2 * Real.pi * ε / (N : ℝ)) * (n : ℝ)))
  have hu : Summable u := (hasSum_ite_eq 0 ‖eisCoeff N ϕ 0‖).summable.add
      ((summable_nat_mul_exp_neg hα).mul_left B)
  have hle : ∀ n : ℕ, ∀ w ∈ U, ‖fn n w‖ ≤ u n := by
    intro n w hw
    have hw' : ε < w.im := hw
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [fn, u]
    · simp only [fn, u, if_neg hn0, zero_add, norm_mul, norm_exp]
      have hre : ((2 : ℂ) * (Real.pi : ℂ) * I * (n : ℂ) * w / (N : ℂ)).re =
          -(2 * Real.pi * w.im / (N : ℝ)) * (n : ℝ) := by
        have : (2 : ℂ) * (Real.pi : ℂ) * I * (n : ℂ) * w / (N : ℂ) =
            ((2 * Real.pi * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * (I * w) := by push_cast; ring
        rw [this, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.I_mul_re]; ring
      rw [hre, ← mul_assoc]
      refine mul_le_mul (hbound n (Nat.pos_of_ne_zero hn0)) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le (by positivity)
      have h1 : 2 * Real.pi * ε / (N : ℝ) ≤ 2 * Real.pi * w.im / (N : ℝ) := by gcongr
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hunif : TendstoUniformlyOn (fun K w => ∑ n ∈ range K, fn n w)
      (fun w => ∑' n : ℕ, fn n w) atTop U :=
    tendstoUniformlyOn_tsum_nat hu hle
  have hdiff_sum : ∀ K : ℕ, DifferentiableOn ℂ (fun w => ∑ n ∈ range K, fn n w) U :=
    fun K => DifferentiableOn.fun_sum fun n _ => by
      dsimp only [fn]; fun_prop
  have hdiff_U : DifferentiableOn ℂ (fun w => ∑' n : ℕ, fn n w) U :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hdiff_sum) hU_open
  have hz₀U : (z₀ : ℂ) ∈ U := by change z₀.im / 2 < z₀.im; linarith [z₀.im_pos]
  refine (hdiff_U.differentiableAt (hU_open.mem_nhds hz₀U)).congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hz₀U] with w hw
  have hwpos : 0 < w.im := lt_trans hε hw
  simp [comp_apply, ofComplex_apply_of_im_pos hwpos, eisGen, fn]

private lemma eisenGen_tendsto_atImInfty {N : ℕ} (hN : 0 < N) (ϕ : ZMod N × ZMod N → ℂ) :
    Tendsto (eisGen N ϕ) UpperHalfPlane.atImInfty
      (nhds (eisC0 N ϕ + eisB1 N ϕ)) := by
  obtain ⟨B, hB, hbound⟩ := eisenGenCoeff_bound N ϕ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hα1 : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  let C : ℝ := B * ∑' n : ℕ, (n : ℝ) * Real.exp (-(Real.pi / (N : ℝ)) * (n : ℝ))
  have htail : ∀ z : UpperHalfPlane, 1 ≤ z.im →
      ‖eisGen N ϕ z - (eisC0 N ϕ + eisB1 N ϕ)‖ ≤
        C * Real.exp (-(Real.pi / (N : ℝ)) * z.im) := by
    intro z hzim
    have hs := eisenGen_summable hN ϕ z.im_pos
    have hsub : eisGen N ϕ z - (eisC0 N ϕ + eisB1 N ϕ) =
        ∑' n : ℕ, if n = 0 then 0 else eisCoeff N ϕ n *
          cexp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (z : ℂ) / (N : ℂ)) := by
      have h0 : eisC0 N ϕ + eisB1 N ϕ =
          ∑' n : ℕ, if n = 0 then eisCoeff N ϕ 0 *
            cexp (2 * (Real.pi : ℂ) * I * (0 : ℂ) * (z : ℂ) / (N : ℂ)) else 0 := by
        rw [tsum_ite_eq]; simp [eisCoeff]
      rw [eisGen, h0, ← hs.tsum_sub (hasSum_ite_eq (0 : ℕ) _).summable]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0 <;> simp [hn]
    rw [hsub]
    have hdom_s : Summable (fun n : ℕ =>
        B * ((n : ℝ) * Real.exp (-(Real.pi / (N : ℝ)) * (n : ℝ))) *
          Real.exp (-(Real.pi / (N : ℝ)) * z.im)) :=
      ((summable_nat_mul_exp_neg hα1).mul_left B).mul_right _
    have hterm : ∀ n : ℕ,
        ‖if n = 0 then (0 : ℂ) else eisCoeff N ϕ n *
          cexp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (z : ℂ) / (N : ℂ))‖ ≤
        B * ((n : ℝ) * Real.exp (-(Real.pi / (N : ℝ)) * (n : ℝ))) *
          Real.exp (-(Real.pi / (N : ℝ)) * z.im) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [if_neg hn0, norm_mul, Complex.norm_exp]
        have hre : (2 * (Real.pi : ℂ) * I * (n : ℂ) * (z : ℂ) / (N : ℂ)).re =
            -(2 * Real.pi / (N : ℝ)) * (z.im * (n : ℝ)) := by
          have : 2 * (Real.pi : ℂ) * I * (n : ℂ) * (z : ℂ) / (N : ℂ) =
              ((2 * Real.pi * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * (I * (z : ℂ)) := by
            push_cast; ring
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            I_mul_re]
          change _ = -(2 * Real.pi / (N : ℝ)) * ((z : ℂ).im * (n : ℝ)); ring
        rw [hre, mul_assoc B, mul_assoc (n : ℝ), ← Real.exp_add, ← mul_assoc B]
        refine mul_le_mul (hbound n (Nat.pos_of_ne_zero hn0)) (Real.exp_le_exp.mpr ?_)
          (Real.exp_pos _).le (by positivity)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hpi : 0 < Real.pi / (N : ℝ) := hα1
        have hsum_le : (n : ℝ) + z.im ≤ 2 * (z.im * (n : ℝ)) := by nlinarith
        have hmul_le := mul_le_mul_of_nonneg_left hsum_le hpi.le
        have hrew1 : -(Real.pi / (N : ℝ)) * (n : ℝ) + -(Real.pi / (N : ℝ)) * z.im =
            -(Real.pi / (N : ℝ) * ((n : ℝ) + z.im)) := by ring
        have hrew2 : -(2 * Real.pi / (N : ℝ)) * (z.im * (n : ℝ)) =
            -(Real.pi / (N : ℝ) * (2 * (z.im * (n : ℝ)))) := by ring
        rw [hrew1, hrew2]; linarith
    calc ‖∑' n : ℕ, _‖
        ≤ ∑' n : ℕ, B * ((n : ℝ) * Real.exp (-(Real.pi / (N : ℝ)) * (n : ℝ))) *
            Real.exp (-(Real.pi / (N : ℝ)) * z.im) :=
          (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
            hdom_s)).trans
            (Summable.tsum_le_tsum hterm
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom_s) hdom_s)
      _ = C * Real.exp (-(Real.pi / (N : ℝ)) * z.im) := by
          rw [tsum_mul_right, tsum_mul_left]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun z : UpperHalfPlane => C * Real.exp (-(Real.pi / (N : ℝ)) * z.im))
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop]
    exact ⟨1, fun _ hy z hz => htail z (hz ▸ hy)⟩
  · have ht : Tendsto (fun y : ℝ => C * Real.exp (-(Real.pi / (N : ℝ)) * y))
        atTop (nhds 0) := by
      simpa using (tendsto_exp_neg_mul_atTop hα1).const_mul C
    exact ht.comp Filter.tendsto_comap

private lemma eisenGen_slash_T {N : ℕ} (hN : 0 < N) (ϕ : ZMod N × ZMod N → ℂ) :
    map (1 : ℤ) (mGL mT)
      (eisGen N ϕ) = eisGen N (actPhi N mT ϕ) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hsum_shift : ∀ (u : ZMod N) (f : ZMod N → ℂ),
      ∑ r ∈ range N, f ((r : ZMod N) - u) = ∑ r ∈ range N, f (r : ZMod N) := by
    intro u f
    have h1 : ∀ g : ZMod N → ℂ, ∑ r ∈ range N, g (r : ZMod N) = ∑ x : ZMod N, g x := fun g =>
      sum_bij (fun r _ => (r : ZMod N)) (fun _ _ => mem_univ _)
        (fun a ha b hb h => by
          have hv := congr_arg ZMod.val h
          rwa [val_natCast_of_lt (mem_range.mp ha), val_natCast_of_lt (mem_range.mp hb)] at hv)
        (fun x _ => ⟨x.val, mem_range.mpr (val_lt x), natCast_zmod_val x⟩)
        (fun _ _ => rfl)
    rw [h1 (fun x => f (x - u)), h1 f]
    exact Equiv.sum_comp (Equiv.subRight u) f
  have hfour_T : ∀ m k : ℕ, phiF2 N (actPhi N mT ϕ) m k =
        phiF2 N ϕ m k * zetaN N ^ (m * k) := fun m k => by
    have hact : ∀ r : ℕ, actPhi N mT ϕ ((m : ZMod N), (r : ZMod N)) =
        ϕ ((m : ZMod N), (r : ZMod N) - (m : ZMod N)) := fun r => by
      simp [actPhi, mT, sub_eq_add_neg, add_comm]
    let g : ZMod N → ℂ := fun y => ϕ ((m : ZMod N), y) * zetaN N ^ (k * (y + (m : ZMod N)).val)
    have hl : phiF2 N (actPhi N mT ϕ) m k =
        ∑ r ∈ range N, g ((r : ZMod N) - (m : ZMod N)) := by
      refine sum_congr rfl fun r hr => ?_
      simp only [g, hact r, sub_add_cancel, val_natCast_of_lt (mem_range.mp hr)]
    rw [hl, hsum_shift (m : ZMod N) g, phiF2, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    simp only [g, mul_assoc]; congr 1; rw [mul_comm m k, ← pow_add, ← mul_add]
    exact zetaN_zmod_periodic hN.ne' k (by simp)
  ext z
  rw [sl_app]
  have hden : ((mT.1 1 0 : ℂ) * (z : ℂ) + (mT.1 1 1 : ℂ)) ^ (-1 : ℤ) = 1 := by simp [mT]
  have hTz : ((mT • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    have h1 := congr_arg (fun u : ℍ => (u : ℂ))
      (modular_T_zpow_smul z 1)
    simpa [coe_vadd, add_comm] using h1
  rw [hden, mul_one, eisGen, eisGen, hTz]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [eisCoeff, ↓reduceIte]
    have hexp0 : cexp
        ((2 : ℂ) * (Real.pi : ℂ) * I * ((0 : ℕ) : ℂ) * ((z : ℂ) + 1) / (N : ℂ)) = 1 := by simp
    have hexp0' : cexp
        ((2 : ℂ) * (Real.pi : ℂ) * I * ((0 : ℕ) : ℂ) * (z : ℂ) / (N : ℂ)) = 1 := by simp
    rw [hexp0, hexp0', mul_one, mul_one]; congr 1
    · simp only [eisC0]
      congr 1; refine sum_congr rfl fun r _ => ?_
      rw [hfour_T 0 r, zero_mul, pow_zero, mul_one]
    · simp only [eisB1]
      congr 1; refine sum_congr rfl fun u _ => ?_
      congr 1
      have : ∀ r : ℕ, actPhi N mT ϕ ((u : ZMod N), (r : ZMod N)) =
          ϕ ((u : ZMod N), (r : ZMod N) - (u : ZMod N)) := fun r => by
        simp [actPhi, mT, sub_eq_add_neg, add_comm]
      simp_rw [this]
      exact (hsum_shift (u : ZMod N) (fun y => ϕ ((u : ZMod N), y))).symm
  · have hexp : cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (n : ℂ) * ((z : ℂ) + 1) / (N : ℂ)) =
        zetaN N ^ n * cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (n : ℂ) * (z : ℂ) / (N : ℂ)) := by
      simp only [zetaN, ← exp_nat_mul, ← exp_add]; congr 1; ring
    rw [hexp, ← mul_assoc]; congr 1; simp only [eisCoeff, if_neg hn0, sum_mul, mul_assoc]; congr 1
    refine sum_congr rfl fun m hm => ?_
    rw [hfour_T m (n / m), Nat.mul_div_cancel' (dvd_of_mem_divisors hm)]

private lemma cot_rat_eq_fourier {N s : ℕ} (hN : 2 ≤ N) (hs1 : 1 ≤ s) (hsN : s < N) :
    ↑Real.pi * cot (↑Real.pi * ((s : ℂ) / (N : ℂ))) = ↑Real.pi * I + ((2 : ℂ) * (Real.pi : ℂ) * I
      / (N : ℂ)) *
          ∑ r ∈ Ico 1 N, (r : ℂ) * zetaN N ^ (r * s) := by
  let x : ℂ := zetaN N ^ s
  have hx_eq : cexp ((2 : ℂ) * (Real.pi : ℂ) * I * ((s : ℂ) / (N : ℂ))) = x := by
    simp only [x, zetaN, ← exp_nat_mul]; congr 1; ring
  have hxN : x ^ N = 1 := by
    dsimp only [x]; rw [← pow_mul, mul_comm s N, pow_mul, zetaN_pow_self N (by omega), one_pow]
  have hx1 : x ≠ 1 := by
    intro h1
    have h0 : cexp ((2 : ℂ) * (Real.pi : ℂ) * I * ((s : ℂ) / (N : ℂ))) =
        cexp 0 := by rw [hx_eq, h1, exp_zero]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp h0
    simp only [zero_add] at hk
    have h2pi : (2 : ℂ) * ↑Real.pi * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
        I_ne_zero
    have hs_eq : (s : ℂ) / (N : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hk)
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsZ : (s : ℤ) = k * (N : ℤ) := by
      have hc : (s : ℂ) = (k : ℂ) * (N : ℂ) := (div_eq_iff hNne).mp hs_eq
      exact_mod_cast hc
    have hdvd : (N : ℤ) ∣ (s : ℤ) := ⟨k, by linarith⟩
    exact Nat.not_dvd_of_pos_of_lt hs1 hsN (Int.natCast_dvd_natCast.mp hdvd)
  have hgeom : ∑ r ∈ range N, x ^ r = 0 := by rw [geom_sum_eq hx1, hxN, sub_self, zero_div]
  have hderiv_sum : (x - 1) * ∑ r ∈ Ico 1 N, (r : ℂ) * x ^ r = (N : ℂ) := by
    have hrange : ∑ r ∈ Ico 1 N, (r : ℂ) * x ^ r =
        ∑ r ∈ range N, (r : ℂ) * x ^ r := by
      have h0 : range N = insert 0 (Ico 1 N) := by
        ext r; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [h0, sum_insert (by simp)]; simp
    rw [hrange]
    have htel : ∀ M : ℕ, (x - 1) * ∑ r ∈ range M, (r : ℂ) * x ^ r =
        (M : ℂ) * x ^ M - ∑ r ∈ range M, x ^ (r + 1) := fun M => by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [sum_range_succ, mul_add, ih, sum_range_succ]; push_cast; ring
    rw [htel N, hxN, mul_one]
    have hsh : ∑ r ∈ range N, x ^ (r + 1) = x * ∑ r ∈ range N, x ^ r := by
      rw [mul_sum]; exact sum_congr rfl fun r _ => by rw [pow_succ']
    rw [hsh, hgeom, mul_zero, sub_zero]
  have hx_sub : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have h1_sub : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_pow : ∑ r ∈ Ico 1 N, (r : ℂ) * zetaN N ^ (r * s) = ∑ r ∈ Ico 1 N, (r : ℂ) * x ^ r :=
    sum_congr rfl fun r _ => by simp only [x, ← pow_mul, mul_comm s r]
  rw [Complex.cot_pi_eq_exp_ratio, hx_eq, hsum_pow]
  have hinv : (∑ r ∈ Ico 1 N, (r : ℂ) * x ^ r) / (N : ℂ) = 1 / (x - 1) := by
    rw [div_eq_div_iff hNne hx_sub]; linear_combination hderiv_sum
  have hrew : ((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) * ∑ r ∈ Ico 1 N, (r : ℂ) * x ^ r =
      (2 : ℂ) * (Real.pi : ℂ) * I * (1 / (x - 1)) := by
    rw [← hinv]; ring
  rw [hrew]
  have hI : I ≠ 0 := I_ne_zero
  have hdenI : I * (1 - x) ≠ 0 := mul_ne_zero hI h1_sub
  have hrat : (x + 1) / (I * (1 - x)) =
      I + 2 * I * (1 / (x - 1)) := by
    rw [div_eq_iff hdenI]
    have h1x : (1 - x) * (1 / (x - 1)) = -1 := by
      rw [show 1 - x = -(x - 1) by ring, neg_mul, mul_one_div_cancel hx_sub]
    calc x + 1 = -(1 - x) - 2 * (-1) := by ring
      _ = I ^ 2 * (1 - x) + 2 * I ^ 2 * ((1 - x) * (1 / (x - 1))) := by
          rw [I_sq, h1x]; ring
      _ = (I + 2 * I * (1 / (x - 1))) * (I * (1 - x)) := by ring
  rw [hrat]; ring

private noncomputable def blockSum (N : ℕ) (ϕ : ZMod N × ZMod N → ℂ)
    (z : ℍ) (m a : ℤ) : ℂ :=
  ∑ u ∈ range N, ∑ r ∈ range N, if m = 0 ∧ a = 0 ∧ u = 0 ∧ r = 0 then 0
    else ϕ ((u : ZMod N), (r : ZMod N)) /
      ((((m * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ)) + (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)))

private lemma phiF2_double_tsum (F : ℕ → ℕ → ℂ) {qN : ℂ}
    (hs : Summable (fun p : ℕ × ℕ => F (p.1 + 1) (p.2 + 1) * qN ^ ((p.1 + 1) * (p.2 + 1)))) :
    (∑' n : ℕ, if n = 0 then (0 : ℂ) else (∑ m ∈ divisors n, F m (n / m)) * qN ^ n) =
      ∑' p : ℕ × ℕ, F (p.1 + 1) (p.2 + 1) * qN ^ ((p.1 + 1) * (p.2 + 1)) := by
  let gD : ℕ × ℕ → ℂ := fun p => F (p.1 + 1) (p.2 + 1) * qN ^ ((p.1 + 1) * (p.2 + 1))
  let eF := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1))
  have hsF : Summable (gD ∘ eF) := eF.summable_iff.mpr hs
  rw [← eF.tsum_eq gD, show (fun c => gD (eF c)) = gD ∘ eF from rfl,
    Summable.tsum_sigma' (fun _ => hsF.comp_injective sigma_mk_injective) hsF]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · have : IsEmpty {p : ℕ × ℕ // (p.1 + 1) * (p.2 + 1) = 0} :=
      ⟨fun ⟨⟨a, b⟩, h⟩ => Nat.mul_ne_zero a.succ_ne_zero b.succ_ne_zero h⟩
    simp
  · rw [if_neg hn0]
    let e : {p : ℕ × ℕ // (p.1 + 1) * (p.2 + 1) = n} ≃ {m : ℕ // m ∈ divisors n} :=
      { toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨a + 1, mem_divisors.mpr ⟨⟨b + 1, h.symm⟩, hn0⟩⟩
        invFun := fun ⟨m, hm⟩ => ⟨(m - 1, n / m - 1), by
          have h1 := pos_of_mem_divisors hm; have hd := dvd_of_mem_divisors hm
          have h2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd) h1
          rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2, Nat.mul_div_cancel' hd]⟩
        left_inv := fun ⟨⟨a, b⟩, hp⟩ => Subtype.ext (Prod.ext (by simp) (by
          dsimp only; rw [show n / (a + 1) = b + 1 by
            rw [← hp]; exact mul_div_cancel_left _ a.succ_pos]; simp))
        right_inv := fun ⟨m, hm⟩ => Subtype.ext (Nat.sub_add_cancel (pos_of_mem_divisors hm)) }
    rw [sum_mul, ← Finset.sum_attach (divisors n) (fun m => F m (n / m) * qN ^ n),
      ← e.symm.tsum_eq, tsum_fintype]
    refine sum_congr rfl fun ⟨m, hm⟩ _ => ?_
    change F m (n / m) * qN ^ n = gD (m - 1, n / m - 1); dsimp only [gD]
    have h1 := pos_of_mem_divisors hm; have hd := dvd_of_mem_divisors hm
    have h2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd) h1
    rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2, Nat.mul_div_cancel' hd]

private lemma phiF2_double_summ (F : ℕ → ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hfour : ∀ m k, ‖F m k‖ ≤ M) {qN : ℂ} (hq : ‖qN‖ < 1) :
    Summable (fun p : ℕ × ℕ => F (p.1 + 1) (p.2 + 1) * qN ^ ((p.1 + 1) * (p.2 + 1))) := by
  have hq0 := norm_nonneg qN
  have hg := summable_geometric_of_lt_one hq0 hq
  refine Summable.of_norm_bounded
    ((hg.mul_of_nonneg hg (fun _ => pow_nonneg hq0 _) (fun _ => pow_nonneg hq0 _)).mul_left M)
    fun p => ?_
  rw [norm_mul, norm_pow, ← pow_add]
  exact mul_le_mul (hfour _ _) (pow_le_pow_of_le_one hq0 hq.le (by nlinarith))
    (pow_nonneg hq0 _) hM

private lemma eisenGen_double_sum {N : ℕ} (hN : 2 ≤ N) (ϕ : ZMod N × ZMod N → ℂ) (z : ℍ) :
    let qN : ℂ := cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ) / (N : ℂ))
    let posSeries : ℕ → ℂ := fun d => -((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) *
        ∑' k : ℕ, phiF2 N ϕ d (k + 1) * qN ^ (d * (k + 1))
    Summable (fun a : ℕ => posSeries (a + 1)) ∧
      eisC0 N ϕ + (2 : ℂ) * (∑' a : ℕ, posSeries (a + 1)) = eisGen N ϕ z - eisB1 N ϕ := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro qN posSeries
  have hqN_lt : ‖qN‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]
    have hqre : (2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ) / (N : ℂ) =
        ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    have hre : ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ) / (N : ℂ)).re = -(2 * Real.pi * z.im / (N :
      ℝ)) := by
      rw [hqre, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.I_mul_re]
      change _ = -(2 * Real.pi * (z : ℂ).im / (N : ℝ)); ring
    rw [hre]; linarith [div_pos (mul_pos (mul_pos two_pos Real.pi_pos) z.im_pos) hNpos]
  obtain ⟨M, hM, hfour⟩ := phiFourier2_bound N ϕ
  have hds := phiF2_double_summ (phiF2 N ϕ) hM hfour hqN_lt
  refine ⟨(summable_tsum_fst hds).mul_left (-((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ))), ?_⟩
  have h1 : (∑' a : ℕ, posSeries (a + 1)) = -((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) *
      ∑' p : ℕ × ℕ, phiF2 N ϕ (p.1 + 1) (p.2 + 1) * qN ^ ((p.1 + 1) * (p.2 + 1)) := by
    dsimp only [posSeries]; rw [tsum_mul_left]; congr 1
    exact (hds.tsum_prod' fun a =>
      (hds.comp_injective (Prod.mk_right_injective a)).congr fun _ => rfl).symm
  rw [h1, ← phiF2_double_tsum (phiF2 N ϕ) hds]
  have heis := eisenGen_summable (by omega : 0 < N) ϕ z.im_pos
  have hqk : ∀ k : ℕ, cexp
      ((2 : ℂ) * (Real.pi : ℂ) * I * ((k + 1 : ℕ) : ℂ) * (z : ℂ) / (N : ℂ)) = qN ^ (k + 1) :=
    fun k => by simp only [qN, ← exp_nat_mul]; congr 1; ring
  have hsumm_k : Summable (fun k : ℕ =>
      (∑ m ∈ divisors (k + 1), phiF2 N ϕ m ((k + 1) / m)) * qN ^ (k + 1)) := by
    have hne4 : -((4 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero,
      I_ne_zero, hNne]
    refine ((heis.comp_injective Nat.succ_injective).mul_left
      (-((4 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)))⁻¹).congr fun k => ?_
    dsimp only [comp_apply, eisCoeff]
    rw [if_neg (Nat.succ_ne_zero k), hqk k, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne4,
      one_mul]
  have hsumm_n : Summable (fun n : ℕ => if n = 0 then (0 : ℂ)
      else (∑ m ∈ divisors n, phiF2 N ϕ m (n / m)) * qN ^ n) := by
    rw [← summable_nat_add_iff 1]
    exact hsumm_k.congr fun k => by rw [if_neg (Nat.succ_ne_zero k)]
  rw [eisGen, heis.tsum_eq_zero_add, hsumm_n.tsum_eq_zero_add]
  have h0e : eisCoeff N ϕ 0 * cexp ((2 : ℂ) * (Real.pi : ℂ) * I * ((0 : ℕ) : ℂ) * (z : ℂ) / (N :
    ℂ)) =
      eisC0 N ϕ + eisB1 N ϕ := by simp [eisCoeff]
  rw [h0e, if_pos rfl, zero_add]
  have htail : (2 : ℂ) * (-((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) * ∑' k : ℕ, (if k + 1 = 0 then
    (0 : ℂ)
        else (∑ m ∈ divisors (k + 1), phiF2 N ϕ m ((k + 1) / m)) * qN ^ (k + 1))) =
      ∑' k : ℕ, eisCoeff N ϕ (k + 1) *
        cexp ((2 : ℂ) * (Real.pi : ℂ) * I * ((k + 1 : ℕ) : ℂ) * (z : ℂ) / (N : ℂ)) := by
    rw [← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp only [eisCoeff]
    rw [if_neg (Nat.succ_ne_zero k), if_neg (Nat.succ_ne_zero k), hqk k]; ring
  rw [htail]; ring

private lemma blockSum_row_eval {N : ℕ} (hN : 2 ≤ N) {ϕ : ZMod N × ZMod N → ℂ}
    (hϕ : IsOddPhi N ϕ) (z : ℍ) :
    ∃ rowLim : ℤ → ℂ, (∀ m : ℤ, SymZ (fun a : ℤ => blockSum N ϕ z m a) (rowLim m)) ∧
      SymZ rowLim (eisGen N ϕ z - eisB1 N ϕ) := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let cellLim : ℤ → ℕ → ℕ → ℂ := fun m u r => if m = 0 ∧ u = 0 ∧ r = 0 then 0
    else ϕ ((u : ZMod N), (r : ZMod N)) * (1 / (N : ℂ)) * (↑Real.pi * cot (↑Real.pi *
        (((((m * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ)) + (r : ℂ)) / (N : ℂ))))
  let rowLim : ℤ → ℂ := fun m => ∑ u ∈ range N, ∑ r ∈ range N, cellLim m u r
  have hrow : ∀ m : ℤ, SymZ (fun a : ℤ => blockSum N ϕ z m a) (rowLim m) := by
    intro m
    refine hasSymZSum_finset_sum (range N) fun u hu =>
      hasSymZSum_finset_sum (range N) fun r hr => ?_
    have huN : u < N := mem_range.mp hu
    have hrN : r < N := mem_range.mp hr
    by_cases h0 : m = 0 ∧ u = 0 ∧ r = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      rw [show cellLim 0 0 0 = 0 by simp [cellLim], SymZ]
      exact tendsto_const_nhds.congr fun K => by
        dsimp only [symZSum]; symm
        rw [if_pos ⟨rfl, rfl, rfl, rfl⟩, zero_add]
        exact sum_eq_zero fun k _ => by simp [oddPhi_zero_zero hϕ]
    · simp only [cellLim, if_neg h0]
      let x : ℂ := ((((m * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ)) + (r : ℂ)) / (N : ℂ)
      have hx_ne : ∀ a : ℤ, x + (a : ℂ) ≠ 0 := by
        intro a ha
        have hmul : (((m * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ)) +
            (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)) = 0 := by
          have := congr_arg (· * (N : ℂ)) ha
          simp only [x, add_mul, div_mul_cancel₀ _ hNne, zero_mul] at this
          push_cast at this ⊢; linear_combination this
        by_cases hmu : m * (N : ℤ) + (u : ℤ) = 0
        · have hm0 : m = 0 := by
            by_contra hmn
            have hge : (N : ℤ) ≤ |m * (N : ℤ)| := by
              rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ N)]
              exact le_mul_of_one_le_left (by omega) (Int.one_le_abs hmn)
            rcases le_or_gt 0 m with hmp | hmn'
            · rw [abs_of_nonneg (mul_nonneg hmp (by omega))] at hge; omega
            · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hmn'.le (by omega))] at hge; omega
          have hu0 : u = 0 := by subst hm0; omega
          have hr_pos : 0 < r := by omega
          simp only [hmu, Int.cast_zero, zero_mul, zero_add] at hmul
          have har : a * (N : ℤ) + (r : ℤ) = 0 := by exact_mod_cast hmul
          have : (a * (N : ℤ) + (r : ℤ)) % (N : ℤ) = 0 := by rw [har]; simp
          rw [Int.add_comm, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (by omega) (by omega)] at this
          omega
        · have him := congr_arg Complex.im hmul
          simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at him
          exact mul_ne_zero (Int.cast_ne_zero.mpr hmu) z.im_pos.ne' him
      have h1 := hasSymZSum_const_mul (ϕ ((u : ZMod N), (r : ZMod N)) * (1 / (N : ℂ)))
        (hasSymZSum_inv_add hx_ne)
      have hfn : (fun a : ℤ => if m = 0 ∧ a = 0 ∧ u = 0 ∧ r = 0 then (0 : ℂ)
          else ϕ ((u : ZMod N), (r : ZMod N)) / ((((m * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ)) +
              (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)))) =
          fun a : ℤ =>
            ϕ ((u : ZMod N), (r : ZMod N)) * (1 / (N : ℂ)) * (1 / (x + (a : ℂ))) := by
        ext a
        have hn0 : ¬ (m = 0 ∧ a = 0 ∧ u = 0 ∧ r = 0) := fun ⟨h1, _, h3, h4⟩ => h0 ⟨h1, h3, h4⟩
        rw [if_neg hn0]; simp only [x]; push_cast; field_simp
        exact congr_arg (ϕ ((u : ZMod N), (r : ZMod N)) / ·) (by ring)
      rw [hfn]; exact h1
  let qN : ℂ := cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ) / (N : ℂ))
  have hqN_lt : ‖qN‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]
    have hre : ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ) / (N : ℂ)).re =
        -(2 * Real.pi * z.im / (N : ℝ)) := by
      have hqre : (2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ) / (N : ℂ) =
          ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
      rw [hqre, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.I_mul_re]
      change _ = -(2 * Real.pi * (z : ℂ).im / (N : ℝ)); ring
    rw [hre]; linarith [div_pos (mul_pos (mul_pos two_pos Real.pi_pos) z.im_pos) hNpos]
  let posSeries : ℕ → ℂ := fun d => -((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) *
      ∑' k : ℕ, phiF2 N ϕ d (k + 1) * qN ^ (d * (k + 1))
  have hcot_pos : ∀ (d : ℕ), 1 ≤ d → ∀ r : ℕ,
      ↑Real.pi * cot (↑Real.pi * (((d : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ))) = -↑Real.pi * I - 2 *
        ↑Real.pi * I *
            ∑' k : ℕ, zetaN N ^ ((k + 1) * r) * qN ^ (d * (k + 1)) := by
    intro d hd r
    have him : 0 < (((d : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ)).im := by
      have : (((d : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ)).im = (d : ℝ) * z.im / (N : ℝ) := by
        rw [← ofReal_natCast N, div_ofReal_im]; simp
      rw [this]; exact div_pos (mul_pos (Nat.cast_pos.mpr hd) z.im_pos) hNpos
    let w : ℍ := ⟨_, him⟩
    have hq := pi_mul_cot_pi_q_exp w
    have hgeom : Summable (fun n : ℕ => cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (w : ℂ)) ^ n) :=
      summable_geometric_of_norm_lt_one (UpperHalfPlane.norm_exp_two_pi_I_lt_one w)
    rw [hgeom.tsum_eq_zero_add, pow_zero] at hq
    have hterm : ∀ k : ℕ, cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (w : ℂ)) ^ (k + 1) =
          zetaN N ^ ((k + 1) * r) * qN ^ (d * (k + 1)) := fun k => by
      simp only [w, zetaN, qN, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    simp_rw [hterm] at hq; change ↑Real.pi * cot (↑Real.pi * (w : ℂ)) = _; rw [hq]; ring
  have hrow_pos_block : ∀ (d : ℕ), 1 ≤ d →
      ∑ r ∈ range N, ϕ ((d : ZMod N), (r : ZMod N)) * (1 / (N : ℂ)) * (↑Real.pi * cot (↑Real.pi *
          (((d : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ)))) =
      (-(↑Real.pi * I / (N : ℂ)) *
        ∑ r ∈ range N, ϕ ((d : ZMod N), (r : ZMod N))) + posSeries d := by
    intro d hd
    have hsumm_r : ∀ r : ℕ, Summable (fun k : ℕ => ϕ ((d : ZMod N), (r : ZMod N)) *
          (zetaN N ^ ((k + 1) * r) * qN ^ (d * (k + 1)))) := fun r => by
      have hqd : ‖qN ^ d‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqN_lt (by omega)
      refine Summable.of_norm_bounded
        (g := fun k : ℕ => ‖ϕ ((d : ZMod N), (r : ZMod N))‖ * ‖qN ^ d‖ ^ (k + 1))
        (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _)
          hqd)).mul_left _)
        fun k => ?_
      have hzn : ‖zetaN N‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one (zetaN_pow_self N (by omega)) (by omega)
      rw [norm_mul, norm_mul, norm_pow, hzn, one_pow, one_mul, pow_mul, norm_pow]
    have hexp : ∀ r ∈ range N, ϕ ((d : ZMod N), (r : ZMod N)) * (1 / (N : ℂ)) *
          (↑Real.pi * cot (↑Real.pi * (((d : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ)))) =
        (-(↑Real.pi * I / (N : ℂ)) * ϕ ((d : ZMod N), (r : ZMod N))) +
        (-((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) * ∑' k : ℕ, ϕ ((d : ZMod N), (r : ZMod N)) *
            (zetaN N ^ ((k + 1) * r) * qN ^ (d * (k + 1)))) := fun r _ => by
      rw [hcot_pos d hd r, tsum_mul_left]; ring
    rw [sum_congr rfl hexp, sum_add_distrib, ← mul_sum, ← mul_sum]
    congr 1; simp only [posSeries]; congr 1
    rw [← Summable.tsum_finsetSum fun r _ => hsumm_r r]
    refine tsum_congr fun k => ?_
    simp only [phiF2, sum_mul, mul_assoc]
  have hrow_neg_block : ∀ (d : ℕ), 1 ≤ d →
      ∑ r ∈ range N, ϕ ((-(d : ZMod N)), (r : ZMod N)) * (1 / (N : ℂ)) * (↑Real.pi * cot (↑Real.pi
        *
          ((-(d : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ)))) =
      (-(↑Real.pi * I / (N : ℂ)) *
        ∑ r ∈ range N, ϕ ((d : ZMod N), (r : ZMod N))) + posSeries d := by
    intro d hd
    have hterm : ∀ r ∈ range N, ϕ ((-(d : ZMod N)), (r : ZMod N)) * (1 / (N : ℂ)) *
          (↑Real.pi * cot (↑Real.pi * ((-(d : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ)))) =
        ϕ ((d : ZMod N), (-(r : ZMod N))) * (1 / (N : ℂ)) * (↑Real.pi * cot (↑Real.pi *
            (((d : ℂ) * (z : ℂ) + ((-(r : ZMod N)).val : ℂ)) / (N : ℂ)))) := by
      intro r hr
      have hrN : r < N := mem_range.mp hr
      have hodd : ϕ (-(d : ZMod N), (r : ZMod N)) = -ϕ ((d : ZMod N), -(r : ZMod N)) := by
        simpa only [neg_neg] using hϕ (d : ZMod N) (-(r : ZMod N))
      rw [hodd]
      have hval : (-(r : ZMod N)).val = if r = 0 then 0 else N - r := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · have heq : -(r : ZMod N) = ((N - r : ℕ) : ZMod N) := by
            rw [Nat.cast_sub hrN.le, natCast_self, zero_sub]
          rw [if_neg hr0, heq, val_natCast_of_lt (by omega)]
      have hcot : cot (↑Real.pi * ((-(d : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ))) = -cot (↑Real.pi *
            (((d : ℂ) * (z : ℂ) + ((-(r : ZMod N)).val : ℂ)) / (N : ℂ))) := by
        rw [hval]
        rcases eq_or_ne r 0 with rfl | hr0
        · simp only [↓reduceIte, Nat.cast_zero, add_zero]
          rw [show ↑Real.pi * (-(d : ℂ) * (z : ℂ) / (N : ℂ)) =
            -(↑Real.pi * ((d : ℂ) * (z : ℂ) / (N : ℂ))) by ring, complex_cot_neg]
        · rw [if_neg hr0, Nat.cast_sub hrN.le]
          have harg : ↑Real.pi * ((-(d : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ)) =
              -(↑Real.pi * (((d : ℂ) * (z : ℂ) + ((N : ℂ) - (r : ℂ))) / (N : ℂ))) +
                ↑Real.pi := by field_simp; ring
          rw [harg]
          have hper : ∀ w : ℂ, cot (w + ↑Real.pi) = cot w := fun w => by
            simp [Complex.cot_eq_cos_div_sin, Complex.cos_add_pi, Complex.sin_add_pi,
              neg_div_neg_eq]
          rw [hper, complex_cot_neg]
      rw [hcot]; ring
    rw [sum_congr rfl hterm, ← hrow_pos_block d hd]
    refine sum_bij (fun r _ => (-(r : ZMod N)).val)
      (fun _ _ => mem_range.mpr (val_lt _))
      (fun a ha b hb h => by
        have h1 : -(a : ZMod N) = -(b : ZMod N) := by
          rw [← natCast_zmod_val (-(a : ZMod N)), h, natCast_zmod_val]
        have h2 := congr_arg ZMod.val (neg_inj.mp h1)
        rwa [val_natCast_of_lt (mem_range.mp ha), val_natCast_of_lt (mem_range.mp hb)] at h2)
      (fun b hb => ⟨(-(b : ZMod N)).val, mem_range.mpr (val_lt _), by
        rw [natCast_zmod_val, neg_neg, val_natCast_of_lt (mem_range.mp hb)]⟩)
      (fun r _ => by simp only [natCast_zmod_val])
  have hsum_phi0 : ∑ r ∈ range N, ϕ (0, (r : ZMod N)) = 0 := by
    have h1 : ∑ r ∈ range N, ϕ (0, (r : ZMod N)) = ∑ y : ZMod N, ϕ (0, y) :=
      sum_bij (fun r _ => (r : ZMod N)) (fun _ _ => mem_univ _)
        (fun a ha b hb h => by
          have hv := congr_arg ZMod.val h
          rwa [val_natCast_of_lt (mem_range.mp ha), val_natCast_of_lt (mem_range.mp hb)] at hv)
        (fun y _ => ⟨y.val, mem_range.mpr (val_lt y), natCast_zmod_val y⟩)
        (fun _ _ => rfl)
    rw [h1]
    have hn : ∑ y : ZMod N, ϕ (0, y) = -(∑ y : ZMod N, ϕ (0, y)) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod N)) (fun y => ϕ (0, y))]
      rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl fun y _ => by simpa using hϕ 0 y
    exact mul_left_cancel₀ two_ne_zero (by linear_combination hn)
  have hrow0 : rowLim 0 = eisC0 N ϕ + ∑ u ∈ Ico 1 N, posSeries u := by
    have hrange : range N = insert 0 (Ico 1 N) := by
      ext u; simp only [mem_range, mem_insert, mem_Ico]; omega
    simp only [rowLim]; rw [hrange, sum_insert (by simp)]
    have hu0 : ∑ r ∈ range N, cellLim 0 0 r = eisC0 N ϕ := by
      rw [hrange, sum_insert (by simp)]
      have h00 : cellLim 0 0 0 = 0 := by simp [cellLim]
      rw [h00, zero_add]
      have hterm : ∀ s ∈ Ico 1 N, cellLim 0 0 s = ((↑Real.pi * I / (N : ℂ)) * ϕ (0, (s : ZMod N)))
        +
          (((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) * ∑ r ∈ Ico 1 N, ((r : ℂ) / (N : ℂ)) *
              (ϕ (0, (s : ZMod N)) * zetaN N ^ (r * s))) := fun s hs => by
        have hs1 := (mem_Ico.mp hs).1
        have hsN := (mem_Ico.mp hs).2
        have hne : ¬ ((0 : ℤ) = 0 ∧ 0 = 0 ∧ s = 0) := by omega
        have hc0 : cellLim 0 0 s = ϕ (0, (s : ZMod N)) * (1 / (N : ℂ)) *
            (↑Real.pi * cot (↑Real.pi * ((s : ℂ) / (N : ℂ)))) := by
          simp [cellLim, if_neg hne]
        rw [hc0, cot_rat_eq_fourier hN hs1 hsN, mul_sum, mul_sum]; ring_nf
        simp only [mul_sum]; congr 1
        refine sum_congr rfl fun r _ => by ring
      rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum]
      have hs0 : ∑ s ∈ Ico 1 N, ϕ (0, (s : ZMod N)) = 0 := by
        rw [hrange, sum_insert (by simp), Nat.cast_zero, oddPhi_zero_zero hϕ,
          zero_add] at hsum_phi0
        exact hsum_phi0
      rw [hs0, mul_zero, zero_add, sum_comm]; simp only [eisC0, phiF2]
      congr 1; refine sum_congr rfl fun r _ => ?_
      rw [← mul_sum]; congr 1; rw [hrange, sum_insert (by simp)]; simp [oddPhi_zero_zero hϕ]
    have hu_pos : ∑ u ∈ Ico 1 N, ∑ r ∈ range N, cellLim 0 u r =
        ∑ u ∈ Ico 1 N, posSeries u := by
      have hterm : ∀ u ∈ Ico 1 N, ∑ r ∈ range N, cellLim 0 u r = (-(↑Real.pi * I / (N : ℂ)) *
            ∑ r ∈ range N, ϕ ((u : ZMod N), (r : ZMod N))) + posSeries u := fun u hu => by
        have hu1 := (mem_Ico.mp hu).1
        have hne : ∀ r, ¬ ((0 : ℤ) = 0 ∧ u = 0 ∧ r = 0) := fun _ h => by omega
        have hcu : ∀ r, cellLim 0 u r = ϕ ((u : ZMod N), (r : ZMod N)) * (1 / (N : ℂ)) *
            (↑Real.pi * cot (↑Real.pi *
              (((u : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ)))) := fun r => by
          simp [cellLim, if_neg (hne r)]
        simp_rw [hcu]; exact hrow_pos_block u hu1
      rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum]
      have hall := oddPhi_sum_all_zero hϕ
      have h0not : 0 ∉ Ico 1 N := by simp
      have hsplit_all :
          (∑ u ∈ range N, ∑ r ∈ range N, ϕ ((u : ZMod N), (r : ZMod N))) =
            (∑ r ∈ range N, ϕ (0, (r : ZMod N))) +
              ∑ u ∈ Ico 1 N, ∑ r ∈ range N, ϕ ((u : ZMod N), (r : ZMod N)) := by
        have hsp : ∀ G : ℕ → ℂ, ∑ u ∈ range N, G u =
            G 0 + ∑ u ∈ Ico 1 N, G u := fun G => by
          rw [hrange, sum_insert h0not]
        rw [hsp, Nat.cast_zero]
      rw [hsplit_all, hsum_phi0, zero_add] at hall; rw [hall, mul_zero, zero_add]
    rw [← hrange, hu0, hu_pos]
  have hrow_pair : ∀ k : ℕ, rowLim ((k : ℤ) + 1) + rowLim (-((k : ℤ) + 1)) =
        (∑ u ∈ range N, posSeries ((k + 1) * N + u)) +
        (posSeries ((k + 1) * N) + ∑ u ∈ Ico 1 N, posSeries (k * N + u)) := by
    intro k
    have hpos_k : rowLim ((k : ℤ) + 1) =
        ∑ u ∈ range N, posSeries ((k + 1) * N + u) := by
      have hterm : ∀ u ∈ range N, ∑ r ∈ range N, cellLim ((k : ℤ) + 1) u r =
            (-(↑Real.pi * I / (N : ℂ)) * ∑ r ∈ range N, ϕ ((u : ZMod N), (r : ZMod N))) +
            posSeries ((k + 1) * N + u) := fun u _ => by
        have hd_pos : 1 ≤ (k + 1) * N + u := by nlinarith
        have hcast : (((((k : ℤ) + 1) * (N : ℤ) + (u : ℤ) : ℤ)) : ℂ) =
            (((k + 1) * N + u : ℕ) : ℂ) := by push_cast; ring
        have hzmod : ((((k + 1) * N + u : ℕ) : ZMod N)) = (u : ZMod N) := by
          rw [Nat.cast_add, Nat.cast_mul, natCast_self, mul_zero, zero_add]
        have hc1 : ∀ r, cellLim ((k : ℤ) + 1) u r =
            ϕ ((u : ZMod N), (r : ZMod N)) * (1 / (N : ℂ)) * (↑Real.pi * cot (↑Real.pi *
                (((((k + 1) * N + u : ℕ) : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ)))) := fun r => by
          have hne : ¬ ((k : ℤ) + 1 = 0 ∧ u = 0 ∧ r = 0) := by omega
          simp only [cellLim, if_neg hne]; rw [hcast]
        simp_rw [hc1]
        simpa only [hzmod] using hrow_pos_block ((k + 1) * N + u) hd_pos
      simp only [rowLim]
      rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum,
        oddPhi_sum_all_zero hϕ, mul_zero, zero_add]
    have hneg_k : rowLim (-((k : ℤ) + 1)) =
        posSeries ((k + 1) * N) + ∑ u ∈ Ico 1 N, posSeries (k * N + u) := by
      have hterm : ∀ u ∈ range N, ∑ r ∈ range N, cellLim (-((k : ℤ) + 1)) u r =
            (-(↑Real.pi * I / (N : ℂ)) *
              ∑ r ∈ range N, ϕ ((((k + 1) * N - u : ℕ) : ZMod N), (r : ZMod N))) +
            posSeries ((k + 1) * N - u) := fun u hu => by
        have huN := mem_range.mp hu
        have hd_pos : 1 ≤ (k + 1) * N - u := by
          have : N ≤ (k + 1) * N := Nat.le_mul_of_pos_left N (by omega); omega
        have hle : u ≤ (k + 1) * N := by
          have : N ≤ (k + 1) * N := Nat.le_mul_of_pos_left N (by omega); omega
        have hcast : (((-((k : ℤ) + 1) * (N : ℤ) + (u : ℤ) : ℤ)) : ℂ) =
            -((((k + 1) * N - u : ℕ) : ℂ)) := by rw [Nat.cast_sub hle]; push_cast; ring
        have hzmod : (u : ZMod N) = -((((k + 1) * N - u : ℕ) : ZMod N)) := by
          rw [Nat.cast_sub hle, Nat.cast_mul, natCast_self, mul_zero, zero_sub, neg_neg]
        have hc2 : ∀ r, cellLim (-((k : ℤ) + 1)) u r =
            ϕ (-(((k + 1) * N - u : ℕ) : ZMod N), (r : ZMod N)) * (1 / (N : ℂ)) *
              (↑Real.pi * cot (↑Real.pi *
                ((-(((k + 1) * N - u : ℕ) : ℂ) * (z : ℂ) + (r : ℂ)) / (N : ℂ)))) := fun r => by
          have hne : ¬ (-((k : ℤ) + 1) = 0 ∧ u = 0 ∧ r = 0) := by omega
          simp only [cellLim, if_neg hne]; rw [hcast, hzmod]
        simp_rw [hc2]; exact hrow_neg_block ((k + 1) * N - u) hd_pos
      simp only [rowLim]; rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum]
      have hrange : range N = insert 0 (Ico 1 N) := by
        ext u; simp only [mem_range, mem_insert, mem_Ico]; omega
      have hzero : ∑ u ∈ range N,
          ∑ r ∈ range N, ϕ ((((k + 1) * N - u : ℕ) : ZMod N), (r : ZMod N)) = 0 := by
        have hsp_z : ∀ G : ℕ → ℂ, ∑ u ∈ range N, G u =
            G 0 + ∑ u ∈ Ico 1 N, G u := fun G => by
          rw [hrange, sum_insert (by simp)]
        rw [← oddPhi_sum_all_zero hϕ, hsp_z (fun u => ∑ r ∈ range N,
            ϕ ((((k + 1) * N - u : ℕ) : ZMod N), (r : ZMod N))),
          hsp_z (fun u => ∑ r ∈ range N, ϕ ((u : ZMod N), (r : ZMod N)))]
        have h0 : (((k + 1) * N - 0 : ℕ) : ZMod N) = 0 := by
          rw [Nat.sub_zero, Nat.cast_mul, natCast_self, mul_zero]
        rw [h0, Nat.cast_zero]
        have hico_eq :
            (∑ u ∈ Ico 1 N, ∑ r ∈ range N, ϕ ((((k + 1) * N - u : ℕ) : ZMod N), (r : ZMod N))) =
            (∑ u ∈ Ico 1 N, ∑ r ∈ range N, ϕ ((u : ZMod N), (r : ZMod N))) :=
          sum_bij (fun u (_ : u ∈ Ico 1 N) => N - u)
            (fun u hu => by
              have h := mem_Ico.mp hu; exact mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun a ha b hb (h : N - a = N - b) => by
              have ha' := mem_Ico.mp ha; have hb' := mem_Ico.mp hb; omega)
            (fun b hb => ⟨N - b, by
              have hb' := mem_Ico.mp hb; exact mem_Ico.mpr ⟨by omega, by omega⟩, by
              have hb' := mem_Ico.mp hb; omega⟩)
            (fun u hu => by
              have hu' := mem_Ico.mp hu
              have heq : (k + 1) * N - u = k * N + (N - u) := by rw [add_mul, one_mul]; omega
              have hz : ((((k + 1) * N - u : ℕ) : ZMod N)) = ((N - u : ℕ) : ZMod N) := by
                rw [heq, Nat.cast_add, Nat.cast_mul, natCast_self, mul_zero, zero_add]
              exact sum_congr rfl fun r _ => by rw [hz])
        rw [hico_eq]
      rw [hzero, mul_zero, zero_add, hrange, sum_insert (by simp), Nat.sub_zero]; congr 1
      refine sum_bij (fun u (_ : u ∈ Ico 1 N) => N - u)
        (fun u hu => by
          have hu' := mem_Ico.mp hu; exact mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb h => by
          have ha' := mem_Ico.mp ha; have hb' := mem_Ico.mp hb; omega)
        (fun b hb => ⟨N - b, by
          have hb' := mem_Ico.mp hb; exact mem_Ico.mpr ⟨by omega, by omega⟩, by
          have hb' := mem_Ico.mp hb; omega⟩)
        (fun u hu => by
          have hu' := mem_Ico.mp hu
          have heq : (k + 1) * N - u = k * N + (N - u) := by rw [add_mul, one_mul]; omega
          exact congr_arg posSeries heq)
    rw [hpos_k, hneg_k]
  have hsym_formula : ∀ K : ℕ, symZSum rowLim K =
      eisC0 N ϕ + (2 : ℂ) * (∑ d ∈ Ico 1 (K * N + 1), posSeries d) +
        ∑ u ∈ Ico 1 N, posSeries (K * N + u) := fun K => by
    induction K with
    | zero => dsimp only [symZSum]; simp [hrow0]
    | succ K ih =>
      dsimp only [symZSum] at ih ⊢; rw [sum_range_succ, ← add_assoc, ih, hrow_pair K]
      have hsplit : Ico 1 ((K + 1) * N + 1) =
          Ico 1 (K * N + 1) ∪ Ico (K * N + 1) ((K + 1) * N + 1) :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by rw [add_mul, one_mul]; omega)).symm
      have hdj : Disjoint (Ico 1 (K * N + 1)) (Ico (K * N + 1) ((K + 1) * N + 1)) :=
        Finset.Ico_disjoint_Ico_consecutive _ _ _
      have hblock : ∑ d ∈ Ico (K * N + 1) ((K + 1) * N + 1), posSeries d =
          (∑ u ∈ Ico 1 N, posSeries (K * N + u)) + posSeries ((K + 1) * N) := by
        have htop : Ico (K * N + 1) ((K + 1) * N + 1) =
            insert ((K + 1) * N) (Ico (K * N + 1) ((K + 1) * N)) := by
          ext d; simp only [mem_Ico, mem_insert]
          have : (K + 1) * N = K * N + N := by ring
          omega
        rw [htop, sum_insert (by simp), add_comm]; congr 1
        refine sum_bij (fun d _ => d - K * N)
          (fun d hd => by
            have := mem_Ico.mp hd
            have : (K + 1) * N = K * N + N := by ring
            exact mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun a ha b hb h => by
            have := mem_Ico.mp ha; have := mem_Ico.mp hb; omega)
          (fun u hu => ⟨K * N + u, by
            have := mem_Ico.mp hu
            have : (K + 1) * N = K * N + N := by ring
            exact mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun d hd => by have := mem_Ico.mp hd; rw [Nat.add_sub_of_le (by omega)])
      have hrange : range N = insert 0 (Ico 1 N) := by
        ext u; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hsplit, Finset.sum_union hdj, hblock, hrange, sum_insert (by simp), add_zero]; ring
  obtain ⟨hpos_summ, h2tsum⟩ := eisenGen_double_sum hN ϕ z
  have hpos_zero : Tendsto (fun d : ℕ => posSeries d) atTop (nhds 0) := by
    have h1 := hpos_summ.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at h1 ⊢
    intro ε hε
    obtain ⟨A, hA⟩ := h1 ε hε
    refine ⟨A + 1, fun d hd => ?_⟩
    have hd1 : d - 1 + 1 = d := by omega
    have hAd := hA (d - 1) (by omega)
    rwa [hd1] at hAd
  refine ⟨rowLim, hrow, ?_⟩
  rw [SymZ, ← h2tsum]
  refine Tendsto.congr (fun K => (hsym_formula K).symm) ?_
  have hpart : Tendsto (fun K : ℕ => ∑ d ∈ Ico 1 (K * N + 1), posSeries d)
      atTop (nhds (∑' a : ℕ, posSeries (a + 1))) := by
    have h1 : ∀ M : ℕ, ∑ d ∈ Ico 1 (M + 1), posSeries d =
        ∑ a ∈ range M, posSeries (a + 1) := fun M =>
      sum_bij (fun d _ => d - 1)
        (fun d hd => by have := mem_Ico.mp hd; exact mem_range.mpr (by omega))
        (fun a ha b hb h => by have := mem_Ico.mp ha; have := mem_Ico.mp hb; omega)
        (fun a ha => ⟨a + 1, mem_Ico.mpr ⟨by omega,
          by have := mem_range.mp ha; omega⟩, by omega⟩)
        (fun d hd => by have := mem_Ico.mp hd; rw [Nat.sub_add_cancel (by omega)])
    simp_rw [h1]
    exact hpos_summ.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (fun K => Nat.le_mul_of_pos_right K (by omega)) Filter.tendsto_id)
  have hrem : Tendsto (fun K : ℕ => ∑ u ∈ Ico 1 N, posSeries (K * N + u))
      atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Ico 1 N) fun u _ =>
      hpos_zero.comp ((Filter.tendsto_add_atTop_nat u).comp
        (Filter.tendsto_atTop_mono (fun K => Nat.le_mul_of_pos_right K (by omega))
          Filter.tendsto_id))
  have htot := ((tendsto_const_nhds (x := eisC0 N ϕ)).add (hpart.const_mul 2)).add hrem
  rwa [add_zero] at htot

private lemma blockSum_rem_summable {N : ℕ} (hN : 2 ≤ N) {ψ : ZMod N × ZMod N → ℂ}
    (hψ : IsOddPhi N ψ) (z : ℍ) :
    let Cψ : ℂ := -(1 / ((N : ℂ) ^ 2)) * ∑ u ∈ range N, ∑ r ∈ range N,
        ψ ((u : ZMod N), (r : ZMod N)) * ((u : ℂ) * (z : ℂ) + (r : ℂ))
    Summable (fun p : ℤ × ℤ => blockSum N ψ z p.1 p.2 - Cψ * g2Term z p.1 p.2) := by
  have : NeZero N := ⟨by omega⟩
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro Cψ
  let rem : ℤ → ℤ → ℂ := fun m a => blockSum N ψ z m a - Cψ * g2Term z m a
  obtain ⟨c, hc, hlb⟩ := lattice_norm_lower_bound z
  let Mψ : ℝ := ∑ u ∈ range N, ∑ r ∈ range N,
    ‖ψ ((u : ZMod N), (r : ZMod N))‖ * ((N : ℝ) * (‖(z : ℂ)‖ + 1)) ^ 2
  let R0 : ℕ := Nat.ceil (4 * (N : ℝ) * (‖(z : ℂ)‖ + 1) / c) + 2
  have htail : ∀ (m a : ℤ), (R0 : ℝ) ≤ |(m : ℝ)| + |(a : ℝ)| →
      ‖rem m a‖ ≤ (2 * Mψ / (c ^ 3 * (N : ℝ) ^ 3)) * ((|(m : ℝ)| + |(a : ℝ)|) ^ 3)⁻¹ := by
    intro m a hlarge
    have hne0 : ¬ (m = 0 ∧ a = 0) := by
      rintro ⟨rfl, rfl⟩
      have h1 : (1 : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast (show 1 ≤ R0 by omega)
      simp only [Int.cast_zero, abs_zero, add_zero] at hlarge; linarith
    let W : ℂ := (N : ℂ) * ((m : ℂ) * (z : ℂ) + (a : ℂ))
    have hW_lb : (N : ℝ) * c * (|(m : ℝ)| + |(a : ℝ)|) ≤ ‖W‖ := by
      simp only [W, norm_mul, Complex.norm_natCast]
      have h0 : c * (|(m : ℝ)| + |(a : ℝ)|) ≤ ‖(m : ℂ) * (z : ℂ) + (a : ℂ)‖ := by
        simpa only [ofReal_intCast] using hlb m a
      have h1 := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) N)
      linarith
    have hW_pos : 0 < ‖W‖ := by
      have hRp : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast (show 0 < R0 by omega)
      have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hma : 0 < |(m : ℝ)| + |(a : ℝ)| := lt_of_lt_of_le hRp hlarge
      exact lt_of_lt_of_le (mul_pos (mul_pos hNp hc) hma) hW_lb
    have hW_ne : W ≠ 0 := norm_ne_zero_iff.mp hW_pos.ne'
    have hident : rem m a = ∑ u ∈ range N, ∑ r ∈ range N,
          ψ ((u : ZMod N), (r : ZMod N)) * ((u : ℂ) * (z : ℂ) + (r : ℂ)) ^ 2 /
            (W ^ 2 * (W + ((u : ℂ) * (z : ℂ) + (r : ℂ)))) := by
      have hsum0 : ∑ u ∈ range N, ∑ r ∈ range N,
          ψ ((u : ZMod N), (r : ZMod N)) * (1 / W) = 0 := by
        simp_rw [← sum_mul, oddPhi_sum_all_zero hψ, zero_mul]
      have hCg : Cψ * g2Term z m a = -(∑ u ∈ range N, ∑ r ∈ range N,
            ψ ((u : ZMod N), (r : ZMod N)) * ((u : ℂ) * (z : ℂ) + (r : ℂ)) / W ^ 2) := by
        simp only [Cψ, g2Term, if_neg hne0, W]
        simp_rw [div_eq_mul_inv, ← sum_mul, mul_pow, mul_inv]; ring
      have hbs : blockSum N ψ z m a = ∑ u ∈ range N, ∑ r ∈ range N,
            ψ ((u : ZMod N), (r : ZMod N)) / (W + ((u : ℂ) * (z : ℂ) + (r : ℂ))) := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun r _ => ?_
        have hn : ¬ (m = 0 ∧ a = 0 ∧ u = 0 ∧ r = 0) := fun h => hne0 ⟨h.1, h.2.1⟩
        rw [if_neg hn]; congr 1; simp only [W]; push_cast; ring
      simp only [rem, hbs, hCg, sub_neg_eq_add]
      conv_lhs => rw [← sub_zero (∑ u ∈ _, _ + _), ← hsum0]
      simp only [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun u hu => sum_congr rfl fun r hr => ?_
      have huN : (u : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (mem_range.mp hu)
      have hrN : (r : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (mem_range.mp hr)
      have hη : ‖(u : ℂ) * (z : ℂ) + (r : ℂ)‖ ≤ (N : ℝ) * (‖(z : ℂ)‖ + 1) := by
        calc ‖(u : ℂ) * (z : ℂ) + (r : ℂ)‖
            ≤ ‖(u : ℂ) * (z : ℂ)‖ + ‖(r : ℂ)‖ := norm_add_le _ _
          _ = (u : ℝ) * ‖(z : ℂ)‖ + (r : ℝ) := by simp
          _ ≤ (N : ℝ) * ‖(z : ℂ)‖ + (N : ℝ) := by gcongr
          _ = (N : ℝ) * (‖(z : ℂ)‖ + 1) := by ring
      have hWη : W + ((u : ℂ) * (z : ℂ) + (r : ℂ)) ≠ 0 := by
        intro h0
        have hn1 : ‖W‖ = ‖(u : ℂ) * (z : ℂ) + (r : ℂ)‖ := by
          rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
        have hR : 4 * (N : ℝ) * (‖(z : ℂ)‖ + 1) / c < (R0 : ℝ) := by
          have := Nat.le_ceil (4 * (N : ℝ) * (‖(z : ℂ)‖ + 1) / c)
          simp only [R0]; push_cast; linarith
        have hcm : 4 * (N : ℝ) * (‖(z : ℂ)‖ + 1) < c * (|(m : ℝ)| + |(a : ℝ)|) := by
          have := (div_lt_iff₀ hc).mp (lt_of_lt_of_le hR hlarge)
          linarith
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        nlinarith [norm_nonneg (z : ℂ)]
      field_simp; ring
    rw [hident]
    have hden_lb : ∀ u ∈ range N, ∀ r ∈ range N,
        ((c * (N : ℝ)) ^ 3 / 2) * (|(m : ℝ)| + |(a : ℝ)|) ^ 3 ≤
          ‖W ^ 2 * (W + ((u : ℂ) * (z : ℂ) + (r : ℂ)))‖ := by
      intro u hu r hr
      have huN : (u : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (mem_range.mp hu)
      have hrN : (r : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (mem_range.mp hr)
      have hη : ‖(u : ℂ) * (z : ℂ) + (r : ℂ)‖ ≤ (N : ℝ) * (‖(z : ℂ)‖ + 1) := by
        calc ‖(u : ℂ) * (z : ℂ) + (r : ℂ)‖
            ≤ ‖(u : ℂ) * (z : ℂ)‖ + ‖(r : ℂ)‖ := norm_add_le _ _
          _ = (u : ℝ) * ‖(z : ℂ)‖ + (r : ℝ) := by simp
          _ ≤ (N : ℝ) * (‖(z : ℂ)‖ + 1) := by nlinarith [norm_nonneg (z : ℂ)]
      have hη_half : ‖(u : ℂ) * (z : ℂ) + (r : ℂ)‖ ≤ ‖W‖ / 2 := by
        have hR : 4 * (N : ℝ) * (‖(z : ℂ)‖ + 1) / c ≤ (R0 : ℝ) := by
          have := Nat.le_ceil (4 * (N : ℝ) * (‖(z : ℂ)‖ + 1) / c)
          simp only [R0]; push_cast; linarith
        have := (div_le_iff₀ hc).mp (le_trans hR hlarge)
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        have h4 : 4 * (N : ℝ) * (‖(z : ℂ)‖ + 1) ≤ (N : ℝ) * c * (|(m : ℝ)| + |(a : ℝ)|) := by
          calc 4 * (N : ℝ) * (‖(z : ℂ)‖ + 1)
              ≤ (|(m : ℝ)| + |(a : ℝ)|) * c := this
            _ ≤ (N : ℝ) * (|(m : ℝ)| + |(a : ℝ)|) * c := by
                nlinarith [mul_nonneg (le_trans (by positivity) hlarge) hc.le]
            _ = (N : ℝ) * c * (|(m : ℝ)| + |(a : ℝ)|) := by ring
        linarith
      have htri : ‖W‖ / 2 ≤ ‖W + ((u : ℂ) * (z : ℂ) + (r : ℂ))‖ := by
        have := norm_add_le (W + ((u : ℂ) * (z : ℂ) + (r : ℂ))) (-((u : ℂ) * (z : ℂ) + (r : ℂ)))
        simp only [add_neg_cancel_right, norm_neg] at this; linarith
      rw [norm_mul, norm_pow]
      calc ((c * (N : ℝ)) ^ 3 / 2) * (|(m : ℝ)| + |(a : ℝ)|) ^ 3
          = ((N : ℝ) * c * (|(m : ℝ)| + |(a : ℝ)|)) ^ 2 *
              (((N : ℝ) * c * (|(m : ℝ)| + |(a : ℝ)|)) / 2) := by ring
        _ ≤ ‖W‖ ^ 2 * (‖W‖ / 2) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hW_lb 2) (by linarith)
              (by positivity) (by positivity)
        _ ≤ ‖W‖ ^ 2 * ‖W + ((u : ℂ) * (z : ℂ) + (r : ℂ))‖ := by gcongr
    have hposD : 0 < ((c * (N : ℝ)) ^ 3 / 2) * (|(m : ℝ)| + |(a : ℝ)|) ^ 3 := by
      have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < |(m : ℝ)| + |(a : ℝ)| :=
        lt_of_lt_of_le (by exact_mod_cast (show 0 < R0 by omega)) hlarge
      positivity
    calc ‖∑ u ∈ range N, ∑ r ∈ range N, _‖
        ≤ ∑ u ∈ range N, ∑ r ∈ range N,
            ‖ψ ((u : ZMod N), (r : ZMod N)) * ((u : ℂ) * (z : ℂ) + (r : ℂ)) ^ 2 /
              (W ^ 2 * (W + ((u : ℂ) * (z : ℂ) + (r : ℂ))))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ u ∈ range N, ∑ r ∈ range N,
            (‖ψ ((u : ZMod N), (r : ZMod N))‖ * ((N : ℝ) * (‖(z : ℂ)‖ + 1)) ^ 2) /
              (((c * (N : ℝ)) ^ 3 / 2) * (|(m : ℝ)| + |(a : ℝ)|) ^ 3) := by
          refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun r hr => ?_
          rw [norm_div, norm_mul, norm_pow]
          have huN : (u : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (mem_range.mp hu)
          have hrN : (r : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (mem_range.mp hr)
          have hη : ‖(u : ℂ) * (z : ℂ) + (r : ℂ)‖ ≤ (N : ℝ) * (‖(z : ℂ)‖ + 1) := by
            calc ‖(u : ℂ) * (z : ℂ) + (r : ℂ)‖
                ≤ ‖(u : ℂ) * (z : ℂ)‖ + ‖(r : ℂ)‖ := norm_add_le _ _
              _ = (u : ℝ) * ‖(z : ℂ)‖ + (r : ℝ) := by simp
              _ ≤ (N : ℝ) * (‖(z : ℂ)‖ + 1) := by nlinarith [norm_nonneg (z : ℂ)]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hη 2) (norm_nonneg _))
            hposD (hden_lb u hu r hr)
      _ = (2 * Mψ / (c ^ 3 * (N : ℝ) ^ 3)) * ((|(m : ℝ)| + |(a : ℝ)|) ^ 3)⁻¹ := by
          simp only [div_eq_mul_inv, ← sum_mul, Mψ]
          have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
          field_simp
  let Sfin : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)) ×ˢ (Finset.Icc (-(R0 : ℤ)) (R0 : ℤ))
  have hdom : Summable (fun p : ℤ × ℤ => (if p ∈ Sfin then ‖rem p.1 p.2‖ else 0) +
      (2 * Mψ / (c ^ 3 * (N : ℝ) ^ 3)) *
        (if p = (0, 0) then (0 : ℝ) else ((|(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 3)⁻¹)) :=
    (summable_of_ne_finset_zero (s := Sfin) (fun p hp => if_neg hp)).add
      (summable_int_prod_inv_cube.mul_left _)
  refine Summable.of_norm_bounded hdom fun p => ?_
  by_cases hp : p ∈ Sfin
  · rw [if_pos hp]
    have hnn : 0 ≤ (2 * Mψ / (c ^ 3 * (N : ℝ) ^ 3)) *
        (if p = (0, 0) then (0 : ℝ) else ((|(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 3)⁻¹) := by
      have hM : 0 ≤ Mψ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      refine mul_nonneg (by positivity) ?_
      split_ifs <;> positivity
    linarith
  · rw [if_neg hp, zero_add]
    have hlarge : (R0 : ℝ) ≤ |(p.1 : ℝ)| + |(p.2 : ℝ)| := by
      have hnot : ¬ (|p.1| ≤ (R0 : ℤ) ∧ |p.2| ≤ (R0 : ℤ)) := fun ⟨h1, h2⟩ =>
        hp (Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr (abs_le.mp h1), Finset.mem_Icc.mpr (abs_le.mp h2)⟩)
      have hz_le : (R0 : ℤ) ≤ |p.1| + |p.2| := by
        have := abs_nonneg p.1; have := abs_nonneg p.2; omega
      have hc_le : (R0 : ℝ) ≤ ((|p.1| : ℤ) : ℝ) + ((|p.2| : ℤ) : ℝ) := by exact_mod_cast hz_le
      simpa only [Int.cast_abs] using hc_le
    have hp0 : p ≠ (0, 0) := by
      rintro rfl
      have h1 : (1 : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast (show 1 ≤ R0 by omega)
      simp only [Int.cast_zero, abs_zero, add_zero] at hlarge; linarith
    rw [if_neg hp0]; exact htail p.1 p.2 hlarge

private lemma blockSum_col_eval {N : ℕ} (hN : 2 ≤ N) {ψ : ZMod N × ZMod N → ℂ}
    (hψ : IsOddPhi N ψ) (z : ℍ) (a : ℤ) {L : ℂ}
    (hrowS_a : SymZ (fun m : ℤ => blockSum N (actPhi N mS⁻¹ ψ) (mS • z) a m) L) :
    SymZ (fun m : ℤ => blockSum N ψ z m a) ((z : ℂ)⁻¹ * L) := by
  have : NeZero N := ⟨by omega⟩
  let ψS := actPhi N mS⁻¹ ψ
  have hSz : ((mS • z : ℍ) : ℂ) = -(1 : ℂ) / (z : ℂ) := by
    rw [coe_specialLinearGroup_apply]; simp [mS, neg_div]
  have hcol_one : SymZ (fun m : ℤ => blockSum N ψ z m a) ((z : ℂ)⁻¹ * L) := by
    have hψS_val : ∀ (u' r : ZMod N), ψS (r, u') = -ψ (-u', r) := fun u' r => by
      have hSinv_mat : (mS⁻¹ : SL2Z).1 = Matrix.of ![![0, 1], ![-1, 0]] := by
        rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp [mS]
      simp only [ψS, actPhi, hSinv_mat]
      have h1 : ψ (u', -r) = -ψ (-u', r) := by
        have h0 := hψ (-u') r; rw [neg_neg] at h0; exact h0
      simpa using h1
    have hdiff_zero : Tendsto
        (fun K : ℕ => symZSum (fun m : ℤ => blockSum N ψ z m a) K -
          (z : ℂ)⁻¹ * symZSum (fun m' : ℤ => blockSum N ψS (mS • z) a m') K)
        atTop (nhds 0) := by
      have hcell_eq : ∀ (K : ℕ), symZSum (fun m : ℤ => blockSum N ψ z m a) K -
            (z : ℂ)⁻¹ * symZSum (fun m' : ℤ => blockSum N ψS (mS • z) a m') K =
          ∑ u ∈ Ico 1 N, ∑ r ∈ range N, (ψ ((u : ZMod N), (r : ZMod N)) /
              ((((K : ℤ) * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ) +
                (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ))) -
             ψ ((u : ZMod N), (r : ZMod N)) /
              (((-((K : ℤ) + 1) * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ) +
                (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)))) := by
        intro K
        have hzne : (z : ℂ) ≠ 0 := z.ne_zero
        have hterm_id : ∀ (m : ℤ) (u r : ℕ), 1 ≤ u → u < N →
            (z : ℂ)⁻¹ * (ψS ((r : ZMod N), ((N - u : ℕ) : ZMod N)) /
              ((((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ) * ((mS • z : ℍ) : ℂ)) +
                (((m * (N : ℤ) + ((N - u : ℕ) : ℤ) : ℤ) : ℂ)))) =
            ψ ((u : ZMod N), (r : ZMod N)) / ((((-m - 1) * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ) +
                (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ))) := by
          intro m u r _ huN
          have hnu : -(((N - u : ℕ) : ZMod N)) = (u : ZMod N) := by
            rw [Nat.cast_sub huN.le, natCast_self, zero_sub, neg_neg]
          rw [hψS_val, hnu, hSz]
          have hdiv_alg : ∀ (A B : ℂ),
              (z : ℂ)⁻¹ * (-A / B) = A / ((z : ℂ) * (-B)) := fun A B => by
            by_cases hB : B = 0
            · simp [hB]
            · field_simp
          have hsub_c : (((N - u : ℕ) : ℂ)) = (N : ℂ) - (u : ℂ) := Nat.cast_sub huN.le
          push_cast; rw [hsub_c]
          have hden : ((-(m : ℂ) - 1) * (N : ℂ) + (u : ℂ)) * (z : ℂ) +
              ((a : ℂ) * (N : ℂ) + (r : ℂ)) =
              (z : ℂ) * (-(((a : ℂ) * (N : ℂ) + (r : ℂ)) * (-1 / (z : ℂ)) +
                ((m : ℂ) * (N : ℂ) + ((N : ℂ) - (u : ℂ))))) := by field_simp; ring
          rw [hden, hdiv_alg]
        have hterm0 : ∀ (m : ℤ) (r : ℕ), (if a = 0 ∧ m = 0 ∧ r = 0 ∧ 0 = 0 then (0 : ℂ)
             else (z : ℂ)⁻¹ * (ψS ((r : ZMod N), 0) / ((((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ) *
                 ((mS • z : ℍ) : ℂ)) +
                 (((m * (N : ℤ) + 0 : ℤ) : ℂ))))) =
            (if (-m) = 0 ∧ a = 0 ∧ 0 = 0 ∧ r = 0 then 0
             else ψ (0, (r : ZMod N)) / ((((-m) * (N : ℤ) + 0 : ℤ) : ℂ) * (z : ℂ) +
                 (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)))) := by
          intro m r
          by_cases h0 : m = 0 ∧ a = 0 ∧ r = 0
          · rcases h0 with ⟨rfl, rfl, rfl⟩; simp
          · have h1 : ¬ (a = 0 ∧ m = 0 ∧ r = 0 ∧ 0 = 0) := fun ⟨ha, hm, hr, _⟩ => h0 ⟨hm, ha, hr⟩
            have h2 : ¬ (-m = 0 ∧ a = 0 ∧ 0 = 0 ∧ r = 0) :=
              fun ⟨hm, ha, _, hr⟩ => h0 ⟨neg_eq_zero.mp hm, ha, hr⟩
            rw [if_neg h1, if_neg h2, hψS_val, neg_zero, hSz]
            have hdiv_alg : ∀ (A B : ℂ),
                (z : ℂ)⁻¹ * (-A / B) = A / ((z : ℂ) * (-B)) := fun A B => by
              by_cases hB : B = 0
              · simp [hB]
              · field_simp
            push_cast; simp only [add_zero, neg_mul]
            have hden : -((m : ℂ) * (N : ℂ) * (z : ℂ)) + ((a : ℂ) * (N : ℂ) + (r : ℂ)) =
                (z : ℂ) * (-(((a : ℂ) * (N : ℂ) + (r : ℂ)) * (-1 / (z : ℂ)) +
                  (m : ℂ) * (N : ℂ))) := by field_simp; ring
            rw [hden, hdiv_alg]
        have hbij_u : ∀ (m : ℤ) (r : ℕ), ∑ u' ∈ Ico 1 N,
              (z : ℂ)⁻¹ * (ψS ((r : ZMod N), (u' : ZMod N)) /
                ((((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ) * ((mS • z : ℍ) : ℂ)) +
                  (((m * (N : ℤ) + (u' : ℤ) : ℤ) : ℂ)))) =
            ∑ u ∈ Ico 1 N, ψ ((u : ZMod N), (r : ZMod N)) /
                ((((-m - 1) * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ) +
                  (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ))) := fun m r => by
          rw [← sum_congr rfl fun u hu => hterm_id m u r (mem_Ico.mp hu).1 (mem_Ico.mp hu).2]
          refine sum_bij (fun u' _ => N - u')
            (fun u' hu' => by
              have := mem_Ico.mp hu'; exact mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun x hx y hy h => by
              have := mem_Ico.mp hx; have := mem_Ico.mp hy; omega)
            (fun u hu => ⟨N - u, by
              have := mem_Ico.mp hu; exact mem_Ico.mpr ⟨by omega, by omega⟩, by
              have := mem_Ico.mp hu; omega⟩)
            (fun u' hu' => by
              have := mem_Ico.mp hu'
              rw [show N - (N - u') = u' by omega])
        have hblockS : ∀ m : ℤ, (z : ℂ)⁻¹ * blockSum N ψS (mS • z) a m = (∑ r ∈ range N,
                if (-m) = 0 ∧ a = 0 ∧ 0 = 0 ∧ r = 0 then (0 : ℂ)
                else ψ (0, (r : ZMod N)) / ((((-m) * (N : ℤ) + 0 : ℤ) : ℂ) * (z : ℂ) +
                    (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)))) +
              (∑ u ∈ Ico 1 N, ∑ r ∈ range N, ψ ((u : ZMod N), (r : ZMod N)) /
                  ((((-m - 1) * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ) +
                    (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)))) := fun m => by
          have hrange : range N = insert 0 (Ico 1 N) := by
            ext u; simp only [mem_range, mem_insert, mem_Ico]; omega
          have h0not : 0 ∉ Ico 1 N := by simp
          dsimp only [blockSum]; simp_rw [mul_sum]; rw [sum_comm, hrange, sum_insert h0not]
          congr 1
          · refine sum_congr rfl fun r _ => ?_
            have h := hterm0 m r
            by_cases hc : a = 0 ∧ m = 0 ∧ r = 0 ∧ 0 = 0
            · rcases hc with ⟨rfl, rfl, rfl, _⟩; simp
            · rw [if_neg hc] at h ⊢; simpa only [Nat.cast_zero] using h
          · rw [sum_comm]
            refine (sum_congr rfl fun r _ => ?_).trans sum_comm
            have hno : ∀ u' ∈ Ico 1 N, ¬ (a = 0 ∧ m = 0 ∧ r = 0 ∧ u' = 0) :=
              fun u' hu' h => by have := (mem_Ico.mp hu').1; omega
            rw [sum_congr rfl fun u' hu' => by rw [if_neg (hno u' hu')]]
            exact hbij_u m r
        have hblock : ∀ m : ℤ, blockSum N ψ z m a = (∑ r ∈ range N,
                if m = 0 ∧ a = 0 ∧ 0 = 0 ∧ r = 0 then (0 : ℂ)
                else ψ (0, (r : ZMod N)) / (((m * (N : ℤ) + 0 : ℤ) : ℂ) * (z : ℂ) +
                    (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)))) +
              (∑ u ∈ Ico 1 N, ∑ r ∈ range N, ψ ((u : ZMod N), (r : ZMod N)) /
                  (((m * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ) +
                    (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)))) := fun m => by
          have hrange : range N = insert 0 (Ico 1 N) := by
            ext u; simp only [mem_range, mem_insert, mem_Ico]; omega
          have h0not : 0 ∉ Ico 1 N := by simp
          have hsplit_u : ∀ F : ℕ → ℂ, ∑ u ∈ range N, F u =
              F 0 + ∑ u ∈ Ico 1 N, F u := fun F => by
            rw [hrange, sum_insert h0not]
          dsimp only [blockSum]; rw [hsplit_u]
          have htail_eq :
              (∑ u ∈ Ico 1 N, ∑ r ∈ range N, if m = 0 ∧ a = 0 ∧ u = 0 ∧ r = 0 then (0 : ℂ)
                else ψ ((u : ZMod N), (r : ZMod N)) /
                  ((((m * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ)) +
                    (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)))) =
              (∑ u ∈ Ico 1 N, ∑ r ∈ range N, ψ ((u : ZMod N), (r : ZMod N)) /
                  ((((m * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ)) +
                    (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)))) :=
            sum_congr rfl fun u hu => sum_congr rfl fun r _ =>
              if_neg fun h => by have := (mem_Ico.mp hu).1; omega
          rw [htail_eq, Nat.cast_zero, Int.ofNat_zero]
        induction K with
        | zero =>
          simp only [symZSum, Finset.range_zero, sum_empty, add_zero]; rw [hblock 0, hblockS 0]
          simp only [neg_zero, zero_sub]
          have hsub_sum : ∀ (f g : ℕ → ℕ → ℂ), (∑ u ∈ Ico 1 N, ∑ r ∈ range N, f u r) -
                (∑ u ∈ Ico 1 N, ∑ r ∈ range N, g u r) =
              ∑ u ∈ Ico 1 N, ∑ r ∈ range N, (f u r - g u r) := fun f g => by
            simp only [sum_sub_distrib]
          rw [← hsub_sum]; push_cast; ring
        | succ K ih =>
          have hsym_succ : ∀ F : ℤ → ℂ, symZSum F (K + 1) =
              symZSum F K + (F ((K : ℤ) + 1) + F (-((K : ℤ) + 1))) := fun F => by
            simp [symZSum, sum_range_succ, add_assoc]
          rw [hsym_succ, hsym_succ, mul_add, mul_add]
          have hstep : (symZSum (fun m => blockSum N ψ z m a) K +
              (blockSum N ψ z ((K : ℤ) + 1) a + blockSum N ψ z (-((K : ℤ) + 1)) a)) -
              ((z : ℂ)⁻¹ * symZSum (fun m' => blockSum N ψS (mS • z) a m') K +
                ((z : ℂ)⁻¹ * blockSum N ψS (mS • z) a ((K : ℤ) + 1) +
                 (z : ℂ)⁻¹ * blockSum N ψS (mS • z) a (-((K : ℤ) + 1)))) =
              (symZSum (fun m => blockSum N ψ z m a) K -
                (z : ℂ)⁻¹ * symZSum (fun m' => blockSum N ψS (mS • z) a m') K) +
              (blockSum N ψ z ((K : ℤ) + 1) a + blockSum N ψ z (-((K : ℤ) + 1)) a -
                (z : ℂ)⁻¹ * blockSum N ψS (mS • z) a ((K : ℤ) + 1) -
                (z : ℂ)⁻¹ * blockSum N ψS (mS • z) a (-((K : ℤ) + 1))) := by ring
          rw [hstep, ih, hblock ((K : ℤ) + 1), hblock (-((K : ℤ) + 1)),
            hblockS ((K : ℤ) + 1), hblockS (-((K : ℤ) + 1))]
          have he1 : -((K : ℤ) + 1) - 1 = -(((K + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
          have he2 : ((K : ℤ) + 1) - 1 = (K : ℤ) := by ring
          have he3 : ((K : ℤ) + 1) = ((K + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [neg_neg, he2, he1, he3]; simp only [sum_sub_distrib]; ring
      simp_rw [hcell_eq]
      have hterm0 : ∀ u ∈ Ico 1 N, ∀ r ∈ range N, Tendsto (fun K : ℕ =>
            ψ ((u : ZMod N), (r : ZMod N)) / ((((K : ℤ) * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ) +
                (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ))) -
            ψ ((u : ZMod N), (r : ZMod N)) /
              (((-((K : ℤ) + 1) * (N : ℤ) + (u : ℤ) : ℤ) : ℂ) * (z : ℂ) +
                (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ))))
            atTop (nhds 0) := by
        intro u hu r _
        have hu1 := (mem_Ico.mp hu).1
        have huN := (mem_Ico.mp hu).2
        have hone : ∀ (f : ℕ → ℤ), (∀ K : ℕ, (K : ℝ) ≤ |(f K : ℝ)|) → Tendsto (fun K : ℕ =>
              ψ ((u : ZMod N), (r : ZMod N)) /
                (((f K : ℂ) * (z : ℂ)) + (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ))))
              atTop (nhds 0) := by
          intro f hf
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
            (g := fun K : ℕ => ‖ψ ((u : ZMod N), (r : ZMod N))‖ / ((K : ℝ) * z.im)) ?_ ?_
          · filter_upwards [Ici_mem_atTop 1] with K (hK : 1 ≤ K)
            rw [norm_div]
            refine div_le_div_of_nonneg_left (norm_nonneg _)
              (mul_pos (Nat.cast_pos.mpr hK) z.im_pos) ?_
            have him := Complex.abs_im_le_norm
              ((f K : ℂ) * (z : ℂ) + (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ)))
            have him_eq : ((f K : ℂ) * (z : ℂ) + (((a * (N : ℤ) + (r : ℤ) : ℤ) : ℂ))).im =
                (f K : ℝ) * z.im := by simp
            rw [him_eq, abs_mul, abs_of_pos z.im_pos] at him
            exact le_trans (mul_le_mul_of_nonneg_right (hf K) z.im_pos.le) him
          · have : Tendsto (fun K : ℕ => (‖ψ ((u : ZMod N), (r : ZMod N))‖ / z.im) * ((K : ℝ))⁻¹)
                atTop (nhds 0) := by
              simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
                (‖ψ ((u : ZMod N), (r : ZMod N))‖ / z.im)
            exact this.congr fun K => by simp only [div_eq_mul_inv, mul_inv]; ring
        have h1 := hone (fun K => (K : ℤ) * (N : ℤ) + (u : ℤ)) fun K => by
          have : (K : ℤ) ≤ (K : ℤ) * (N : ℤ) + (u : ℤ) := by nlinarith
          have hc : (K : ℝ) ≤ (((K : ℤ) * (N : ℤ) + (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast this
          exact le_trans hc (le_abs_self _)
        have h2 := hone (fun K => -((K : ℤ) + 1) * (N : ℤ) + (u : ℤ)) fun K => by
          have : (K : ℤ) ≤ -(-((K : ℤ) + 1) * (N : ℤ) + (u : ℤ)) := by nlinarith
          have hc : (K : ℝ) ≤ -(((-((K : ℤ) + 1) * (N : ℤ) + (u : ℤ) : ℤ) : ℝ)) := by
            exact_mod_cast this
          exact le_trans hc (neg_le_abs _)
        simpa using h1.sub h2
      simpa using tendsto_finsetSum (Ico 1 N) fun u hu =>
        tendsto_finsetSum (range N) fun r hr => hterm0 u hu r hr
    rw [SymZ]
    have hbase := hrowS_a.const_mul (z : ℂ)⁻¹
    have hsum := hdiff_zero.add hbase
    rw [zero_add] at hsum
    exact hsum.congr fun K => sub_add_cancel _ _
  exact hcol_one

private lemma eisenGen_slash_S {N : ℕ} (hN : 2 ≤ N) {ϕ : ZMod N × ZMod N → ℂ}
    (hϕ : IsOddPhi N ϕ) :
    map (1 : ℤ) (mGL mS)
      (eisGen N ϕ) = eisGen N (actPhi N mS ϕ) := by
  have : NeZero N := ⟨by omega⟩
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  suffices hSinv : ∀ (ψ : ZMod N × ZMod N → ℂ), IsOddPhi N ψ → ∀ z : ℍ, eisGen N ψ z =
        (z : ℂ)⁻¹ * eisGen N (actPhi N mS⁻¹ ψ) (mS • z) by
    ext z
    rw [sl_app]
    have hden : ((mS.1 1 0 : ℂ) * (z : ℂ) + (mS.1 1 1 : ℂ)) ^ (-1 : ℤ) =
        (z : ℂ)⁻¹ := by simp [mS]
    rw [hden]
    have happ := hSinv (actPhi N mS ϕ) (actPhi_odd mS hϕ) z
    rw [← actPhi_mul, mul_inv_cancel] at happ
    have h1act : actPhi N 1 ϕ = ϕ := by ext ⟨x, y⟩; simp [actPhi]
    rw [h1act] at happ; rw [happ, mul_comm]
  intro ψ hψ z
  let ψS := actPhi N mS⁻¹ ψ
  have hψS : IsOddPhi N ψS := actPhi_odd mS⁻¹ hψ
  obtain ⟨rowLim, hrow, hrow_tot⟩ := blockSum_row_eval hN hψ z
  obtain ⟨rowLimS, hrowS, hrowS_tot⟩ := blockSum_row_eval hN hψS (mS • z)
  have hcol_eval : ∀ a : ℤ,
      SymZ (fun m : ℤ => blockSum N ψ z m a) ((z : ℂ)⁻¹ * rowLimS a) :=
    fun a => blockSum_col_eval hN hψ z a (hrowS a)
  let Cψ : ℂ := -(1 / ((N : ℂ) ^ 2)) * ∑ u ∈ range N, ∑ r ∈ range N,
      ψ ((u : ZMod N), (r : ZMod N)) * ((u : ℂ) * (z : ℂ) + (r : ℂ))
  let rem : ℤ → ℤ → ℂ := fun m a => blockSum N ψ z m a - Cψ * g2Term z m a
  have hrem_summ : Summable (fun p : ℤ × ℤ => rem p.1 p.2) := blockSum_rem_summable hN hψ z
  have hslice : ∀ k : ℤ, rowLim k - (z : ℂ)⁻¹ * rowLimS k =
        Cψ * ((∑' a : ℤ, g2Term z k a) - (∑' m : ℤ, g2Term z m k)) +
        ((∑' a : ℤ, rem k a) - (∑' m : ℤ, rem m k)) := fun k => by
    have hr1 : rowLim k = Cψ * (∑' a : ℤ, g2Term z k a) + ∑' a : ℤ, rem k a := by
      have hs := hasSymZSum_add
        (hasSymZSum_const_mul Cψ (symZ_summ (g2Term_row_summable z k)))
        (symZ_summ (hrem_summ.comp_injective (Prod.mk_right_injective k)))
      exact tendsto_nhds_unique (hrow k) (hs.congr fun K => by simp [symZSum, rem])
    have hr2 : (z : ℂ)⁻¹ * rowLimS k = Cψ * (∑' m : ℤ, g2Term z m k) + ∑' m : ℤ, rem m k := by
      have hs := hasSymZSum_add
        (hasSymZSum_const_mul Cψ (symZ_summ (g2Term_col_summable z k)))
        (symZ_summ (hrem_summ.comp_injective (Prod.mk_left_injective k)))
      exact tendsto_nhds_unique (hcol_eval k) (hs.congr fun K => by simp [symZSum, rem])
    rw [hr1, hr2]; ring
  have hrem_fub : (∑' k : ℤ, ∑' a : ℤ, rem k a) - (∑' k : ℤ, ∑' m : ℤ, rem m k) = 0 := by
    have h1 : ∑' k : ℤ, ∑' a : ℤ, rem k a = ∑' p : ℤ × ℤ, rem p.1 p.2 :=
      (hrem_summ.tsum_prod' fun k => hrem_summ.comp_injective (Prod.mk_right_injective k)).symm
    have h2 : ∑' k : ℤ, ∑' m : ℤ, rem m k = ∑' p : ℤ × ℤ, rem p.1 p.2 := by
      rw [← Equiv.tsum_eq (Equiv.prodComm ℤ ℤ) (fun p : ℤ × ℤ => rem p.1 p.2)]
      exact (((Equiv.prodComm ℤ ℤ).summable_iff.mpr hrem_summ).tsum_prod' fun k =>
        hrem_summ.comp_injective (Prod.mk_left_injective k)).symm
    rw [h1, h2, sub_self]
  have hlhs := hasSymZSum_sub hrow_tot (hasSymZSum_const_mul (z : ℂ)⁻¹ hrowS_tot)
  have hrem_r : Summable (fun k : ℤ => ∑' a : ℤ, rem k a) := summable_tsum_fst hrem_summ
  have hrem_c : Summable (fun k : ℤ => ∑' m : ℤ, rem m k) :=
    summable_tsum_fst ((Equiv.prodComm ℤ ℤ).summable_iff.mpr hrem_summ)
  have hrhs := hasSymZSum_add
    (hasSymZSum_const_mul Cψ (g2_double_sum_swap z))
    (hasSymZSum_sub (symZ_summ hrem_r) (symZ_summ hrem_c))
  rw [hrem_fub, add_zero] at hrhs
  have hmain : (eisGen N ψ z - eisB1 N ψ) - (z : ℂ)⁻¹ * (eisGen N ψS (mS • z) - eisB1 N ψS) =
      Cψ * ((2 : ℂ) * (Real.pi : ℂ) * I / (z : ℂ)) :=
    tendsto_nhds_unique hlhs (hrhs.congr fun K => by simp only [symZSum, ← hslice])
  have hcancel : Cψ * ((2 : ℂ) * (Real.pi : ℂ) * I / (z : ℂ)) =
      -eisB1 N ψ + (z : ℂ)⁻¹ * eisB1 N ψS := by
    have hzne : (z : ℂ) ≠ 0 := z.ne_zero
    have hrange : range N = insert 0 (Ico 1 N) := by
      ext u; simp only [mem_range, mem_insert, mem_Ico]; omega
    have hsp_u : ∀ G : ℕ → ℂ, ∑ u ∈ range N, G u =
        G 0 + ∑ u ∈ Ico 1 N, G u := fun G => by
      rw [hrange, sum_insert (by simp)]
    have hu_part : ∑ u ∈ range N, ∑ r ∈ range N, ψ ((u : ZMod N), (r : ZMod N)) * (u : ℂ) =
        ∑ u ∈ Ico 1 N, (u : ℂ) * ∑ r ∈ range N, ψ ((u : ZMod N), (r : ZMod N)) := by
      rw [hsp_u]; simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_add]
      exact sum_congr rfl fun u _ => by rw [← sum_mul, mul_comm]
    have hr_part : ∑ u ∈ range N, ∑ r ∈ range N, ψ ((u : ZMod N), (r : ZMod N)) * (r : ℂ) =
        -(∑ r ∈ Ico 1 N, (r : ℂ) *
          ∑ u' ∈ range N, ψS ((r : ZMod N), (u' : ZMod N))) := by
      rw [sum_comm, hsp_u]
      simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_add,
        ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun r _ => ?_
      have hSinv_mat : (mS⁻¹ : SL2Z).1 = Matrix.of ![![0, 1], ![-1, 0]] := by
        rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp [mS]
      have hsum_neg : ∑ u' ∈ range N, ψS ((r : ZMod N), (u' : ZMod N)) =
          -(∑ u ∈ range N, ψ ((u : ZMod N), (r : ZMod N))) := by
        have h1 : ∀ u' : ℕ, ψS ((r : ZMod N), (u' : ZMod N)) =
            -ψ (-(u' : ZMod N), (r : ZMod N)) := fun u' => by
          simp only [ψS, actPhi, hSinv_mat]
          have := hψ (-(u' : ZMod N)) (r : ZMod N)
          simpa using this
        simp_rw [h1, Finset.sum_neg_distrib, neg_inj]
        refine sum_bij (fun u' _ => (-(u' : ZMod N)).val)
          (fun _ _ => mem_range.mpr (val_lt _))
          (fun a ha b hb h => by
            have heq : -(a : ZMod N) = -(b : ZMod N) := by
              rw [← natCast_zmod_val (-(a : ZMod N)), h, natCast_zmod_val]
            have hv := congr_arg ZMod.val (neg_inj.mp heq)
            rwa [val_natCast_of_lt (mem_range.mp ha), val_natCast_of_lt (mem_range.mp hb)] at hv)
          (fun u hu => ⟨(-(u : ZMod N)).val, mem_range.mpr (val_lt _), by
            rw [natCast_zmod_val, neg_neg, val_natCast_of_lt (mem_range.mp hu)]⟩)
          (fun _ _ => by simp only [natCast_zmod_val])
      rw [← sum_mul, hsum_neg]; ring
    have hsplit : ∑ u ∈ range N, ∑ r ∈ range N,
        ψ ((u : ZMod N), (r : ZMod N)) * ((u : ℂ) * (z : ℂ) + (r : ℂ)) =
        (z : ℂ) * (∑ u ∈ Ico 1 N, (u : ℂ) * ∑ r ∈ range N, ψ ((u : ZMod N), (r : ZMod N))) -
        (∑ r ∈ Ico 1 N, (r : ℂ) *
          ∑ u' ∈ range N, ψS ((r : ZMod N), (u' : ZMod N))) := by
      have h0 : ∀ u r : ℕ, ψ ((u : ZMod N), (r : ZMod N)) * ((u : ℂ) * (z : ℂ) + (r : ℂ)) =
          (z : ℂ) * (ψ ((u : ZMod N), (r : ZMod N)) * (u : ℂ)) +
            ψ ((u : ZMod N), (r : ZMod N)) * (r : ℂ) := fun _ _ => by ring
      simp_rw [h0, sum_add_distrib, ← mul_sum, hu_part, hr_part, sub_eq_add_neg]
    have hsum1 : ∑ u ∈ Ico 1 N, ((u : ℂ) / (N : ℂ)) *
        ∑ r ∈ range N, ψ ((u : ZMod N), (r : ZMod N)) =
        (1 / (N : ℂ)) * ∑ u ∈ Ico 1 N, (u : ℂ) *
          ∑ r ∈ range N, ψ ((u : ZMod N), (r : ZMod N)) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have hsum2 : ∑ u ∈ Ico 1 N, ((u : ℂ) / (N : ℂ)) *
        ∑ r ∈ range N, ψS ((u : ZMod N), (r : ZMod N)) =
        (1 / (N : ℂ)) * ∑ u ∈ Ico 1 N, (u : ℂ) *
          ∑ r ∈ range N, ψS ((u : ZMod N), (r : ZMod N)) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    dsimp only [Cψ, eisB1]; rw [hsplit, hsum1, hsum2]; field_simp; ring
  rw [hcancel] at hmain
  linear_combination hmain

private theorem eisenGen_slash_sl {N : ℕ} (hN : 2 ≤ N) (γ : SL2Z)
    {ϕ : ZMod N × ZMod N → ℂ} (hϕ : IsOddPhi N ϕ) :
    map (1 : ℤ) (mGL γ) (eisGen N ϕ) =
      eisGen N (actPhi N γ ϕ) := by
  let H : Subgroup SL2Z :=
    { carrier := {g | ∀ ψ, IsOddPhi N ψ →
        map (1 : ℤ) (mGL g) (eisGen N ψ) = eisGen N (actPhi N g ψ)}
      one_mem' := fun ψ _ => by
        have h1 : actPhi N 1 ψ = ψ := by ext ⟨x, y⟩; simp [actPhi]
        simp [h1]
      mul_mem' := fun {a b} ha hb ψ hψ => by
        rw [map_mul, slash_mul, ha ψ hψ, hb _ (actPhi_odd a hψ), actPhi_mul]
      inv_mem' := fun {a} ha ψ hψ => by
        have h := congr_arg
          (map (1 : ℤ) (mGL a⁻¹))
          (ha (actPhi N a⁻¹ ψ) (actPhi_odd a⁻¹ hψ))
        rw [← slash_mul, ← map_mul, mul_inv_cancel, map_one, slash_one,
          ← actPhi_mul, inv_mul_cancel] at h
        have h1 : actPhi N 1 ψ = ψ := by ext ⟨x, y⟩; simp [actPhi]
        rw [h1] at h; exact h.symm }
  have hle : Subgroup.closure ({mS, mT} : Set SL2Z) ≤ H := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact fun ψ hψ => eisenGen_slash_S hN hψ
    · exact fun ψ _ => eisenGen_slash_T (by omega) ψ
  rw [SpecialLinearGroup.SL2Z_generators] at hle; exact hle (Subgroup.mem_top γ) ϕ hϕ

private lemma zetaN_zmod_eq {N : ℕ} (hN : N ≠ 0) {a b : ℕ}
    (hab : (a : ZMod N) = (b : ZMod N)) : zetaN N ^ a = zetaN N ^ b := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a : ℤ) (b : ℤ) N).mp (by simpa using hab)
  simp only [zetaN, ← exp_nat_mul]; rw [exp_eq_exp_iff_exists_int]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have htC : (b : ℂ) - (a : ℂ) = (N : ℂ) * (t : ℂ) := by
    have h1 : ((b : ℤ) : ℂ) - ((a : ℤ) : ℂ) = ((N : ℤ) : ℂ) * (t : ℂ) := by exact_mod_cast ht
    simpa using h1
  refine ⟨-t, ?_⟩
  have ha' : (a : ℂ) = (b : ℂ) - (N : ℂ) * (t : ℂ) := by linear_combination -htC
  rw [ha']; push_cast; field_simp; ring

private lemma zetaN_pow_ne_one {N s : ℕ} (hN : 2 ≤ N) (hs1 : 1 ≤ s) (hsN : s < N) :
    zetaN N ^ s ≠ 1 := by
  intro h1
  have h0 : cexp ((s : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ))) = cexp 0 := by
    simpa only [zetaN, ← exp_nat_mul, exp_zero] using h1
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp h0
  have h2pi : (2 : ℂ) * ↑Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero
  have hs_eq : (s : ℂ) / (N : ℂ) = (k : ℂ) :=
    mul_left_cancel₀ h2pi (by simp only [zero_add] at hk; linear_combination hk)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsZ : (s : ℤ) = k * (N : ℤ) := by exact_mod_cast (div_eq_iff hNne).mp hs_eq
  exact Nat.not_dvd_of_pos_of_lt hs1 hsN (Int.natCast_dvd_natCast.mp ⟨k, by linarith⟩)

private noncomputable def gaussChar (N : ℕ) (χ : DC N) : ℂ :=
  ∑ r ∈ range N, χ (r : ZMod N) * zetaN N ^ r

private lemma dirChar_star_apply {N : ℕ} (χ : DC N) (x : ZMod N) :
    (star χ : DC N) x = star (χ x) := rfl

private lemma dirChar_mul_star_of_ne_zero {N : ℕ} (hNp : Nat.Prime N)
    (χ : DC N) {x : ZMod N} (hx : x ≠ 0) :
    χ x * star (χ x) = 1 := by
  have : Fact (Nat.Prime N) := ⟨hNp⟩
  let u : (ZMod N)ˣ := Units.mk0 x hx
  have hpow : (χ x) ^ Fintype.card (ZMod N)ˣ = 1 := by
    change (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hn1 : ‖χ x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_pos.ne'
  rw [star_def, mul_conj, normSq_eq_norm_sq, hn1, one_pow, ofReal_one]

private lemma dirChar_sum_all_eq_zero {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    {χ : DC N} (hχ : OddDC N χ) :
    ∑ x : ZMod N, χ x = 0 := by
  have : Fact (1 < N) := ⟨hNp.one_lt⟩
  have hne1 : χ ≠ 1 := by
    intro h1
    have h : (1 : DC N) (-1) = -1 := h1 ▸ hχ
    have h' : (1 : ℂ) = -1 := by simpa [MulChar.one_apply isUnit_one.neg] using h
    norm_num at h'
  obtain ⟨y, hy⟩ : ∃ y : ZMod N, χ y ≠ 1 ∧ y ≠ 0 := by
    by_contra hall; simp only [not_exists, not_and_or, Classical.not_not] at hall
    apply hne1
    refine MulChar.ext fun u => ?_
    simpa [MulChar.one_apply u.isUnit] using (hall (u : ZMod N)).resolve_right (Units.ne_zero u)
  have : Fact (Nat.Prime N) := ⟨hNp⟩
  have hmul : χ y * ∑ x : ZMod N, χ x = ∑ x : ZMod N, χ x := by
    rw [mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ y hy.2) χ]
    exact sum_congr rfl fun x _ => (map_mul χ y x).symm
  have hsub : (χ y - 1) * ∑ x : ZMod N, χ x = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hy.1)

private lemma gaussChar_shift_odd {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    {χ : DC N} (hχ : OddDC N χ) (k : ℕ) :
    ∑ r ∈ range N, star (χ (r : ZMod N)) * zetaN N ^ (k * r) =
      χ (k : ZMod N) * gaussChar N (star χ) := by
  have : Fact (Nat.Prime N) := ⟨hNp⟩
  have hsum_zmod : ∀ f : ZMod N → ℂ, ∑ r ∈ range N, f (r : ZMod N) = ∑ x : ZMod N, f x :=
    fun f => sum_bij (fun r _ => (r : ZMod N)) (fun _ _ => mem_univ _)
      (fun a ha b hb h => by
        have hv := congr_arg ZMod.val h
        rwa [val_natCast_of_lt (mem_range.mp ha), val_natCast_of_lt (mem_range.mp hb)] at hv)
      (fun x _ => ⟨x.val, mem_range.mpr (val_lt x), natCast_zmod_val x⟩)
      (fun _ _ => rfl)
  by_cases hk0 : (k : ZMod N) = 0
  · rw [hk0, MulChar.map_nonunit χ not_isUnit_zero, zero_mul]
    have hpow1 : ∀ r : ℕ, zetaN N ^ (k * r) = 1 := fun r => by
      simpa using zetaN_zmod_eq hNp.ne_zero (a := k * r) (b := 0) (by simp [hk0])
    simp_rw [hpow1, mul_one]
    have hsodd : OddDC N (star χ) := by change star (χ (-1)) = -1; rw [hχ]; simp
    simpa only [dirChar_star_apply] using (hsum_zmod (fun x => (star χ : DC N) x)).trans
        (dirChar_sum_all_eq_zero hNp hsodd)
  · have hlhs : ∑ r ∈ range N, star (χ (r : ZMod N)) * zetaN N ^ (k * r) =
        ∑ x : ZMod N, star (χ x) * zetaN N ^ ((k : ZMod N) * x).val := by
      rw [← hsum_zmod]
      exact sum_congr rfl fun r _ =>
        congr_arg (star (χ (r : ZMod N)) * ·) (zetaN_zmod_eq hNp.ne_zero (by simp))
    have hrhs : gaussChar N (star χ) = ∑ y : ZMod N, star (χ y) * zetaN N ^ y.val := by
      dsimp only [gaussChar]; rw [← hsum_zmod]
      exact sum_congr rfl fun r hr => by
        rw [dirChar_star_apply, val_natCast_of_lt (mem_range.mp hr)]
    rw [hlhs, hrhs, mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ (k : ZMod N) hk0)
      (fun y : ZMod N => χ (k : ZMod N) * (star (χ y) * zetaN N ^ y.val))]
    refine sum_congr rfl fun x _ => ?_
    change _ = χ (k : ZMod N) * (star (χ ((k : ZMod N) * x)) * zetaN N ^ ((k : ZMod N) * x).val)
    rw [map_mul, star_mul]
    calc star (χ x) * zetaN N ^ ((k : ZMod N) * x).val
        = (χ (k : ZMod N) * star (χ (k : ZMod N))) *
            (star (χ x) * zetaN N ^ ((k : ZMod N) * x).val) := by
          rw [dirChar_mul_star_of_ne_zero hNp χ hk0, one_mul]
      _ = χ (k : ZMod N) *
            ((star (χ x) * star (χ (k : ZMod N))) * zetaN N ^ ((k : ZMod N) * x).val) := by
          ring

private lemma gaussChar_mul_star {N : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN5 : 5 ≤ N)
    {χ : DC N} (hχ : OddDC N χ) :
    gaussChar N χ * gaussChar N (star χ) = -(N : ℂ) := by
  have : Fact (Nat.Prime N) := ⟨hNp⟩
  have hgeom_z : ∀ z : ZMod N, ∑ s ∈ range N, zetaN N ^ (z * (s : ZMod N)).val =
      if z = 0 then (N : ℂ) else 0 := fun z => by
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have h1 : ∑ s ∈ range N, zetaN N ^ (z * (s : ZMod N)).val =
          ∑ s ∈ range N, (zetaN N ^ z.val) ^ s :=
        sum_congr rfl fun s _ => by
          rw [← pow_mul]; exact zetaN_zmod_eq hNp.ne_zero (by simp)
      have hpos : 1 ≤ z.val := Nat.pos_of_ne_zero fun hv =>
        hz0 (by rw [← natCast_zmod_val z, hv, Nat.cast_zero])
      have hne1 : zetaN N ^ z.val ≠ 1 := zetaN_pow_ne_one (by omega) hpos (val_lt z)
      have hpowN : (zetaN N ^ z.val) ^ N = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, zetaN_pow_self N hNp.ne_zero, one_pow]
      rw [if_neg hz0, h1, geom_sum_eq hne1, hpowN, sub_self, zero_div]
  have hexp : gaussChar N χ * gaussChar N (star χ) = ∑ s ∈ Ico 1 N, ∑ r ∈ range N,
        χ (r : ZMod N) * star (χ (s : ZMod N)) * zetaN N ^ (r + s) := by
    have hrange : range N = insert 0 (Ico 1 N) := by
      ext s; simp only [mem_range, mem_insert, mem_Ico]; omega
    have h0 : gaussChar N (star χ) =
        ∑ s ∈ Ico 1 N, star (χ (s : ZMod N)) * zetaN N ^ s := by
      dsimp only [gaussChar]; rw [hrange, sum_insert (by simp)]
      simp [MulChar.map_nonunit χ not_isUnit_zero]
    rw [h0, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    dsimp only [gaussChar]; rw [sum_mul]
    exact sum_congr rfl fun r _ => by rw [pow_add]; ring
  have hinner : ∀ s ∈ Ico 1 N,
      ∑ r ∈ range N, χ (r : ZMod N) * star (χ (s : ZMod N)) * zetaN N ^ (r + s) =
        ∑ t : ZMod N, χ t * zetaN N ^ ((t + 1) * (s : ZMod N)).val := fun s hs => by
    have hs1 := (mem_Ico.mp hs).1
    have hsN := (mem_Ico.mp hs).2
    have hs0 : (s : ZMod N) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt hs1 hsN ((natCast_eq_zero_iff s N).mp h)
    have h1 : ∑ r ∈ range N, χ (r : ZMod N) * star (χ (s : ZMod N)) * zetaN N ^ (r + s) =
        ∑ x : ZMod N, χ x * star (χ (s : ZMod N)) * zetaN N ^ (x + (s : ZMod N)).val :=
      sum_bij (fun r _ => (r : ZMod N)) (fun _ _ => mem_univ _)
        (fun a ha b hb h => by
          have hv := congr_arg ZMod.val h
          rwa [val_natCast_of_lt (mem_range.mp ha), val_natCast_of_lt (mem_range.mp hb)] at hv)
        (fun x _ => ⟨x.val, mem_range.mpr (val_lt x), natCast_zmod_val x⟩)
        (fun r _ => congr_arg (χ (r : ZMod N) * star (χ (s : ZMod N)) * ·)
          (zetaN_zmod_eq hNp.ne_zero (by simp)))
    rw [h1, ← Equiv.sum_comp (Equiv.mulRight₀ (s : ZMod N) hs0)
      (fun x : ZMod N => χ x * star (χ (s : ZMod N)) * zetaN N ^ (x + (s : ZMod N)).val)]
    refine sum_congr rfl fun t _ => ?_
    change χ (t * (s : ZMod N)) * star (χ (s : ZMod N)) *
      zetaN N ^ (t * (s : ZMod N) + (s : ZMod N)).val = _
    rw [map_mul, mul_assoc (χ t), dirChar_mul_star_of_ne_zero hNp χ hs0, mul_one,
      show t * (s : ZMod N) + (s : ZMod N) = (t + 1) * (s : ZMod N) by ring]
  rw [hexp, sum_congr rfl hinner, sum_comm]
  have ht_eval : ∀ t : ZMod N, ∑ s ∈ Ico 1 N, χ t * zetaN N ^ ((t + 1) * (s : ZMod N)).val =
        χ t * ((if t + 1 = 0 then (N : ℂ) else 0) - 1) := fun t => by
    rw [← mul_sum]; congr 1
    have hrange : range N = insert 0 (Ico 1 N) := by
      ext s; simp only [mem_range, mem_insert, mem_Ico]; omega
    have hg := hgeom_z (t + 1)
    rw [hrange, sum_insert (by simp)] at hg
    simp only [Nat.cast_zero, mul_zero, ZMod.val_zero, pow_zero] at hg
    linear_combination hg
  simp_rw [ht_eval, mul_sub, mul_one, sum_sub_distrib, dirChar_sum_all_eq_zero hNp hχ, sub_zero]
  have hite : ∀ t : ZMod N, χ t * (if t + 1 = 0 then (N : ℂ) else 0) =
      if t = -1 then χ (-1) * (N : ℂ) else 0 := fun t => by
    by_cases ht : t = -1
    · subst ht; simp
    · have hne : t + 1 ≠ 0 := fun h => ht (by linear_combination h)
      simp [ht, hne]
  simp_rw [hite]; rw [Finset.sum_ite_eq', if_pos (mem_univ _), hχ]; ring

private lemma gaussChar_ne_zero {N : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN5 : 5 ≤ N)
    {χ : DC N} (hχ : OddDC N χ) :
    gaussChar N χ ≠ 0 := fun h0 => by
  have hm := gaussChar_mul_star hNp hN5 hχ
  rw [h0, zero_mul] at hm; exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hNp.ne_zero)) hm.symm

private noncomputable def phiChar (N : ℕ) (χ : DC N) :
    ZMod N × ZMod N → ℂ :=
  fun p => if p.1 = 0 then star (χ p.2) else 0

private lemma phiChar_odd {N : ℕ} {χ : DC N} (hχ : OddDC N χ) :
    IsOddPhi N (phiChar N χ) := fun x y => by
  simp only [phiChar, neg_eq_zero]
  by_cases hx : x = 0
  · rw [if_pos hx, if_pos hx]
    have hny : χ (-y) = -χ y := by
      rw [show (-y : ZMod N) = (-1) * y by ring, map_mul, hχ, neg_one_mul]
    rw [hny, star_neg]
  · simp [hx]

private lemma phiFourier2_phiChar {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    {χ : DC N} (hχ : OddDC N χ) (m k : ℕ) :
    phiF2 N (phiChar N χ) m k =
      if (m : ZMod N) = 0 then gaussChar N (star χ) * χ (k : ZMod N) else 0 := by
  by_cases hm : (m : ZMod N) = 0
  · simp only [phiF2, phiChar, hm, ↓reduceIte]
    rw [gaussChar_shift_odd hNp hχ k, mul_comm]
  · simp [phiF2, phiChar, hm]

private noncomputable def eisNC (N : ℕ) (χ : DC N) : ℂ :=
  -((4 : ℂ) * (Real.pi : ℂ) * I * gaussChar N (star χ) / (N : ℂ))

private lemma eisenNormConst_ne_zero {N : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN5 : 5 ≤ N)
    {χ : DC N} (hχ : OddDC N χ) :
    eisNC N χ ≠ 0 := by
  have : Fact (1 < N) := ⟨hNp.one_lt⟩
  have hsodd : OddDC N (star χ) := by change star (χ (-1)) = -1; rw [hχ]; simp
  simp [eisNC, Real.pi_ne_zero, I_ne_zero,
    gaussChar_ne_zero hNp hN5 hsodd, Nat.cast_ne_zero.mpr hNp.ne_zero]

private lemma eisenGenCoeff_phiChar {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    {χ : DC N} (hχ : OddDC N χ) (n : ℕ) :
    eisCoeff N (phiChar N χ) n = if N ∣ n then
        eisNC N χ * (if n = 0 then charL0 N χ / 2 else sigmaChar N χ (n / N))
      else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne_zero
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [dvd_zero, ↓reduceIte, eisCoeff]
    have hB1 : eisB1 N (phiChar N χ) = 0 := by
      refine mul_eq_zero_of_right _ (sum_eq_zero fun u hu => ?_)
      have hu1 := (mem_Ico.mp hu).1
      have huN := (mem_Ico.mp hu).2
      have hne : (u : ZMod N) ≠ 0 := fun h =>
        Nat.not_dvd_of_pos_of_lt hu1 huN ((natCast_eq_zero_iff u N).mp h)
      simp [phiChar, hne]
    have hC0 : eisC0 N (phiChar N χ) = eisNC N χ * (charL0 N χ / 2) := by
      dsimp only [eisC0, eisNC, charL0]
      have hcongr : ∑ r ∈ Ico 1 N, ((r : ℂ) / (N : ℂ)) * phiF2 N (phiChar N χ) 0 r =
          (gaussChar N (star χ) / (N : ℂ)) * ∑ r ∈ Ico 1 N, (r : ℂ) * χ (r : ZMod N) := by
        rw [mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [phiFourier2_phiChar hNp hχ 0 r, Nat.cast_zero, if_pos rfl]; ring
      rw [hcongr]; ring
    rw [hB1, add_zero, hC0]
  · simp only [eisCoeff, if_neg hn0]
    simp_rw [phiFourier2_phiChar hNp hχ]
    by_cases hdvd : N ∣ n
    · obtain ⟨t, rfl⟩ := hdvd
      have ht0 : t ≠ 0 := fun h => hn0 (by simp [h])
      rw [if_pos ⟨t, rfl⟩, mul_div_cancel_left t hNp.pos]
      have hsum : ∑ m ∈ divisors (N * t),
          (if (m : ZMod N) = 0 then gaussChar N (star χ) * χ ((N * t / m : ℕ) : ZMod N) else 0) =
          gaussChar N (star χ) * sigmaChar N χ t := by
        rw [sigmaChar, mul_sum, ← sum_filter]
        refine sum_bij (fun m hm => N * t / m)
          (fun m hm => by
            have hmf := mem_filter.mp hm
            obtain ⟨q, rfl⟩ := (natCast_eq_zero_iff m N).mp hmf.2
            have hqd : q ∣ t := (Nat.mul_dvd_mul_iff_left hNp.pos).mp
              (dvd_of_mem_divisors hmf.1)
            have hq0 : q ≠ 0 := fun h => by
              have hpos := pos_of_mem_divisors hmf.1; subst h; simp at hpos
            rw [Nat.mul_div_mul_left t q hNp.pos]
            exact mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hqd, ht0⟩)
          (fun m₁ hm₁ m₂ hm₂ heq => by
            have d₁ := dvd_of_mem_divisors (mem_filter.mp hm₁).1
            have d₂ := dvd_of_mem_divisors (mem_filter.mp hm₂).1
            have h1 := Nat.mul_div_cancel' d₁
            have h2 := Nat.mul_div_cancel' d₂
            have hpos : 0 < N * t / m₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) d₁)
                (pos_of_mem_divisors (mem_filter.mp hm₁).1)
            exact Nat.eq_of_mul_eq_mul_right hpos (by
              calc m₁ * (N * t / m₁) = N * t := h1
                _ = m₂ * (N * t / m₂) := h2.symm
                _ = m₂ * (N * t / m₁) := by rw [← heq]))
          (fun d hd => by
            have hdd := dvd_of_mem_divisors hd
            have hdpos := pos_of_mem_divisors hd
            have hqpos : 0 < t / d :=
              Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hdd) hdpos
            refine ⟨N * (t / d), mem_filter.mpr
              ⟨mem_divisors.mpr ⟨mul_dvd_mul_left N (Nat.div_dvd_of_dvd hdd), hn0⟩,
               (natCast_eq_zero_iff _ N).mpr (dvd_mul_right N _)⟩, ?_⟩
            rw [Nat.mul_div_mul_left t (t / d) hNp.pos]
            have hmul : (t / d) * d = t := Nat.div_mul_cancel hdd
            calc t / (t / d) = ((t / d) * d) / (t / d) := by rw [hmul]
              _ = d := mul_div_cancel_left d hqpos)
          (fun _ _ => rfl)
      rw [hsum]; dsimp only [eisNC]; ring
    · rw [if_neg hdvd]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun m hm => ?_)
      have hne : (m : ZMod N) ≠ 0 := fun h0 =>
        hdvd (dvd_trans ((natCast_eq_zero_iff m N).mp h0) (dvd_of_mem_divisors hm))
      rw [if_neg hne]

private noncomputable def eisOddC (N : ℕ) (χ : DC N) (t : ℕ) : ℂ :=
  if t = 0 then charL0 N χ / 2 else sigmaChar N χ t

private noncomputable def eisOdd (N : ℕ) (χ : DC N)
    (z : ℍ) : ℂ :=
  (eisNC N χ)⁻¹ * eisGen N (phiChar N χ) z

private lemma eisenOddCoeff_summable (N : ℕ) [NeZero N] (χ : DC N)
    (z : ℍ) :
    Summable (fun t : ℕ => ‖eisOddC N χ t *
      cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ)) ^ t‖) := by
  let q : ℂ := cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ))
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have h1 : Summable (fun t : ℕ => (t : ℝ) * ‖q‖ ^ t) := by
    simpa only [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one (r := ‖q‖) 1
        (by rwa [Real.norm_of_nonneg (norm_nonneg q)]))
  have hdom : Summable (fun t : ℕ =>
      (if t = 0 then ‖eisOddC N χ 0‖ else 0) + (t : ℝ) * ‖q‖ ^ t) :=
    (hasSum_ite_eq 0 ‖eisOddC N χ 0‖).summable.add h1
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_) hdom
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · rw [if_neg ht0, zero_add, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) t)
    dsimp only [eisOddC, sigmaChar]; rw [if_neg ht0]
    have hnorm_le : ∀ d : ℕ, ‖χ (d : ZMod N)‖ ≤ 1 := fun d => by
      by_cases hd : IsUnit (d : ZMod N)
      · obtain ⟨u, hu⟩ := hd
        have hp : (χ (d : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
          rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
            map_one]
        exact (Complex.norm_eq_one_of_pow_eq_one hp Fintype.card_pos.ne').le
      · rw [MulChar.map_nonunit χ hd, norm_zero]; norm_num
    calc ‖∑ d ∈ divisors t, χ (d : ZMod N)‖
        ≤ ∑ d ∈ divisors t, ‖χ (d : ZMod N)‖ := norm_sum_le (divisors t) (fun d => χ (d : ZMod N))
      _ ≤ ∑ _d ∈ divisors t, (1 : ℝ) := Finset.sum_le_sum fun d _ => hnorm_le d
      _ = ((divisors t).card : ℝ) := by simp
      _ ≤ (t : ℝ) := by
          have hsub : divisors t ⊆ Finset.Icc 1 t := fun d hd =>
            Finset.mem_Icc.mpr ⟨pos_of_mem_divisors hd,
              Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) (dvd_of_mem_divisors hd)⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp)

private lemma eisenOddFun_hasSum {N : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN5 : 5 ≤ N)
    {χ : DC N} (hχ : OddDC N χ) (z : ℍ) :
    HasSum (fun t : ℕ => eisOddC N χ t * cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ)) ^ t)
      (eisOdd N χ z) := by
  have hcne := eisenNormConst_ne_zero hNp hN5 hχ
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne_zero
  have hs := (eisenOddCoeff_summable N χ z).of_norm.hasSum
  have hcomp : HasSum
      (fun n : ℕ => (eisNC N χ)⁻¹ * (eisCoeff N (phiChar N χ) n *
          cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (n : ℂ) * (z : ℂ) / (N : ℂ))))
      (∑' t : ℕ, eisOddC N χ t *
        cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ)) ^ t) := by
    have hinj : Function.Injective (fun t : ℕ => N * t) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left hNp.pos h
    refine (Function.Injective.hasSum_iff hinj ?_).mp (hs.congr_fun fun t => ?_)
    · intro n hn
      have hnd : ¬ N ∣ n := fun ⟨t, ht⟩ => hn ⟨t, ht.symm⟩
      rw [eisenGenCoeff_phiChar hNp hχ n, if_neg hnd, zero_mul, mul_zero]
    · dsimp only [comp_apply]
      rw [eisenGenCoeff_phiChar hNp hχ (N * t), if_pos ⟨t, rfl⟩, mul_div_cancel_left t hNp.pos]
      have h0iff : N * t = 0 ↔ t = 0 := ⟨fun h => (mul_eq_zero.mp h).resolve_left hNp.ne_zero,
        fun h => by simp [h]⟩
      have hexp : cexp
          ((2 : ℂ) * (Real.pi : ℂ) * I * ((N * t : ℕ) : ℂ) * (z : ℂ) / (N : ℂ)) =
          cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ)) ^ t := by
        rw [← exp_nat_mul]; congr 1; push_cast; field_simp
      rw [hexp, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
      dsimp only [eisOddC]
      by_cases ht : t = 0 <;> simp [ht, hNp.ne_zero]
  have hts : eisOdd N χ z = ∑' t : ℕ, eisOddC N χ t *
      cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ)) ^ t := by
    rw [eisOdd, eisGen, ← tsum_mul_left, hcomp.tsum_eq]
  exact hts ▸ hs

private lemma eisenOddFun_slash_gamma0 {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    {χ : DC N} (hχ : OddDC N χ)
    {γ : SL2Z} (hγ : γ ∈ Gamma0 N) :
    map (1 : ℤ) (mGL γ) (eisOdd N χ) =
      χ (γ.1 1 1 : ZMod N) • eisOdd N χ := by
  have : Fact (1 < N) := ⟨hNp.one_lt⟩
  have hc0 : (γ.1 1 0 : ZMod N) = 0 := (Gamma0_mem.mp hγ)
  have hdet : (γ.1 0 0 : ZMod N) * (γ.1 1 1 : ZMod N) = 1 := by
    have hd : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
      have h := γ.2; rwa [det_fin_two] at h
    have hdZ := congr_arg (Int.cast : ℤ → ZMod N) hd
    push_cast at hdZ; rw [hc0, mul_zero, sub_zero] at hdZ; exact hdZ
  have hd0 : (γ.1 1 1 : ZMod N) ≠ 0 := fun h => by
    rw [h, mul_zero] at hdet; exact zero_ne_one hdet
  have hact : actPhi N γ (phiChar N χ) = fun p => χ (γ.1 1 1 : ZMod N) * phiChar N χ p := by
    ext ⟨x, y⟩
    dsimp only [actPhi, phiChar]; rw [hc0, zero_mul, sub_zero]
    by_cases hx : x = 0
    · rw [if_pos hx, if_pos (by rw [hx, mul_zero])]
      rw [hx, mul_zero, zero_add, map_mul, star_mul]
      have hch : star (χ (γ.1 0 0 : ZMod N)) = χ (γ.1 1 1 : ZMod N) := by
        have h1 : χ (γ.1 0 0 : ZMod N) * χ (γ.1 1 1 : ZMod N) = 1 := by
          rw [← map_mul, hdet, map_one]
        have h2 := dirChar_mul_star_of_ne_zero hNp χ (x := (γ.1 0 0 : ZMod N))
          (fun h => by rw [h, zero_mul] at hdet; exact zero_ne_one hdet)
        have h0ne : χ (γ.1 0 0 : ZMod N) ≠ 0 := fun h => by
          rw [h, zero_mul] at h1; exact zero_ne_one h1
        exact mul_left_cancel₀ h0ne (h2.trans h1.symm)
      rw [hch, mul_comm]
    · have hne : (γ.1 1 1 : ZMod N) * x ≠ 0 := fun h => by
        have := congr_arg ((γ.1 0 0 : ZMod N) * ·) h
        simp only [← mul_assoc, hdet, one_mul, mul_zero] at this; exact hx this
      rw [if_neg hx, if_neg hne, mul_zero]
  have hlin : eisGen N (fun p => χ (γ.1 1 1 : ZMod N) * phiChar N χ p) =
      fun z => χ (γ.1 1 1 : ZMod N) * eisGen N (phiChar N χ) z := by
    ext z
    have hcoeff : ∀ n : ℕ, eisCoeff N (fun p => χ (γ.1 1 1 : ZMod N) * phiChar N χ p) n =
          χ (γ.1 1 1 : ZMod N) * eisCoeff N (phiChar N χ) n := fun n => by
      have hf : ∀ m k, phiF2 N (fun p => χ (γ.1 1 1 : ZMod N) * phiChar N χ p) m k =
          χ (γ.1 1 1 : ZMod N) * phiF2 N (phiChar N χ) m k := fun m k => by
        simp only [phiF2, mul_sum, mul_assoc]
      rcases eq_or_ne n 0 with rfl | hn0
      · dsimp only [eisCoeff, eisC0, eisB1]
        rw [if_pos rfl, if_pos rfl, mul_add]; congr 1
        · simp_rw [hf, ← mul_assoc, mul_comm _ (χ (γ.1 1 1 : ZMod N)), mul_assoc, ← mul_sum]; ring
        · simp_rw [← mul_sum, ← mul_assoc, mul_comm _ (χ (γ.1 1 1 : ZMod N)),
            mul_assoc, ← mul_sum]; ring
      · simp only [eisCoeff, if_neg hn0, hf, ← mul_sum]; ring
    simp only [eisGen, hcoeff, mul_assoc, tsum_mul_left]
  have hsmul : map (1 : ℤ) (mGL γ) (eisOdd N χ) = (eisNC N χ)⁻¹ •
        map (1 : ℤ) (mGL γ)
          (eisGen N (phiChar N χ)) := by
    ext z; simp only [eisOdd, Pi.smul_apply, smul_eq_mul, sl_app]; ring
  rw [hsmul, eisenGen_slash_sl hNp.two_le γ (phiChar_odd hχ), hact, hlin]
  ext z; simp only [eisOdd, Pi.smul_apply, smul_eq_mul]; ring

private lemma eisenOddFun_slash_S_tendsto {N : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN5 : 5 ≤ N)
    {χ : DC N} (hχ : OddDC N χ) :
    Tendsto
      (map (1 : ℤ) (mGL mS)
        (eisOdd N χ))
      atImInfty
      (nhds (charL0 N (star χ) / (2 * gaussChar N (star χ)))) := by
  have : Fact (1 < N) := ⟨hNp.one_lt⟩
  have hsodd : OddDC N (star χ) := by change star (χ (-1)) = -1; rw [hχ]; simp
  have hgne : gaussChar N (star χ) ≠ 0 := gaussChar_ne_zero hNp hN5 hsodd
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne_zero
  have hfn : map (1 : ℤ) (mGL mS)
      (eisOdd N χ) = fun z =>
        (eisNC N χ)⁻¹ * eisGen N (actPhi N mS (phiChar N χ)) z := by
    have hsm : map (1 : ℤ) (mGL mS)
        (eisOdd N χ) = fun z => (eisNC N χ)⁻¹ * map (1 : ℤ) (mGL mS)
            (eisGen N (phiChar N χ)) z := by
      ext z; simp only [eisOdd, sl_app]; ring
    rw [hsm, eisenGen_slash_sl hNp.two_le mS (phiChar_odd hχ)]
  have hactS : ∀ x y : ZMod N,
      actPhi N mS (phiChar N χ) (x, y) = if y = 0 then star (χ x) else 0 :=
    fun x y => by simp [actPhi, mS, phiChar]
  have hC0 : eisC0 N (actPhi N mS (phiChar N χ)) = 0 := by
    refine mul_eq_zero_of_right _ (sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_)
    refine sum_eq_zero fun s _ => ?_
    rw [hactS]
    by_cases hs : (s : ZMod N) = 0
    · simp [hs, MulChar.map_nonunit χ not_isUnit_zero]
    · simp [hs]
  have hB1 : eisB1 N (actPhi N mS (phiChar N χ)) =
      -((2 : ℂ) * (Real.pi : ℂ) * I / (N : ℂ)) * charL0 N (star χ) := by
    dsimp only [eisB1, charL0]
    have hinner : ∀ u ∈ Ico 1 N,
        ∑ s ∈ range N, actPhi N mS (phiChar N χ) ((u : ZMod N), (s : ZMod N)) =
          (star χ : DC N) (u : ZMod N) := fun u _ => by
      have hrange : range N = insert 0 (Ico 1 N) := by
        ext s; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hrange, sum_insert (by simp)]
      have htail : ∑ s ∈ Ico 1 N, actPhi N mS (phiChar N χ) ((u : ZMod N), (s : ZMod N)) = 0 :=
        sum_eq_zero fun s hs => by
          have hs0 : (s : ZMod N) ≠ 0 := fun h =>
            Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hs).1 (mem_Ico.mp hs).2
              ((natCast_eq_zero_iff s N).mp h)
          rw [hactS, if_neg hs0]
      rw [htail, add_zero, hactS, Nat.cast_zero, if_pos rfl, dirChar_star_apply]
    have hsum : ∑ u ∈ Ico 1 N, ((u : ℂ) / (N : ℂ)) *
        ∑ s ∈ range N, actPhi N mS (phiChar N χ) ((u : ZMod N), (s : ZMod N)) =
        (1 / (N : ℂ)) *
          ∑ u ∈ Ico 1 N, (u : ℂ) * (star χ : DC N) (u : ZMod N) := by
      rw [mul_sum]
      exact sum_congr rfl fun u hu => by rw [hinner u hu]; ring
    rw [hsum]; ring
  rw [hfn]
  have hlim := (eisenGen_tendsto_atImInfty hNp.pos (actPhi N mS (phiChar N χ))).const_mul
    (eisNC N χ)⁻¹
  have hval : (eisNC N χ)⁻¹ * (eisC0 N (actPhi N mS (phiChar N χ)) +
        eisB1 N (actPhi N mS (phiChar N χ))) =
      charL0 N (star χ) / (2 * gaussChar N (star χ)) := by
    rw [hC0, zero_add, hB1]; dsimp only [eisNC]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : I ≠ 0 := I_ne_zero
    field_simp; ring
  rwa [hval] at hlim

private noncomputable def eisProd (N : ℕ) (χ : DC N)
    (z : ℍ) : ℂ :=
  eisOdd N χ z * eisOdd N (star χ) z

private lemma eisenProdFun_hasSum {N : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN5 : 5 ≤ N)
    {χ : DC N} (hχ : OddDC N χ) (z : ℍ) :
    HasSum (fun n : ℕ => prodCoeff N χ n * cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ)) ^ n)
      (eisProd N χ z) := by
  have : Fact (1 < N) := ⟨hNp.one_lt⟩
  have hsodd : OddDC N (star χ) := by change star (χ (-1)) = -1; rw [hχ]; simp
  let q : ℂ := cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ))
  have h1 := eisenOddFun_hasSum hNp hN5 hχ z
  have h2 := eisenOddFun_hasSum hNp hN5 hsodd z
  have hs1 := eisenOddCoeff_summable N χ z
  have hs2 := eisenOddCoeff_summable N (star χ) z
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2
  rw [h1.tsum_eq, h2.tsum_eq] at hcauchy
  have hsc : Summable (fun n : ℕ => ∑ kl ∈ Finset.antidiagonal n,
        (eisOddC N χ kl.1 * q ^ kl.1) * (eisOddC N (star χ) kl.2 * q ^ kl.2)) := by
    let A : ℕ → ℝ := fun k => ‖eisOddC N χ k * q ^ k‖
    let B : ℕ → ℝ := fun l => ‖eisOddC N (star χ) l * q ^ l‖
    have hdom : Summable (fun n : ℕ => ∑ kl ∈ Finset.antidiagonal n, A kl.1 * B kl.2) := by
      refine summable_of_sum_range_le
        (fun n => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (c := (∑' k, A k) * (∑' l, B l)) fun M => ?_
      have h1 : ∑ n ∈ range M, ∑ kl ∈ Finset.antidiagonal n, A kl.1 * B kl.2 =
          ∑ p ∈ (range M).biUnion Finset.antidiagonal, A p.1 * B p.2 :=
        (Finset.sum_biUnion fun a _ b _ hab => Finset.disjoint_left.mpr fun p hpa hpb =>
            hab ((Finset.mem_antidiagonal.mp hpa).symm.trans (Finset.mem_antidiagonal.mp
              hpb))).symm
      have hsub : (range M).biUnion Finset.antidiagonal ⊆
          range M ×ˢ range M := fun p hp => by
        obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
        have hnM := mem_range.mp hn
        have hp' := Finset.mem_antidiagonal.mp hpn
        exact Finset.mem_product.mpr
          ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
      calc ∑ n ∈ range M, ∑ kl ∈ Finset.antidiagonal n, A kl.1 * B kl.2
          ≤ ∑ p ∈ range M ×ˢ range M, A p.1 * B p.2 := by
            rw [h1]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        _ = (∑ k ∈ range M, A k) * (∑ l ∈ range M, B l) := by
            rw [Finset.sum_product, sum_mul]
            exact sum_congr rfl fun k _ => (mul_sum (range M) B (A k)).symm
        _ ≤ (∑' k, A k) * (∑' l, B l) :=
            mul_le_mul (hs1.sum_le_tsum (range M) fun _ _ => norm_nonneg _)
              (hs2.sum_le_tsum (range M) fun _ _ => norm_nonneg _)
              (Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (tsum_nonneg fun _ => norm_nonneg _)
    exact summable_norm_iff.mp (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (norm_sum_le _ _).trans_eq
        (sum_congr rfl fun _ _ => norm_mul _ _)) hdom)
  have hterm : ∀ n : ℕ, (∑ kl ∈ Finset.antidiagonal n,
        (eisOddC N χ kl.1 * q ^ kl.1) * (eisOddC N (star χ) kl.2 * q ^ kl.2)) =
      prodCoeff N χ n * q ^ n := fun n => by
    have hpow : ∑ kl ∈ Finset.antidiagonal n,
        (eisOddC N χ kl.1 * q ^ kl.1) * (eisOddC N (star χ) kl.2 * q ^ kl.2) =
        (∑ kl ∈ Finset.antidiagonal n,
          eisOddC N χ kl.1 * eisOddC N (star χ) kl.2) * q ^ n := by
      rw [sum_mul]
      refine sum_congr rfl fun kl hkl => ?_
      rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
    rw [hpow]; congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => eisOddC N χ a * eisOddC N (star χ) b) n]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Finset.range_one, sum_singleton, Nat.sub_zero, eisOddC,
        prodCoeff, ↓reduceIte]; ring
    · have hsplit : range (n + 1) = insert 0 (insert n (Ico 1 n)) := by
        ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
      have h0notin : 0 ∉ insert n (Ico 1 n) := by simp only [mem_insert, mem_Ico]; omega
      have hnnotin : n ∉ Ico 1 n := by simp
      rw [hsplit, sum_insert h0notin, sum_insert hnnotin, prodCoeff, if_neg hn0]
      have hmid : ∑ j ∈ Ico 1 n, eisOddC N χ j * eisOddC N (star χ) (n - j) =
          ∑ j ∈ Ico 1 n, sigmaChar N χ j * sigmaChar N (star χ) (n - j) :=
        sum_congr rfl fun j hj => by
          have hj' := mem_Ico.mp hj
          simp only [eisOddC, if_neg (by omega : j ≠ 0), if_neg (by omega : n - j ≠ 0)]
      rw [hmid]
      simp only [eisOddC, ↓reduceIte, if_neg hn0, Nat.sub_zero, Nat.sub_self]; ring
  have hhas : HasSum (fun n : ℕ => prodCoeff N χ n * q ^ n)
      (eisOdd N χ z * eisOdd N (star χ) z) := by
    have h0 := hsc.hasSum
    rw [← hcauchy] at h0
    exact h0.congr_fun fun n => (hterm n).symm
  exact hhas

private lemma sl2z_prime_cusp_decomp {N : ℕ} (hNp : Nat.Prime N) (α : SL2Z) :
    α ∈ Gamma0 N ∨ ∃ (γ : SL2Z) (t : ℤ), γ ∈ Gamma0 N ∧
      α = γ * mS * mT ^ t := by
  by_cases hc : (α.1 1 0 : ZMod N) = 0
  · exact Or.inl (Gamma0_mem.mpr hc)
  · right
    have : Fact (Nat.Prime N) := ⟨hNp⟩
    let k : ℤ := ((-(α.1 1 1 : ZMod N) * (α.1 1 0 : ZMod N)⁻¹).val : ℤ)
    let γ : SL2Z := α * mT ^ k * mS⁻¹
    have hTk : (mT ^ k : SL2Z).1 = Matrix.of ![![1, k], ![0, 1]] := coe_T_zpow k
    have hSi : (mS⁻¹ : SL2Z).1 = Matrix.of ![![0, 1], ![-1, 0]] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mS]
    have hγ10 : γ.1 1 0 = -(α.1 1 0 * k + α.1 1 1) := by
      change (α.1 * (mT ^ k).1 * (mS⁻¹).1) 1 0 = _; rw [hTk, hSi]
      simp [mul_apply, sum_univ_two]
    have hγ_mem : γ ∈ Gamma0 N := by
      rw [Gamma0_mem, hγ10]
      have hkZ : (k : ZMod N) = -(α.1 1 1 : ZMod N) * (α.1 1 0 : ZMod N)⁻¹ := by simp [k]
      push_cast; rw [hkZ, mul_comm (α.1 1 0 : ZMod N), mul_assoc, inv_mul_cancel₀ hc, mul_one]
      ring
    refine ⟨γ, -k, hγ_mem, ?_⟩
    simp only [γ, mul_assoc, inv_mul_cancel_left, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

private noncomputable def prodComboS2 {N : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN5 : 5 ≤ N)
    (c : DC N → ℂ)
    (hc0 : ∑ χ ∈ oddChars N, c χ * (charL0 N χ * charL0 N (star χ)) = 0) :
    S2 N :=
  have hodd : ∀ χ ∈ oddChars N, OddDC N χ := fun _ h =>
    ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h).2
  have hsl_prod : ∀ (χ : DC N) (γ : SL2Z) (z : ℍ), map (2 : ℤ) (mGL γ) (eisProd N
    χ) z
    =
        map (1 : ℤ) (mGL γ) (eisOdd N χ) z * map (1 : ℤ) (mGL γ)
            (eisOdd N (star χ)) z := fun χ γ z => by
    simp only [sl_app, eisProd]
    have hz2 : (((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) ^ (-(2 : ℤ))) =
        (((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) ^ (-(1 : ℤ))) *
          (((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) ^ (-(1 : ℤ))) := by
      have hdn : ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) ≠ 0 := by
        simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ z
      rw [← zpow_add₀ hdn]; norm_num
    rw [hz2]; ring
  have hg0_inv : ∀ χ ∈ oddChars N, ∀ γ ∈ Gamma0 N, map (2 : ℤ) (mGL γ) (eisProd N
    χ) =
        eisProd N χ := fun χ hχ γ hγ => by
    have hsodd : OddDC N (star χ) := by change star (χ (-1)) = -1; rw [hodd χ hχ]; simp
    have hd0 : (γ.1 1 1 : ZMod N) ≠ 0 := fun h => by
      have : Fact (1 < N) := ⟨hNp.one_lt⟩
      have hd : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
        have h2 := γ.2; rwa [det_fin_two] at h2
      have hdZ := congr_arg (Int.cast : ℤ → ZMod N) hd
      push_cast at hdZ; rw [Gamma0_mem.mp hγ, h, mul_zero, mul_zero, sub_zero] at hdZ
      exact zero_ne_one hdZ
    ext z
    rw [hsl_prod, eisenOddFun_slash_gamma0 hNp (hodd χ hχ) hγ,
      eisenOddFun_slash_gamma0 hNp hsodd hγ]
    simp only [Pi.smul_apply, smul_eq_mul, dirChar_star_apply, eisProd]
    have hm := dirChar_mul_star_of_ne_zero hNp χ hd0
    calc (χ (γ.1 1 1 : ZMod N) * eisOdd N χ z) *
          (star (χ (γ.1 1 1 : ZMod N)) * eisOdd N (star χ) z)
        = (χ (γ.1 1 1 : ZMod N) * star (χ (γ.1 1 1 : ZMod N))) *
            (eisOdd N χ z * eisOdd N (star χ) z) := by ring
      _ = eisOdd N χ z * eisOdd N (star χ) z := by rw [hm, one_mul]
  let F : ℍ → ℂ := fun z => ∑ χ ∈ oddChars N, c χ * eisProd N χ z
  have hF_g0 : ∀ γ ∈ Gamma0 N,
      map (2 : ℤ) (mGL γ) F = F := fun γ hγ => by
    ext z
    have hsum_sl : map (2 : ℤ) (mGL γ) F z = ∑ χ ∈ oddChars N, c χ * map (2
      : ℤ)
      (mGL γ)
            (eisProd N χ) z := by
      simp only [F, sl_app, sum_mul, mul_assoc]
    rw [hsum_sl]
    exact sum_congr rfl fun χ hχ => by rw [hg0_inv χ hχ γ hγ]
  have hF_zero_infty : IsZeroAtImInfty F := by
    have hχ_lim : ∀ χ ∈ oddChars N, Tendsto (eisProd N χ) atImInfty
          (nhds (charL0 N χ * charL0 N (star χ) / 4)) := fun χ hχ => by
      have hsodd : OddDC N (star χ) := by change star (χ (-1)) = -1; rw [hodd χ hχ]; simp
      have hone : ∀ ψ : DC N, OddDC N ψ → Tendsto (eisOdd N ψ) atImInfty
            (nhds (charL0 N ψ / 2)) := fun ψ hψ => by
        have h0 := eisenGenCoeff_phiChar hNp hψ 0
        simp only [dvd_zero, ↓reduceIte, eisCoeff] at h0
        have hl := (eisenGen_tendsto_atImInfty hNp.pos (phiChar N ψ)).const_mul (eisNC N
          ψ)⁻¹
        rwa [h0, ← mul_assoc, inv_mul_cancel₀ (eisenNormConst_ne_zero hNp hN5 hψ), one_mul] at hl
      have hp := (hone χ (hodd χ hχ)).mul (hone (star χ) hsodd)
      have hv : (charL0 N χ / 2) * (charL0 N (star χ) / 2) =
          charL0 N χ * charL0 N (star χ) / 4 := by ring
      rwa [hv] at hp
    have htot := tendsto_finsetSum (oddChars N) fun χ hχ => (hχ_lim χ hχ).const_mul (c χ)
    have h0 : ∑ χ ∈ oddChars N, c χ * (charL0 N χ * charL0 N (star χ) / 4) = 0 := by
      have heq : ∑ χ ∈ oddChars N, c χ * (charL0 N χ * charL0 N (star χ) / 4) =
          (∑ χ ∈ oddChars N, c χ * (charL0 N χ * charL0 N (star χ))) / 4 := by
        rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
      rw [heq, hc0, zero_div]
    rwa [h0] at htot
  have hF_zero_S : IsZeroAtImInfty
      (map (2 : ℤ) (mGL mS) F) := by
    have hχ_lim : ∀ χ ∈ oddChars N, Tendsto
          (map (2 : ℤ) (mGL mS)
            (eisProd N χ))
          atImInfty
          (nhds (-(charL0 N χ * charL0 N (star χ) / (4 * (N : ℂ))))) := fun χ hχ => by
      have hsodd : OddDC N (star χ) := by change star (χ (-1)) = -1; rw [hodd χ hχ]; simp
      have h1 := eisenOddFun_slash_S_tendsto hNp hN5 (hodd χ hχ)
      have h2 := eisenOddFun_slash_S_tendsto hNp hN5 hsodd
      rw [star_star] at h2
      have hp := (h1.mul h2).congr fun z => (hsl_prod χ mS z).symm
      have hgm := gaussChar_mul_star hNp hN5 (hodd χ hχ)
      have hv : (charL0 N (star χ) / (2 * gaussChar N (star χ))) *
          (charL0 N χ / (2 * gaussChar N χ)) =
          -(charL0 N χ * charL0 N (star χ) / (4 * (N : ℂ))) := by
        rw [div_mul_div_comm, show (2 * gaussChar N (star χ)) * (2 * gaussChar N χ) =
          4 * (gaussChar N χ * gaussChar N (star χ)) by ring, hgm, mul_neg, div_neg,
          mul_comm (charL0 N (star χ))]
      rwa [hv] at hp
    have htot := (tendsto_finsetSum (oddChars N) fun χ hχ =>
      (hχ_lim χ hχ).const_mul (c χ)).congr fun z => by
        show (∑ χ ∈ oddChars N, c χ * map (2 : ℤ) (mGL mS)
              (eisProd N χ) z) =
          map (2 : ℤ) (mGL mS) F z
        simp only [F, sl_app, sum_mul, mul_assoc]
    have h0 : ∑ χ ∈ oddChars N, c χ * (-(charL0 N χ * charL0 N (star χ) / (4 * (N : ℂ)))) =
        0 := by
      have heq : ∑ χ ∈ oddChars N, c χ * (-(charL0 N χ * charL0 N (star χ) / (4 * (N : ℂ)))) =
          -((∑ χ ∈ oddChars N, c χ * (charL0 N χ * charL0 N (star χ))) / (4 * (N : ℂ))) := by
        rw [sum_div, ← Finset.sum_neg_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [heq, hc0, zero_div, neg_zero]
    rw [h0] at htot; exact htot
  { toFun := F
    slash_action_eq' := by
      rintro _ ⟨γ, hγ, rfl⟩
      have hγ0 : γ ∈ Gamma0 N := Gamma0_mem.mpr ((Gamma1_mem N γ).mp hγ).2.2
      exact hF_g0 γ hγ0
    holo' := by
      have hone : ∀ ψ : DC N, MDiff (eisOdd N ψ) :=
        fun ψ => mdifferentiable_const.mul (eisenGen_holo hNp.pos (phiChar N ψ))
      have hsum : ∀ s : Finset (DC N),
          MDiff (fun z => ∑ χ ∈ s, c χ * eisProd N χ z) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using (mdifferentiable_const : MDiff fun _ => (0 : ℂ))
        | insert χ s hns ih =>
          have hterm : MDiff (fun z => c χ * eisProd N χ z) :=
            mdifferentiable_const.mul ((hone χ).mul (hone (star χ)))
          have heq : (fun z => ∑ ψ ∈ insert χ s, c ψ * eisProd N ψ z) =
              fun z => c χ * eisProd N χ z + ∑ ψ ∈ s, c ψ * eisProd N ψ z := by
            ext z; exact sum_insert hns
          rw [heq]; exact hterm.add ih
      exact hsum (oddChars N)
    zero_at_cusps' := by
      intro p hp
      have hpSL : IsCusp p slGL :=
        (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (gamma1Sub N)).mp hp
      obtain ⟨α, rfl⟩ := isCusp_SL2Z_iff'.mp hpSL
      rw [OnePoint.isZeroAt_iff_exists_SL2Z hpSL]
      refine ⟨α, rfl, ?_⟩
      change IsZeroAtImInfty
        (map (2 : ℤ) (mGL α) F)
      have hT_zero : ∀ (G : ℍ → ℂ) (t : ℤ), IsZeroAtImInfty G → IsZeroAtImInfty
            (map (2 : ℤ)
              (mGL (mT ^ t)) G) :=
        fun G t hG => by
          have hTk : (mT ^ t : SL2Z).1 = Matrix.of ![![1, t], ![0, 1]] :=
            coe_T_zpow t
          have heq : map (2 : ℤ)
              (mGL (mT ^ t)) G =
              fun z => G ((t : ℝ) +ᵥ z) := by
            ext z; rw [sl_app, modular_T_zpow_smul, hTk]; simp
          rw [heq, IsZeroAtImInfty]
          have him : Tendsto (fun z : ℍ => (t : ℝ) +ᵥ z)
              atImInfty atImInfty := by
            rw [atImInfty, Filter.tendsto_comap_iff]
            have him_eq : UpperHalfPlane.im ∘ (fun z : ℍ => (t : ℝ) +ᵥ z) =
                UpperHalfPlane.im := by ext z; simp
            rw [him_eq]; exact Filter.tendsto_comap
          exact hG.comp him
      rcases sl2z_prime_cusp_decomp hNp α with hα0 | ⟨γ, t, hγ0, rfl⟩
      · rw [hF_g0 α hα0]; exact hF_zero_infty
      · rw [map_mul, map_mul, slash_mul, slash_mul, hF_g0 γ hγ0]
        exact hT_zero _ t hF_zero_S }

private lemma qExpansion_prodComboS2 {N : ℕ} [NeZero N] (hNp : Nat.Prime N) (hN5 : 5 ≤ N)
    (c : DC N → ℂ)
    (hc0 : ∑ χ ∈ oddChars N, c χ * (charL0 N χ * charL0 N (star χ)) = 0) (n : ℕ) :
    (qExpansion (1 : ℝ)
      ((prodComboS2 hNp hN5 c hc0 : S2 N) :
        ℍ → ℂ)).coeff n =
      ∑ χ ∈ oddChars N, c χ * prodCoeff N χ n := by
  let f : S2 N := prodComboS2 hNp hN5 c hc0
  have h1mem : (1 : ℝ) ∈ (gamma1Sub N).strictPeriods := by
    have hT : mT ∈ Gamma1 N := by rw [Gamma1_mem]; simp [mT]
    rw [Subgroup.mem_strictPeriods_iff]
    refine ⟨mT, hT, ?_⟩
    apply Units.ext; ext i j; change (mT.1 i j : ℝ) = _
    fin_cases i <;> fin_cases j <;> simp [mT]
  have hhas_f : ∀ z : ℍ, HasSum (fun m : ℕ => (∑ χ ∈ oddChars N, c χ * prodCoeff N χ m) •
        Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ m) (f z) := fun z => by
    have hq : Function.Periodic.qParam (1 : ℝ) (z : ℂ) =
        cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ)) := by
      simp [Function.Periodic.qParam, mul_assoc]
    have hfin : ∀ s : Finset (DC N), (∀ χ ∈ s, OddDC N χ) →
        HasSum (fun m : ℕ => (∑ χ ∈ s, c χ * prodCoeff N χ m) * Function.Periodic.qParam (1 : ℝ) (z
          : ℂ) ^ m)
          (∑ χ ∈ s, c χ * eisProd N χ z) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp only [sum_empty, zero_mul]; exact hasSum_zero
      | insert a s ha ih =>
        intro hs
        have h1 : HasSum (fun m : ℕ => (c a * prodCoeff N a m) *
            Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ m) (c a * eisProd N a z) := by
          simp_rw [hq, mul_assoc]
          exact HasSum.mul_left (c a)
            ((eisenProdFun_hasSum hNp hN5 (hs a (Finset.mem_insert_self a s)) z).congr_fun
              fun m => by simp only [mul_assoc])
        have h2 := ih fun χ hχ => hs χ (Finset.mem_insert_of_mem hχ)
        rw [sum_insert ha]
        exact (h1.add h2).congr_fun fun m => by rw [sum_insert ha, add_mul]
    have hres : HasSum (fun m : ℕ => (∑ χ ∈ oddChars N, c χ * prodCoeff N χ m) *
        Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ m) (f z) :=
      hfin (oddChars N) fun _ h =>
        ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h).2
    simpa only [smul_eq_mul] using hres
  exact (ModularFormClass.qExpansion_coeff_unique (h := (1 : ℝ)) zero_lt_one h1mem
    (f := f) hhas_f n).symm

private theorem exists_large_dim
    (M N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 5 ≤ N ∧ Nat.Prime N ∧ N % 3 = 1 ∧
      M ≤ Module.finrank ℂ (S2 N) := by
  obtain ⟨q, N, hN₀, hN5, hNp, hN3, hq⟩ := exists_bert_lvl M N₀
  have : NeZero N := ⟨hNp.ne_zero⟩
  have : FiniteDimensional ℂ (S2 N) := finDim_s2 N
  have hcharL0_star : ∀ χ : DC N,
      charL0 N (star χ) = star (charL0 N χ) := fun χ => by
    simp only [charL0, dirChar_star_apply, star_mul', star_neg, star_div₀, star_one, star_natCast,
      star_sum]
  have hu1_ne : avgPC N 1 0 ≠ 0 := by
    have hpos := sum_odd_L0_pos hNp hN5
    have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hval : avgPC N 1 0 =
        (((2 / ((N - 1 : ℕ) : ℝ)) * ((∑ χ ∈ oddChars N, ‖charL0 N χ‖ ^ 2) / 4) : ℝ) : ℂ) := by
      simp only [avgPC, prodCoeff, ↓reduceIte, Nat.cast_one, map_one, one_re,
        ofReal_one, one_mul, hcharL0_star, star_def, mul_conj,
        normSq_eq_norm_sq]
      push_cast; simp only [sum_div]
    rw [hval, ofReal_ne_zero]; positivity
  let coef : Fin M → DC N → ℂ := fun j χ => (2 / ((N - 1 : ℕ) : ℂ)) *
      ((((χ (q j : ZMod N)).re : ℝ) : ℂ) - (avgPC N (q j) 0 / avgPC N 1 0) * (((χ 1).re : ℝ) : ℂ))
  have hcoef0 : ∀ j : Fin M,
      ∑ χ ∈ oddChars N, coef j χ * (charL0 N χ * charL0 N (star χ)) = 0 := fun j => by
    have hrew : ∀ m : ℕ, (2 / ((N - 1 : ℕ) : ℂ)) *
        ∑ χ ∈ oddChars N, (((χ (m : ZMod N)).re : ℝ) : ℂ) *
          (charL0 N χ * charL0 N (star χ)) = (4 : ℂ) * avgPC N m 0 := fun m => by
      simp only [avgPC, prodCoeff, ↓reduceIte]
      rw [← mul_assoc, mul_comm (4 : ℂ), mul_assoc]; congr 1
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have hexp : ∑ χ ∈ oddChars N, coef j χ * (charL0 N χ * charL0 N (star χ)) =
        (4 : ℂ) * avgPC N (q j) 0 -
          (avgPC N (q j) 0 / avgPC N 1 0) * ((4 : ℂ) * avgPC N 1 0) := by
      rw [← hrew (q j), ← hrew 1]; simp only [coef, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [hexp, ← mul_assoc, mul_comm _ (4 : ℂ), mul_assoc, div_mul_cancel₀ _ hu1_ne, sub_self]
  let f : Fin M → S2 N := fun j =>
    prodComboS2 hNp hN5
      (coef j) (hcoef0 j)
  have hf_coeff : ∀ (j : Fin M) (n : ℕ), (qExpansion (1 : ℝ) ((f j : S2 N) : ℍ → ℂ)).coeff n =
        avgPC N (q j) n -
          (avgPC N (q j) 0 / avgPC N 1 0) * avgPC N 1 n := fun j n => by
    rw [qExpansion_prodComboS2]; simp only [coef, avgPC, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have htri : ∀ (k j : Fin M), k ≤ j → rowComb (k.1 + 1) (fun n =>
        (qExpansion (1 : ℝ) ((f j : S2 N) : ℍ → ℂ)).coeff n) =
        if k = j then 1 else 0 := fun k j hkj => by
    obtain ⟨hq5, hqodd, hNq, hqlo, hqhi, hqN⟩ := hq j
    have hpow_le : 2 ^ (k.1 + 3) ≤ 2 ^ (j.1 + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by have : k.1 ≤ j.1 := hkj; omega)
    have h1bound : 2 * 2 ^ (k.1 + 1 + 2) < N := by
      have hk3 : k.1 + 1 + 2 = k.1 + 3 := by omega
      rw [hk3]
      have : 2 * 2 ^ (k.1 + 3) * 1 ≤ 2 * 2 ^ (j.1 + 3) * q j :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpow_le) (by omega)
      linarith
    have hqbound : 2 * 2 ^ (k.1 + 1 + 2) * q j < N := by
      have hk3 : k.1 + 1 + 2 = k.1 + 3 := by omega
      rw [hk3]
      exact lt_of_le_of_lt
        (Nat.mul_le_mul_right (q j) (Nat.mul_le_mul_left 2 hpow_le)) hqN
    have h2lt : 2 ^ (k.1 + 1 + 1) < q j :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by have : k.1 ≤ j.1 := hkj; omega)) hqlo
    have hlin : rowComb (k.1 + 1) (fun n => avgPC N (q j) n -
          (avgPC N (q j) 0 / avgPC N 1 0) * avgPC N 1 n) =
        rowComb (k.1 + 1) (avgPC N (q j)) - (avgPC N (q j) 0 / avgPC N 1 0) *
            rowComb (k.1 + 1) (avgPC N 1) := by
      simp only [rowComb]; ring
    simp_rw [hf_coeff j]
    rw [hlin, rowComb_avgPC_one hNp hN5 h1bound, mul_zero, sub_zero,
      rowComb_avgPC_tri hNp hN5 hq5 hqodd hNq h2lt hqbound]
    by_cases hkeq : k = j
    · subst hkeq; rw [if_pos rfl, if_pos hqhi]
    · have hklt : k.1 < j.1 := lt_of_le_of_ne hkj (fun h => hkeq (Fin.ext h))
      have hnot : ¬ q j < 2 ^ (k.1 + 1 + 2) := not_lt.mpr
        (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hqlo.le)
      rw [if_neg hkeq, if_neg hnot]
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hind : ∀ m : ℕ, ∀ k : Fin M, k.1 = m → g k = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro k hkm
        let L : S2 N → ℂ := fun h => rowComb (k.1 + 1) fun n =>
          (qExpansion (1 : ℝ) ((h : S2 N) : ℍ → ℂ)).coeff n
        have hq_lin : ∀ n : ℕ, (qExpansion (1 : ℝ)
              (((∑ j : Fin M, g j • f j : S2 N)) : ℍ → ℂ)).coeff n =
              ∑ j : Fin M, g j * (qExpansion (1 : ℝ)
                  ((f j : S2 N) : ℍ → ℂ)).coeff n := fun n => by
          have h1m : (1 : ℝ) ∈ (gamma1Sub N).strictPeriods := by
            have hT : mT ∈ Gamma1 N := by rw [Gamma1_mem]; simp [mT]
            rw [Subgroup.mem_strictPeriods_iff]
            refine ⟨mT, hT, ?_⟩
            apply Units.ext; ext i j; change (mT.1 i j : ℝ) = _
            fin_cases i <;> fin_cases j <;> simp [mT]
          have hsum_f : ∀ s : Finset (Fin M), (qExpansion (1 : ℝ)
                (((∑ j ∈ s, g j • f j : S2 N)) : ℍ → ℂ)).coeff n =
                ∑ j ∈ s, g j * (qExpansion (1 : ℝ)
                  ((f j : S2 N) : ℍ → ℂ)).coeff n := fun s => by
            induction s using Finset.induction_on with
            | empty =>
              change (qExpansion (1 : ℝ) (0 : ℍ → ℂ)).coeff n = 0; simp [qExpansion_zero]
            | insert a s ha ihs =>
              rw [sum_insert ha, sum_insert ha]
              have h1 := congr_arg (PowerSeries.coeff n)
                (ModularForm.qExpansion_add (h := (1 : ℝ)) zero_lt_one h1m
                  (g a • f a) (∑ j ∈ s, g j • f j))
              have h2 := congr_arg (PowerSeries.coeff n)
                (ModularForm.qExpansion_smul (h := (1 : ℝ)) zero_lt_one h1m (g a) (f a))
              simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul] at h1 h2
              have h2' : (qExpansion (1 : ℝ)
                  (((g a • f a : S2 N)) : ℍ → ℂ)).coeff n =
                  g a * (qExpansion (1 : ℝ)
                    ((f a : S2 N) : ℍ → ℂ)).coeff n := h2
              exact (show (qExpansion (1 : ℝ)
                  (((g a • f a + ∑ j ∈ s, g j • f j : S2 N)) :
                    ℍ → ℂ)).coeff n = _ from h1).trans (by rw [h2', ihs])
          exact hsum_f Finset.univ
        have h0 : L (∑ j : Fin M, g j • f j) = 0 := by
          rw [hg]
          have hq0 : ∀ n : ℕ, (qExpansion (1 : ℝ)
              (((0 : S2 N) : ℍ → ℂ))).coeff n = 0 := fun n => by
            change (qExpansion (1 : ℝ) (0 : ℍ → ℂ)).coeff n = 0; rw [qExpansion_zero, map_zero]
          simp only [L, rowComb, hq0]; ring
        have hLsum : L (∑ j : Fin M, g j • f j) = ∑ j : Fin M, g j * L (f j) := by
          simp only [L, rowComb, hq_lin, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
        rw [hLsum] at h0
        have hterm : ∀ j : Fin M, g j * L (f j) = if j = k then g k else 0 := fun j => by
          rcases lt_or_ge j.1 k.1 with hlt | hge
          · have hne : j ≠ k := fun h => by subst h; omega
            rw [if_neg hne, ih j.1 (hkm ▸ hlt) j rfl, zero_mul]
          · dsimp only [L]
            rw [htri k j hge]
            by_cases hjk : j = k
            · subst hjk; simp
            · have hkj : k ≠ j := Ne.symm hjk
              simp [hjk, hkj]
        simp_rw [hterm] at h0; rwa [Finset.sum_ite_eq', if_pos (mem_univ _)] at h0
    exact hind k.1 k rfl
  refine ⟨N, hN₀, hN5, hNp, hN3, ?_⟩
  simpa using hli.fintype_card_le_finrank

private lemma one_strictPer (N : ℕ) :
    (1 : ℝ) ∈ (gamma1Sub N).strictPeriods := by
  have hT : mT ∈ Gamma1 N := by rw [Gamma1_mem]; simp [mT]
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨mT, hT, ?_⟩
  apply Units.ext; ext i j; change (mT.1 i j : ℝ) = _
  fin_cases i <;> fin_cases j <;> simp [mT]

private noncomputable def qCoeff {N : ℕ} (f : S2 N) (m : ℕ) : ℂ :=
  (qExpansion (1 : ℝ) (f : ℍ → ℂ)).coeff m

private lemma qCoeff_hasSum {N : ℕ} (f : S2 N) (z : ℍ) :
    HasSum (fun m : ℕ => qCoeff f m * Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ m) (f z) := by
  have h1 := one_strictPer N
  have : Fact (IsCusp OnePoint.infty (gamma1Sub N)) :=
    ⟨(gamma1Sub N).isCusp_of_mem_strictPeriods zero_lt_one h1⟩
  exact ModularForm.hasSum_qExpansion (f := f) zero_lt_one h1 z

private lemma qCoeff_eq_of_hasSum {N : ℕ} (f : S2 N) {c : ℕ → ℂ}
    (hc : ∀ z : ℍ, HasSum (fun m : ℕ => c m * Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ m) (f z))
    (m : ℕ) : qCoeff f m = c m :=
  (ModularFormClass.qExpansion_coeff_unique (h := (1 : ℝ)) zero_lt_one
    (one_strictPer N) (f := f)
    (fun z => by simpa only [smul_eq_mul] using hc z) m).symm

private lemma s2_ext_qCoeff {N : ℕ} {f g : S2 N}
    (h : ∀ m : ℕ, qCoeff f m = qCoeff g m) : f = g := by
  ext z
  exact (qCoeff_hasSum f z).unique ((qCoeff_hasSum g z).congr_fun fun m => by rw [h m])

private lemma qCoeff_zero {N : ℕ} (m : ℕ) : qCoeff (0 : S2 N) m = 0 := by
  change (qExpansion (1 : ℝ) (0 : ℍ → ℂ)).coeff m = 0; rw [qExpansion_zero, map_zero]

private lemma qCoeff_smul {N : ℕ} (c : ℂ) (f : S2 N) (m : ℕ) :
    qCoeff (c • f) m = c * qCoeff f m := by
  have h := congr_arg (PowerSeries.coeff m)
    (ModularForm.qExpansion_smul (h := (1 : ℝ)) zero_lt_one
      (one_strictPer N) c f)
  simp only [PowerSeries.coeff_smul, smul_eq_mul] at h; exact h

private lemma qCoeff_sub {N : ℕ} (f g : S2 N) (m : ℕ) :
    qCoeff (f - g) m = qCoeff f m - qCoeff g m := by
  have h := congr_arg (PowerSeries.coeff m)
    (ModularForm.qExpansion_sub (h := (1 : ℝ)) zero_lt_one
      (one_strictPer N) f g)
  simp only [map_sub] at h; exact h

private lemma intOn_pet_img
    (hfd_im : ∀ {w : ℂ}, w ∈ fdOpen → 0 < w.im)
    (hmoeb_mul : ∀ (g₁ g₂ : GL2R), 0 < g₁.det.val → 0 < g₂.det.val → ∀ {w : ℂ}, 0 < w.im →
      moebC (g₁ * g₂) w = moebC g₁ (moebC g₂ w))
    (hmoeb_hd : ∀ (g : GL2R), 0 < g.det.val → ∀ {w : ℂ}, 0 < w.im → HasDerivAt (moebC g)
        ((g.det.val : ℂ) / ((g.1 1 0 : ℂ) * w + (g.1 1 1 : ℂ)) ^ 2) w)
    (hcdet : ∀ c : ℂ, LinearMap.det
      ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).toLinearMap = normSq c)
    (hpet_sl : ∀ (g : GL2R), 0 < g.det.val → ∀ (f₁ f₂ : ℍ → ℂ) {w : ℂ}, 0 < w.im →
      petInt (map (2 : ℤ) g f₁) (map (2 : ℤ) g f₂) w =
        normSq ((g.det.val : ℂ) / ((g.1 1 0 : ℂ) * w + (g.1 1 1 : ℂ)) ^ 2) •
          petInt f₁ f₂ (moebC g w))
    (β : GL2R) (hβ : 0 < β.det.val)
    (f g : ℍ → ℂ)
    (hint : IntegrableOn
      (petInt (map (2 : ℤ) β f) (map (2 : ℤ) β g))
      fdOpen volume) :
    IntegrableOn (petInt f g) (moebC β '' fdOpen) volume := by
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun w => ((ContinuousLinearMap.mul ℂ ℂ
      ((β.det.val : ℂ) / ((β.1 1 0 : ℂ) * w + (β.1 1 1 : ℂ)) ^ 2)).restrictScalars ℝ)
  have hfderiv : ∀ w ∈ fdOpen, HasFDerivWithinAt (moebC β) (f' w) fdOpen w := fun w hw => by
    have h1 := (hmoeb_hd β hβ (hfd_im hw)).hasFDerivAt.restrictScalars ℝ
    have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((β.det.val : ℂ) / ((β.1 1 0 : ℂ) * w + (β.1 1 1 : ℂ)) ^ 2)).restrictScalars ℝ = f' w := by
      ext z; simp [f', mul_comm]
    exact (heq ▸ h1).hasFDerivWithinAt
  have hinj : Set.InjOn (moebC β) fdOpen := fun w₁ hw₁ w₂ hw₂ heq => by
    have hinv : 0 < (β⁻¹).det.val := by
      have hm : (β⁻¹).det.val * β.det.val = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      nlinarith
    have h1 := (hmoeb_mul β⁻¹ β hinv hβ (hfd_im hw₁)).symm
    have h2 := (hmoeb_mul β⁻¹ β hinv hβ (hfd_im hw₂)).symm
    have hid : ∀ z : ℂ, moebC 1 z = z := fun z => by simp [moebC]
    rw [inv_mul_cancel, hid] at h1 h2; rw [← h1, heq, h2]
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume meas_fdOpen hfderiv hinj]
  refine hint.congr_fun (fun w hw => ?_) meas_fdOpen
  change petInt (map (2 : ℤ) β f) (map (2 : ℤ) β g) w =
    |LinearMap.det (f' w).toLinearMap| • petInt f g (moebC β w)
  rw [hcdet, abs_of_nonneg (normSq_nonneg _)]; exact hpet_sl β hβ f g (hfd_im hw)

private lemma mdiff_slash_upper {f : ℍ → ℂ} (hf : MDiff f)
    (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) :
    let U := mkGLPos (a : ℝ) (b : ℝ) 0 (d : ℝ) (by
      simp; exact mul_pos (Int.cast_pos.mpr ha) (Int.cast_pos.mpr hd))
    MDiff (map (2 : ℤ) U f) := by
  intro U z
  have hUdet : 0 < U.det.val := by
    rw [mkGLPos_det]; simp; exact mul_pos (Int.cast_pos.mpr ha) (Int.cast_pos.mpr hd)
  rw [mdifferentiableAt_iff]
  let φ : ℂ → ℂ := fun w => ((a : ℂ) * w + (b : ℂ)) / (d : ℂ)
  have hφ_im : ∀ {w : ℂ}, 0 < w.im → 0 < (φ w).im := fun {w} hw => by
    have : φ w = ((a : ℂ) * w + (b : ℂ)) / ((d : ℝ) : ℂ) := by simp [φ]
    rw [this, div_ofReal_im]
    exact div_pos (by simp; exact mul_pos (Int.cast_pos.mpr ha) hw) (Int.cast_pos.mpr hd)
  have hφ_diff : DifferentiableAt ℂ φ (z : ℂ) :=
    ((differentiableAt_id.const_mul (a : ℂ)).add (differentiableAt_const (b : ℂ))).div_const (d
      : ℂ)
  have hf_at : DifferentiableAt ℂ (f ∘ ofComplex) (φ (z : ℂ)) := by
    have h0 := mdifferentiableAt_iff.mp (hf ⟨φ (z : ℂ), hφ_im z.im_pos⟩)
    exact h0
  let C : ℂ := ((U.det.val : ℂ) ^ ((2 : ℤ) - 1)) * ((d : ℂ) ^ (-(2 : ℤ)))
  have hcomp : DifferentiableAt ℂ (fun w => (f ∘ ofComplex) (φ w) * C) (z : ℂ) :=
    (hf_at.comp (z : ℂ) hφ_diff).mul_const C
  refine hcomp.congr_of_eventuallyEq ?_
  have : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [this.mem_nhds z.im_pos] with w hw
  simp only [comp_apply, ofComplex_apply_of_im_pos hw,
    ofComplex_apply_of_im_pos (hφ_im hw)]
  rw [gl_app 2 U hUdet]
  have hsmul : U • (⟨w, hw⟩ : ℍ) = ⟨φ w, hφ_im hw⟩ := by
    ext; rw [glpos_smul_coe U hUdet]; simp [U, mkGLPos, φ]
  have h10 : (U.1 1 0 : ℂ) = 0 := by simp [U, mkGLPos]
  have h11 : (U.1 1 1 : ℂ) = (d : ℂ) := by simp [U, mkGLPos]
  rw [hsmul, h10, h11, zero_mul, zero_add, mul_assoc]

private lemma upper_gamma_intertwine {N : ℕ} (a b d : ℤ) (hDne : a * d ≠ 0) (γ : SL2Z) :
    ∃ δ ∈ Gamma1 N, δ.1 * (Matrix.of ![![a, b], ![0, d]] * γ.1) = Matrix.of ![![a, b], ![0, d]] *
          (γ.1 * (mT ^ ((N : ℤ) * (a * d)) : SL2Z).1) := by
  let D : ℤ := a * d
  let E : M2 ℤ := Matrix.of ![![0, 1], ![0, 0]]
  let Y : M2 ℤ := γ.1 * E * (γ⁻¹ : SL2Z).1
  let A : M2 ℤ := Matrix.of ![![a, b], ![0, d]]
  let Aadj : M2 ℤ := Matrix.of ![![d, -b], ![0, a]]
  have hAadj : Aadj * A = D • (1 : M2 ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Aadj, D, mul_apply, sum_univ_two] <;> ring
  have hTM : (mT ^ ((N : ℤ) * D) : SL2Z).1 = 1 + ((N : ℤ) * D) • E := by
    rw [coe_T_zpow]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  let δM : M2 ℤ := 1 + (N : ℤ) • (A * Y * Aadj)
  have hinter : δM * (A * γ.1) = A * (γ.1 * (mT ^ ((N : ℤ) * D) : SL2Z).1) := by
    have hgg : (γ⁻¹ : SL2Z).1 * γ.1 = 1 := by
      change (γ⁻¹ * γ : SL2Z).1 = (1 : SL2Z).1; rw [inv_mul_cancel]
    have h1 : A * Y * Aadj * A = D • (A * Y) := by
      rw [Matrix.mul_assoc (A * Y) Aadj A, hAadj, Matrix.mul_smul, Matrix.mul_one]
    have h2 : A * Y * γ.1 = A * γ.1 * E := by simp only [Y, Matrix.mul_assoc, hgg, Matrix.mul_one]
    calc δM * (A * γ.1)
        = A * γ.1 + (N : ℤ) • ((A * Y * Aadj * A) * γ.1) := by
          simp only [δM, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = A * γ.1 + ((N : ℤ) * D) • (A * γ.1 * E) := by
          rw [h1, Matrix.smul_mul, h2, smul_smul]
      _ = A * (γ.1 * (mT ^ ((N : ℤ) * D) : SL2Z).1) := by
          rw [hTM, Matrix.mul_add, Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul,
            Matrix.mul_smul, Matrix.mul_assoc]
  have hdetA : A.det = D := by simp [A, D, det_fin_two]
  have hdet_δ : δM.det = 1 := by
    have hd := congr_arg Matrix.det hinter
    simp only [Matrix.det_mul, hdetA, γ.2, (mT ^ ((N : ℤ) * D) : SL2Z).2, mul_one] at hd
    exact mul_right_cancel₀ hDne (by linarith)
  let δ : SL2Z := ⟨δM, hdet_δ⟩
  refine ⟨δ, (Gamma1_mem N δ).mpr ⟨?_, ?_, ?_⟩, hinter⟩
  · change ((1 + (N : ℤ) * ((A * Y * Aadj) 0 0) : ℤ) : ZMod N) = 1; push_cast; simp
  · change ((1 + (N : ℤ) * ((A * Y * Aadj) 1 1) : ℤ) : ZMod N) = 1; push_cast; simp
  · change ((0 + (N : ℤ) * ((A * Y * Aadj) 1 0) : ℤ) : ZMod N) = 0; push_cast; simp

private lemma cuspGood_upper {N : ℕ} [NeZero N]
    (f : S2 N) (a b d : ℤ) (ha : 0 < a) (hd : 0 < d)
    (U : GL2R)
    (hU_eq : (U : M2 ℝ) = (Matrix.of ![![a, b], ![0, d]]).map (Int.castRingHom ℝ)) :
    CuspGood (map (2 : ℤ) U (f : ℍ → ℂ)) := by
  have hpos : 0 < a * d - b * 0 := by simp; exact mul_pos ha hd
  have hU_mk : U = mkGLPos (a : ℝ) (b : ℝ) ((0 : ℤ) : ℝ) (d : ℝ) (by exact_mod_cast hpos) := by
    apply Units.ext; rw [hU_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [mkGLPos]
  have hmd : MDiff (map (2 : ℤ) U (f : ℍ → ℂ)) := by
    have h0 := mdiff_slash_upper f.holo' a b d ha hd
    dsimp only at h0
    have hU0 : U = mkGLPos (a : ℝ) (b : ℝ) 0 (d : ℝ)
        (by simp; exact mul_pos (Int.cast_pos.mpr ha) (Int.cast_pos.mpr hd)) := by
      rw [hU_mk]; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mkGLPos]
    rwa [hU0]
  have hzr : ∀ γ : SL2Z, IsZeroAtImInfty
      (map (2 : ℤ) (mGL γ)
        (map (2 : ℤ) U (f : ℍ → ℂ))) := fun γ => by
    rw [hU_mk]; exact zeroAtInf_glpos f a b 0 d hpos γ
  refine ⟨hmd, hzr, ?_⟩
  let D : ℤ := a * d
  have hDpos : 0 < D := mul_pos ha hd
  let M : ℕ := N * D.natAbs
  have hMpos : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne N))
    (Int.natAbs_pos.mpr hDpos.ne')
  have hMZ : (M : ℤ) = (N : ℤ) * D := by
    simp only [M, Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hDpos]
  refine ⟨M, hMpos, fun γ w => ?_⟩
  by_cases hw : 0 < w.im
  · have hwM : 0 < (w + (M : ℝ)).im := by
      simp only [add_im, ofReal_im, add_zero]; exact hw
    simp only [comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hwM]
    obtain ⟨δ, hδ_mem, hinter⟩ := upper_gamma_intertwine (N := N) a b d hDpos.ne' γ
    rw [← hMZ] at hinter
    have hgl : U * mGL (γ * mT ^ (M : ℤ)) =
        mGL δ * (U * mGL γ) := by
      apply Units.ext
      change (U : M2 ℝ) * ((γ.1 * (mT ^ (M : ℤ) : SL2Z).1).map (Int.castRingHom ℝ)) =
        (δ.1.map (Int.castRingHom ℝ)) * ((U : M2 ℝ) * (γ.1.map (Int.castRingHom ℝ)))
      rw [hU_eq, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, hinter]
    have hsm : mT ^ (M : ℤ) • (⟨w, hw⟩ : ℍ) = ⟨w + (M : ℝ), hwM⟩ := by
      ext; rw [modular_T_zpow_smul, coe_vadd]
      simp only [Int.cast_natCast, ofReal_natCast, add_comm]
    have hTMz : map (2 : ℤ)
        (mGL (mT ^ (M : ℤ)))
        (map (2 : ℤ) (mGL γ)
          (map (2 : ℤ) U (f : ℍ → ℂ))) ⟨w, hw⟩ =
        map (2 : ℤ) (mGL γ)
          (map (2 : ℤ) U (f : ℍ → ℂ)) ⟨w + (M : ℝ), hwM⟩ := by
      rw [sl_app, hsm]
      have h10 : ((mT ^ (M : ℤ) : SL2Z).1 1 0 : ℂ) = 0 := by
        rw [coe_T_zpow]; exact Int.cast_zero
      have h11 : ((mT ^ (M : ℤ) : SL2Z).1 1 1 : ℂ) = 1 := by
        rw [coe_T_zpow]; exact Int.cast_one
      rw [h10, h11, zero_mul, zero_add, one_zpow, mul_one]
    rw [← hTMz]
    have hδf : map (2 : ℤ) (mGL δ)
        (f : ℍ → ℂ) = (f : ℍ → ℂ) :=
      f.slash_action_eq' _ ⟨δ, hδ_mem, rfl⟩
    have hfn : map (2 : ℤ)
        (mGL (mT ^ (M : ℤ)))
        (map (2 : ℤ) (mGL γ)
          (map (2 : ℤ) U (f : ℍ → ℂ))) =
        map (2 : ℤ) (mGL γ)
          (map (2 : ℤ) U (f : ℍ → ℂ)) := by
      rw [← slash_mul, ← map_mul, ← slash_mul, hgl, slash_mul, hδf, slash_mul]
    exact congr_fun hfn ⟨w, hw⟩
  · have hwM : ¬ 0 < (w + (M : ℝ)).im := by
      simp only [add_im, ofReal_im, add_zero]; exact hw
    simp only [comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      ofComplex_apply_of_im_nonpos (not_lt.mp hwM)]

private lemma cuspGood_s2 {N : ℕ} [NeZero N]
    (f : S2 N) : CuspGood (f : ℍ → ℂ) := by
  have h0 := cuspGood_upper f 1 0 1 zero_lt_one zero_lt_one 1
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  simpa only [slash_one] using h0

private lemma s2_inv {N : ℕ} (f : S2 N) :
    SlashInvOn (Gamma1 N) (f : ℍ → ℂ) :=
  fun h hh => f.slash_action_eq' _ ⟨h, hh, rfl⟩

private lemma petSub_symm (H : Subgroup SL2Z) [H.FiniteIndex]
    (f g : ℍ → ℂ) (hf : SlashInvOn H f) (hg : SlashInvOn H g) :
    petSub H f g hf hg = star (petSub H g f hg hf) := by
  have hfin : Finite (SL2Z ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (SL2Z ⧸ H) := Fintype.ofFinite _
  dsimp only [petSub]; rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, star_sum]
  refine sum_congr rfl fun q _ => ?_
  refine Quotient.inductionOn' q fun γ => ?_
  change (∫ w in fdOpen, petInt _ _ w) = star (∫ w in fdOpen, petInt _ _ w)
  have hpt : ∀ (F G : ℍ → ℂ) (w : ℂ),
      petInt F G w = star (petInt G F w) := fun F G w => by
    simp [petInt, mul_comm]
  simp_rw [hpt _ (map (2 : ℤ) (mGL γ⁻¹) g)]; exact integral_conj

private lemma slashInvOn_coset_sum {H K : Subgroup SL2Z} {m : ℕ}
    (τ : Fin m → SL2Z)
    (hτ_mem : ∀ i : Fin m, τ i ∈ K)
    (hτ_inj : ∀ i j : Fin m, τ i * (τ j)⁻¹ ∈ H → i = j)
    (hτ_surj : ∀ g ∈ K, ∃ i : Fin m, g * (τ i)⁻¹ ∈ H)
    {F : ℍ → ℂ} (hF : SlashInvOn H F) :
    SlashInvOn K (fun z => ∑ i : Fin m,
      map (2 : ℤ) (mGL (τ i)) F z) := by
  intro g hg
  have hex : ∀ i : Fin m, ∃ j : Fin m, τ i * g * (τ j)⁻¹ ∈ H :=
    fun i => hτ_surj (τ i * g) (K.mul_mem (hτ_mem i) hg)
  let σ : Fin m → Fin m := fun i => Classical.choose (hex i)
  have hσ : ∀ i : Fin m, τ i * g * (τ (σ i))⁻¹ ∈ H := fun i => Classical.choose_spec (hex i)
  have hσ_inj : Function.Injective σ := fun i₁ i₂ heq => by
    have h1 := hσ i₁
    have h2 := H.inv_mem (hσ i₂)
    rw [heq] at h1
    have hmul := H.mul_mem h1 h2
    have hsimp : (τ i₁ * g * (τ (σ i₂))⁻¹) * (τ i₂ * g * (τ (σ i₂))⁻¹)⁻¹ =
        τ i₁ * (τ i₂)⁻¹ := by group
    rw [hsimp] at hmul; exact hτ_inj i₁ i₂ hmul
  let eσ : Fin m ≃ Fin m := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  ext z
  have hsum : map (2 : ℤ) (mGL g)
      (fun u => ∑ i : Fin m, map (2 : ℤ) (mGL (τ i)) F u) z =
      ∑ i : Fin m, map (2 : ℤ) (mGL g)
        (map (2 : ℤ) (mGL (τ i)) F) z := by
    simp only [sl_app, sum_mul]
  rw [hsum]
  have hterm : ∀ i : Fin m, map (2 : ℤ) (mGL g)
        (map (2 : ℤ) (mGL (τ i)) F) =
      map (2 : ℤ) (mGL (τ (eσ i))) F := fun i => by
    have hfac : τ i * g = (τ i * g * (τ (σ i))⁻¹) * τ (σ i) := by group
    rw [← slash_mul, ← map_mul, hfac, map_mul, slash_mul, hF _ (hσ i)]
    rfl
  simp_rw [hterm]
  exact Equiv.sum_comp eσ fun j => map (2 : ℤ) (mGL (τ j)) F z

private lemma petSub_trace
    {H K : Subgroup SL2Z} [H.FiniteIndex] [K.FiniteIndex] (hHK : H ≤ K)
    {m : ℕ} (τ : Fin m → SL2Z)
    (hτ_mem : ∀ i : Fin m, τ i ∈ K)
    (hτ_inj : ∀ i j : Fin m, τ i * (τ j)⁻¹ ∈ H → i = j)
    (hτ_surj : ∀ g ∈ K, ∃ i : Fin m, g * (τ i)⁻¹ ∈ H)
    {F Y : ℍ → ℂ} (hF : SlashInvOn H F) (hY : SlashInvOn K Y)
    (hFG : CuspGood F) (hYG : CuspGood Y) :
    petSub H F Y hF (fun h hh => hY h (hHK hh)) = petSub K
        (fun z => ∑ i : Fin m, map (2 : ℤ) (mGL (τ i)) F z)
        Y (slashInvOn_coset_sum τ hτ_mem hτ_inj hτ_surj hF) hY := by
  have hfinH : Finite (SL2Z ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have hfinK : Finite (SL2Z ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (SL2Z ⧸ H) := Fintype.ofFinite _
  let _ : Fintype (SL2Z ⧸ K) := Fintype.ofFinite _
  let φ : (SL2Z ⧸ K) × Fin m → SL2Z ⧸ H :=
    fun p => QuotientGroup.mk (Quotient.out p.1 * (τ p.2)⁻¹)
  have hφ_inj : Function.Injective φ := fun ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ heq => by
    have hrel : (Quotient.out r₁ * (τ i₁)⁻¹)⁻¹ * (Quotient.out r₂ * (τ i₂)⁻¹) ∈ H :=
      QuotientGroup.eq.mp heq
    have hrelK : (Quotient.out r₁)⁻¹ * Quotient.out r₂ ∈ K := by
      have h1 := hHK hrel
      have h2 := K.mul_mem (K.mul_mem (K.inv_mem (hτ_mem i₁)) h1) (hτ_mem i₂)
      have hs : (τ i₁)⁻¹ * ((Quotient.out r₁ * (τ i₁)⁻¹)⁻¹ * (Quotient.out r₂ * (τ i₂)⁻¹)) *
          τ i₂ = (Quotient.out r₁)⁻¹ * Quotient.out r₂ := by group
      rwa [hs] at h2
    have hr : r₁ = r₂ := by
      rw [← Quotient.out_eq' r₁, ← Quotient.out_eq' r₂]; exact QuotientGroup.eq.mpr hrelK
    subst hr
    have hs : (Quotient.out r₁ * (τ i₁)⁻¹)⁻¹ * (Quotient.out r₁ * (τ i₂)⁻¹) =
        τ i₁ * (τ i₂)⁻¹ := by group
    rw [hs] at hrel; exact Prod.ext rfl (hτ_inj i₁ i₂ hrel)
  have hφ_surj : Function.Surjective φ := fun q => by
    refine Quotient.inductionOn' q fun δ => ?_
    let r : SL2Z ⧸ K := QuotientGroup.mk δ
    have hg : (Quotient.out r)⁻¹ * δ ∈ K :=
      QuotientGroup.eq.mp (show (QuotientGroup.mk (Quotient.out r) : SL2Z ⧸ K) = r from
        Quotient.out_eq' r)
    obtain ⟨i, hi⟩ := hτ_surj (((Quotient.out r)⁻¹ * δ)⁻¹) (K.inv_mem hg)
    refine ⟨(r, i), QuotientGroup.eq.mpr ?_⟩
    have hinv := H.inv_mem hi
    have hs : ((((Quotient.out r)⁻¹ * δ)⁻¹) * (τ i)⁻¹)⁻¹ =
        (Quotient.out r * (τ i)⁻¹)⁻¹ * δ := by group
    rwa [hs] at hinv
  let e : (SL2Z ⧸ K) × Fin m ≃ SL2Z ⧸ H := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  dsimp only [petSub]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Equiv.sum_comp e,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  let γ : SL2Z := Quotient.out r
  have hr_eq : r = (QuotientGroup.mk γ : SL2Z ⧸ K) := (Quotient.out_eq' r).symm
  have hterm : ∀ i : Fin m, petTerm H F Y hF (fun h hh => hY h (hHK hh)) (e (r, i)) =
        ∫ w in fdOpen, petInt
            (map (2 : ℤ) (mGL (τ i * γ⁻¹)) F)
            (map (2 : ℤ) (mGL γ⁻¹) Y) w := fun i => by
    change ∫ w in fdOpen, petInt
          (map (2 : ℤ) (mGL (γ * (τ i)⁻¹)⁻¹) F)
          (map (2 : ℤ) (mGL (γ * (τ i)⁻¹)⁻¹) Y) w = _
    have hinv : (γ * (τ i)⁻¹)⁻¹ = τ i * γ⁻¹ := by group
    rw [hinv]
    have hYi : map (2 : ℤ) (mGL (τ i * γ⁻¹)) Y =
        map (2 : ℤ) (mGL γ⁻¹) Y := by
      rw [map_mul, slash_mul, hY (τ i) (hτ_mem i)]
    rw [hYi]
  have hYi : ∀ i : Fin m, map (2 : ℤ) (mGL (τ i * γ⁻¹)) Y =
        map (2 : ℤ) (mGL γ⁻¹) Y := fun i => by
    rw [map_mul, slash_mul, hY (τ i) (hτ_mem i)]
  have hint_i : ∀ i : Fin m, IntegrableOn
      (petInt
        (map (2 : ℤ) (mGL (τ i * γ⁻¹)) F)
        (map (2 : ℤ) (mGL γ⁻¹) Y))
      fdOpen volume := fun i => by rw [← hYi i]; exact intOn_pet_fd hFG hYG (τ i * γ⁻¹)
  simp_rw [hterm]
  rw [← integral_finsetSum (Finset.univ : Finset (Fin m)) (fun i _ => hint_i i)]
  conv_rhs => rw [hr_eq]
  change _ = ∫ w in fdOpen, petInt
      (map (2 : ℤ) (mGL γ⁻¹)
        (fun z => ∑ i : Fin m, map (2 : ℤ) (mGL (τ i)) F z))
      (map (2 : ℤ) (mGL γ⁻¹) Y) w
  refine setIntegral_congr_fun meas_fdOpen fun w hw => ?_
  have hw_im : 0 < w.im := hw.1
  simp only [petInt, extH, dif_pos hw_im, ← sum_mul]; congr 1
  simp only [map_mul, slash_mul, sl_app, sum_mul]

private noncomputable def petB {N : ℕ} [NeZero N] (x y : S2 N) : ℂ :=
  petSub (Gamma1 N) (y : ℍ → ℂ) (x : ℍ → ℂ)
    (s2_inv y) (s2_inv x)

private lemma petB_add_right {N : ℕ} [NeZero N]
    (x y₁ y₂ : S2 N) :
    petB x (y₁ + y₂) = petB x y₁ + petB x y₂ := by
  have hfin : Finite (SL2Z ⧸ Gamma1 N) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (SL2Z ⧸ Gamma1 N) := Fintype.ofFinite _
  dsimp only [petB, petSub]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  refine Quotient.inductionOn' q fun γ => ?_
  have hi1 := intOn_pet_fd (cuspGood_s2 y₁) (cuspGood_s2 x) γ⁻¹
  have hi2 := intOn_pet_fd (cuspGood_s2 y₂) (cuspGood_s2 x) γ⁻¹
  change (∫ w in fdOpen, petInt _ _ w) =
    (∫ w in fdOpen, petInt _ _ w) + (∫ w in fdOpen, petInt _ _ w)
  rw [← integral_add hi1 hi2]
  refine setIntegral_congr_fun meas_fdOpen fun w hw => ?_
  simp only [petInt, extH, dif_pos hw.1, sl_app]
  change (y₁ (γ⁻¹ • ⟨w, hw.1⟩) + y₂ (γ⁻¹ • ⟨w, hw.1⟩)) * _ * _ = _; ring

private lemma petB_smul_right {N : ℕ} [NeZero N]
    (x : S2 N) (c : ℂ) (y : S2 N) :
    petB x (c • y) = c * petB x y := by
  have hfin : Finite (SL2Z ⧸ Gamma1 N) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (SL2Z ⧸ Gamma1 N) := Fintype.ofFinite _
  dsimp only [petB, petSub]; rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  refine Quotient.inductionOn' q fun γ => ?_
  change (∫ w in fdOpen, petInt _ _ w) = c * (∫ w in fdOpen, petInt _ _ w)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun meas_fdOpen fun w hw => ?_
  simp only [petInt, extH, dif_pos hw.1, sl_app]
  change (c * y (γ⁻¹ • ⟨w, hw.1⟩)) * _ * _ = _; ring

private lemma petB_symm {N : ℕ} [NeZero N] (x y : S2 N) :
    petB x y = star (petB y x) :=
  petSub_symm (Gamma1 N) _ _ _ _

private lemma petB_pos {N : ℕ} [NeZero N]
    (x : S2 N) (hx : x ≠ 0) : petB x x ≠ 0 := by
  intro h0
  have hfin : Finite (SL2Z ⧸ Gamma1 N) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (SL2Z ⧸ Gamma1 N) := Fintype.ofFinite _
  have hre0 : (petB x x).re = 0 := by rw [h0, zero_re]
  dsimp only [petB, petSub] at hre0; rw [finsum_eq_sum_of_fintype, Complex.re_sum] at hre0
  have hself_re : ∀ (F : ℍ → ℂ) (w : ℂ),
      (petInt F F w).re = ‖extH F w‖ ^ 2 := fun F w => by
    simp only [petInt, star_def, mul_conj, normSq_eq_norm_sq, ofReal_re]
  have hterm_re : ∀ γ : SL2Z, (∫ w in fdOpen, petInt
          (map (2 : ℤ) (mGL γ⁻¹)
            (x : ℍ → ℂ))
          (map (2 : ℤ) (mGL γ⁻¹)
            (x : ℍ → ℂ)) w).re =
      ∫ w in fdOpen, ‖extH (map (2 : ℤ) (mGL γ⁻¹)
          (x : ℍ → ℂ)) w‖ ^ 2 := fun γ => by
    have hi := intOn_pet_fd (cuspGood_s2 x) (cuspGood_s2 x) γ⁻¹
    have hr := (Complex.reCLM.integral_comp_comm hi).symm
    exact hr.trans (integral_congr_ae
      (Eventually.of_forall fun w => hself_re _ w))
  have hnn : ∀ q ∈ (Finset.univ : Finset (SL2Z ⧸ Gamma1 N)),
      0 ≤ (petTerm (Gamma1 N) (x : ℍ → ℂ) (x : ℍ → ℂ)
        (s2_inv x) (s2_inv x) q).re := fun q _ => by
    refine Quotient.inductionOn' q fun γ => ?_
    change 0 ≤ (∫ w in fdOpen, petInt _ _ w).re; rw [hterm_re γ]
    exact setIntegral_nonneg meas_fdOpen fun _ _ => sq_nonneg _
  have h1zero : (petTerm (Gamma1 N) (x : ℍ → ℂ) (x : ℍ → ℂ)
      (s2_inv x) (s2_inv x) (QuotientGroup.mk 1)).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre0 (QuotientGroup.mk 1) (mem_univ _)
  have hint1 : ∫ w in fdOpen, ‖extH (x : ℍ → ℂ) w‖ ^ 2 = 0 := by
    have h := h1zero
    change (∫ w in fdOpen, petInt _ _ w).re = 0 at h
    rw [hterm_re 1, inv_one, map_one, slash_one] at h; exact h
  have hi_sq : IntegrableOn (fun w : ℂ => ‖extH (x : ℍ → ℂ) w‖ ^ 2)
      fdOpen volume := by
    have hi := intOn_pet_fd (cuspGood_s2 x) (cuspGood_s2 x) 1
    rw [map_one, slash_one] at hi
    have hre_i : IntegrableOn
        (fun w : ℂ => (petInt (x : ℍ → ℂ) (x : ℍ → ℂ) w).re)
        fdOpen volume := Complex.reCLM.integrable_comp hi
    exact hre_i.congr_fun (fun w _ => hself_re _ w) meas_fdOpen
  have hae : ∀ᵐ w ∂(volume.restrict fdOpen), ‖extH (x : ℍ → ℂ) w‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) hi_sq).mp hint1
  have hcont_x : Continuous (x : ℍ → ℂ) := x.holo'.continuous
  have hfd_zero : ∀ w ∈ fdOpen, extH (x : ℍ → ℂ) w = 0 := by
    intro w hw
    by_contra hne
    have hpos : 0 < ‖extH (x : ℍ → ℂ) w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hca : ContinuousAt (fun u : ℂ => ‖extH (x : ℍ → ℂ) u‖ ^ 2) w :=
      ((continuousAt_extH hcont_x hw.1).norm).pow 2
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (Filter.inter_mem (isOpen_fdOpen.mem_nhds hw) (hca.eventually (lt_mem_nhds hpos)))
    have hsub : Metric.ball w δ ⊆ fdOpen := fun u hu => (hball hu).1
    have hae_ball : ∀ᵐ u ∂(volume.restrict (Metric.ball w δ)), ‖extH (x : ℍ → ℂ) u‖ ^ 2 = 0 :=
      ae_restrict_of_ae_restrict_of_subset hsub hae
    have hpos_ae : ∀ᵐ u ∂(volume.restrict (Metric.ball w δ)), 0 < ‖extH (x : ℍ → ℂ) u‖ ^ 2 :=
      (ae_restrict_iff' measurableSet_ball).mpr
        (Eventually.of_forall fun u hu => (hball hu).2)
    have _hne_bot : (ae (volume.restrict (Metric.ball w δ))).NeBot := ae_neBot.mpr fun h0 =>
        (Metric.measure_ball_pos volume w hδ).ne' (Measure.restrict_eq_zero.mp h0)
    obtain ⟨u, hu0, hup⟩ := (hae_ball.and hpos_ae).exists
    linarith
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_diff : DifferentiableOn ℂ (extH (x : ℍ → ℂ)) U := fun w hw => by
    have hd := mdifferentiableAt_iff.mp (x.holo' ⟨w, hw⟩)
    have hd' : DifferentiableAt ℂ (extH (x : ℍ → ℂ)) w := by
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hw] with u (hu : 0 < u.im)
      simp [extH, comp_apply, ofComplex_apply_of_im_pos hu, hu]
    exact hd'.differentiableWithinAt
  have hU_an : AnalyticOnNhd ℂ (extH (x : ℍ → ℂ)) U := hU_diff.analyticOnNhd hU_open
  have hU_conn : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let w₀ : ℂ := (2 : ℂ) * I
  have hw₀_fd : w₀ ∈ fdOpen := by
    refine ⟨by simp [w₀], ?_, by simp [w₀]⟩
    simp [w₀, normSq_apply]; norm_num
  have hev0 : extH (x : ℍ → ℂ) =ᶠ[nhds w₀] 0 := by
    filter_upwards [isOpen_fdOpen.mem_nhds hw₀_fd] with u hu
    exact hfd_zero u hu
  have hall := hU_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hw₀_fd.1 hev0
  apply hx; ext z
  have hz := hall z.im_pos
  simpa [extH, z.im_pos] using hz

private lemma gamma0_conj_gamma1 {N : ℕ} {γ h : SL2Z} (hγ : γ ∈ Gamma0 N) (hh : h ∈ Gamma1 N) :
    γ * h * γ⁻¹ ∈ Gamma1 N := by
  have hc0 : (γ.1 1 0 : ZMod N) = 0 := Gamma0_mem.mp hγ
  have hdet : (γ.1 0 0 : ZMod N) * (γ.1 1 1 : ZMod N) = 1 := by
    have hd := congr_arg (Int.cast : ℤ → ZMod N) (sl_det_two γ)
    push_cast at hd; rwa [hc0, mul_zero, sub_zero] at hd
  obtain ⟨hh00, hh11, hh10⟩ := (Gamma1_mem N h).mp hh
  have hinv_mat : (γ⁻¹ : SL2Z).1 = Matrix.of ![![γ.1 1 1, -γ.1 0 1], ![-γ.1 1 0, γ.1 0 0]] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
  rw [Gamma1_mem]
  have hmul : (γ * h * γ⁻¹ : SL2Z).1 = γ.1 * h.1 * (γ⁻¹ : SL2Z).1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hmul, hinv_mat]
    simp only [mul_apply, sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, Int.cast_add, Int.cast_mul, Int.cast_neg, hc0, hh00, hh11, hh10]
    linear_combination hdet
  · rw [hmul, hinv_mat]
    simp only [mul_apply, sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, Int.cast_add, Int.cast_mul, Int.cast_neg, hc0, hh00, hh11, hh10]
    linear_combination hdet
  · rw [hmul, hinv_mat]
    simp only [mul_apply, sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, Int.cast_add, Int.cast_mul, Int.cast_neg, hc0, hh00, hh11, hh10]
    ring

private lemma diam_choose {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    ∃ γ : SL2Z, IsDM N ((u : ZMod N).val : ℤ) γ := by
  have hcop : Coprime (u : ZMod N).val N := (ZMod.isUnit_iff_coprime (u : ZMod N).val N).mp (by
      rw [natCast_zmod_val]; exact u.isUnit)
  exact exists_diam hcop

private noncomputable def s2SlashGamma0 {N : ℕ} [NeZero N] (γ : SL2Z) (hγ : γ ∈ Gamma0 N)
    (f : S2 N) : S2 N where
  toFun := map (2 : ℤ) (mGL γ) (f : ℍ → ℂ)
  slash_action_eq' := by
    rintro _ ⟨h, hh, rfl⟩
    have hconj : γ * h * γ⁻¹ ∈ Gamma1 N := gamma0_conj_gamma1 hγ hh
    have hfac : γ * h = (γ * h * γ⁻¹) * γ := by group
    have hcf : map (2 : ℤ) (mGL (γ * h * γ⁻¹))
        (f : ℍ → ℂ) = (f : ℍ → ℂ) :=
      f.slash_action_eq' _ ⟨γ * h * γ⁻¹, hconj, rfl⟩
    rw [← slash_mul, ← map_mul, hfac, map_mul, slash_mul, hcf]
  holo' := f.holo'.slash 2 (mGL γ)
  zero_at_cusps' := by
    intro c hc
    have hcSL : IsCusp c slGL :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (gamma1Sub N)).mp hc
    obtain ⟨α, rfl⟩ := isCusp_SL2Z_iff'.mp hcSL
    rw [OnePoint.isZeroAt_iff_exists_SL2Z hcSL]
    refine ⟨α, rfl, ?_⟩
    change IsZeroAtImInfty
      (map (2 : ℤ) (mGL α)
        (map (2 : ℤ) (mGL γ) (f : ℍ → ℂ)))
    rw [← slash_mul, ← map_mul]
    have hc' : IsCusp
        (mGL (γ * α) • (OnePoint.infty : OnePoint ℝ))
        (gamma1Sub N) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (gamma1Sub N)).mpr
        (isCusp_SL2Z_iff'.mpr ⟨γ * α, rfl⟩)
    exact f.zero_at_cusps' hc' (mGL (γ * α)) rfl

private noncomputable def diamOp (N : ℕ) [NeZero N]
    (u : (ZMod N)ˣ) : S2 N →ₗ[ℂ] S2 N :=
  let γ := Classical.choose (diam_choose u)
  let hγ := (Classical.choose_spec (diam_choose u)).1
  { toFun := s2SlashGamma0 γ hγ
    map_add' := fun f g => by
      ext z
      show map (2 : ℤ) (mGL γ)
          ((f + g : S2 N) : ℍ → ℂ) z =
        map (2 : ℤ) (mGL γ)
          (f : ℍ → ℂ) z +
        map (2 : ℤ) (mGL γ)
          (g : ℍ → ℂ) z
      simp only [sl_app]; change (f (γ • z) + g (γ • z)) * _ = _; ring
    map_smul' := fun c f => by
      ext z; simp only [RingHom.id_apply]
      show map (2 : ℤ) (mGL γ)
          ((c • f : S2 N) : ℍ → ℂ) z =
        c * map (2 : ℤ) (mGL γ)
          (f : ℍ → ℂ) z
      simp only [sl_app]; change (c * f (γ • z)) * _ = _; ring }

private lemma diamOp_slash {N : ℕ} [NeZero N]
    (u : (ZMod N)ˣ) {d : ℤ} {γ : SL2Z} (hγ : IsDM N d γ)
    (hd : (d : ZMod N) = (u : ZMod N)) (f : S2 N) :
    ((diamOp N u f : S2 N) : ℍ → ℂ) =
      map (2 : ℤ) (mGL γ) (f : ℍ → ℂ) := by
  have hspec := Classical.choose_spec (diam_choose u)
  have hγ' : IsDM N ((u : ZMod N).val : ℤ) γ :=
    ⟨hγ.1, by rw [hγ.2, hd, Int.cast_natCast, natCast_zmod_val]⟩
  exact diam_unique hspec hγ' f

private lemma diamOp_one {N : ℕ} [NeZero N] :
    diamOp N (1 : (ZMod N)ˣ) = LinearMap.id := by
  ext f z
  have h1 : IsDM N 1 (1 : SL2Z) := ⟨(Gamma0 N).one_mem, by simp⟩
  have heq := congr_fun (diamOp_slash 1 h1 (by simp) f) z
  simpa only [map_one, slash_one, LinearMap.id_apply] using heq

private lemma diamOp_mul {N : ℕ} [NeZero N]
    (u₁ u₂ : (ZMod N)ˣ) :
    diamOp N (u₁ * u₂) = (diamOp N u₁).comp (diamOp N u₂) := by
  ext f z
  have h1 := Classical.choose_spec (diam_choose u₁)
  have h2 := Classical.choose_spec (diam_choose u₂)
  let γ₁ := Classical.choose (diam_choose u₁)
  let γ₂ := Classical.choose (diam_choose u₂)
  have h12 : IsDM N (((u₂ : ZMod N).val : ℤ) * ((u₁ : ZMod N).val : ℤ)) (γ₂ * γ₁) :=
    diam_mul h2 h1
  have hd : ((((u₂ : ZMod N).val : ℤ) * ((u₁ : ZMod N).val : ℤ) : ℤ) : ZMod N) =
      ((u₁ * u₂ : (ZMod N)ˣ) : ZMod N) := by
    push_cast; simp [mul_comm]
  have heq := congr_fun (diamOp_slash (u₁ * u₂) h12 hd f) z
  rw [heq, map_mul, slash_mul]
  have he2 : ((diamOp N u₂ f : S2 N) : ℍ → ℂ) =
      map (2 : ℤ) (mGL γ₂) (f : ℍ → ℂ) := rfl
  simp only [LinearMap.comp_apply]
  have he1 := congr_fun (diamOp_slash u₁ h1
    (by simp) (diamOp N u₂ f)) z
  rw [he1, he2]

private lemma diamOp_fun {N : ℕ} [NeZero N]
    {a : ℕ} (hcop : Coprime a N) (f : S2 N) :
    diamondFun N a (f : ℍ → ℂ) =
      ((diamOp N (unitOfCoprime a hcop) f : S2 N) : ℍ → ℂ) := by
  obtain ⟨γ, hγ⟩ := exists_diam hcop
  have h1 : diamondFun N a (f : ℍ → ℂ) =
      map (2 : ℤ) (mGL γ) (f : ℍ → ℂ) := by
    dsimp only [diamondFun]; rw [dif_pos ⟨γ, hγ⟩]
    exact diam_unique (Classical.choose_spec (⟨γ, hγ⟩ : ∃ γ, IsDM N (a : ℤ) γ)) hγ f
  rw [h1]; exact (diamOp_slash (unitOfCoprime a hcop) hγ (by simp) f).symm

private lemma complex_det_mulLeftC (c : ℂ) :
    LinearMap.det ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).toLinearMap =
      normSq c := by
  have heq : ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).toLinearMap =
      ((ContinuousLinearMap.mul ℝ ℂ c).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) := by ext z; rfl
  rw [heq]; exact complex_det_mulLeft c

private lemma petConj (H₁ H₂ : Subgroup SL2Z) [H₁.FiniteIndex] [H₂.FiniteIndex]
    (α : GL2R) (hα : 0 < α.det.val) (eH : H₁ ≃ H₂)
    (heH : ∀ h : H₁, mGL h.1 * α = α * mGL (eH h).1)
    {f g : ℍ → ℂ} (hf : SlashInvOn H₁ f) (hg : SlashInvOn H₁ g)
    (hfg : CuspGood f) (hgg : CuspGood g)
    (hfa : CuspGood (map (2 : ℤ) α f)) (hga : CuspGood (map (2 : ℤ) α g))
    (hfα : SlashInvOn H₂ (map (2 : ℤ) α f)) (hgα : SlashInvOn H₂ (map (2 :
      ℤ) α g))
      :
    petSub H₂ (map (2 : ℤ) α f) (map (2 : ℤ) α g) hfα hgα = petSub H₁ f g
      hf hg :=
  petSub_conj (fun γ _ hw hmw => fdOpen_disjoint_sl γ hw hmw)
    vol_diff_fdOpen (fun g₁ g₂ h1 h2 _ hw => moebiusC_mul g₁ g₂ h1 h2 hw)
    (fun g hg _ hw => moebiusC_im_pos g hg hw)
    (fun g hg _ hw => (moebiusC_hasDerivAt g hg hw).differentiableAt.restrictScalars ℝ)
    (fun β hβ f₁ f₂ _ hEm hE => setInt_pet_img β hβ f₁ f₂ hEm hE)
    (fun β hβ f₁ f₂ hi => intOn_pet_img
      (fun hw => lt_trans (by positivity) (fdOpen_im_gt hw))
      (fun g₁ g₂ h1 h2 _ hw => moebiusC_mul g₁ g₂ h1 h2 hw)
      (fun g hg _ hw => moebiusC_hasDerivAt g hg hw) complex_det_mulLeftC
      (fun g hg f' g' _ hw => petIntegrand_slash_eq g hg f' g' hw) β hβ f₁ f₂ hi)
    H₁ H₂ α hα eH heH hf hg hfg hgg hfa hga

private lemma diamOp_adj {N : ℕ} [NeZero N]
    (u : (ZMod N)ˣ) (x y : S2 N) :
    petB (diamOp N u⁻¹ x) y = petB x (diamOp N u y) := by
  let γ := Classical.choose (diam_choose u)
  have hγ : γ ∈ Gamma0 N := (Classical.choose_spec (diam_choose u)).1
  have hγi : γ⁻¹ ∈ Gamma0 N := (Gamma0 N).inv_mem hγ
  let eH : (Gamma1 N : Subgroup SL2Z) ≃ (Gamma1 N : Subgroup SL2Z) :=
    { toFun := fun h => ⟨γ⁻¹ * h.1 * γ, by simpa using gamma0_conj_gamma1 hγi h.2⟩
      invFun := fun h => ⟨γ * h.1 * γ⁻¹, gamma0_conj_gamma1 hγ h.2⟩
      left_inv := fun h => Subtype.ext (by group)
      right_inv := fun h => Subtype.ext (by group) }
  have heH : ∀ h : (Gamma1 N : Subgroup SL2Z), mGL h.1 * mGL γ = mGL γ * mGL (eH h).1 :=
    fun h => by
      rw [← map_mul, ← map_mul]; apply congr_arg; change h.1 * γ = γ * (γ⁻¹ * h.1 * γ); group
  have hdet : 0 < (mGL γ).det.val := by
    have h : (mGL γ).det.val = 1 := by simp
    linarith
  let x' := diamOp N u⁻¹ x
  have hux' : diamOp N u x' = x := by
    have := congr_arg (fun L : S2 N →ₗ[ℂ] S2 N => L x)
      (diamOp_mul u u⁻¹)
    simp only [mul_inv_cancel, diamOp_one, LinearMap.id_apply, LinearMap.comp_apply] at this
    exact this.symm
  have hiso := petConj (Gamma1 N) (Gamma1 N) (mGL γ) hdet eH heH
    (s2_inv y) (s2_inv x')
    (cuspGood_s2 y) (cuspGood_s2 x')
    (cuspGood_s2 (diamOp N u y))
    (cuspGood_s2 (diamOp N u x'))
    (s2_inv (diamOp N u y))
    (s2_inv (diamOp N u x'))
  have hlhs : petB x (diamOp N u y) =
      petB (diamOp N u x') (diamOp N u y) := by rw [hux']
  rw [hlhs]; exact hiso.symm

private def g1Upper (N p : ℕ) : Subgroup SL2Z where
  carrier := {g : SL2Z | g ∈ Gamma1 N ∧ (p : ℤ) ∣ g.1 0 1}
  one_mem' := ⟨(Gamma1 N).one_mem, by simp⟩
  mul_mem' := fun {g₁ g₂} ⟨h1, hd1⟩ ⟨h2, hd2⟩ => by
    refine ⟨(Gamma1 N).mul_mem h1 h2, ?_⟩
    have hm : (g₁ * g₂ : SL2Z).1 0 1 = g₁.1 0 0 * g₂.1 0 1 + g₁.1 0 1 * g₂.1 1 1 := by
      change (g₁.1 * g₂.1) 0 1 = _; simp [mul_apply, sum_univ_two]
    rw [hm]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_left hd1 _)
  inv_mem' := fun {g} ⟨h1, hd1⟩ => by
    refine ⟨(Gamma1 N).inv_mem h1, ?_⟩
    have hi : (g⁻¹ : SL2Z).1 0 1 = -g.1 0 1 := by
      rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]; rfl
    rw [hi]; exact dvd_neg.mpr hd1

private def g1Lower (N p : ℕ) : Subgroup SL2Z := Gamma1 N ⊓ Gamma0 p

private lemma gamma_mul_le_gamma1Upper (N p : ℕ) :
    Gamma (N * p) ≤ g1Upper N p := fun g hg => by
  obtain ⟨h00, h01, h10, h11⟩ := Gamma_mem.mp hg
  have hdvdN : ∀ {x : ℤ}, (x : ZMod (N * p)) = 0 → (x : ZMod N) = 0 := fun {x} hx =>
    (intCast_zmod_eq_zero_iff_dvd x N).mpr
      (dvd_trans (dvd_mul_right (N : ℤ) (p : ℤ))
        (by simpa [Nat.cast_mul] using (intCast_zmod_eq_zero_iff_dvd x (N * p)).mp hx))
  have hd00 : ((g.1 0 0 - 1 : ℤ) : ZMod (N * p)) = 0 := by rw [Int.cast_sub, h00, Int.cast_one,
    sub_self]
  have hd11 : ((g.1 1 1 - 1 : ℤ) : ZMod (N * p)) = 0 := by rw [Int.cast_sub, h11, Int.cast_one,
    sub_self]
  refine ⟨(Gamma1_mem N g).mpr
    ⟨sub_eq_zero.mp (by simpa using hdvdN hd00),
     sub_eq_zero.mp (by simpa using hdvdN hd11), hdvdN h10⟩, ?_⟩
  exact dvd_trans (dvd_mul_left (p : ℤ) (N : ℤ))
    (by simpa [Nat.cast_mul] using (intCast_zmod_eq_zero_iff_dvd _ (N * p)).mp h01)

private lemma g1U_finIdx (N p : ℕ) [NeZero N] [NeZero p] :
    (g1Upper N p).FiniteIndex := by
  have : NeZero (N * p) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne p)⟩
  exact Subgroup.finiteIndex_of_le (gamma_mul_le_gamma1Upper N p)

private lemma g1L_finIdx (N p : ℕ) [NeZero N] [NeZero p] :
    (g1Lower N p).FiniteIndex := by
  have : NeZero (N * p) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne p)⟩
  refine Subgroup.finiteIndex_of_le fun g hg =>
    ⟨(gamma_mul_le_gamma1Upper N p hg).1, Gamma0_mem.mpr ?_⟩
  have h10 := (Gamma_mem.mp hg).2.2.1
  exact (intCast_zmod_eq_zero_iff_dvd _ p).mpr
    (dvd_trans (dvd_mul_left (p : ℤ) (N : ℤ))
      (by simpa [Nat.cast_mul] using (intCast_zmod_eq_zero_iff_dvd _ (N * p)).mp h10))

private noncomputable def alphaP (p : ℕ) (hp : 0 < p) : GL2R :=
  mkGLPos 1 0 0 (p : ℝ) (by simp; exact Nat.cast_pos.mpr hp)

private noncomputable def betaP (p : ℕ) (hp : 0 < p) : GL2R :=
  mkGLPos (p : ℝ) 0 0 1 (by simp; exact Nat.cast_pos.mpr hp)

private lemma alphaP_det (p : ℕ) (hp : 0 < p) : (alphaP p hp).det.val = (p : ℝ) := by
  rw [alphaP, mkGLPos_det]; ring

private lemma betaP_det (p : ℕ) (hp : 0 < p) : (betaP p hp).det.val = (p : ℝ) := by
  rw [betaP, mkGLPos_det]; ring

private lemma slash_alphaP_inv {p : ℕ} (hp : 0 < p) (f : ℍ → ℂ) :
    map (2 : ℤ) (alphaP p hp)⁻¹ f = map (2 : ℤ) (betaP p hp) f := by
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpne : (p : ℝ) ≠ 0 := hppos.ne'
  have hinv_mat : ((alphaP p hp)⁻¹ : M2 ℝ) =
      Matrix.of ![![(1 : ℝ), 0], ![0, (p : ℝ)⁻¹]] := by
    have hmul : (alphaP p hp : M2 ℝ) *
        Matrix.of ![![(1 : ℝ), 0], ![0, (p : ℝ)⁻¹]] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [alphaP, mkGLPos, mul_apply, sum_univ_two, mul_inv_cancel₀ hpne]
    calc ((alphaP p hp)⁻¹ : M2 ℝ)
        = ((alphaP p hp)⁻¹ : M2 ℝ) * ((alphaP p hp : M2 ℝ) *
              Matrix.of ![![(1 : ℝ), 0], ![0, (p : ℝ)⁻¹]]) := by rw [hmul, Matrix.mul_one]
      _ = Matrix.of ![![(1 : ℝ), 0], ![0, (p : ℝ)⁻¹]] := by
          have hli : ((alphaP p hp)⁻¹ : M2 ℝ) * (alphaP p hp : M2 ℝ) = 1 :=
            congr_arg Units.val (inv_mul_cancel (alphaP p hp))
          rw [← Matrix.mul_assoc, hli, Matrix.one_mul]
  have hdet_i : 0 < ((alphaP p hp)⁻¹).det.val := by
    change 0 < ((alphaP p hp)⁻¹ : M2 ℝ).det; rw [hinv_mat, det_fin_two]; simp [hppos]
  have hdet_b : 0 < (betaP p hp).det.val := by rw [betaP_det]; exact hppos
  have hi_ent : ∀ i j : Fin 2, ((alphaP p hp)⁻¹).1 i j =
      (Matrix.of ![![(1 : ℝ), 0], ![0, (p : ℝ)⁻¹]]) i j :=
    fun i j => congr_fun (congr_fun hinv_mat i) j
  ext z
  rw [gl_app 2 _ hdet_i, gl_app 2 _ hdet_b, betaP_det]
  have hd_eq : (((alphaP p hp)⁻¹).det.val : ℂ) = ((p : ℂ))⁻¹ := by
    change (((alphaP p hp)⁻¹ : M2 ℝ).det : ℂ) = _; rw [hinv_mat, det_fin_two]; simp
  have hsm : (alphaP p hp)⁻¹ • z = betaP p hp • z := by
    ext; rw [glpos_smul_coe _ hdet_i, glpos_smul_coe _ hdet_b,
      hi_ent 0 0, hi_ent 0 1, hi_ent 1 0, hi_ent 1 1]
    simp [betaP, mkGLPos, div_inv_eq_mul, mul_comm]
  have hb10 : ((betaP p hp).1 1 0 : ℂ) = 0 := by simp [betaP, mkGLPos]
  have hb11 : ((betaP p hp).1 1 1 : ℂ) = 1 := by simp [betaP, mkGLPos]
  rw [hsm, hd_eq, hi_ent 1 0, hi_ent 1 1, hb10, hb11]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [of_apply, cons_val_zero, cons_val_one, ofReal_zero,
    zero_mul, zero_add, ofReal_inv, ofReal_natCast,
    show (2 : ℤ) - 1 = 1 by norm_num, zpow_one, mul_one, zpow_neg, zpow_two]
  field_simp

private lemma slashInvOn_alphaP {N p : ℕ} (hp : 0 < p) (f : S2 N) :
    SlashInvOn (g1Upper N p)
      (map (2 : ℤ) (alphaP p hp) (f : ℍ → ℂ)) := by
  rintro g ⟨hg1, hdvd⟩
  have hbp : (p : ℤ) * (g.1 0 1 / (p : ℤ)) = g.1 0 1 := Int.mul_ediv_cancel' hdvd
  have hdet : g.1 0 0 * g.1 1 1 - (g.1 0 1 / (p : ℤ)) * ((p : ℤ) * g.1 1 0) = 1 := by
    calc g.1 0 0 * g.1 1 1 - (g.1 0 1 / (p : ℤ)) * ((p : ℤ) * g.1 1 0)
        = g.1 0 0 * g.1 1 1 - ((p : ℤ) * (g.1 0 1 / (p : ℤ))) * g.1 1 0 := by ring
      _ = 1 := by rw [hbp, sl_det_two g]
  let g' : SL2Z := mkSL (g.1 0 0) (g.1 0 1 / (p : ℤ)) ((p : ℤ) * g.1 1 0) (g.1 1 1) hdet
  have hg'1 : g' ∈ Gamma1 N := by
    obtain ⟨ha, hd, hc⟩ := (Gamma1_mem N g).mp hg1
    refine (Gamma1_mem N g').mpr ⟨ha, hd, ?_⟩
    change (((p : ℤ) * g.1 1 0 : ℤ) : ZMod N) = 0; rw [Int.cast_mul, hc, mul_zero]
  have hcomm : alphaP p hp * mGL g =
      mGL g' * alphaP p hp := by
    apply Units.ext; ext i j
    have hbpR : (p : ℝ) * (((g.1 0 1 / (p : ℤ) : ℤ) : ℝ)) = (g.1 0 1 : ℝ) := by
      exact_mod_cast hbp
    change ((alphaP p hp : M2 ℝ) * (g.1.map (Int.castRingHom ℝ))) i j =
      ((g'.1.map (Int.castRingHom ℝ)) * (alphaP p hp : M2 ℝ)) i j
    fin_cases i <;> fin_cases j <;>
      simp [alphaP, mkGLPos, g', mkSL, mul_apply, sum_univ_two, mul_comm]
    linarith
  have hfg' : map (2 : ℤ) (mGL g')
      (f : ℍ → ℂ) = (f : ℍ → ℂ) :=
    f.slash_action_eq' _ ⟨g', hg'1, rfl⟩
  rw [← slash_mul, hcomm, slash_mul, hfg']

private def eHecke {N p : ℕ} (hp : 0 < p) (hcop : Coprime p N) :
    g1Lower N p ≃ g1Upper N p where
  toFun := fun x =>
    have hdvd : (p : ℤ) ∣ x.1.1 1 0 := (intCast_zmod_eq_zero_iff_dvd _ p).mp (Gamma0_mem.mp x.2.2)
    have hcp : (p : ℤ) * (x.1.1 1 0 / (p : ℤ)) = x.1.1 1 0 := Int.mul_ediv_cancel' hdvd
    ⟨mkSL (x.1.1 0 0) ((p : ℤ) * x.1.1 0 1) (x.1.1 1 0 / (p : ℤ)) (x.1.1 1 1) (by
        calc x.1.1 0 0 * x.1.1 1 1 - ((p : ℤ) * x.1.1 0 1) * (x.1.1 1 0 / (p : ℤ))
            = x.1.1 0 0 * x.1.1 1 1 - x.1.1 0 1 * ((p : ℤ) * (x.1.1 1 0 / (p : ℤ))) := by ring
          _ = 1 := by rw [hcp, sl_det_two x.1]), by
      obtain ⟨ha, hd, hc⟩ := (Gamma1_mem N x.1).mp x.2.1
      refine ⟨(Gamma1_mem N _).mpr ⟨ha, hd, ?_⟩, dvd_mul_right (p : ℤ) _⟩
      refine (intCast_zmod_eq_zero_iff_dvd _ N).mpr
        (hcop.symm.isCoprime.dvd_of_dvd_mul_left ?_)
      change (N : ℤ) ∣ (p : ℤ) * (x.1.1 1 0 / (p : ℤ))
      rw [hcp]; exact (intCast_zmod_eq_zero_iff_dvd _ N).mp hc⟩
  invFun := fun y =>
    have hbp : (p : ℤ) * (y.1.1 0 1 / (p : ℤ)) = y.1.1 0 1 := Int.mul_ediv_cancel' y.2.2
    ⟨mkSL (y.1.1 0 0) (y.1.1 0 1 / (p : ℤ)) ((p : ℤ) * y.1.1 1 0) (y.1.1 1 1) (by
        calc y.1.1 0 0 * y.1.1 1 1 - (y.1.1 0 1 / (p : ℤ)) * ((p : ℤ) * y.1.1 1 0)
            = y.1.1 0 0 * y.1.1 1 1 - ((p : ℤ) * (y.1.1 0 1 / (p : ℤ))) * y.1.1 1 0 := by ring
          _ = 1 := by rw [hbp, sl_det_two y.1]), by
      obtain ⟨ha, hd, hc⟩ := (Gamma1_mem N y.1).mp y.2.1
      refine ⟨(Gamma1_mem N _).mpr ⟨ha, hd, ?_⟩, Gamma0_mem.mpr ?_⟩
      · change (((p : ℤ) * y.1.1 1 0 : ℤ) : ZMod N) = 0; rw [Int.cast_mul, hc, mul_zero]
      · change (((p : ℤ) * y.1.1 1 0 : ℤ) : ZMod p) = 0; simp⟩
  left_inv := fun x => by
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
    have hdvd : (p : ℤ) ∣ x.1.1 1 0 := (intCast_zmod_eq_zero_iff_dvd _ p).mp (Gamma0_mem.mp x.2.2)
    apply Subtype.ext; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact Int.mul_ediv_cancel_left (x.1.1 0 1) hp0
    · exact Int.mul_ediv_cancel' hdvd
    · rfl
  right_inv := fun y => by
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
    apply Subtype.ext; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact Int.mul_ediv_cancel' y.2.2
    · exact Int.mul_ediv_cancel_left (y.1.1 1 0) hp0
    · rfl

private lemma eHecke_comm {N p : ℕ} (hp : 0 < p) (hcop : Coprime p N)
    (h : g1Lower N p) :
    mGL h.1 * alphaP p hp =
      alphaP p hp * mGL (eHecke hp hcop h).1 := by
  rcases h with ⟨h, hh1, hh0⟩
  have hdvd : (p : ℤ) ∣ h.1 1 0 := (intCast_zmod_eq_zero_iff_dvd _ p).mp (Gamma0_mem.mp hh0)
  have hcpR : (p : ℝ) * (((h.1 1 0 / (p : ℤ) : ℤ) : ℝ)) = (h.1 1 0 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' hdvd
  apply Units.ext; ext i j
  change ((h.1.map (Int.castRingHom ℝ)) * (alphaP p hp : M2 ℝ)) i j = ((alphaP p hp : M2 ℝ) *
      ((eHecke hp hcop ⟨h, hh1, hh0⟩).1.1.map (Int.castRingHom ℝ))) i j
  fin_cases i <;> fin_cases j <;>
    simp [alphaP, mkGLPos, eHecke, mkSL, mul_apply, sum_univ_two, mul_comm]
  exact hcpR.symm

private lemma g1U_mul_inv {N p : ℕ} {g₁ g₂ : SL2Z}
    (h1 : g₁ ∈ Gamma1 N) (h2 : g₂ ∈ Gamma1 N) :
    g₁ * g₂⁻¹ ∈ g1Upper N p ↔ (p : ℤ) ∣ (g₁.1 0 1 * g₂.1 0 0 - g₁.1 0 0 * g₂.1 0 1) := by
  have hmem : g₁ * g₂⁻¹ ∈ Gamma1 N := (Gamma1 N).mul_mem h1 ((Gamma1 N).inv_mem h2)
  have h01 : (g₁ * g₂⁻¹ : SL2Z).1 0 1 = g₁.1 0 1 * g₂.1 0 0 - g₁.1 0 0 * g₂.1 0 1 := by
    change (g₁.1 * (g₂⁻¹ : SL2Z).1) 0 1 = _
    rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    simp [mul_apply, sum_univ_two]; ring
  exact ⟨fun h => h01 ▸ h.2, fun h => ⟨hmem, h01.symm ▸ h⟩⟩

private lemma g1L_mul_inv {N p : ℕ} {g₁ g₂ : SL2Z}
    (h1 : g₁ ∈ Gamma1 N) (h2 : g₂ ∈ Gamma1 N) :
    g₁ * g₂⁻¹ ∈ g1Lower N p ↔ (p : ℤ) ∣ (g₁.1 1 0 * g₂.1 1 1 - g₁.1 1 1 * g₂.1 1 0) := by
  have hmem : g₁ * g₂⁻¹ ∈ Gamma1 N := (Gamma1 N).mul_mem h1 ((Gamma1 N).inv_mem h2)
  have h10 : (g₁ * g₂⁻¹ : SL2Z).1 1 0 = g₁.1 1 0 * g₂.1 1 1 - g₁.1 1 1 * g₂.1 1 0 := by
    change (g₁.1 * (g₂⁻¹ : SL2Z).1) 1 0 = _
    rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    simp [mul_apply, sum_univ_two]; ring
  refine ⟨fun h => ?_, fun h => ⟨hmem, Gamma0_mem.mpr ?_⟩⟩
  · have := (intCast_zmod_eq_zero_iff_dvd _ p).mp (Gamma0_mem.mp h.2)
    rwa [h10] at this
  · rw [h10]; exact (intCast_zmod_eq_zero_iff_dvd _ p).mpr h

private lemma T_zpow_mem_gamma1 (N : ℕ) (k : ℤ) : mT ^ k ∈ Gamma1 N := by
  rw [Gamma1_mem, coe_T_zpow]; simp

private lemma bezout_prime_ne {p N : ℕ} (hcop : Coprime p N) :
    (p : ℤ) * ((p : ℤ).gcdA (N : ℤ)) + (N : ℤ) * ((p : ℤ).gcdB (N : ℤ)) = 1 := by
  have h := Int.gcd_eq_gcd_ab (p : ℤ) (N : ℤ)
  have hg : (p : ℤ).gcd (N : ℤ) = 1 := hcop
  rw [hg] at h; simpa using h.symm

private noncomputable def tauCop (N p : ℕ) (hcop : Coprime p N) (i : Fin (p + 1)) : SL2Z :=
  if i.1 < p then mT ^ (i.1 : ℤ)
  else
    let u : ℤ := (p : ℤ).gcdA (N : ℤ)
    let v : ℤ := (p : ℤ).gcdB (N : ℤ)
    mkSL (u * (p : ℤ)) (-v) (v * (N : ℤ) ^ 2) (1 + v * (N : ℤ)) (by
      have hb := bezout_prime_ne hcop
      have hup : u * (p : ℤ) = 1 - v * (N : ℤ) := by linarith
      rw [hup]; ring)

private lemma tauCop_transversal {N p : ℕ} (hp : Nat.Prime p) (hcop : Coprime p N) :
    (∀ i : Fin (p + 1), tauCop N p hcop i ∈ Gamma1 N) ∧
    (∀ i j : Fin (p + 1), tauCop N p hcop i * (tauCop N p hcop j)⁻¹ ∈ g1Upper N p → i = j) ∧
    (∀ g ∈ Gamma1 N, ∃ i : Fin (p + 1), g * (tauCop N p hcop i)⁻¹ ∈ g1Upper N p) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let u : ℤ := (p : ℤ).gcdA (N : ℤ)
  let v : ℤ := (p : ℤ).gcdB (N : ℤ)
  have hb : (p : ℤ) * u + (N : ℤ) * v = 1 := bezout_prime_ne hcop
  have hv_ndvd : ¬ (p : ℤ) ∣ v := fun ⟨t, ht⟩ => by
    have h1 : (p : ℤ) ∣ (1 : ℤ) := ⟨u + (N : ℤ) * t, by rw [ht] at hb; linarith⟩
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h1
    exact not_lt_of_ge hle (by exact_mod_cast hp.one_lt)
  have hmem : ∀ i : Fin (p + 1), tauCop N p hcop i ∈ Gamma1 N := fun i => by
    dsimp only [tauCop]
    split_ifs with hi
    · exact T_zpow_mem_gamma1 N _
    · rw [Gamma1_mem]
      have hup : u * (p : ℤ) = 1 - v * (N : ℤ) := by linarith
      refine ⟨?_, ?_, ?_⟩
      · change ((u * (p : ℤ) : ℤ) : ZMod N) = 1; rw [hup]; push_cast; simp
      · change ((1 + v * (N : ℤ) : ℤ) : ZMod N) = 1; push_cast; simp
      · change ((v * (N : ℤ) ^ 2 : ℤ) : ZMod N) = 0; push_cast; simp
  refine ⟨hmem, ?_, ?_⟩
  · intro i j hij
    have hd := (g1U_mul_inv (hmem i) (hmem j)).mp hij
    dsimp only [tauCop] at hd
    by_cases hi : i.1 < p <;> by_cases hj : j.1 < p
    · simp only [if_pos hi, if_pos hj, coe_T_zpow, of_apply,
        cons_val_zero, cons_val_one, mul_one, one_mul] at hd
      have hz : (i.1 : ZMod p) = (j.1 : ZMod p) := by
        have h0 : (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ZMod p) = 0 :=
          (intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
        push_cast at h0; exact sub_eq_zero.mp h0
      have hv := congr_arg ZMod.val hz
      rw [val_natCast_of_lt hi, val_natCast_of_lt hj] at hv; exact Fin.ext hv
    · rw [if_pos hi, if_neg hj, coe_T_zpow] at hd
      change (p : ℤ) ∣ (i.1 : ℤ) * (u * (p : ℤ)) - 1 * (-v) at hd
      have hvd : (p : ℤ) ∣ v := by
        have h1 : (p : ℤ) ∣ (i.1 : ℤ) * (u * (p : ℤ)) := ⟨(i.1 : ℤ) * u, by ring⟩
        have h2 := dvd_sub hd h1
        exact (show (i.1 : ℤ) * (u * (p : ℤ)) - 1 * (-v) - (i.1 : ℤ) * (u * (p : ℤ)) = v
          by ring) ▸ h2
      exact (hv_ndvd hvd).elim
    · rw [if_neg hi, if_pos hj, coe_T_zpow] at hd
      change (p : ℤ) ∣ (-v) * 1 - (u * (p : ℤ)) * (j.1 : ℤ) at hd
      have hvd : (p : ℤ) ∣ v := by
        have h1 : (p : ℤ) ∣ u * (p : ℤ) * (j.1 : ℤ) := ⟨u * (j.1 : ℤ), by ring⟩
        have h2 := dvd_add hd h1
        exact dvd_neg.mp ((show (-v) * 1 - (u * (p : ℤ)) * (j.1 : ℤ) +
          u * (p : ℤ) * (j.1 : ℤ) = -v by ring) ▸ h2)
      exact (hv_ndvd hvd).elim
    · exact Fin.ext (by omega)
  · intro g hg
    by_cases ha0 : (g.1 0 0 : ZMod p) = 0
    · refine ⟨⟨p, by omega⟩, (g1U_mul_inv hg (hmem ⟨p, by omega⟩)).mpr ?_⟩
      simp only [tauCop, lt_self_iff_false, ↓reduceIte, mkSL, of_apply,
        cons_val_zero, cons_val_one]
      have hpa : (p : ℤ) ∣ g.1 0 0 := (intCast_zmod_eq_zero_iff_dvd _ p).mp ha0
      exact dvd_sub (⟨g.1 0 1 * u, by ring⟩) (dvd_mul_of_dvd_left hpa _)
    · let r : ℕ := ((g.1 0 1 : ZMod p) * (g.1 0 0 : ZMod p)⁻¹).val
      have hr : r < p := val_lt _
      refine ⟨⟨r, by omega⟩, (g1U_mul_inv hg (hmem ⟨r, by omega⟩)).mpr ?_⟩
      simp only [tauCop, if_pos hr, coe_T_zpow, of_apply,
        cons_val_zero, cons_val_one, mul_one]
      apply (intCast_zmod_eq_zero_iff_dvd _ p).mp; push_cast; simp only [r, natCast_zmod_val]
      have hc : (g.1 0 0 : ZMod p) * ((g.1 0 1 : ZMod p) * (g.1 0 0 : ZMod p)⁻¹) =
          (g.1 0 1 : ZMod p) := by
        rw [mul_comm (g.1 0 0 : ZMod p), mul_assoc, inv_mul_cancel₀ ha0, mul_one]
      rw [hc, sub_self]

private def rhoCop (N p : ℕ) (hcop : Coprime p N) (i : Fin (p + 1)) : SL2Z :=
  if i.1 < p then mkSL 1 0 ((i.1 : ℤ) * (N : ℤ)) 1 (by ring)
  else
    let u : ℤ := (p : ℤ).gcdA (N : ℤ)
    let v : ℤ := (p : ℤ).gcdB (N : ℤ)
    mkSL (1 + v * (N : ℤ)) (-(v * (N : ℤ))) (v * (N : ℤ)) (u * (p : ℤ)) (by
      have hb := bezout_prime_ne hcop
      have hup : u * (p : ℤ) = 1 - v * (N : ℤ) := by linarith
      rw [hup]; ring)

private lemma rhoCop_transversal {N p : ℕ} (hp : Nat.Prime p) (hcop : Coprime p N) :
    (∀ i : Fin (p + 1), rhoCop N p hcop i ∈ Gamma1 N) ∧
    (∀ i j : Fin (p + 1), rhoCop N p hcop i * (rhoCop N p hcop j)⁻¹ ∈ g1Lower N p → i = j) ∧
    (∀ g ∈ Gamma1 N, ∃ i : Fin (p + 1), g * (rhoCop N p hcop i)⁻¹ ∈ g1Lower N p) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let u : ℤ := (p : ℤ).gcdA (N : ℤ)
  let v : ℤ := (p : ℤ).gcdB (N : ℤ)
  have hb : (p : ℤ) * u + (N : ℤ) * v = 1 := bezout_prime_ne hcop
  have hNp0 : (N : ZMod p) ≠ 0 := fun h0 => by
    have hd : (p : ℤ) ∣ (N : ℤ) := by
      exact_mod_cast (natCast_eq_zero_iff N p).mp h0
    obtain ⟨t, ht⟩ := hd
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨u + t * v, by rw [ht] at hb; linarith⟩
    exact not_lt_of_ge hle (by exact_mod_cast hp.one_lt)
  have hvn0 : ((v * (N : ℤ) : ℤ) : ZMod p) ≠ 0 := fun h0 => by
    have hbZ := congr_arg (Int.cast : ℤ → ZMod p) hb
    push_cast at hbZ
    have h0' : (N : ZMod p) * (v : ZMod p) = 0 := by push_cast at h0; linear_combination h0
    rw [natCast_self, zero_mul, zero_add, h0'] at hbZ; exact zero_ne_one hbZ
  have hmem : ∀ i : Fin (p + 1), rhoCop N p hcop i ∈ Gamma1 N := fun i => by
    dsimp only [rhoCop]
    split_ifs with hi
    · rw [Gamma1_mem]; refine ⟨by simp [mkSL], by simp [mkSL], ?_⟩
      change (((i.1 : ℤ) * (N : ℤ) : ℤ) : ZMod N) = 0; push_cast; simp
    · rw [Gamma1_mem]
      have hup : u * (p : ℤ) = 1 - v * (N : ℤ) := by linarith
      refine ⟨?_, ?_, ?_⟩
      · change ((1 + v * (N : ℤ) : ℤ) : ZMod N) = 1; push_cast; simp
      · change ((u * (p : ℤ) : ℤ) : ZMod N) = 1; rw [hup]; push_cast; simp
      · change ((v * (N : ℤ) : ℤ) : ZMod N) = 0; push_cast; simp
  refine ⟨hmem, ?_, ?_⟩
  · intro i j hij
    have hd0 := (g1L_mul_inv (hmem i) (hmem j)).mp hij
    have hd : ((((rhoCop N p hcop i).1 1 0 * (rhoCop N p hcop j).1 1 1 -
        (rhoCop N p hcop i).1 1 1 * (rhoCop N p hcop j).1 1 0 : ℤ) : ZMod p)) = 0 :=
      (intCast_zmod_eq_zero_iff_dvd _ p).mpr hd0
    dsimp only [rhoCop] at hd
    by_cases hi : i.1 < p <;> by_cases hj : j.1 < p
    · rw [if_pos hi, if_pos hj] at hd
      have hsub : ((i.1 : ZMod p) - (j.1 : ZMod p)) * (N : ZMod p) = 0 := by
        have h1 : (((i.1 : ℤ) * (N : ℤ) * 1 - 1 * ((j.1 : ℤ) * (N : ℤ)) : ℤ) : ZMod p) = 0 := hd
        push_cast at h1; linear_combination h1
      have hz := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hNp0)
      have hv := congr_arg ZMod.val hz
      rw [val_natCast_of_lt hi, val_natCast_of_lt hj] at hv; exact Fin.ext hv
    · rw [if_pos hi, if_neg hj] at hd
      have h1 : (((i.1 : ℤ) * (N : ℤ) * (u * (p : ℤ)) - 1 * (v * (N : ℤ)) : ℤ) : ZMod p) = 0 := hd
      push_cast at h1; rw [natCast_self, mul_zero, mul_zero, zero_sub, one_mul, neg_eq_zero] at h1
      exact (hvn0 (by push_cast; exact h1)).elim
    · rw [if_neg hi, if_pos hj] at hd
      have h1 : ((v * (N : ℤ) * 1 - u * (p : ℤ) * ((j.1 : ℤ) * (N : ℤ)) : ℤ) : ZMod p) = 0 := hd
      push_cast at h1; rw [natCast_self, mul_zero, zero_mul, sub_zero, mul_one] at h1
      exact (hvn0 (by push_cast; exact h1)).elim
    · exact Fin.ext (by omega)
  · intro g hg
    by_cases hd0 : (g.1 1 1 : ZMod p) = 0
    · refine ⟨⟨p, by omega⟩, (g1L_mul_inv hg (hmem ⟨p, by omega⟩)).mpr ?_⟩
      simp only [rhoCop, lt_self_iff_false, ↓reduceIte, mkSL, of_apply,
        cons_val_zero, cons_val_one]
      apply (intCast_zmod_eq_zero_iff_dvd _ p).mp; push_cast; simp [hd0]
    · let r : ℕ := ((g.1 1 0 : ZMod p) * (g.1 1 1 : ZMod p)⁻¹ * (N : ZMod p)⁻¹).val
      have hr : r < p := val_lt _
      have hrho : rhoCop N p hcop ⟨r, by omega⟩ = mkSL 1 0 ((r : ℤ) * (N : ℤ)) 1 (by ring) := by
        simp [rhoCop, hr]
      refine ⟨⟨r, by omega⟩, (g1L_mul_inv hg (hmem ⟨r, by omega⟩)).mpr ?_⟩
      rw [hrho]; change (p : ℤ) ∣ g.1 1 0 * 1 - g.1 1 1 * ((r : ℤ) * (N : ℤ))
      apply (intCast_zmod_eq_zero_iff_dvd _ p).mp; push_cast
      have hrZ : (r : ZMod p) = (g.1 1 0 : ZMod p) * (g.1 1 1 : ZMod p)⁻¹ * (N : ZMod p)⁻¹ :=
        natCast_zmod_val _
      rw [mul_one, hrZ]
      have hc : (g.1 1 1 : ZMod p) *
          ((g.1 1 0 : ZMod p) * (g.1 1 1 : ZMod p)⁻¹ * (N : ZMod p)⁻¹ * (N : ZMod p)) =
          (g.1 1 0 : ZMod p) := by
        rw [mul_assoc (_ * _), inv_mul_cancel₀ hNp0, mul_one, mul_comm (g.1 1 1 : ZMod p),
          mul_assoc, inv_mul_cancel₀ hd0, mul_one]
      rw [hc, sub_self]

private lemma tauSame_transversal {N : ℕ} (hN : 1 ≤ N) :
    let τ : Fin N → SL2Z := fun i => mT ^ (i.1 : ℤ)
    (∀ i : Fin N, τ i ∈ Gamma1 N) ∧
    (∀ i j : Fin N, τ i * (τ j)⁻¹ ∈ g1Upper N N → i = j) ∧
    (∀ g ∈ Gamma1 N, ∃ i : Fin N, g * (τ i)⁻¹ ∈ g1Upper N N) := by
  have : NeZero N := ⟨by omega⟩
  intro τ
  have hmem : ∀ i : Fin N, τ i ∈ Gamma1 N := fun i => T_zpow_mem_gamma1 N _
  refine ⟨hmem, ?_, ?_⟩
  · intro i j hij
    have hd := (intCast_zmod_eq_zero_iff_dvd _ N).mpr
      ((g1U_mul_inv (hmem i) (hmem j)).mp hij)
    simp only [τ, coe_T_zpow, of_apply, cons_val_zero,
      cons_val_one, mul_one, one_mul, Int.cast_sub, Int.cast_natCast] at hd
    have hv := congr_arg ZMod.val (sub_eq_zero.mp hd)
    rw [val_natCast_of_lt i.2, val_natCast_of_lt j.2] at hv; exact Fin.ext hv
  · intro g hg
    have ha1 : (g.1 0 0 : ZMod N) = 1 := ((Gamma1_mem N g).mp hg).1
    let r : ℕ := (g.1 0 1 : ZMod N).val
    refine ⟨⟨r, val_lt _⟩, (g1U_mul_inv hg (hmem ⟨r, val_lt _⟩)).mpr ?_⟩
    simp only [τ, coe_T_zpow, of_apply, cons_val_zero, cons_val_one, mul_one]
    apply (intCast_zmod_eq_zero_iff_dvd _ N).mp; push_cast; simp [r, ha1]

private noncomputable def cosetSumS2 {N p m : ℕ} [NeZero N] (hp : 0 < p)
    (τ : Fin m → SL2Z)
    (hτ_mem : ∀ i : Fin m, τ i ∈ Gamma1 N)
    (hτ_inj : ∀ i j : Fin m, τ i * (τ j)⁻¹ ∈ g1Upper N p → i = j)
    (hτ_surj : ∀ g ∈ Gamma1 N, ∃ i : Fin m, g * (τ i)⁻¹ ∈ g1Upper N p)
    (f : S2 N) : S2 N :=
  let F : ℍ → ℂ := map (2 : ℤ) (alphaP p hp) (f : ℍ → ℂ)
  have hF_hol : MDiff F := by
    have h0 := mdiff_slash_upper f.holo' 1 0 (p : ℤ) zero_lt_one (Int.natCast_pos.mpr hp)
    have hU : mkGLPos ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) 0 ((p : ℤ) : ℝ)
        (by simp [hp]) = alphaP p hp := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [alphaP, mkGLPos]
    dsimp only at h0; rwa [hU] at h0
  { toFun := fun z => ∑ i : Fin m, map (2 : ℤ) (mGL (τ i)) F z
    slash_action_eq' := by
      rintro _ ⟨g, hg, rfl⟩
      exact slashInvOn_coset_sum τ hτ_mem hτ_inj hτ_surj (slashInvOn_alphaP hp f) g hg
    holo' := by
      have hs : ∀ s : Finset (Fin m), MDiff fun z => ∑ i ∈ s, map (2 : ℤ) (mGL (τ i)) F
        z
        := fun s => by
          induction s using Finset.induction_on with
          | empty => simpa using (mdifferentiable_const : MDiff fun _ => (0 : ℂ))
          | insert a s ha ih =>
            have heq : (fun z => ∑ i ∈ insert a s, map (2 : ℤ) (mGL (τ i)) F z) =
                fun z => map (2 : ℤ) (mGL (τ a)) F z + ∑ i ∈ s,
                    map (2 : ℤ) (mGL (τ i)) F z := by
              ext z; exact sum_insert ha
            rw [heq]; exact (hF_hol.slash 2 _).add ih
      exact hs Finset.univ
    zero_at_cusps' := by
      intro c hc
      have hcSL : IsCusp c slGL :=
        (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (gamma1Sub N)).mp hc
      obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hcSL
      rw [OnePoint.isZeroAt_iff_exists_SL2Z hcSL]
      refine ⟨γ, rfl, ?_⟩
      change Tendsto _ atImInfty (nhds 0)
      have h0p : 0 < (1 : ℤ) * (p : ℤ) - 0 * 0 := by simp [hp]
      have hU : mkGLPos ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((p : ℤ) : ℝ)
          (by exact_mod_cast h0p) = alphaP p hp := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [alphaP, mkGLPos]
      have hone : ∀ i : Fin m, Tendsto
          (map (2 : ℤ) (mGL (τ i * γ)) F)
          atImInfty (nhds 0) := fun i => by
        have h := zeroAtInf_glpos f 1 0 0 (p : ℤ) h0p (τ i * γ)
        rwa [hU] at h
      have hsum_eq : ∀ z : ℍ, (∑ i : Fin m, map (2 : ℤ) (mGL (τ i * γ)) F z) =
        map (2 : ℤ) (mGL γ)
            (fun u => ∑ i : Fin m, map (2 : ℤ) (mGL (τ i)) F u) z :=
        fun z => by
          simp only [map_mul, slash_mul, sl_app, sum_mul]
      have ht0 := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun i _ => hone i
      rw [Finset.sum_const_zero] at ht0; exact ht0.congr hsum_eq }

private lemma slash_alphaP_T_nat {p : ℕ} (hp : 0 < p) (b : ℕ) (f : ℍ → ℂ)
    (z : ℍ) :
    map (2 : ℤ) (mGL (mT ^ (b : ℤ)))
      (map (2 : ℤ) (alphaP p hp) f) z =
      (1 / (p : ℂ)) * f (upperHalfShift 1 b p zero_lt_one hp z) := by
  have hdet : 0 < (alphaP p hp).det.val := by rw [alphaP_det]; exact Nat.cast_pos.mpr hp
  rw [sl_app, gl_app 2 (alphaP p hp) hdet, alphaP_det]
  have h10T : ((mT ^ (b : ℤ) : SL2Z).1 1 0 : ℂ) = 0 := by rw [coe_T_zpow]; simp
  have h11T : ((mT ^ (b : ℤ) : SL2Z).1 1 1 : ℂ) = 1 := by rw [coe_T_zpow]; simp
  have h10A : ((alphaP p hp).1 1 0 : ℂ) = 0 := by simp [alphaP, mkGLPos]
  have h11A : ((alphaP p hp).1 1 1 : ℂ) = (p : ℂ) := by simp [alphaP, mkGLPos]
  have hsm : alphaP p hp • (mT ^ (b : ℤ) • z) =
      upperHalfShift 1 b p zero_lt_one hp z := by
    ext
    rw [glpos_smul_coe _ hdet, modular_T_zpow_smul, coe_vadd]
    simp [alphaP, mkGLPos, upperHalfShift, add_comm]
  rw [h10T, h11T, h10A, h11A, hsm]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one, zero_mul, zero_add, mul_one,
    zpow_neg, zpow_two, ofReal_natCast]
  field_simp

private lemma slash_betaP_apply {p : ℕ} (hp : 0 < p) (f : ℍ → ℂ)
    (z : ℍ) :
    map (2 : ℤ) (betaP p hp) f z =
      (p : ℂ) * f (upperHalfShift p 0 1 hp zero_lt_one z) := by
  have hdet : 0 < (betaP p hp).det.val := by rw [betaP_det]; exact Nat.cast_pos.mpr hp
  rw [gl_app 2 (betaP p hp) hdet, betaP_det]
  have hsm : betaP p hp • z = upperHalfShift p 0 1 hp zero_lt_one z := by
    ext; rw [glpos_smul_coe _ hdet]; simp [betaP, mkGLPos, upperHalfShift]
  have h10 : ((betaP p hp).1 1 0 : ℂ) = 0 := by simp [betaP, mkGLPos]
  have h11 : ((betaP p hp).1 1 1 : ℂ) = 1 := by simp [betaP, mkGLPos]
  rw [hsm, h10, h11]; simp [mul_comm]

private lemma heckeFun_prime_apply {N p : ℕ} [NeZero N]
    (hp : Nat.Prime p) (f : S2 N) (z : ℍ) :
    heckeFun N p (f : ℍ → ℂ) z = (1 / (p : ℂ)) *
        (∑ b ∈ range p, f (upperHalfShift 1 b p zero_lt_one hp.pos z)) +
      if h : Coprime p N then
        (p : ℂ) * (diamOp N (unitOfCoprime p h) f)
          (upperHalfShift p 0 1 hp.pos zero_lt_one z)
      else 0 := by
  dsimp only [heckeFun]; rw [hp.divisors, sum_insert (by simp [hp.ne_one.symm]), sum_singleton]
  have h1 : Coprime 1 N ∧ 0 < 1 ∧ 0 < p / 1 :=
    ⟨Nat.coprime_one_left N, zero_lt_one, by simp [hp.pos]⟩
  have hd1 : diamondFun N 1 (f : ℍ → ℂ) = (f : ℍ → ℂ) := by
    rw [diamOp_fun (Nat.coprime_one_left N) f]
    have hu1 : unitOfCoprime 1 (Nat.coprime_one_left N) = 1 := by ext; simp
    rw [hu1, diamOp_one, LinearMap.id_apply]
  rw [dif_pos h1, hd1]
  simp only [Nat.cast_one, Nat.div_one, Nat.div_self hp.pos, Finset.range_one,
    sum_singleton, div_one]
  congr 1
  by_cases hcop : Coprime p N
  · have hp' : Coprime p N ∧ 0 < p ∧ 0 < 1 := ⟨hcop, hp.pos, zero_lt_one⟩
    rw [dif_pos hp', dif_pos hcop, diamOp_fun hcop f]
  · have hnp : ¬ (Coprime p N ∧ 0 < p ∧ 0 < 1) := fun h => hcop h.1
    rw [dif_neg hnp, dif_neg hcop]

private lemma cop_pne {p N : ℕ} (hp : Nat.Prime p) (hNp : Nat.Prime N)
    (hne : p ≠ N) : Coprime p N :=
  hp.coprime_iff_not_dvd.mpr fun hd => hne ((hNp.eq_one_or_self_of_dvd p hd).resolve_left
    hp.ne_one)

private noncomputable def heckeP {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    (p : ℕ) (hp : Nat.Prime p) : S2 N →ₗ[ℂ] S2 N :=
  if hne : p = N then
    let tr := tauSame_transversal (N := N) hNp.one_lt.le
    { toFun := cosetSumS2 hNp.pos (fun i : Fin N => mT ^ (i.1 : ℤ))
        tr.1 tr.2.1 tr.2.2
      map_add' := fun f g => by
        ext z
        change ∑ i : Fin N, map (2 : ℤ) _
          (map (2 : ℤ) (alphaP N hNp.pos) ((f + g : S2 N) : ℍ → ℂ))
            z = (∑ i : Fin N, _) + (∑ i : Fin N, _)
        have hd : 0 < (alphaP N hNp.pos).det.val := by
          rw [alphaP_det]; exact Nat.cast_pos.mpr hNp.pos
        rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
        simp only [sl_app, gl_app 2 _ hd]
        change (f _ + g _) * _ * _ * _ = _; ring
      map_smul' := fun c f => by
        ext z
        change ∑ i : Fin N, map (2 : ℤ) _
          (map (2 : ℤ) (alphaP N hNp.pos) ((c • f : S2 N) : ℍ → ℂ))
            z = _
        have hd : 0 < (alphaP N hNp.pos).det.val := by
          rw [alphaP_det]; exact Nat.cast_pos.mpr hNp.pos
        simp only [RingHom.id_apply]; change _ = c * ∑ i : Fin N, _
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        simp only [sl_app, gl_app 2 _ hd]
        change (c * f _) * _ * _ * _ = _; ring }
  else
    let hcop := cop_pne hp hNp hne
    let tr := tauCop_transversal hp hcop
    { toFun := cosetSumS2 hp.pos (tauCop N p hcop) tr.1 tr.2.1 tr.2.2
      map_add' := fun f g => by
        ext z
        change ∑ i : Fin (p + 1), map (2 : ℤ) _
          (map (2 : ℤ) (alphaP p hp.pos) ((f + g : S2 N) : ℍ → ℂ))
            z = (∑ i : Fin (p + 1), _) + (∑ i : Fin (p + 1), _)
        have hd : 0 < (alphaP p hp.pos).det.val := by
          rw [alphaP_det]; exact Nat.cast_pos.mpr hp.pos
        rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
        simp only [sl_app, gl_app 2 _ hd]
        change (f _ + g _) * _ * _ * _ = _; ring
      map_smul' := fun c f => by
        ext z
        change ∑ i : Fin (p + 1), map (2 : ℤ) _
          (map (2 : ℤ) (alphaP p hp.pos) ((c • f : S2 N) : ℍ → ℂ))
            z = _
        have hd : 0 < (alphaP p hp.pos).det.val := by
          rw [alphaP_det]; exact Nat.cast_pos.mpr hp.pos
        simp only [RingHom.id_apply]; change _ = c * ∑ i : Fin (p + 1), _
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        simp only [sl_app, gl_app 2 _ hd]
        change (c * f _) * _ * _ * _ = _; ring }

private lemma heckeP_apply {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    (p : ℕ) (hp : Nat.Prime p) (f : S2 N) (z : ℍ) :
    heckeP hNp p hp f z = heckeFun N p (f : ℍ → ℂ) z := by
  rw [heckeFun_prime_apply hp f z]; dsimp only [heckeP]
  by_cases hne : p = N
  · subst hne
    have hnc : ¬ Coprime p p := by rw [Nat.coprime_self]; exact hp.ne_one
    rw [dif_pos rfl, dif_neg hnc, add_zero]
    change (∑ i : Fin p, map (2 : ℤ)
        (mGL (mT ^ (i.1 : ℤ)))
        (map (2 : ℤ) (alphaP p hp.pos) (f : ℍ → ℂ)) z) = _
    simp_rw [slash_alphaP_T_nat hp.pos]; rw [← mul_sum]; congr 1
    exact Fin.sum_univ_eq_sum_range (fun b => f (upperHalfShift 1 b p zero_lt_one hp.pos z)) p
  · have hcop := cop_pne hp hNp hne
    rw [dif_neg hne, dif_pos hcop]
    change (∑ i : Fin (p + 1), map (2 : ℤ)
        (mGL (tauCop N p hcop i))
        (map (2 : ℤ) (alphaP p hp.pos) (f : ℍ → ℂ)) z) = _
    rw [Fin.sum_univ_castSucc]; congr 1
    · have hl : ∀ i : Fin p, tauCop N p hcop (Fin.castSucc i) = mT ^ (i.1 : ℤ) :=
        fun i => by simp [tauCop, i.2]
      simp_rw [hl, slash_alphaP_T_nat hp.pos]; rw [← mul_sum]; congr 1
      exact Fin.sum_univ_eq_sum_range (fun b => f (upperHalfShift 1 b p zero_lt_one hp.pos z)) p
    · let u : ℤ := (p : ℤ).gcdA (N : ℤ)
      let v : ℤ := (p : ℤ).gcdB (N : ℤ)
      have hb : (p : ℤ) * u + (N : ℤ) * v = 1 := bezout_prime_ne hcop
      have hup : u * (p : ℤ) = 1 - v * (N : ℤ) := by linarith
      have hlast : tauCop N p hcop (Fin.last p) =
          mkSL (u * (p : ℤ)) (-v) (v * (N : ℤ) ^ 2) (1 + v * (N : ℤ))
            (by rw [hup]; ring) := by simp [tauCop, u, v]
      let γp : SL2Z := mkSL u (-v) (v * (N : ℤ) ^ 2) ((p : ℤ) * (1 + v * (N : ℤ)))
        (by
          calc u * ((p : ℤ) * (1 + v * (N : ℤ))) - (-v) * (v * (N : ℤ) ^ 2)
              = (u * (p : ℤ)) * (1 + v * (N : ℤ)) + v ^ 2 * (N : ℤ) ^ 2 := by ring
            _ = 1 := by rw [hup]; ring)
      have hγp_diam : IsDM N (p : ℤ) γp := by
        refine ⟨Gamma0_mem.mpr ?_, ?_⟩
        · change ((v * (N : ℤ) ^ 2 : ℤ) : ZMod N) = 0; push_cast; simp
        · change (((p : ℤ) * (1 + v * (N : ℤ)) : ℤ) : ZMod N) = ((p : ℤ) : ZMod N)
          push_cast; simp
      have hmat : alphaP p hp.pos * mGL (tauCop N p hcop (Fin.last p))
          = mGL γp * betaP p hp.pos := by
        rw [hlast]; apply Units.ext; ext i j
        let τL : SL2Z := mkSL (u * (p : ℤ)) (-v) (v * (N : ℤ) ^ 2) (1 + v * (N : ℤ))
          (by rw [hup]; ring)
        change ((alphaP p hp.pos : M2 ℝ) * (τL.1.map (Int.castRingHom ℝ))) i j =
          ((γp.1.map (Int.castRingHom ℝ)) * (betaP p hp.pos : M2 ℝ)) i j
        fin_cases i <;> fin_cases j <;>
          simp [alphaP, betaP, mkGLPos, γp, τL, mkSL, mul_apply, sum_univ_two, mul_comm]
      rw [← slash_mul, hmat, slash_mul,
        ← diamOp_slash (unitOfCoprime p hcop) hγp_diam (by simp) f,
        slash_betaP_apply hp.pos]

private lemma dual_sum_hecke {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    {p : ℕ} (hp : Nat.Prime p) (hne : p ≠ N) (x : S2 N) :
    let hcop := cop_pne hp hNp hne
    let up : (ZMod N)ˣ := unitOfCoprime p hcop
    (fun z : ℍ => ∑ i : Fin (p + 1), map (2 : ℤ) (mGL (rhoCop N p hcop i))
        (map (2 : ℤ) (alphaP p hp.pos)⁻¹ (x : ℍ → ℂ)) z) =
    ((heckeP hNp p hp (diamOp N up⁻¹ x) : S2 N) :
      ℍ → ℂ) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro hcop up
  let x' : S2 N := diamOp N up⁻¹ x
  ext z
  simp_rw [slash_alphaP_inv hp.pos]
  rw [heckeP_apply hNp p hp x' z, heckeFun_prime_apply hp x' z, dif_pos hcop]
  have hup_x' : diamOp N up x' = x := by
    have := congr_arg (fun L : S2 N →ₗ[ℂ] S2 N => L x)
      (diamOp_mul up up⁻¹)
    simpa [x', diamOp_one] using this.symm
  change _ = (1 / (p : ℂ)) * (∑ b ∈ range p, x' (upperHalfShift 1 b p zero_lt_one hp.pos z)) +
    (p : ℂ) * (diamOp N up x') (upperHalfShift p 0 1 hp.pos zero_lt_one z)
  rw [hup_x', Fin.sum_univ_castSucc]
  let u : ℤ := (p : ℤ).gcdA (N : ℤ)
  let v : ℤ := (p : ℤ).gcdB (N : ℤ)
  have hb : (p : ℤ) * u + (N : ℤ) * v = 1 := bezout_prime_ne hcop
  have hupZ : u * (p : ℤ) = 1 - v * (N : ℤ) := by linarith
  have hNp0 : (N : ZMod p) ≠ 0 := fun h0 => by
    have hd : (p : ℤ) ∣ (N : ℤ) := by exact_mod_cast (natCast_eq_zero_iff N p).mp h0
    obtain ⟨t, ht⟩ := hd
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨u + t * v, by rw [ht] at hb; linarith⟩
    exact not_lt_of_ge hle (by exact_mod_cast hp.one_lt)
  have hlast_eq :
      map (2 : ℤ) (mGL (rhoCop N p hcop (Fin.last p)))
        (map (2 : ℤ) (betaP p hp.pos) (x : ℍ → ℂ)) z =
      (1 / (p : ℂ)) * x' (upperHalfShift 1 0 p zero_lt_one hp.pos z) := by
    have hl : rhoCop N p hcop (Fin.last p) =
        mkSL (1 + v * (N : ℤ)) (-(v * (N : ℤ))) (v * (N : ℤ)) (u * (p : ℤ))
          (by rw [hupZ]; ring) := by simp [rhoCop, u, v]
    let δp : SL2Z := mkSL ((p : ℤ) * (1 + v * (N : ℤ))) (-(v * (N : ℤ))) (v * (N : ℤ)) u
      (by
        calc (p : ℤ) * (1 + v * (N : ℤ)) * u - (-(v * (N : ℤ))) * (v * (N : ℤ))
            = (u * (p : ℤ)) * (1 + v * (N : ℤ)) + v ^ 2 * (N : ℤ) ^ 2 := by ring
          _ = 1 := by rw [hupZ]; ring)
    have hδp : IsDM N u δp := ⟨Gamma0_mem.mpr (by
      change ((v * (N : ℤ) : ℤ) : ZMod N) = 0; push_cast; simp), rfl⟩
    have hu_mod : (u : ZMod N) = ((up⁻¹ : (ZMod N)ˣ) : ZMod N) := by
      have h1 : (up : ZMod N) * (u : ZMod N) = 1 := by
        change (p : ZMod N) * (u : ZMod N) = 1
        have := congr_arg (Int.cast : ℤ → ZMod N) hb; push_cast at this; simpa using this
      have h2 : (up : ZMod N) * ((up⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact (Units.mul_right_inj up).mp (h1.trans h2.symm)
    have hmat : betaP p hp.pos * mGL (rhoCop N p hcop (Fin.last p)) = mGL δp *
          (alphaP p hp.pos * mGL (mT ^ (0 : ℤ))) := by
      rw [hl, zpow_zero, map_one, mul_one]; apply Units.ext; ext i j
      let ρL : SL2Z := mkSL (1 + v * (N : ℤ)) (-(v * (N : ℤ))) (v * (N : ℤ)) (u * (p : ℤ))
        (by rw [hupZ]; ring)
      change ((betaP p hp.pos : M2 ℝ) * (ρL.1.map (Int.castRingHom ℝ))) i j =
        ((δp.1.map (Int.castRingHom ℝ)) * (alphaP p hp.pos : M2 ℝ)) i j
      fin_cases i <;> fin_cases j <;>
        simp [alphaP, betaP, mkGLPos, δp, ρL, mkSL, mul_apply, sum_univ_two, mul_comm]
    rw [← slash_mul, hmat, slash_mul, ← diamOp_slash up⁻¹ hδp hu_mod x, slash_mul]
    simpa using slash_alphaP_T_nat hp.pos 0 (x' : ℍ → ℂ) z
  have h0_eq :
      map (2 : ℤ)
        (mGL (rhoCop N p hcop (Fin.castSucc ⟨0, hp.pos⟩)))
        (map (2 : ℤ) (betaP p hp.pos) (x : ℍ → ℂ)) z =
      (p : ℂ) * x (upperHalfShift p 0 1 hp.pos zero_lt_one z) := by
    have hr0 : rhoCop N p hcop (Fin.castSucc ⟨0, hp.pos⟩) = 1 := by
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [rhoCop, hp.pos, mkSL]
    rw [hr0, map_one, slash_one, slash_betaP_apply hp.pos]
  have hmid_term : ∀ r ∈ Ico 1 p,
      let b : ℕ := (((r : ZMod p) * (N : ZMod p))⁻¹).val
      map (2 : ℤ)
        (mGL
          (mkSL 1 0 ((r : ℤ) * (N : ℤ)) 1 (by ring)))
        (map (2 : ℤ) (betaP p hp.pos) (x : ℍ → ℂ)) z =
      (1 / (p : ℂ)) * x' (upperHalfShift 1 b p zero_lt_one hp.pos z) := by
    intro r hr b
    have hr1 := (mem_Ico.mp hr).1
    have hrp := (mem_Ico.mp hr).2
    have hr0 : (r : ZMod p) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt hr1 hrp ((natCast_eq_zero_iff r p).mp h)
    have hrN0 : (r : ZMod p) * (N : ZMod p) ≠ 0 := mul_ne_zero hr0 hNp0
    have hdvd : (p : ℤ) ∣ 1 - (r : ℤ) * (N : ℤ) * (b : ℤ) := by
      apply (intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast; simp only [b, natCast_zmod_val, mul_inv_cancel₀ hrN0, sub_self]
    let k : ℤ := (1 - (r : ℤ) * (N : ℤ) * (b : ℤ)) / (p : ℤ)
    have hpk : (p : ℤ) * k = 1 - (r : ℤ) * (N : ℤ) * (b : ℤ) := Int.mul_ediv_cancel' hdvd
    let δr : SL2Z := mkSL (p : ℤ) (-(b : ℤ)) ((r : ℤ) * (N : ℤ)) k (by linear_combination hpk)
    have hδr : IsDM N k δr := ⟨Gamma0_mem.mpr (by
      change (((r : ℤ) * (N : ℤ) : ℤ) : ZMod N) = 0; push_cast; simp), rfl⟩
    have hk_mod : (k : ZMod N) = ((up⁻¹ : (ZMod N)ˣ) : ZMod N) := by
      have h1 : (up : ZMod N) * (k : ZMod N) = 1 := by
        change (p : ZMod N) * (k : ZMod N) = 1
        have := congr_arg (Int.cast : ℤ → ZMod N) hpk; push_cast at this; simpa using this
      have h2 : (up : ZMod N) * ((up⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact (Units.mul_right_inj up).mp (h1.trans h2.symm)
    have hmat : betaP p hp.pos * mGL (mkSL 1 0 ((r : ℤ) * (N : ℤ)) 1 (by ring)) = mGL δr *
          (alphaP p hp.pos * mGL (mT ^ (b : ℤ))) := by
      have hpkR : (p : ℝ) * (k : ℝ) = 1 - (r : ℝ) * (N : ℝ) * (b : ℝ) := by exact_mod_cast hpk
      have hTb : (mT ^ (b : ℤ) : SL2Z).1 = Matrix.of ![![1, (b : ℤ)], ![0, 1]] :=
        coe_T_zpow (b : ℤ)
      apply Units.ext
      let ρr : SL2Z := mkSL 1 0 ((r : ℤ) * (N : ℤ)) 1 (by ring)
      change (betaP p hp.pos : M2 ℝ) * (ρr.1.map (Int.castRingHom ℝ)) =
        (δr.1.map (Int.castRingHom ℝ)) * ((alphaP p hp.pos : M2 ℝ) *
            ((mT ^ (b : ℤ) : SL2Z).1.map (Int.castRingHom ℝ)))
      rw [hTb]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [alphaP, betaP, mkGLPos, δr, ρr, mkSL, mul_apply, Matrix.vecMul,
          Matrix.vecHead, Matrix.vecTail, sum_univ_two]
      · ring
      · linarith
    rw [← slash_mul, hmat, slash_mul, ← diamOp_slash up⁻¹ hδr hk_mod x, slash_mul,
      slash_alphaP_T_nat hp.pos b]
  have hrange : range p = insert 0 (Ico 1 p) := by
    have hpp := hp.pos
    ext r; simp only [mem_range, mem_insert, mem_Ico]; omega
  have hfin_split : (∑ i : Fin p, map (2 : ℤ)
        (mGL (rhoCop N p hcop (Fin.castSucc i)))
        (map (2 : ℤ) (betaP p hp.pos) (x : ℍ → ℂ)) z) =
      (p : ℂ) * x (upperHalfShift p 0 1 hp.pos zero_lt_one z) +
      (1 / (p : ℂ)) * ∑ b ∈ Ico 1 p,
        x' (upperHalfShift 1 b p zero_lt_one hp.pos z) := by
    let G : ℕ → ℂ := fun r => map (2 : ℤ)
        (mGL (mkSL 1 0 ((r : ℤ) * (N : ℤ)) 1 (by ring)))
        (map (2 : ℤ) (betaP p hp.pos) (x : ℍ → ℂ)) z
    have h1 : (∑ i : Fin p, map (2 : ℤ)
          (mGL (rhoCop N p hcop (Fin.castSucc i)))
          (map (2 : ℤ) (betaP p hp.pos) (x : ℍ → ℂ)) z) =
        ∑ r ∈ range p, G r := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => by simp [rhoCop, i.2, G]
    have hG0 : G 0 = (p : ℂ) * x (upperHalfShift p 0 1 hp.pos zero_lt_one z) := by
      simpa [rhoCop, hp.pos, G] using h0_eq
    rw [h1, hrange, sum_insert (by simp), hG0]; congr 1
    rw [sum_congr rfl (fun r hr => hmid_term r hr), ← mul_sum]; congr 1
    refine sum_bij (fun r _ => (((r : ZMod p) * (N : ZMod p))⁻¹).val)
      (fun r hr => by
        have hr0 : (r : ZMod p) ≠ 0 := fun h =>
          Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hr).1 (mem_Ico.mp hr).2
            ((natCast_eq_zero_iff r p).mp h)
        have hne0 : (((r : ZMod p) * (N : ZMod p))⁻¹) ≠ 0 := inv_ne_zero (mul_ne_zero hr0 hNp0)
        have hvpos : 1 ≤ (((r : ZMod p) * (N : ZMod p))⁻¹).val :=
          Nat.pos_of_ne_zero fun hv => hne0 (by
            rw [← natCast_zmod_val (((r : ZMod p) * (N : ZMod p))⁻¹), hv, Nat.cast_zero])
        exact mem_Ico.mpr ⟨hvpos, val_lt _⟩)
      (fun r₁ hr₁ r₂ hr₂ heq => by
        have hz : ((r₁ : ZMod p) * (N : ZMod p))⁻¹ = ((r₂ : ZMod p) * (N : ZMod p))⁻¹ := by
          rw [← natCast_zmod_val (((r₁ : ZMod p) * (N : ZMod p))⁻¹), heq, natCast_zmod_val]
        have hv := congr_arg ZMod.val (mul_right_cancel₀ hNp0 (inv_injective hz))
        rwa [val_natCast_of_lt (mem_Ico.mp hr₁).2, val_natCast_of_lt (mem_Ico.mp hr₂).2] at hv)
      (fun b hb => by
        have hb0 : (b : ZMod p) ≠ 0 := fun h =>
          Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hb).1 (mem_Ico.mp hb).2
            ((natCast_eq_zero_iff b p).mp h)
        let r : ℕ := ((b : ZMod p)⁻¹ * (N : ZMod p)⁻¹).val
        have hrz : (b : ZMod p)⁻¹ * (N : ZMod p)⁻¹ ≠ 0 :=
          mul_ne_zero (inv_ne_zero hb0) (inv_ne_zero hNp0)
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hv => hrz (by
          have hcv := natCast_zmod_val ((b : ZMod p)⁻¹ * (N : ZMod p)⁻¹)
          change (r : ZMod p) = _ at hcv; rw [hv, Nat.cast_zero] at hcv; exact hcv.symm)
        refine ⟨r, mem_Ico.mpr ⟨hr1, val_lt _⟩, ?_⟩
        have hmul : (r : ZMod p) * (N : ZMod p) = (b : ZMod p)⁻¹ := by
          simp only [r, natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hNp0, mul_one]
        rw [hmul, inv_inv, val_natCast_of_lt (mem_Ico.mp hb).2])
      (fun _ _ => rfl)
  rw [hfin_split, hlast_eq, hrange, sum_insert (by simp)]; ring

private lemma heckeP_adj {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    {p : ℕ} (hp : Nat.Prime p) (hne : p ≠ N) (x y : S2 N) :
    let hcop := cop_pne hp hNp hne
    let up : (ZMod N)ˣ := unitOfCoprime p hcop
    petB (heckeP hNp p hp (diamOp N up⁻¹ x)) y =
      petB x (heckeP hNp p hp y) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfiU : (g1Upper N p).FiniteIndex := g1U_finIdx N p
  have hfiL : (g1Lower N p).FiniteIndex := g1L_finIdx N p
  intro hcop up
  have hleU : g1Upper N p ≤ Gamma1 N := fun _ h => h.1
  have hleL : g1Lower N p ≤ Gamma1 N := fun _ h => h.1
  have trU := tauCop_transversal hp hcop
  have trL := rhoCop_transversal hp hcop
  have hcg_yα : CuspGood (map (2 : ℤ) (alphaP p hp.pos) (y : ℍ → ℂ)) :=
    cuspGood_upper y 1 0 (p : ℤ) zero_lt_one (Int.natCast_pos.mpr hp.pos)
      (alphaP p hp.pos) (by ext i j; fin_cases i <;> fin_cases j <;> simp [alphaP, mkGLPos])
  have hcg_xβ : CuspGood (map (2 : ℤ) (alphaP p hp.pos)⁻¹ (x : ℍ → ℂ)) := by
    rw [slash_alphaP_inv hp.pos]
    exact cuspGood_upper x (p : ℤ) 0 1 (Int.natCast_pos.mpr hp.pos) zero_lt_one
      (betaP p hp.pos) (by ext i j; fin_cases i <;> fin_cases j <;> simp [betaP, mkGLPos])
  have hinv_xβ : SlashInvOn (g1Lower N p)
      (map (2 : ℤ) (alphaP p hp.pos)⁻¹ (x : ℍ → ℂ)) := fun h hh => by
    have hc := eHecke_comm hp.pos hcop ⟨h, hh⟩
    have hc' : (alphaP p hp.pos)⁻¹ * mGL h = mGL (eHecke hp.pos hcop ⟨h, hh⟩).1 *
          (alphaP p hp.pos)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hc, mul_assoc, mul_inv_cancel, mul_one]
    rw [← slash_mul, hc', slash_mul, s2_inv x _ (eHecke hp.pos hcop ⟨h, hh⟩).2.1]
  have hdetA : 0 < (alphaP p hp.pos).det.val := by rw [alphaP_det]; exact Nat.cast_pos.mpr hp.pos
  have h1 : petB x (heckeP hNp p hp y) = petSub (g1Upper N p)
        (map (2 : ℤ) (alphaP p hp.pos) (y : ℍ → ℂ))
        (x : ℍ → ℂ) (slashInvOn_alphaP hp.pos y)
        (fun h hh => s2_inv x h (hleU hh)) := by
    have ht := petSub_trace hleU (tauCop N p hcop)
      trU.1 trU.2.1 trU.2.2 (slashInvOn_alphaP hp.pos y) (s2_inv x)
      hcg_yα (cuspGood_s2 x)
    have hfn : ((heckeP hNp p hp y : S2 N) : ℍ → ℂ) = fun z => ∑ i : Fin (p + 1),
          map (2 : ℤ) (mGL (tauCop N p hcop i))
            (map (2 : ℤ) (alphaP p hp.pos) (y : ℍ → ℂ)) z := by
      dsimp only [heckeP]; rw [dif_neg hne]; rfl
    refine Eq.trans ?_ ht.symm
    dsimp only [petB]; congr 1
  have hx_cancel : map (2 : ℤ) (alphaP p hp.pos)
      (map (2 : ℤ) (alphaP p hp.pos)⁻¹ (x : ℍ → ℂ)) =
      (x : ℍ → ℂ) := by
    rw [← slash_mul, inv_mul_cancel, slash_one]
  have h2 : petSub (g1Upper N p)
      (map (2 : ℤ) (alphaP p hp.pos) (y : ℍ → ℂ))
      (x : ℍ → ℂ) (slashInvOn_alphaP hp.pos y)
      (fun h hh => s2_inv x h (hleU hh)) =
      petSub (g1Lower N p) (y : ℍ → ℂ)
        (map (2 : ℤ) (alphaP p hp.pos)⁻¹ (x : ℍ → ℂ))
        (fun h hh => s2_inv y h (hleL hh)) hinv_xβ := by
    have hiso := petConj (g1Lower N p) (g1Upper N p) (alphaP p hp.pos) hdetA
      (eHecke hp.pos hcop) (eHecke_comm hp.pos hcop)
      (fun h hh => s2_inv y h (hleL hh)) hinv_xβ
      (cuspGood_s2 y) hcg_xβ hcg_yα
      (by rw [hx_cancel]; exact cuspGood_s2 x)
      (slashInvOn_alphaP hp.pos y)
      (by rw [hx_cancel]; exact fun h hh => s2_inv x h (hleU hh))
    simpa only [hx_cancel] using hiso
  have h3 : petSub (g1Lower N p) (y : ℍ → ℂ)
      (map (2 : ℤ) (alphaP p hp.pos)⁻¹ (x : ℍ → ℂ))
      (fun h hh => s2_inv y h (hleL hh)) hinv_xβ =
      petB (heckeP hNp p hp (diamOp N up⁻¹ x)) y := by
    have hsym := petSub_symm (g1Lower N p) (y : ℍ → ℂ)
      (map (2 : ℤ) (alphaP p hp.pos)⁻¹ (x : ℍ → ℂ))
      (fun h hh => s2_inv y h (hleL hh)) hinv_xβ
    rw [hsym, petB_symm]; congr 1
    have ht := petSub_trace hleL (rhoCop N p hcop)
      trL.1 trL.2.1 trL.2.2 hinv_xβ (s2_inv y)
      hcg_xβ (cuspGood_s2 y)
    have hdual := dual_sum_hecke hNp hp hne x
    exact ht.trans (by dsimp only [petB]; congr 1)
  rw [h1, h2, h3]

private noncomputable def hCoeff (N n : ℕ) [NeZero N]
    (f : S2 N) (m : ℕ) : ℂ :=
  ∑ a ∈ divisors (Nat.gcd m n), if h : Coprime a N then
      (a : ℂ) * qCoeff (diamOp N (unitOfCoprime a h) f) (m * n / (a * a))
    else 0

private lemma roots_of_unity_sum {d : ℕ} (hd : 0 < d) (r : ℕ) :
    ∑ b ∈ range d, cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (b : ℂ) * (r : ℂ) / (d : ℂ)) =
      if d ∣ r then (d : ℂ) else 0 := by
  let ζ : ℂ := cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (r : ℂ) / (d : ℂ))
  have hterm : ∀ b : ℕ, cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (b : ℂ) * (r : ℂ) / (d : ℂ)) = ζ ^ b :=
    fun b => by simp only [ζ, ← exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  by_cases hdvd : d ∣ r
  · obtain ⟨k, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have heq : (2 : ℂ) * (Real.pi : ℂ) * I * ((d * k : ℕ) : ℂ) / (d : ℂ) =
          (k : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * I) := by push_cast; field_simp
      rw [heq, exp_nat_mul, exp_two_pi_mul_I, one_pow]
    simp [hζ1]
  · rw [if_neg hdvd]
    have hne1 : ζ ≠ 1 := fun h1 => by
      have h0 : cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (r : ℂ) / (d : ℂ)) =
          cexp 0 := by simpa [ζ] using h1
      obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp h0
      have h2pi : (2 : ℂ) * ↑Real.pi * I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
          I_ne_zero
      have hrat : (r : ℂ) / (d : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi (by
          calc (2 : ℂ) * ↑Real.pi * I * ((r : ℂ) / (d : ℂ))
              = (2 : ℂ) * (Real.pi : ℂ) * I * (r : ℂ) / (d : ℂ) := by ring
            _ = (2 : ℂ) * (Real.pi : ℂ) * I * (k : ℂ) := by simpa [mul_comm] using hk)
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hrZ : (r : ℤ) = (d : ℤ) * k := by
        exact_mod_cast (show (r : ℂ) = (d : ℂ) * (k : ℂ) by
          rw [← hrat, mul_div_cancel₀ _ hdC])
      exact hdvd (Int.natCast_dvd_natCast.mp ⟨k, hrZ⟩)
    have hpow : ζ ^ d = 1 := by
      simp only [ζ, ← exp_nat_mul]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have heq : (d : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * I * (r : ℂ) / (d : ℂ)) =
          (r : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * I) := by field_simp
      rw [heq, exp_nat_mul, exp_two_pi_mul_I, one_pow]
    rw [geom_sum_eq hne1, hpow, sub_self, zero_div]

private lemma finset_hasSum {α : Type*} (s : Finset α) (F : α → ℕ → ℂ) (S : α → ℂ)
    (h : ∀ a ∈ s, HasSum (F a) (S a)) :
    HasSum (fun m : ℕ => ∑ a ∈ s, F a m) (∑ a ∈ s, S a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact hasSum_zero
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    rw [sum_insert ha]
    exact (h1.add h2).congr_fun fun m => sum_insert ha

private lemma heckeFun_hasSum {N n : ℕ} [NeZero N] (hn : 1 ≤ n)
    (f : S2 N) (z : ℍ) :
    HasSum (fun m : ℕ => hCoeff N n f m * Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ m)
      (heckeFun N n (f : ℍ → ℂ) z) := by
  have hn0 : n ≠ 0 := by omega
  let termFn : ℕ → ℕ → ℂ := fun a m => if h : Coprime a N ∧ a ∣ m then
      (a : ℂ) * qCoeff (diamOp N (unitOfCoprime a h.1) f) ((n / a) * (m / a)) *
        Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ m
    else 0
  have hone : ∀ a ∈ divisors n, HasSum (termFn a)
        (if h : Coprime a N ∧ 0 < a ∧ 0 < n / a then
          ((a : ℂ) / ((n / a : ℕ) : ℂ)) * ∑ b ∈ range (n / a), diamondFun N a (f : ℍ → ℂ)
                (upperHalfShift a b (n / a) h.2.1 h.2.2 z)
        else 0) := fun a ha => by
    have had : a ∣ n := dvd_of_mem_divisors ha
    have hapos : 0 < a := pos_of_mem_divisors ha
    let d : ℕ := n / a
    have hdpos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn had) hapos
    by_cases hcop : Coprime a N
    · have hcond : Coprime a N ∧ 0 < a ∧ 0 < d := ⟨hcop, hapos, hdpos⟩
      rw [dif_pos hcond]
      let g : S2 N := diamOp N (unitOfCoprime a hcop) f
      simp_rw [diamOp_fun hcop f]
      have hb_sum : HasSum (fun r : ℕ => ∑ b ∈ range d, qCoeff g r *
            Function.Periodic.qParam (1 : ℝ)
              ((upperHalfShift a b d hapos hdpos z : ℍ) : ℂ) ^ r)
          (∑ b ∈ range d, g (upperHalfShift a b d hapos hdpos z)) :=
        finset_hasSum (range d) _ _ fun b _ => qCoeff_hasSum g _
      have hr_simp : ∀ r : ℕ, ((a : ℂ) / (d : ℂ)) * (∑ b ∈ range d, qCoeff g r *
              Function.Periodic.qParam (1 : ℝ)
                ((upperHalfShift a b d hapos hdpos z : ℍ) : ℂ) ^ r) =
          if d ∣ r then
            (a : ℂ) * qCoeff g r * Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (a * (r / d))
          else 0 := fun r => by
        have hq_sp : ∀ b : ℕ, Function.Periodic.qParam (1 : ℝ)
              ((upperHalfShift a b d hapos hdpos z : ℍ) : ℂ) ^ r =
            cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (a : ℂ) * (r : ℂ) * (z : ℂ) / (d : ℂ)) *
              cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (b : ℂ) * (r : ℂ) / (d : ℂ)) :=
          fun b => by
            simp only [Function.Periodic.qParam, upperHalfShift, ofReal_one, div_one,
              ← exp_nat_mul, ← exp_add]
            congr 1; ring
        simp_rw [hq_sp, ← mul_assoc, ← mul_sum, roots_of_unity_sum hdpos r]
        by_cases hdr : d ∣ r
        · obtain ⟨k, rfl⟩ := hdr
          have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
          rw [if_pos ⟨k, rfl⟩, if_pos ⟨k, rfl⟩, mul_div_cancel_left k hdpos]
          have hexp : cexp
              ((2 : ℂ) * (Real.pi : ℂ) * I * (a : ℂ) * ((d * k : ℕ) : ℂ) * (z : ℂ) / (d : ℂ)) =
              Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ (a * k) := by
            simp only [Function.Periodic.qParam, ofReal_one, div_one, ← exp_nat_mul]
            congr 1; push_cast; field_simp
          rw [hexp]; field_simp
        · simp [hdr]
      have h1 := (hb_sum.mul_left ((a : ℂ) / (d : ℂ))).congr_fun fun r => (hr_simp r).symm
      have hinj_d : Function.Injective (fun k : ℕ => d * k) :=
        fun _ _ h => Nat.eq_of_mul_eq_mul_left hdpos h
      have h2 : HasSum (fun k : ℕ => (a : ℂ) * qCoeff g (d * k) * Function.Periodic.qParam (1 : ℝ)
        (z : ℂ) ^ (a * k))
          (((a : ℂ) / (d : ℂ)) *
            ∑ b ∈ range d, g (upperHalfShift a b d hapos hdpos z)) := by
        have hcomp := (Function.Injective.hasSum_iff hinj_d (fun r hr => by
          have hnd : ¬ d ∣ r := fun ⟨k, hk⟩ => hr ⟨k, hk.symm⟩
          exact if_neg hnd)).mpr h1
        exact hcomp.congr_fun fun k => by
          dsimp only [comp_apply]; rw [if_pos ⟨k, rfl⟩, mul_div_cancel_left k hdpos]
      have hinj_a : Function.Injective (fun k : ℕ => a * k) :=
        fun _ _ h => Nat.eq_of_mul_eq_mul_left hapos h
      refine (Function.Injective.hasSum_iff hinj_a (fun m hm => ?_)).mp
        (h2.congr_fun fun k => ?_)
      · have hnd : ¬ (Coprime a N ∧ a ∣ m) := fun ⟨_, k, hk⟩ => hm ⟨k, hk.symm⟩
        exact dif_neg hnd
      · dsimp only [comp_apply, termFn]
        rw [dif_pos ⟨hcop, ⟨k, rfl⟩⟩, mul_div_cancel_left k hapos]
    · have hnc : ¬ (Coprime a N ∧ 0 < a ∧ 0 < d) := fun h => hcop h.1
      rw [dif_neg hnc]
      have h0 : termFn a = fun _ => 0 := by
        ext m; exact dif_neg fun h => hcop h.1
      rw [h0]; exact hasSum_zero
  refine (finset_hasSum (divisors n) termFn _ hone).congr_fun fun m => ?_
  dsimp only [hCoeff, termFn]; rw [sum_mul]
  have hgcd0 : Nat.gcd m n ≠ 0 := fun h => hn0 (Nat.gcd_eq_zero_iff.mp h).2
  have hsub : divisors (Nat.gcd m n) ⊆ divisors n := fun a ha =>
    mem_divisors.mpr ⟨dvd_trans (dvd_of_mem_divisors ha) (Nat.gcd_dvd_right m n), hn0⟩
  have hzero_out : ∀ a ∈ divisors n, a ∉ divisors (Nat.gcd m n) → (if h : Coprime a N ∧ a ∣ m then
        (a : ℂ) * qCoeff (diamOp N (unitOfCoprime a h.1) f) ((n / a) * (m / a)) *
          Function.Periodic.qParam (1 : ℝ) (z : ℂ) ^ m
      else 0) = 0 := fun a ha hna =>
    dif_neg fun ⟨_, ham⟩ =>
      hna (mem_divisors.mpr ⟨Nat.dvd_gcd ham (dvd_of_mem_divisors ha), hgcd0⟩)
  rw [← sum_subset hsub hzero_out]
  refine sum_congr rfl fun a ha => ?_
  have hag := dvd_of_mem_divisors ha
  have ham : a ∣ m := dvd_trans hag (Nat.gcd_dvd_left m n)
  have han : a ∣ n := dvd_trans hag (Nat.gcd_dvd_right m n)
  have hdiv_eq : (n / a) * (m / a) = m * n / (a * a) := by
    obtain ⟨km, rfl⟩ := ham
    obtain ⟨kn, rfl⟩ := han
    have hapos : 0 < a := pos_of_mem_divisors ha
    rw [mul_div_cancel_left km hapos, mul_div_cancel_left kn hapos,
      show (a * km) * (a * kn) = (a * a) * (kn * km) by ring,
      mul_div_cancel_left _ (Nat.mul_pos hapos hapos)]
  by_cases hcop : Coprime a N
  · rw [dif_pos hcop, dif_pos ⟨hcop, ham⟩, hdiv_eq]
  · rw [dif_neg hcop, zero_mul, dif_neg (fun h => hcop h.1)]

private lemma qCoeff_heckeP {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    {p : ℕ} (hp : Nat.Prime p) (f : S2 N) (m : ℕ) :
    qCoeff (heckeP hNp p hp f) m = hCoeff N p f m :=
  qCoeff_eq_of_hasSum _ (fun z => by
    rw [heckeP_apply hNp p hp f z]; exact heckeFun_hasSum hp.one_lt.le f z) m

private lemma hCoeff_prime {N p : ℕ} [NeZero N] (hp : Nat.Prime p)
    (f : S2 N) (m : ℕ) :
    hCoeff N p f m = qCoeff f (m * p) + if p ∣ m then
          (if h : Coprime p N then
            (p : ℂ) * qCoeff (diamOp N (unitOfCoprime p h) f) (m / p)
          else 0)
        else 0 := by
  dsimp only [hCoeff]
  have hu1 : diamOp N (unitOfCoprime 1 (Nat.coprime_one_left N)) f = f := by
    have h1 : unitOfCoprime 1 (Nat.coprime_one_left N) = 1 := by ext; simp
    rw [h1, diamOp_one, LinearMap.id_apply]
  by_cases hpm : p ∣ m
  · have hgcd : Nat.gcd m p = p := Nat.gcd_eq_right hpm
    rw [hgcd, if_pos hpm, hp.divisors, sum_insert (by simp [hp.ne_one.symm]),
      sum_singleton, dif_pos (Nat.coprime_one_left N), hu1]
    simp only [Nat.cast_one, one_mul, Nat.div_one]; congr 1
    by_cases hcop : Coprime p N
    · rw [dif_pos hcop, dif_pos hcop]
      obtain ⟨k, rfl⟩ := hpm
      rw [mul_div_cancel_left k hp.pos,
        show p * k * p = (p * p) * k by ring,
        mul_div_cancel_left k (Nat.mul_pos hp.pos hp.pos)]
    · rw [dif_neg hcop, dif_neg hcop]
  · have hgcd : Nat.gcd m p = 1 := (hp.coprime_iff_not_dvd.mpr hpm).symm
    rw [hgcd, if_neg hpm, add_zero]; simp [hu1]

private lemma diamOp_comm {N : ℕ} [NeZero N]
    (u₁ u₂ : (ZMod N)ˣ) :
    (diamOp N u₁).comp (diamOp N u₂) =
      (diamOp N u₂).comp (diamOp N u₁) := by
  rw [← diamOp_mul, ← diamOp_mul, mul_comm]

private lemma diamOp_comm_hecke {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    (u : (ZMod N)ˣ) {p : ℕ} (hp : Nat.Prime p) :
    (diamOp N u).comp (heckeP hNp p hp) =
      (heckeP hNp p hp).comp (diamOp N u) := by
  obtain ⟨γ₀, hγ₀⟩ := diam_choose u
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨γ₁, hγ₁, ha1⟩ : ∃ γ₁ : SL2Z,
      IsDM N ((u : ZMod N).val : ℤ) γ₁ ∧ (γ₁.1 0 0 : ZMod p) ≠ 0 := by
    by_cases ha : (γ₀.1 0 0 : ZMod p) ≠ 0
    · exact ⟨γ₀, hγ₀, ha⟩
    · rw [Classical.not_not] at ha
      have hc_ne : (γ₀.1 1 0 : ZMod p) ≠ 0 := fun hc => by
        have hd := congr_arg (Int.cast : ℤ → ZMod p) (sl_det_two γ₀)
        push_cast at hd; rw [ha, hc, zero_mul, mul_zero, sub_zero] at hd; exact zero_ne_one hd
      let t : ℤ := (((γ₀.1 1 0 : ZMod p)⁻¹).val : ℤ)
      let γ₁ : SL2Z := mT ^ t * γ₀
      have h10 : γ₁.1 1 0 = γ₀.1 1 0 := by
        change ((mT ^ t : SL2Z).1 * γ₀.1) 1 0 = _
        rw [coe_T_zpow]; simp [mul_apply, sum_univ_two]
      have h11 : γ₁.1 1 1 = γ₀.1 1 1 := by
        change ((mT ^ t : SL2Z).1 * γ₀.1) 1 1 = _
        rw [coe_T_zpow]; simp [mul_apply, sum_univ_two]
      have h00 : γ₁.1 0 0 = γ₀.1 0 0 + t * γ₀.1 1 0 := by
        change ((mT ^ t : SL2Z).1 * γ₀.1) 0 0 = _
        rw [coe_T_zpow]; simp [mul_apply, sum_univ_two]
      refine ⟨γ₁, ⟨Gamma0_mem.mpr (by rw [h10]; exact Gamma0_mem.mp hγ₀.1), by rw [h11,
        hγ₀.2]⟩, ?_⟩
      rw [h00]; push_cast; simp [ha, t, inv_mul_cancel₀ hc_ne]
  let k : ℤ := ((-(γ₁.1 0 1 : ZMod p) * (γ₁.1 0 0 : ZMod p)⁻¹).val : ℤ)
  let γ : SL2Z := γ₁ * mT ^ k
  have hγ_diam : IsDM N ((u : ZMod N).val : ℤ) γ := by
    have h10 : γ.1 1 0 = γ₁.1 1 0 := by
      change (γ₁.1 * (mT ^ k : SL2Z).1) 1 0 = _
      rw [coe_T_zpow]; simp [mul_apply, sum_univ_two]
    have h11 : γ.1 1 1 = γ₁.1 1 0 * k + γ₁.1 1 1 := by
      change (γ₁.1 * (mT ^ k : SL2Z).1) 1 1 = _
      rw [coe_T_zpow]; simp [mul_apply, sum_univ_two]
    refine ⟨Gamma0_mem.mpr (by rw [h10]; exact Gamma0_mem.mp hγ₁.1), ?_⟩
    change (γ.1 1 1 : ZMod N) = (((u : ZMod N).val : ℤ) : ZMod N)
    rw [h11, Int.cast_add, Int.cast_mul, Gamma0_mem.mp hγ₁.1, zero_mul, zero_add, hγ₁.2]
  have hγ_01 : (p : ℤ) ∣ γ.1 0 1 := by
    have h01 : γ.1 0 1 = γ₁.1 0 0 * k + γ₁.1 0 1 := by
      change (γ₁.1 * (mT ^ k : SL2Z).1) 0 1 = _
      rw [coe_T_zpow]; simp [mul_apply, sum_univ_two]
    rw [h01]; apply (intCast_zmod_eq_zero_iff_dvd _ p).mp; push_cast
    have hkZ : (k : ZMod p) = -(γ₁.1 0 1 : ZMod p) * (γ₁.1 0 0 : ZMod p)⁻¹ := by
      simp only [k, Int.cast_natCast, natCast_zmod_val]
    rw [hkZ, mul_comm (γ₁.1 0 0 : ZMod p), mul_assoc, inv_mul_cancel₀ ha1, mul_one, neg_add_cancel]
  have hbp : (p : ℤ) * (γ.1 0 1 / (p : ℤ)) = γ.1 0 1 := Int.mul_ediv_cancel' hγ_01
  let γ' : SL2Z := mkSL (γ.1 0 0) (γ.1 0 1 / (p : ℤ)) ((p : ℤ) * γ.1 1 0) (γ.1 1 1) (by
    calc γ.1 0 0 * γ.1 1 1 - (γ.1 0 1 / (p : ℤ)) * ((p : ℤ) * γ.1 1 0)
        = γ.1 0 0 * γ.1 1 1 - ((p : ℤ) * (γ.1 0 1 / (p : ℤ))) * γ.1 1 0 := by ring
      _ = 1 := by rw [hbp, sl_det_two γ])
  have hγ'_diam : IsDM N ((u : ZMod N).val : ℤ) γ' := by
    refine ⟨Gamma0_mem.mpr ?_, hγ_diam.2⟩
    change (((p : ℤ) * γ.1 1 0 : ℤ) : ZMod N) = 0
    rw [Int.cast_mul, Gamma0_mem.mp hγ_diam.1, mul_zero]
  have hα_comm : alphaP p hp.pos * mGL γ =
      mGL γ' * alphaP p hp.pos := by
    have hbpR : (p : ℝ) * (((γ.1 0 1 / (p : ℤ) : ℤ) : ℝ)) = (γ.1 0 1 : ℝ) := by exact_mod_cast hbp
    apply Units.ext; ext i j
    change ((alphaP p hp.pos : M2 ℝ) * (γ.1.map (Int.castRingHom ℝ))) i j =
      ((γ'.1.map (Int.castRingHom ℝ)) * (alphaP p hp.pos : M2 ℝ)) i j
    fin_cases i <;> fin_cases j <;>
      simp [alphaP, mkGLPos, γ', mkSL, mul_apply, sum_univ_two, mul_comm]
    exact hbpR.symm
  have hγ_norm : ∀ h ∈ g1Upper N p, γ * h * γ⁻¹ ∈ g1Upper N p := fun h ⟨hh1, hhp⟩ => by
    refine ⟨gamma0_conj_gamma1 hγ_diam.1 hh1, ?_⟩
    have h01 : (γ * h * γ⁻¹ : SL2Z).1 0 1 = γ.1 0 0 ^ 2 * h.1 0 1 +
          γ.1 0 1 * (-γ.1 0 0 * h.1 0 0 - γ.1 0 1 * h.1 1 0 + γ.1 0 0 * h.1 1 1) := by
      change (γ.1 * h.1 * (γ⁻¹ : SL2Z).1) 0 1 = _
      rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
      simp [mul_apply, sum_univ_two]; ring
    rw [h01]; exact dvd_add (dvd_mul_of_dvd_right hhp _) (dvd_mul_of_dvd_left hγ_01 _)
  have hcoset_comm : ∀ {m : ℕ} (τ : Fin m → SL2Z), (∀ i, τ i ∈ Gamma1 N) →
      (∀ i j, τ i * (τ j)⁻¹ ∈ g1Upper N p → i = j) →
      (∀ g ∈ Gamma1 N, ∃ i, g * (τ i)⁻¹ ∈ g1Upper N p) →
      ∀ (f : S2 N) (z : ℍ), map (2 : ℤ) (mGL γ)
          (fun w => ∑ i : Fin m, map (2 : ℤ) (mGL (τ i))
              (map (2 : ℤ) (alphaP p hp.pos) (f : ℍ → ℂ)) w) z =
        ∑ i : Fin m, map (2 : ℤ) (mGL (τ i))
            (map (2 : ℤ) (alphaP p hp.pos)
              ((diamOp N u f : S2 N) : ℍ → ℂ)) z := by
    intro m τ hmem hinj hsurj f z
    have hex_j : ∀ i : Fin m, ∃ j : Fin m, (γ⁻¹ * τ i * γ) * (τ j)⁻¹ ∈ g1Upper N p :=
      fun i => hsurj (γ⁻¹ * τ i * γ)
        (by simpa using gamma0_conj_gamma1 ((Gamma0 N).inv_mem hγ_diam.1) (hmem i))
    let σ : Fin m → Fin m := fun i => Classical.choose (hex_j i)
    have hσ : ∀ i : Fin m, (γ⁻¹ * τ i * γ) * (τ (σ i))⁻¹ ∈ g1Upper N p :=
      fun i => Classical.choose_spec (hex_j i)
    have hσ_inj : Function.Injective σ := fun i₁ i₂ heq => by
      have h1 := hσ i₁; rw [heq] at h1
      have h2 := hγ_norm _ ((g1Upper N p).mul_mem h1 ((g1Upper N p).inv_mem (hσ i₂)))
      have hs : γ * (((γ⁻¹ * τ i₁ * γ) * (τ (σ i₂))⁻¹) *
          ((γ⁻¹ * τ i₂ * γ) * (τ (σ i₂))⁻¹)⁻¹) * γ⁻¹ = τ i₁ * (τ i₂)⁻¹ := by group
      rw [hs] at h2; exact hinj i₁ i₂ h2
    let eσ : Fin m ≃ Fin m := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
    have hsum : map (2 : ℤ) (mGL γ)
        (fun w => ∑ i : Fin m, map (2 : ℤ) (mGL (τ i))
            (map (2 : ℤ) (alphaP p hp.pos) (f : ℍ → ℂ)) w) z =
        ∑ i : Fin m, map (2 : ℤ) (mGL (τ i * γ))
            (map (2 : ℤ) (alphaP p hp.pos) (f : ℍ → ℂ)) z := by
      simp only [map_mul, slash_mul, sl_app, sum_mul]
    rw [hsum]
    have hterm : ∀ i : Fin m, map (2 : ℤ) (mGL (τ i * γ))
          (map (2 : ℤ) (alphaP p hp.pos) (f : ℍ → ℂ)) =
        map (2 : ℤ) (mGL (τ (eσ i)))
          (map (2 : ℤ) (alphaP p hp.pos)
            ((diamOp N u f : S2 N) : ℍ → ℂ)) := fun i => by
      let hi := γ * ((γ⁻¹ * τ i * γ) * (τ (σ i))⁻¹) * γ⁻¹
      have hhi : hi ∈ g1Upper N p := hγ_norm _ (hσ i)
      have hfac : τ i * γ = hi * (γ * τ (σ i)) := by simp only [hi]; group
      rw [hfac, map_mul, slash_mul, slashInvOn_alphaP hp.pos f hi hhi,
        map_mul, slash_mul, ← slash_mul (2 : ℤ) (alphaP p hp.pos),
        hα_comm, slash_mul,
        ← diamOp_slash u hγ'_diam (by simp) f]
      rfl
    simp_rw [hterm]
    exact Equiv.sum_comp eσ fun j => map (2 : ℤ) (mGL (τ j))
        (map (2 : ℤ) (alphaP p hp.pos)
          ((diamOp N u f : S2 N) : ℍ → ℂ)) z
  ext f z
  simp only [LinearMap.comp_apply]
  rw [congr_fun (diamOp_slash u hγ_diam
    (by simp) (heckeP hNp p hp f)) z]
  dsimp only [heckeP]
  by_cases hne : p = N
  · subst hne; rw [dif_pos rfl]
    have tr := tauSame_transversal (N := p) hp.one_lt.le
    exact hcoset_comm _ tr.1 tr.2.1 tr.2.2 f z
  · simp only [dif_neg hne]
    have tr := tauCop_transversal hp (cop_pne hp hNp hne)
    exact hcoset_comm _ tr.1 tr.2.1 tr.2.2 f z

private lemma heckeP_comm {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (heckeP hNp p hp).comp (heckeP hNp q hq) =
      (heckeP hNp q hq).comp (heckeP hNp p hp) := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · have hcop_pq : Coprime p q := cop_pne hp hq hpq
    ext f : 1; apply s2_ext_qCoeff; intro m
    have hexpand : ∀ {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂), Coprime p₁ p₂ →
        qCoeff (heckeP hNp p₁ hp₁ (heckeP hNp p₂ hp₂ f)) m = qCoeff f (m * (p₁ * p₂)) +
          (if p₂ ∣ m then
            (if h₂ : Coprime p₂ N then
              (p₂ : ℂ) * qCoeff (diamOp N (unitOfCoprime p₂ h₂) f) (m / p₂ * p₁)
            else 0)
          else 0) +
          (if p₁ ∣ m then
            (if h₁ : Coprime p₁ N then
              (p₁ : ℂ) * qCoeff (diamOp N (unitOfCoprime p₁ h₁) f) (m / p₁ * p₂)
            else 0)
          else 0) +
          (if p₁ ∣ m ∧ p₂ ∣ m then
            (if h₁₂ : Coprime p₁ N ∧ Coprime p₂ N then
              (p₁ : ℂ) * (p₂ : ℂ) * qCoeff (diamOp N
                  (unitOfCoprime p₁ h₁₂.1 * unitOfCoprime p₂ h₁₂.2) f)
                  (m / (p₁ * p₂))
            else 0)
          else 0) := by
      intro p₁ p₂ hp₁ hp₂ hc12
      rw [qCoeff_heckeP hNp hp₁, hCoeff_prime hp₁, qCoeff_heckeP hNp hp₂, hCoeff_prime hp₂]
      have hdvd2 : p₂ ∣ m * p₁ ↔ p₂ ∣ m :=
        ⟨fun h => hc12.symm.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h p₁⟩
      have hdiv2 : p₂ ∣ m → m * p₁ / p₂ = m / p₂ * p₁ := fun ⟨k, hk⟩ => by
        rw [hk, show p₂ * k * p₁ = p₂ * (k * p₁) by ring,
          mul_div_cancel_left _ hp₂.pos, mul_div_cancel_left _ hp₂.pos]
      rw [mul_assoc m p₁ p₂]
      have hpart1 : (if p₂ ∣ m * p₁ then
            (if h₂ : Coprime p₂ N then
              (p₂ : ℂ) * qCoeff (diamOp N (unitOfCoprime p₂ h₂) f) (m * p₁ / p₂)
            else 0) else 0) =
          (if p₂ ∣ m then
            (if h₂ : Coprime p₂ N then
              (p₂ : ℂ) * qCoeff (diamOp N (unitOfCoprime p₂ h₂) f) (m / p₂ * p₁)
            else 0) else 0) := by
        by_cases h2 : p₂ ∣ m
        · rw [if_pos (hdvd2.mpr h2), if_pos h2, hdiv2 h2]
        · rw [if_neg (mt hdvd2.mp h2), if_neg h2]
      rw [hpart1, add_assoc (qCoeff f _ + _)]; congr 1
      by_cases h1 : p₁ ∣ m
      · rw [if_pos h1, if_pos h1]
        have hdvd12 : p₂ ∣ m / p₁ ↔ p₂ ∣ m := by
          obtain ⟨k, rfl⟩ := h1
          rw [mul_div_cancel_left k hp₁.pos]
          exact ⟨fun h => dvd_mul_of_dvd_right h p₁, fun h => hc12.symm.dvd_of_dvd_mul_left h⟩
        by_cases hc1 : Coprime p₁ N
        · have hcomm1 : diamOp N (unitOfCoprime p₁ hc1)
              (heckeP hNp p₂ hp₂ f) =
              heckeP hNp p₂ hp₂
                (diamOp N (unitOfCoprime p₁ hc1) f) :=
            congr_arg (fun L : S2 N →ₗ[ℂ] S2 N => L f)
              (diamOp_comm_hecke hNp _ hp₂)
          rw [dif_pos hc1, dif_pos hc1, hcomm1, qCoeff_heckeP hNp hp₂, hCoeff_prime hp₂, mul_add]
          congr 1
          by_cases h2 : p₂ ∣ m
          · rw [if_pos (hdvd12.mpr h2), if_pos ⟨h1, h2⟩]
            by_cases hc2 : Coprime p₂ N
            · have hdm12 : diamOp N
                  (unitOfCoprime p₁ hc1 * unitOfCoprime p₂ hc2) f =
                  diamOp N (unitOfCoprime p₂ hc2)
                    (diamOp N (unitOfCoprime p₁ hc1) f) := by
                rw [mul_comm, diamOp_mul]; rfl
              rw [dif_pos hc2, dif_pos ⟨hc1, hc2⟩, hdm12, div_div_eq_div_mul]; ring
            · rw [dif_neg hc2, dif_neg (fun h => hc2 h.2), mul_zero]
          · rw [if_neg (mt hdvd12.mp h2), if_neg (fun h => h2 h.2), mul_zero]
        · rw [dif_neg hc1, dif_neg hc1, zero_add]
          by_cases h2 : p₂ ∣ m
          · rw [if_pos ⟨h1, h2⟩, dif_neg (fun h => hc1 h.1)]
          · rw [if_neg (fun h => h2 h.2)]
      · rw [if_neg h1, if_neg h1, if_neg (fun h => h1 h.1), add_zero]
    simp only [LinearMap.comp_apply]; rw [hexpand hp hq hcop_pq, hexpand hq hp hcop_pq.symm]
    have h4 : (if p ∣ m ∧ q ∣ m then
          (if h₁₂ : Coprime p N ∧ Coprime q N then
            (p : ℂ) * (q : ℂ) * qCoeff (diamOp N
                (unitOfCoprime p h₁₂.1 * unitOfCoprime q h₁₂.2) f)
                (m / (p * q))
          else 0) else 0) =
        (if q ∣ m ∧ p ∣ m then
          (if h₂₁ : Coprime q N ∧ Coprime p N then
            (q : ℂ) * (p : ℂ) * qCoeff (diamOp N
                (unitOfCoprime q h₂₁.1 * unitOfCoprime p h₂₁.2) f)
                (m / (q * p))
          else 0) else 0) := by
      by_cases hm : p ∣ m ∧ q ∣ m
      · rw [if_pos hm, if_pos hm.symm]
        by_cases hc : Coprime p N ∧ Coprime q N
        · rw [dif_pos hc, dif_pos hc.symm, mul_comm (unitOfCoprime p hc.1),
            mul_comm (p : ℂ) (q : ℂ), mul_comm p q]
        · rw [dif_neg hc, dif_neg (fun h => hc h.symm)]
      · rw [if_neg hm, if_neg (fun h => hm h.symm)]
    rw [h4, mul_comm p q]; ring

private lemma hCoeff_cop_mul {N : ℕ} [NeZero N]
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hcop12 : Coprime n₁ n₂)
    (f : S2 N) (hde : ∀ u : (ZMod N)ˣ, ∃ μ : ℂ, diamOp N u f = μ • f)
    (h1 : ∃ μ₁ : ℂ, ∀ m : ℕ, hCoeff N n₁ f m = μ₁ * qCoeff f m)
    (h2 : ∃ μ₂ : ℂ, ∀ m : ℕ, hCoeff N n₂ f m = μ₂ * qCoeff f m) :
    ∃ μ : ℂ, ∀ m : ℕ, hCoeff N (n₁ * n₂) f m = μ * qCoeff f m := by
  let χ : (ZMod N)ˣ → ℂ := fun u => Classical.choose (hde u)
  have hχ : ∀ u : (ZMod N)ˣ, diamOp N u f = χ u • f := fun u => Classical.choose_spec (hde u)
  obtain ⟨μ₁, hμ₁⟩ := h1
  obtain ⟨μ₂, hμ₂⟩ := h2
  refine ⟨μ₁ * μ₂, fun m => ?_⟩
  have hcalc : μ₁ * (μ₂ * qCoeff f m) = hCoeff N (n₁ * n₂) f m := by
    rw [← hμ₂ m]; dsimp only [hCoeff]; rw [mul_sum]
    have hinner : ∀ a₂ ∈ divisors (Nat.gcd m n₂), μ₁ * (if h : Coprime a₂ N then
          (a₂ : ℂ) * qCoeff (diamOp N (unitOfCoprime a₂ h) f) (m * n₂ / (a₂ * a₂))
        else 0) =
        ∑ a₁ ∈ divisors (Nat.gcd m n₁), if h : Coprime (a₁ * a₂) N then
            (((a₁ * a₂ : ℕ) : ℂ)) * qCoeff (diamOp N (unitOfCoprime (a₁ * a₂) h) f)
                (m * (n₁ * n₂) / ((a₁ * a₂) * (a₁ * a₂)))
          else 0 := fun a₂ ha₂ => by
      have ha₂g := dvd_of_mem_divisors ha₂
      have ha₂m : a₂ ∣ m := dvd_trans ha₂g (Nat.gcd_dvd_left m n₂)
      have ha₂n : a₂ ∣ n₂ := dvd_trans ha₂g (Nat.gcd_dvd_right m n₂)
      have ha₂p : 0 < a₂ := pos_of_mem_divisors ha₂
      have hgcd_eq : Nat.gcd (m * n₂ / (a₂ * a₂)) n₁ = Nat.gcd m n₁ := by
        obtain ⟨km, rfl⟩ := ha₂m
        obtain ⟨kn, rfl⟩ := ha₂n
        have hrew : a₂ * km * (a₂ * kn) / (a₂ * a₂) = km * kn := by
          rw [show a₂ * km * (a₂ * kn) = (a₂ * a₂) * (km * kn) by ring,
            mul_div_cancel_left _ (Nat.mul_pos ha₂p ha₂p)]
        rw [hrew]
        have hc_a2 : Coprime a₂ n₁ := hcop12.symm.coprime_dvd_left ⟨kn, rfl⟩
        have hc_kn : Coprime kn n₁ := hcop12.symm.coprime_dvd_left ⟨a₂, mul_comm a₂ kn⟩
        exact Nat.dvd_antisymm
          (Nat.dvd_gcd
            (by
              have h1 : Nat.gcd (km * kn) n₁ ∣ km * kn := Nat.gcd_dvd_left _ _
              have hc' : Coprime (Nat.gcd (km * kn) n₁) kn :=
                hc_kn.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
              exact dvd_mul_of_dvd_right (hc'.dvd_of_dvd_mul_right h1) a₂)
            (Nat.gcd_dvd_right _ _))
          (Nat.dvd_gcd
            (dvd_mul_of_dvd_left
              ((hc_a2.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_left
                (Nat.gcd_dvd_left _ _)) kn)
            (Nat.gcd_dvd_right _ _))
      by_cases hc2 : Coprime a₂ N
      · rw [dif_pos hc2, hχ, qCoeff_smul]
        have hpull : μ₁ * ((a₂ : ℂ) * (χ (unitOfCoprime a₂ hc2) *
            qCoeff f (m * n₂ / (a₂ * a₂)))) =
            (a₂ : ℂ) * χ (unitOfCoprime a₂ hc2) *
              (μ₁ * qCoeff f (m * n₂ / (a₂ * a₂))) := by ring
        rw [hpull, ← hμ₁ (m * n₂ / (a₂ * a₂))]; dsimp only [hCoeff]; rw [hgcd_eq, mul_sum]
        refine sum_congr rfl fun a₁ ha₁ => ?_
        by_cases hc1 : Coprime a₁ N
        · have hc12 : Coprime (a₁ * a₂) N := hc1.mul_left hc2
          rw [dif_pos hc1, dif_pos hc12]
          have hu_mul : unitOfCoprime (a₁ * a₂) hc12 =
              unitOfCoprime a₁ hc1 * unitOfCoprime a₂ hc2 := by ext; simp
          have hdm : diamOp N (unitOfCoprime (a₁ * a₂) hc12) f =
              (χ (unitOfCoprime a₁ hc1) * χ (unitOfCoprime a₂ hc2)) • f := by
            rw [hu_mul, diamOp_mul, LinearMap.comp_apply, hχ, map_smul,
              hχ, smul_smul, mul_comm]
          rw [hχ, qCoeff_smul, hdm, qCoeff_smul]
          have hdiv : m * n₂ * n₁ / (a₂ * a₂ * (a₁ * a₁)) =
              m * (n₁ * n₂) / (a₁ * a₂ * (a₁ * a₂)) := by
            rw [show m * n₂ * n₁ = m * (n₁ * n₂) by ring,
              show a₂ * a₂ * (a₁ * a₁) = a₁ * a₂ * (a₁ * a₂) by ring]
          have hdiv0 : m * n₂ / (a₂ * a₂) * n₁ / (a₁ * a₁) =
              m * n₂ * n₁ / (a₂ * a₂ * (a₁ * a₁)) := by
            have hd2 : a₂ * a₂ ∣ m * n₂ := mul_dvd_mul ha₂m ha₂n
            rw [Nat.div_mul_right_comm hd2, div_div_eq_div_mul]
          rw [hdiv0, hdiv]; push_cast; ring
        · have hnc12 : ¬ Coprime (a₁ * a₂) N := fun h => hc1 h.coprime_mul_right
          rw [dif_neg hc1, dif_neg hnc12, mul_zero]
      · rw [dif_neg hc2, mul_zero]
        exact (sum_eq_zero fun a₁ _ => dif_neg fun h => hc2 h.coprime_mul_left).symm
    rw [sum_congr rfl hinner, sum_comm, ← Finset.sum_product']
    have hcop_g : Coprime (Nat.gcd m n₁) (Nat.gcd m n₂) :=
      (hcop12.coprime_dvd_left (Nat.gcd_dvd_right m n₁)).coprime_dvd_right
        (Nat.gcd_dvd_right m n₂)
    have hgcd_mul : Nat.gcd m (n₁ * n₂) = Nat.gcd m n₁ * Nat.gcd m n₂ := hcop12.gcd_mul m
    rw [hgcd_mul]
    refine sum_bij (fun p _ => p.1 * p.2)
      (fun p hp => by
        obtain ⟨h1', h2'⟩ := Finset.mem_product.mp hp
        exact mem_divisors.mpr ⟨mul_dvd_mul (dvd_of_mem_divisors h1')
          (dvd_of_mem_divisors h2'),
          mul_ne_zero (mem_divisors.mp h1').2 (mem_divisors.mp h2').2⟩)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hp₁
        obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hp₂
        have ha_eq : p₁.1 = p₂.1 := Nat.dvd_antisymm
          (((hcop_g.coprime_dvd_left (dvd_of_mem_divisors h1a)).coprime_dvd_right
            (dvd_of_mem_divisors h2b)).dvd_of_dvd_mul_right
            ⟨p₁.2, heq.symm⟩)
          (((hcop_g.coprime_dvd_left (dvd_of_mem_divisors h2a)).coprime_dvd_right
            (dvd_of_mem_divisors h1b)).dvd_of_dvd_mul_right
            ⟨p₂.2, heq⟩)
        have hb_eq : p₁.2 = p₂.2 :=
          Nat.eq_of_mul_eq_mul_left (pos_of_mem_divisors h1a) (ha_eq ▸ heq)
        exact Prod.ext ha_eq hb_eq)
      (fun c hc => by
        let g₁ := Nat.gcd m n₁
        let g₂ := Nat.gcd m n₂
        have hg10 : g₁ ≠ 0 := fun h => by have := (Nat.gcd_eq_zero_iff.mp h).2; omega
        have hg20 : g₂ ≠ 0 := fun h => by have := (Nat.gcd_eq_zero_iff.mp h).2; omega
        refine ⟨(Nat.gcd c g₁, Nat.gcd c g₂), Finset.mem_product.mpr
          ⟨mem_divisors.mpr ⟨Nat.gcd_dvd_right c g₁, hg10⟩,
           mem_divisors.mpr ⟨Nat.gcd_dvd_right c g₂, hg20⟩⟩, ?_⟩
        rw [← hcop_g.gcd_mul c, Nat.gcd_eq_left (dvd_of_mem_divisors hc)])
      (fun _ _ => rfl)
  rw [← hcalc, mul_assoc]

private noncomputable def heckePowMu (μp pε : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => μp
  | e + 2 => μp * heckePowMu μp pε (e + 1) - pε * heckePowMu μp pε e

private lemma hCoeff_ppow_eig {N : ℕ} [NeZero N]
    {p : ℕ} (hp : Nat.Prime p) (f : S2 N)
    (hde : ∀ u : (ZMod N)ˣ, ∃ μ : ℂ, diamOp N u f = μ • f)
    (hpe : ∃ μp : ℂ, ∀ m : ℕ, hCoeff N p f m = μp * qCoeff f m) :
    ∀ e : ℕ, ∃ μ : ℂ, ∀ m : ℕ, hCoeff N (p ^ e) f m = μ * qCoeff f m := by
  obtain ⟨μp, hμp⟩ := hpe
  let εp : ℂ := if h : Coprime p N then
    Classical.choose (hde (unitOfCoprime p h)) else 0
  have hrec : ∀ m : ℕ, qCoeff f (m * p) =
      μp * qCoeff f m - if p ∣ m then (p : ℂ) * εp * qCoeff f (m / p) else 0 := fun m => by
    have h := (hμp m).symm.trans (hCoeff_prime hp f m)
    by_cases hpm : p ∣ m
    · rw [if_pos hpm] at h ⊢
      by_cases hc : Coprime p N
      · have hd := Classical.choose_spec (hde (unitOfCoprime p hc))
        rw [dif_pos hc, hd, qCoeff_smul] at h
        have hε : εp = Classical.choose (hde (unitOfCoprime p hc)) := dif_pos hc
        rw [hε]; linear_combination -h
      · have hε : εp = 0 := dif_neg hc
        rw [dif_neg hc, add_zero] at h; rw [hε]; simpa using h.symm
    · rw [if_neg hpm, add_zero] at h; rw [if_neg hpm, sub_zero]; exact h.symm
  have hpow_diam : ∀ j : ℕ, (if h : Coprime (p ^ j) N then
      fun k => (↑(p ^ j) : ℂ) * qCoeff (diamOp N (unitOfCoprime (p ^ j) h) f) k
      else fun _ => 0) =
      fun k => ((p : ℂ) * εp) ^ j * qCoeff f k := fun j => by
    induction j with
    | zero =>
      ext k; simp only [pow_zero, Nat.cast_one, one_mul]
      rw [dif_pos (Nat.coprime_one_left N)]
      have h1 : unitOfCoprime 1 (Nat.coprime_one_left N) = 1 := by ext; simp
      rw [h1, diamOp_one, LinearMap.id_apply]
    | succ j ih =>
      ext k
      by_cases hc : Coprime p N
      · have hcj : Coprime (p ^ j) N := hc.pow_left j
        have hcs : Coprime (p ^ (j + 1)) N := hc.pow_left (j + 1)
        have hih := congr_fun ih k
        rw [dif_pos hcj] at hih; rw [dif_pos hcs]
        have hu : unitOfCoprime (p ^ (j + 1)) hcs =
            unitOfCoprime p hc * unitOfCoprime (p ^ j) hcj := by
          ext; simp [pow_succ, mul_comm]
        have hε : εp = Classical.choose (hde (unitOfCoprime p hc)) := dif_pos hc
        have hdc := congr_arg (fun L : S2 N →ₗ[ℂ] S2 N => L f)
          (diamOp_comm (unitOfCoprime p hc) (unitOfCoprime (p ^ j) hcj))
        rw [hu, diamOp_mul, hdc, LinearMap.comp_apply,
          Classical.choose_spec (hde (unitOfCoprime p hc)), map_smul, qCoeff_smul]
        calc (((p ^ (j + 1) : ℕ) : ℂ)) * (Classical.choose (hde (unitOfCoprime p hc)) *
                qCoeff (diamOp N (unitOfCoprime (p ^ j) hcj) f) k)
            = ((p : ℂ) * εp) * ((((p ^ j : ℕ) : ℂ)) *
                qCoeff (diamOp N (unitOfCoprime (p ^ j) hcj) f) k) := by
              rw [hε, pow_succ]; push_cast; ring
          _ = ((p : ℂ) * εp) ^ (j + 1) * qCoeff f k := by rw [hih, pow_succ]; ring
      · have hncs : ¬ Coprime (p ^ (j + 1)) N := fun h =>
          hc (by rw [pow_succ] at h; exact h.coprime_mul_left)
        have hε : εp = 0 := dif_neg hc
        rw [dif_neg hncs, hε, mul_zero, zero_pow (by omega), zero_mul]
  let μSeq : ℕ → ℂ := heckePowMu μp ((p : ℂ) * εp)
  have hpe_eq : ∀ e m : ℕ, hCoeff N (p ^ e) f m = μSeq e * qCoeff f m := by
    intro e
    induction e using Nat.strong_induction_on with
    | h e ih =>
      rcases e with _ | _ | e
      · intro m
        dsimp only [hCoeff, μSeq, heckePowMu]
        have hu1 : diamOp N (unitOfCoprime 1 (Nat.coprime_one_left N)) f = f := by
          have h1 : unitOfCoprime 1 (Nat.coprime_one_left N) = 1 := by ext; simp
          rw [h1, diamOp_one, LinearMap.id_apply]
        simp [hu1]
      · intro m; change hCoeff N (p ^ 1) f m = μp * qCoeff f m; rw [pow_one]; exact hμp m
      · intro m
        dsimp only [μSeq, heckePowMu]
        rw [sub_mul, mul_assoc, ← ih (e + 1) (by omega) m, mul_assoc ((p : ℂ) * εp),
          ← ih e (by omega) m]
        have hsum_pow : ∀ t : ℕ, hCoeff N (p ^ t) f m = ∑ j ∈ range (t + 1),
              if p ^ j ∣ m then ((p : ℂ) * εp) ^ j * qCoeff f (m * p ^ t / (p ^ j * p ^ j))
              else 0 := fun t => by
          dsimp only [hCoeff]
          have hgcd_d : divisors (Nat.gcd m (p ^ t)) =
              Finset.map ⟨(p ^ ·), Nat.pow_right_injective hp.one_lt⟩
                ((range (t + 1)).filter (fun j => p ^ j ∣ m)) := by
            ext a
            simp only [mem_divisors, Finset.mem_map, mem_filter, mem_range,
              Function.Embedding.coeFn_mk, Nat.dvd_gcd_iff,
              ne_eq, Nat.gcd_eq_zero_iff, pow_eq_zero_iff', hp.ne_zero, false_and, and_false,
              not_false_eq_true, and_true]
            refine ⟨fun ⟨ham, hat⟩ => ?_, fun ⟨j, ⟨hjt, hjm⟩, heq⟩ =>
              heq ▸ ⟨hjm, Nat.pow_dvd_pow p (by omega)⟩⟩
            obtain ⟨j, hjt, rfl⟩ := (Nat.dvd_prime_pow hp).mp hat
            exact ⟨j, ⟨by omega, ham⟩, rfl⟩
          rw [hgcd_d, Finset.sum_map, sum_filter]
          refine sum_congr rfl fun j _ => ?_
          dsimp only [Function.Embedding.coeFn_mk]
          by_cases hjm : p ^ j ∣ m
          · rw [if_pos hjm, if_pos hjm]
            have hpd := congr_fun (hpow_diam j) (m * p ^ t / (p ^ j * p ^ j))
            by_cases hcj : Coprime (p ^ j) N
            · rw [dif_pos hcj] at hpd ⊢; exact hpd
            · rw [dif_neg hcj] at hpd ⊢; exact hpd
          · rw [if_neg hjm, if_neg hjm]
        rw [hsum_pow (e + 2), hsum_pow (e + 1), hsum_pow e, mul_sum, mul_sum]
        have hstep : ∀ j ∈ range (e + 2), μp * (if p ^ j ∣ m then
              ((p : ℂ) * εp) ^ j * qCoeff f (m * p ^ (e + 1) / (p ^ j * p ^ j)) else 0) =
            (if p ^ j ∣ m then
              ((p : ℂ) * εp) ^ j * qCoeff f (m * p ^ (e + 2) / (p ^ j * p ^ j)) else 0) +
            (if p ^ j ∣ m ∧ p ∣ m * p ^ (e + 1) / (p ^ j * p ^ j) then
              ((p : ℂ) * εp) ^ (j + 1) *
                qCoeff f (m * p ^ (e + 1) / (p ^ j * p ^ j) / p) else 0) := fun j hj => by
          have hje : j ≤ e + 1 := by have := mem_range.mp hj; omega
          by_cases hjm : p ^ j ∣ m
          · have hd : p ^ j * p ^ j ∣ m * p ^ (e + 1) := mul_dvd_mul hjm (Nat.pow_dvd_pow p hje)
            have hmul_p : m * p ^ (e + 1) / (p ^ j * p ^ j) * p =
                m * p ^ (e + 2) / (p ^ j * p ^ j) := by
              rw [Nat.div_mul_right_comm hd, mul_assoc m (p ^ (e + 1)) p]; rfl
            have hr := hrec (m * p ^ (e + 1) / (p ^ j * p ^ j))
            rw [hmul_p] at hr
            have hrm : μp * qCoeff f (m * p ^ (e + 1) / (p ^ j * p ^ j)) =
                qCoeff f (m * p ^ (e + 2) / (p ^ j * p ^ j)) +
                if p ∣ m * p ^ (e + 1) / (p ^ j * p ^ j) then
                  (p : ℂ) * εp * qCoeff f (m * p ^ (e + 1) / (p ^ j * p ^ j) / p)
                else 0 := by linear_combination -hr
            rw [if_pos hjm, if_pos hjm,
              show μp * (((p : ℂ) * εp) ^ j * qCoeff f (m * p ^ (e + 1) / (p ^ j * p ^ j))) =
                ((p : ℂ) * εp) ^ j * (μp * qCoeff f (m * p ^ (e + 1) / (p ^ j * p ^ j))) by ring,
              hrm, mul_add]
            congr 1
            by_cases hpd : p ∣ m * p ^ (e + 1) / (p ^ j * p ^ j)
            · rw [if_pos hpd, if_pos ⟨hjm, hpd⟩, pow_succ]; ring
            · rw [if_neg hpd, if_neg (fun h => hpd h.2), mul_zero]
          · simp [hjm]
        rw [sum_congr rfl hstep, sum_add_distrib]; rw [sum_range_succ _ (e + 2)]
        conv_rhs => arg 1; arg 2; rw [sum_range_succ _ (e + 1)]
        have hcancel_mid : ∀ j ∈ range (e + 1),
            (if p ^ j ∣ m ∧ p ∣ m * p ^ (e + 1) / (p ^ j * p ^ j) then
              ((p : ℂ) * εp) ^ (j + 1) *
                qCoeff f (m * p ^ (e + 1) / (p ^ j * p ^ j) / p) else 0) =
            ((p : ℂ) * εp) * (if p ^ j ∣ m then
              ((p : ℂ) * εp) ^ j * qCoeff f (m * p ^ e / (p ^ j * p ^ j)) else 0) :=
          fun j hj => by
            have hje : j ≤ e := by have := mem_range.mp hj; omega
            by_cases hjm : p ^ j ∣ m
            · have hd0 : p ^ j * p ^ j ∣ m * p ^ e := mul_dvd_mul hjm (Nat.pow_dvd_pow p hje)
              have hq_eq : m * p ^ (e + 1) / (p ^ j * p ^ j) =
                  (m * p ^ e / (p ^ j * p ^ j)) * p := by
                rw [pow_succ, ← mul_assoc, Nat.div_mul_right_comm hd0]
              rw [hq_eq, if_pos ⟨hjm, dvd_mul_left p _⟩, if_pos hjm,
                Nat.mul_div_cancel _ hp.pos, pow_succ]; ring
            · simp [hjm]
        have hlast_eq :
            (if p ^ (e + 1) ∣ m ∧ p ∣ m * p ^ (e + 1) / (p ^ (e + 1) * p ^ (e + 1)) then
              ((p : ℂ) * εp) ^ (e + 2) *
                qCoeff f (m * p ^ (e + 1) / (p ^ (e + 1) * p ^ (e + 1)) / p) else 0) =
            (if p ^ (e + 2) ∣ m then
              ((p : ℂ) * εp) ^ (e + 2) *
                qCoeff f (m * p ^ (e + 2) / (p ^ (e + 2) * p ^ (e + 2))) else 0) := by
          have hppos : 0 < p ^ (e + 1) := pow_pos hp.pos _
          have hiff : (p ^ (e + 1) ∣ m ∧
              p ∣ m * p ^ (e + 1) / (p ^ (e + 1) * p ^ (e + 1))) ↔ p ^ (e + 2) ∣ m := by
            refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
            · rw [Nat.mul_div_mul_right _ _ hppos] at h2
              obtain ⟨k, rfl⟩ := h1
              rw [mul_div_cancel_left k hppos] at h2
              obtain ⟨l, rfl⟩ := h2
              exact ⟨l, by ring⟩
            · obtain ⟨l, rfl⟩ := h
              have h1 : p ^ (e + 1) ∣ p ^ (e + 2) * l := ⟨p * l, by rw [pow_succ, mul_assoc]⟩
              refine ⟨h1, ?_⟩
              rw [Nat.mul_div_mul_right _ _ hppos, pow_succ, mul_assoc,
                mul_div_cancel_left _ hppos]
              exact dvd_mul_right p l
          by_cases h2 : p ^ (e + 2) ∣ m
          · rw [if_pos (hiff.mpr h2), if_pos h2]
            rw [Nat.mul_div_mul_right _ _ hppos, div_div_eq_div_mul, ← pow_succ,
              Nat.mul_div_mul_right _ _ (pow_pos hp.pos (e + 2))]
          · rw [if_neg (mt hiff.mp h2), if_neg h2]
        rw [sum_congr rfl hcancel_mid, hlast_eq]; ring
  exact fun e => ⟨μSeq e, hpe_eq e⟩

private lemma isEig_of_prime {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    {f : S2 N} (hf0 : f ≠ 0)
    (hde : ∀ u : (ZMod N)ˣ, ∃ μ : ℂ, diamOp N u f = μ • f)
    (hpe : ∀ p : ℕ, (hp : Nat.Prime p) → ∃ μ : ℂ, heckeP hNp p hp f = μ • f) :
    IsEigenform N f := by
  refine ⟨hf0, ?_, ?_⟩
  · intro d γ hγ
    have : Fact (1 < N) := ⟨hNp.one_lt⟩
    have hd_unit : IsUnit (d : ZMod N) := by
      have hdet := congr_arg (Int.cast : ℤ → ZMod N) (sl_det_two γ)
      push_cast at hdet; rw [Gamma0_mem.mp hγ.1, mul_zero, sub_zero, hγ.2] at hdet
      exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hdet)
    obtain ⟨u, hu⟩ := hd_unit
    obtain ⟨μ, hμ⟩ := hde u
    refine ⟨μ, fun z => ?_⟩
    rw [← congr_fun (diamOp_slash u hγ hu.symm f) z, hμ]
    rfl
  · have hall : ∀ n : ℕ, 1 ≤ n →
        ∃ μ : ℂ, ∀ m : ℕ, hCoeff N n f m = μ * qCoeff f m := by
      intro n
      refine Nat.recOnPosPrimePosCoprime
        (fun p k hp hk _ => hCoeff_ppow_eig hp f hde
            (by
              obtain ⟨μ, hμ⟩ := hpe p hp
              refine ⟨μ, fun m => ?_⟩
              rw [← qCoeff_heckeP hNp hp f m, hμ, qCoeff_smul]) k)
        (fun h => (by omega : False).elim)
        (fun _ => by
          refine ⟨1, fun m => ?_⟩
          dsimp only [hCoeff]
          have hu1 : diamOp N (unitOfCoprime 1 (Nat.coprime_one_left N)) f = f := by
            have h1 : unitOfCoprime 1 (Nat.coprime_one_left N) = 1 := by ext; simp
            rw [h1, diamOp_one, LinearMap.id_apply]
          simp [hu1])
        (fun a b ha hb hcop iha ihb _ => hCoeff_cop_mul (by omega) (by omega) hcop f hde
            (iha (by omega)) (ihb (by omega))) n
    intro n hn
    obtain ⟨μ, hμ⟩ := hall n hn
    refine ⟨μ, fun z => ?_⟩
    have h1 := heckeFun_hasSum hn f z
    have h2 := ((qCoeff_hasSum f z).mul_left μ).congr_fun fun m => by
      rw [← mul_assoc, ← hμ m]
    exact h1.unique h2

private lemma zero_of_away_eigs {N : ℕ} [NeZero N] (hNp : Nat.Prime N)
    (g : S2 N)
    (hde : ∀ u : (ZMod N)ˣ, ∃ μ : ℂ, diamOp N u g = μ • g)
    (hpe : ∀ p : ℕ, (hp : Nat.Prime p) → p ≠ N → ∃ μ : ℂ, heckeP hNp p hp g = μ • g)
    (ha1 : qCoeff g 1 = 0) : g = 0 := by
  refine s2_zero_nonmult hNp g fun m hm => ?_
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · exact (hm (dvd_zero N)).elim
    · rcases eq_or_ne m 1 with rfl | hm1
      · exact ha1
      · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
        have hpN : p ≠ N := fun h => hm (h ▸ hpm)
        obtain ⟨k, rfl⟩ := hpm
        have hk0 : k ≠ 0 := fun h => hm0 (by simp [h])
        have hk_lt : k < p * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
        have hk_nd : ¬ N ∣ k := fun h => hm (dvd_mul_of_dvd_right h p)
        have hgk : qCoeff g k = 0 := ih k hk_lt hk_nd
        obtain ⟨μp, hμp⟩ := hpe p hp hpN
        have h1 : qCoeff (heckeP hNp p hp g) k = 0 := by rw [hμp, qCoeff_smul, hgk, mul_zero]
        rw [qCoeff_heckeP hNp hp, hCoeff_prime hp, mul_comm k p] at h1
        by_cases hpk : p ∣ k
        · have hcop := cop_pne hp hNp hpN
          obtain ⟨εp, hεp⟩ := hde (unitOfCoprime p hcop)
          have hkp_lt : k / p < p * k := lt_of_le_of_lt (Nat.div_le_self k p) hk_lt
          have hkp_nd : ¬ N ∣ k / p := fun h =>
            hk_nd (by rw [← Nat.mul_div_cancel' hpk]; exact dvd_mul_of_dvd_right h p)
          have hkp0 : qCoeff g (k / p) = 0 := ih (k / p) hkp_lt hkp_nd
          rw [if_pos hpk, dif_pos hcop, hεp, qCoeff_smul, hkp0,
            mul_zero, mul_zero, add_zero] at h1
          exact h1
        · rwa [if_neg hpk, add_zero] at h1

private theorem normEig_equiv {N : ℕ} [NeZero N]
    [FiniteDimensional ℂ (S2 N)] (hNp : Nat.Prime N) :
    Nonempty (Fin (dimS2Gamma1 N) ≃ {f : S2 N // IsNormalizedEigenform N f}) := by
  let ℱ : Set (S2 N →ₗ[ℂ] S2 N) := {T | (∃ u : (ZMod N)ˣ, T = diamOp N u) ∨
      (∃ (u : (ZMod N)ˣ) (p : ℕ) (hp : Nat.Prime p),
        p ≠ N ∧ T = (diamOp N u).comp (heckeP hNp p hp))}
  have hcomm_gen : ∀ (u : (ZMod N)ˣ) {p : ℕ} (hp : Nat.Prime p),
      (diamOp N u).comp (heckeP hNp p hp) = (heckeP hNp p hp).comp (diamOp N u) :=
    fun u _ hp => diamOp_comm_hecke hNp u hp
  have hℱ_comm : ∀ T ∈ ℱ, ∀ S ∈ ℱ, T.comp S = S.comp T := by
    rintro T (⟨u₁, rfl⟩ | ⟨u₁, p₁, hp₁, _, rfl⟩) S (⟨u₂, rfl⟩ | ⟨u₂, p₂, hp₂, _, rfl⟩)
    · exact diamOp_comm u₁ u₂
    · calc (diamOp N u₁).comp ((diamOp N u₂).comp (heckeP hNp p₂ hp₂))
          = ((diamOp N u₂).comp (diamOp N u₁)).comp
              (heckeP hNp p₂ hp₂) := by
            rw [← LinearMap.comp_assoc, diamOp_comm u₁ u₂]
        _ = ((diamOp N u₂).comp (heckeP hNp p₂ hp₂)).comp
              (diamOp N u₁) := by
            simp only [LinearMap.comp_assoc, hcomm_gen u₁ hp₂]
    · calc ((diamOp N u₁).comp (heckeP hNp p₁ hp₁)).comp (diamOp N u₂)
          = (diamOp N u₁).comp
              ((diamOp N u₂).comp (heckeP hNp p₁ hp₁)) := by
            simp only [LinearMap.comp_assoc, hcomm_gen u₂ hp₁]
        _ = (diamOp N u₂).comp
              ((diamOp N u₁).comp (heckeP hNp p₁ hp₁)) := by
            rw [← LinearMap.comp_assoc, diamOp_comm u₁ u₂, LinearMap.comp_assoc]
    · have hc12 := heckeP_comm hNp hp₁ hp₂
      have hdu := diamOp_comm u₁ u₂
      calc ((diamOp N u₁).comp (heckeP hNp p₁ hp₁)).comp
            ((diamOp N u₂).comp (heckeP hNp p₂ hp₂))
          = (diamOp N u₁).comp (((heckeP hNp p₁ hp₁).comp
              (diamOp N u₂)).comp (heckeP hNp p₂ hp₂)) := by
            simp only [LinearMap.comp_assoc]
        _ = ((diamOp N u₁).comp (diamOp N u₂)).comp
              ((heckeP hNp p₁ hp₁).comp (heckeP hNp p₂ hp₂)) := by
            rw [← hcomm_gen u₂ hp₁]; simp only [LinearMap.comp_assoc]
        _ = ((diamOp N u₂).comp (diamOp N u₁)).comp
              ((heckeP hNp p₂ hp₂).comp (heckeP hNp p₁ hp₁)) := by
            rw [hdu, hc12]
        _ = (diamOp N u₂).comp (((diamOp N u₁).comp
              (heckeP hNp p₂ hp₂)).comp (heckeP hNp p₁ hp₁)) := by
            simp only [LinearMap.comp_assoc]
        _ = ((diamOp N u₂).comp (heckeP hNp p₂ hp₂)).comp
              ((diamOp N u₁).comp (heckeP hNp p₁ hp₁)) := by
            rw [hcomm_gen u₁ hp₂]; simp only [LinearMap.comp_assoc]
  have hℱ_adj : ∀ S ∈ ℱ, ∃ S' ∈ ℱ, ∀ x y, petB (S' x) y = petB x (S y) := by
    rintro S (⟨u, rfl⟩ | ⟨u, p, hp, hne, rfl⟩)
    · exact ⟨diamOp N u⁻¹, Or.inl ⟨u⁻¹, rfl⟩, diamOp_adj u⟩
    · let up : (ZMod N)ˣ := unitOfCoprime p (cop_pne hp hNp hne)
      refine ⟨(diamOp N (up⁻¹ * u⁻¹)).comp (heckeP hNp p hp),
        Or.inr ⟨up⁻¹ * u⁻¹, p, hp, hne, rfl⟩, fun x y => ?_⟩
      have hadj_u := diamOp_adj u x
        (heckeP hNp p hp y)
      have hadj_p := heckeP_adj hNp
        hp hne (diamOp N u⁻¹ x) y
      have hrew : heckeP hNp p hp
          (diamOp N up⁻¹ (diamOp N u⁻¹ x)) =
          ((diamOp N (up⁻¹ * u⁻¹)).comp (heckeP hNp p hp)) x := by
        have h1 : diamOp N up⁻¹ (diamOp N u⁻¹ x) =
            diamOp N (up⁻¹ * u⁻¹) x := by
          rw [diamOp_mul]; rfl
        rw [h1, ← LinearMap.comp_apply, ← hcomm_gen (up⁻¹ * u⁻¹) hp]
      change _ = petB x (diamOp N u (heckeP hNp p hp y)); rw [← hadj_u, ← hadj_p, hrew]
  obtain ⟨b, hli, heig⟩ := exists_eigbasis petB
    (petB_add_right) (petB_smul_right) petB_symm
    (petB_pos) ℱ hℱ_comm hℱ_adj
  have hb_d : ∀ i u, ∃ μ : ℂ, diamOp N u (b i) = μ • b i := fun i u => heig i _ (Or.inl ⟨u, rfl⟩)
  have hb_p : ∀ i p (hp : Nat.Prime p), p ≠ N →
      ∃ μ : ℂ, heckeP hNp p hp (b i) = μ • b i := fun i p hp hne => by
    simpa [diamOp_one] using heig i _ (Or.inr ⟨1, p, hp, hne, rfl⟩)
  have ha1_ne : ∀ i : Fin (dimS2Gamma1 N), qCoeff (b i) 1 ≠ 0 := fun i h0 => hli.ne_zero i
      (zero_of_away_eigs hNp (b i) (hb_d i) (hb_p i) h0)
  let e : Fin (dimS2Gamma1 N) → S2 N := fun i => (qCoeff (b i) 1)⁻¹ • b i
  have he_a1 : ∀ i, qCoeff (e i) 1 = 1 := fun i => by
    simp only [e, qCoeff_smul, inv_mul_cancel₀ (ha1_ne i)]
  have he_d : ∀ i u, ∃ μ : ℂ, diamOp N u (e i) = μ • e i := fun i u => by
    obtain ⟨μ, hμ⟩ := hb_d i u
    exact ⟨μ, by dsimp only [e]; rw [map_smul, hμ, smul_comm _ μ]⟩
  have he_p : ∀ i p (hp : Nat.Prime p), p ≠ N →
      ∃ μ : ℂ, heckeP hNp p hp (e i) = μ • e i := fun i p hp hne => by
    obtain ⟨μ, hμ⟩ := hb_p i p hp hne
    exact ⟨μ, by dsimp only [e]; rw [map_smul, hμ, smul_comm _ μ]⟩
  have he_norm : ∀ i, IsNormalizedEigenform N (e i) := fun i => by
    have he0 : e i ≠ 0 := fun h => by
      have := he_a1 i; rw [h, qCoeff_zero] at this; exact zero_ne_one this
    have he_allp : ∀ p (hp : Nat.Prime p),
        ∃ μ : ℂ, heckeP hNp p hp (e i) = μ • e i := fun p hp => by
      by_cases hne : p ≠ N
      · exact he_p i p hp hne
      · rw [Classical.not_not] at hne; subst p
        let μN : ℂ := qCoeff (heckeP hNp N hp (e i)) 1
        let g : S2 N := heckeP hNp N hp (e i) - μN • e i
        have hg_d : ∀ u, ∃ μ : ℂ, diamOp N u g = μ • g := fun u => by
          obtain ⟨μ, hμ⟩ := he_d i u
          refine ⟨μ, ?_⟩
          have hc := congr_arg (fun L : S2 N →ₗ[ℂ] S2 N => L (e i))
            (hcomm_gen u hp)
          change diamOp N u (heckeP hNp N hp (e i)) = heckeP hNp N hp (diamOp N u (e i)) at hc
          calc diamOp N u g
              = diamOp N u (heckeP hNp N hp (e i)) -
                  μN • diamOp N u (e i) := by dsimp only [g]; rw [map_sub, map_smul _ μN]
            _ = μ • heckeP hNp N hp (e i) - μN • (μ • e i) := by
                rw [hc, hμ, map_smul _ μ]
            _ = μ • g := by dsimp only [g]; rw [smul_sub, smul_comm μN μ]
        have hg_p : ∀ q (hq : Nat.Prime q), q ≠ N →
            ∃ μ : ℂ, heckeP hNp q hq g = μ • g := fun q hq hne => by
          obtain ⟨μ, hμ⟩ := he_p i q hq hne
          refine ⟨μ, ?_⟩
          have hc := congr_arg (fun L : S2 N →ₗ[ℂ] S2 N => L (e i))
            (heckeP_comm hNp hq hp)
          change heckeP hNp q hq (heckeP hNp N hp (e i)) =
            heckeP hNp N hp (heckeP hNp q hq (e i)) at hc
          calc heckeP hNp q hq g
              = heckeP hNp q hq (heckeP hNp N hp (e i)) -
                  μN • heckeP hNp q hq (e i) := by
                dsimp only [g]; rw [map_sub, map_smul _ μN]
            _ = μ • heckeP hNp N hp (e i) - μN • (μ • e i) := by
                rw [hc, hμ, map_smul _ μ]
            _ = μ • g := by dsimp only [g]; rw [smul_sub, smul_comm μN μ]
        have hg_a1 : qCoeff g 1 = 0 := by
          simp only [g, qCoeff_sub, qCoeff_smul, he_a1 i, mul_one, μN, sub_self]
        have hg0 := zero_of_away_eigs hNp g
          hg_d hg_p hg_a1
        exact ⟨μN, sub_eq_zero.mp hg0⟩
    exact ⟨isEig_of_prime hNp he0 (he_d i) he_allp, he_a1 i⟩
  have he_li : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hb0 : ∑ j, (c j * (qCoeff (b j) 1)⁻¹) • b j = 0 := by
      simpa only [e, smul_smul] using hc
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hb0 i)).resolve_right
      (inv_ne_zero (ha1_ne i))
  rcases eq_or_ne (dimS2Gamma1 N) 0 with hd0 | hd0
  · have hsub : Subsingleton (S2 N) := Module.finrank_zero_iff.mp hd0
    have hempty : IsEmpty {f : S2 N // IsNormalizedEigenform N f} :=
      ⟨fun ⟨f, hf⟩ => hf.1.1 (Subsingleton.elim f 0)⟩
    have hemptyF : IsEmpty (Fin (dimS2Gamma1 N)) := ⟨fun i => (hd0 ▸ i).elim0⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩
  have _hneF : Nonempty (Fin (dimS2Gamma1 N)) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  let bas : Module.Basis (Fin (dimS2Gamma1 N)) ℂ (S2 N) :=
    basisOfLinearIndependentOfCardEqFinrank he_li (Fintype.card_fin _)
  have hbas_coe : ∀ i, bas i = e i := fun i =>
    congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank he_li (Fintype.card_fin _)) i
  have hbij : Function.Bijective (fun i : Fin (dimS2Gamma1 N) =>
      (⟨e i, he_norm i⟩ : {f : S2 N // IsNormalizedEigenform N f})) := by
    refine ⟨fun i j hij => he_li.injective (congr_arg Subtype.val hij), fun ⟨f, hf⟩ => ?_⟩
    let c : Fin (dimS2Gamma1 N) → ℂ := fun i => bas.repr f i
    have hrep : f = ∑ i, c i • e i := by
      simpa only [c, hbas_coe] using (bas.sum_repr f).symm
    have hmatch : ∀ (T : S2 N →ₗ[ℂ] S2 N) (μf : ℂ) (μe : Fin (dimS2Gamma1 N) → ℂ),
        T f = μf • f → (∀ i, T (e i) = μe i • e i) →
        ∀ i, c i ≠ 0 → μe i = μf := fun T μf μe hTf hTe i hci => by
      have h1 : T f = ∑ j, (c j * μe j) • e j := by
        conv_lhs => rw [hrep]
        simp only [map_sum, map_smul, hTe, smul_smul]
      have h2 : μf • f = ∑ j, (c j * μf) • e j := by
        conv_lhs => rw [hrep]
        simp only [Finset.smul_sum, smul_smul, mul_comm μf]
      have hsub : ∑ j, (c j * (μe j - μf)) • e j = 0 := by
        have h0 : (∑ j, (c j * μe j) • e j) - (∑ j, (c j * μf) • e j) = 0 :=
          sub_eq_zero.mpr (h1.symm.trans (hTf.trans h2))
        rw [← sum_sub_distrib] at h0
        exact (sum_congr rfl fun j _ => by rw [mul_sub, sub_smul]).trans h0
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp (Fintype.linearIndependent_iff.mp he_li _ hsub i)).resolve_left hci)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ ≠ 0 := by
      by_contra hall; simp only [not_exists, Classical.not_not] at hall
      apply hf.1.1; rw [hrep]; simp [hall]
    have huniq_i : ∀ j, c j ≠ 0 → j = i₀ := fun j hcj => by
      by_contra hne
      have hd_eq : ∀ u, ∃ μ : ℂ, diamOp N u (e j - e i₀) = μ • (e j - e i₀) := fun u => by
        have hspec := Classical.choose_spec (diam_choose u)
        obtain ⟨μf, hμf⟩ := hf.1.2.1 _ _ hspec
        have hTf : diamOp N u f = μf • f := by ext z; exact hμf z
        let μe : Fin (dimS2Gamma1 N) → ℂ := fun k => Classical.choose (he_d k u)
        have hTe : ∀ k, diamOp N u (e k) = μe k • e k := fun k => Classical.choose_spec (he_d k u)
        have hj := hmatch _ μf μe hTf hTe j hcj
        have hi := hmatch _ μf μe hTf hTe i₀ hi₀
        exact ⟨μf, by rw [map_sub, hTe j, hTe i₀, hj, hi, smul_sub]⟩
      have hp_eq : ∀ p (hp : Nat.Prime p), p ≠ N →
          ∃ μ : ℂ, heckeP hNp p hp (e j - e i₀) = μ • (e j - e i₀) :=
        fun p hp hpN => by
          obtain ⟨μf, hμf⟩ := hf.1.2.2 p hp.one_lt.le
          have hTf : heckeP hNp p hp f = μf • f := by
            ext z; rw [heckeP_apply hNp p hp f z, hμf z]; rfl
          let μe : Fin (dimS2Gamma1 N) → ℂ := fun k => Classical.choose (he_p k p hp hpN)
          have hTe : ∀ k, heckeP hNp p hp (e k) = μe k • e k :=
            fun k => Classical.choose_spec (he_p k p hp hpN)
          have hj := hmatch _ μf μe hTf hTe j hcj
          have hi := hmatch _ μf μe hTf hTe i₀ hi₀
          exact ⟨μf, by rw [map_sub, hTe j, hTe i₀, hj, hi, smul_sub]⟩
      have ha1_0 : qCoeff (e j - e i₀) 1 = 0 := by rw [qCoeff_sub, he_a1, he_a1, sub_self]
      have h0 := zero_of_away_eigs hNp
        (e j - e i₀) hd_eq hp_eq ha1_0
      exact hne (he_li.injective (sub_eq_zero.mp h0))
    have hf_single : f = c i₀ • e i₀ := by
      rw [hrep, Finset.sum_eq_single i₀
        (fun j _ hne => by
          have h0 : c j = 0 := by by_contra h; exact hne (huniq_i j h)
          rw [h0, zero_smul])
        (fun h => (h (mem_univ i₀)).elim)]
    have hc1 : c i₀ = 1 := by
      have h1 : qCoeff f 1 = 1 := hf.2
      rw [hf_single, qCoeff_smul, he_a1 i₀, mul_one] at h1; exact h1
    rw [hc1, one_smul] at hf_single; exact ⟨i₀, Subtype.ext hf_single.symm⟩
  exact ⟨Equiv.ofBijective _ hbij⟩

private lemma conjS2_qCoeff {N : ℕ} [NeZero N]
    (conjS2 : S2 N → S2 N)
    (hcoe : ∀ (f : S2 N) (z : ℍ), conjS2 f z = star (f (reflH z)))
    (f : S2 N) (m : ℕ) :
    qCoeff (conjS2 f) m = star (qCoeff f m) := by
  refine qCoeff_eq_of_hasSum (c := fun k => star (qCoeff f k)) (conjS2 f) (fun z => ?_) m
  have hq : Function.Periodic.qParam (1 : ℝ) ((reflH z : ℍ) : ℂ) =
      star (Function.Periodic.qParam (1 : ℝ) (z : ℂ)) := by
    change cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (-star (z : ℂ)) / ((1 : ℝ) : ℂ)) =
      (starRingEnd ℂ) (cexp ((2 : ℂ) * (Real.pi : ℂ) * I * (z : ℂ) / ((1 : ℝ) : ℂ)))
    rw [← exp_conj]; congr 1
    simp only [ofReal_one, div_one, map_mul, map_ofNat, conj_ofReal, conj_I, star_def]; ring
  have hs := (qCoeff_hasSum f (reflH z)).star
  rw [← hcoe f z] at hs
  exact hs.congr_fun fun k => by rw [star_mul, star_pow, hq, star_star, mul_comm]

private lemma conjS2_normEig {N : ℕ} [NeZero N]
    (conjS2 : S2 N → S2 N)
    (hcoe : ∀ (f : S2 N) (z : ℍ), conjS2 f z = star (f (reflH z)))
    (hcsl : ∀ (γ : SL2Z) (g : ℍ → ℂ), map (2 : ℤ) (mGL γ) (conjFun g) =
        conjFun (map (2 : ℤ) (mGL (conjSL γ)) g))
    {f : S2 N} (hf : IsNormalizedEigenform N f) :
    IsNormalizedEigenform N (conjS2 f) := by
  have hc_a1 : qCoeff (conjS2 f) 1 = 1 := by
    rw [conjS2_qCoeff conjS2 hcoe f 1, show qCoeff f 1 = 1 from hf.2, star_one]
  have hc_ne0 : conjS2 f ≠ 0 := fun h0 => by
    rw [h0, qCoeff_zero] at hc_a1; exact zero_ne_one hc_a1
  have hconj_diam : ∀ {d : ℤ} {γ : SL2Z}, IsDM N d γ →
      IsDM N d (conjSL γ) := fun {d γ} ⟨h1, h2⟩ =>
    ⟨Gamma0_mem.mpr (by
      change ((-(γ.1 1 0) : ℤ) : ZMod N) = 0; rw [Int.cast_neg, Gamma0_mem.mp h1, neg_zero]),
     h2⟩
  have hconj_d_comm : ∀ u : (ZMod N)ˣ,
      diamOp N u (conjS2 f) = conjS2 (diamOp N u f) := fun u => by
    let γ := Classical.choose (diam_choose u)
    have hγ := Classical.choose_spec (diam_choose u)
    ext z
    have h1 := congr_fun (diamOp_slash u hγ (by simp) (conjS2 f)) z
    have hcf : ((conjS2 f : S2 N) : ℍ → ℂ) = conjFun (f : ℍ → ℂ) := by
      ext w; exact hcoe f w
    rw [h1, hcf, congr_fun (hcsl γ (f : ℍ → ℂ)) z]
    change star (map (2 : ℤ) (mGL (conjSL γ))
      (f : ℍ → ℂ) (reflH z)) = _
    rw [← congr_fun (diamOp_slash u (hconj_diam hγ) (by simp) f) (reflH z), hcoe]
  refine ⟨⟨hc_ne0, ?_, ?_⟩, hc_a1⟩
  · intro d γ hγ
    obtain ⟨μ, hμ⟩ := hf.1.2.1 d (conjSL γ) (hconj_diam hγ)
    refine ⟨star μ, fun z => ?_⟩
    have hcf : ((conjS2 f : S2 N) : ℍ → ℂ) = conjFun (f : ℍ → ℂ) := by
      ext w; exact hcoe f w
    rw [hcf, congr_fun (hcsl γ (f : ℍ → ℂ)) z]
    change star (map (2 : ℤ) (mGL (conjSL γ))
      (f : ℍ → ℂ) (reflH z)) = _
    rw [hμ (reflH z), star_mul, mul_comm, ← hcoe f z, hcf]
  · intro n hn
    obtain ⟨μ, hμ⟩ := hf.1.2.2 n hn
    have hcoeff_f : ∀ m : ℕ, hCoeff N n f m = μ * qCoeff f m := fun m => by
      have hq := qCoeff_eq_of_hasSum (μ • f) (fun z => by
        have hs := heckeFun_hasSum hn f z
        rw [hμ z] at hs; exact hs) m
      rw [qCoeff_smul] at hq; exact hq.symm
    have hcoeff_c : ∀ m : ℕ,
        hCoeff N n (conjS2 f) m = star μ * qCoeff (conjS2 f) m := fun m => by
      have hl : hCoeff N n (conjS2 f) m = star (hCoeff N n f m) := by
        dsimp only [hCoeff]; rw [star_sum]
        refine sum_congr rfl fun a _ => ?_
        by_cases hc : Coprime a N
        · rw [dif_pos hc, dif_pos hc, hconj_d_comm, conjS2_qCoeff conjS2 hcoe,
            star_mul, mul_comm, star_def, map_natCast]
        · simp [hc]
      rw [hl, hcoeff_f m, star_mul, mul_comm, conjS2_qCoeff conjS2 hcoe]
    refine ⟨star μ, fun z => ?_⟩
    have h1 := heckeFun_hasSum hn (conjS2 f) z
    have h2 := ((qCoeff_hasSum (conjS2 f) z).mul_left (star μ)).congr_fun fun m => by
      rw [← mul_assoc, ← hcoeff_c m]
    exact h1.unique h2

private lemma eigenform_zero_bounds {N : ℕ} [NeZero N]
    [FiniteDimensional ℂ (S2 N)]
    (heq_fin : Nonempty (Fin (dimS2Gamma1 N) ≃ {f : S2 N // IsNormalizedEigenform N f})) :
    (∀ s : X1Point N, eigenformZeroCount N s ≤ dimS2Gamma1 N) ∧
    (∀ (rhoC : ℂ) (s1Rho : X1Point 1), star (rhoC ^ 2) ≠ rhoC ^ 2 →
      (∀ (f : S2 N) (z : ℍ), f z = 0 → HasDifferentialZero N f (Quot.mk (x1Rel N) (Sum.inl z))) →
      (∃ (d₀ : ℕ) (γ : SL2Z) (z : ℍ), Coprime d₀ N ∧ (d₀ : ZMod N) ^ 3 = 1 ∧ IsDM N (d₀ : ℤ) γ ∧
        γ • z = z ∧ ((γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)) ^ (-2 : ℤ) = rhoC ^ 2 ∧
        forgetfulMap N (Quot.mk (x1Rel N) (Sum.inl z)) = s1Rho) →
      ∀ (conjS2 : S2 N → S2 N), (∀ (f : S2 N) (z : ℍ), conjS2 f z = star (f (reflH z))) →
        (∀ (γ : SL2Z) (g : ℍ → ℂ), map (2 : ℤ) (mGL γ) (conjFun g) = conjFun
          (map (2 : ℤ) (mGL (conjSL γ)) g)) →
        (∀ {f : S2 N}, IsNormalizedEigenform N f → IsNormalizedEigenform N (conjS2 f)) →
      ∃ s : X1Point N, forgetfulMap N s = s1Rho ∧
        dimS2Gamma1 N ≤ 2 * eigenformZeroCount N s) := by
  classical
  obtain ⟨eFin⟩ := heq_fin
  let E : Type := {f : S2 N // IsNormalizedEigenform N f}
  let _ : Fintype E := Fintype.ofEquiv (Fin (dimS2Gamma1 N)) eFin
  have hcardE : Fintype.card E = dimS2Gamma1 N := by
    rw [← Fintype.card_of_bijective eFin.bijective, Fintype.card_fin]
  have hzero_eq : ∀ s : X1Point N, eigenformZeroCount N s =
        (Finset.univ.filter fun x : E => HasDifferentialZero N x.1 s).card := fun s => by
    dsimp only [eigenformZeroCount]
    let eS : {f : S2 N // IsNormalizedEigenform N f ∧ HasDifferentialZero N f s} ≃
        {x : E // x ∈ Finset.univ.filter fun x : E => HasDifferentialZero N x.1 s} :=
      { toFun := fun ⟨f, h1, h2⟩ => ⟨⟨f, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
        invFun := fun ⟨⟨f, h1⟩, hm⟩ => ⟨f, h1, (mem_filter.mp hm).2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Nat.card_congr eS, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ⟨fun s => ?_, ?_⟩
  · rw [hzero_eq s, ← hcardE]
    exact Finset.card_le_univ _
  · intro rhoC s1Rho hstar_ne hdiff0 hfib conjS2 hcoe hcsl hcnorm
    obtain ⟨d₀, γ, z, _, _, hγ, hfix, haut, hforg⟩ := hfib
    let s : X1Point N := Quot.mk (x1Rel N) (Sum.inl z)
    refine ⟨s, hforg, ?_⟩
    rw [hzero_eq s, ← hcardE]
    let Zset : Finset E := Finset.univ.filter fun x : E => HasDifferentialZero N x.1 s
    let NZset : Finset E := Finset.univ.filter fun x : E => ¬ HasDifferentialZero N x.1 s
    have hpart : Zset.card + NZset.card = Fintype.card E := by
      simpa only [Zset, NZset, Finset.card_univ] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E))
          (fun x : E => HasDifferentialZero N x.1 s))
    let ι : E → E := fun x => ⟨conjS2 x.1, hcnorm x.2⟩
    have hι_inj : Function.Injective ι := fun x₁ x₂ heq => by
      have hval : conjS2 x₁.1 = conjS2 x₂.1 := congr_arg Subtype.val heq
      apply Subtype.ext; ext w
      have hrr : reflH (reflH w) = w := by
        ext; change -star (-star (w : ℂ)) = (w : ℂ); simp
      have hw := congr_arg star (congr_fun (congr_arg DFunLike.coe hval) (reflH w))
      simpa only [hcoe, star_star, hrr] using hw
    have hmaps : ∀ x ∈ NZset, ι x ∈ Zset := fun x hx => by
      have hnz : ¬ HasDifferentialZero N x.1 s := (mem_filter.mp hx).2
      have hfx : x.1 z ≠ 0 := fun h0 => hnz (hdiff0 x.1 z h0)
      obtain ⟨μ, hμ⟩ := x.2.1.2.1 (d₀ : ℤ) γ hγ
      have hμ_eq : μ = rhoC ^ 2 := by
        have hz := hμ z
        rw [sl_app, hfix, haut, mul_comm (x.1 z)] at hz
        exact mul_right_cancel₀ hfx hz.symm
      have hγc : IsDM N (d₀ : ℤ) (conjSL γ) := ⟨Gamma0_mem.mpr (by
          change ((-(γ.1 1 0) : ℤ) : ZMod N) = 0
          rw [Int.cast_neg, Gamma0_mem.mp hγ.1, neg_zero]), hγ.2⟩
      have hc_eig : ∀ w : ℍ, map (2 : ℤ) (mGL γ)
            ((conjS2 x.1 : S2 N) : ℍ → ℂ) w =
          star μ * conjS2 x.1 w := fun w => by
        have hcf : ((conjS2 x.1 : S2 N) : ℍ → ℂ) =
            conjFun (x.1 : ℍ → ℂ) := by ext u; exact hcoe x.1 u
        have huniq_γ : map (2 : ℤ) (mGL (conjSL γ))
            (x.1 : ℍ → ℂ) =
            map (2 : ℤ) (mGL γ)
              (x.1 : ℍ → ℂ) := by
          have hmem1 : γ * (conjSL γ)⁻¹ ∈ Gamma1 N := by
            have hc1 : (γ.1 1 0 : ZMod N) = 0 := Gamma0_mem.mp hγ.1
            have hc2 : ((conjSL γ).1 1 0 : ZMod N) = 0 := Gamma0_mem.mp hγc.1
            have hd1 : (γ.1 0 0 : ZMod N) * (γ.1 1 1 : ZMod N) = 1 := by
              have h := congr_arg (Int.cast : ℤ → ZMod N) (sl_det_two γ)
              push_cast at h; rwa [hc1, mul_zero, sub_zero] at h
            have hd2 : ((conjSL γ).1 1 1 : ZMod N) = (γ.1 1 1 : ZMod N) := rfl
            have ha2 : ((conjSL γ).1 0 0 : ZMod N) = (γ.1 0 0 : ZMod N) := rfl
            rw [Gamma1_mem]
            have hinv : ((conjSL γ)⁻¹ : SL2Z).1 =
                Matrix.of ![![(conjSL γ).1 1 1, -(conjSL γ).1 0 1],
                  ![-(conjSL γ).1 1 0, (conjSL γ).1 0 0]] := by
              rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
            refine ⟨?_, ?_, ?_⟩
            · change ((γ.1 * ((conjSL γ)⁻¹ : SL2Z).1) 0 0 : ZMod N) = 1
              rw [hinv]; simp [mul_apply, sum_univ_two, hc2, hd2, hd1]
            · change ((γ.1 * ((conjSL γ)⁻¹ : SL2Z).1) 1 1 : ZMod N) = 1
              rw [hinv]; simp [mul_apply, sum_univ_two, hc1, ha2, mul_comm, hd1]
            · change ((γ.1 * ((conjSL γ)⁻¹ : SL2Z).1) 1 0 : ZMod N) = 0
              rw [hinv]; simp [mul_apply, sum_univ_two, hc1, hc2]
          have hfac : γ = (γ * (conjSL γ)⁻¹) * conjSL γ := by group
          have hx1 : map (2 : ℤ)
              (mGL (γ * (conjSL γ)⁻¹))
              (x.1 : ℍ → ℂ) = (x.1 : ℍ → ℂ) :=
            x.1.slash_action_eq' _ ⟨_, hmem1, rfl⟩
          conv_rhs => rw [hfac, map_mul, slash_mul, hx1]
        rw [hcf, congr_fun (hcsl γ _) w]
        change star (map (2 : ℤ) (mGL (conjSL γ))
          (x.1 : ℍ → ℂ) (reflH w)) = _
        rw [huniq_γ, hμ (reflH w), star_mul, mul_comm, ← hcoe x.1 w, hcf]
      have hcz0 : conjS2 x.1 z = 0 := by
        by_contra hne0
        have hz := hc_eig z
        rw [sl_app, hfix, haut, hμ_eq, mul_comm (conjS2 x.1 z)] at hz
        exact hstar_ne (mul_right_cancel₀ hne0 hz.symm)
      exact mem_filter.mpr ⟨mem_univ _, hdiff0 (conjS2 x.1) z hcz0⟩
    have hcard_le : NZset.card ≤ Zset.card :=
      Finset.card_le_card_of_injOn ι hmaps fun a _ b _ h => hι_inj h
    change Fintype.card E ≤ 2 * Zset.card; omega

private theorem disproof_main (s1Rho : X1Point 1)
    (hupper : ∀ (N : ℕ), Nat.Prime N → ∀ s : X1Point N, eigenformZeroCount N s ≤ dimS2Gamma1 N)
    (hlarge : ∀ M N₀ : ℕ, ∃ (N : ℕ) (s : X1Point N),
      N₀ ≤ N ∧ Nat.Prime N ∧ forgetfulMap N s = s1Rho ∧
      M ≤ dimS2Gamma1 N ∧ dimS2Gamma1 N ≤ 2 * eigenformZeroCount N s) :
    ¬ ((∀ s₁ : X1Point 1, ∃ L : ℝ, Filter.limsup
              (fun p : Σ N : ℕ, X1Point N => (eigenformZeroCount p.1 p.2 : EReal))
              (primeFiberFilter s₁) = (L : EReal)) ∨
       (∀ s₁ : X1Point 1, Filter.limsup
            (fun p : Σ N : ℕ, X1Point N =>
              (eigenformZeroCount p.1 p.2 : ℝ) / (dimS2Gamma1 p.1 : ℝ))
            (primeFiberFilter s₁) = 0)) := by
  have hfreq : ∀ M : ℕ, ∃ᶠ p : Σ N : ℕ, X1Point N in primeFiberFilter s1Rho,
      M ≤ dimS2Gamma1 p.1 ∧ dimS2Gamma1 p.1 ≤ 2 * eigenformZeroCount p.1 p.2 := fun M => by
    rw [frequently_iff]
    intro U hU
    rw [primeFiberFilter, Filter.mem_inf_principal, Filter.mem_comap] at hU
    obtain ⟨V, hV, hsub⟩ := hU
    obtain ⟨N₀, hN₀⟩ := mem_atTop_sets.mp hV
    obtain ⟨N, s, hge, hNp, hforg, hM, h2T⟩ := hlarge M N₀
    exact ⟨⟨N, s⟩, hsub (hN₀ N hge) ⟨hNp, hforg⟩, hM, h2T⟩
  have _hnb : (primeFiberFilter s1Rho).NeBot :=
    Filter.NeBot.mono (Filter.frequently_iff_neBot.mp (hfreq 0)) inf_le_left
  rintro (h1 | h2)
  · obtain ⟨L, hL⟩ := h1 s1Rho
    let K : ℕ := Nat.ceil L + 1
    have hLK : (L : EReal) < (K : EReal) := by
      exact_mod_cast (show L < (K : ℝ) by
        dsimp only [K]; push_cast; linarith [Nat.le_ceil L])
    have hfK : ∃ᶠ p : Σ N : ℕ, X1Point N in primeFiberFilter s1Rho,
        ((K : ℝ) : EReal) ≤ (eigenformZeroCount p.1 p.2 : EReal) :=
      (hfreq (2 * K)).mono fun p ⟨hM, h2T⟩ => by
        have hK : K ≤ eigenformZeroCount p.1 p.2 := by omega
        exact_mod_cast hK
    have hle : ((K : ℝ) : EReal) ≤ Filter.limsup
          (fun p : Σ N : ℕ, X1Point N => (eigenformZeroCount p.1 p.2 : EReal))
          (primeFiberFilter s1Rho) :=
      Filter.le_limsup_of_frequently_le hfK (Filter.isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    rw [hL] at hle; exact not_lt_of_ge hle hLK
  · have hlim0 := h2 s1Rho
    let rat : (Σ N : ℕ, X1Point N) → ℝ :=
      fun p => (eigenformZeroCount p.1 p.2 : ℝ) / (dimS2Gamma1 p.1 : ℝ)
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) (primeFiberFilter s1Rho) rat := by
      refine Filter.isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
      have hev : ∀ᶠ p : Σ N : ℕ, X1Point N in primeFiberFilter s1Rho,
          Nat.Prime p.1 ∧ forgetfulMap p.1 p.2 = s1Rho :=
        Filter.mem_inf_of_right (Filter.mem_principal_self _)
      exact hev.mono fun p ⟨hNp, _⟩ => by
        dsimp only [rat]
        rcases eq_or_ne (dimS2Gamma1 p.1) 0 with h0 | hne
        · simp [h0]
        · have hpos : (0 : ℝ) < (dimS2Gamma1 p.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
          rw [div_le_one hpos]
          exact_mod_cast hupper p.1 hNp p.2
    have hfr : ∃ᶠ p : Σ N : ℕ, X1Point N in primeFiberFilter s1Rho, (1 / 2 : ℝ) ≤ rat p :=
      (hfreq 1).mono fun p ⟨hM, h2T⟩ => by
        dsimp only [rat]
        have hpos : (0 : ℝ) < (dimS2Gamma1 p.1 : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ two_pos hpos]
        have hleR : (dimS2Gamma1 p.1 : ℝ) ≤ 2 * (eigenformZeroCount p.1 p.2 : ℝ) := by
          exact_mod_cast h2T
        linarith
    have hle : (1 / 2 : ℝ) ≤ Filter.limsup rat (primeFiberFilter s1Rho) :=
      Filter.le_limsup_of_frequently_le hfr hbdd
    rw [hlim0] at hle; linarith

private lemma equiv_fin_of_prime {N : ℕ} (hNp : Nat.Prime N) :
    Nonempty (Fin (dimS2Gamma1 N) ≃ {f : S2 N // IsNormalizedEigenform N f}) := by
  have _hN0 : NeZero N := ⟨hNp.ne_zero⟩
  have _hfd : FiniteDimensional ℂ (S2 N) := finDim_s2 N
  exact normEig_equiv hNp

end Mo220569

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220569.main) := by
  refine Mo220569.disproof_main Mo220569.s1Rho (fun N hNp s => ?_) (fun M N₀ => ?_)
  · have _hN0 : NeZero N := ⟨hNp.ne_zero⟩
    have _hfd : FiniteDimensional ℂ (OMA.S_mo_220569.S2Gamma1 N) := Mo220569.finDim_s2 N
    exact (Mo220569.eigenform_zero_bounds (Mo220569.equiv_fin_of_prime hNp)).1 s
  · obtain ⟨N, hN₀, hN5, hNp, hN3, hM⟩ := Mo220569.exists_large_dim M N₀
    have _hN0 : NeZero N := ⟨hNp.ne_zero⟩
    have _hfd : FiniteDimensional ℂ (OMA.S_mo_220569.S2Gamma1 N) := Mo220569.finDim_s2 N
    have hsn : star (Mo220569.rhoC ^ 2) ≠ Mo220569.rhoC ^ 2 := by
      rw [Mo220569.star_rhoC_sq_eq]; exact Mo220569.rhoC_sq_ne_rhoC.symm
    obtain ⟨s, hforg, h2T⟩ :=
      (Mo220569.eigenform_zero_bounds (Mo220569.equiv_fin_of_prime hNp)).2
        Mo220569.rhoC Mo220569.s1Rho hsn
        (Mo220569.hasDiffZero_of_eq0 hN5)
        (Mo220569.exists_rho_fiber hNp hN5 hN3)
        Mo220569.conjS2 (fun _ _ => rfl) Mo220569.conjFun_slash
        (fun hf => Mo220569.conjS2_normEig
          Mo220569.conjS2 (fun _ _ => rfl) Mo220569.conjFun_slash hf)
    exact ⟨N, s, hN₀, hNp, hforg, hM, h2T⟩
