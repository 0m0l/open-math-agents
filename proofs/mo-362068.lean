import OMAStatements.S_mo_362068

open Function Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace OMA.P_mo_362068

open OMA.S_mo_362068

universe u
variable {𝕜 : Type} [RCLike 𝕜]

private theorem essential_eq_infDist {W X : BanachSpace.{u} 𝕜} (S : W →L[𝕜] X) :
    essentialNorm S = Metric.infDist S {K | IsCompactOperator K} :=
  QuotientAddGroup.norm_mk S

private theorem essential_nonneg {W X : BanachSpace.{u} 𝕜} (S : W →L[𝕜] X) :
    0 ≤ essentialNorm S := by
  rw [essential_eq_infDist]
  exact Metric.infDist_nonneg

private theorem essential_eq_zero {W X : BanachSpace.{u} 𝕜} (S : W →L[𝕜] X) :
    essentialNorm S = 0 ↔ IsCompactOperator S := by
  rw [essential_eq_infDist]
  have hc : IsClosed {K : W →L[𝕜] X | IsCompactOperator K} :=
    isClosed_setOfPred_isCompactOperator
  rw [← Metric.mem_closure_iff_infDist_zero ⟨0, isCompactOperator_zero⟩, hc.closure_eq]
  rfl

private def composeModCompact {X Y : BanachSpace.{u} 𝕜} (T : X →L[𝕜] Y)
    (W : BanachSpace.{u} 𝕜) : OperatorQuotient W X →L[𝕜] OperatorQuotient W Y :=
  (compacts W X).liftQL ((compacts W Y).mkQL.comp (ContinuousLinearMap.compL 𝕜 W X Y T))
    (by
      intro S hS
      change (compacts W Y).mkQL (T.comp S) = 0
      rw [Submodule.mkQL_apply]
      exact (Submodule.Quotient.mk_eq_zero _).2 (IsCompactOperator.clm_comp hS T))

@[simp]
private theorem composeModCompact_mk {X Y W : BanachSpace.{u} 𝕜}
    (T : X →L[𝕜] Y) (S : W →L[𝕜] X) :
    composeModCompact T W ((compacts W X).mkQL S) = (compacts W Y).mkQL (T.comp S) := by
  simp [composeModCompact, Submodule.mkQL_apply, ContinuousLinearMap.compL_apply]

private theorem compactSum_iff_closedRange {X Y : BanachSpace.{u} 𝕜}
    (T : X →L[𝕜] Y) (W : BanachSpace.{u} 𝕜) :
    HasClosedCompactSum T W ↔ IsClosed (range (composeModCompact T W)) := by
  have hset :
      {R : W →L[𝕜] Y | ∃ (S : W →L[𝕜] X) (K : W →L[𝕜] Y),
        IsCompactOperator K ∧ R = T.comp S + K} =
        (compacts W Y).mkQL ⁻¹' (range (composeModCompact T W)) := by
    ext R
    constructor
    · rintro ⟨S, K, hK, rfl⟩
      refine ⟨(compacts W X).mkQL S, ?_⟩
      simp only [composeModCompact_mk, map_add]
      have : (compacts W Y).mkQL K = 0 := by
        rw [Submodule.mkQL_apply]
        exact (Submodule.Quotient.mk_eq_zero _).2 hK
      rw [this, add_zero]
    · rintro ⟨s, hs⟩
      obtain ⟨S, rfl⟩ := (compacts W X).mkQ_surjective s
      change composeModCompact T W ((compacts W X).mkQL S) = (compacts W Y).mkQL R at hs
      rw [composeModCompact_mk] at hs
      refine ⟨S, R - T.comp S, ?_, (add_sub_cancel _ _).symm⟩
      change R - T.comp S ∈ compacts W Y
      apply (Submodule.Quotient.mk_eq_zero _).1
      change (compacts W Y).mkQL (R - T.comp S) = 0
      rw [map_sub, hs, sub_self]
  rw [HasClosedCompactSum, hset]
  exact (compacts W Y).isQuotientMap_mkQL.isCoinducing.isClosed_preimage

private theorem reflects_iff_injective {X Y : BanachSpace.{u} 𝕜}
    (T : X →L[𝕜] Y) (W : BanachSpace.{u} 𝕜) :
    ReflectsCompactness T W ↔ Injective (composeModCompact T W) := by
  constructor
  · intro h
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨S, rfl⟩ := (compacts W X).mkQ_surjective x
    change composeModCompact T W ((compacts W X).mkQL S) = 0 at hx
    rw [composeModCompact_mk] at hx
    apply (Submodule.Quotient.mk_eq_zero _).2
    apply h S
    exact (Submodule.Quotient.mk_eq_zero _).1 hx
  · intro h S hS
    have hz : composeModCompact T W ((compacts W X).mkQL S) = 0 := by
      rw [composeModCompact_mk, Submodule.mkQL_apply]
      exact (Submodule.Quotient.mk_eq_zero _).2 hS
    have : (compacts W X).mkQL S = 0 := h (hz.trans (map_zero _).symm)
    exact (Submodule.Quotient.mk_eq_zero _).1 this

private theorem norm_bound_iff {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (f : E →L[𝕜] F) :
    (∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖f x‖) ↔
      Injective f ∧ IsClosed (range f) := by
  constructor
  · rintro ⟨C, hC, h⟩
    have hf : AntilipschitzWith (Real.toNNReal C) f := by
      apply AntilipschitzWith.of_le_mul_dist
      intro x y
      simpa only [Real.coe_toNNReal _ hC.le, dist_eq_norm, map_sub] using h (x - y)
    exact ⟨hf.injective, hf.isClosed_range f.uniformContinuous⟩
  · rintro ⟨hinj, hclosed⟩
    obtain ⟨K, hK⟩ := f.antilipschitz_of_injective_of_isClosed_range hinj hclosed
    refine ⟨(K : ℝ) + 1, by positivity, fun x => ?_⟩
    have hx : ‖x‖ ≤ (K : ℝ) * ‖f x‖ := by simpa using hK.le_mul_dist x 0
    exact hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

set_option maxHeartbeats 1700000 in
private theorem fixed_domain {X Y : BanachSpace.{u} 𝕜}
    (T : X →L[𝕜] Y) (W : BanachSpace.{u} 𝕜) :
    (∃ C : ℝ, 0 < C ∧ ∀ S : W →L[𝕜] X,
      essentialNorm S ≤ C * essentialNorm (T.comp S)) ↔
      ReflectsCompactness T W ∧ HasClosedCompactSum T W := by
  rw [compactSum_iff_closedRange, reflects_iff_injective]
  have hnorm := norm_bound_iff (𝕜 := 𝕜) (E := OperatorQuotient W X)
    (F := OperatorQuotient W Y) (composeModCompact T W)
  refine Iff.trans ?_ hnorm
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun x => ?_⟩
    obtain ⟨S, rfl⟩ := (compacts W X).mkQ_surjective x
    simpa only [← Submodule.mkQL_apply, composeModCompact_mk, essentialNorm] using h S
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun S => ?_⟩
    simpa only [composeModCompact_mk, essentialNorm] using h ((compacts W X).mkQL S)

private theorem essential_precomp_le {V W X : BanachSpace.{u} 𝕜}
    (S : W →L[𝕜] X) (P : V →L[𝕜] W) (hP : ‖P‖ ≤ 1) :
    essentialNorm (S.comp P) ≤ essentialNorm S := by
  rw [essential_eq_infDist S]
  apply (Metric.le_infDist ⟨0, isCompactOperator_zero⟩).2
  intro K hK
  calc
    essentialNorm (S.comp P) ≤ dist (S.comp P) (K.comp P) := by
      rw [essential_eq_infDist]
      exact Metric.infDist_le_dist_of_mem (IsCompactOperator.comp_clm hK P)
    _ = ‖(S - K).comp P‖ := by rw [dist_eq_norm, ContinuousLinearMap.sub_comp]
    _ ≤ ‖S - K‖ * ‖P‖ := (S - K).opNorm_comp_le P
    _ ≤ dist S K := by
      rw [dist_eq_norm]
      exact mul_le_of_le_one_right (norm_nonneg _) hP

private theorem essential_precomp_eq {V W X : BanachSpace.{u} 𝕜}
    (S : W →L[𝕜] X) (P : V →L[𝕜] W) (J : W →L[𝕜] V)
    (hP : ‖P‖ ≤ 1) (hJ : ‖J‖ ≤ 1) (hPJ : P.comp J = ContinuousLinearMap.id 𝕜 W) :
    essentialNorm (S.comp P) = essentialNorm S := by
  apply le_antisymm (essential_precomp_le S P hP)
  have := essential_precomp_le (S.comp P) J hJ
  simpa only [ContinuousLinearMap.comp_assoc, hPJ, ContinuousLinearMap.comp_id] using this

set_option maxHeartbeats 1700000 in
private theorem uniformize {X Y : BanachSpace.{u} 𝕜} (T : X →L[𝕜] Y)
    (h : ∀ W : BanachSpace.{u} 𝕜, ReflectsCompactness T W ∧ HasClosedCompactSum T W) :
    PositiveBound T := by
  classical
  by_contra hn
  unfold PositiveBound at hn
  push Not at hn
  have failures (n : ℕ) : ∃ (W : BanachSpace.{u} 𝕜) (S : W →L[𝕜] X),
      ((n : ℝ) + 1) * essentialNorm (T.comp S) < essentialNorm S :=
    hn ((n : ℝ) + 1) (by positivity)
  choose W S hS using failures
  let E (n : ℕ) : Type u := W n
  let (n : ℕ) : NormedAddCommGroup (E n) := (W n).norm
  let (n : ℕ) : NormedSpace 𝕜 (E n) := (W n).space
  let (n : ℕ) : CompleteSpace (E n) := (W n).complete
  let : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
  let V : BanachSpace.{u} 𝕜 := ⟨lp E ⊤⟩
  obtain ⟨C, hC, hbound⟩ := (fixed_domain T V).2 (h V)
  obtain ⟨n, hnC⟩ := exists_nat_ge C
  let P : V →L[𝕜] W n := lp.evalCLM 𝕜 E ⊤ n
  let J : W n →L[𝕜] V := lp.singleContinuousLinearMap 𝕜 E ⊤ n
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun x => by
    simp only [one_mul]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x n
  have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun x => by
    change ‖lp.single (E := E) ⊤ n x‖ ≤ 1 * ‖x‖
    rw [lp.norm_single ENNReal.zero_lt_top, one_mul]
  have hPJ : P.comp J = ContinuousLinearMap.id 𝕜 (W n) := by
    ext x
    change (lp.single (E := E) ⊤ n x) n = x
    simp
  have hb := hbound ((S n).comp P)
  rw [essential_precomp_eq (S n) P J hP hJ hPJ,
    ← ContinuousLinearMap.comp_assoc, essential_precomp_eq (T.comp (S n)) P J hP hJ hPJ] at hb
  have hmono : C * essentialNorm (T.comp (S n)) ≤
      ((n : ℝ) + 1) * essentialNorm (T.comp (S n)) :=
    mul_le_mul_of_nonneg_right (by linarith) (essential_nonneg _)
  exact (hS n).not_ge (hb.trans hmono)

private theorem zeta_pos_iff_bound {X Y : BanachSpace.{u} 𝕜} (T : X →L[𝕜] Y) :
    0 < zeta T ↔ PositiveBound T := by
  have denominator {W : BanachSpace.{u} 𝕜} {S : W →L[𝕜] X} (hc : ¬ IsCompactOperator S) :
      0 < essentialNorm S :=
    lt_of_le_of_ne (essential_nonneg S) (fun he => hc ((essential_eq_zero S).1 he.symm))
  constructor
  · intro hp
    obtain ⟨d, hd, hdζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
    have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
    refine ⟨(d : ℝ)⁻¹, inv_pos.mpr hdreal, fun W S => ?_⟩
    by_cases hc : IsCompactOperator S
    · rw [(essential_eq_zero S).2 hc]
      exact mul_nonneg (inv_nonneg.mpr hdreal.le) (essential_nonneg _)
    have hmember : ENNReal.ofReal (essentialNorm (T.comp S) / essentialNorm S) ∈
        {r | ∃ (W : BanachSpace.{u} 𝕜) (S : W →L[𝕜] X),
          ¬ IsCompactOperator S ∧ r = ENNReal.ofReal (essentialNorm (T.comp S) / essentialNorm S)} :=
      ⟨W, S, hc, rfl⟩
    have hr : ENNReal.ofReal (d : ℝ) ≤
        ENNReal.ofReal (essentialNorm (T.comp S) / essentialNorm S) := by
      rw [ENNReal.ofReal_coe_nnreal]
      exact hdζ.le.trans (sInf_le hmember)
    have hr' := (ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (essential_nonneg _) (essential_nonneg S))).1 hr
    rw [← div_eq_inv_mul, le_div_iff₀ hdreal, mul_comm]
    exact (le_div_iff₀ (denominator hc)).1 hr'
  · rintro ⟨C, hC, h⟩
    have hle : ENNReal.ofReal C⁻¹ ≤ zeta T := by
      apply le_sInf
      rintro _ ⟨W, S, hc, rfl⟩
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ (denominator hc), ← div_eq_inv_mul, div_le_iff₀ hC, mul_comm]
      exact h W S
    exact (ENNReal.ofReal_pos.2 (inv_pos.mpr hC)).trans_le hle

end OMA.P_mo_362068

theorem OMA.solution : type_of% @OMA.S_mo_362068.main := by
  intro 𝕜 _ X Y T
  rw [OMA.P_mo_362068.zeta_pos_iff_bound]
  refine ⟨?_, OMA.P_mo_362068.uniformize T⟩
  rintro ⟨C, hC, h⟩ W
  exact (OMA.P_mo_362068.fixed_domain T W).1 ⟨C, hC, h W⟩
