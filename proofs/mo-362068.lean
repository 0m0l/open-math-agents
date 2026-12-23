import OMAStatements.S_mo_362068

open OMA.S_mo_362068
open scoped ENNReal
open ContinuousLinearMap

namespace OMA.P_mo_362068
universe u
variable {𝕜 : Type} [RCLike 𝕜]
variable {W V X Y : BanachSpace.{u} 𝕜}

lemma mkzero (S : W →L[𝕜] X) :
    (compacts W X).mkQL S = 0 ↔ IsCompactOperator S :=
  Submodule.Quotient.mk_eq_zero (compacts W X)

lemma ezero (S : W →L[𝕜] X) :
    essentialNorm S = 0 ↔ IsCompactOperator S := by
  unfold essentialNorm
  exact (norm_eq_zero (a := (compacts W X).mkQL S)).trans (mkzero S)

lemma enonneg (S : W →L[𝕜] X) : 0 ≤ essentialNorm S :=
  norm_nonneg ((compacts W X).mkQL S)

lemma epos (S : W →L[𝕜] X) (h : ¬ IsCompactOperator S) :
    0 < essentialNorm S :=
  lt_of_le_of_ne (enonneg S) (Ne.symm (mt (ezero S).mp h))

noncomputable def induced (T : X →L[𝕜] Y) (W : BanachSpace.{u} 𝕜) :
    OperatorQuotient W X →L[𝕜] OperatorQuotient W Y :=
  (compacts W X).liftQL ((compacts W Y).mkQL.comp (compL 𝕜 W X Y T))
    (fun S hS => (mkzero (T.comp S)).mpr (IsCompactOperator.clm_comp hS T))

lemma induced_apply (T : X →L[𝕜] Y) (S : W →L[𝕜] X) :
    induced T W ((compacts W X).mkQL S) = (compacts W Y).mkQL (T.comp S) := rfl

lemma inj_iff (T : X →L[𝕜] Y) :
    Function.Injective (induced T W) ↔ ReflectsCompactness T W := by
  constructor
  · intro h S hs
    apply (mkzero S).mp
    apply h
    rw [induced_apply, map_zero, (mkzero _).mpr hs]
  · intro h
    apply (LinearMap.ker_eq_bot.mp : _ → Function.Injective (induced T W).toLinearMap)
    rw [LinearMap.ker_eq_bot']
    intro q
    obtain ⟨S, rfl⟩ := (compacts W X).mkQ_surjective q
    change induced T W ((compacts W X).mkQL S) = 0 → _
    intro hs
    rw [induced_apply] at hs
    exact (mkzero S).mpr (h S ((mkzero _).mp hs))

lemma closed_iff (T : X →L[𝕜] Y) :
    IsClosed (Set.range (induced T W)) ↔ HasClosedCompactSum T W := by
  have eq : (compacts W Y).mkQL ⁻¹' Set.range (induced T W) =
      {R : W →L[𝕜] Y | ∃ (S : W →L[𝕜] X) (K : W →L[𝕜] Y), IsCompactOperator K ∧ R = T.comp S + K} := by
    ext R
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨S, rfl⟩ := (compacts W X).mkQ_surjective q
      change induced T W ((compacts W X).mkQL S) = (compacts W Y).mkQL R at hq
      rw [induced_apply] at hq
      refine ⟨S, R - T.comp S, ?_, by abel⟩
      apply (mkzero _).mp
      rw [map_sub, hq, sub_self]
    · rintro ⟨S, K, hK, rfl⟩
      exact ⟨(compacts W X).mkQL S, by rw [induced_apply, map_add, (mkzero K).mpr hK, add_zero]⟩
  unfold HasClosedCompactSum
  rw [← eq]
  exact (compacts W Y).isQuotientMap_mkQL.isCoinducing.isClosed_preimage.symm

set_option maxHeartbeats 1000000 in
lemma local_bound (T : X →L[𝕜] Y) :
    (ReflectsCompactness T W ∧ HasClosedCompactSum T W) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ S : W →L[𝕜] X, essentialNorm S ≤ C * essentialNorm (T.comp S) := by
  constructor
  · rintro ⟨hi, hc⟩
    have hcl : IsClosed (Set.range (induced T W)) := (closed_iff (W := W) T).mpr hc
    have hin : Function.Injective (induced T W) := (inj_iff (W := W) T).mpr hi
    obtain ⟨K, hK⟩ := ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range
      (𝕜 := 𝕜) (E := OperatorQuotient W X) (F := OperatorQuotient W Y) (induced T W) hin hcl
    refine ⟨(K : ℝ) + 1, by positivity, fun S => ?_⟩
    have h := hK.le_mul_dist ((compacts W X).mkQL S) 0
    rw [map_zero, induced_apply, dist_zero_right ((compacts W X).mkQL S),
      dist_zero_right ((compacts W Y).mkQL (T.comp S))] at h
    exact h.trans (by unfold essentialNorm; nlinarith [norm_nonneg ((compacts W Y).mkQL (T.comp S))])
  · rintro ⟨C, hC, hb⟩
    have hn (q : OperatorQuotient W X) : ‖q‖ ≤ C * ‖induced T W q‖ := by
      obtain ⟨S, rfl⟩ := (compacts W X).mkQ_surjective q
      change essentialNorm S ≤ C * ‖induced T W ((compacts W X).mkQL S)‖
      rw [induced_apply]
      exact hb S
    have ha : AntilipschitzWith ⟨C, hC.le⟩ (induced T W) := by
      apply AntilipschitzWith.of_le_mul_dist
      intro a b
      change dist a b ≤ C * dist (induced T W a) (induced T W b)
      simpa only [dist_eq_norm, ← map_sub] using hn (a - b)
    exact ⟨(inj_iff (W := W) T).mp ha.injective, (closed_iff (W := W) T).mp
      (ha.isClosed_range (ContinuousLinearMap.uniformContinuous (E₁ := OperatorQuotient W X) (E₂ := OperatorQuotient W Y) (induced T W)))⟩

lemma pre_bound (S : W →L[𝕜] X) (A : V →L[𝕜] W) (hA : ‖A‖ ≤ 1) :
    essentialNorm (S.comp A) ≤ essentialNorm S := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R, hR, hr⟩ := Submodule.Quotient.norm_mk_lt ((compacts W X).mkQL S) hε
  have hd : IsCompactOperator (S - R) := by
    apply (mkzero _).mp
    rw [map_sub]
    exact sub_eq_zero.mpr hR.symm
  have he : (compacts V X).mkQL (S.comp A) = (compacts V X).mkQL (R.comp A) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← sub_comp]
    exact (mkzero _).mpr (hd.comp_clm A)
  unfold essentialNorm
  rw [he]
  exact (Submodule.Quotient.norm_mk_le _ _).trans
    ((opNorm_comp_le R A).trans ((mul_le_of_le_one_right (norm_nonneg _) hA).trans hr.le))

lemma uniform_bound (T : X →L[𝕜] Y)
    (h : ∀ W, ReflectsCompactness T W ∧ HasClosedCompactSum T W) : PositiveBound T := by
  classical
  by_contra! hn
  unfold PositiveBound at hn
  push_neg at hn
  have bad (n : ℕ) : ∃ (W : BanachSpace.{u} 𝕜) (S : W →L[𝕜] X),
      ((n : ℝ) + 1) * essentialNorm (T.comp S) < essentialNorm S :=
    hn ((n : ℝ) + 1) (by positivity)
  choose B S hs using bad
  letI : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  let E := fun n => (B n).carrier
  let D : BanachSpace.{u} 𝕜 := { carrier := lp E ∞ }
  let p (n : ℕ) : D →L[𝕜] B n := lp.evalCLM 𝕜 E ∞ n
  let i (n : ℕ) : B n →L[𝕜] D := lp.singleContinuousLinearMap 𝕜 E ∞ n
  have hp n : ‖p n‖ ≤ 1 := (p n).opNorm_le_bound zero_le_one
    (fun x => by
      change ‖(x : lp E ∞) n‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x n)
  have hi n : ‖i n‖ ≤ 1 := (i n).opNorm_le_bound zero_le_one
    (fun x => by
      change ‖lp.single (E := E) ∞ n (x : E n)‖ ≤ 1 * ‖x‖
      rw [lp.norm_single (by simp : 0 < (∞ : ℝ≥0∞)), one_mul])
  have hpi n : (p n).comp (i n) = ContinuousLinearMap.id 𝕜 (B n) := by
    ext x
    change lp.single (E := E) ∞ n (x : E n) n = x
    exact lp.single_apply_self (E := E) ∞ n (x : E n)
  obtain ⟨C, hC, hb⟩ := (local_bound (W := D) T).mp (h D)
  obtain ⟨n, hn'⟩ := exists_nat_gt C
  have he : essentialNorm (S n) ≤ essentialNorm ((S n).comp (p n)) := by
    have hh := pre_bound ((S n).comp (p n)) (i n) (hi n)
    rw [comp_assoc, hpi, comp_id] at hh
    exact hh
  specialize hb ((S n).comp (p n))
  rw [← comp_assoc] at hb
  have hf := pre_bound (T.comp (S n)) (p n) (hp n)
  have hg := hs n
  have hnon : 0 ≤ essentialNorm (T.comp (S n)) := enonneg (T.comp (S n))
  nlinarith

lemma zeta_iff (T : X →L[𝕜] Y) : 0 < zeta T ↔ PositiveBound T := by
  constructor
  · intro h
    let d := min (zeta T) 1
    have hd : 0 < d := lt_min h (by simp)
    have ht : d ≠ ∞ := ne_of_lt ((min_le_right _ _).trans_lt (by simp))
    have hδ := ENNReal.toReal_pos hd.ne' ht
    refine ⟨1 / d.toReal, by positivity, fun W S => ?_⟩
    by_cases hs : IsCompactOperator S
    · rw [(ezero S).mpr hs]
      exact mul_nonneg (by positivity) (enonneg (T.comp S))
    have hS := epos S hs
    have hz : d ≤ ENNReal.ofReal (essentialNorm (T.comp S) / essentialNorm S) :=
      (min_le_left _ _).trans (sInf_le ⟨W, S, hs, rfl⟩)
    rw [← ENNReal.ofReal_toReal ht] at hz
    have hh := (ENNReal.ofReal_le_ofReal_iff (div_nonneg (enonneg (T.comp S)) hS.le)).mp hz
    have hh' := (le_div_iff₀ hS).mp hh
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]
    linarith
  · rintro ⟨C, hC, hb⟩
    refine (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hC)).trans_le (le_sInf ?_)
    rintro r ⟨W, S, hs, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    have hS := epos S hs
    rw [le_div_iff₀ hS, div_mul_eq_mul_div, div_le_iff₀ hC]
    linarith [hb W S]

end OMA.P_mo_362068

open OMA.P_mo_362068

theorem OMA.solution : type_of% @OMA.S_mo_362068.main := by
  intro 𝕜 _ X Y T
  rw [zeta_iff]
  constructor
  · rintro ⟨C, hC, hb⟩ W
    exact (local_bound T).mpr ⟨C, hC, hb W⟩
  · exact uniform_bound T
