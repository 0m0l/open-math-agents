import OMAStatements.S_mo_302702
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_302702
open Set Filter Topology unitInterval

namespace OMA.P_mo_302702

abbrev C₁ := AddCircle (1 : ℝ)
abbrev S := ↥dyadicSolenoid

noncomputable def line (r : ℝ) : S :=
  ⟨fun n => ((r / 2 ^ n : ℝ) : C₁), fun n =>
    (AddCircle.coe_add ..).symm.trans (congrArg _ (by rw [pow_succ]; ring))⟩

lemma lineContinuous : Continuous line :=
  Continuous.subtype_mk (continuous_pi fun n => (AddCircle.continuous_mk' _).comp
    (continuous_id.div_const _)) _

lemma lineDense : DenseRange line := by
  intro x
  choose r hr using fun n => QuotientAddGroup.mk_surjective (x.val n)
  refine mem_closure_of_tendsto (f := fun n => line (r n * 2 ^ n)) (b := atTop)
    (tendsto_subtype_rng.2 <| tendsto_pi_nhds.2 fun n =>
      tendsto_atTop_of_eventually_const (i₀ := n) fun m hm => ?_)
    (.of_forall fun _ => mem_range_self _)
  refine Nat.decreasingInduction (motive := fun k _ => (line (r m * 2 ^ m)).val k = x.val k)
    (fun k _ h => ?_) ?_ hm
  · rw [← (line _).2 k, ← x.2 k, h]
  · simpa [line] using hr m

noncomputable abbrev c : C₁ := ((1 / 3 : ℝ) : C₁)

noncomputable def bad : S :=
  ⟨fun n => (-1 : ℤ) ^ n • c, fun n => by
    have h : c + c = -c := by
      rw [← AddCircle.coe_add, ← AddCircle.coe_neg, ← AddCircle.coe_add_period 1 (-(1 / 3))]
      norm_num
    show _ + _ = (-1 : ℤ) ^ n • c
    rw [← smul_add, h, pow_succ, mul_smul]
    simp⟩

lemma badNotJoined : ¬ Joined (0 : S) bad := by
  rintro ⟨γ⟩
  let f (n : ℕ) : C(I, C₁) := ⟨_, ((continuous_apply n).comp continuous_subtype_val).comp γ.continuous⟩
  have h0 (n : ℕ) : f n 0 = 0 := by simp [f]
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have start : f 0 0 = ((0 : ℝ) : C₁) := h0 0
  let g := cov.liftPath (f 0) 0 start
  have g0 : g 0 = 0 := cov.liftPath_zero ..
  have eq (n : ℕ) : (f n : I → C₁) = fun t => (line (g t)).val n := by
    induction n with
    | zero =>
      funext t
      simpa [line] using (congr_fun (cov.liftPath_lifts (f 0) 0 start) t).symm
    | succ n ih =>
      refine (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap.eq_of_comp_eq
        (f (n + 1)).continuous
        ((continuous_apply (n + 1)).comp (continuous_subtype_val.comp (lineContinuous.comp g.continuous)))
        (funext fun t => ?_) 0 (by simp [h0, g0, line])
      simp only [Function.comp_apply, two_nsmul]
      rw [(line _).2 n]
      exact ((γ t).2 n).trans (congr_fun ih t)
  have lim := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).const_div_atTop (g 1))
  have hz : c = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) lim
    have := congr_fun (eq (2 * n)) 1
    norm_num [f, line, bad, pow_mul] at this
    exact this
  have := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
    (a := 1 / 3) (by norm_num)).mp hz
  norm_num at this

end OMA.P_mo_302702

open OMA.P_mo_302702

theorem OMA.solution : type_of% @OMA.S_mo_302702.main := by
  classical
  refine ⟨fun G _ _ _ => ⟨⟨fun a ha g => ?_⟩, fun X _ _ _ => ?_⟩, ?_⟩
  · exact (by simpa using Joined.map ha (show Continuous fun x : G => g * x * g⁻¹ by fun_prop) :
      Joined 1 (g * a * g⁻¹))
  · have H (g h : G) : Joined g h →
        ContinuousMap.Homotopic (leftActionMap (X := X) g) (leftActionMap h) := by
      rintro ⟨γ⟩
      exact ⟨⟨⟨fun tx => γ tx.1 • tx.2, by fun_prop⟩, by simp [leftActionMap], by simp [leftActionMap]⟩⟩
    refine ⟨H, fun M ρ hρ => ⟨fun g h hg => ?_, fun _ g => ?_⟩⟩
    · exact hρ _ _ (H g h (by simpa using Joined.map hg (continuous_const_mul g)))
    · rw [show ContinuousMap.id X = leftActionMap (1 : G) by ext; simp [leftActionMap]]
      exact hρ _ _ (H g 1 (PathConnectedSpace.joined g 1))
  · have hc := (isConnected_range lineContinuous).closure
    rw [lineDense.closure_eq] at hc
    have closed : IsClosed (dyadicSolenoid : Set (ℕ → C₁)) := by
      change IsClosed {x : ℕ → C₁ | ∀ n, x (n + 1) + x (n + 1) = x n}
      simp only [setOf_forall]
      exact isClosed_iInter fun n => isClosed_eq (by fun_prop) (by fun_prop)
    refine ⟨closed.isClosedEmbedding_subtypeVal.compactSpace, inferInstance,
      connectedSpace_iff_univ.2 hc, fun h => badNotJoined (h.joined 0 bad), bad, badNotJoined,
      fun ⟨H⟩ => badNotJoined ⟨(H.symm.evalAt 0).cast rfl (add_zero _).symm⟩,
      fun x => if Joined (0 : S) x then 0 else 1, fun x y h => ?_, by simp [badNotJoined, Joined.refl]⟩
    simp only [show Joined 0 x ↔ Joined 0 y from ⟨(·.trans h), (·.trans h.symm)⟩]
