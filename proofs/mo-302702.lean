import OMAStatements.S_mo_302702
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_302702
open Set Filter Topology unitInterval

namespace OMA.P_mo_302702

abbrev C₁ := AddCircle (1 : ℝ)
abbrev S := ↥dyadicSolenoid

lemma step (x : S) (n : ℕ) : x.val (n + 1) + x.val (n + 1) = x.val n :=
  x.property n

noncomputable def line (r : ℝ) : S :=
  ⟨fun n => ((r / 2 ^ n : ℝ) : C₁), fun n => by
    change ((r / 2 ^ (n + 1) : ℝ) : C₁) + ((r / 2 ^ (n + 1) : ℝ) : C₁) = _
    rw [← AddCircle.coe_add]
    congr 1
    rw [pow_succ, div_mul_eq_div_div_swap, ← add_div]
    congr 1
    ring⟩

lemma lineContinuous : Continuous line := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => (AddCircle.continuous_mk' (1 : ℝ)).comp
    (continuous_id.div_const (2 ^ n))

lemma matchBelow (x y : S) (n k : ℕ) (h : x.val (n + k) = y.val (n + k)) :
    x.val n = y.val n := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    rw [← step x (n + k), ← step y (n + k), Nat.add_assoc, h]

lemma lineDense : DenseRange line := by
  intro x
  classical
  have lift : ∀ n, ∃ r : ℝ, (r : C₁) = x.val n :=
    fun n => QuotientAddGroup.mk_surjective (x.val n)
  choose r hr using lift
  let u : ℕ → S := fun n => line (r n * 2 ^ n)
  apply mem_closure_of_tendsto (f := u) (b := atTop)
  · apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    symm
    apply matchBelow _ _ n k
    change (((r (n + k) * 2 ^ (n + k)) / 2 ^ (n + k) : ℝ) : C₁) = x.val (n + k)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num)), hr]
  · exact Eventually.of_forall fun n => mem_range_self _

lemma solClosed : IsClosed (dyadicSolenoid : Set (ℕ → C₁)) := by
  rw [show (dyadicSolenoid : Set (ℕ → C₁)) =
      ⋂ n : ℕ, {x : ℕ → C₁ | x (n + 1) + x (n + 1) = x n} by ext; simp [dyadicSolenoid]]
  exact isClosed_iInter fun n => isClosed_eq
    ((continuous_apply (n + 1)).add (continuous_apply (n + 1))) (continuous_apply n)

noncomputable def bad : S :=
  ⟨fun n => ((if n % 2 = 0 then 1 / 3 else 2 / 3 : ℝ) : C₁), fun n => by
    change (((if (n + 1) % 2 = 0 then 1 / 3 else 2 / 3 : ℝ) : C₁) +
      ((if (n + 1) % 2 = 0 then 1 / 3 else 2 / 3 : ℝ) : C₁)) =
      ((if n % 2 = 0 then 1 / 3 else 2 / 3 : ℝ) : C₁)
    by_cases h : n % 2 = 0
    · have h' : (n + 1) % 2 ≠ 0 := by omega
      simp only [if_pos h, if_neg h', ← AddCircle.coe_add]
      rw [show (2 / 3 + 2 / 3 : ℝ) = 1 / 3 + 1 by norm_num, AddCircle.coe_add_period]
    · have h' : (n + 1) % 2 = 0 := by omega
      simp only [if_neg h, if_pos h', ← AddCircle.coe_add]
      congr 1
      norm_num⟩

lemma badNotJoined : ¬ Joined (0 : S) bad := by
  rintro ⟨γ⟩
  let f (n : ℕ) : C(I, C₁) :=
    ⟨fun t => (γ t).val n, (continuous_apply n).comp (continuous_subtype_val.comp γ.continuous)⟩
  have h0 (n : ℕ) : f n 0 = 0 := by change (γ 0).val n = 0; rw [γ.source]; rfl
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have start : f 0 0 = ((0 : ℝ) : C₁) := by rw [h0, AddCircle.coe_zero]
  let g := cov.liftPath (f 0) 0 start
  have g0 : g 0 = 0 := cov.liftPath_zero (f 0) 0 start
  have eq (n : ℕ) : (f n : I → C₁) = fun t => (line (g t)).val n := by
    induction n with
    | zero =>
      funext t
      simpa [line, Function.comp_def] using (congr_fun (cov.liftPath_lifts (f 0) 0 start) t).symm
    | succ n ih =>
      refine (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap.eq_of_comp_eq
        (f (n + 1)).continuous
        ((continuous_apply (n + 1)).comp (continuous_subtype_val.comp (lineContinuous.comp g.continuous)))
        ?_ 0 ?_
      · funext t
        change 2 • (γ t).val (n + 1) = 2 • (line (g t)).val (n + 1)
        rw [two_nsmul, step, two_nsmul, step]
        exact congr_fun ih t
      · rw [h0, g0]
        simp [line, AddCircle.coe_zero]
  have even (n : ℕ) : (line (g 1)).val (2 * n) = ((1 / 3 : ℝ) : C₁) := by
    rw [← congr_fun (eq (2 * n)) 1]
    change (γ 1).val (2 * n) = _
    rw [γ.target]
    simp [bad, Nat.mul_mod_right]
  have lim : Tendsto (fun n : ℕ => g 1 / (2 : ℝ) ^ (2 * n)) atTop (𝓝 0) := by
    simpa [pow_mul, div_eq_mul_inv, ← inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (𝕜 := ℝ)
        (r := (2⁻¹) ^ 2) (by norm_num) (by norm_num)).const_mul (g 1)
  have lim' := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp lim
  have hz : ((1 / 3 : ℝ) : C₁) = 0 := by
    apply tendsto_nhds_unique (l := atTop) (f := fun n : ℕ => (line (g 1)).val (2 * n))
    · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (even n).symm)
    · simpa [line, Function.comp_def, AddCircle.coe_zero] using lim'
  have hn : (1 / 3 : ℝ) ≠ 0 := by norm_num
  apply hn
  exact (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
    (a := 1 / 3) (by constructor <;> norm_num)).mp hz

end OMA.P_mo_302702

open OMA.P_mo_302702

theorem OMA.solution : type_of% @OMA.S_mo_302702.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro G _ _ _
    refine ⟨⟨?_⟩, ?_⟩
    · intro a ha g
      change Joined (1 : G) a at ha
      change Joined (1 : G) (g * a * g⁻¹)
      simpa using ha.map ((continuous_const.mul continuous_id).mul continuous_const :
        Continuous fun x : G => g * x * g⁻¹)
    · intro X _ _ _
      have H : ∀ g h : G, Joined g h →
          ContinuousMap.Homotopic (leftActionMap (X := X) g) (leftActionMap h) := by
        rintro g h ⟨γ⟩
        exact ⟨{ toFun := fun tx => γ tx.1 • tx.2
                 continuous_toFun := (γ.continuous.comp continuous_fst).smul continuous_snd
                 map_zero_left := fun x => by simp [leftActionMap, γ.source]
                 map_one_left := fun x => by simp [leftActionMap, γ.target] }⟩
      refine ⟨H, fun M ρ hρ => ⟨?_, ?_⟩⟩
      · intro g h hg
        change Joined (1 : G) (g⁻¹ * h) at hg
        apply hρ _ _ (H g h ?_)
        simpa using hg.map (continuous_const.mul continuous_id :
          Continuous fun x : G => g * x)
      · intro hpc g
        have e : leftActionMap (X := X) (1 : G) = ContinuousMap.id X := by
          ext x
          exact one_smul G x
        rw [← e]
        exact hρ _ _ (H g 1 (PathConnectedSpace.joined g 1))
  · have hc := (isConnected_range lineContinuous).closure
    rw [lineDense.closure_eq] at hc
    refine ⟨solClosed.isClosedEmbedding_subtypeVal.compactSpace, inferInstance,
      connectedSpace_iff_univ.mpr hc, fun h => badNotJoined (h.joined 0 bad), bad, badNotJoined, ?_, ?_⟩
    · rintro ⟨H⟩
      apply badNotJoined
      refine ⟨{ toFun := fun t => H.symm (t, 0)
                continuous_toFun := H.symm.continuous.comp (continuous_id.prodMk continuous_const)
                source' := H.symm.apply_zero 0
                target' := by simpa using H.symm.apply_one 0 }⟩
    · refine ⟨fun x => if Joined (0 : S) x then 0 else 1, ?_, ?_⟩
      · intro x y h
        have h' : Joined (0 : S) x ↔ Joined 0 y :=
          ⟨fun hx => hx.trans h, fun hy => hy.trans h.symm⟩
        simp only [h']
      · simp [badNotJoined, Joined.refl]
