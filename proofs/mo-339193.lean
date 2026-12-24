import OMAStatements.S_mo_339193
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory Metric Set
open scoped Topology

private theorem anchored {E H Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : E →L[ℝ] H) (J : E →L[ℝ] Y) (hc : IsCompactOperator J)
    (graph : ∀ x, ‖x‖ ≤ ‖G x‖ + ‖J x‖)
    (ker : ∀ x, G x = 0 → x = 0) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖G x‖ := by
  by_contra! h
  have bad (n : ℕ) : ∃ z, ‖z‖ = 1 ∧ ‖G z‖ < 1 / ((n : ℝ)+1) := by
    obtain ⟨x,hx⟩ := h (n+1) (by positivity)
    have hpos : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
    refine ⟨‖x‖⁻¹ • x,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hpos.ne']
    · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_lt_iff₀ hpos,mul_one_div,lt_div_iff₀ (by positivity),mul_comm]
      exact hx
  choose z hz hz' using bad
  have hg : Tendsto (fun n => G (z n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (hz' i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K, hK, incl⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨y,_,φ,hφ,lim⟩ := hK.tendsto_subseq (x := fun n => J (z n))
    fun n => incl ⟨z n, by simp [hz], rfl⟩
  have cau : CauchySeq (z ∘ φ) := by
    have a := cauchySeq_iff_tendsto_dist_atTop_0.mp (hg.comp hφ.tendsto_atTop).cauchySeq
    have b := cauchySeq_iff_tendsto_dist_atTop_0.mp lim.cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    apply squeeze_zero (fun _ => dist_nonneg) _ (show Tendsto
        (fun n : ℕ × ℕ => dist (G (z (φ n.1))) (G (z (φ n.2))) +
          dist (J (z (φ n.1))) (J (z (φ n.2)))) atTop (𝓝 0) by
      simpa only [add_zero,Function.comp_def] using a.add b)
    intro n
    simp only [Function.comp_apply,dist_eq_norm,← map_sub]
    exact graph _
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete cau
  have hv0 := ker v (tendsto_nhds_unique ((G.continuous.tendsto v).comp hv)
    (hg.comp hφ.tendsto_atTop))
  have eq : ‖v‖ = 1 := tendsto_nhds_unique hv.norm (by simp [hz])
  simp [hv0] at eq

private theorem diagonal {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : ℕ → Set Ω) (hD : ∀ j, MeasurableSet (D j)) (cov : (⋃ j, D j) = univ)
    (u : ℕ → Ω → ℝ)
    (extract : ∀ j (a : ℕ → ℕ), StrictMono a →
      ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ᵐ x ∂μ.restrict (D j),
        ∃ w, Tendsto (fun i => u (a (b i)) x) atTop (𝓝 w)) :
    ∃ (φ : ℕ → ℕ) (w : Ω → ℝ), StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun i => u (φ i) x) atTop (𝓝 (w x)) := by
  let S := {a : ℕ → ℕ // StrictMono a}
  have step (j : ℕ) (a : S) := extract j a.val a.property
  choose b mb conv using step
  let F : ℕ → S := Nat.rec ⟨id,strictMono_id⟩
    (fun j a => ⟨a.val ∘ b j a, a.property.comp (mb j a)⟩)
  let φ := fun i => (F i).val i
  have inc : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (F i).property (lt_of_lt_of_le (Nat.lt_succ_self i) ((mb i (F i)).id_le _))
  have tail : ∀ j n, j ≤ n → ∀ i, ∃ k ≥ i, (F n).val i = (F j).val k := by
    intro j n h
    induction n, h using Nat.le_induction with
    | base => exact fun i => ⟨i,le_rfl,rfl⟩
    | succ n _ ih =>
      intro i
      obtain ⟨k,hk,eq⟩ := ih (b n (F n) i)
      exact ⟨k, ((mb n (F n)).id_le i).trans hk, eq⟩
  have localLim (j : ℕ) : ∀ᵐ x ∂μ, x ∈ D j → ∃ w,
      Tendsto (fun i => u (φ i) x) atTop (𝓝 w) := by
    apply (ae_restrict_iff' (hD j)).mp
    filter_upwards [conv j (F j)] with x hx
    obtain ⟨w,hw⟩ := hx
    change Tendsto (fun i => u ((F (j+1)).val i) x) atTop (𝓝 w) at hw
    refine ⟨w, ?_⟩
    intro A hA
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hw.eventually hA)
    apply eventually_atTop.2
    refine ⟨max N (j+1), fun n hn => ?_⟩
    obtain ⟨k,hk,e⟩ := tail (j+1) n (le_of_max_le_right hn) n
    change u ((F n).val n) x ∈ A
    rw [e]
    exact hN _ ((le_of_max_le_left hn).trans hk)
  refine ⟨φ, fun x => limUnder atTop (fun i => u (φ i) x), inc, ?_⟩
  filter_upwards [ae_all_iff.2 localLim] with x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, D j by rw [cov]; trivial)
  exact tendsto_nhds_limUnder (hx j hj)

theorem OMA.solution : type_of% @OMA.S_mo_339193.main := by
  intro Ω _ μ _ _ D E _ _ _ H _ _ G J v M u b I hD cov hc graph ker bound heq pair
  choose C pos po using fun j => anchored (G j) (J j) (hc j) (graph j) (ker j)
  have bd (j n : ℕ) : ‖v j n‖ ≤ C j * M :=
    (po j _).trans (mul_le_mul_of_nonneg_left (bound j n) (pos j).le)
  refine ⟨fun j => ⟨C j,pos j,po j,fun n => ((J j).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (bd j n) (norm_nonneg _))⟩, ?_⟩
  have ext (j : ℕ) (a : ℕ → ℕ) (_ : StrictMono a) :
      ∃ c : ℕ → ℕ, StrictMono c ∧ ∀ᵐ x ∂μ.restrict (D j),
        ∃ w, Tendsto (fun i => u (a (c i)) x) atTop (𝓝 w) := by
    obtain ⟨K,hK,inc⟩ := (hc j).image_closedBall_subset_compact (C j * M)
    obtain ⟨y,_,ψ,hψ,hlim⟩ := hK.tendsto_subseq (x := fun n => J j (v j (a n)))
      fun n => inc ⟨_,mem_closedBall.mpr (by rw [dist_zero_right]; exact bd j (a n)),rfl⟩
    obtain ⟨τ,hτ,conv⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    refine ⟨ψ ∘ τ,hψ.comp hτ,?_⟩
    filter_upwards [conv, ae_all_iff.2 (heq j)] with x hx hxe
    refine ⟨y x + b x, ?_⟩
    apply (hx.add_const (b x)).congr'
    exact Eventually.of_forall fun i => by simp only [Function.comp_apply,hxe,sub_add_cancel]
  obtain ⟨φ,w,hφ,ha⟩ := diagonal μ D hD cov u ext
  have unit (n : ℕ) : ‖(I n).toStrongDual‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    change ‖I n f‖ ≤ 1 * ‖f‖
    rw [pair,one_mul,L1.norm_eq_integral_norm]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral
      (L1.integrable_coeFn f).norm (Eventually.of_forall fun _ => norm_nonneg _))
  obtain ⟨γ,_,ψ,hψ,lim⟩ := WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 1 μ) 0 1
    (x := I ∘ φ) (fun n => by
      change (I (φ n)).toStrongDual ∈ closedBall (0 : StrongDual ℝ (Lp ℝ 1 μ)) 1
      rw [mem_closedBall, dist_zero_right]
      exact unit _)
  refine ⟨φ ∘ ψ,w,γ,hφ.comp hψ,?_,lim,?_⟩
  · filter_upwards [ha] with x hx using hx.comp hψ.tendsto_atTop
  · intro f hf
    have hl := ((WeakDual.eval_continuous f).tendsto γ).comp lim
    constructor
    · apply ge_of_tendsto' hl
      intro i
      simp only [Function.comp_apply,pair]
      exact integral_nonneg_of_ae (ae_restrict_of_ae hf)
    · apply le_of_tendsto' hl
      intro i
      simp only [Function.comp_apply,pair]
      exact setIntegral_le_integral (L1.integrable_coeFn f) hf
