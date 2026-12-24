-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_1905_06208_R1

/-!
# Proof of Step H1 of Reduction R1 for Learned-Miller–Thomas (arXiv:1905.06208)

Proves `OMA.R_arxiv_1905_06208_R1.H1`: the Learned-Miller–Thomas coverage inequality holds for all
interior confidence levels `α ∈ (0, 1)` in all three classical resolved regimes:
1. Dirac point-mass measures (`∃ c, ∀ᵐ x ∂ν, x = c`) for all `n ≥ 1`.
2. Sample size `n = 1` for arbitrary probability measures on `[0, 1]` (via Markov's inequality).
3. Bernoulli (`{0, 1}`-supported) probability measures for all `n ≥ 1` (exact Clopper–Pearson
   coverage via the order-statistic / binomial-tail duality).
-/

namespace OMA.P_arxiv_1905_06208_R1_H1

open MeasureTheory Classical
open scoped BigOperators

/-! ### Branch 1: Dirac point-mass measures -/

private lemma coverage_dirac {n : ℕ} (hn : 0 < n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hνc : ∀ᵐ x ∂ν, x = c)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - α) ≤
      (Measure.pi (fun _ : Fin n => ν))
        {x | (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound n α x} := by
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨t, rfl, ht⟩ := (hνc.and hsupp).exists
    exact ht
  have hμ : (∫ t, t ∂ν) = c := by
    calc ∫ t, t ∂ν = ∫ _t, c ∂ν := integral_congr_ae hνc
      _ = c := by simp
  have hae : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => ν)),
      c ≤ OMA.S_arxiv_1905_06208.upperBound n α x := by
    filter_upwards [OMA.R_arxiv_1905_06208_R1.ae_pi_of_ae (n := n) hνc] with x hx
    have hx_icc : ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := fun i => by rw [hx i]; exact hc
    have hhead : (OMA.S_arxiv_1905_06208.ordered n x)[0]?.getD 0 = c := by
      have h0lt : 0 < (OMA.S_arxiv_1905_06208.ordered n x).length := by
        rw [OMA.R_arxiv_1905_06208_R1.ordered_length]
        exact hn
      rw [List.getElem?_eq_getElem h0lt, Option.getD_some]
      rcases (OMA.R_arxiv_1905_06208_R1.mem_ordered_iff n x _).mp (List.getElem_mem h0lt) with
        ⟨i, hi⟩
      rw [← hi, hx i]
    calc c = (OMA.S_arxiv_1905_06208.ordered n x)[0]?.getD 0 := hhead.symm
      _ ≤ OMA.S_arxiv_1905_06208.upperBound n α x :=
          OMA.R_arxiv_1905_06208_R1.ordered_head_le_upperBound hn (le_of_lt hα.1) hα.2 hx_icc
  rw [hμ, OMA.R_arxiv_1905_06208_R1.measure_eq_one_of_ae hae]
  calc ENNReal.ofReal (1 - α) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith [hα.1])
    _ = 1 := ENNReal.ofReal_one

/-! ### Branch 2: Sample size `n = 1` (Markov's inequality) -/

private lemma ordered_one (x : Fin 1 → ℝ) :
    OMA.S_arxiv_1905_06208.ordered 1 x = [x 0] := by
  have hperm := OMA.R_arxiv_1905_06208_R1.ordered_perm 1 x
  have hof : List.ofFn x = [x 0] := by
    simp [List.ofFn_succ]
  rw [hof] at hperm
  exact List.perm_singleton.mp hperm

private lemma inducedMean_one (x u : Fin 1 → ℝ) :
    OMA.S_arxiv_1905_06208.inducedMean 1 x u = 1 - u 0 * (1 - x 0) := by
  unfold OMA.S_arxiv_1905_06208.inducedMean
  simp [ordered_one]

private lemma one_sub_mul_le_upperBound_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {x : Fin 1 → ℝ} (hx : x 0 ∈ Set.Icc (0 : ℝ) 1) :
    1 - α * (1 - x 0) ≤ OMA.S_arxiv_1905_06208.upperBound 1 α x := by
  have : IsProbabilityMeasure OMA.S_arxiv_1905_06208.uniformLaw :=
    OMA.R_arxiv_1905_06208_R1.isProbabilityMeasure_uniformLaw
  have hx_all : ∀ i : Fin 1, x i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    fin_cases i
    exact hx
  by_cases hx1 : x 0 = 1
  · have hhead : (OMA.S_arxiv_1905_06208.ordered 1 x)[0]?.getD 0 = 1 := by
      simp [ordered_one, hx1]
    calc 1 - α * (1 - x 0) = 1 := by rw [hx1]; ring
      _ = (OMA.S_arxiv_1905_06208.ordered 1 x)[0]?.getD 0 := hhead.symm
      _ ≤ OMA.S_arxiv_1905_06208.upperBound 1 α x :=
          OMA.R_arxiv_1905_06208_R1.ordered_head_le_upperBound Nat.one_pos
            (le_of_lt hα.1) hα.2 hx_all
  · have hx_lt : x 0 < 1 := lt_of_le_of_ne hx.2 hx1
    have h1x_pos : 0 < 1 - x 0 := by linarith
    refine le_csInf ⟨1, OMA.R_arxiv_1905_06208_R1.upperBound_set_one_mem
      ⟨le_of_lt hα.1, le_of_lt hα.2⟩ hx_all⟩ ?_
    intro y hy
    by_contra hlt
    push Not at hlt
    let t : ℝ := (1 - y) / (1 - x 0)
    have hαt : α < t := (lt_div_iff₀ h1x_pos).mpr (by linarith)
    have ht_pos : 0 < t := lt_trans hα.1 hαt
    have hsub_ae : ({u : Fin 1 → ℝ | OMA.S_arxiv_1905_06208.inducedMean 1 x u ≤ y} : Set _) ≤ᵐ[
        Measure.pi (fun _ : Fin 1 => OMA.S_arxiv_1905_06208.uniformLaw)]
        ((Function.eval (0 : Fin 1)) ⁻¹' Set.Icc t 1) := by
      filter_upwards [OMA.R_arxiv_1905_06208_R1.ae_pi_of_ae (n := 1)
        OMA.R_arxiv_1905_06208_R1.ae_mem_Icc_uniformLaw] with u hu hle
      have hle' : 1 - u 0 * (1 - x 0) ≤ y := by
        have : OMA.S_arxiv_1905_06208.inducedMean 1 x u ≤ y := hle
        rwa [inducedMean_one] at this
      have ht_le : t ≤ u 0 := (div_le_iff₀ h1x_pos).mpr (by linarith)
      exact ⟨ht_le, (hu 0).2⟩
    have hmeas_eval :
        (Measure.pi (fun _ : Fin 1 => OMA.S_arxiv_1905_06208.uniformLaw))
          ((Function.eval (0 : Fin 1)) ⁻¹' Set.Icc t 1) =
        ENNReal.ofReal (1 - t) := by
      rw [(MeasureTheory.measurePreserving_eval
        (fun _ : Fin 1 => OMA.S_arxiv_1905_06208.uniformLaw) (0 : Fin 1)).measure_preimage
        measurableSet_Icc.nullMeasurableSet]
      rw [OMA.S_arxiv_1905_06208.uniformLaw, Measure.restrict_apply measurableSet_Icc]
      have hinter : Set.Icc t 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Icc t 1 := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_Icc]
        constructor
        · intro h; exact h.1
        · intro h; exact ⟨h, le_trans (le_of_lt ht_pos) h.1, h.2⟩
      rw [hinter, Real.volume_Icc]
    have hlt_meas :
        (Measure.pi (fun _ : Fin 1 => OMA.S_arxiv_1905_06208.uniformLaw))
          {u | OMA.S_arxiv_1905_06208.inducedMean 1 x u ≤ y} <
        ENNReal.ofReal (1 - α) := by
      calc (Measure.pi (fun _ : Fin 1 => OMA.S_arxiv_1905_06208.uniformLaw))
              {u | OMA.S_arxiv_1905_06208.inducedMean 1 x u ≤ y}
          ≤ (Measure.pi (fun _ : Fin 1 => OMA.S_arxiv_1905_06208.uniformLaw))
              ((Function.eval (0 : Fin 1)) ⁻¹' Set.Icc t 1) := measure_mono_ae hsub_ae
        _ = ENNReal.ofReal (1 - t) := hmeas_eval
        _ < ENNReal.ofReal (1 - α) :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith [hα.2])).mpr (by linarith)
    exact not_lt_of_ge hy hlt_meas

private lemma coverage_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - α) ≤
      (Measure.pi (fun _ : Fin 1 => ν))
        {x | (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound 1 α x} := by
  have hint_id : Integrable (fun t : ℝ => t) ν := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [hsupp] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have hint_sub : Integrable (fun t : ℝ => 1 - t) ν :=
    (integrable_const (1 : ℝ)).sub hint_id
  have hnn_sub : 0 ≤ᵐ[ν] fun t : ℝ => 1 - t := by
    filter_upwards [hsupp] with t ht
    show (0 : ℝ) ≤ 1 - t
    linarith [ht.2]
  have hint_sub_eq : (∫ t, (1 - t) ∂ν) = 1 - ∫ t, t ∂ν := by
    rw [integral_sub (integrable_const (1 : ℝ)) hint_id]
    simp
  have hμ_mem := OMA.R_arxiv_1905_06208_R1.integral_id_mem_Icc hsupp
  by_cases hμ1 : (∫ t, t ∂ν) = 1
  · have hzero : (∫ t, (1 - t) ∂ν) = 0 := by linarith
    have hae0 : (fun t : ℝ => 1 - t) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn_sub hint_sub).mp hzero
    have hae1 : ∀ᵐ t ∂ν, t = 1 := by
      filter_upwards [hae0] with t ht
      change 1 - t = 0 at ht
      linarith
    exact coverage_dirac Nat.one_pos ν hsupp hae1 hα
  · have hμ_lt : (∫ t, t ∂ν) < 1 := lt_of_le_of_ne hμ_mem.2 hμ1
    let c : ℝ := (1 - ∫ t, t ∂ν) / α
    have hc_pos : 0 < c := div_pos (by linarith) hα.1
    let E : Set ℝ := {t : ℝ | c < 1 - t}
    have hE_meas : MeasurableSet E :=
      measurableSet_lt measurable_const (measurable_const.sub measurable_id)
    have hE_le : ν E ≤ ENNReal.ofReal α := by
      have hsub : E ⊆ {t : ℝ | ENNReal.ofReal c ≤ ENNReal.ofReal (1 - t)} := by
        intro t ht
        exact ENNReal.ofReal_le_ofReal (le_of_lt ht)
      have hmarkov : ENNReal.ofReal c * ν {t : ℝ | ENNReal.ofReal c ≤ ENNReal.ofReal (1 - t)} ≤
          ∫⁻ t, ENNReal.ofReal (1 - t) ∂ν :=
        mul_meas_ge_le_lintegral₀
          ((measurable_const.sub measurable_id).ennreal_ofReal.aemeasurable)
          (ENNReal.ofReal c)
      have hlint : ∫⁻ t, ENNReal.ofReal (1 - t) ∂ν = ENNReal.ofReal (1 - ∫ t, t ∂ν) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub, hint_sub_eq]
      have hprod : ENNReal.ofReal c * ν E ≤ ENNReal.ofReal c * ENNReal.ofReal α := by
        calc ENNReal.ofReal c * ν E
            ≤ ENNReal.ofReal c * ν {t : ℝ | ENNReal.ofReal c ≤ ENNReal.ofReal (1 - t)} :=
              mul_le_mul' le_rfl (measure_mono hsub)
          _ ≤ ∫⁻ t, ENNReal.ofReal (1 - t) ∂ν := hmarkov
          _ = ENNReal.ofReal (1 - ∫ t, t ∂ν) := hlint
          _ = ENNReal.ofReal (c * α) := by
              congr 1
              dsimp [c]
              field_simp [ne_of_gt hα.1]
          _ = ENNReal.ofReal c * ENNReal.ofReal α := ENNReal.ofReal_mul (le_of_lt hc_pos)
      have hc_ne0 : ENNReal.ofReal c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hc_pos)
      calc ν E = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * ν E) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * ENNReal.ofReal α) :=
            mul_le_mul' le_rfl hprod
        _ = ENNReal.ofReal α := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 ENNReal.ofReal_ne_top, one_mul]
    have hEc_ge : ENNReal.ofReal (1 - α) ≤ ν Eᶜ := by
      rw [prob_compl_eq_one_sub hE_meas, ENNReal.ofReal_sub 1 (le_of_lt hα.1), ENNReal.ofReal_one]
      exact tsub_le_tsub_left hE_le 1
    have hpre : (Measure.pi (fun _ : Fin 1 => ν)) ((Function.eval (0 : Fin 1)) ⁻¹' Eᶜ) = ν Eᶜ :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => ν) (0 : Fin 1)).measure_preimage
        hE_meas.compl.nullMeasurableSet
    have hsub_ae : ((Function.eval (0 : Fin 1)) ⁻¹' Eᶜ : Set (Fin 1 → ℝ)) ≤ᵐ[
        Measure.pi (fun _ : Fin 1 => ν)]
        {x | (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound 1 α x} := by
      filter_upwards [OMA.R_arxiv_1905_06208_R1.ae_pi_of_ae (n := 1) hsupp] with x hx hxEc
      have hnotlt : ¬ (c < 1 - x 0) := hxEc
      have hle_c : 1 - x 0 ≤ c := not_lt.mp hnotlt
      have hmul : α * (1 - x 0) ≤ 1 - ∫ t, t ∂ν := by
        have h1 : α * (1 - x 0) ≤ α * c := mul_le_mul_of_nonneg_left hle_c (le_of_lt hα.1)
        have h2 : α * c = 1 - ∫ t, t ∂ν := by
          dsimp [c]
          field_simp [ne_of_gt hα.1]
        linarith
      have hub := one_sub_mul_le_upperBound_one hα (hx 0)
      show (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound 1 α x
      linarith
    calc ENNReal.ofReal (1 - α) ≤ ν Eᶜ := hEc_ge
      _ = (Measure.pi (fun _ : Fin 1 => ν)) ((Function.eval (0 : Fin 1)) ⁻¹' Eᶜ) := hpre.symm
      _ ≤ (Measure.pi (fun _ : Fin 1 => ν))
            {x | (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound 1 α x} := measure_mono_ae hsub_ae

/-! ### Branch 3: Bernoulli (`{0, 1}`-supported) measures (exact Clopper–Pearson) -/

private noncomputable def binomSum (n : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

private lemma binomSum_zero (n : ℕ) (p : ℝ) : binomSum n p 0 = 0 := by
  simp [binomSum]

private lemma binomSum_succ_self (n : ℕ) (p : ℝ) : binomSum n p (n + 1) = 1 := by
  calc binomSum n p (n + 1)
      = ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) := by
        unfold binomSum
        refine Finset.sum_congr rfl (fun j _ => by ring)
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

private lemma binomSum_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    0 ≤ binomSum n p m := by
  refine Finset.sum_nonneg (fun j _ => ?_)
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

private lemma binomSum_mono (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    binomSum n p a ≤ binomSum n p b := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun j _ _ => ?_)
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

private lemma countP_ofFn_eq_card_filter {n : ℕ} {α : Type*} (f : Fin n → α) (P : α → Bool) :
    (List.ofFn f).countP P = (Finset.univ.filter (fun i : Fin n => P (f i) = true)).card := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons]
    have hsplit : (Finset.univ.filter (fun i : Fin (n + 1) => P (f i) = true)).card =
        (Finset.univ.filter (fun i : Fin n => P (f i.succ) = true)).card +
        (if P (f 0) = true then 1 else 0) := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      ring
    rw [hsplit, ih (fun i => f i.succ)]

private lemma count_ofFn_eq_card_filter {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    (List.ofFn x).count r =
      (Finset.univ.filter (fun i : Fin n => x i = r)).card := by
  have hcount : (List.ofFn x).count r = (List.ofFn x).countP (fun y => decide (y = r)) := by
    rw [List.count_eq_countP]
    rfl
  rw [hcount, countP_ofFn_eq_card_filter]
  congr 1
  ext i
  simp

private lemma ordered_binary {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    let k := (Finset.univ.filter (fun i : Fin n => x i = 1)).card
    OMA.S_arxiv_1905_06208.ordered n x =
      List.replicate (n - k) (0 : ℝ) ++ List.replicate k (1 : ℝ) := by
  classical
  intro k
  let target : List ℝ := List.replicate (n - k) (0 : ℝ) ++ List.replicate k (1 : ℝ)
  have hk_le : k ≤ n := by
    calc k ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Fintype.card_fin n
  have hzero_card : (Finset.univ.filter (fun i : Fin n => x i = 0)).card = n - k := by
    have hcomp : Finset.univ.filter (fun i : Fin n => x i = 0) =
        (Finset.univ.filter (fun i : Fin n => x i = 1))ᶜ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      rcases hx i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
  have hperm : (OMA.S_arxiv_1905_06208.ordered n x).Perm target := by
    rw [List.perm_iff_count]
    intro r
    rw [(OMA.R_arxiv_1905_06208_R1.ordered_perm n x).count_eq, count_ofFn_eq_card_filter]
    by_cases hr0 : r = 0
    · subst hr0
      simp [target, List.count_append, List.count_replicate, hzero_card]
    · by_cases hr1 : r = 1
      · subst hr1
        simp [target, List.count_append, List.count_replicate, k]
      · have hemp : Finset.univ.filter (fun i : Fin n => x i = r) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rcases hx i with h0 | h1
          · exact fun h => hr0 (h.symm.trans h0)
          · exact fun h => hr1 (h.symm.trans h1)
        have h0ne : ((0 : ℝ) == r) = false := by simp [Ne.symm hr0]
        have h1ne : ((1 : ℝ) == r) = false := by simp [Ne.symm hr1]
        simp [target, hemp, List.count_append, List.count_replicate, h0ne, h1ne]
  have hpair_target : target.Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro a ha b hb
      rw [List.mem_replicate] at ha hb
      rw [ha.2, hb.2]
      exact zero_le_one
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (OMA.R_arxiv_1905_06208_R1.ordered_pairwise n x) hpair_target hperm

private lemma inducedMean_binary {n : ℕ} {x u : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i = 0 ∨ x i = 1)
    (hk : (Finset.univ.filter (fun i : Fin n => x i = 1)).card < n) :
    OMA.S_arxiv_1905_06208.inducedMean n x u =
      1 - (OMA.S_arxiv_1905_06208.ordered n u)[
        n - (Finset.univ.filter (fun i : Fin n => x i = 1)).card - 1]?.getD 0 := by
  classical
  set k := (Finset.univ.filter (fun i : Fin n => x i = 1)).card
  set m := n - k - 1
  have hm_lt : m < n := by omega
  have hz : OMA.S_arxiv_1905_06208.ordered n x =
      List.replicate (n - k) (0 : ℝ) ++ List.replicate k (1 : ℝ) := ordered_binary hx
  have hz_get : ∀ j : ℕ, j < n →
      (OMA.S_arxiv_1905_06208.ordered n x)[j]? = some (if j < n - k then (0 : ℝ) else 1) := by
    intro j hj
    rw [hz]
    have hlen : (List.replicate (n - k) (0 : ℝ) ++ List.replicate k (1 : ℝ)).length = n := by
      simp only [List.length_append, List.length_replicate]
      omega
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    by_cases hlt : j < n - k
    · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_replicate, if_pos hlt]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, if_neg hlt]
  have hz_none : (OMA.S_arxiv_1905_06208.ordered n x)[n]? = none := by
    rw [List.getElem?_eq_none]
    rw [OMA.R_arxiv_1905_06208_R1.ordered_length]
  unfold OMA.S_arxiv_1905_06208.inducedMean
  have hsum :
      ∑ i : Fin n,
        (OMA.S_arxiv_1905_06208.ordered n u)[i.val]?.getD 0 *
          ((OMA.S_arxiv_1905_06208.ordered n x)[i.val + 1]?.getD 1 -
            (OMA.S_arxiv_1905_06208.ordered n x)[i.val]?.getD 0) =
      (OMA.S_arxiv_1905_06208.ordered n u)[m]?.getD 0 := by
    rw [Finset.sum_eq_single (⟨m, hm_lt⟩ : Fin n)]
    · have hzm : (OMA.S_arxiv_1905_06208.ordered n x)[m]?.getD 0 = 0 := by
        rw [hz_get m hm_lt]
        have : m < n - k := by omega
        simp [this]
      have hzm1 : (OMA.S_arxiv_1905_06208.ordered n x)[m + 1]?.getD 1 = 1 := by
        by_cases h1 : m + 1 < n
        · rw [hz_get (m + 1) h1]
          have : ¬ (m + 1 < n - k) := by omega
          simp [this]
        · have heq : m + 1 = n := by omega
          rw [heq, hz_none]
          rfl
      rw [hzm, hzm1]
      ring
    · intro i _ hne
      have hne_val : i.val ≠ m := fun h => hne (Fin.ext h)
      have hzi : (OMA.S_arxiv_1905_06208.ordered n x)[i.val]?.getD 0 =
          if i.val < n - k then 0 else 1 := by
        rw [hz_get i.val i.isLt]
        rfl
      have hzi1 : (OMA.S_arxiv_1905_06208.ordered n x)[i.val + 1]?.getD 1 =
          if i.val + 1 < n - k then 0 else 1 := by
        by_cases h1 : i.val + 1 < n
        · rw [hz_get (i.val + 1) h1]
          rfl
        · have heq : i.val + 1 = n := by omega
          have hnot : ¬ (i.val + 1 < n - k) := by omega
          rw [if_neg hnot, heq, hz_none]
          rfl
      rw [hzi, hzi1]
      by_cases hlt : i.val < m
      · have h1 : i.val < n - k := by omega
        have h2 : i.val + 1 < n - k := by omega
        simp [h1, h2]
      · have h1 : ¬ (i.val < n - k) := by omega
        have h2 : ¬ (i.val + 1 < n - k) := by omega
        simp [h1, h2]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  dsimp only [OMA.S_arxiv_1905_06208.inducedMean]
  rw [hsum]

private lemma card_fin_ge (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n => m ≤ j.val)).card = n - m := by
  refine Finset.card_bij (fun j _ => j.val - m) ?_ ?_ ?_ |>.trans (Finset.card_range (n - m))
  · intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    omega
  · intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_filter] at hj1 hj2
    exact Fin.ext (by omega)
  · intro d hd
    rw [Finset.mem_range] at hd
    refine ⟨⟨m + d, by omega⟩, ?_, by dsimp; omega⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp; omega⟩

private lemma ordered_getElem_ge_iff_card {n m : ℕ} (hm : m < n) (u : Fin n → ℝ) (t : ℝ) :
    t ≤ (OMA.S_arxiv_1905_06208.ordered n u)[m]?.getD 0 ↔
      n - m ≤ (Finset.univ.filter (fun i : Fin n => t ≤ u i)).card := by
  classical
  let v := OMA.S_arxiv_1905_06208.ordered n u
  have hvlen : v.length = n := OMA.R_arxiv_1905_06208_R1.ordered_length n u
  let vf : Fin n → ℝ := fun j => v[j.val]'(by omega)
  have hv_ofFn : List.ofFn vf = v := by
    refine List.ext_getElem ?_ ?_
    · rw [List.length_ofFn, hvlen]
    · intro i h1 h2
      simp [vf]
  have hcard_eq : (Finset.univ.filter (fun i : Fin n => t ≤ u i)).card =
      (Finset.univ.filter (fun j : Fin n => t ≤ vf j)).card := by
    have h1 := countP_ofFn_eq_card_filter u (fun r => decide (t ≤ r))
    have h2 := countP_ofFn_eq_card_filter vf (fun r => decide (t ≤ r))
    have hperm : (List.ofFn vf).countP (fun r => decide (t ≤ r)) =
        (List.ofFn u).countP (fun r => decide (t ≤ r)) := by
      rw [hv_ofFn]
      exact (OMA.R_arxiv_1905_06208_R1.ordered_perm n u).countP_eq _
    have h1' : (Finset.univ.filter (fun i : Fin n => decide (t ≤ u i) = true)).card =
        (Finset.univ.filter (fun i : Fin n => t ≤ u i)).card := by
      congr 1; ext i; simp
    have h2' : (Finset.univ.filter (fun j : Fin n => decide (t ≤ vf j) = true)).card =
        (Finset.univ.filter (fun j : Fin n => t ≤ vf j)).card := by
      congr 1; ext j; simp
    omega
  have hget : v[m]?.getD 0 = vf ⟨m, hm⟩ := by
    have hm' : m < v.length := by omega
    simp [vf, List.getElem?_eq_getElem hm']
  have hv_mono : ∀ j1 j2 : Fin n, j1.val ≤ j2.val → vf j1 ≤ vf j2 := by
    intro j1 j2 hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : j1 = j2 := Fin.ext heq
      rw [this]
    · exact List.pairwise_iff_getElem.mp (OMA.R_arxiv_1905_06208_R1.ordered_pairwise n u)
        j1.val j2.val
        (by rw [OMA.R_arxiv_1905_06208_R1.ordered_length]; exact j1.isLt)
        (by rw [OMA.R_arxiv_1905_06208_R1.ordered_length]; exact j2.isLt) hlt
  change t ≤ v[m]?.getD 0 ↔ _
  rw [hget, hcard_eq]
  constructor
  · intro htm
    have hsub : Finset.univ.filter (fun j : Fin n => m ≤ j.val) ⊆
        Finset.univ.filter (fun j : Fin n => t ≤ vf j) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, le_trans htm (hv_mono ⟨m, hm⟩ j hj.2)⟩
    calc n - m = (Finset.univ.filter (fun j : Fin n => m ≤ j.val)).card :=
          (card_fin_ge n m (le_of_lt hm)).symm
      _ ≤ (Finset.univ.filter (fun j : Fin n => t ≤ vf j)).card := Finset.card_le_card hsub
  · intro hcard
    by_contra hlt
    push Not at hlt
    have hsub : Finset.univ.filter (fun j : Fin n => t ≤ vf j) ⊆
        Finset.univ.filter (fun j : Fin n => m + 1 ≤ j.val) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hle
      have hjm : j.val ≤ m := by omega
      have : vf j ≤ vf ⟨m, hm⟩ := hv_mono j ⟨m, hm⟩ hjm
      linarith [hj.2]
    have hbound : (Finset.univ.filter (fun j : Fin n => t ≤ vf j)).card ≤ n - (m + 1) := by
      calc (Finset.univ.filter (fun j : Fin n => t ≤ vf j)).card
          ≤ (Finset.univ.filter (fun j : Fin n => m + 1 ≤ j.val)).card :=
            Finset.card_le_card hsub
        _ = n - (m + 1) := card_fin_ge n (m + 1) hm
    omega

private lemma measurableSet_card_lt {n : ℕ} {A : Set ℝ} (hA : MeasurableSet A) (m : ℕ) :
    MeasurableSet
      {x : Fin n → ℝ | (Finset.univ.filter (fun i : Fin n => x i ∈ A)).card < m} := by
  let cyl : Finset (Fin n) → Set (Fin n → ℝ) :=
    fun S => Set.pi Set.univ (fun i => if i ∈ S then A else Aᶜ)
  have heq :
      {x : Fin n → ℝ | (Finset.univ.filter (fun i : Fin n => x i ∈ A)).card < m} =
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card < m), cyl S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨Finset.univ.filter (fun i : Fin n => x i ∈ A), hx, ?_⟩
      intro i _
      by_cases hi : x i ∈ A
      · have hmem : i ∈ Finset.univ.filter (fun j : Fin n => x j ∈ A) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        dsimp only
        rw [if_pos hmem]
        exact hi
      · have hmem : i ∉ Finset.univ.filter (fun j : Fin n => x j ∈ A) := by
          intro h
          exact hi (Finset.mem_filter.mp h).2
        dsimp only
        rw [if_neg hmem]
        exact hi
    · rintro ⟨S, hS, hxS⟩
      have hfeq : Finset.univ.filter (fun i : Fin n => x i ∈ A) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hxi := hxS i (Set.mem_univ i)
        by_cases hi : i ∈ S
        · simp only [hi, if_true] at hxi
          exact ⟨fun _ => hi, fun _ => hxi⟩
        · simp only [hi, if_false] at hxi
          exact ⟨fun h => absurd h hxi, fun h => absurd h hi⟩
      rw [hfeq]
      exact hS
  rw [heq]
  refine Finset.measurableSet_biUnion _ (fun S _ => ?_)
  exact MeasurableSet.univ_pi (fun i => by split_ifs; exact hA; exact hA.compl)

private lemma pi_card_lt_measure {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : Set ℝ} (hA : MeasurableSet A) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμA : μ A = ENNReal.ofReal p) (m : ℕ) :
    (Measure.pi (fun _ : Fin n => μ))
      {x : Fin n → ℝ | (Finset.univ.filter (fun i : Fin n => x i ∈ A)).card < m} =
    ENNReal.ofReal (binomSum n p m) := by
  classical
  have h1p : 0 ≤ 1 - p := by linarith
  have hμAc : μ Aᶜ = ENNReal.ofReal (1 - p) := by
    rw [prob_compl_eq_one_sub hA, hμA, ENNReal.ofReal_sub 1 hp0, ENNReal.ofReal_one]
  let cyl : Finset (Fin n) → Set (Fin n → ℝ) :=
    fun S => Set.pi Set.univ (fun i => if i ∈ S then A else Aᶜ)
  have hcyl_meas : ∀ S : Finset (Fin n), MeasurableSet (cyl S) := fun S =>
    MeasurableSet.univ_pi (fun i => by split_ifs; exact hA; exact hA.compl)
  have hcyl_iff : ∀ (S : Finset (Fin n)) (x : Fin n → ℝ),
      x ∈ cyl S ↔ Finset.univ.filter (fun i : Fin n => x i ∈ A) = S := by
    intro S x
    constructor
    · intro hx
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hxi := hx i (Set.mem_univ i)
      by_cases hi : i ∈ S
      · simp only [hi, if_true] at hxi
        exact ⟨fun _ => hi, fun _ => hxi⟩
      · simp only [hi, if_false] at hxi
        exact ⟨fun h => absurd h hxi, fun h => absurd h hi⟩
    · intro hx i _
      by_cases hi : i ∈ S
      · simp only [hi, if_true]
        rw [← hx] at hi
        exact (Finset.mem_filter.mp hi).2
      · simp only [hi, if_false]
        intro hmem
        apply hi
        rw [← hx]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩
  let fam : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) => S.card < m)
  have hunion :
      {x : Fin n → ℝ | (Finset.univ.filter (fun i : Fin n => x i ∈ A)).card < m} =
      ⋃ S ∈ fam, cyl S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, fam, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      exact ⟨Finset.univ.filter (fun i : Fin n => x i ∈ A), hx, (hcyl_iff _ x).mpr rfl⟩
    · rintro ⟨S, hSm, hxS⟩
      rw [(hcyl_iff S x).mp hxS]
      exact hSm
  have hdisj : Set.PairwiseDisjoint (↑fam : Set (Finset (Fin n))) cyl := by
    intro S1 _ S2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    exact hne (((hcyl_iff S1 x).mp hx1).symm.trans ((hcyl_iff S2 x).mp hx2))
  have hcyl_val : ∀ S : Finset (Fin n),
      (Measure.pi (fun _ : Fin n => μ)) (cyl S) =
      ENNReal.ofReal (p ^ S.card * (1 - p) ^ (n - S.card)) := by
    intro S
    rw [Measure.pi_pi]
    have hprod :
        ∏ i : Fin n, μ (if i ∈ S then A else Aᶜ) =
        (∏ _i ∈ S, μ A) * (∏ _i ∈ Sᶜ, μ Aᶜ) := by
      rw [← Finset.prod_mul_prod_compl S (fun i => μ (if i ∈ S then A else Aᶜ))]
      congr 1
      · refine Finset.prod_congr rfl (fun i hi => by simp [hi])
      · refine Finset.prod_congr rfl (fun i hi => by
          have : i ∉ S := Finset.mem_compl.mp hi
          simp [this])
    rw [hprod, hμA, hμAc, Finset.prod_const, Finset.prod_const, Finset.card_compl,
      Fintype.card_fin, ← ENNReal.ofReal_pow hp0, ← ENNReal.ofReal_pow h1p,
      ← ENNReal.ofReal_mul (pow_nonneg hp0 _)]
  rw [hunion, measure_biUnion_finset hdisj (fun S _ => hcyl_meas S)]
  simp_rw [hcyl_val]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg h1p _))]
  congr 1
  have hgroup :
      ∑ S ∈ fam, p ^ S.card * (1 - p) ^ (n - S.card) =
      ∑ j ∈ Finset.range m,
        ∑ S ∈ fam.filter (fun S : Finset (Fin n) => S.card = j),
          p ^ S.card * (1 - p) ^ (n - S.card) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun S hS => ?_) _
    rw [Finset.mem_range]
    exact (Finset.mem_filter.mp hS).2
  rw [hgroup]
  unfold binomSum
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj_lt : j < m := Finset.mem_range.mp hj
  have hfilt : fam.filter (fun S : Finset (Fin n) => S.card = j) =
      Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    ext S
    simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨h.symm ▸ hj_lt, h⟩
  rw [hfilt]
  calc ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          p ^ S.card * (1 - p) ^ (n - S.card)
      = ∑ _S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          p ^ j * (1 - p) ^ (n - j) := by
        refine Finset.sum_congr rfl (fun S hS => ?_)
        rw [(Finset.mem_powersetCard.mp hS).2]
    _ = ((Finset.powersetCard j (Finset.univ : Finset (Fin n))).card : ℝ) *
          (p ^ j * (1 - p) ^ (n - j)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        ring

private lemma coverage_bernoulli {n : ℕ} (hn : 0 < n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hbern : ∀ᵐ x ∂ν, x = 0 ∨ x = 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - α) ≤
      (Measure.pi (fun _ : Fin n => ν))
        {x | (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound n α x} := by
  classical
  have : IsProbabilityMeasure OMA.S_arxiv_1905_06208.uniformLaw :=
    OMA.R_arxiv_1905_06208_R1.isProbabilityMeasure_uniformLaw
  let p : ℝ := (ν {(1 : ℝ)}).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hν1_le : ν {(1 : ℝ)} ≤ 1 := by
    calc ν {(1 : ℝ)} ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hp1 : p ≤ 1 := by
    calc p = (ν {(1 : ℝ)}).toReal := rfl
      _ ≤ (1 : ENNReal).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hν1_le
      _ = 1 := ENNReal.toReal_one
  have hν1_eq : ν {(1 : ℝ)} = ENNReal.ofReal p :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hν1_le)).symm
  have hμ_eq : (∫ t, t ∂ν) = p := by
    have hae_ind : (fun t : ℝ => t) =ᵐ[ν] Set.indicator {(1 : ℝ)} (fun _ => (1 : ℝ)) := by
      filter_upwards [hbern] with t ht
      rcases ht with rfl | rfl
      · simp
      · simp
    rw [integral_congr_ae hae_ind, integral_indicator_const (1 : ℝ) (measurableSet_singleton 1)]
    simp [p, Measure.real]
  have hex : ∃ k : ℕ, α < binomSum n p (k + 1) :=
    ⟨n, by rw [binomSum_succ_self]; exact hα.2⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_gt : α < binomSum n p (k₀ + 1) := Nat.find_spec hex
  have hk₀_le_n : k₀ ≤ n := Nat.find_min' hex (by rw [binomSum_succ_self]; exact hα.2)
  have hk₀_prev : binomSum n p k₀ ≤ α := by
    by_cases h0 : k₀ = 0
    · rw [h0, binomSum_zero]
      exact le_of_lt hα.1
    · have hlt : k₀ - 1 < k₀ := by omega
      have hnot := Nat.find_min hex hlt
      have heq : k₀ - 1 + 1 = k₀ := by omega
      rw [heq] at hnot
      exact not_lt.mp hnot
  have huniform_Ici : OMA.S_arxiv_1905_06208.uniformLaw (Set.Ici (1 - p)) = ENNReal.ofReal p := by
    rw [OMA.S_arxiv_1905_06208.uniformLaw, Measure.restrict_apply measurableSet_Ici]
    have hinter : Set.Ici (1 - p) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (1 - p) 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
      constructor
      · intro h; exact ⟨h.1, h.2.2⟩
      · intro h; exact ⟨h.1, by linarith [h.1, hp1], h.2⟩
    rw [hinter, Real.volume_Icc]
    ring_nf
  have hgood_bound : ∀ x : Fin n → ℝ, (∀ i : Fin n, x i = 0 ∨ x i = 1) →
      k₀ ≤ (Finset.univ.filter (fun i : Fin n => x i = 1)).card →
      p ≤ OMA.S_arxiv_1905_06208.upperBound n α x := by
    intro x hx hk_ge
    set k := (Finset.univ.filter (fun i : Fin n => x i = 1)).card
    have hx_icc : ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
      rcases hx i with h0 | h1
      · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
      · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
    have hk_le : k ≤ n := by
      calc k ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Fintype.card_fin n
    by_cases hkn : k = n
    · have hx1 : ∀ i : Fin n, x i = 1 := by
        have hfull : Finset.univ.filter (fun i : Fin n => x i = 1) = Finset.univ := by
          refine Finset.eq_univ_of_card _ ?_
          rw [Fintype.card_fin]
          exact hkn
        intro i
        have hi : i ∈ Finset.univ.filter (fun j : Fin n => x j = 1) := by
          rw [hfull]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      have hhead : (OMA.S_arxiv_1905_06208.ordered n x)[0]?.getD 0 = 1 := by
        have h0lt : 0 < (OMA.S_arxiv_1905_06208.ordered n x).length := by
          rw [OMA.R_arxiv_1905_06208_R1.ordered_length]
          exact hn
        rw [List.getElem?_eq_getElem h0lt, Option.getD_some]
        rcases (OMA.R_arxiv_1905_06208_R1.mem_ordered_iff n x _).mp (List.getElem_mem h0lt) with
          ⟨i, hi⟩
        rw [← hi, hx1 i]
      calc p ≤ 1 := hp1
        _ = (OMA.S_arxiv_1905_06208.ordered n x)[0]?.getD 0 := hhead.symm
        _ ≤ OMA.S_arxiv_1905_06208.upperBound n α x :=
            OMA.R_arxiv_1905_06208_R1.ordered_head_le_upperBound hn (le_of_lt hα.1) hα.2 hx_icc
    · have hk_lt : k < n := lt_of_le_of_ne hk_le hkn
      have hbin_gt : α < binomSum n p (k + 1) :=
        lt_of_lt_of_le hk₀_gt (binomSum_mono n hp0 hp1 (Nat.add_le_add_right hk_ge 1))
      refine le_csInf ⟨1, OMA.R_arxiv_1905_06208_R1.upperBound_set_one_mem
        ⟨le_of_lt hα.1, le_of_lt hα.2⟩ hx_icc⟩ ?_
      intro y hy
      by_contra hlt
      push Not at hlt
      have hmono_set :
          {u : Fin n → ℝ | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y} ⊆
          {u : Fin n → ℝ | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ p} :=
        fun u hu => le_trans hu (le_of_lt hlt)
      let G : Set (Fin n → ℝ) :=
        {u : Fin n → ℝ | (Finset.univ.filter (fun i : Fin n => u i ∈ Set.Ici (1 - p))).card <
          k + 1}
      have hG_meas : MeasurableSet G :=
        measurableSet_card_lt measurableSet_Ici (k + 1)
      have hset_eq : {u : Fin n → ℝ | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ p} = Gᶜ := by
        ext u
        simp only [G, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
        rw [inducedMean_binary hx hk_lt]
        have hiff := ordered_getElem_ge_iff_card (n := n) (m := n - k - 1) (by omega) u (1 - p)
        have hnm : n - (n - k - 1) = k + 1 := by omega
        rw [hnm] at hiff
        constructor
        · intro h
          exact hiff.mp (by linarith)
        · intro h
          have := hiff.mpr h
          linarith
      have hG_val :
          (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)) G =
          ENNReal.ofReal (binomSum n p (k + 1)) :=
        pi_card_lt_measure OMA.S_arxiv_1905_06208.uniformLaw measurableSet_Ici p hp0 hp1
          huniform_Ici (k + 1)
      have hGc_val :
          (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
            {u : Fin n → ℝ | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ p} =
          ENNReal.ofReal (1 - binomSum n p (k + 1)) := by
        rw [hset_eq, prob_compl_eq_one_sub hG_meas, hG_val,
          ENNReal.ofReal_sub 1 (binomSum_nonneg n hp0 hp1 (k + 1)), ENNReal.ofReal_one]
      have hlt_meas :
          (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
            {u : Fin n → ℝ | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y} <
          ENNReal.ofReal (1 - α) := by
        calc (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
                {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y}
            ≤ (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
                {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ p} := measure_mono hmono_set
          _ = ENNReal.ofReal (1 - binomSum n p (k + 1)) := hGc_val
          _ < ENNReal.ofReal (1 - α) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith [hα.2])).mpr (by linarith)
      exact not_lt_of_ge hy hlt_meas
  let Bad : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | (Finset.univ.filter (fun i : Fin n => x i ∈ ({(1 : ℝ)} : Set ℝ))).card < k₀}
  have hBad_meas : MeasurableSet Bad :=
    measurableSet_card_lt (measurableSet_singleton 1) k₀
  have hBad_val : (Measure.pi (fun _ : Fin n => ν)) Bad = ENNReal.ofReal (binomSum n p k₀) :=
    pi_card_lt_measure ν (measurableSet_singleton 1) p hp0 hp1 hν1_eq k₀
  have hGood_ge : ENNReal.ofReal (1 - α) ≤ (Measure.pi (fun _ : Fin n => ν)) Badᶜ := by
    rw [prob_compl_eq_one_sub hBad_meas, hBad_val, ENNReal.ofReal_sub 1 (le_of_lt hα.1),
      ENNReal.ofReal_one]
    exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hk₀_prev) 1
  have hsub_ae : (Badᶜ : Set (Fin n → ℝ)) ≤ᵐ[Measure.pi (fun _ : Fin n => ν)]
      {x | (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound n α x} := by
    filter_upwards [OMA.R_arxiv_1905_06208_R1.ae_pi_of_ae (n := n) hbern] with x hx hxBadc
    show (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound n α x
    rw [hμ_eq]
    have hge : k₀ ≤ (Finset.univ.filter (fun i : Fin n => x i = 1)).card := by
      have : ¬ ((Finset.univ.filter (fun i : Fin n => x i ∈ ({(1 : ℝ)} : Set ℝ))).card < k₀) :=
        hxBadc
      simpa only [Set.mem_singleton_iff, not_lt] using this
    exact hgood_bound x hx hge
  exact le_trans hGood_ge (measure_mono_ae hsub_ae)

end OMA.P_arxiv_1905_06208_R1_H1

theorem OMA.solution : OMA.R_arxiv_1905_06208_R1.H1 := by
  intro n hn ν hprob hsupp hcase α hα
  have := hprob
  rcases hcase with rfl | hbern | ⟨c, hdirac⟩
  · exact OMA.P_arxiv_1905_06208_R1_H1.coverage_one ν hsupp hα
  · exact OMA.P_arxiv_1905_06208_R1_H1.coverage_bernoulli hn ν hbern hα
  · exact OMA.P_arxiv_1905_06208_R1_H1.coverage_dirac hn ν hsupp hdirac hα
