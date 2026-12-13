import OMAStatements.S_mo_120602
import Mathlib

namespace MO120602Proof

open OMA.S_mo_120602 Set Filter
open scoped Topology

private lemma strength_nonneg (x : ℝ) : 0 ≤ strength x := by
  unfold strength
  linarith [Real.one_le_exp (abs_nonneg x)]

private lemma factor_ge_one {a v z : ℝ} (ha : 0 ≤ a)
    (hv : v ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    1 ≤ factor a v z := by
  unfold factor
  have h1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have h2 : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  have hden : 0 < 1 + a * (1 - v) * (1 - z) := by positivity
  have hnum : 0 ≤ a * z := mul_nonneg ha hz.1
  linarith [div_nonneg hnum hden.le]

private lemma factor_mono {a v₁ v₂ z₁ z₂ : ℝ} (ha : 0 ≤ a)
    (hv₁ : v₁ ∈ Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Icc (0 : ℝ) 1)
    (hz₁ : z₁ ∈ Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Icc (0 : ℝ) 1)
    (hv : v₁ ≤ v₂) (hz : z₁ ≤ z₂) :
    factor a v₁ z₁ ≤ factor a v₂ z₂ := by
  unfold factor
  have hden₁ : 0 < 1 + a * (1 - v₁) * (1 - z₁) := by
    have : 0 ≤ 1 - v₁ := sub_nonneg.mpr hv₁.2
    have : 0 ≤ 1 - z₁ := sub_nonneg.mpr hz₁.2
    positivity
  have hden₂ : 0 < 1 + a * (1 - v₂) * (1 - z₂) := by
    have : 0 ≤ 1 - v₂ := sub_nonneg.mpr hv₂.2
    have : 0 ≤ 1 - z₂ := sub_nonneg.mpr hz₂.2
    positivity
  have hden_le : 1 + a * (1 - v₂) * (1 - z₂) ≤ 1 + a * (1 - v₁) * (1 - z₁) := by
    have hv' : 1 - v₂ ≤ 1 - v₁ := by linarith
    have hz' : 1 - z₂ ≤ 1 - z₁ := by linarith
    have hprod : a * (1 - v₂) * (1 - z₂) ≤ a * (1 - v₁) * (1 - z₁) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv' ha) hz' (sub_nonneg.mpr hz₂.2)
        (mul_nonneg ha (sub_nonneg.mpr hv₁.2))
    linarith
  have hnum_le : a * z₁ ≤ a * z₂ := mul_le_mul_of_nonneg_left hz ha
  have hnum_nn : 0 ≤ a * z₁ := mul_nonneg ha hz₁.1
  linarith [div_le_div₀ (le_trans hnum_nn hnum_le) hnum_le hden₂ hden_le]

private lemma prod_factor_ge_one {n : ℕ} (w : Fin n → Fin n → ℝ) (c : Site n)
    {u : State n} (hu : u ∈ box n) :
    1 ≤ ∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) := by
  refine Finset.one_le_prod fun j _ => ?_
  exact factor_ge_one (strength_nonneg _) (⟨hu.1 _, hu.2 _⟩) (⟨hu.1 _, hu.2 _⟩)

private lemma step_mem_box {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u : State n} (hu : u ∈ box n) : step w θ u ∈ box n := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · unfold step
    have hprod : 0 < ∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
      lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w c hu)
    have hexp : 0 < Real.exp (-bias w θ c) := Real.exp_pos _
    have hpos : 0 < 1 + Real.exp (-bias w θ c) /
        ∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) := by
      positivity
    exact inv_nonneg.mpr hpos.le
  · unfold step
    have hprod : 0 < ∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
      lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w c hu)
    have hexp : 0 < Real.exp (-bias w θ c) := Real.exp_pos _
    have hge : 1 ≤ 1 + Real.exp (-bias w θ c) /
        ∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) := by
      linarith [div_nonneg hexp.le hprod.le]
    exact inv_le_one_of_one_le₀ hge

private lemma step_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u₁ u₂ : State n} (hu₁ : u₁ ∈ box n) (hu₂ : u₂ ∈ box n) (hle : u₁ ≤ u₂) :
    step w θ u₁ ≤ step w θ u₂ := by
  intro c
  unfold step
  have hp₁ : 1 ≤ ∏ j, factor (strength (w c.1 j)) (u₁ (c.1, !c.2)) (u₁ (neighbor w c j)) :=
    prod_factor_ge_one w c hu₁
  have hp₂ : 1 ≤ ∏ j, factor (strength (w c.1 j)) (u₂ (c.1, !c.2)) (u₂ (neighbor w c j)) :=
    prod_factor_ge_one w c hu₂
  have hprod_le :
      ∏ j, factor (strength (w c.1 j)) (u₁ (c.1, !c.2)) (u₁ (neighbor w c j)) ≤
      ∏ j, factor (strength (w c.1 j)) (u₂ (c.1, !c.2)) (u₂ (neighbor w c j)) := by
    refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
    · exact le_trans zero_le_one
        (factor_ge_one (strength_nonneg _) ⟨hu₁.1 _, hu₁.2 _⟩ ⟨hu₁.1 _, hu₁.2 _⟩)
    · exact factor_mono (strength_nonneg _) ⟨hu₁.1 _, hu₁.2 _⟩ ⟨hu₂.1 _, hu₂.2 _⟩
        ⟨hu₁.1 _, hu₁.2 _⟩ ⟨hu₂.1 _, hu₂.2 _⟩ (hle _) (hle _)
  have hexp : 0 ≤ Real.exp (-bias w θ c) := (Real.exp_pos _).le
  have hdiv :
      Real.exp (-bias w θ c) /
        ∏ j, factor (strength (w c.1 j)) (u₂ (c.1, !c.2)) (u₂ (neighbor w c j)) ≤
      Real.exp (-bias w θ c) /
        ∏ j, factor (strength (w c.1 j)) (u₁ (c.1, !c.2)) (u₁ (neighbor w c j)) :=
    div_le_div_of_nonneg_left hexp (lt_of_lt_of_le zero_lt_one hp₁) hprod_le
  have hpos₂ : 0 < 1 + Real.exp (-bias w θ c) /
      ∏ j, factor (strength (w c.1 j)) (u₂ (c.1, !c.2)) (u₂ (neighbor w c j)) := by
    have : 0 < ∏ j, factor (strength (w c.1 j)) (u₂ (c.1, !c.2)) (u₂ (neighbor w c j)) :=
      lt_of_lt_of_le zero_lt_one hp₂
    positivity
  exact inv_anti₀ hpos₂ (add_le_add_right hdiv 1)

private lemma continuousOn_step {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ContinuousOn (step w θ) (box n) := by
  rw [continuousOn_pi]
  intro c
  unfold step
  refine ContinuousOn.inv₀ ?_ ?_
  · refine continuousOn_const.add (continuousOn_const.div ?_ ?_)
    · refine continuousOn_finset_prod Finset.univ fun j _ => ?_
      unfold factor
      refine continuousOn_const.add ?_
      refine (continuousOn_const.mul (continuous_apply (neighbor w c j)).continuousOn).div ?_ ?_
      · refine continuousOn_const.add ((continuousOn_const.mul
          (continuousOn_const.sub (continuous_apply (c.1, !c.2)).continuousOn)).mul
          (continuousOn_const.sub (continuous_apply (neighbor w c j)).continuousOn))
      · intro u hu
        have h1 : 0 ≤ 1 - u (c.1, !c.2) := sub_nonneg.mpr (hu.2 _)
        have h2 : 0 ≤ 1 - u (neighbor w c j) := sub_nonneg.mpr (hu.2 _)
        have ha : 0 ≤ strength (w c.1 j) := strength_nonneg _
        positivity
    · intro u hu
      exact (lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w c hu)).ne'
  · intro u hu
    have hp : 0 < ∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
      lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w c hu)
    have hexp : 0 < Real.exp (-bias w θ c) := Real.exp_pos _
    positivity

private lemma isCompact_box (n : ℕ) : IsCompact (box n) := by
  have heq : box n = Set.pi Set.univ fun _ : Site n => Icc (0 : ℝ) 1 := by
    ext u
    simp [box, mem_Icc, Pi.le_def]
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma zero_mem_box (n : ℕ) : (0 : State n) ∈ box n :=
  ⟨fun _ => le_rfl, fun _ => zero_le_one⟩

private noncomputable def lfp {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) : State n :=
  fun c => ⨆ k : ℕ, (step w θ)^[k] 0 c

private lemma seq_mem_box {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ∀ k : ℕ, (step w θ)^[k] 0 ∈ box n
  | 0 => zero_mem_box n
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact step_mem_box w θ (seq_mem_box w θ k)

private lemma seq_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    Monotone (fun k : ℕ => (step w θ)^[k] 0) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero =>
    change 0 ≤ step w θ 0
    exact (step_mem_box w θ (zero_mem_box n)).1
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_mono w θ (seq_mem_box w θ k) (seq_mem_box w θ (k + 1)) ih

private lemma seq_tendsto_lfp {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    Tendsto (fun k : ℕ => (step w θ)^[k] 0) atTop (𝓝 (lfp w θ)) := by
  rw [tendsto_pi_nhds]
  intro c
  refine tendsto_atTop_ciSup (fun k₁ k₂ hk => seq_mono w θ hk c) ?_
  exact ⟨1, fun _ ⟨k, hk⟩ => hk ▸ (seq_mem_box w θ k).2 c⟩

private lemma lfp_mem_box {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    lfp w θ ∈ box n :=
  isClosed_Icc.mem_of_tendsto (seq_tendsto_lfp w θ)
    (Eventually.of_forall (seq_mem_box w θ))

private lemma lfp_fixed {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    step w θ (lfp w θ) = lfp w θ := by
  have h1 : Tendsto (fun k : ℕ => step w θ ((step w θ)^[k] 0)) atTop
      (𝓝 (step w θ (lfp w θ))) := by
    have hcont := (continuousOn_step w θ).continuousWithinAt (lfp_mem_box w θ)
    refine hcont.tendsto.comp ?_
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (seq_tendsto_lfp w θ) (Eventually.of_forall (seq_mem_box w θ))
  have h2 : Tendsto (fun k : ℕ => step w θ ((step w θ)^[k] 0)) atTop (𝓝 (lfp w θ)) := by
    have hshift : (fun k : ℕ => step w θ ((step w θ)^[k] 0)) =
        (fun k : ℕ => (step w θ)^[k + 1] 0) := by
      ext k c
      rw [Function.iterate_succ_apply']
    rw [hshift]
    exact (tendsto_add_atTop_iff_nat 1).mpr (seq_tendsto_lfp w θ)
  exact tendsto_nhds_unique h1 h2

private lemma lfp_least {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {v : State n} (hv : v ∈ box n) (hfix : step w θ v = v) :
    lfp w θ ≤ v := by
  intro c
  refine ciSup_le fun k => ?_
  have hle : (step w θ)^[k] 0 ≤ v := by
    induction k with
    | zero => exact hv.1
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hfix]
      exact step_mono w θ (seq_mem_box w θ k) hv ih
  exact hle c

private def upd {n : ℕ} (F : State n → State n) (i : Fin n) (v : State n) : State n :=
  fun c => if c.1 = i then F v c else v c

private def sweepAux {n : ℕ} (F : State n → State n) (l : List (Fin n)) (u : State n) :
    State n :=
  l.foldl (fun v i => upd F i v) u

private lemma upd_mem_box {n : ℕ} {w : Fin n → Fin n → ℝ} {θ : Fin n → ℝ}
    (i : Fin n) {v : State n} (hv : v ∈ box n) :
    upd (step w θ) i v ∈ box n := by
  have hF := step_mem_box w θ hv
  refine ⟨fun c => ?_, fun c => ?_⟩
  · dsimp only [upd]
    split_ifs <;> [exact hF.1 c; exact hv.1 c]
  · dsimp only [upd]
    split_ifs <;> [exact hF.2 c; exact hv.2 c]

private lemma upd_le_lfp {n : ℕ} {w : Fin n → Fin n → ℝ} {θ : Fin n → ℝ}
    (i : Fin n) {v : State n} (hv : v ∈ box n) (hle : v ≤ lfp w θ) :
    upd (step w θ) i v ≤ lfp w θ := by
  intro c
  dsimp only [upd]
  split_ifs
  · calc step w θ v c ≤ step w θ (lfp w θ) c :=
        step_mono w θ hv (lfp_mem_box w θ) hle c
      _ = lfp w θ c := by rw [lfp_fixed]
  · exact hle c

private lemma sweepAux_mem_box_and_le_lfp {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    (l : List (Fin n)) {u : State n} (hu : u ∈ box n) (hle : u ≤ lfp w θ) :
    sweepAux (step w θ) l u ∈ box n ∧ sweepAux (step w θ) l u ≤ lfp w θ := by
  induction l generalizing u with
  | nil => exact ⟨hu, hle⟩
  | cons i ls ih =>
    exact ih (upd_mem_box i hu) (upd_le_lfp i hu hle)

private lemma sweep_iter_mem_and_le_lfp {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    (k : ℕ) :
    (sweep (step w θ))^[k] 0 ∈ box n ∧ (sweep (step w θ))^[k] 0 ≤ lfp w θ := by
  induction k with
  | zero => exact ⟨zero_mem_box n, (lfp_mem_box w θ).1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact sweepAux_mem_box_and_le_lfp w θ (List.finRange n) ih.1 ih.2

private lemma sweepAux_not_mem {n : ℕ} (F : State n → State n) (l : List (Fin n))
    (u : State n) {c : Site n} (hc : c.1 ∉ l) :
    sweepAux F l u c = u c := by
  induction l generalizing u with
  | nil => rfl
  | cons i ls ih =>
    simp only [List.mem_cons, not_or] at hc
    change sweepAux F ls (upd F i u) c = u c
    rw [ih _ hc.2]
    simp [upd, hc.1]

private lemma sweepAux_mono_props {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    (l : List (Fin n)) {u : State n} (hu : u ∈ box n) (hle : u ≤ step w θ u) :
    u ≤ sweepAux (step w θ) l u ∧
    sweepAux (step w θ) l u ≤ step w θ (sweepAux (step w θ) l u) ∧
    (∀ c : Site n, c.1 ∈ l → step w θ u c ≤ sweepAux (step w θ) l u c) := by
  induction l generalizing u with
  | nil =>
    refine ⟨le_rfl, hle, fun c hc => by simp at hc⟩
  | cons i ls ih =>
    let u₁ := upd (step w θ) i u
    have hu₁_box : u₁ ∈ box n := upd_mem_box i hu
    have hu_le_u₁ : u ≤ u₁ := by
      intro c
      dsimp only [u₁, upd]
      split_ifs
      · exact hle c
      · exact le_rfl
    have hFu_le_Fu₁ : step w θ u ≤ step w θ u₁ :=
      step_mono w θ hu hu₁_box hu_le_u₁
    have hu₁_le_Fu₁ : u₁ ≤ step w θ u₁ := by
      intro c
      exact le_trans (by
        dsimp only [u₁, upd]
        split_ifs
        · exact le_rfl
        · exact hle c) (hFu_le_Fu₁ c)
    obtain ⟨h1, h2, h3⟩ := ih hu₁_box hu₁_le_Fu₁
    refine ⟨le_trans hu_le_u₁ h1, h2, fun c hc => ?_⟩
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · by_cases hls : c.1 ∈ ls
      · exact le_trans (hFu_le_Fu₁ c) (h3 c hls)
      · change step w θ u c ≤ sweepAux (step w θ) ls u₁ c
        rw [sweepAux_not_mem (step w θ) ls u₁ hls]
        simp [u₁, upd]
    · exact le_trans (hFu_le_Fu₁ c) (h3 c hmem)

private lemma sweep_iter_le_step {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (k : ℕ) :
    (sweep (step w θ))^[k] 0 ≤ step w θ ((sweep (step w θ))^[k] 0) := by
  induction k with
  | zero => exact (step_mem_box w θ (zero_mem_box n)).1
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (sweepAux_mono_props w θ (List.finRange n)
      (sweep_iter_mem_and_le_lfp w θ k).1 ih).2.1

private lemma sweep_iter_props {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (k : ℕ) :
    (sweep (step w θ))^[k] 0 ≤ step w θ ((sweep (step w θ))^[k] 0) ∧
    step w θ ((sweep (step w θ))^[k] 0) ≤ (sweep (step w θ))^[k + 1] 0 ∧
    (sweep (step w θ))^[k] 0 ≤ (sweep (step w θ))^[k + 1] 0 := by
  have hle := sweep_iter_le_step w θ k
  obtain ⟨h1, _, h3⟩ := sweepAux_mono_props w θ (List.finRange n)
    (sweep_iter_mem_and_le_lfp w θ k).1 hle
  rw [Function.iterate_succ_apply' (sweep (step w θ)) k]
  exact ⟨hle, fun c => h3 c (List.mem_finRange c.1), h1⟩

private lemma sweep_iter_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    Monotone (fun k : ℕ => (sweep (step w θ))^[k] 0) :=
  monotone_nat_of_le_succ fun k => (sweep_iter_props w θ k).2.2

private lemma exists_certificate {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, certificate (step w θ) ε κ := by
  let F := step w θ
  let p := lfp w θ
  let K : Set (State n) := {z ∈ box n | z ≤ F z ∧ ∃ i : Site n, ε ≤ p i - z i}
  by_cases hne : K.Nonempty
  · have hK_closed : IsClosed K := by
      have h1 : IsClosed {z ∈ box n | z ≤ F z} := by
        have hsub : {z ∈ box n | z ≤ F z} =
            box n ∩ (box n ∩ (fun z => F z - z) ⁻¹' Ici 0) := by
          ext z
          simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ici, Pi.le_def,
            Pi.sub_apply, Pi.zero_apply, sub_nonneg]
          tauto
        rw [hsub]
        refine isClosed_Icc.inter ?_
        exact ((continuousOn_step w θ).sub continuousOn_id).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      have h2 : IsClosed {z : State n | ∃ i : Site n, ε ≤ p i - z i} := by
        have hu : {z : State n | ∃ i : Site n, ε ≤ p i - z i} =
            ⋃ i : Site n, {z : State n | ε ≤ p i - z i} := by
          ext z; simp
        rw [hu]
        refine isClosed_iUnion_of_finite fun i => ?_
        exact isClosed_Ici.preimage (continuous_const.sub (continuous_apply i))
      have hKeq : K = {z ∈ box n | z ≤ F z} ∩ {z | ∃ i : Site n, ε ≤ p i - z i} := by
        ext z; simp [K]; tauto
      rw [hKeq]
      exact h1.inter h2
    have hK_compact : IsCompact K :=
      (isCompact_box n).of_isClosed_subset hK_closed fun z hz => hz.1
    let g : State n → ℝ := fun z => ∑ i, (F z i - z i)
    have hg_cont : ContinuousOn g K := by
      refine continuousOn_finset_sum Finset.univ fun i _ => ?_
      exact ((continuous_apply i).comp_continuousOn
        ((continuousOn_step w θ).mono fun z hz => hz.1)).sub
        (continuous_apply i).continuousOn
    obtain ⟨z₀, hz₀, hmin⟩ := hK_compact.exists_isMinOn hne hg_cont
    have hg_pos : 0 < g z₀ := by
      have hnn : 0 ≤ g z₀ := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hz₀.2.1 i)
      refine lt_of_le_of_ne hnn ?_
      intro hzero
      have hfix : F z₀ = z₀ := by
        ext i
        have hi : F z₀ i - z₀ i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            sub_nonneg.mpr (hz₀.2.1 j)).mp hzero.symm i (Finset.mem_univ i)
        linarith
      have hp_le : p ≤ z₀ := lfp_least w θ hz₀.1 hfix
      obtain ⟨i, hi⟩ := hz₀.2.2
      linarith [hp_le i]
    refine ⟨g z₀, hg_pos, fun z hz hle hfixed => ?_⟩
    obtain ⟨i, hi⟩ := hfixed p (lfp_mem_box w θ) (lfp_fixed w θ)
    exact hmin ⟨hz, hle, i, hi⟩
  · refine ⟨1, zero_lt_one, fun z hz hle hfixed => ?_⟩
    exfalso
    apply hne
    obtain ⟨i, hi⟩ := hfixed p (lfp_mem_box w θ) (lfp_fixed w θ)
    exact ⟨z, hz, hle, i, hi⟩

private lemma certificate_convergence {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hcert : certificate (step w θ) ε κ)
    {k : ℕ} (hkn : 2 * (n : ℝ) < (k : ℝ) * κ) :
    ∀ i : Site n, lfp w θ i - (sweep (step w θ))^[k] 0 i < ε := by
  intro i₀
  by_contra hnot
  push_neg at hnot
  let F := step w θ
  let u := fun j : ℕ => (sweep F)^[j] 0
  have hstep_gain : ∀ j < k, κ ≤ ∑ i, u (j + 1) i - ∑ i, u j i := by
    intro j hj
    have hj_le : u j ≤ u k := sweep_iter_mono w θ hj.le
    have hcert_j : κ ≤ ∑ i, (F (u j) i - u j i) := by
      refine hcert (u j) (sweep_iter_mem_and_le_lfp w θ j).1 (sweep_iter_props w θ j).1 ?_
      intro q hq hfix
      refine ⟨i₀, ?_⟩
      have hpq : lfp w θ ≤ q := lfp_least w θ hq hfix
      linarith [hpq i₀, hj_le i₀]
    have hle_sum : ∑ i, (F (u j) i - u j i) ≤ ∑ i, u (j + 1) i - ∑ i, u j i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      linarith [(sweep_iter_props w θ j).2.1 i]
    exact le_trans hcert_j hle_sum
  have hsum_k : (k : ℝ) * κ ≤ ∑ j ∈ Finset.range k, (∑ i, u (j + 1) i - ∑ i, u j i) := by
    calc (k : ℝ) * κ = ∑ _j ∈ Finset.range k, κ := by simp
      _ ≤ ∑ j ∈ Finset.range k, (∑ i, u (j + 1) i - ∑ i, u j i) :=
          Finset.sum_le_sum fun j hj => hstep_gain j (Finset.mem_range.mp hj)
  rw [Finset.sum_range_sub (fun j => ∑ i, u j i) k] at hsum_k
  have hu0 : ∑ i, u 0 i = 0 := by simp [u]
  have huk : ∑ i, u k i ≤ 2 * (n : ℝ) := by
    calc ∑ i : Site n, u k i ≤ ∑ _i : Site n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (sweep_iter_mem_and_le_lfp w θ k).1.2 i
      _ = 2 * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
          ring
  linarith

private lemma sigmoid_lip {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (1 + Real.exp (-t₂))⁻¹ - (1 + Real.exp (-t₁))⁻¹ ≤ (t₂ - t₁) / 4 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · let σ : ℝ → ℝ := fun t => (1 + Real.exp (-t))⁻¹
    have hderiv : ∀ t : ℝ, HasDerivAt σ (σ t * (1 - σ t)) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (0 + Real.exp (-t) * -1) t :=
        (hasDerivAt_const t (1 : ℝ)).add
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
      rw [zero_add, mul_neg_one] at h1
      have hne : 1 + Real.exp (-t) ≠ 0 := (by positivity : 0 < 1 + Real.exp (-t)).ne'
      have h2 := h1.inv hne
      have hderiv_eq : -(-Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2 = σ t * (1 - σ t) := by
        dsimp only [σ]
        field_simp [hne]
        ring
      rw [hderiv_eq] at h2
      exact h2
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope σ (fun t => σ t * (1 - σ t)) hlt
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t)
    have hbound : σ c * (1 - σ c) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (2 * σ c - 1)]
    have hpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have hdiv : (σ t₂ - σ t₁) / (t₂ - t₁) ≤ 1 / 4 := hc ▸ hbound
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)] at hdiv
    linarith

private lemma log_factor_diff {a v₁ v₂ z₁ z₂ Δ : ℝ} (ha : 0 ≤ a)
    (hv₁ : v₁ ∈ Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Icc (0 : ℝ) 1)
    (hz₁ : z₁ ∈ Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Icc (0 : ℝ) 1)
    (hv : v₁ ≤ v₂) (hz : z₁ ≤ z₂)
    (hΔv : v₂ - v₁ ≤ Δ) (hΔz : z₂ - z₁ ≤ Δ) (hΔ : 0 ≤ Δ) :
    Real.log (factor a v₂ z₂) - Real.log (factor a v₁ z₁) ≤ (a + 2 * a ^ 2) * Δ := by
  have hf₁₁ : 1 ≤ factor a v₁ z₁ := factor_ge_one ha hv₁ hz₁
  have hf₁₂ : 1 ≤ factor a v₁ z₂ := factor_ge_one ha hv₁ hz₂
  have hf₂₂ : 1 ≤ factor a v₂ z₂ := factor_ge_one ha hv₂ hz₂
  have hlog₁ : Real.log (factor a v₁ z₂) - Real.log (factor a v₁ z₁) ≤ a * Δ := by
    have hpos : 0 < factor a v₁ z₂ / factor a v₁ z₁ := by positivity
    rw [← Real.log_div (by positivity) (by positivity)]
    refine le_trans (Real.log_le_sub_one_of_pos hpos) ?_
    have hD₁ : 0 < 1 + a * (1 - v₁) * (1 - z₁) := by
      have : 0 ≤ 1 - v₁ := sub_nonneg.mpr hv₁.2
      have : 0 ≤ 1 - z₁ := sub_nonneg.mpr hz₁.2
      positivity
    have hD₂ : 0 < 1 + a * (1 - v₁) * (1 - z₂) := by
      have : 0 ≤ 1 - v₁ := sub_nonneg.mpr hv₁.2
      have : 0 ≤ 1 - z₂ := sub_nonneg.mpr hz₂.2
      positivity
    have hN₁ : 1 + a * (1 - v₁) ≤ 1 + a * (1 - v₁) * (1 - z₁) + a * z₁ := by
      have : 0 ≤ a * v₁ * z₁ := mul_nonneg (mul_nonneg ha hv₁.1) hz₁.1
      nlinarith
    have hD₂_ge : 1 ≤ 1 + a * (1 - v₁) * (1 - z₂) := by
      have : 0 ≤ 1 - v₁ := sub_nonneg.mpr hv₁.2
      have : 0 ≤ 1 - z₂ := sub_nonneg.mpr hz₂.2
      have : 0 ≤ a * (1 - v₁) * (1 - z₂) := by positivity
      linarith
    have hN₁_pos : 0 < 1 + a * (1 - v₁) * (1 - z₁) + a * z₁ := by
      have : 0 ≤ a * (1 - v₁) := mul_nonneg ha (sub_nonneg.mpr hv₁.2)
      linarith
    have heq : factor a v₁ z₂ / factor a v₁ z₁ - 1 =
        a * (z₂ - z₁) * (1 + a * (1 - v₁)) /
          ((1 + a * (1 - v₁) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₁) + a * z₁)) := by
      have hf₁₁_ne : factor a v₁ z₁ ≠ 0 := (lt_of_lt_of_le zero_lt_one hf₁₁).ne'
      unfold factor at hf₁₁_ne ⊢
      field_simp [hD₁.ne', hD₂.ne', hN₁_pos.ne']
      ring
    rw [heq]
    have h1 : 1 + a * (1 - v₁) ≤
        (1 + a * (1 - v₁) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₁) + a * z₁) := by
      have hv₁_nn : 0 ≤ 1 - v₁ := sub_nonneg.mpr hv₁.2
      calc 1 + a * (1 - v₁) = 1 * (1 + a * (1 - v₁)) := (one_mul _).symm
        _ ≤ (1 + a * (1 - v₁) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₁) + a * z₁) :=
            mul_le_mul hD₂_ge hN₁ (by positivity) hD₂.le
    have hnum_nn : 0 ≤ a * (z₂ - z₁) := mul_nonneg ha (sub_nonneg.mpr hz)
    have hfrac1 : a * (z₂ - z₁) * (1 + a * (1 - v₁)) ≤
        a * (z₂ - z₁) * ((1 + a * (1 - v₁) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₁) + a * z₁)) :=
      mul_le_mul_of_nonneg_left h1 hnum_nn
    have hden_pos : 0 < (1 + a * (1 - v₁) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₁) + a * z₁) :=
      mul_pos hD₂ hN₁_pos
    calc a * (z₂ - z₁) * (1 + a * (1 - v₁)) /
          ((1 + a * (1 - v₁) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₁) + a * z₁))
        ≤ a * (z₂ - z₁) := (div_le_iff₀ hden_pos).mpr hfrac1
      _ ≤ a * Δ := mul_le_mul_of_nonneg_left hΔz ha
  have hlog₂ : Real.log (factor a v₂ z₂) - Real.log (factor a v₁ z₂) ≤ 2 * a ^ 2 * Δ := by
    have hpos : 0 < factor a v₂ z₂ / factor a v₁ z₂ := by positivity
    rw [← Real.log_div (by positivity) (by positivity)]
    refine le_trans (Real.log_le_sub_one_of_pos hpos) ?_
    have hdiff_le : factor a v₂ z₂ / factor a v₁ z₂ - 1 ≤ factor a v₂ z₂ - factor a v₁ z₂ := by
      have hf_ge : factor a v₁ z₂ ≤ factor a v₂ z₂ :=
        factor_mono ha hv₁ hv₂ hz₂ hz₂ hv le_rfl
      have : 0 ≤ factor a v₂ z₂ - factor a v₁ z₂ := sub_nonneg.mpr hf_ge
      rw [div_sub_one (by linarith)]
      exact div_le_self this hf₁₂
    have hD₁ : 0 < 1 + a * (1 - v₁) * (1 - z₂) := by
      have : 0 ≤ 1 - v₁ := sub_nonneg.mpr hv₁.2
      have : 0 ≤ 1 - z₂ := sub_nonneg.mpr hz₂.2
      positivity
    have hD₂ : 0 < 1 + a * (1 - v₂) * (1 - z₂) := by
      have : 0 ≤ 1 - v₂ := sub_nonneg.mpr hv₂.2
      have : 0 ≤ 1 - z₂ := sub_nonneg.mpr hz₂.2
      positivity
    have hD₁_ge : 1 ≤ 1 + a * (1 - v₁) * (1 - z₂) := by
      have : 0 ≤ 1 - v₁ := sub_nonneg.mpr hv₁.2
      have : 0 ≤ 1 - z₂ := sub_nonneg.mpr hz₂.2
      have : 0 ≤ a * (1 - v₁) * (1 - z₂) := by positivity
      linarith
    have hD₂_ge : 1 ≤ 1 + a * (1 - v₂) * (1 - z₂) := by
      have : 0 ≤ 1 - v₂ := sub_nonneg.mpr hv₂.2
      have : 0 ≤ 1 - z₂ := sub_nonneg.mpr hz₂.2
      have : 0 ≤ a * (1 - v₂) * (1 - z₂) := by positivity
      linarith
    have heq : factor a v₂ z₂ - factor a v₁ z₂ =
        a ^ 2 * z₂ * (1 - z₂) * (v₂ - v₁) /
          ((1 + a * (1 - v₂) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₂))) := by
      set D₁ := 1 + a * (1 - v₁) * (1 - z₂)
      set D₂ := 1 + a * (1 - v₂) * (1 - z₂)
      have hD₁_ne : D₁ ≠ 0 := hD₁.ne'
      have hD₂_ne : D₂ ≠ 0 := hD₂.ne'
      change (1 + a * z₂ / D₂) - (1 + a * z₂ / D₁) =
        a ^ 2 * z₂ * (1 - z₂) * (v₂ - v₁) / (D₂ * D₁)
      field_simp [hD₁_ne, hD₂_ne]
      dsimp only [D₁, D₂]
      ring
    have hz_prod : z₂ * (1 - z₂) ≤ 1 := by
      have : 1 - z₂ ≤ 1 := by linarith [hz₂.1]
      nlinarith [hz₂.1, hz₂.2]
    have hnum_le : a ^ 2 * z₂ * (1 - z₂) * (v₂ - v₁) ≤ 2 * a ^ 2 * Δ := by
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      have hz2_nn : 0 ≤ z₂ * (1 - z₂) := mul_nonneg hz₂.1 (sub_nonneg.mpr hz₂.2)
      calc a ^ 2 * z₂ * (1 - z₂) * (v₂ - v₁)
          = a ^ 2 * (z₂ * (1 - z₂)) * (v₂ - v₁) := by ring
        _ ≤ a ^ 2 * 1 * Δ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz_prod ha2) hΔv (sub_nonneg.mpr hv)
              (by positivity)
        _ = a ^ 2 * Δ := by ring
        _ ≤ 2 * a ^ 2 * Δ := by nlinarith [mul_nonneg ha2 hΔ]
    have hden_ge : 1 ≤ (1 + a * (1 - v₂) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₂)) := by
      nlinarith [hD₁_ge, hD₂_ge]
    calc factor a v₂ z₂ / factor a v₁ z₂ - 1
        ≤ factor a v₂ z₂ - factor a v₁ z₂ := hdiff_le
      _ = a ^ 2 * z₂ * (1 - z₂) * (v₂ - v₁) /
            ((1 + a * (1 - v₂) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₂))) := heq
      _ ≤ a ^ 2 * z₂ * (1 - z₂) * (v₂ - v₁) :=
          div_le_self (by
            have : 0 ≤ z₂ := hz₂.1
            have : 0 ≤ 1 - z₂ := sub_nonneg.mpr hz₂.2
            have : 0 ≤ v₂ - v₁ := sub_nonneg.mpr hv
            positivity) hden_ge
      _ ≤ 2 * a ^ 2 * Δ := hnum_le
  linarith

private lemma step_contraction {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u : State n} (hu : u ∈ box n) (hle : u ≤ lfp w θ)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hdiff : ∀ c, lfp w θ c - u c ≤ Δ) :
    ∀ c : Site n, lfp w θ c - step w θ u c ≤ rowSlope w c.1 * Δ := by
  intro c
  let p := lfp w θ
  have hp_box := lfp_mem_box w θ
  have hstep_eq : ∀ s ∈ box n, step w θ s c =
      (1 + Real.exp (-(bias w θ c + ∑ j, Real.log
        (factor (strength (w c.1 j)) (s (c.1, !c.2)) (s (neighbor w c j))))))⁻¹ := by
    intro s hs
    unfold step
    have hpos : ∀ j, 0 < factor (strength (w c.1 j)) (s (c.1, !c.2)) (s (neighbor w c j)) :=
      fun j => lt_of_lt_of_le zero_lt_one
        (factor_ge_one (strength_nonneg _) ⟨hs.1 _, hs.2 _⟩ ⟨hs.1 _, hs.2 _⟩)
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_sum]
    have hprod : ∏ j, Real.exp (Real.log
        (factor (strength (w c.1 j)) (s (c.1, !c.2)) (s (neighbor w c j)))) =
        ∏ j, factor (strength (w c.1 j)) (s (c.1, !c.2)) (s (neighbor w c j)) :=
      Finset.prod_congr rfl fun j _ => Real.exp_log (hpos j)
    rw [hprod, div_eq_mul_inv]
  have hFp : p c = step w θ p c := congrFun (lfp_fixed w θ).symm c
  change p c - step w θ u c ≤ rowSlope w c.1 * Δ
  rw [hFp, hstep_eq p hp_box, hstep_eq u hu]
  let t₁ := bias w θ c + ∑ j, Real.log
    (factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)))
  let t₂ := bias w θ c + ∑ j, Real.log
    (factor (strength (w c.1 j)) (p (c.1, !c.2)) (p (neighbor w c j)))
  have ht : t₁ ≤ t₂ := by
    refine add_le_add_right (Finset.sum_le_sum fun j _ => Real.log_le_log ?_ ?_) _
    · exact lt_of_lt_of_le zero_lt_one
        (factor_ge_one (strength_nonneg _) ⟨hu.1 _, hu.2 _⟩ ⟨hu.1 _, hu.2 _⟩)
    · exact factor_mono (strength_nonneg _) ⟨hu.1 _, hu.2 _⟩ ⟨hp_box.1 _, hp_box.2 _⟩
        ⟨hu.1 _, hu.2 _⟩ ⟨hp_box.1 _, hp_box.2 _⟩ (hle _) (hle _)
  have hlip := sigmoid_lip ht
  have htdiff : t₂ - t₁ ≤ (∑ j, (strength (w c.1 j) + 2 * (strength (w c.1 j)) ^ 2)) * Δ := by
    have heq : t₂ - t₁ = ∑ j, (Real.log
        (factor (strength (w c.1 j)) (p (c.1, !c.2)) (p (neighbor w c j))) -
        Real.log (factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)))) := by
      dsimp only [t₁, t₂]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [heq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    exact log_factor_diff (strength_nonneg _) ⟨hu.1 _, hu.2 _⟩ ⟨hp_box.1 _, hp_box.2 _⟩
      ⟨hu.1 _, hu.2 _⟩ ⟨hp_box.1 _, hp_box.2 _⟩ (hle _) (hle _) (hdiff _) (hdiff _) hΔ
  calc (1 + Real.exp (-t₂))⁻¹ - (1 + Real.exp (-t₁))⁻¹
      ≤ (t₂ - t₁) / 4 := hlip
    _ ≤ (∑ j, (strength (w c.1 j) + 2 * (strength (w c.1 j)) ^ 2)) * Δ / 4 :=
        div_le_div_of_nonneg_right htdiff (by norm_num)
    _ = rowSlope w c.1 * Δ := by
        unfold rowSlope
        ring

private lemma sweepAux_contraction {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hrow : ∀ i, rowSlope w i ≤ q)
    (l : List (Fin n)) {u : State n} (hu : u ∈ box n) (hle : u ≤ lfp w θ)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hdiff : ∀ c, lfp w θ c - u c ≤ Δ) :
    (∀ c, lfp w θ c - sweepAux (step w θ) l u c ≤ Δ) ∧
    (∀ c, c.1 ∈ l → lfp w θ c - sweepAux (step w θ) l u c ≤ q * Δ) := by
  induction l generalizing u with
  | nil => exact ⟨hdiff, fun c hc => by simp at hc⟩
  | cons i ls ih =>
    let u₁ := upd (step w θ) i u
    have hu₁_box : u₁ ∈ box n := upd_mem_box i hu
    have hu₁_le : u₁ ≤ lfp w θ := upd_le_lfp i hu hle
    have hdiff₁ : ∀ c, lfp w θ c - u₁ c ≤ Δ := by
      intro c
      dsimp only [u₁, upd]
      split_ifs
      · calc lfp w θ c - step w θ u c ≤ rowSlope w c.1 * Δ :=
            step_contraction w θ hu hle hΔ hdiff c
          _ ≤ q * Δ := mul_le_mul_of_nonneg_right (hrow c.1) hΔ
          _ ≤ 1 * Δ := mul_le_mul_of_nonneg_right hq1.le hΔ
          _ = Δ := one_mul Δ
      · exact hdiff c
    obtain ⟨h1, h2⟩ := ih hu₁_box hu₁_le hdiff₁
    refine ⟨h1, fun c hc => ?_⟩
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · by_cases hls : c.1 ∈ ls
      · exact h2 c hls
      · change lfp w θ c - sweepAux (step w θ) ls u₁ c ≤ q * Δ
        rw [sweepAux_not_mem (step w θ) ls u₁ hls]
        simp only [u₁, upd, if_pos rfl]
        calc lfp w θ c - step w θ u c ≤ rowSlope w c.1 * Δ :=
            step_contraction w θ hu hle hΔ hdiff c
          _ ≤ q * Δ := mul_le_mul_of_nonneg_right (hrow c.1) hΔ
    · exact h2 c hmem

private lemma geometric_bound {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hrow : ∀ i, rowSlope w i ≤ q) :
    ∀ (k : ℕ) (i : Site n), lfp w θ i - (sweep (step w θ))^[k] 0 i ≤ q ^ k := by
  intro k
  induction k with
  | zero =>
    intro i
    simp only [Function.iterate_zero, id_eq, Pi.zero_apply, sub_zero, pow_zero]
    exact (lfp_mem_box w θ).2 i
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have hmem := sweep_iter_mem_and_le_lfp w θ k
    have hcon := sweepAux_contraction w θ hq0 hq1 hrow (List.finRange n)
      hmem.1 hmem.2 (pow_nonneg hq0 k) ih
    intro i
    rw [mul_comm]
    exact hcon.2 i (List.mem_finRange i.1)

end MO120602Proof

theorem OMA.solution : type_of% @OMA.S_mo_120602.main := by
  intro n w θ
  refine ⟨MO120602Proof.lfp w θ, MO120602Proof.lfp_mem_box w θ,
    MO120602Proof.lfp_fixed w θ,
    fun v hv hfix => MO120602Proof.lfp_least w θ hv hfix,
    fun k => (MO120602Proof.sweep_iter_mem_and_le_lfp w θ k).2,
    fun ε hε => MO120602Proof.exists_certificate w θ hε,
    fun ε κ hε hκ hcert k hkn i => MO120602Proof.certificate_convergence w θ hε hκ hcert hkn i,
    fun q hq0 hq1 hrow k i => MO120602Proof.geometric_bound w θ hq0 hq1 hrow k i⟩
