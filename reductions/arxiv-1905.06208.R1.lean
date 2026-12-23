-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_1905_06208

/-!
# Boundary Discharge and Resolved-Class Reduction for Learned-Miller–Thomas (arXiv:1905.06208)

Reduction of `OMA.S_arxiv_1905_06208.main` (Conjecture 1 of Learned-Miller and Thomas 2019,
arXiv:1905.06208: coverage of the upper confidence bound for bounded random variables on `[0, 1]`).

We first establish foundational properties of `ordered`, `inducedMean`, `uniformLaw`, and
`upperBound`, and discharge both boundary confidence levels unconditionally:
- `α = 1`: trivial since `ENNReal.ofReal (1 - 1) = 0`.
- `α = 0`: for every `n > 0` and every `x ∈ [0, 1]^n`, `upperBound n 0 x = 1`, so every
  probability measure `ν` supported on `[0, 1]` achieves coverage `1 = ENNReal.ofReal (1 - 0)`.

We then split the open confidence regime `α ∈ (0, 1)` along the classical resolved regimes
established in Learned-Miller and Thomas (2019):
- `H1`: `n = 1` (arbitrary `ν` on `[0, 1]`), OR Bernoulli (`{0, 1}`-supported) measures for all
  `n ≥ 1`, OR Dirac point-mass measures for all `n ≥ 1`.
- `H2`: the remaining open conjecture for `n ≥ 2` and non-Bernoulli, non-Dirac probability
  measures on `[0, 1]`.
-/

namespace OMA.R_arxiv_1905_06208_R1

open MeasureTheory
open scoped BigOperators

/-! ### Foundational properties of `ordered`, `inducedMean`, and `uniformLaw` -/

lemma ordered_perm (n : ℕ) (x : Fin n → ℝ) :
    (OMA.S_arxiv_1905_06208.ordered n x).Perm (List.ofFn x) := by
  classical
  simpa only [OMA.S_arxiv_1905_06208.ordered] using
    List.mergeSort_perm (List.ofFn x) (fun a b : ℝ => decide (a ≤ b))

lemma ordered_length (n : ℕ) (x : Fin n → ℝ) :
    (OMA.S_arxiv_1905_06208.ordered n x).length = n := by
  rw [(ordered_perm n x).length_eq, List.length_ofFn]

lemma ordered_pairwise (n : ℕ) (x : Fin n → ℝ) :
    (OMA.S_arxiv_1905_06208.ordered n x).Pairwise (· ≤ ·) := by
  classical
  have h := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (by intro a b; rcases le_total a b with h | h <;> simp [h])
    (List.ofFn x)
  exact h.imp (by intro a b hab; exact of_decide_eq_true hab)

lemma mem_ordered_iff (n : ℕ) (x : Fin n → ℝ) (r : ℝ) :
    r ∈ OMA.S_arxiv_1905_06208.ordered n x ↔ ∃ i : Fin n, x i = r := by
  rw [(ordered_perm n x).mem_iff, List.mem_ofFn]

lemma ordered_mem_Icc {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ OMA.S_arxiv_1905_06208.ordered n x) :
    r ∈ Set.Icc (0 : ℝ) 1 := by
  rcases (mem_ordered_iff n x r).mp hr with ⟨i, rfl⟩
  exact hx i

lemma ordered_getD_eq_getElem (n : ℕ) (x : Fin n → ℝ) (i : Fin n) (d : ℝ) :
    (OMA.S_arxiv_1905_06208.ordered n x)[i.val]?.getD d =
      (OMA.S_arxiv_1905_06208.ordered n x)[i.val]'(by rw [ordered_length]; exact i.isLt) := by
  have hi : i.val < (OMA.S_arxiv_1905_06208.ordered n x).length := by
    rw [ordered_length]
    exact i.isLt
  simp [List.getElem?_eq_getElem hi]

lemma ordered_step_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) :
    0 ≤ (OMA.S_arxiv_1905_06208.ordered n x)[i.val + 1]?.getD 1 -
        (OMA.S_arxiv_1905_06208.ordered n x)[i.val]?.getD 0 := by
  have hlen : (OMA.S_arxiv_1905_06208.ordered n x).length = n := ordered_length n x
  have hi : i.val < (OMA.S_arxiv_1905_06208.ordered n x).length := by omega
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  by_cases h1 : i.val + 1 < n
  · have hi1 : i.val + 1 < (OMA.S_arxiv_1905_06208.ordered n x).length := by omega
    rw [List.getElem?_eq_getElem hi1, Option.getD_some]
    have hle := List.pairwise_iff_getElem.mp (ordered_pairwise n x) i.val (i.val + 1) hi hi1
      (Nat.lt_succ_self i.val)
    linarith
  · have hi1 : (OMA.S_arxiv_1905_06208.ordered n x).length ≤ i.val + 1 := by omega
    rw [List.getElem?_eq_none hi1, Option.getD_none]
    have hmem := ordered_mem_Icc hx (List.getElem_mem hi)
    linarith [hmem.2]

lemma ordered_step_sum {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n,
      ((OMA.S_arxiv_1905_06208.ordered n x)[i.val + 1]?.getD 1 -
        (OMA.S_arxiv_1905_06208.ordered n x)[i.val]?.getD 0) =
    1 - (OMA.S_arxiv_1905_06208.ordered n x)[0]?.getD 0 := by
  let z := OMA.S_arxiv_1905_06208.ordered n x
  have hlen : z.length = n := ordered_length n x
  let f : ℕ → ℝ := fun k => if h : k < n then z[k]'(by omega) else 1
  have hterm : ∀ i : Fin n,
      z[i.val + 1]?.getD 1 - z[i.val]?.getD 0 = f (i.val + 1) - f i.val := by
    intro i
    have hi : i.val < z.length := by omega
    have hleft : z[i.val]?.getD 0 = f i.val := by
      simp [f, i.isLt, List.getElem?_eq_getElem hi]
    have hright : z[i.val + 1]?.getD 1 = f (i.val + 1) := by
      by_cases h1 : i.val + 1 < n
      · have hi1 : i.val + 1 < z.length := by omega
        simp [f, h1, List.getElem?_eq_getElem hi1]
      · have hi1 : z.length ≤ i.val + 1 := by omega
        simp [f, h1, List.getElem?_eq_none hi1]
    rw [hleft, hright]
  have hsum : ∑ i : Fin n, (z[i.val + 1]?.getD 1 - z[i.val]?.getD 0) =
      ∑ k ∈ Finset.range n, (f (k + 1) - f k) := by
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k) n]
  rw [hsum, Finset.sum_range_sub f n]
  have hfn : f n = 1 := by simp [f]
  have hf0 : f 0 = z[0]?.getD 0 := by
    have h0 : 0 < z.length := by omega
    simp [f, hn, List.getElem?_eq_getElem h0]
  rw [hfn, hf0]

lemma inducedMean_le_one {n : ℕ} {x u : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    OMA.S_arxiv_1905_06208.inducedMean n x u ≤ 1 := by
  unfold OMA.S_arxiv_1905_06208.inducedMean
  have hnonneg : 0 ≤ ∑ i : Fin n,
      (OMA.S_arxiv_1905_06208.ordered n u)[i.val]?.getD 0 *
        ((OMA.S_arxiv_1905_06208.ordered n x)[i.val + 1]?.getD 1 -
          (OMA.S_arxiv_1905_06208.ordered n x)[i.val]?.getD 0) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    have hv : 0 ≤ (OMA.S_arxiv_1905_06208.ordered n u)[i.val]?.getD 0 := by
      rw [ordered_getD_eq_getElem]
      exact (ordered_mem_Icc hu (List.getElem_mem _)).1
    exact mul_nonneg hv (ordered_step_nonneg hx i)
  linarith

lemma inducedMean_ge_of_upper {n : ℕ} (hn : 0 < n) {x u : Fin n → ℝ} {c : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hu : ∀ i, u i ≤ c) :
    1 - c * (1 - (OMA.S_arxiv_1905_06208.ordered n x)[0]?.getD 0) ≤
      OMA.S_arxiv_1905_06208.inducedMean n x u := by
  unfold OMA.S_arxiv_1905_06208.inducedMean
  have hsum_le :
      ∑ i : Fin n,
        (OMA.S_arxiv_1905_06208.ordered n u)[i.val]?.getD 0 *
          ((OMA.S_arxiv_1905_06208.ordered n x)[i.val + 1]?.getD 1 -
            (OMA.S_arxiv_1905_06208.ordered n x)[i.val]?.getD 0) ≤
      ∑ i : Fin n,
        c * ((OMA.S_arxiv_1905_06208.ordered n x)[i.val + 1]?.getD 1 -
          (OMA.S_arxiv_1905_06208.ordered n x)[i.val]?.getD 0) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hv : (OMA.S_arxiv_1905_06208.ordered n u)[i.val]?.getD 0 ≤ c := by
      rw [ordered_getD_eq_getElem]
      rcases (mem_ordered_iff n u _).mp (List.getElem_mem _) with ⟨j, hj⟩
      rw [← hj]
      exact hu j
    exact mul_le_mul_of_nonneg_right hv (ordered_step_nonneg hx i)
  rw [← Finset.mul_sum, ordered_step_sum hn x] at hsum_le
  linarith

lemma ordered_head_le_inducedMean {n : ℕ} (hn : 0 < n) {x u : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    (OMA.S_arxiv_1905_06208.ordered n x)[0]?.getD 0 ≤
      OMA.S_arxiv_1905_06208.inducedMean n x u := by
  have h := inducedMean_ge_of_upper hn hx (fun i => (hu i).2)
  linarith

lemma isProbabilityMeasure_uniformLaw :
    IsProbabilityMeasure OMA.S_arxiv_1905_06208.uniformLaw := by
  refine ⟨?_⟩
  simp [OMA.S_arxiv_1905_06208.uniformLaw, Real.volume_Icc]

lemma ae_mem_Icc_uniformLaw :
    ∀ᵐ t ∂OMA.S_arxiv_1905_06208.uniformLaw, t ∈ Set.Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

lemma ae_pi_of_ae {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {P : ℝ → Prop} (hP : ∀ᵐ t ∂ν, P t) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => ν)), ∀ i : Fin n, P (x i) := by
  rw [ae_all_iff]
  intro i
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae hP

lemma measure_eq_one_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {P : α → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    μ {x | P x} = 1 := by
  refine le_antisymm prob_le_one ?_
  calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
    _ ≤ μ {x | P x} := measure_mono_ae (by filter_upwards [hP] with x hx _; exact hx)

lemma upperBound_set_one_mem {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    (1 : ℝ) ∈ {y : ℝ | ENNReal.ofReal (1 - α) ≤
      (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
        {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y}} := by
  have : IsProbabilityMeasure OMA.S_arxiv_1905_06208.uniformLaw :=
    isProbabilityMeasure_uniformLaw
  have hae : ∀ᵐ u ∂(Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)),
      OMA.S_arxiv_1905_06208.inducedMean n x u ≤ 1 := by
    filter_upwards [ae_pi_of_ae (n := n) ae_mem_Icc_uniformLaw] with u hu
    exact inducedMean_le_one hx hu
  have hmeas : (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
      {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ 1} = 1 :=
    measure_eq_one_of_ae hae
  show ENNReal.ofReal (1 - α) ≤ _
  rw [hmeas]
  have hle : 1 - α ≤ 1 := by linarith [hα.1]
  calc ENNReal.ofReal (1 - α) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hle
    _ = 1 := ENNReal.ofReal_one

lemma ordered_head_le_upperBound {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    (OMA.S_arxiv_1905_06208.ordered n x)[0]?.getD 0 ≤
      OMA.S_arxiv_1905_06208.upperBound n α x := by
  have : IsProbabilityMeasure OMA.S_arxiv_1905_06208.uniformLaw :=
    isProbabilityMeasure_uniformLaw
  refine le_csInf ⟨1, upperBound_set_one_mem ⟨hα0, le_of_lt hα1⟩ hx⟩ ?_
  intro y hy
  by_contra hlt
  push Not at hlt
  have hae : ∀ᵐ u ∂(Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)),
      ¬ (OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y) := by
    filter_upwards [ae_pi_of_ae (n := n) ae_mem_Icc_uniformLaw] with u hu
    have hge := ordered_head_le_inducedMean hn hx hu
    linarith
  have hzero : (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
      {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y} = 0 := by
    simpa [ae_iff] using hae
  have hpos : (0 : ENNReal) < ENNReal.ofReal (1 - α) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  have hy' : ENNReal.ofReal (1 - α) ≤
      (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
        {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y} := hy
  rw [hzero] at hy'
  exact not_lt_of_ge hy' hpos

lemma integral_id_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t, t ∂ν) ∈ Set.Icc (0 : ℝ) 1 := by
  have hint : Integrable (fun t : ℝ => t) ν := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [hν] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  refine ⟨?_, ?_⟩
  · refine integral_nonneg_of_ae ?_
    filter_upwards [hν] with t ht
    exact ht.1
  · calc ∫ t, t ∂ν ≤ ∫ _t, (1 : ℝ) ∂ν := by
          refine integral_mono_ae hint (integrable_const 1) ?_
          filter_upwards [hν] with t ht
          exact ht.2
      _ = 1 := by simp

/-! ### Unconditional boundary theorems (`α = 1` and `α = 0`) -/

lemma upperBound_zero_eq_one {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    OMA.S_arxiv_1905_06208.upperBound n 0 x = 1 := by
  have : IsProbabilityMeasure OMA.S_arxiv_1905_06208.uniformLaw :=
    isProbabilityMeasure_uniformLaw
  have h1mem : (1 : ℝ) ∈ {y : ℝ | ENNReal.ofReal (1 - (0 : ℝ)) ≤
      (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
        {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y}} :=
    upperBound_set_one_mem ⟨le_rfl, zero_le_one⟩ hx
  have hge1 : ∀ y ∈ {y : ℝ | ENNReal.ofReal (1 - (0 : ℝ)) ≤
      (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
        {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y}}, (1 : ℝ) ≤ y := by
    intro y hy
    by_contra hlt
    push Not at hlt
    let δ : ℝ := min 1 ((1 - y) / 2)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_lt : δ < 1 - y := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let B : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) δ)
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
    have hB_disj : {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y} ⊆ Bᶜ := by
      intro u hu huB
      have hu_le : ∀ i : Fin n, u i ≤ δ := fun i => (huB i (Set.mem_univ i)).2
      have hge := inducedMean_ge_of_upper hn hx hu_le
      have hz0 : (0 : ℝ) ≤ (OMA.S_arxiv_1905_06208.ordered n x)[0]?.getD 0 := by
        have h0lt : 0 < (OMA.S_arxiv_1905_06208.ordered n x).length := by
          rw [ordered_length]
          exact hn
        rw [List.getElem?_eq_getElem h0lt, Option.getD_some]
        exact (ordered_mem_Icc hx (List.getElem_mem h0lt)).1
      have hmul : δ * (1 - (OMA.S_arxiv_1905_06208.ordered n x)[0]?.getD 0) ≤ δ := by
        nlinarith
      have hu' : OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y := hu
      linarith
    have hB_pos : (0 : ENNReal) <
        (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)) B := by
      rw [Measure.pi_pi]
      have hcoord : OMA.S_arxiv_1905_06208.uniformLaw (Set.Icc (0 : ℝ) δ) =
          ENNReal.ofReal δ := by
        rw [OMA.S_arxiv_1905_06208.uniformLaw, Measure.restrict_apply measurableSet_Icc]
        have hinter : Set.Icc (0 : ℝ) δ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) δ := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Icc]
          constructor
          · intro h; exact h.1
          · intro h; exact ⟨h, h.1, le_trans h.2 hδ_le1⟩
        rw [hinter, Real.volume_Icc, sub_zero]
      simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pos_iff_ne_zero.mpr (pow_ne_zero n (ne_of_gt (ENNReal.ofReal_pos.mpr hδ_pos)))
    have hlt1 : (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw)) Bᶜ < 1 := by
      rw [prob_compl_eq_one_sub hB_meas]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ne_of_gt hB_pos)
    have hy' : (1 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
          {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y} := by
      have : ENNReal.ofReal (1 - (0 : ℝ)) ≤
          (Measure.pi (fun _ : Fin n => OMA.S_arxiv_1905_06208.uniformLaw))
            {u | OMA.S_arxiv_1905_06208.inducedMean n x u ≤ y} := hy
      simpa only [sub_zero, ENNReal.ofReal_one] using this
    exact not_lt_of_ge (le_trans hy' (measure_mono hB_disj)) hlt1
  exact le_antisymm (csInf_le ⟨1, hge1⟩ h1mem) (le_csInf ⟨1, h1mem⟩ hge1)

theorem coverage_alpha_one {n : ℕ} (ν : Measure ℝ) :
    ENNReal.ofReal (1 - (1 : ℝ)) ≤
      (Measure.pi (fun _ : Fin n => ν))
        {x | (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound n 1 x} := by
  simp

theorem coverage_alpha_zero {n : ℕ} (hn : 0 < n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - (0 : ℝ)) ≤
      (Measure.pi (fun _ : Fin n => ν))
        {x | (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound n 0 x} := by
  have hμ : (∫ t, t ∂ν) ≤ 1 := (integral_id_mem_Icc hν).2
  have hae : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => ν)),
      (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound n 0 x := by
    filter_upwards [ae_pi_of_ae (n := n) hν] with x hx
    rw [upperBound_zero_eq_one hn hx]
    exact hμ
  rw [sub_zero, ENNReal.ofReal_one, measure_eq_one_of_ae hae]

/-! ### Reduction split -/

/-- Learned-Miller–Thomas coverage inequality in the resolved regimes established in
Learned-Miller and Thomas (2019): sample size `n = 1` for arbitrary probability measures on
`[0, 1]`, Bernoulli (`{0, 1}`-supported) measures for all `n ≥ 1`, and Dirac point-mass measures
for all `n ≥ 1`, for all interior confidence levels `α ∈ (0, 1)`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ ν : Measure ℝ,
    IsProbabilityMeasure ν → (∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) →
    (n = 1 ∨ (∀ᵐ x ∂ν, x = 0 ∨ x = 1) ∨ (∃ c : ℝ, ∀ᵐ x ∂ν, x = c)) →
    ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi (fun _ : Fin n => ν))
          {x | (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound n α x}

/-- Remaining open regime of Learned-Miller–Thomas Conjecture 1: sample size `n ≥ 2`,
non-Bernoulli and non-Dirac probability measures supported on `[0, 1]`, and interior confidence
levels `α ∈ (0, 1)`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ ν : Measure ℝ,
    IsProbabilityMeasure ν → (∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) →
    ¬ (∀ᵐ x ∂ν, x = 0 ∨ x = 1) → ¬ (∃ c : ℝ, ∀ᵐ x ∂ν, x = c) →
    ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi (fun _ : Fin n => ν))
          {x | (∫ t, t ∂ν) ≤ OMA.S_arxiv_1905_06208.upperBound n α x}

/-- Main reduction theorem for arxiv-1905.06208. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_06208.main := by
  intro h1 h2 n hn ν hprob hsupp α hα
  by_cases hα1 : α = 1
  · subst hα1
    exact coverage_alpha_one ν
  · by_cases hα0 : α = 0
    · subst hα0
      exact coverage_alpha_zero hn ν hsupp
    · have hα_oo : α ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hα.1 (Ne.symm hα0), lt_of_le_of_ne hα.2 hα1⟩
      by_cases hn1 : n = 1
      · exact h1 n hn ν hprob hsupp (Or.inl hn1) α hα_oo
      · by_cases hbern : ∀ᵐ x ∂ν, x = 0 ∨ x = 1
        · exact h1 n hn ν hprob hsupp (Or.inr (Or.inl hbern)) α hα_oo
        · by_cases hdirac : ∃ c : ℝ, ∀ᵐ x ∂ν, x = c
          · exact h1 n hn ν hprob hsupp (Or.inr (Or.inr hdirac)) α hα_oo
          · exact h2 n (by omega) ν hprob hsupp hbern hdirac α hα_oo

end OMA.R_arxiv_1905_06208_R1
