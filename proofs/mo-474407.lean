import OMAStatements.S_mo_474407
import Mathlib

/-!
# Simultaneous representatives and risk bounds on a shared random grid

After choosing a measurable representative, Fubini identifies the true
risk. Cyclic diagonals control fluctuations using just the independence of
pairs in different rows and columns. Truncate before applying this estimate
to remove the second-moment hypothesis from the consistency result.
-/

namespace OMA.S_mo_474407

open MeasureTheory ProbabilityTheory


section JointRepresentative
open Filter
open scoped ENNReal Topology

-- Adapt the measurable version on a countable mesh and the least-index selector.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos173.erdos_173.R1.H2.R1.H2.R1.H2.lean#L84-L142 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-22689.lean#L31-L66 (via LTS Wiki)
-- The final a.e. convergence argument uses summability as in:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos996.erdos_996.variants.log2.lean#L197-L213 (via LTS Wiki)
theorem representative {X : Type} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    [MeasurableSpace (Lp ℝ 2 ρ)] [BorelSpace (Lp ℝ 2 ρ)] [SecondCountableTopology (Lp ℝ 2 ρ)] :
    ∃ e : Lp ℝ 2 ρ × X → ℝ, Measurable e ∧
      ∀ f : Lp ℝ 2 ρ, (fun x => e (f,x)) =ᵐ[ρ] (f : X → ℝ) := by
  classical
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq (Lp ℝ 2 ρ)
  have hex (n : ℕ) (f : Lp ℝ 2 ρ) : ∃ k, dist (u k) f < (1/2 : ℝ)^n := by
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp hu f ((1/2 : ℝ)^n) (by positivity)
    exact ⟨k, by rwa [dist_comm]⟩
  let s (n : ℕ) (f : Lp ℝ 2 ρ) := Nat.find (hex n f)
  have hs (n : ℕ) : Measurable (s n) :=
    measurable_find (hex n) fun k => measurableSet_lt
      (measurable_const.dist measurable_id) measurable_const
  let G (n : ℕ) (z : Lp ℝ 2 ρ × X) := u (s n z.1) z.2
  have hG (n : ℕ) : Measurable (G n) := by
    have h : Measurable (fun p : ℕ × X => u p.1 p.2) :=
      measurable_from_prod_countable_right fun k => (Lp.stronglyMeasurable (u k)).measurable
    exact h.comp (((hs n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun z => limUnder atTop (fun n => G n z),
    (StronglyMeasurable.limUnder (fun n => (hG n).stronglyMeasurable)).measurable, fun f => ?_⟩
  let d (n : ℕ) : X → ℝ := ⇑(u (s n f)) - ⇑f
  have hsumm : ∑' n, eLpNorm (d n) 2 ρ ≠ ∞ := by
    have hg : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hg.tsum_ofReal_lt_top).ne
    unfold d
    rw [← Lp.edist_def]
    exact (edist_lt_ofReal.mpr (Nat.find_spec (hex n f))).le
  have hmeas (n : ℕ) : AEStronglyMeasurable (d n) ρ :=
    (Lp.aestronglyMeasurable (u (s n f))).sub (Lp.aestronglyMeasurable f)
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) hmeas hsumm] with x hx
  have hlim : Tendsto (fun n => G n (f,x)) atTop (𝓝 (f x)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hx.tendsto_atTop_zero
  exact hlim.limUnder_eq

end JointRepresentative


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-267722.lean#L38-L46 (via LTS Wiki)
private lemma L2_real_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  have h1 : ‖f‖ ^ 2 = inner ℝ f f := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [h1, L2.inner_def]
  congr 1; ext x
  simp [sq]

theorem loss_integral {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {ρ : Measure X} {μ : Measure Z} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 ρ)] [BorelSpace (Lp ℝ 2 ρ)]
    [SecondCountableTopology (Lp ℝ 2 ρ)] {e : Lp ℝ 2 ρ × X → ℝ}
    (he : Reader ρ e) {A v : Z → Lp ℝ 2 ρ} (hA : Measurable A) (hv : Measurable v)
    (hi : Integrable (fun z => ‖A z - v z‖ ^ 2) μ) :
    Measurable (loss e A v) ∧ Integrable (loss e A v) (μ.prod ρ) ∧
      (∫ p, loss e A v p ∂μ.prod ρ) = risk μ A v := by
  have hm : Measurable (loss e A v) := by
    unfold loss
    exact ((he.1.comp ((hA.comp measurable_fst).prodMk measurable_snd)).sub
      (he.1.comp ((hv.comp measurable_fst).prodMk measurable_snd))).pow_const _
  have hae (z : Z) : (fun x => loss e A v (z,x)) =ᵐ[ρ]
      fun x => ((A z - v z) x) ^ 2 := by
    filter_upwards [he.2 (A z), he.2 (v z), Lp.coeFn_sub (A z) (v z)] with x hx hy hsub
    simp only [loss, hx, hy, hsub, Pi.sub_apply]
  have hsec (z : Z) : ∫ x, loss e A v (z,x) ∂ρ = ‖A z - v z‖ ^ 2 :=
    (integral_congr_ae (hae z)).trans (L2_real_norm_sq_eq_integral_sq _).symm
  have hint : Integrable (loss e A v) (μ.prod ρ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun z => (Lp.memLp (A z - v z)).integrable_sq.congr (hae z).symm
    · refine hi.congr (ae_of_all _ fun z => ?_)
      dsimp
      rw [← hsec]
      exact integral_congr_ae (ae_of_all _ fun x =>
        (Real.norm_of_nonneg (show 0 ≤ loss e A v (z,x) from sq_nonneg _)).symm)
  exact ⟨hm,hint,(integral_prod _ hint).trans (integral_congr_ae (ae_of_all _ hsec))⟩


/-- Cyclic shifts give injective selections whose means average back to the full mean. -/
theorem diagonal {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    ∃ π : Fin m → Fin n → Fin m, (∀ k, Function.Injective (π k)) ∧
    ∀ a : Fin n → Fin m → ℝ, (avg a)^2 ≤
      (∑ k : Fin m, ((∑ i : Fin n, a i (π k i))/(n:ℝ))^2)/(m:ℝ) := by
  have hm : 0 < m := hn.trans_le hnm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let : NeZero m := ⟨hm.ne'⟩
  let π := fun (k : Fin m) (i : Fin n) => k + Fin.castLE hnm i
  refine ⟨π, fun _ _ _ h => Fin.castLE_inj.mp (add_left_cancel h), ?_⟩
  intro a
  let z := fun k => (∑ i, a i (π k i)) / (n : ℝ)
  have row (i : Fin n) : (∑ k, a i (π k i)) = ∑ j, a i j :=
    Equiv.sum_comp (Equiv.addRight (Fin.castLE hnm i)) (a i)
  have hav : avg a = (∑ k, z k) / m := by
    symm
    unfold z avg
    rw [← Finset.sum_div, Finset.sum_comm, div_div]
    simp_rw [row]
  -- The square-of-a-sum estimate from this source is available in Mathlib directly.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/mo-508336.R1.lean#L271-L280 (via LTS Wiki)
  have hj : (∑ k, z k) ^ 2 ≤ (m : ℝ) * ∑ k, (z k)^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := z))
  rw [hav, div_pow, sq (m : ℝ), ← div_div]
  apply div_le_div_of_nonneg_right _ hm'.le
  exact (div_le_iff₀ hm').mpr (by rw [mul_comm]; exact hj)

theorem avg_swap {n m : ℕ} (a : Fin n → Fin m → ℝ) :
    avg a = avg (fun j i => a i j) := by
  unfold avg
  rw [Finset.sum_comm, mul_comm]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-269605.lean#L375-L406 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-196438.lean#L147-L152 (via LTS Wiki)
-- Adapt the sample-mean calculation to each injective diagonal. The sum only
-- uses pairwise independence, so we do not assume the joint law is a product.
private theorem diagonal_moment {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 0 < n) {W : Fin n → Fin m → Ω → E} (hW : Samples P μ W)
    {f : E → ℝ} (hf : Measurable f) (h₂ : MemLp f 2 μ) (h₀ : (∫ x, f x ∂μ) = 0)
    {p : Fin n → Fin m} (hp : Function.Injective p) :
    Integrable (fun ω => ((∑ i, f (W i (p i) ω)) / (n : ℝ)) ^ 2) P ∧
    (∫ ω, ((∑ i, f (W i (p i) ω)) / (n : ℝ)) ^ 2 ∂P) = (∫ x, f x ^ 2 ∂μ) / n := by
  let X := fun i => f ∘ W i (p i)
  have hd (i : Fin n) : IdentDistrib (X i) f P μ := by
    have h := hW.1 i (p i)
    exact ⟨(hf.comp h.measurable).aemeasurable, hf.aemeasurable,
      by rw [show X i = f ∘ W i (p i) from rfl, ← Measure.map_map hf h.measurable, h.map_eq]⟩
  have hX (i) : MemLp (X i) 2 P := (hd i).symm.memLp_snd h₂
  have hS := memLp_finsetSum' Finset.univ (fun i _ => hX i)
  have hmean : (∫ ω, (∑ i, X i) ω ∂P) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    exact Finset.sum_eq_zero fun i _ => (hd i).integral_eq.trans h₀
  have hv : variance (∑ i, X i) P = (n : ℝ) * variance f μ := by
    rw [IndepFun.variance_sum (fun i _ => hX i)
      (fun i _ j _ hij => (hW.2 i (p i) j (p j) hij (hp.ne hij)).comp hf hf)]
    simp_rw [fun i => (hd i).variance_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [variance_of_integral_eq_zero hS.aemeasurable hmean,
    variance_of_integral_eq_zero hf.aemeasurable h₀] at hv
  have hi := hS.integrable_sq
  simp only [Finset.sum_apply, X, Function.comp_apply] at hv hi
  simp only [div_pow]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, hv]
  have hc : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem variance_ordered {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {W : Fin n → Fin m → Ω → E} (hW : Samples P μ W)
    {f : E → ℝ} (hf : Measurable f) (h₂ : MemLp f 2 μ)
    (h₀ : (∫ x, f x ∂μ) = 0) :
    (∫ ω, empirical W f ω ^ 2 ∂P) ≤ (∫ x, f x ^ 2 ∂μ) / n := by
  obtain ⟨π, hπ, hdiag⟩ := diagonal hn hnm
  let D := fun k ω => ((∑ i, f (W i (π k i) ω)) / (n : ℝ)) ^ 2
  have hD (k) : Integrable (D k) P ∧ (∫ ω, D k ω ∂P) = (∫ x, f x ^ 2 ∂μ) / n :=
    diagonal_moment hn hW hf h₂ h₀ (hπ k)
  calc
    _ ≤ ∫ ω, (∑ k, D k ω) / (m : ℝ) ∂P :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((integrable_finsetSum _ (fun k _ => (hD k).1)).div_const _)
        (Filter.Eventually.of_forall fun ω => hdiag (fun i j => f (W i j ω)))
    _ = _ := by
      rw [integral_div, integral_finsetSum _ (fun k _ => (hD k).1)]
      simp_rw [fun k => (hD k).2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hc : (m : ℝ) ≠ 0 := by exact_mod_cast (hn.trans_le hnm).ne'
      field_simp

theorem variance_bound {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {W : Fin n → Fin m → Ω → E} (hW : Samples P μ W)
    {f : E → ℝ} (hf : Measurable f) (h₂ : Integrable (fun x => f x ^ 2) μ)
    (h₀ : (∫ x, f x ∂μ) = 0) :
    Integrable (fun ω => empirical W f ω ^ 2) P ∧
    (∫ ω, empirical W f ω ^ 2 ∂P) ≤ (∫ x, f x ^ 2 ∂μ) / (min n m : ℕ) := by
  have hL := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h₂
  constructor
  · have hsum : MemLp (fun ω => ∑ i, ∑ j, f (W i j ω)) 2 P :=
      memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun j _ =>
        hL.comp_measurePreserving (hW.1 i j)))
    simp only [empirical, avg, div_pow]
    exact hsum.integrable_sq.div_const _
  · rcases le_total n m with h | h
    · rw [min_eq_left h]
      exact variance_ordered hn h hW hf hL h₀
    · have hW' : Samples P μ (fun j i => W i j) :=
        ⟨fun j i => hW.1 i j, fun j i l k hj hi => hW.2 i j k l hi hj⟩
      have e : empirical W f = empirical (fun j i => W i j) f :=
        funext fun ω => avg_swap (fun i j => f (W i j ω))
      rw [min_eq_right h, e]
      exact variance_ordered hm h hW' hf hL h₀


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-441934.lean#L107-L142 (via LTS Wiki)
-- The first moment calculation needs only the common marginal law.
theorem unbiased {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {W : Fin n → Fin m → Ω → E} (hW : Samples P μ W)
    {f : E → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (empirical W f) P ∧ (∫ ω, empirical W f ω ∂P) = ∫ x, f x ∂μ := by
  have hcomp (i : Fin n) (j : Fin m) :
      (∫ ω, f (W i j ω) ∂P) = ∫ x, f x ∂μ := by
    rw [← integral_map (hW.1 i j).measurable.aemeasurable hf.aestronglyMeasurable,
      (hW.1 i j).map_eq]
  have hc (i : Fin n) (j : Fin m) : Integrable (fun ω => f (W i j ω)) P :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving (hW.1 i j))
  have hd (i : Fin n) : Integrable (fun ω => ∑ j, f (W i j ω)) P :=
    integrable_finsetSum _ (fun j _ => hc i j)
  refine ⟨(integrable_finsetSum _ (fun i _ => hd i)).div_const _, ?_⟩
  simp only [empirical, avg]
  rw [integral_div, integral_finsetSum _ (fun i _ => hd i)]
  have hrow (i : Fin n) : (∫ ω, ∑ j, f (W i j ω) ∂P) = (m : ℝ) * ∫ x, f x ∂μ := by
    rw [integral_finsetSum _ (fun j _ => hc i j)]
    simp [hcomp]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnr : (n : ℝ) ≠ 0 := by positivity
  have hmr : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem mse {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {W : Fin n → Fin m → Ω → E} (hW : Samples P μ W)
    {f : E → ℝ} (hf : Measurable f) (hi : Integrable f μ)
    (h₂ : Integrable (fun x => f x ^ 2) μ) :
    Integrable (fun ω => (empirical W f ω - ∫ x, f x ∂μ) ^ 2) P ∧
      (∫ ω, (empirical W f ω - ∫ x, f x ∂μ) ^ 2 ∂P) ≤
      (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) / (min n m : ℕ) := by
  let u := ∫ x, f x ∂μ
  let g := fun x => f x - u
  have hL := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h₂
  have hg : Measurable g := hf.sub measurable_const
  have hsq : Integrable (fun x => g x ^ 2) μ :=
    (hL.sub (memLp_const u)).integrable_sq
  have hg0 : (∫ x, g x ∂μ) = 0 := by
    dsimp only [g]
    rw [integral_sub hi (integrable_const _)]
    simp [u]
  have he (ω : Ω) : empirical W g ω = empirical W f ω - u := by
    simp only [empirical, avg, g, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnr : (n : ℝ) ≠ 0 := by positivity
    have hmr : (m : ℝ) ≠ 0 := by positivity
    field_simp
  have hb := variance_bound hn hm hW hg hsq hg0
  simp_rw [he] at hb
  exact hb


section TruncationLaw
open Filter
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-397615.lean#L834-L853 (via LTS Wiki)
private lemma abs_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (h1 : Integrable (fun ω => |Z ω|) μ) (h2 : Integrable (fun ω => (Z ω) ^ 2) μ) :
    (∫ ω, |Z ω| ∂μ) ^ 2 ≤ ∫ ω, (Z ω) ^ 2 ∂μ := by
  set c := ∫ ω, |Z ω| ∂μ
  have h0 : 0 ≤ ∫ ω, (|Z ω| - c) ^ 2 ∂μ :=
    integral_nonneg (fun ω => sq_nonneg _)
  have hexp : ∀ ω, (|Z ω| - c) ^ 2 = (Z ω) ^ 2 - 2 * c * |Z ω| + c ^ 2 := by
    intro ω
    have hsq : |Z ω| ^ 2 = (Z ω) ^ 2 := sq_abs (Z ω)
    nlinarith
  simp_rw [hexp] at h0
  have hsub : Integrable (fun ω => (Z ω) ^ 2 - 2 * c * |Z ω|) μ :=
    h2.sub (h1.const_mul (2 * c))
  have hadd := integral_add hsub (integrable_const (c ^ 2))
  have hsub_eq := integral_sub h2 (h1.const_mul (2 * c))
  have hmul_eq : ∫ ω, 2 * c * |Z ω| ∂μ = 2 * c * c := integral_const_mul (2 * c) (fun ω => |Z ω|)
  have hconst_eq : ∫ _ : Ω, c ^ 2 ∂μ = c ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  linarith

-- Adapt bounded truncation to the grid. For the tail use unbiasedness
-- directly, giving an L¹ bound even when the untruncated variance is infinite.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-244891.lean#L374-L436 (via LTS Wiki)
theorem grid_law {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : Measurable f) (hi : Integrable f μ) (hp : ∀ x, 0 ≤ f x)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {n m : ℕ}, 0 < n → 0 < m → N ≤ n → N ≤ m →
      ∀ {W : Fin n → Fin m → Ω → E}, Samples P μ W →
        (∫ ω, |empirical W f ω - ∫ x, f x ∂μ| ∂P) ≤ ε := by
  let G (k : ℕ) (x : E) := min (f x) (k : ℝ)
  have hg (k : ℕ) : Measurable (G k) := hf.min measurable_const
  have hnn (k : ℕ) (x : E) : 0 ≤ G k x := le_min (hp x) (Nat.cast_nonneg _)
  have hlim : Tendsto (fun k => ∫ x, G k x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence f
      (fun k => (hg k).aestronglyMeasurable) hi ?_ ?_
    · intro k
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hnn k x)]
        exact min_le_left _ _
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      obtain ⟨k,hk⟩ := exists_nat_ge (f x)
      filter_upwards [eventually_ge_atTop k] with j hj
      exact (min_eq_left (hk.trans (Nat.cast_le.mpr hj))).symm
  obtain ⟨k,hk⟩ := (hlim.eventually (lt_mem_nhds
    (show (∫ x, f x ∂μ) - ε/4 < ∫ x, f x ∂μ by linarith))).exists
  let g := G k
  let a := ∫ x, f x ∂μ
  let b := ∫ x, g x ∂μ
  have htail : a - ε/4 < b := hk
  have hgi : Integrable g μ := by
    refine Integrable.of_bound (hg k).aestronglyMeasurable k (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hnn k x)]
    exact min_le_right _ _
  have hg₂ : Integrable (fun x => g x ^ 2) μ := by
    refine Integrable.of_bound ((hg k).pow_const 2).aestronglyMeasurable ((k:ℝ)^2)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hnn k x) (min_le_right _ _) _
  have hba : b ≤ a := integral_mono hgi hi (fun x => min_le_left _ _)
  let v := ∫ x, (g x - b)^2 ∂μ
  obtain ⟨N,hN⟩ := exists_nat_ge (v / (ε/2)^2)
  refine ⟨N, ?_⟩
  intro Ω _ P _ n m hn hm hn' hm' W hW
  obtain ⟨hF,eF⟩ := unbiased hn hm hW hf hi
  obtain ⟨hG,eG⟩ := unbiased hn hm hW (hg k) hgi
  obtain ⟨h₂,hmse⟩ := mse hn hm hW (hg k) hgi hg₂
  let D (ω : Ω) := empirical W g ω - b
  have hD : Integrable (fun ω => |D ω|) P := (hG.sub (integrable_const _)).abs
  have hv : v / (min n m : ℕ) ≤ (ε/2)^2 := by
    have hpos : 0 < ((min n m : ℕ) : ℝ) := by exact_mod_cast lt_min hn hm
    rw [div_le_iff₀ hpos, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (ε/2)^2)).mp
      (hN.trans (Nat.cast_le.mpr (le_min hn' hm')))
  have hdev : (∫ ω, |D ω| ∂P) ≤ ε/2 := by
    have hs : (∫ ω, |D ω| ∂P)^2 ≤ (ε/2)^2 :=
      (abs_integral_sq_le (Z := D) hD h₂).trans (hmse.trans hv)
    nlinarith
  have hmono (ω : Ω) : empirical W g ω ≤ empirical W f ω := by
    unfold empirical avg
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun _ _ => min_le_left _ _) (by positivity)
  have hres : Integrable (fun ω => empirical W f ω - empirical W g ω) P := hF.sub hG
  have hsum : Integrable (fun ω => empirical W f ω - empirical W g ω + |D ω|) P :=
    hres.add hD
  calc
    _ ≤ ∫ ω, empirical W f ω - empirical W g ω + |D ω| + (a-b) ∂P := by
      refine integral_mono (hF.sub (integrable_const _)).abs
        (hsum.add (integrable_const _)) ?_
      intro ω
      change |empirical W f ω - a| ≤ empirical W f ω - empirical W g ω + |D ω| + (a-b)
      have hl := neg_le_abs (D ω)
      have hr := le_abs_self (D ω)
      dsimp only [D] at hl hr ⊢
      exact abs_le.mpr ⟨by linarith [hmono ω], by linarith⟩
    _ ≤ ε := by
      rw [integral_add hsum (integrable_const _), integral_add hres hD,
        integral_sub hF hG, integral_const, probReal_univ, one_smul, eF, eG]
      change a - b + (∫ ω, |D ω| ∂P) + (a-b) ≤ ε
      linarith

end TruncationLaw


theorem iid_samples {Ω Z X : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X]
    {n m : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} {ρ : Measure X}
    {y : Fin n → Ω → Z} {x : Fin m → Ω → X}
    (hy : ∀ i, MeasurePreserving (y i) P μ) (hx : ∀ j, MeasurePreserving (x j) P ρ)
    (h : JointIndep P y x) : Samples P (μ.prod ρ) (grid y x) := by
  unfold JointIndep at h
  dsimp only at h
  constructor
  · intro i j
    have hxy : IndepFun (y i) (x j) P :=
      h.indepFun (i := Sum.inl i) (j := Sum.inr j) (by simp)
    refine ⟨(hy i).measurable.prodMk (hx j).measurable, ?_⟩
    unfold grid
    rw [hxy.map_prod_eq_prod_map_map (hy i).measurable.aemeasurable
      (hx j).measurable.aemeasurable, (hy i).map_eq, (hx j).map_eq]
  · intro i j k l hik hjl
    refine h.indepFun_prodMk_prodMk ?_ (.inl i) (.inr j) (.inl k) (.inr l)
      (by simp [hik]) (by simp) (by simp) (by simp [hjl])
    rintro (u | v)
    · exact (hy u).measurable
    · exact (hx v).measurable


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-421444.lean#L143-L185 (via LTS Wiki)
-- Keep both selected values measurable while adding the candidates one at
-- a time. This also resolves ties without a measurable structure on the index.
theorem erm_exists {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) :
    ∃ a : Ω → ι, (∀ ω i, f (a ω) ω ≤ f i ω) ∧ Measurable (fun ω => r (a ω)) := by
  classical
  have aux (s : Finset ι) : ∃ a : Ω → ι,
      (∀ ω, ∀ i ∈ s, f (a ω) ω ≤ f i ω) ∧
      Measurable (fun ω => f (a ω) ω) ∧ Measurable (fun ω => r (a ω)) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨fun _ => i, by simp, hf i, measurable_const⟩
    | @insert i s _ ih =>
      obtain ⟨a, ha, hfa, hra⟩ := ih
      have hm := measurableSet_lt (hf i) hfa
      refine ⟨fun ω => if f i ω < f (a ω) ω then i else a ω, ?_, ?_, ?_⟩
      · intro ω j hj
        dsimp only
        rcases Finset.mem_insert.mp hj with rfl | hj
        · split_ifs with h
          · exact le_rfl
          · exact le_of_not_gt h
        · split_ifs with h
          · exact h.le.trans (ha ω j hj)
          · exact ha ω j hj
      · have e : (fun ω => f (if f i ω < f (a ω) ω then i else a ω) ω) =
            fun ω => if f i ω < f (a ω) ω then f i ω else f (a ω) ω := by
          funext ω
          split <;> rfl
        dsimp only
        rw [e]
        exact Measurable.ite hm (hf i) hfa
      · simp only [apply_ite]
        exact Measurable.ite hm measurable_const hra
  obtain ⟨a, ha, _, hra⟩ := aux Finset.univ
  exact ⟨a, fun ω i => ha ω i (Finset.mem_univ i), hra⟩



/-- In a finite class, the expected excess over a fixed competitor costs
at most one copy of the total mean absolute deviation. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-198338.lean#L33-L41 (via LTS Wiki)
theorem excess {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} {f : ι → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) P) (a : Ω → ι) (ha : ∀ ω i, f (a ω) ω ≤ f i ω)
    (hma : Measurable (fun ω => r (a ω))) (j : ι) :
    (∫ ω, r (a ω) ∂P) - r j ≤ ∑ i, ∫ ω, |f i ω - r i| ∂P := by
  classical
  let d (i : ι) (ω : Ω) := |f i ω - r i|
  have hd (i : ι) : Integrable (d i) P := (hf i |>.sub (integrable_const _)).abs
  have hr : Integrable (fun ω => r (a ω)) P := by
    apply (integrable_const (∑ i, ‖r i‖)).mono' hma.aestronglyMeasurable
    exact ae_of_all _ fun ω => Finset.single_le_sum (f := fun i => ‖r i‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ (a ω))
  have bound (ω : Ω) : r (a ω) - r j ≤ ∑ i, d i ω := by
    by_cases h : a ω = j
    · rw [h,sub_self]
      exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
    calc
      _ ≤ d (a ω) ω + d j ω := by
        unfold d
        linarith only [ha ω j, neg_le_abs (f (a ω) ω - r (a ω)), le_abs_self (f j ω - r j)]
      _ = ∑ i ∈ ({a ω,j} : Finset ι), d i ω := by simp [h]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => abs_nonneg _)
  calc
    _ = ∫ ω, r (a ω) - r j ∂P := by rw [integral_sub hr (integrable_const _)]; simp
    _ ≤ ∫ ω, ∑ i, d i ω ∂P := integral_mono (hr.sub (integrable_const _))
          (integrable_finsetSum _ (fun i _ => hd i)) bound
    _ = _ := integral_finsetSum _ (fun i _ => hd i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-464305.lean#L8-L11 (via LTS Wiki)
private lemma empirical_measurable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {n m : ℕ} {W : Fin n → Fin m → Ω → E}
    (hW : Samples P μ W) {f : E → ℝ} (hf : Measurable f) :
    Measurable (empirical W f) := by
  have hw (i : Fin n) (j : Fin m) := (hW.1 i j).measurable
  unfold empirical avg
  fun_prop

theorem regress {X Z ι : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {ρ : Measure X} {μ : Measure Z} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 ρ)] [BorelSpace (Lp ℝ 2 ρ)]
    [SecondCountableTopology (Lp ℝ 2 ρ)] [Fintype ι] [Nonempty ι]
    {e : Lp ℝ 2 ρ × X → ℝ} (he : Reader ρ e)
    {A : ι → Z → Lp ℝ 2 ρ} {v : Z → Lp ℝ 2 ρ}
    (hA : ∀ i, Measurable (A i)) (hv : Measurable v)
    (hi : ∀ i, Integrable (fun z => ‖A i z - v z‖ ^ 2) μ) :
    Moments μ e A v ∧ Consistent μ e A v := by
  have h (i : ι) := loss_integral he (hA i) hv (hi i)
  constructor
  · intro Ω _ P _ n m hn hm y x hW f r
    refine ⟨erm_exists r f (fun i => empirical_measurable hW (h i).1), ?_⟩
    intro i
    have ham := unbiased hn hm hW (h i).1 (h i).2.1
    refine ⟨ham.1, ham.2.trans (h i).2.2, ?_⟩
    intro h₂
    have hb := mse hn hm hW (h i).1 (h i).2.1 h₂
    rw [(h i).2.2] at hb
    exact hb
  · intro ε heps
    let δ := ε / (Fintype.card ι : ℝ)
    have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hd : 0 < δ := div_pos heps hc
    have hδε : δ ≤ ε := div_le_self heps.le (by exact_mod_cast Fintype.card_pos)
    choose N hN using fun i => grid_law (h i).1 (h i).2.1
      (fun p => sq_nonneg _) δ hd
    refine ⟨Finset.univ.sup N, ?_⟩
    intro Ω _ P _ n m hn hm hn' hm' y x hW f r
    have hb (i : ι) : (∫ ω, |f i ω - r i| ∂P) ≤ δ := by
      have hle : N i ≤ Finset.univ.sup N := Finset.le_sup (f := N) (Finset.mem_univ i)
      have hsmall := hN i hn hm (hle.trans hn') (hle.trans hm') hW
      rw [(h i).2.2] at hsmall
      exact hsmall
    refine ⟨fun i => (hb i).trans hδε, ?_⟩
    intro a ha hma j
    have hf (i : ι) : Integrable (f i) P :=
      (unbiased hn hm hW (h i).1 (h i).2.1).1
    calc
      _ ≤ ∑ i, ∫ ω, |f i ω - r i| ∂P := excess hf a ha hma j
      _ ≤ ∑ _ : ι, δ := Finset.sum_le_sum (fun i _ => hb i)
      _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_div_cancel₀ ε hc.ne'

end OMA.S_mo_474407

open OMA.S_mo_474407

theorem OMA.solution : type_of% @OMA.S_mo_474407.main := by
  refine ⟨?_, ?_⟩
  · intro Ω Z X _ _ _ n m P _ μ ρ y x hy hx h
    exact iid_samples hy hx h
  · intro X _ ρ _ _ _ _
    obtain ⟨e, he⟩ := representative ρ
    have hr : Reader ρ e := he
    refine ⟨e, hr, ?_⟩
    intro Z _ μ _ ι _ _ A v hA hv hi
    exact regress hr hA hv hi

