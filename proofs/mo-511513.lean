/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @OriRune (upstream commit 0da3f91a98876d066d134c3097e93cef82ba5d21).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-511513.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_511513
import Mathlib

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal
namespace OMA.LogShift

noncomputable def shift (n : ℕ) : ℕ := min n ⌊Real.log (n : ℝ)⌋₊
lemma shift_le (n : ℕ) : shift n ≤ n := min_le_left ..
lemma shift_bound : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (shift n : ℝ) ≤ C * Real.log (n : ℝ) := by
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  simpa only [shift, one_mul] using (Nat.cast_le.mpr (min_le_right n ⌊Real.log (n : ℝ)⌋₊)).trans (Nat.floor_le hl)
lemma shift_large (d : ℝ) (hd : 0 < d) (k : ℕ) :
    ∃ L : ℕ, k ≤ L ∧ ∀ n ≥ L, 1 ≤ d * (shift n : ℝ) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / d)
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (r : ℝ))
  refine ⟨max k (max L r), le_max_left .., ?_⟩
  intro n hn
  have hLn : L ≤ n := by omega
  have hrn : r ≤ n := by omega
  have hlog := hL n hLn
  have hs : r ≤ shift n := le_min hrn ((Nat.le_floor_iff ((Nat.cast_nonneg (α := ℝ) r).trans hlog)).2 hlog)
  calc
    1 ≤ (r : ℝ) * d := (div_le_iff₀ hd).mp hr.le
    _ ≤ d * (shift n : ℝ) := by rw [mul_comm d]; gcongr
lemma lower (p : ℕ → ℝ) (hb : ∀ n : ℕ, Real.exp (-(n : ℝ)) ≤ p n)
    (L : ℕ) (d : ℝ) (hd : 0 < d)
    (hs : ∀ n ≥ L, 1 ≤ d * (shift n : ℝ))
    (hr : ∀ n ≥ L, p (n - shift n) ≤ 2 * p n) :
    ∀ n : ℕ, Real.exp (-(L : ℝ) - d * n) ≤ p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : L ≤ n
    · have hs₁ := hs n hn
      have hlt : n - shift n < n := by
        have hpos : 0 < shift n := by
          by_contra! hh
          have : shift n = 0 := by omega
          norm_num [this] at hs₁
        have := shift_le n
        omega
      have key := ih _ hlt
      rw [Nat.cast_sub (shift_le n)] at key
      have hmono : Real.exp (-(L : ℝ) - d * n + 1) ≤
          Real.exp (-(L : ℝ) - d * ((n : ℝ) - shift n)) := by
        apply Real.exp_le_exp.mpr
        linarith
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hh := (mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(L : ℝ) - d * n)).le).trans
        ((by rw [← Real.exp_add]; exact hmono) : _ ≤ Real.exp (-(L : ℝ) - d * ((n : ℝ) - shift n)))
      linarith [hh.trans (key.trans (hr n hn))]
    · refine le_trans (Real.exp_le_exp.mpr ?_) (hb n)
      have hc : (n : ℝ) ≤ L := by exact_mod_cast (show n ≤ L by omega)
      nlinarith

noncomputable def w (j : ℕ) : ℝ := (1 / 2 : ℝ)^j / 8
noncomputable def mass (M : ℕ → ℕ) (j : ℕ) : ℝ := w j / (M j + 1 : ℝ)
noncomputable def psi (M : ℕ → ℕ) (k : ℕ) (t : ℝ) : ℝ :=
  1 + (Real.exp (-t) - 1) / 4 +
    ∑ j ∈ Finset.range k, mass M j * (Real.exp (t * (M j + 1 : ℝ)) - 1)
lemma sum_w (k : ℕ) : ∑ j ∈ Finset.range k, w j = (1 - (1 / 2 : ℝ)^k) / 4 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ, w]; ring
lemma mass_mul (M : ℕ → ℕ) (j : ℕ) : mass M j * (M j + 1 : ℝ) = w j := by
  exact div_mul_cancel₀ _ (by positivity)
lemma psi_deriv (M : ℕ → ℕ) (k : ℕ) :
    HasDerivAt (psi M k) (-(1 / 2 : ℝ)^k / 4) 0 := by
  have he (a : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (t * a) - 1) a 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).exp.sub_const 1)
  have hneg : HasDerivAt (fun t : ℝ => 1 + (Real.exp (-t) - 1) / 4) (-1 / 4) 0 := by
    simpa using ((((he (-1)).div_const 4).const_add 1))
  have hsum : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range k, mass M j * (Real.exp (t * (M j + 1 : ℝ)) - 1))
      (∑ j ∈ Finset.range k, w j) 0 := by
    apply HasDerivAt.fun_sum
    intro j hj
    rw [← mass_mul M j]
    exact (he (M j + 1)).const_mul _
  have h := hneg.add hsum
  rw [sum_w, show (-1 : ℝ) / 4 + (1 - (1 / 2 : ℝ)^k) / 4 = -(1 / 2 : ℝ)^k / 4 by ring] at h
  exact h
lemma psi_small (M : ℕ → ℕ) (k : ℕ) :
    ∃ t : ℝ, 0 < t ∧ 0 ≤ psi M k t ∧ psi M k t < 1 := by
  have hd := hasDerivAt_iff_tendsto_slope.mp (psi_deriv M k)
  have hneg : -(1 / 2 : ℝ)^k / 4 < 0 := by
    have h : 0 < (1 / 2 : ℝ)^k := by positivity
    linarith
  have hev := hd.eventually (eventually_lt_nhds hneg)
  have hev' := hev.filter_mono (nhdsGT_le_nhdsNE (0 : ℝ))
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht, hs⟩ := (hmem.and hev').exists
  change 0 < t at ht
  have hzero : psi M k 0 = 1 := by simp [psi]
  change slope (psi M k) 0 t < 0 at hs
  rw [slope_def_field, hzero, sub_zero] at hs
  have hlt := (div_lt_iff₀ ht).mp hs
  refine ⟨t, ht, ?_, by linarith⟩
  have hsum : 0 ≤ ∑ j ∈ Finset.range k, mass M j * (Real.exp (t * (M j + 1 : ℝ)) - 1) := by
    apply Finset.sum_nonneg
    intro j hj
    have : 0 ≤ t * (M j + 1 : ℝ) := by positivity
    exact mul_nonneg (by unfold mass w; positivity) (sub_nonneg.mpr (Real.one_le_exp this))
  unfold psi
  linarith [Real.exp_pos (-t)]
noncomputable def good (M : ℕ → ℕ) (k m : ℕ) : Prop :=
    (∀ j < k, M j < m) ∧ ∃ (t d : ℝ) (L n : ℕ),
      0 < t ∧ 0 < d ∧ k ≤ L ∧ (∀ i ≥ L, 1 ≤ d * (shift i : ℝ)) ∧
      (L : ℝ) < d * n ∧ n < m ∧ 0 ≤ psi M k t ∧ psi M k t ≤ Real.exp (-2 * d)
lemma stage (M : ℕ → ℕ) (k : ℕ) : ∃ m, good M k m := by
  obtain ⟨t, ht, hnon, hp⟩ := psi_small M k
  let d := (1 - psi M k t) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hdp : psi M k t ≤ Real.exp (-2 * d) := by
    have h := Real.add_one_le_exp (-2 * d)
    dsimp [d] at h ⊢
    linarith
  obtain ⟨L, hL, hsh⟩ := shift_large d hd k
  obtain ⟨n, hn⟩ := exists_nat_gt ((L : ℝ) / d)
  let m := n + (Finset.range k).sup M + 1
  refine ⟨m, ?_, t, d, L, n, ht, hd, hL, hsh, ?_, ?_, hnon, hdp⟩
  · intro j hj
    have hh := Finset.le_sup (f := M) (Finset.mem_range.mpr hj)
    dsimp [m]; omega
  · rw [mul_comm d]; exact (div_lt_iff₀ hd).mp hn
  · dsimp [m]; omega
noncomputable def initSeg (k : ℕ) (a : (j : ℕ) → j < k → ℕ) (j : ℕ) : ℕ :=
  if h : j < k then a j h else 0
noncomputable def seq : ℕ → ℕ :=
  Nat.strongRec (fun k a => Classical.choose (stage (initSeg k a) k))
lemma seq_good (k : ℕ) : good seq k (seq k) := by
  let Mp := initSeg k (fun j _ => seq j)
  have heq : seq k = Classical.choose (stage Mp k) := by
    unfold seq
    rw [Nat.strongRec_eq]
    rfl
  have hpre (j : ℕ) (hj : j < k) : Mp j = seq j := by simp [Mp, initSeg, hj]
  have hp (t : ℝ) : psi Mp k t = psi seq k t := by
    unfold psi
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [mass, mass, hpre j (Finset.mem_range.mp hj)]
  obtain ⟨hm, t, d, L, n, ht, hd, hL, hsh, hn, hnm, hnon, hdp⟩ := Classical.choose_spec (stage Mp k)
  rw [heq]
  refine ⟨fun j hj => hpre j hj ▸ hm j hj, t, d, L, n, ht, hd, hL, hsh, hn, hnm, ?_, ?_⟩
  · rwa [← hp]
  · rwa [← hp]

def val (M : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => -1
  | j+2 => (M j : ℤ) + 1
noncomputable def weight (M : ℕ → ℕ) : ℕ → ℝ
  | 0 => 3 / 4 - ∑' j, mass M j
  | 1 => 1 / 4
  | j+2 => mass M j
lemma w_sum : HasSum w (1 / 4) := by
  have h := (hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)).div_const 8
  norm_num at h
  exact h
lemma mass_bounds (M : ℕ → ℕ) (j : ℕ) : 0 ≤ mass M j ∧ mass M j ≤ w j := by
  have hp : 0 ≤ w j := by unfold w; positivity
  constructor
  · unfold mass; positivity
  · unfold mass
    exact div_le_self hp (by linarith [Nat.cast_nonneg (α := ℝ) (M j)])
lemma mass_summable (M : ℕ → ℕ) : Summable (mass M) :=
  Summable.of_nonneg_of_le (fun j => (mass_bounds M j).1) (fun j => (mass_bounds M j).2) w_sum.summable
lemma weight_zero (M : ℕ → ℕ) : 1 / 2 ≤ weight M 0 := by
  have hh := (mass_summable M).tsum_le_tsum (fun j => (mass_bounds M j).2) w_sum.summable
  rw [w_sum.tsum_eq] at hh
  simp only [weight]
  linarith
lemma weight_nonneg (M : ℕ → ℕ) (i : ℕ) : 0 ≤ weight M i := by
  obtain _ | _ | i := i
  · linarith [weight_zero M]
  · norm_num [weight]
  · exact (mass_bounds M i).1
lemma weight_sum (M : ℕ → ℕ) : HasSum (weight M) 1 := by
  have ht' : HasSum (fun n => weight M (n + 2)) (∑' j, mass M j) := (mass_summable M).hasSum
  have h1 := (hasSum_nat_add_iff 2).mp ht'
  rw [show (∑' j, mass M j) + ∑ i ∈ Finset.range 2, weight M i = 1 by
    norm_num [Finset.sum_range_succ, weight]
    ring] at h1
  exact h1
noncomputable def law (M : ℕ → ℕ) : PMF ℕ :=
  ⟨fun i => ENNReal.ofReal (weight M i), by
    convert ENNReal.summable.hasSum (f := fun i => ENNReal.ofReal (weight M i)) using 1
    rw [← ENNReal.ofReal_tsum_of_nonneg (weight_nonneg M) (weight_sum M).summable, (weight_sum M).tsum_eq, ENNReal.ofReal_one]
  ⟩
lemma law_singleton (M : ℕ → ℕ) (i : ℕ) : (law M).toMeasure {i} = ENNReal.ofReal (weight M i) :=
  PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)
lemma law_int (M : ℕ → ℕ) (f : ℕ → ℝ) (hf : Summable (fun i => weight M i * ‖f i‖)) :
    Integrable f (law M).toMeasure := by
  refine ⟨(measurable_from_nat : Measurable f).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  simp_rw [law_singleton, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm ‖f _‖]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (weight_nonneg M i) (norm_nonneg _)) hf]
  exact ENNReal.ofReal_lt_top
lemma law_integral (M : ℕ → ℕ) (f : ℕ → ℝ) (hf : Integrable f (law M).toMeasure) :
    (∫ i, f i ∂(law M).toMeasure) = ∑' i, weight M i * f i := by
  rw [PMF.integral_eq_tsum _ _ hf]
  congr 1
  funext i
  change (ENNReal.ofReal (weight M i)).toReal * f i = _
  simp [ENNReal.toReal_ofReal (weight_nonneg M i)]
lemma val_int (M : ℕ → ℕ) : Integrable (fun i => (val M i : ℝ)) (law M).toMeasure := by
  apply law_int
  apply (summable_nat_add_iff 2).mp
  have he : (fun i : ℕ => weight M (i + 2) * ‖(val M (i + 2) : ℝ)‖) = w := by
    funext j
    simp only [weight, val, Int.cast_add, Int.cast_natCast, Int.cast_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), mass_mul]
  rw [he]
  exact w_sum.summable
lemma val_mean (M : ℕ → ℕ) : (∫ i, (val M i : ℝ) ∂(law M).toMeasure) = 0 := by
  rw [law_integral _ _ (val_int M)]
  have ht : HasSum (fun i : ℕ => weight M (i + 2) * (val M (i + 2) : ℝ)) ((1 : ℝ) / 4) := by
    simpa only [weight, val, Int.cast_add, Int.cast_natCast, Int.cast_one, mass_mul] using w_sum
  have hh : HasSum (fun i : ℕ => weight M i * (val M i : ℝ))
      ((1 : ℝ) / 4 + ∑ i ∈ Finset.range 2, weight M i * (val M i : ℝ)) := (hasSum_nat_add_iff 2).mp ht
  rw [hh.tsum_eq]
  norm_num [Finset.sum_range_succ, weight, val]

abbrev Path := ℕ → ℕ
variable (Q : Measure ℕ) [IsProbabilityMeasure Q]
noncomputable def prodLaw : Measure Path := Measure.infinitePi (fun _ : ℕ => Q)
instance : IsProbabilityMeasure (prodLaw Q) := by unfold prodLaw; infer_instance
lemma eval_mp (i : ℕ) : MeasurePreserving (fun ω : Path => ω i) (prodLaw Q) Q :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i
lemma coord_measure (i : ℕ) (j : ℕ) : (prodLaw Q) {ω : Path | ω i = j} = Q {j} := by
  change (prodLaw Q) ((fun ω : Path => ω i) ⁻¹' {j}) = _
  rw [← Measure.map_apply (eval_mp Q i).measurable (MeasurableSet.singleton _), (eval_mp Q i).map_eq]
lemma indep (f : ℕ → ℤ) : iIndepFun (fun i (ω : Path) => f (ω i)) (prodLaw Q) := by
  exact iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ => f) (fun _ => measurable_from_nat)
lemma map_coord (f : ℕ → ℤ) (i : ℕ) :
    (prodLaw Q).map (fun ω : Path => f (ω i)) = Q.map f := by
  change (prodLaw Q).map (f ∘ fun ω : Path => ω i) = _
  rw [← Measure.map_map measurable_from_nat (eval_mp Q i).measurable, (eval_mp Q i).map_eq]
lemma cylinder (n : ℕ) :
    (prodLaw Q) (⋂ i ∈ Finset.range n, {ω : Path | ω i = 0}) = (Q {0}) ^ n := by
  have h : iIndepFun (fun i (ω : Path) => ω i) (prodLaw Q) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ => id) (fun _ => measurable_id)
  change (prodLaw Q) (⋂ i ∈ Finset.range n, (fun ω : Path => ω i) ⁻¹' ({0} : Set ℕ)) = _
  rw [h.measure_inter_preimage_eq_mul (Finset.range n) (sets := fun _ => ({0} : Set ℕ)) (fun _ _ => MeasurableSet.singleton _)]
  have hm (i : ℕ) : (prodLaw Q) ((fun ω : Path => ω i) ⁻¹' ({0} : Set ℕ)) = Q {0} := coord_measure Q i 0
  simp only [hm, Finset.prod_const, Finset.card_range]
lemma eval_integral (g : ℕ → ℝ) (i : ℕ) : (∫ ω : Path, g (ω i) ∂prodLaw Q) = ∫ j, g j ∂Q := by
  have h := eval_mp Q i
  have hm : Measurable g := measurable_from_nat
  calc
    _ = ∫ j, g j ∂(prodLaw Q).map (fun ω => ω i) := (integral_map h.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]
lemma integral_prod (g : ℕ → ℝ) (n : ℕ) :
    (∫ ω : Path, ∏ i ∈ Finset.range n, g (ω i) ∂prodLaw Q) = (∫ j, g j ∂Q) ^ n := by
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ => g) (fun _ => measurable_from_nat)
  have hif : iIndepFun (fun i : Fin n => fun ω : Path => g (ω i)) (prodLaw Q) := hi.precomp Fin.val_injective
  have hm (i : Fin n) : AEStronglyMeasurable (fun ω : Path => g (ω i)) (prodLaw Q) :=
    ((measurable_from_nat : Measurable g).comp (eval_mp Q i).measurable).aestronglyMeasurable
  have he (ω : Path) := Fin.prod_univ_eq_prod_range (fun i => g (ω i)) n
  simpa only [he, eval_integral, Finset.prod_const, Fintype.card_fin, Finset.card_univ] using hif.integral_fun_prod_eq_prod_integral hm

def returns (M : ℕ → ℕ) (n : ℕ) : Set Path := {ω | ∑ i ∈ Finset.range n, val M (ω i) = 0}
lemma returns_meas (M : ℕ → ℕ) (n : ℕ) : MeasurableSet (returns M n) := by
  have hm (i : ℕ) : Measurable (fun ω : Path => val M (ω i)) :=
    (measurable_from_nat : Measurable (val M)).comp (measurable_pi_apply i)
  exact (Finset.measurable_sum _ (fun i _ => hm i)) (MeasurableSet.singleton (0 : ℤ))
lemma val_ge (M : ℕ → ℕ) (i : ℕ) : -1 ≤ val M i := by
  obtain _ | _ | j := i
  · norm_num [val]
  · norm_num [val]
  · simp only [val]; omega
lemma small_indices (M : ℕ → ℕ) (hM : Monotone M) (k n : ℕ) (hn : n < M k)
    (ω : Path) (hω : ω ∈ returns M n) (i : ℕ) (hi : i ∈ Finset.range n) : ω i < k+2 := by
  by_contra! h
  have hval : (n : ℤ) < val M (ω i) + 1 := by
    have hh : ω i = (ω i - 2) + 2 := by omega
    have hmk := hM (show k ≤ ω i - 2 by omega)
    conv_rhs => rw [hh, val]
    omega
  have hsum := Finset.single_le_sum (f := fun j => val M (ω j) + 1)
    (fun j _ => show 0 ≤ val M (ω j) + 1 by linarith [val_ge M (ω j)]) hi
  change ∑ j ∈ Finset.range n, val M (ω j) = 0 at hω
  rw [Finset.sum_add_distrib, hω] at hsum
  simp at hsum
  omega
noncomputable def g (M : ℕ → ℕ) (k : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  if i < k+2 then Real.exp (t * (val M i : ℝ)) else 1
lemma upper (M : ℕ → ℕ) (hM : Monotone M) (k n : ℕ) (hn : n < M k) (t : ℝ) :
    (prodLaw Q).real (returns M n) ≤ (∫ j, g M k t j ∂Q) ^ n := by
  classical
  rw [← integral_prod, ← integral_indicator_one (returns_meas M n)]
  have gnn (j : ℕ) : 0 ≤ g M k t j := by unfold g; split <;> positivity
  let C : ℝ := 1 + ∑ j ∈ Finset.range (k+2), g M k t j
  have hC : 1 ≤ C := by dsimp [C]; linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (k+2)) => gnn j)]
  have gb (j : ℕ) : g M k t j ≤ C := by
    by_cases hj : j < k+2
    · have hh := Finset.single_le_sum (f := g M k t) (fun j _ => gnn j) (Finset.mem_range.mpr hj)
      dsimp [C]; linarith
    · simpa [g, hj] using hC
  have hI : Integrable (fun ω : Path => ∏ i ∈ Finset.range n, g M k t (ω i)) (prodLaw Q) := by
    apply Integrable.of_bound (C := C ^ n)
    · exact (Finset.measurable_prod _ (fun i _ => (measurable_from_nat : Measurable (g M k t)).comp (measurable_pi_apply i))).aestronglyMeasurable
    · apply Eventually.of_forall
      intro ω
      rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => gnn _))]
      calc
        _ ≤ ∏ _i ∈ Finset.range n, C := Finset.prod_le_prod (fun i _ => gnn _) (fun i _ => gb _)
        _ = _ := by simp
  apply integral_mono ((integrable_const (1 : ℝ)).indicator (returns_meas M n)) hI
  intro ω
  by_cases hω : ω ∈ returns M n
  · rw [Set.indicator_of_mem hω]
    have hprod : ∏ i ∈ Finset.range n, g M k t (ω i) = 1 := by
      calc
        _ = ∏ i ∈ Finset.range n, Real.exp (t * (val M (ω i) : ℝ)) := by
          apply Finset.prod_congr rfl
          intro i hi
          simp [g, small_indices M hM k n hn ω hω i hi]
        _ = _ := by
          change ∑ i ∈ Finset.range n, val M (ω i) = 0 at hω
          rw [← Real.exp_sum, ← Finset.mul_sum, ← Int.cast_sum, hω]
          simp
    exact hprod.ge
  · rw [Set.indicator_of_notMem hω]
    exact Finset.prod_nonneg (fun i _ => gnn _)

set_option maxHeartbeats 1000000 in
lemma g_integral (M : ℕ → ℕ) (k : ℕ) (t : ℝ) :
    (∫ i, g M k t i ∂(law M).toMeasure) = psi M k t := by
  let f := fun i => g M k t i - 1
  have hzero (i : ℕ) (hi : i ∉ Finset.range (k+2)) : f i = 0 := by
    simp [f, g, Finset.mem_range.not.mp hi]
  have hf : Integrable f (law M).toMeasure := by
    apply law_int
    apply summable_of_ne_finset_zero (s := Finset.range (k+2))
    intro i hi
    simp [hzero i hi]
  have hg : g M k t = fun i => (1 : ℝ) + f i := by funext i; dsimp [f]; ring
  calc
    _ = 1 + ∑ i ∈ Finset.range (k+2), weight M i * f i := by
      rw [hg, integral_add (integrable_const _) hf, law_integral _ _ hf, tsum_eq_sum (s := Finset.range (k+2))]
      · simp
      · intro i hi; simp [hzero i hi]
    _ = _ := by
      unfold psi
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hsum : ∑ j ∈ Finset.range k, weight M (j + 1 + 1) * f (j + 1 + 1) =
          ∑ j ∈ Finset.range k, mass M j * (Real.exp (t * (M j + 1 : ℝ)) - 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hb : j + 1 + 1 < k + 2 := by have := Finset.mem_range.mp hj; omega
        simp [f, g, hb, weight, val, show j + 1 + 1 = j + 2 from rfl]
      rw [hsum]
      have h1 : 1 < k + 2 := by omega
      have h0 : 0 < k + 2 := by omega
      simp [f, g, h0, h1, val, weight, div_eq_mul_inv, mul_comm, add_comm]
      ring

lemma base_lower (M : ℕ → ℕ) (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ (prodLaw (law M).toMeasure).real (returns M n) := by
  let Q := (law M).toMeasure
  let A := ⋂ i ∈ Finset.range n, {ω : Path | ω i = 0}
  have hsub : A ⊆ returns M n := by
    intro ω hω
    change ∑ i ∈ Finset.range n, val M (ω i) = 0
    apply Finset.sum_eq_zero
    intro i hi
    have h := Set.mem_iInter.mp (Set.mem_iInter.mp hω i) hi
    change ω i = 0 at h
    simp [h, val]
  have hA : (prodLaw Q).real A = weight M 0 ^ n := by
    rw [measureReal_def, cylinder, law_singleton, ENNReal.toReal_pow, ENNReal.toReal_ofReal (weight_nonneg _ _)]
  have he : Real.exp (-1) ≤ weight M 0 := by
    rw [Real.exp_neg]
    refine le_trans ?_ (weight_zero M)
    have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
    linarith
  calc
    _ = Real.exp (-1) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (prodLaw Q).real A := by rw [hA]; exact pow_le_pow_left₀ (Real.exp_pos _).le he _
    _ ≤ _ := measureReal_mono hsub

lemma aper (M : ℕ → ℕ) :
    OMA.S_mo_511513.HasSpanOne {x | 0 < (prodLaw (law M).toMeasure) {ω : Path | val M (ω 0) = x}} := by
  intro a b ha
  have hpos (i : ℕ) (hi : 0 < weight M i) :
      0 < (prodLaw (law M).toMeasure) {ω : Path | val M (ω 0) = val M i} := by
    have h := measure_mono (μ := prodLaw (law M).toMeasure) (show {ω : Path | ω 0 = i} ⊆ _ from
      fun ω hω => congrArg (val M) hω)
    rw [coord_measure, law_singleton] at h
    exact (ENNReal.ofReal_pos.mpr hi).trans_le h
  by_cases h₀ : a ∣ val M 0 - b
  · refine ⟨val M 1, hpos 1 (by norm_num [weight]), ?_⟩
    intro h₁
    have he : (val M 0 - b) - (val M 1 - b) = (1 : ℤ) := by
      change (0 : ℤ) - b - (-1 - b) = 1
      omega
    have hdiv : a ∣ (1 : ℤ) := he ▸ dvd_sub h₀ h₁
    exact (not_le_of_gt ha) (Int.le_of_dvd (by norm_num) hdiv)
  · exact ⟨val M 0, hpos 0 (by linarith [weight_zero M]), h₀⟩

end OMA.LogShift

open OMA.LogShift
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511513.main) := by
  intro H
  let Q := (law LogShift.seq).toMeasure
  let P := prodLaw Q
  let X : ℕ → Path → ℤ := fun i ω => val LogShift.seq (ω i)
  let p : ℕ → ℝ := fun n => P.real (returns LogShift.seq n)
  have hm (i : ℕ) : Measurable (X i) :=
    (measurable_from_nat : Measurable (val LogShift.seq)).comp (eval_mp Q i).measurable
  have hint : Integrable (fun ω => (X 0 ω : ℝ)) P := (eval_mp Q 0).integrable_comp_of_integrable (val_int LogShift.seq)
  have hmean : (∫ ω, (X 0 ω : ℝ) ∂P) = 0 := (eval_integral Q (fun i => (val LogShift.seq i : ℝ)) 0).trans (val_mean LogShift.seq)
  have hind : iIndepFun X P := indep Q _
  have hmap (i : ℕ) : P.map (X i) = P.map (X 0) := (map_coord Q _ i).trans (map_coord Q _ 0).symm
  have hz : ∃ B : ℤ, ∀ᶠ n : ℕ in atTop, |(0 : ℤ)| ≤ B := ⟨0, by simp⟩
  have ht : Tendsto (fun n => p (n - shift n) / p n) atTop (𝓝 (1 : ℝ)) := by
    simpa only [p, measureReal_def, returns, OMA.S_mo_511513.walk, X, neg_zero] using
      H Path P X hm hind hmap hint hmean (aper LogShift.seq) shift (fun _ => 0) shift_bound hz
  have hb (n : ℕ) : Real.exp (-(n : ℝ)) ≤ p n := base_lower LogShift.seq n
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨_, t, d, L, n, _, hd, hKL, hsh, hLn, hn, hnon, hpsi⟩ := seq_good K
  have hr (i : ℕ) (hi : L ≤ i) : p (i - shift i) ≤ 2 * p i := by
    have h := hK i (hKL.trans hi)
    exact ((div_lt_iff₀ ((Real.exp_pos _).trans_le (hb i))).mp h).le
  have hlow := lower p hb L d hd hsh hr n
  have hmono : Monotone LogShift.seq := monotone_iff_forall_lt.mpr (fun j k hj => ((seq_good k).1 j hj).le)
  have hup : p n ≤ Real.exp (-2 * d * n) := by
    calc
      _ ≤ (∫ i, g LogShift.seq K t i ∂Q) ^ n := upper Q LogShift.seq hmono K n hn t
      _ = psi LogShift.seq K t ^ n := by rw [g_integral]
      _ ≤ Real.exp (-2 * d) ^ n := pow_le_pow_left₀ hnon hpsi _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have := Real.exp_le_exp.mp (hlow.trans hup)
  linarith
