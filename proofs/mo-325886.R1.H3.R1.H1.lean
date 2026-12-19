import OMAReductions.R_mo_325886_R1_H3_R1

/-!
# Euler's partition product inside the open unit interval

Weiyi Wang's formal partition product in Mathlib identifies the coefficient at
each degree. The finite products of geometric series satisfy the Cauchy product
formula. For a real argument t in (0,1), choose r between t and 1. Boundedness
of the finite products at r bounds their degree-n terms at t by C (t/r)^n.
Tannery's theorem now gives the infinite product identity at t.
-/

open Filter Finset PowerSeries Topology
open scoped PowerSeries.WithPiTopology

namespace HuchtEulerProduct

private noncomputable def factor (k : ℕ) : ℕ⟦X⟧ :=
  1 + ∑' j : ℕ, (X : ℕ⟦X⟧)^((k+1)*(j+1))

private lemma coeff_factor (k n : ℕ) :
    coeff n (factor k) = if (k+1) ∣ n then 1 else 0 := by
  have hs : Summable (fun j : ℕ => (X : ℕ⟦X⟧)^((k+1)*(j+1))) := by
    simpa [PowerSeries.smul_eq_C_mul] using Nat.Partition.summable_genFun_term (fun _ _ => (1 : ℕ)) k
  rw [factor, map_add, hs.map_tsum _ (WithPiTopology.continuous_coeff _ _)]
  simp only [coeff_one, coeff_X_pow]
  by_cases h0 : n = 0
  · subst n
    simp
  rw [if_neg h0, zero_add]
  split_ifs with hd
  · obtain ⟨j, rfl⟩ := hd
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by rintro rfl; simp at h0)
    rw [tsum_eq_single j]
    · simp
    · intro l hl
      simp [Ne.symm hl]
  · have h (j : ℕ) : n ≠ (k+1)*(j+1) := fun e => hd ⟨j+1,e⟩
    simp [h]

private noncomputable def weighted (t : ℝ) (P : ℕ⟦X⟧) (n : ℕ) : ℝ := ((coeff (R := ℕ) n P : ℕ) : ℝ)*t^n

private lemma eval_one (t : ℝ) : HasSum (weighted t 1) 1 := by
  convert! hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
  ext n
  by_cases h : n = 0 <;> simp [weighted, h]

private lemma eval_factor (k : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    HasSum (weighted t (factor k)) (1-t^(k+1))⁻¹ := by
  have hi : Function.Injective (fun j : ℕ => (k+1)*j) := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h
  apply (hi.hasSum_iff ?_).mp
  · simpa [Function.comp_def, weighted, coeff_factor, pow_mul] using
      hasSum_geometric_of_lt_one (pow_nonneg ht.le (k+1)) (pow_lt_one₀ ht.le ht' (by omega : k+1 ≠ 0))
  · intro n hn
    have hd : ¬ (k+1) ∣ n := by
      rintro ⟨j, rfl⟩
      exact hn ⟨j,rfl⟩
    simp [weighted, coeff_factor, hd]

private lemma eval_mul {t x y : ℝ} {A B : ℕ⟦X⟧}
    (ha : HasSum (weighted t A) x) (hb : HasSum (weighted t B) y) :
    HasSum (weighted t (A*B)) (x*y) := by
  have hab := summable_mul_of_summable_norm ha.summable.norm hb.summable.norm
  have hc := (summable_sum_mul_antidiagonal_of_summable_mul hab).hasSum
  rw [← ha.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb.summable hab,
    ha.tsum_eq, hb.tsum_eq] at hc
  convert! hc using 1
  ext n
  simp only [weighted, coeff_mul, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hn : p.1 + p.2 = n := by simpa using hp
  rw [← hn, pow_add]
  ring

private noncomputable def partialSeries (N : ℕ) : ℕ⟦X⟧ :=
  ∏ k ∈ range N, factor k

private lemma eval_partial {t : ℝ} (ht : 0 < t) (ht' : t < 1) (N : ℕ) :
    HasSum (weighted t (partialSeries N)) (∏ k ∈ range N, (1-t^(k+1))⁻¹) := by
  induction N with
  | zero => simpa [partialSeries] using eval_one t
  | succ N ih =>
    simpa only [partialSeries, prod_range_succ] using eval_mul ih (eval_factor N ht ht')

private lemma partial_limit {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Tendsto (fun N => ∏ k ∈ range N, (1-t^(k+1))⁻¹) atTop
      (𝓝 ((∏' k : ℕ, (1-t^(k+1)))⁻¹)) := by
  have hs : Summable (fun k : ℕ => -t^(k+1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one ht.le ht')).neg
  have hl : Summable (fun k : ℕ => Real.log (1-t^(k+1))) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs
  have hpos (k : ℕ) : 0 < 1-t^(k+1) := by
    exact sub_pos.mpr (pow_lt_one₀ ht.le ht' (by omega))
  have hp := Real.hasProd_of_hasSum_log hpos hl.hasSum
  simpa only [hp.tprod_eq, Finset.prod_inv_distrib] using
    hp.tendsto_prod_nat.inv₀ (Real.exp_ne_zero _)

private lemma coefficient_limit (n : ℕ) :
    Tendsto (fun N => coeff n (partialSeries N)) atTop (𝓝 (Fintype.card (Nat.Partition n))) := by
  have hp : HasProd factor (Nat.Partition.genFun (fun _ _ => (1 : ℕ))) := by
    change HasProd (fun k : ℕ => 1 + ∑' j : ℕ, (X : ℕ⟦X⟧)^((k+1)*(j+1))) _
    simpa [PowerSeries.smul_eq_C_mul] using Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℕ))
  have hc := (WithPiTopology.continuous_coeff ℕ n).continuousAt.tendsto.comp hp.tendsto_prod_nat
  simpa [partialSeries, Nat.Partition.coeff_genFun, Finsupp.prod] using hc

theorem euler_partition_product (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    HasSum (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ)*t^n)
      ((∏' k : ℕ, (1-t^(k+1)))⁻¹) := by
  obtain ⟨r, htr, hr1⟩ := exists_between ht'
  have hr := ht.trans htr
  obtain ⟨C, hC⟩ := (partial_limit hr hr1).bddAbove_range
  have ratio : 0 ≤ t/r := div_nonneg ht.le hr.le
  have hs := (summable_geometric_of_lt_one ratio ((div_lt_one hr).mpr htr)).mul_left C
  have hb (N n : ℕ) : ‖weighted t (partialSeries N) n‖ ≤ C*(t/r)^n := by
    have eval := eval_partial hr hr1 N
    have hcoeff := eval.summable.le_tsum n (fun j _ => by dsimp [weighted]; positivity)
    rw [eval.tsum_eq] at hcoeff
    have hle := hcoeff.trans (hC ⟨N,rfl⟩)
    rw [Real.norm_of_nonneg (show 0 ≤ weighted t (partialSeries N) n by dsimp [weighted]; positivity)]
    calc
      weighted t (partialSeries N) n = weighted r (partialSeries N) n * (t/r)^n := by
        simp only [weighted, div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (pow_nonneg ratio n)
  have htend (n : ℕ) : Tendsto (fun N => weighted t (partialSeries N) n) atTop
      (𝓝 ((Fintype.card (Nat.Partition n) : ℝ)*t^n)) := by
    exact ((continuous_of_discreteTopology (f := fun j : ℕ => (j : ℝ))).continuousAt.tendsto.comp
      (coefficient_limit n)).mul_const _
  have hg := hs.of_norm_bounded (fun n => le_of_tendsto (tendsto_norm.comp (htend n))
    (Eventually.of_forall (fun N => hb N n)))
  have hlim := tendsto_tsum_of_dominated_convergence hs htend (Eventually.of_forall hb)
  have heq := fun N => (eval_partial ht ht' N).tsum_eq
  simp_rw [heq] at hlim
  exact hg.hasSum_iff.mpr (tendsto_nhds_unique hlim (partial_limit ht ht'))

end HuchtEulerProduct

theorem OMA.solution : OMA.R_mo_325886_R1_H3_R1.H1 :=
  HuchtEulerProduct.euler_partition_product
