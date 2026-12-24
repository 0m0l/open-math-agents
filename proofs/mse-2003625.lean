import OMAStatements.S_mse_2003625
import Mathlib
open Finset Real Nat

/-
Adapted from the formal proof by @Genbox (PR #44144), using the statement
formalized by @marcusbuffett (PR #42997).
Cubic-threshold construction and proof simplifications contributed by @rebelosa
with Codex. The original contributors retain credit for their work.
-/
open Filter Asymptotics

namespace Construction
noncomputable def threshold (j : ℕ) : ℕ := 2 ^ ((j + 1) ^ 3)
noncomputable def step (j : ℕ) (x : ℝ) : ℝ :=
  if (threshold j : ℝ) ≤ x then ((j + 1 : ℕ) * threshold j : ℕ) else 0
noncomputable def perturbation (x : ℝ) : ℝ :=
  ∑ j ∈ range (⌊x⌋₊ + 1), step j x
noncomputable def g (x : ℝ) : ℝ := x + perturbation x

lemma step_nonneg (j : ℕ) (x : ℝ) : 0 ≤ step j x := by
  unfold step
  split <;> positivity

lemma step_monotone (j : ℕ) : Monotone (step j) := by
  intro x y hxy
  unfold step
  split_ifs with hx hy
  · exact le_rfl
  · exact (hy (le_trans hx hxy)).elim
  · positivity
  · exact le_rfl

lemma perturbation_monotone : Monotone perturbation := by
  intro x y hxy
  unfold perturbation
  calc
    _ ≤ ∑ j ∈ range (⌊x⌋₊ + 1), step j y :=
      sum_le_sum (fun j _ => step_monotone j hxy)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hxy) 1))
      (fun j _ _ => step_nonneg j y)

lemma g_strictMono : StrictMono g :=
  strictMono_id.add_monotone perturbation_monotone

lemma threshold_gt (j : ℕ) : j < threshold j := by
  have h : j ≤ (j + 1) ^ 3 :=
    (le_succ j).trans (le_self_pow (by omega) (by decide))
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) h)

lemma spike_lower (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * (threshold j : ℝ) ≤ perturbation (threshold j : ℝ) := by
  have hj : j ∈ range (⌊(threshold j : ℝ)⌋₊ + 1) := by
    simp only [floor_natCast, mem_range]
    have := threshold_gt j
    omega
  have h := single_le_sum (s := range (⌊(threshold j : ℝ)⌋₊ + 1))
    (fun k _ => step_nonneg k (threshold j : ℝ)) hj
  simpa [perturbation, step, cast_mul] using h

lemma not_bigO : ¬ g =O[atTop] (fun x : ℝ => x) := by
  intro hg
  obtain ⟨C, hC⟩ := isBigO_iff.mp hg
  obtain ⟨b, hb⟩ := eventually_atTop.mp hC
  obtain ⟨j, hj⟩ := exists_nat_gt (max b C)
  have hjb : b < (j : ℝ) := lt_of_le_of_lt (le_max_left _ _) hj
  have hjC : C < (j : ℝ) := lt_of_le_of_lt (le_max_right _ _) hj
  have hx0 : (0 : ℝ) < threshold j := by dsimp [threshold]; positivity
  have hjx : (j : ℝ) < threshold j := by exact_mod_cast threshold_gt j
  have hbound := hb (threshold j : ℝ) (le_of_lt (lt_trans hjb hjx))
  simp only [norm_eq_abs, abs_of_pos hx0] at hbound
  have hupper := (le_abs_self (g (threshold j : ℝ))).trans hbound
  have hspike := spike_lower j
  dsimp [g] at hupper
  push_cast at hspike
  nlinarith [mul_pos (sub_pos.mpr hjC) hx0]

lemma idx_succ (x : ℝ) (hx : 0 ≤ x) :
    OMA.S_mse_2003625.idx (fun n => n + 1) x = range ⌊x⌋₊ := by
  ext n
  simp only [OMA.S_mse_2003625.idx, mem_filter, mem_range]
  have hcast : ((n + 1 : ℕ) : ℝ) ≤ x ↔ n + 1 ≤ ⌊x⌋₊ := (le_floor_iff hx).symm
  rw [hcast]
  omega

lemma harmonic_sum (x : ℝ) :
    (∑ n ∈ range ⌊x⌋₊, (1 : ℝ) / (n + 1 : ℕ)) = (harmonic ⌊x⌋₊ : ℝ) := by
  simp [harmonic, one_div]

lemma harmonic_lower (x : ℝ) (hx : 0 ≤ x) :
    Real.log x ≤ ∑ n ∈ range ⌊x⌋₊, (1 : ℝ) / (n + 1 : ℕ) := by
  rw [harmonic_sum]
  exact log_le_harmonic_floor x hx

lemma one_step_sum_bound (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
    (∑ n ∈ range ⌊x⌋₊, step j (x / (n + 1 : ℕ))) ≤ x * (j + 1) := by
  let t : ℝ := threshold j
  have ht : 0 < t := by dsimp [t, threshold]; positivity
  let F := (range ⌊x⌋₊).filter (fun n => t ≤ x / (n + 1 : ℕ))
  have hsub : F ⊆ range ⌊x / t⌋₊ := by
    intro n hn
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mp
      (mem_filter.mp hn).2
    have hnle : n + 1 ≤ ⌊x / t⌋₊ :=
      le_floor ((le_div_iff₀ ht).2 (by simpa [mul_comm] using hmul))
    exact mem_range.mpr (by omega)
  have hcard : F.card ≤ ⌊x / t⌋₊ := by simpa using card_le_card hsub
  have hcount : (F.card : ℝ) ≤ x / t :=
    (cast_le.mpr hcard).trans (floor_le (div_nonneg hx ht.le))
  calc
    _ = (F.card : ℝ) * t * (j + 1) := by
      simp [step, F, t, sum_ite, cast_mul, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ x * (j + 1) := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ ht).mp hcount) (by positivity)

noncomputable def weights (x : ℝ) : ℝ :=
  ∑ j ∈ range (⌊x⌋₊ + 1), if (threshold j : ℝ) ≤ x then (j + 1 : ℕ) else 0

lemma error_sum_bound (x : ℝ) (hx : 0 ≤ x) :
    (∑ n ∈ range ⌊x⌋₊, perturbation (x / (n + 1 : ℕ))) ≤ x * weights x := by
  have hdiv (n : ℕ) : x / (n + 1 : ℕ) ≤ x := by
    apply div_le_self hx
    exact_mod_cast (le_add_left 1 n)
  calc
    _ ≤ ∑ n ∈ range ⌊x⌋₊, ∑ j ∈ range (⌊x⌋₊ + 1), step j (x / (n + 1 : ℕ)) := by
      apply sum_le_sum
      intro n hn
      unfold perturbation
      apply sum_le_sum_of_subset_of_nonneg
      · apply range_mono
        exact Nat.add_le_add_right (Nat.floor_mono (hdiv n)) 1
      · intro j hj hnot
        exact step_nonneg _ _
    _ = ∑ j ∈ range (⌊x⌋₊ + 1), ∑ n ∈ range ⌊x⌋₊, step j (x / (n + 1 : ℕ)) := sum_comm
    _ ≤ ∑ j ∈ range (⌊x⌋₊ + 1), if (threshold j : ℝ) ≤ x then x * (j + 1 : ℕ) else 0 := by
      apply sum_le_sum
      intro j hj
      split_ifs with h
      · simpa using one_step_sum_bound x hx j
      · apply le_of_eq
        apply sum_eq_zero
        intro n hn
        simp only [step]
        rw [if_neg]
        exact fun h' => h (le_trans h' (hdiv n))
    _ = x * weights x := by
      simp [weights, Finset.mul_sum, mul_ite]

noncomputable def active (x : ℝ) : Finset ℕ :=
  (range (⌊x⌋₊ + 1)).filter fun j => (threshold j : ℝ) ≤ x

noncomputable def level (x : ℝ) : ℕ := (active x).sup id

lemma active_le_level (x : ℝ) (j : ℕ) (hj : (threshold j : ℝ) ≤ x) :
    j ≤ level x := by
  apply le_sup (f := id)
  refine mem_filter.mpr ⟨mem_range.mpr ?_, hj⟩
  have := le_floor hj
  have := threshold_gt j
  omega

lemma weights_bound (x : ℝ) : weights x ≤ (((level x + 1 : ℕ) : ℝ) ^ 2) := by
  unfold weights
  rw [← sum_filter]
  calc
    _ ≤ ∑ j ∈ range (level x + 1), ((j + 1 : ℕ) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_range_sup_succ (active x))
        (by intros; positivity)
    _ ≤ ∑ _j ∈ range (level x + 1), ((level x + 1 : ℕ) : ℝ) := by
      apply sum_le_sum
      intro j hj
      exact_mod_cast succ_le_of_lt (mem_range.mp hj)
    _ = _ := by simp [pow_two]; ring

lemma level_threshold (x : ℝ) (hx : 2 ≤ x) : (threshold (level x) : ℝ) ≤ x := by
  have hs : (active x).Nonempty := ⟨0, by simpa [active, threshold] using hx⟩
  have hm : level x ∈ active x := by
    simpa [level] using (sup_mem_of_nonempty (f := id) hs)
  exact (mem_filter.mp hm).2

lemma weights_nonneg (x : ℝ) : 0 ≤ weights x := by unfold weights; positivity

lemma weights_littleO_log : weights =o[atTop] Real.log := by
  apply isLittleO_iff.mpr
  intro ε hε
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (ε * Real.log 2))
  have hK' : 1 < (K : ℝ) * (ε * Real.log 2) :=
    (div_lt_iff₀ (mul_pos hε hl2)).mp hK
  filter_upwards [eventually_ge_atTop (max 2 (threshold K : ℝ))] with x hx
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hlev : K ≤ level x := active_le_level x K (le_trans (le_max_right _ _) hx)
  have hlev' : (K : ℝ) ≤ level x := by exact_mod_cast hlev
  have hlog : ((level x : ℝ) + 1) ^ 3 * Real.log 2 ≤ Real.log x := by
    have ht : (0 : ℝ) < threshold (level x) := by dsimp [threshold]; positivity
    simpa [threshold, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow]
      using log_le_log ht (level_threshold x hx2)
  have hscale : 1 ≤ ε * Real.log 2 * ((level x : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_right hlev' (mul_pos hε hl2).le
    nlinarith [mul_pos hε hl2]
  have hsquare := mul_le_mul_of_nonneg_right hscale (sq_nonneg ((level x : ℝ) + 1))
  have hlog' := mul_le_mul_of_nonneg_left hlog hε.le
  have hw := weights_bound x
  rw [norm_eq_abs, abs_of_nonneg (weights_nonneg x), norm_eq_abs,
    abs_of_nonneg (log_nonneg (by linarith : 1 ≤ x))]
  push_cast at hw
  nlinarith

noncomputable def H (x : ℝ) : ℝ :=
  ∑ n ∈ range ⌊x⌋₊, (1 : ℝ) / (n + 1 : ℕ)

noncomputable def error (x : ℝ) : ℝ :=
  ∑ n ∈ range ⌊x⌋₊, perturbation (x / (n + 1 : ℕ))

lemma perturbation_nonneg (x : ℝ) : 0 ≤ perturbation x :=
  sum_nonneg fun j _ => step_nonneg j x

lemma error_nonneg (x : ℝ) : 0 ≤ error x :=
  sum_nonneg fun n _ => perturbation_nonneg _

lemma error_littleO : error =o[atTop] (fun x => x * H x) := by
  have he : error =O[atTop] (fun x => x * weights x) := by
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [norm_eq_abs, abs_of_nonneg (error_nonneg x), norm_eq_abs,
      abs_of_nonneg (mul_nonneg hx (weights_nonneg x))]
    exact error_sum_bound x hx
  have hh : Real.log =O[atTop] H := by
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hl := log_nonneg hx
    have hH : Real.log x ≤ H x := harmonic_lower x (by linarith)
    simpa only [norm_eq_abs, abs_of_nonneg hl,
      abs_of_nonneg (hl.trans hH)] using hH
  exact he.trans_isLittleO ((isBigO_refl (fun x : ℝ => x) atTop).mul_isLittleO
    (weights_littleO_log.trans_isBigO hh))

lemma sum_equivalent :
    ((fun x : ℝ => ∑ n ∈ OMA.S_mse_2003625.idx (fun n => n + 1) x, g (x / ((n + 1 : ℕ) : ℝ))) ~[atTop]
      (fun x : ℝ => x * ∑ n ∈ OMA.S_mse_2003625.idx (fun n => n + 1) x, 1 / ((n + 1 : ℕ) : ℝ))) := by
  have he : (fun x : ℝ => x * H x + error x) ~[atTop] (fun x => x * H x) :=
    (Asymptotics.IsEquivalent.refl).add_isLittleO error_littleO
  apply (he.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [idx_succ x hx]
    simp [g, H, error, sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [idx_succ x hx]
    rfl

end Construction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2003625.main) := by
  intro h
  have hbad := h (fun n => n + 1) (by intro a b hab; exact Nat.add_lt_add_right hab 1) (by omega) Construction.g Construction.g_strictMono Construction.sum_equivalent
  exact Construction.not_bigO hbad
