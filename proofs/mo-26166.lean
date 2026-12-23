import OMAStatements.S_mo_26166
import Mathlib

open OMA.S_mo_26166
open scoped BigOperators

namespace OMA.Mo26166

private theorem prob_sum {n : ℕ} (w : Weight n) {i j : Fin n} (h : i ≠ j) :
    prob n w i j = ∑ r : Ranking n, if r i < r j then w r else 0 := by
  rw [prob, if_neg h, Finset.sum_filter]

private theorem prob_pos_of_ne {n : ℕ} {w : Weight n} (hw : admissible n w)
    {i j : Fin n} (h : i ≠ j) : 0 < prob n w i j := by
  have hex : ∃ r : Ranking n, r i < r j := by
    rcases lt_or_gt_of_ne h with hij | hji
    · exact ⟨Equiv.refl _, hij⟩
    · refine ⟨Equiv.swap i j, ?_⟩
      simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using hji
  obtain ⟨r, hr⟩ := hex
  rw [prob, if_neg h]
  exact Finset.sum_pos' (fun s _ ↦ (hw.1 s).le) ⟨r, by simp [hr], hw.1 r⟩

private theorem prob_bounds {n : ℕ} {w : Weight n} (hw : admissible n w) (i j : Fin n) :
    0 < prob n w i j ∧ prob n w i j < 1 ∧ prob n w i j + prob n w j i = 1 := by
  by_cases h : i = j
  · subst j
    norm_num [prob]
  have hsum : prob n w i j + prob n w j i = 1 := by
    rw [prob_sum w h, prob_sum w (Ne.symm h), ← Finset.sum_add_distrib, ← hw.2]
    apply Finset.sum_congr rfl
    intro r _
    rcases lt_or_gt_of_ne (r.injective.ne h) with hij | hji
    · simp [hij, hij.not_gt]
    · simp [hji, hji.not_gt]
  have hp := prob_pos_of_ne hw h
  have hq := prob_pos_of_ne hw (Ne.symm h)
  exact ⟨hp, by linarith, hsum⟩

private theorem triangle {n : ℕ} {w : Weight n} (hw : admissible n w)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    1 ≤ prob n w i j + prob n w j k + prob n w k i ∧
      prob n w i j + prob n w j k + prob n w k i ≤ 2 := by
  -- A strict total order satisfies one or two of the three cyclic comparisons.
  have hcycle (r : Ranking n) :
      let s := (if r i < r j then w r else 0) + (if r j < r k then w r else 0) +
        (if r k < r i then w r else 0)
      w r ≤ s ∧ s ≤ w r + w r := by
    have hij' := r.injective.ne hij
    have hjk' := r.injective.ne hjk
    have hki' := r.injective.ne hki
    dsimp
    split_ifs <;> (try constructor <;> linarith only [hw.1 r]) <;> omega
  rw [prob_sum w hij, prob_sum w hjk, prob_sum w hki,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  constructor
  · rw [← hw.2]
    exact Finset.sum_le_sum fun r _ ↦ (hcycle r).1
  · calc
      _ ≤ ∑ r : Ranking n, (w r + w r) := Finset.sum_le_sum fun r _ ↦ (hcycle r).2
      _ = 2 := by rw [Finset.sum_add_distrib, hw.2]; norm_num

private theorem continuous_prob (n : ℕ) (i j : Fin n) :
    Continuous (fun w : Weight n ↦ prob n w i j) := by
  by_cases h : i = j
  · simpa only [prob, if_pos h] using
      (continuous_const : Continuous (fun _ : Weight n ↦ (1 / 2 : ℝ)))
  · simp only [prob, if_neg h]
    exact continuous_finsetSum _ fun r _ ↦ continuous_apply r

private theorem continuousOn_loss {n : ℕ} (W : Fin n → Fin n → ℕ) (lambda : ℝ) :
    ContinuousOn (loss n W lambda) {w | admissible n w} := by
  unfold loss
  refine (continuousOn_finsetSum _ fun i _ ↦
    continuousOn_finsetSum _ fun j _ ↦ ?_).neg.sub
      (continuousOn_const.mul (continuousOn_finsetSum _ fun r _ ↦ ?_))
  · by_cases h : i = j
    · simp only [if_pos h]
      exact continuousOn_const
    · simp only [if_neg h]
      exact continuousOn_const.mul ((continuous_prob n i j).continuousOn.log
        fun w hw ↦ (prob_bounds hw i j).1.ne')
  · exact (continuous_apply r).continuousOn.log fun w hw ↦ (hw.1 r).ne'

private theorem weight_le_one {n : ℕ} {w : Weight n} (hw : admissible n w) (r : Ranking n) :
    w r ≤ 1 := by
  rw [← hw.2]
  exact Finset.single_le_sum (fun s _ ↦ (hw.1 s).le) (Finset.mem_univ r)

private theorem loss_ge_coordinate {n : ℕ} (W : Fin n → Fin n → ℕ) {lambda : ℝ} (hlambda : 0 < lambda)
    {w : Weight n} (hw : admissible n w) (r : Ranking n) :
    -(lambda * Real.log (w r)) ≤ loss n W lambda w := by
  have hn (s : Ranking n) : 0 ≤ -Real.log (w s) :=
    neg_nonneg.mpr (Real.log_nonpos (hw.1 s).le (weight_le_one hw s))
  have hprior := Finset.single_le_sum (fun s _ ↦ hn s) (Finset.mem_univ r)
  rw [Finset.sum_neg_distrib] at hprior
  have hdata : (∑ i : Fin n, ∑ j : Fin n,
      if i = j then 0 else (W i j : ℝ) * Real.log (prob n w i j)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
    have hp := prob_bounds hw i j
    split_ifs
    · exact le_rfl
    · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (Real.log_nonpos hp.1.le hp.2.1.le)
  unfold loss
  linarith only [hdata, mul_le_mul_of_nonneg_left hprior hlambda.le]

private theorem uniform_exists (n : ℕ) : ∃ w : Weight n, admissible n w := by
  have hcard : 0 < (Fintype.card (Ranking n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Ranking n)
  refine ⟨fun _ ↦ (Fintype.card (Ranking n) : ℝ)⁻¹, fun _ ↦ inv_pos.mpr hcard, ?_⟩
  simp [hcard.ne']

private theorem exists_minimizer {n : ℕ} (W : Fin n → Fin n → ℕ) {lambda : ℝ} (hlambda : 0 < lambda) :
    ∃ w : Weight n, admissible n w ∧
      ∀ v : Weight n, admissible n v → loss n W lambda w ≤ loss n W lambda v := by
  obtain ⟨u, hu⟩ := uniform_exists n
  -- Each logarithmic barrier summand gives a positive lower bound on its coordinate.
  let δ := Real.exp (-loss n W lambda u / lambda)
  have hδ : 0 < δ := Real.exp_pos _
  let K : Set (Weight n) :=
    Set.Icc (fun _ ↦ δ) (fun _ ↦ 1) ∩ {v | ∑ r : Ranking n, v r = 1}
  have hsub {v : Weight n} (hv : admissible n v) (hle : loss n W lambda v ≤ loss n W lambda u) :
      v ∈ K := by
    refine ⟨⟨fun r ↦ ?_, fun r ↦ weight_le_one hv r⟩, hv.2⟩
    change Real.exp (-loss n W lambda u / lambda) ≤ v r
    rw [← Real.le_log_iff_exp_le (hv.1 r), div_le_iff₀ hlambda]
    linarith only [(loss_ge_coordinate W hlambda hv r).trans hle]
  have hK {v : Weight n} (hv : v ∈ K) : admissible n v :=
    ⟨fun r ↦ hδ.trans_le (hv.1.1 r), hv.2⟩
  have hcompact : IsCompact K := by
    apply isCompact_Icc.inter_right
    exact isClosed_singleton.preimage (continuous_finsetSum _ fun r _ ↦ continuous_apply r)
  have huK := hsub hu le_rfl
  obtain ⟨w, hw, hmin⟩ := hcompact.exists_isMinOn ⟨u, huK⟩
    ((continuousOn_loss W lambda).mono fun _ hv ↦ hK hv)
  refine ⟨w, hK hw, fun v hv ↦ ?_⟩
  by_cases hle : loss n W lambda v ≤ loss n W lambda u
  · exact hmin (hsub hv hle)
  · exact (hmin huK).trans (le_of_not_ge hle)

private theorem minimizer_unique {n : ℕ} (W : Fin n → Fin n → ℕ) {lambda : ℝ}
    (hlambda : 0 < lambda) {w v : Weight n} (hw : admissible n w) (hv : admissible n v)
    (hmin : ∀ u : Weight n, admissible n u → loss n W lambda w ≤ loss n W lambda u)
    (heq : loss n W lambda v = loss n W lambda w) : v = w := by
  by_contra hne
  obtain ⟨r, hr⟩ := Function.ne_iff.mp (Ne.symm hne)
  let t : ℝ := 1 / 2
  have ht : 0 < t := by norm_num [t]
  have htt : t + t = 1 := by norm_num [t]
  let m : Weight n := fun s ↦ t * w s + t * v s
  have hm : admissible n m := by
    refine ⟨fun s ↦ add_pos (mul_pos ht (hw.1 s)) (mul_pos ht (hv.1 s)), ?_⟩
    simp only [m, Finset.sum_add_distrib, ← Finset.mul_sum, hw.2, hv.2, mul_one, htt]
  have hprob (i j : Fin n) : prob n m i j = t * prob n w i j + t * prob n v i j := by
    by_cases h : i = j
    · simp only [prob, if_pos h, ← add_mul, htt, one_mul]
    · simp only [prob, if_neg h, m, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlog {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      t * Real.log a + t * Real.log b ≤ Real.log (t * a + t * b) := by
    simpa only [smul_eq_mul] using
      strictConcaveOn_log_Ioi.concaveOn.2 ha hb ht.le ht.le htt
  let term (u : Weight n) (i j : Fin n) :=
    if i = j then 0 else (W i j : ℝ) * Real.log (prob n u i j)
  have hdata : t * (∑ i, ∑ j, term w i j) + t * (∑ i, ∑ j, term v i j) ≤
      ∑ i, ∑ j, term m i j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases h : i = j
    · simp [term, h]
    · simp only [term, if_neg h]
      have hlogprob := hlog (prob_pos_of_ne hw h) (prob_pos_of_ne hv h)
      rw [← hprob] at hlogprob
      linarith only [mul_le_mul_of_nonneg_left hlogprob (Nat.cast_nonneg (W i j) : 0 ≤ (W i j : ℝ))]
  -- The prior gives a strict midpoint inequality at a coordinate where the weights differ.
  have hprior : t * (∑ s, Real.log (w s)) + t * (∑ s, Real.log (v s)) <
      ∑ s, Real.log (m s) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun s _ ↦ hlog (hw.1 s) (hv.1 s)) ⟨r, Finset.mem_univ _, ?_⟩
    simpa only [m, smul_eq_mul] using
      strictConcaveOn_log_Ioi.2 (hw.1 r) (hv.1 r) hr ht ht htt
  have hlt : loss n W lambda m < t * loss n W lambda w + t * loss n W lambda v := by
    change -(∑ i, ∑ j, term m i j) - lambda * (∑ s, Real.log (m s)) <
      t * (-(∑ i, ∑ j, term w i j) - lambda * (∑ s, Real.log (w s))) +
      t * (-(∑ i, ∑ j, term v i j) - lambda * (∑ s, Real.log (v s)))
    linarith only [hdata, mul_lt_mul_of_pos_left hprior hlambda]
  rw [heq, ← add_mul, htt, one_mul] at hlt
  exact (not_lt_of_ge (hmin m hm)) hlt

end OMA.Mo26166

open OMA.Mo26166 in
theorem OMA.solution : type_of% @OMA.S_mo_26166.main := by
  intro n W lambda hlambda
  obtain ⟨w, hw, hmin⟩ := exists_minimizer W hlambda
  exact ⟨w, hw, hmin, fun _ hv heq ↦ minimizer_unique W hlambda hw hv hmin heq,
    prob_bounds hw, fun _ _ _ hij hjk hki ↦ triangle hw hij hjk hki⟩
