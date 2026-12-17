import OMAStatements.S_mo_26166
import Mathlib

/-!
Positive masses on all permutations give consistent pair probabilities. The log
penalty keeps all sufficiently good candidates away from the boundary. The
objective attains its minimum on the resulting compact part of the simplex, and
strict midpoint convexity of the penalty makes the minimizer unique.
-/

open Finset Set
open scoped BigOperators
open OMA.S_mo_26166

namespace RankingEstimator

private theorem prob_sum {n : ℕ} (w : Weight n) {i j : Fin n} (h : i ≠ j) :
    prob n w i j = ∑ r : Ranking n, if r i < r j then w r else 0 := by
  rw [prob, if_neg h, Finset.sum_filter]

private lemma weight_le_one {n : ℕ} {w : Weight n} (hw : admissible n w)
    (r : Ranking n) : w r ≤ 1 := by
  rw [← hw.2]
  exact Finset.single_le_sum (fun s _ => (hw.1 s).le) (mem_univ r)

private theorem prob_pos {n : ℕ} {w : Weight n} (hw : admissible n w) (i j : Fin n) :
    0 < prob n w i j := by
  by_cases h : i = j
  · norm_num [prob, h]
  have hr : ∃ r : Ranking n, r i < r j := by
    by_cases hij : i < j
    · exact ⟨Equiv.refl _, hij⟩
    · exact ⟨Equiv.swap i j, by
        simpa using lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm h)⟩
  obtain ⟨r, hr⟩ := hr
  rw [prob_sum w h]
  apply Finset.sum_pos'
  · intro s _
    split <;> simp [(hw.1 s).le]
  · exact ⟨r, mem_univ _, by simpa [hr] using hw.1 r⟩

private theorem prob_add_flip {n : ℕ} {w : Weight n} (hw : admissible n w)
    (i j : Fin n) : prob n w i j + prob n w j i = 1 := by
  by_cases h : i = j
  · norm_num [prob, h]
  rw [prob_sum w h, prob_sum w (Ne.symm h), ← Finset.sum_add_distrib, ← hw.2]
  apply Finset.sum_congr rfl
  intro r _
  rcases lt_or_gt_of_ne (r.injective.ne h) with hlt | hgt
  · simp [hlt, hlt.not_gt]
  · simp [hgt, hgt.not_gt]

private theorem prob_lt_one {n : ℕ} {w : Weight n} (hw : admissible n w)
    (i j : Fin n) : prob n w i j < 1 := by
  linarith [prob_pos hw j i, prob_add_flip hw i j]

private theorem prob_triangle {n : ℕ} {w : Weight n} (hw : admissible n w)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    1 ≤ prob n w i j + prob n w j k + prob n w k i ∧
      prob n w i j + prob n w j k + prob n w k i ≤ 2 := by
  rw [prob_sum w hij, prob_sum w hjk, prob_sum w hki, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have hterm (r : Ranking n) :
      let s := (if r i < r j then w r else 0) + (if r j < r k then w r else 0) +
        (if r k < r i then w r else 0)
      w r ≤ s ∧ s ≤ 2 * w r := by
    have eij : r i ≠ r j := r.injective.ne hij
    have ejk : r j ≠ r k := r.injective.ne hjk
    have eki : r k ≠ r i := r.injective.ne hki
    have hw0 := (hw.1 r).le
    dsimp
    split_ifs <;> (first | omega | constructor <;> linarith)
  constructor
  · rw [← hw.2]
    exact Finset.sum_le_sum (fun r _ => (hterm r).1)
  · calc
      _ ≤ ∑ r : Ranking n, 2 * w r := Finset.sum_le_sum (fun r _ => (hterm r).2)
      _ = 2 := by rw [← Finset.mul_sum, hw.2, mul_one]

private noncomputable def midpoint {n : ℕ} (u v : Weight n) : Weight n := fun r => (u r + v r) / 2

private lemma midpoint_admissible {n : ℕ} {u v : Weight n}
    (hu : admissible n u) (hv : admissible n v) : admissible n (midpoint u v) := by
  refine ⟨fun r => div_pos (add_pos (hu.1 r) (hv.1 r)) (by norm_num), ?_⟩
  change (∑ r : Ranking n, (u r + v r) / 2) = 1
  rw [← Finset.sum_div, Finset.sum_add_distrib, hu.2, hv.2]
  norm_num

private lemma midpoint_prob {n : ℕ} (u v : Weight n) (i j : Fin n) :
    prob n (midpoint u v) i j = (prob n u i j + prob n v i j) / 2 := by
  by_cases h : i = j
  · norm_num [prob, h]
  simp only [prob, if_neg h]
  change (∑ r ∈ Finset.univ.filter (fun r : Ranking n => r i < r j), (u r + v r) / 2) = _
  rw [← Finset.sum_div, Finset.sum_add_distrib]

private lemma log_midpoint_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log x + Real.log y) / 2 ≤ Real.log ((x + y) / 2) := by
  have hc := strictConcaveOn_log_Ioi.concaveOn
  have h := hc.2 hx hy
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  calc
    _ = (1 / 2) * Real.log x + (1 / 2) * Real.log y := by ring
    _ ≤ Real.log ((1 / 2) * x + (1 / 2) * y) := h
    _ = _ := congrArg Real.log (by ring)

private lemma log_midpoint_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    (Real.log x + Real.log y) / 2 < Real.log ((x + y) / 2) := by
  have h := strictConcaveOn_log_Ioi.2 hx hy hxy
    (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  calc
    _ = (1 / 2) * Real.log x + (1 / 2) * Real.log y := by ring
    _ < Real.log ((1 / 2) * x + (1 / 2) * y) := h
    _ = _ := congrArg Real.log (by ring)

private noncomputable def obs {n : ℕ} (W : Fin n → Fin n → ℕ) (w : Weight n) (i j : Fin n) : ℝ :=
  if i = j then 0 else (W i j : ℝ) * Real.log (prob n w i j)

private lemma loss_eq {n : ℕ} (W : Fin n → Fin n → ℕ) (lam : ℝ) (w : Weight n) :
    loss n W lam w = -(∑ i, ∑ j, obs W w i j) - lam * ∑ r, Real.log (w r) := rfl

private lemma loss_midpoint_lt {n : ℕ} (W : Fin n → Fin n → ℕ) {lam : ℝ}
    (hlam : 0 < lam) {u v : Weight n} (hu : admissible n u) (hv : admissible n v)
    (hne : u ≠ v) : loss n W lam (midpoint u v) < (loss n W lam u + loss n W lam v) / 2 := by
  have hk : ∃ r, u r ≠ v r := by
    by_contra! hz
    exact hne (funext hz)
  obtain ⟨r, hr⟩ := hk
  have hlog : (∑ r : Ranking n, (Real.log (u r) + Real.log (v r))) / 2 <
      ∑ r, Real.log (midpoint u v r) := by
    rw [Finset.sum_div]
    exact Finset.sum_lt_sum (fun s _ => log_midpoint_le (hu.1 s) (hv.1 s))
      ⟨r, mem_univ _, log_midpoint_lt (hu.1 r) (hv.1 r) hr⟩
  have hobs : (∑ i : Fin n, ∑ j : Fin n, (obs W u i j + obs W v i j)) / 2 ≤
      ∑ i, ∑ j, obs W (midpoint u v) i j := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hij : i = j
    · simp [obs, hij]
    simp only [obs, if_neg hij, midpoint_prob]
    have h := mul_le_mul_of_nonneg_left
      (log_midpoint_le (prob_pos hu i j) (prob_pos hv i j)) (Nat.cast_nonneg (W i j))
    convert h using 1
    ring
  simp_rw [Finset.sum_add_distrib] at hlog hobs
  rw [loss_eq, loss_eq, loss_eq]
  have hpen := mul_lt_mul_of_pos_left hlog hlam
  nlinarith only [hobs, hpen]

private theorem loss_lower {n : ℕ} (W : Fin n → Fin n → ℕ) {lam : ℝ}
    (hlam : 0 < lam) {w : Weight n} (hw : admissible n w) (r : Ranking n) :
    lam * (-Real.log (w r)) ≤ loss n W lam w := by
  have hobs : (∑ i, ∑ j, obs W w i j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    unfold obs
    split_ifs
    · exact le_rfl
    · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (Real.log_nonpos (prob_pos hw i j).le (prob_lt_one hw i j).le)
  have hs := Finset.single_le_sum (f := fun s : Ranking n => -Real.log (w s))
    (fun s _ => neg_nonneg.mpr (Real.log_nonpos (hw.1 s).le (weight_le_one hw s))) (mem_univ r)
  rw [Finset.sum_neg_distrib] at hs
  have h := mul_le_mul_of_nonneg_left hs hlam.le
  rw [loss_eq]
  linarith

private lemma loss_continuous {n : ℕ} (W : Fin n → Fin n → ℕ) (lam : ℝ) :
    ContinuousOn (loss n W lam) {w | admissible n w} := by
  change ContinuousOn (fun w : Weight n => -(∑ i, ∑ j, obs W w i j) -
    lam * ∑ r, Real.log (w r)) _
  apply ContinuousOn.sub
  · apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    by_cases h : i = j
    · simpa [obs, h] using
        (continuousOn_const : ContinuousOn (fun _ : Weight n => (0 : ℝ)) {w | admissible n w})
    simp only [obs, if_neg h]
    apply continuousOn_const.mul
    apply ContinuousOn.log
    · simp only [prob, if_neg h]
      exact (continuous_finsetSum _ (fun r _ => continuous_apply r)).continuousOn
    · exact fun w hw => (prob_pos hw i j).ne'
  · apply continuousOn_const.mul
    apply continuousOn_finsetSum
    intro r _
    apply ContinuousOn.log (continuous_apply r).continuousOn
    exact fun w hw => (hw.1 r).ne'

private theorem best_weight {n : ℕ} (W : Fin n → Fin n → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ w : Weight n, admissible n w ∧
      ∀ v : Weight n, admissible n v → loss n W lam w ≤ loss n W lam v := by
  let w₀ : Weight n := fun _ => (Fintype.card (Ranking n) : ℝ)⁻¹
  have hc : 0 < (Fintype.card (Ranking n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Ranking n))
  have hw₀ : admissible n w₀ := by
    refine ⟨fun _ => inv_pos.mpr hc, ?_⟩
    simp [w₀, hc.ne']
  let L := loss n W lam w₀
  let δ := Real.exp (-(L / lam))
  have hδ : 0 < δ := Real.exp_pos _
  let K : Set (Weight n) := (Set.univ.pi fun _ => Set.Icc δ 1) ∩ {w | ∑ r, w r = 1}
  have hsub : K ⊆ {w | admissible n w} := by
    intro w hw
    exact ⟨fun r => hδ.trans_le (hw.1 r (mem_univ r)).1, hw.2⟩
  have good_mem {w : Weight n} (hw : admissible n w) (hL : loss n W lam w ≤ L) : w ∈ K := by
    refine ⟨fun r _ => ⟨?_, weight_le_one hw r⟩, hw.2⟩
    have h := (loss_lower W hlam hw r).trans hL
    have hd : -Real.log (w r) ≤ L / lam :=
      (le_div_iff₀ hlam).mpr (by simpa [mul_comm] using h)
    have he := Real.exp_le_exp.mpr (show -(L / lam) ≤ Real.log (w r) by linarith)
    simpa [δ, Real.exp_log (hw.1 r)] using he
  have hcomp : IsCompact K := by
    apply (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    exact isClosed_eq (continuous_finsetSum _ (fun r _ => continuous_apply r)) continuous_const
  have hw₀K : w₀ ∈ K := good_mem hw₀ le_rfl
  obtain ⟨w, hwK, hwmin⟩ :=
    hcomp.exists_isMinOn ⟨w₀, hw₀K⟩ ((loss_continuous W lam).mono hsub)
  refine ⟨w, hsub hwK, ?_⟩
  intro v hv
  by_cases hs : loss n W lam v ≤ L
  · exact hwmin (good_mem hv hs)
  · exact (hwmin hw₀K).trans (le_of_not_ge hs)

end RankingEstimator

open RankingEstimator in
theorem OMA.solution : type_of% @OMA.S_mo_26166.main := by
  intro n W lam hlam
  obtain ⟨w, hw, hmin⟩ := best_weight W hlam
  refine ⟨w, hw, hmin, ?_, ?_, ?_⟩
  · intro v hv heq
    by_contra hne
    have hmid := loss_midpoint_lt W hlam hv hw hne
    have h := hmin (midpoint v w) (midpoint_admissible hv hw)
    linarith
  · intro i j
    exact ⟨prob_pos hw i j, prob_lt_one hw i j, prob_add_flip hw i j⟩
  · exact fun _ _ _ hij hjk hki => prob_triangle hw hij hjk hki
