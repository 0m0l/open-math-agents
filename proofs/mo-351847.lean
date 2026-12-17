import OMAStatements.S_mo_351847

open OMA.S_mo_351847
open scoped BigOperators InnerProductSpace Topology

namespace OMA.P_mo_351847

def pt (i : Fin 8) : ℕ := 2 ^ i.val

def rv (i j : Fin 8) : ℕ :=
  match (i.val - j.val) + (j.val - i.val) with
  | 0 => 2
  | 1 => 6
  | 2 => 10
  | 3 => 6
  | 4 => 34
  | 5 => 66
  | 6 => 130
  | _ => 258

lemma rad_list {n : ℕ} (l : List ℕ) (h₁ : l.prod = n)
    (h₂ : ∀ p ∈ l, Nat.Prime p) : rad n = ∏ p ∈ l.toFinset, p := by
  unfold rad Nat.primeFactors
  rw [← List.toFinset_eq_of_perm _ _ (Nat.primeFactorsList_unique h₁ h₂)]

lemma rad_2 : rad 2 = 2 := by
  rw [rad_list ([2] : List ℕ) (by decide) (by simp; norm_num)]
  norm_num [List.toFinset_cons, Finset.prod_insert]

lemma rad_6 : rad 6 = 6 := by
  rw [rad_list ([2, 3] : List ℕ) (by decide) (by simp; norm_num)]
  norm_num [List.toFinset_cons, Finset.prod_insert]

lemma rad_20 : rad 20 = 10 := by
  rw [rad_list ([2, 2, 5] : List ℕ) (by decide) (by simp; norm_num)]
  norm_num [List.toFinset_cons, Finset.prod_insert]

lemma rad_72 : rad 72 = 6 := by
  rw [rad_list ([2, 2, 2, 3, 3] : List ℕ) (by decide) (by simp; norm_num)]
  norm_num [List.toFinset_cons, Finset.prod_insert]

lemma rad_272 : rad 272 = 34 := by
  rw [rad_list ([2, 2, 2, 2, 17] : List ℕ) (by decide) (by simp; norm_num)]
  norm_num [List.toFinset_cons, Finset.prod_insert]

lemma rad_1056 : rad 1056 = 66 := by
  rw [rad_list ([2, 2, 2, 2, 2, 3, 11] : List ℕ) (by decide) (by simp; norm_num)]
  norm_num [List.toFinset_cons, Finset.prod_insert]

lemma rad_4160 : rad 4160 = 130 := by
  rw [rad_list ([2, 2, 2, 2, 2, 2, 5, 13] : List ℕ) (by decide) (by simp; norm_num)]
  norm_num [List.toFinset_cons, Finset.prod_insert]

lemma rad_16512 : rad 16512 = 258 := by
  rw [rad_list ([2, 2, 2, 2, 2, 2, 2, 3, 43] : List ℕ) (by decide) (by simp; norm_num)]
  norm_num [List.toFinset_cons, Finset.prod_insert]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma rad_pt (i j : Fin 8) :
    rad (pt i * pt j * (pt i + pt j) / Nat.gcd (pt i) (pt j) ^ 3) = rv i j := by
  fin_cases i <;> fin_cases j <;>
    first | exact rad_2 | exact rad_6 | exact rad_20 | exact rad_72 |
      exact rad_272 | exact rad_1056 | exact rad_4160 | exact rad_16512

lemma rv_pos (i j : Fin 8) : 0 < rv i j := by
  fin_cases i <;> fin_cases j <;> decide

noncomputable def w (i : Fin 8) : ℝ := (-1) ^ i.val

lemma w_sum : ∑ i : Fin 8, w i = 0 := by
  norm_num [w, Fin.sum_univ_succ]

noncomputable def score (e : ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, w i * w j * (D e (pt i) (pt j) * D e (pt i) (pt j))

lemma D_cont (i j : Fin 8) : Continuous (fun e : ℝ => D e (pt i) (pt j)) := by
  have hp : (0 : ℝ) < rv i j := by exact_mod_cast rv_pos i j
  have htwo : Continuous (fun e : ℝ => (2 : ℝ) ^ e) :=
    Real.continuous_const_rpow (by norm_num)
  have hr : Continuous (fun e : ℝ => (rv i j : ℝ) ^ (1 + e)) :=
    (Real.continuous_const_rpow hp.ne').comp (continuous_const.add continuous_id)
  have hk : Continuous K := continuous_const.div htwo fun e =>
    (Real.rpow_pos_of_pos (by norm_num) e).ne'
  simp only [D, rad_pt]
  exact continuous_const.sub (continuous_const.div (hk.mul hr) fun e =>
    mul_ne_zero (div_ne_zero one_ne_zero (Real.rpow_pos_of_pos (by norm_num) e).ne')
      (Real.rpow_pos_of_pos hp (1 + e)).ne')

lemma score_cont : Continuous score := by
  unfold score
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((D_cont i j).mul (D_cont i j))

set_option maxHeartbeats 4000000 in
lemma score_pos : 0 < score 0 := by
  simp only [score, D, rad_pt, K, Real.rpow_zero, zero_add, add_zero,
    Real.rpow_one, div_one, one_mul]
  norm_num [w, rv, Fin.sum_univ_succ]

lemma pt_bounds (i : Fin 8) : 1 ≤ pt i ∧ pt i ≤ 128 := by
  fin_cases i <;> decide

lemma score_nonpos (e : ℝ)
    (h : ∃ (d : ℕ) (φ : {a : ℕ // 1 ≤ a ∧ a ≤ 128} → EuclideanSpace ℝ (Fin d)),
      ∀ a b : {a : ℕ // 1 ≤ a ∧ a ≤ 128}, dist (φ a) (φ b) = D e a.1 b.1) :
    score e ≤ 0 := by
  obtain ⟨d, φ, hφ⟩ := h
  let v : Fin 8 → EuclideanSpace ℝ (Fin d) := fun i => φ ⟨pt i, pt_bounds i⟩
  have hv (i j : Fin 8) : ‖v i - v j‖ = D e (pt i) (pt j) := by
    rw [← dist_eq_norm]
    exact hφ _ _
  have hi := inner_sum_smul_sum_smul_of_sum_eq_zero
    (s₁ := Finset.univ) (s₂ := Finset.univ) (w₁ := w) (w₂ := w)
    v w_sum v w_sum
  rw [real_inner_self_eq_norm_sq] at hi
  simp_rw [hv] at hi
  have hh : ‖∑ i : Fin 8, w i • v i‖ ^ 2 = -score e / 2 := by
    simpa only [score] using hi
  nlinarith [sq_nonneg ‖∑ i : Fin 8, w i • v i‖]

end OMA.P_mo_351847

open OMA.P_mo_351847

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351847.main) := by
  intro h
  have he : ∀ e : ℝ, 0 < e → score e ≤ 0 := fun e he =>
    score_nonpos e (h e he 128)
  have hl : score 0 ≤ 0 := by
    apply le_of_tendsto (score_cont.continuousAt.continuousWithinAt :
      ContinuousWithinAt score (Set.Ioi 0) 0)
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with e he'
    exact he e he'
  exact (not_lt_of_ge hl) score_pos
