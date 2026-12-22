import OMAStatements.S_mo_265902

open OMA.S_mo_265902
open Filter Topology

namespace OMA.P_mo_265902

noncomputable def tail (N : ℕ) (v : L2) : L2 :=
  v - ∑ i ∈ Finset.range N, lp.single 2 i (v i)

lemma tail_apply (N i : ℕ) (v : L2) :
    tail N v i = if i < N then 0 else v i := by
  simp only [tail, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, lp.coeFn_single,
    Finset.sum_apply, Finset.sum_pi_single, Finset.mem_range]
  split_ifs <;> simp

lemma tail_le (N : ℕ) (v : L2) : ‖tail N v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro i
  rw [tail_apply]
  split_ifs <;> simp

lemma tail_lim (v : L2) : Tendsto (fun N => ‖tail N v‖) atTop (𝓝 0) := by
  have h := (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) v).tendsto_sum_nat
  simpa [tail] using ((tendsto_const_nhds (x := v)).sub h).norm

noncomputable def d (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

noncomputable def b (N : ℕ) (v : L2) : ℝ := d N * ‖v‖ + ‖tail N v‖

lemma d_pos (N : ℕ) : 0 < d N := by unfold d; positivity

lemma d_le (N : ℕ) : d N ≤ 1 := by
  unfold d
  apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) + 1)).2
  simp

lemma b_nonneg (N : ℕ) (v : L2) : 0 ≤ b N v := by
  exact add_nonneg (mul_nonneg (d_pos N).le (norm_nonneg _)) (norm_nonneg _)

lemma b_le (N : ℕ) (v : L2) : b N v ≤ 2 * ‖v‖ := by
  unfold b
  have h := mul_le_mul_of_nonneg_right (d_le N) (norm_nonneg v)
  linarith [tail_le N v]

lemma b_lim (v : L2) : Tendsto (fun N => b N v) atTop (𝓝 0) := by
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [b] using (hd.mul_const ‖v‖).add (tail_lim v)

lemma bound (N : ℕ) (v w : L2) (h : ∀ i, ‖w i‖ ≤ ‖v i‖)
    (hs : ∀ i, i < N → ‖w i‖ ≤ d N * ‖v i‖) : ‖w‖ ≤ b N v := by
  have hnorm : ‖w‖ ≤ ‖((d N : ℝ) : ℂ) • v + tail N v‖ := by
    apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro i
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      tail_apply]
    by_cases hi : i < N
    · simpa [hi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (d_pos N).le] using hs i hi
    · rw [if_neg hi]
      have he : (d N : ℂ) * v i + v i = ((d N + 1 : ℝ) : ℂ) * v i := by
        push_cast; ring
      rw [he, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [d_pos N] : 0 ≤ d N + 1)]
      exact (h i).trans (by nlinarith [d_pos N, norm_nonneg (v i)])
  refine hnorm.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (d_pos N).le]
  rfl

lemma weighted (x y : ℕ → L2) (hs : Summable (fun k => ‖x k‖ * ‖y k‖)) :
    Tendsto (fun N => ∑' k, b N (x k) * ‖y k‖) atTop (𝓝 0) := by
  have hlim := tendsto_tsum_of_dominated_convergence
    (f := fun N k => b N (x k) * ‖y k‖) (g := fun _ => (0 : ℝ))
    (hs.mul_left 2)
    (fun k => by simpa using (b_lim (x k)).mul_const ‖y k‖)
    (Eventually.of_forall fun N k => by
      rw [Real.norm_of_nonneg (mul_nonneg (b_nonneg N _) (norm_nonneg _)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (b_le N _) (norm_nonneg _))
  simpa using hlim

lemma adj_norm (a : ℕ → ℂ) (A : L2 →L[ℂ] L2)
    (hA : ∀ (u : L2) (n : ℕ), A u n = a n * u n) (v : L2) (i : ℕ) :
    ‖A.adjoint v i‖ = ‖a i‖ * ‖v i‖ := by
  have hsingle : A (lp.single 2 i (1 : ℂ)) = lp.single 2 i (a i) := by
    apply Subtype.ext
    funext j
    change A (lp.single 2 i (1 : ℂ)) j = lp.single (E := fun _ : ℕ => ℂ) 2 i (a i) j
    rw [hA]
    by_cases hj : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj]
  have he := A.adjoint_inner_right (lp.single 2 i (1 : ℂ)) v
  rw [hsingle, lp.inner_single_left, lp.inner_single_left] at he
  simp only [RCLike.inner_apply, map_one, mul_one] at he
  rw [he, norm_mul, RCLike.norm_conj, mul_comm]

lemma sum_rep (x y : ℕ → L2) (hs : Summable (fun k => ‖x k‖ * ‖y k‖)) (u : L2) :
    Summable (fun k => inner ℂ (y k) u • x k) := by
  apply (hs.mul_right ‖u‖).of_norm_bounded
  intro k
  rw [norm_smul]
  calc
    _ ≤ (‖y k‖ * ‖u‖) * ‖x k‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = _ := by ring

lemma comp_le (S : L2 →L[ℂ] L2) (x y : ℕ → L2) (hs : IsNuclearRep S x y)
    (e : ℝ) (he : (∑' k, ‖x k‖ * ‖y k‖) ≤ e) :
    traceNorm S ≤ ENNReal.ofReal e := by
  unfold traceNorm
  exact iInf_le_of_le x (iInf_le_of_le y (iInf_le_of_le hs (ENNReal.ofReal_le_ofReal he)))

end OMA.P_mo_265902

open OMA.P_mo_265902

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_265902.main := by
  intro T ht ε hε
  simp only [traceNorm, iInf_lt_iff] at ht
  obtain ⟨x, y, hxy, _⟩ := ht
  have hs := hxy.1
  have hs' : Summable (fun k => ‖y k‖ * ‖x k‖) := by simpa [mul_comm] using hs
  have h₁ := (weighted x y hs).eventually_lt tendsto_const_nhds hε
  have h₂ := (weighted y x hs').eventually_lt tendsto_const_nhds hε
  obtain ⟨N, hN₁, hN₂⟩ := (h₁.and h₂).exists
  refine ⟨d N, d_pos N, N, ?_⟩
  intro a A hA ha hδ
  have hnorm (v : L2) (i : ℕ) : ‖A v i‖ = ‖a i‖ * ‖v i‖ := by rw [hA, norm_mul]
  have hsmall (B : L2 →L[ℂ] L2)
      (hB : ∀ v i, ‖B v i‖ = ‖a i‖ * ‖v i‖) (v : L2) : ‖B v‖ ≤ b N v := by
    apply bound
    · intro i; rw [hB]; nlinarith [ha i, norm_nonneg (v i)]
    · intro i hi; rw [hB]; exact mul_le_mul_of_nonneg_right (hδ i hi) (norm_nonneg _)
  have hleft := fun k => mul_le_mul_of_nonneg_right (hsmall A hnorm (x k)) (norm_nonneg (y k))
  have hright := fun k => mul_le_mul_of_nonneg_right
    (hsmall A.adjoint (adj_norm a A hA) (y k)) (norm_nonneg (x k))
  have sb (z w : ℕ → L2) (h : Summable (fun k => ‖z k‖ * ‖w k‖)) :
      Summable (fun k => b N (z k) * ‖w k‖) :=
    (h.mul_left 2).of_nonneg_of_le (fun k => mul_nonneg (b_nonneg N _) (norm_nonneg _))
      (fun k => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (b_le N _) (norm_nonneg _))
  have sl := (sb x y hs).of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hleft
  have sr := (sb y x hs').of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hright
  constructor
  · apply comp_le _ (fun k => A (x k)) y ⟨sl, ?_⟩ ε
      ((sl.tsum_le_tsum hleft (sb x y hs)).trans hN₁.le)
    intro u
    rw [ContinuousLinearMap.comp_apply, hxy.2 u, A.map_tsum (sum_rep x y hs u)]
    simp only [map_smul]
  · have sr' : Summable (fun k => ‖x k‖ * ‖A.adjoint (y k)‖) := by simpa [mul_comm] using sr
    apply comp_le _ x (fun k => A.adjoint (y k)) ⟨sr', ?_⟩ ε
    · simpa [mul_comm] using (sr.tsum_le_tsum hright (sb y x hs')).trans hN₂.le
    · intro u
      rw [ContinuousLinearMap.comp_apply, hxy.2 (A u)]
      simp only [ContinuousLinearMap.adjoint_inner_left]
