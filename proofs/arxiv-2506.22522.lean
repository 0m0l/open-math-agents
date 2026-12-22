import OMAStatements.S_arxiv_2506_22522
import Mathlib
theorem hq2aux_2506_L1 (r : ℕ → ℝ) (A : Finset ℕ) (K : ℝ)
    (h : ∀ B ⊆ A, |∑ m ∈ B, r m| ≤ K) : ∑ m ∈ A, |r m| ≤ 2 * K := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun m => 0 ≤ r m)]
  have e1 : ∑ m ∈ A.filter (fun m => 0 ≤ r m), |r m| = ∑ m ∈ A.filter (fun m => 0 ≤ r m), r m :=
    Finset.sum_congr rfl (fun m hm => abs_of_nonneg (Finset.mem_filter.1 hm).2)
  have e2 : ∑ m ∈ A.filter (fun m => ¬ 0 ≤ r m), |r m| =
      -∑ m ∈ A.filter (fun m => ¬ 0 ≤ r m), r m := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun m hm => abs_of_neg (not_le.1 (Finset.mem_filter.1 hm).2))
  rw [e1, e2]
  have h1 := abs_le.1 (h _ (Finset.filter_subset (fun m => 0 ≤ r m) A))
  have h2 := abs_le.1 (h _ (Finset.filter_subset (fun m => ¬ 0 ≤ r m) A))
  linarith [h1.1, h1.2, h2.1, h2.2]

theorem hq2aux_2506_L2 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜) (A : Finset ℕ) (K : ℝ)
    (h : ∀ B ⊆ A, ‖∑ m ∈ B, w m‖ ≤ K) : ∑ m ∈ A, ‖w m‖ ≤ 4 * K := by
  have hre : ∑ m ∈ A, |RCLike.re (w m)| ≤ 2 * K := by
    refine hq2aux_2506_L1 (fun m => RCLike.re (w m)) A K (fun B hB => ?_)
    rw [← map_sum]
    exact (RCLike.abs_re_le_norm _).trans (h B hB)
  have him : ∑ m ∈ A, |RCLike.im (w m)| ≤ 2 * K := by
    refine hq2aux_2506_L1 (fun m => RCLike.im (w m)) A K (fun B hB => ?_)
    rw [← map_sum]
    exact (RCLike.abs_im_le_norm _).trans (h B hB)
  have hpt : ∀ m, ‖w m‖ ≤ |RCLike.re (w m)| + |RCLike.im (w m)| := by
    intro m
    have hsq := RCLike.norm_sq_eq_def (z := w m)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [hsq]
    nlinarith [abs_nonneg (RCLike.re (w m)), abs_nonneg (RCLike.im (w m)),
      sq_abs (RCLike.re (w m)), sq_abs (RCLike.im (w m)),
      mul_nonneg (abs_nonneg (RCLike.re (w m))) (abs_nonneg (RCLike.im (w m)))]
  calc ∑ m ∈ A, ‖w m‖ ≤ ∑ m ∈ A, (|RCLike.re (w m)| + |RCLike.im (w m)|) :=
        Finset.sum_le_sum (fun m _ => hpt m)
    _ = ∑ m ∈ A, |RCLike.re (w m)| + ∑ m ∈ A, |RCLike.im (w m)| := Finset.sum_add_distrib
    _ ≤ 4 * K := by linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22522.main := by
  intro 𝕜 E _ _ _ _ z
  constructor
  · intro hs ε hε
    obtain ⟨s, hs'⟩ := (summable_iff_vanishing_norm.1 hs) (ε / 8) (by positivity)
    refine ⟨s.sup id + 1, fun A hA c hc => ?_⟩
    have hdisj : ∀ B ⊆ A, Disjoint B s := by
      intro B hB
      refine Finset.disjoint_left.2 (fun m hmB hms => ?_)
      have h1 := hA m (hB hmB)
      have h2 : id m ≤ s.sup id := Finset.le_sup hms
      simp only [id] at h2
      omega
    obtain ⟨g, hg1, hg2⟩ := exists_dual_vector'' 𝕜 (∑ m ∈ A, c m • z m)
    have hw : ∀ B ⊆ A, ‖∑ m ∈ B, g (z m)‖ ≤ ε / 8 := by
      intro B hB
      rw [← map_sum]
      calc ‖g (∑ m ∈ B, z m)‖ ≤ ‖g‖ * ‖∑ m ∈ B, z m‖ := g.le_opNorm _
        _ ≤ 1 * (ε / 8) := mul_le_mul hg1 (hs' B (hdisj B hB)).le (norm_nonneg _) zero_le_one
        _ = ε / 8 := one_mul _
    have key := hq2aux_2506_L2 (fun m => g (z m)) A (ε / 8) hw
    calc ‖∑ m ∈ A, c m • z m‖ = ‖g (∑ m ∈ A, c m • z m)‖ := by
          rw [hg2, RCLike.norm_ofReal, abs_norm]
      _ = ‖∑ m ∈ A, c m * g (z m)‖ := by
          rw [map_sum]
          simp only [map_smul, smul_eq_mul]
      _ ≤ ∑ m ∈ A, ‖c m * g (z m)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ A, ‖g (z m)‖ := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hc m hm)
      _ ≤ 4 * (ε / 8) := key
      _ < ε := by linarith
  · intro h
    refine summable_iff_vanishing_norm.2 (fun ε hε => ?_)
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨Finset.range M, fun t ht => ?_⟩
    have hA : ∀ m ∈ t, M ≤ m := by
      intro m hm
      by_contra hlt
      exact Finset.disjoint_left.1 ht hm (Finset.mem_range.2 (not_le.1 hlt))
    have := hM t hA (fun _ => 1) (fun m _ => by simp)
    simpa using this
