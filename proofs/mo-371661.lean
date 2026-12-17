import OMAStatements.S_mo_371661
import Mathlib

open Filter Topology OMA.S_mo_371661 in
theorem OMA.solution : type_of% @OMA.S_mo_371661.main := by
  intro K _ _ n hn a x ⟨i0, hi0⟩ hx hsum
  set f : Index n → K := fun i => a i * ∏ j, x j ^ i j with hf
  have hfnz : ∀ i, a i ≠ 0 → f i ≠ 0 := by
    intro i hi
    exact mul_ne_zero hi (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx j))
  have hnorm_pos : ∀ i, a i ≠ 0 → 0 < ‖f i‖ := fun i hi => norm_pos_iff.2 (hfnz i hi)
  have htend : Tendsto (fun i => ‖f i‖) cofinite (𝓝 0) := by
    have := hsum.summable.tendsto_cofinite_zero
    simpa using this.norm
  have hfin : ∀ ε > 0, {i | ε ≤ ‖f i‖}.Finite := by
    intro ε hε
    have := htend.eventually (gt_mem_nhds hε)
    rw [Filter.eventually_cofinite] at this
    simpa [not_lt] using this
  -- a maximizer of the norm
  set δ := ‖f i0‖ with hδ
  have hδpos : 0 < δ := hnorm_pos i0 hi0
  obtain ⟨imax, himS, himax⟩ := (hfin δ hδpos).toFinset.exists_max_image (fun i => ‖f i‖)
    ⟨i0, by simp [hδ]⟩
  rw [Set.Finite.mem_toFinset] at himS
  have hmax : ∀ k, ‖f k‖ ≤ ‖f imax‖ := by
    intro k
    by_cases hk : δ ≤ ‖f k‖
    · exact himax k (by simp [hk])
    · push_neg at hk; exact hk.le.trans himS
  set M := ‖f imax‖ with hM
  have hMpos : 0 < M := lt_of_lt_of_le hδpos himS
  have haimax : a imax ≠ 0 := by
    intro h0; rw [hM, hf] at hMpos; simp [h0] at hMpos
  -- the maximum is attained twice
  have htwice : ∃ k, k ≠ imax ∧ ‖f k‖ = M := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∀ k, k ≠ imax → ‖f k‖ < M := fun k hk => lt_of_le_of_ne (hmax k) (hcon k hk)
    have hC : ∃ C, C < M ∧ 0 ≤ C ∧ ∀ k, k ≠ imax → ‖f k‖ ≤ C := by
      set F := (hfin (M / 2) (by linarith)).toFinset.erase imax
      by_cases hF : F.Nonempty
      · obtain ⟨km, hkmF, hkm⟩ := F.exists_max_image (fun i => ‖f i‖) hF
        refine ⟨max (M / 2) ‖f km‖, max_lt (by linarith) (hlt km (Finset.ne_of_mem_erase hkmF)),
          le_max_of_le_left (by linarith), fun k hk => ?_⟩
        by_cases hk2 : M / 2 ≤ ‖f k‖
        · exact le_max_of_le_right (hkm k (Finset.mem_erase.2 ⟨hk, by simp [hk2]⟩))
        · push_neg at hk2; exact le_max_of_le_left hk2.le
      · refine ⟨M / 2, by linarith, by linarith, fun k hk => ?_⟩
        by_contra hk2
        push_neg at hk2
        exact hF ⟨k, Finset.mem_erase.2 ⟨hk, by simp [hk2.le]⟩⟩
    obtain ⟨C, hCM, hC0, hCb⟩ := hC
    have hupd := hsum.update imax 0
    have heq : ∑' k, Function.update f imax 0 k = 0 - f imax + 0 := hupd.tsum_eq
    have hbound : ‖∑' k, Function.update f imax 0 k‖ ≤ C := by
      apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC0
      intro k
      by_cases hk : k = imax
      · subst hk; simp [hC0]
      · rw [Function.update_of_ne hk]; exact hCb k hk
    rw [heq, zero_sub, add_zero, norm_neg] at hbound
    linarith
  obtain ⟨k, hk, hkM⟩ := htwice
  have hak : a k ≠ 0 := by
    intro h0
    have : f k = 0 := by simp [hf, h0]
    rw [this, norm_zero] at hkM; linarith
  -- levels in terms of norms
  have hlevel : ∀ t, a t ≠ 0 → level (height ∘ x) (liftPt a t) = -Real.log ‖f t‖ := by
    intro t ht
    simp only [level, liftPt, height, Function.comp]
    rw [hf, norm_mul, norm_prod, Real.log_mul (norm_ne_zero_iff.2 ht)
      (Finset.prod_ne_zero_iff.2 fun j _ => by
        rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.2 (hx j))),
      Real.log_prod (fun j _ => by
        rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.2 (hx j)))]
    simp only [norm_pow, Real.log_pow]
    rw [neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨imax, k, hk.symm, haimax, hak, ?_, ?_⟩
  · rw [hlevel imax haimax, hlevel k hak, hkM]
  · intro t ht
    rw [hlevel imax haimax, hlevel t ht, ge_iff_le, neg_le_neg_iff]
    exact Real.log_le_log (hnorm_pos t ht) (hmax t)
