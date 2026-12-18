import OMAStatements.S_mo_488785

open Filter
open scoped Topology BigOperators
open OMA.S_mo_488785

theorem OMA.solution : type_of% @OMA.S_mo_488785.main := by
  constructor
  · intro s hs β hβ w hw
    let c : ℕ → ℝ := fun n => Real.exp (((n : ℝ) + 1) ^ 2)
    have hc_pos : ∀ n, 0 < c n := fun n => Real.exp_pos _
    let v : (n : ℕ) → Fin (s n) → ℝ := fun n i => c n * w n i
    refine ⟨v, ?_, ?_, ?_⟩
    · intro n i
      exact mul_pos (hc_pos n) (hw n i)
    · intro n i
      unfold normalized
      have hsum_w_pos : 0 < ∑ j, w n j := by
        apply Finset.sum_pos
        · intro j _
          exact hw n j
        · exact ⟨⟨0, hs n⟩, Finset.mem_univ _⟩
      have hsum_v : ∑ j, v n j = c n * ∑ j, w n j := by
        simp [v, Finset.mul_sum]
      rw [hsum_v]
      simp only [v]
      field_simp [ne_of_gt (hc_pos n), ne_of_gt hsum_w_pos]
    · intro E
      rintro ⟨a, b, hfa, hfb⟩
      let P : ℕ → ℝ := fun n => partition β (E n) (w n)
      have hP_pos : ∀ n, 0 < P n := by
        intro n
        dsimp [P, partition]
        apply Finset.sum_pos
        · intro i _
          exact mul_pos (hw n i) (Real.exp_pos _)
        · exact ⟨⟨0, hs n⟩, Finset.mem_univ _⟩
      have hpart_v : ∀ n, partition β (E n) (v n) = c n * P n := by
        intro n
        dsimp [partition, P, v]
        calc
          ∑ i, (c n * w n i) * Real.exp (-β * E n i)
              = ∑ i, c n * (w n i * Real.exp (-β * E n i)) := by
                apply Finset.sum_congr rfl
                intro i _
                ring
          _ = c n * ∑ i, w n i * Real.exp (-β * E n i) := by
                rw [Finset.mul_sum]
      have hg_eq : ∀ n : ℕ, freePerSite β ((n : ℝ) + 1) (E n) (v n) =
          freePerSite β ((n : ℝ) + 1) (E n) (w n) - ((n : ℝ) + 1) / β := by
        intro n
        unfold freePerSite
        rw [hpart_v n]
        change -(Real.log (c n * P n)) / (β * ((n : ℝ) + 1)) =
          -(Real.log (P n)) / (β * ((n : ℝ) + 1)) - ((n : ℝ) + 1) / β
        have hc : 0 < c n := hc_pos n
        rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (hP_pos n))]
        rw [show Real.log (c n) = ((n : ℝ) + 1) ^ 2 by simp [c]]
        have hNpos : 0 < ((n : ℝ) + 1) := by positivity
        have hN : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hNpos
        field_simp [hβ.ne', hN]
        ring
      have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / β) atTop (𝓝 (a - b)) := by
        have hsub : Tendsto
            (fun n : ℕ => freePerSite β ((n : ℝ) + 1) (E n) (w n) -
              freePerSite β ((n : ℝ) + 1) (E n) (v n)) atTop (𝓝 (a - b)) :=
          hfa.sub hfb
        convert hsub using 1
        ext n
        rw [hg_eq n]
        ring
      have hdiv : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / β) atTop atTop := by
        rw [tendsto_atTop]
        intro M
        obtain ⟨N, hN⟩ := exists_nat_ge (M * β)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        have hMβ : M * β ≤ (n : ℝ) := le_trans hN hn'
        rw [le_div_iff₀ hβ]
        linarith
      have hlt : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / β < (a - b) + 1 :=
        (tendsto_order.1 hlim).2 ((a - b) + 1) (lt_add_one _)
      have hge : ∀ᶠ n : ℕ in atTop, (a - b) + 1 ≤ ((n : ℝ) + 1) / β :=
        (tendsto_atTop.1 hdiv) ((a - b) + 1)
      obtain ⟨n, hn⟩ := (hlt.and hge).exists
      exact (not_le_of_gt hn.1) hn.2
  · intro k A c hA hmax
    have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le c.val) c.isLt
    have hk_real_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have hAc_le_sum : A c ≤ ∑ i, A i := by
      apply Finset.single_le_sum
      · intro i _
        exact le_of_lt (hA i)
      · exact Finset.mem_univ c
    have hsum_pos : 0 < ∑ i, A i := lt_of_lt_of_le (hA c) hAc_le_sum
    constructor
    · exact Real.log_le_log (hA c) hAc_le_sum
    · have hsum_le : ∑ i, A i ≤ ∑ i : Fin k, A c := by
        apply Finset.sum_le_sum
        intro i _
        exact hmax i
      have hsum_const : (∑ i : Fin k, A c) = (k : ℝ) * A c := by
        simp
      have hsum_le' : ∑ i, A i ≤ (k : ℝ) * A c := by
        simpa [hsum_const] using hsum_le
      have hlog_le : Real.log (∑ i, A i) ≤ Real.log ((k : ℝ) * A c) :=
        Real.log_le_log hsum_pos hsum_le'
      rw [Real.log_mul (ne_of_gt hk_real_pos) (ne_of_gt (hA c))] at hlog_le
      linarith
