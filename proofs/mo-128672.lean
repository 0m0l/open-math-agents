import OMAStatements.S_mo_128672
import Mathlib

namespace OMA.H2_mo_128672

noncomputable def phi (x : ℕ → ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, x i * Real.exp (x i / T)

lemma term_anti (a T1 T2 : ℝ) (h1 : 0 < T1) (h12 : T1 ≤ T2) :
    a * Real.exp (a / T2) ≤ a * Real.exp (a / T1) := by
  have h2 : 0 < T2 := lt_of_lt_of_le h1 h12
  rcases le_or_gt 0 a with ha | ha
  · apply mul_le_mul_of_nonneg_left _ ha
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left ha h1 h12
  · apply mul_le_mul_of_nonpos_left _ ha.le
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ h1 h2]
    nlinarith

lemma term_strict (a T1 T2 : ℝ) (ha0 : a ≠ 0) (h1 : 0 < T1) (h12 : T1 < T2) :
    a * Real.exp (a / T2) < a * Real.exp (a / T1) := by
  have h2 : 0 < T2 := lt_trans h1 h12
  rcases lt_or_gt_of_ne ha0 with ha | ha
  · apply mul_lt_mul_of_neg_left _ ha
    apply Real.exp_lt_exp.mpr
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  · apply mul_lt_mul_of_pos_left _ ha
    apply Real.exp_lt_exp.mpr
    exact div_lt_div_of_pos_left ha h1 h12

lemma phi_anti (x : ℕ → ℝ) (n : ℕ) (T1 T2 : ℝ) (h1 : 0 < T1) (h12 : T1 ≤ T2) :
    phi x n T2 ≤ phi x n T1 :=
  Finset.sum_le_sum fun i _ => term_anti (x i) T1 T2 h1 h12

lemma phi_strict (x : ℕ → ℝ) (n : ℕ) (hx : ∃ i < n, x i ≠ 0) (T1 T2 : ℝ) (h1 : 0 < T1)
    (h12 : T1 < T2) : phi x n T2 < phi x n T1 := by
  obtain ⟨i, hi, hxi⟩ := hx
  exact Finset.sum_lt_sum (fun j _ => term_anti (x j) T1 T2 h1 h12.le)
    ⟨i, Finset.mem_range.mpr hi, term_strict (x i) T1 T2 hxi h1 h12⟩

lemma phi_cont (x : ℕ → ℝ) (n : ℕ) (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (phi x n) (Set.Icc a b) := by
  unfold phi
  apply continuousOn_finsetSum
  intro i _
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.rexp
  apply ContinuousOn.div continuousOn_const continuousOn_id
  intro T hT
  exact (lt_of_lt_of_le ha hT.1).ne'

end OMA.H2_mo_128672

open OMA.S_mo_128672 OMA.H2_mo_128672 in
theorem OMA.solution : type_of% @OMA.S_mo_128672.main := by
  intro m grid hpos hmono
  refine ⟨fun _ => 0, fun s y k => s k + y * Real.exp (y / grid k), ?_⟩
  intro x n C state
  have hstate : ∀ k, state k = phi x n (grid k) := by
    intro k
    simp only [state, phi]
    induction n with
    | zero => simp [streamState]
    | succ n ih => rw [streamState, ih, Finset.sum_range_succ]
  have hgmono : ∀ a b : Fin (m + 2), a ≤ b → state b ≤ state a := by
    intro a b hab
    rw [hstate, hstate]
    exact phi_anti x n _ _ (hpos a) (hmono.monotone hab)
  refine ⟨fun k => hstate k, ?_, ?_, ?_⟩
  · rintro ⟨hlast, h0⟩
    -- discrete search
    let g : ℕ → ℝ := fun k => state ⟨min k (m + 1), by omega⟩
    have hQ : ∃ k, g k ≤ C := ⟨m + 1, by
      simp only [g, min_self]; exact hlast⟩
    classical
    let k0 := Nat.find hQ
    have hk0 : g k0 ≤ C := Nat.find_spec hQ
    have hk0le : k0 ≤ m + 1 := Nat.find_min' hQ (by simp only [g, min_self]; exact hlast)
    obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin (m + 1), state j.succ ≤ C ∧ C ≤ state j.castSucc := by
      rcases Nat.eq_zero_or_pos k0 with h | h
      · refine ⟨0, ?_, h0⟩
        have : g k0 = state 0 := by simp only [g, h]; rfl
        calc state (0 : Fin (m + 1)).succ ≤ state 0 := hgmono _ _ (Fin.zero_le _)
          _ = g k0 := this.symm
          _ ≤ C := hk0
      · obtain ⟨k', hk'⟩ : ∃ k', k0 = k' + 1 := ⟨k0 - 1, by omega⟩
        have hk'm : k' ≤ m := by omega
        refine ⟨⟨k', by omega⟩, ?_, ?_⟩
        · have : g k0 = state (⟨k', by omega⟩ : Fin (m + 1)).succ := by
            simp only [g, hk']
            congr 1
            ext
            simp [Fin.succ, min_eq_left (show k' + 1 ≤ m + 1 by omega)]
          rw [← this]; exact hk0
        · have hmin := Nat.find_min hQ (show k' < k0 by omega)
          push Not at hmin
          have : g k' = state (⟨k', by omega⟩ : Fin (m + 1)).castSucc := by
            simp only [g]
            congr 1
            ext
            simp [min_eq_left (show k' ≤ m + 1 by omega)]
          rw [← this]; exact hmin.le
    have hle : grid j.castSucc ≤ grid j.succ := hmono.monotone (Fin.castSucc_le_succ j)
    have hmem : C ∈ Set.Icc (phi x n (grid j.succ)) (phi x n (grid j.castSucc)) := by
      rw [← hstate, ← hstate]; exact ⟨hj1, hj2⟩
    obtain ⟨T, hT, hTC⟩ := intermediate_value_Icc' hle (phi_cont x n _ _ (hpos _)) hmem
    refine ⟨j, hj1, hj2, T, hT, hTC, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith [hT.1, hT.2]
    · intro hx T' hT' hT'C
      have hTpos : 0 < T := lt_of_lt_of_le (hpos _) hT.1
      rcases lt_trichotomy T' T with h | h | h
      · have := phi_strict x n hx T' T hT' h
        unfold phi at this hTC; linarith
      · exact h
      · have := phi_strict x n hx T T' hTpos h
        unfold phi at this hTC; linarith
  · intro hC T hT
    have := phi_anti x n (grid 0) T (hpos 0) hT
    rw [← hstate] at this
    intro h
    unfold phi at this
    linarith
  · intro hC T hT0 hTl
    have := phi_anti x n T (grid (Fin.last (m + 1))) hT0 hTl
    rw [← hstate] at this
    intro h
    unfold phi at this
    linarith
