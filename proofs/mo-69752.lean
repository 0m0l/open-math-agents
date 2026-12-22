import OMAStatements.S_mo_69752
import Mathlib

open OMA.S_mo_69752 in
theorem OMA.solution : type_of% @OMA.S_mo_69752.main := by
  refine ⟨?_, ?_⟩
  · intro n c ω₀ K₀ Ω θ hc hθ hΩ
    have hS : ∀ t : ℝ, ∑ i, ∑ j, Real.sin (θ j t - θ i t) = 0 := by
      intro t
      have h1 : ∑ i, ∑ j, Real.sin (θ j t - θ i t) = - ∑ i, ∑ j, Real.sin (θ j t - θ i t) := by
        calc ∑ i, ∑ j, Real.sin (θ j t - θ i t)
            = ∑ j, ∑ i, Real.sin (θ j t - θ i t) := Finset.sum_comm
          _ = ∑ j, ∑ i, -Real.sin (θ i t - θ j t) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [← Real.sin_neg, neg_sub]
          _ = - ∑ i, ∑ j, Real.sin (θ j t - θ i t) := by
              simp only [Finset.sum_neg_distrib]
      linarith
    have hderiv : ∀ i t, deriv (θ i) t = c i * (ω₀ + K₀ * ∑ j, Real.sin (θ j t - θ i t)) :=
      fun i t => (hθ i t).deriv
    have hsum : ∀ t : ℝ, ∑ i, (c i)⁻¹ * deriv (θ i) t = (n : ℝ) * ω₀ := by
      intro t
      have e : ∀ i, (c i)⁻¹ * deriv (θ i) t = ω₀ + K₀ * ∑ j, Real.sin (θ j t - θ i t) := by
        intro i
        rw [hderiv i t, ← mul_assoc, inv_mul_cancel₀ (hc i), one_mul]
      simp only [e]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hS t]
      simp
    have hlim : Filter.Tendsto (fun t => ∑ i, (c i)⁻¹ * deriv (θ i) t) Filter.atTop
        (nhds (∑ i, (c i)⁻¹ * Ω)) :=
      tendsto_finset_sum _ (fun i _ => (hΩ i).const_mul ((c i)⁻¹))
    have hconst : Filter.Tendsto (fun t => ∑ i, (c i)⁻¹ * deriv (θ i) t) Filter.atTop
        (nhds ((n : ℝ) * ω₀)) := by
      have h : (fun t => ∑ i, (c i)⁻¹ * deriv (θ i) t) = fun _ => (n : ℝ) * ω₀ := funext hsum
      rw [h]
      exact tendsto_const_nhds
    have hbal : Ω * ∑ i, (c i)⁻¹ = (n : ℝ) * ω₀ := by
      have h := tendsto_nhds_unique hlim hconst
      rw [Finset.mul_sum, ← h]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    refine ⟨hbal, ?_⟩
    intro hω hcpos
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨by simp, fun ⟨i, _⟩ => i.elim0⟩
    · have hS2pos : 0 < ∑ i, (c i)⁻¹ :=
        Finset.sum_pos (fun i _ => inv_pos.mpr (hcpos i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hterm : ∀ x y : ℝ, 0 < x → 0 < y → x * y⁻¹ + y * x⁻¹ - 2 = (x - y) ^ 2 / (x * y) := by
        intro x y hx hy
        have hx' := hx.ne'
        have hy' := hy.ne'
        field_simp
        ring
      have hnn : ∀ i j, 0 ≤ c i * (c j)⁻¹ + c j * (c i)⁻¹ - 2 := by
        intro i j
        rw [hterm _ _ (hcpos i) (hcpos j)]
        exact div_nonneg (sq_nonneg _) (mul_pos (hcpos i) (hcpos j)).le
      have hpos : ∀ i j, c i ≠ c j → 0 < c i * (c j)⁻¹ + c j * (c i)⁻¹ - 2 := by
        intro i j hij
        rw [hterm _ _ (hcpos i) (hcpos j)]
        have h2 : 0 < (c i - c j) ^ 2 := by
          rcases lt_or_gt_of_ne hij with h | h <;> nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h)]
        exact div_pos h2 (mul_pos (hcpos i) (hcpos j))
      have h1 : ∑ i, ∑ j, c i * (c j)⁻¹ = (∑ i, c i) * ∑ j, (c j)⁻¹ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
      have h2 : ∑ i, ∑ j, c j * (c i)⁻¹ = (∑ i, c i) * ∑ j, (c j)⁻¹ := by
        rw [Finset.sum_comm]
        exact h1
      have hD : ∑ i, ∑ j, (c i * (c j)⁻¹ + c j * (c i)⁻¹ - 2)
          = 2 * ((∑ i, c i) * ∑ j, (c j)⁻¹) - 2 * (n : ℝ) ^ 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hDnn : 0 ≤ ∑ i, ∑ j, (c i * (c j)⁻¹ + c j * (c i)⁻¹ - 2) :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j))
      have hn2 : (n : ℝ) ^ 2 ≤ (∑ i, c i) * ∑ j, (c j)⁻¹ := by linarith [hD, hDnn]
      have hkey : (n : ℝ) * Ω * ∑ i, (c i)⁻¹ = (n : ℝ) ^ 2 * ω₀ := by
        rw [mul_assoc, hbal]
        ring
      have hsumc : ∑ i, c i * ω₀ = (∑ i, c i) * ω₀ := by rw [Finset.sum_mul]
      refine ⟨?_, ?_⟩
      · rw [hsumc]
        refine le_of_mul_le_mul_right ?_ hS2pos
        rw [hkey]
        nlinarith [mul_le_mul_of_nonneg_right hn2 hω.le]
      · rintro ⟨i₀, j₀, hij⟩
        have hDpos : 0 < ∑ i, ∑ j, (c i * (c j)⁻¹ + c j * (c i)⁻¹ - 2) := by
          apply Finset.sum_pos'
          · intro i _
            exact Finset.sum_nonneg (fun j _ => hnn i j)
          · refine ⟨i₀, Finset.mem_univ _, ?_⟩
            apply Finset.sum_pos'
            · intro j _
              exact hnn i₀ j
            · exact ⟨j₀, Finset.mem_univ _, hpos i₀ j₀ hij⟩
        have hn2' : (n : ℝ) ^ 2 < (∑ i, c i) * ∑ j, (c j)⁻¹ := by linarith [hD, hDpos]
        rw [hsumc]
        refine lt_of_mul_lt_mul_right ?_ hS2pos.le
        rw [hkey]
        nlinarith [mul_lt_mul_of_pos_right hn2' hω]
  · intro c₁ c₂ ω₀ K₀ hc₁ hc₂
    have hcc : c₁ + c₂ ≠ 0 := by positivity
    have hccpos : 0 < c₁ + c₂ := by linarith
    have hforce : ∀ (θ : Fin 2 → ℝ → ℝ) (Ω : ℝ), IsKuramotoSol ![c₁, c₂] ω₀ K₀ θ →
        (∀ i t, HasDerivAt (θ i) Ω t) →
        Ω = c₁ * (ω₀ + K₀ * Real.sin (θ 1 0 - θ 0 0)) ∧
          Ω = c₂ * (ω₀ - K₀ * Real.sin (θ 1 0 - θ 0 0)) := by
      intro θ Ω hθ hΩ
      have h0 : Ω = c₁ * (ω₀ + K₀ * (Real.sin (θ 0 0 - θ 0 0) + Real.sin (θ 1 0 - θ 0 0))) := by
        have h := (hΩ 0 0).unique (hθ 0 0)
        rw [Fin.sum_univ_two] at h
        exact h
      have h1 : Ω = c₂ * (ω₀ + K₀ * (Real.sin (θ 0 0 - θ 1 0) + Real.sin (θ 1 0 - θ 1 0))) := by
        have h := (hΩ 1 0).unique (hθ 1 0)
        rw [Fin.sum_univ_two] at h
        exact h
      rw [sub_self, Real.sin_zero, zero_add] at h0
      rw [sub_self, Real.sin_zero, add_zero, ← neg_sub (θ 1 0) (θ 0 0), Real.sin_neg] at h1
      refine ⟨h0, ?_⟩
      rw [h1]
      ring
    have hexist : (∃ s : ℝ, -1 ≤ s ∧ s ≤ 1 ∧ K₀ * s * (c₁ + c₂) = ω₀ * (c₂ - c₁)) →
        ∃ (θ : Fin 2 → ℝ → ℝ) (Ω : ℝ),
          IsKuramotoSol ![c₁, c₂] ω₀ K₀ θ ∧ ∀ i t, HasDerivAt (θ i) Ω t := by
      rintro ⟨s, hs1, hs2, hrel⟩
      have hsin : Real.sin (Real.arcsin s) = s := Real.sin_arcsin hs1 hs2
      have hd0 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => c₁ * (ω₀ + K₀ * s) * u) (c₁ * (ω₀ + K₀ * s)) t := by
        intro t
        simpa using (hasDerivAt_id t).const_mul (c₁ * (ω₀ + K₀ * s))
      have hd1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => c₁ * (ω₀ + K₀ * s) * u + Real.arcsin s)
          (c₁ * (ω₀ + K₀ * s)) t := fun t => (hd0 t).add_const _
      refine ⟨![fun u => c₁ * (ω₀ + K₀ * s) * u, fun u => c₁ * (ω₀ + K₀ * s) * u + Real.arcsin s],
        c₁ * (ω₀ + K₀ * s), ?_, ?_⟩
      · intro i t
        revert i
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · refine (hd0 t).congr_deriv ?_
          simp [Fin.sum_univ_two, hsin]
        · refine (hd1 t).congr_deriv ?_
          simp [Fin.sum_univ_two, hsin]
          first
            | linear_combination hrel
            | linear_combination (-1 : ℝ) * hrel
      · intro i t
        revert i
        exact Fin.forall_fin_two.mpr ⟨hd0 t, hd1 t⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨θ, Ω, hθ, hΩ⟩
      obtain ⟨h0, h1⟩ := hforce θ Ω hθ hΩ
      have hrel : K₀ * Real.sin (θ 1 0 - θ 0 0) * (c₁ + c₂) = ω₀ * (c₂ - c₁) := by
        linear_combination h1 - h0
      rw [← hrel, abs_mul, abs_mul, abs_of_pos hccpos]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hccpos.le
    · intro hle
      apply hexist
      by_cases hK : K₀ = 0
      · have h0 : ω₀ * (c₂ - c₁) = 0 := by
          rw [hK, abs_zero, zero_mul] at hle
          exact abs_nonpos_iff.mp hle
        exact ⟨0, by norm_num, by norm_num, by rw [h0]; ring⟩
      · have habs : |ω₀ * (c₂ - c₁) / (K₀ * (c₁ + c₂))| ≤ 1 := by
          rw [abs_div, abs_mul K₀, abs_of_pos hccpos]
          exact (div_le_one (mul_pos (abs_pos.mpr hK) hccpos)).mpr hle
        obtain ⟨hs1, hs2⟩ := abs_le.mp habs
        refine ⟨ω₀ * (c₂ - c₁) / (K₀ * (c₁ + c₂)), hs1, hs2, ?_⟩
        field_simp
    · intro θ Ω hθ hΩ
      obtain ⟨h0, h1⟩ := hforce θ Ω hθ hΩ
      rw [eq_div_iff hcc]
      linear_combination c₂ * h0 + c₁ * h1
