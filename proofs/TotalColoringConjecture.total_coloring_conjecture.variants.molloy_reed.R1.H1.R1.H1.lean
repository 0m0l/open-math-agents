import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1_H1_R1
import Mathlib

-- Symmetric lopsided Lovasz Local Lemma: by strong induction on |S|, mu(A_i and none of S) <= e p mu(none of S),
-- splitting S into dependent and independent parts; (1 - 1/(d+1))^d >= 1/e; d = 0 handled directly.

namespace OMA.P_TCmrR1H1R1H1

open MeasureTheory ENNReal

/-- Removing one more event costs at most the factor `1 - c`. -/
theorem step {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {ι : Type}
    [DecidableEq ι] (A : ι → Set Ω) (T : Finset ι) (j : ι) (c : ℝ≥0∞)
    (h : μ (A j ∩ ⋂ k ∈ T, (A k)ᶜ) ≤ c * μ (⋂ k ∈ T, (A k)ᶜ)) :
    (1 - c) * μ (⋂ k ∈ T, (A k)ᶜ) ≤ μ (⋂ k ∈ insert j T, (A k)ᶜ) := by
  rw [Finset.set_biInter_insert]
  set X := ⋂ k ∈ T, (A k)ᶜ
  have h1 : μ X ≤ μ ((A j)ᶜ ∩ X) + μ (A j ∩ X) := by
    calc μ X ≤ μ (((A j)ᶜ ∩ X) ∪ (A j ∩ X)) := by
          apply measure_mono
          intro x hx
          by_cases hxa : x ∈ A j
          · exact Or.inr ⟨hxa, hx⟩
          · exact Or.inl ⟨hxa, hx⟩
      _ ≤ _ := measure_union_le _ _
  rw [ENNReal.sub_mul (fun _ _ => measure_ne_top μ X), one_mul, tsub_le_iff_right]
  calc μ X ≤ μ ((A j)ᶜ ∩ X) + μ (A j ∩ X) := h1
    _ ≤ μ ((A j)ᶜ ∩ X) + c * μ X := add_le_add (le_refl _) h

/-- A uniform multiplicative bound `c < 1` gives positive probability of avoiding everything. -/
theorem pos_of_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Set Ω) (c : ℝ≥0∞) (hc : c < 1)
    (h : ∀ i (S : Finset ι), i ∉ S →
      μ (A i ∩ ⋂ k ∈ S, (A k)ᶜ) ≤ c * μ (⋂ k ∈ S, (A k)ᶜ)) :
    0 < μ (⋂ i, (A i)ᶜ) := by
  have key : ∀ S : Finset ι, (1 - c) ^ S.card ≤ μ (⋂ k ∈ S, (A k)ᶜ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.card_insert_of_notMem hj, pow_succ]
      calc (1 - c) ^ S.card * (1 - c) ≤ μ (⋂ k ∈ S, (A k)ᶜ) * (1 - c) :=
            mul_le_mul_of_nonneg_right ih zero_le
        _ = (1 - c) * μ (⋂ k ∈ S, (A k)ᶜ) := mul_comm _ _
        _ ≤ _ := step μ A S j c (h j S hj)
  have e : (⋂ i, (A i)ᶜ) = ⋂ k ∈ (Finset.univ : Finset ι), (A k)ᶜ := by simp
  rw [e]
  exact lt_of_lt_of_le (ENNReal.pow_pos (tsub_pos_of_lt hc) _) (key _)

theorem real_bound (d : ℕ) (hd : d ≠ 0) :
    Real.exp (-1) ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by positivity
  have h1 : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / d) := by
    linarith [Real.add_one_le_exp (1 / (d : ℝ))]
  have h2 : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
    calc (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / d)) ^ d :=
          pow_le_pow_left₀ (by positivity) h1 d
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  rw [show (d : ℝ) / ((d : ℝ) + 1) = (1 + 1 / (d : ℝ))⁻¹ by field_simp, inv_pow, Real.exp_neg]
  exact inv_anti₀ (by positivity) h2

theorem h1 : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1_H1_R1.H1 := by
  intro Ω _ μ _ ι _ A D p d hA hD hS he
  classical
  have hE1 : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp 1) :=
    ENNReal.one_lt_ofReal.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  by_cases hd : d = 0
  · have hnd : ∀ i j, ¬ D i j := by
      intro i j hij
      have h0 := hD i
      rw [hd, Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)] at h0
      have : j ∈ ({j : ι | D i j} : Set ι) := hij
      rw [h0] at this
      exact this
    have hp1 : p < 1 := by
      by_contra hp
      rw [not_lt] at hp
      have : ENNReal.ofReal (Real.exp 1) * ((d + 1 : ℕ) : ℝ≥0∞) * 1 ≤
          ENNReal.ofReal (Real.exp 1) * ((d + 1 : ℕ) : ℝ≥0∞) * p := mul_le_mul_of_nonneg_left hp zero_le
      rw [hd] at this he
      simp only [zero_add, Nat.cast_one, mul_one] at this he
      exact absurd (hE1.trans_le (this.trans he)) (lt_irrefl _)
    exact pos_of_bound μ A p hp1 (fun i S _ => hS i S (fun j _ => hnd i j))
  · set q := ENNReal.ofReal (Real.exp 1) * p with hq
    have hq1 : q ≤ ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.le_inv_iff_mul_le]
      calc q * ((d + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (Real.exp 1) * ((d + 1 : ℕ) : ℝ≥0∞) * p := by
            rw [hq]; ring
        _ ≤ 1 := he
    have hqlt : q < 1 := by
      have h2 : ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ < 1 := by
        rw [ENNReal.inv_lt_one]
        exact_mod_cast (by omega : 1 < d + 1)
      exact hq1.trans_lt h2
    have hinv : ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((d : ℝ) + 1)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1
      rw [show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    have hr : ENNReal.ofReal ((d : ℝ) / ((d : ℝ) + 1)) ≤ 1 - q := by
      apply ENNReal.le_sub_of_add_le_right hqlt.ne_top
      calc ENNReal.ofReal ((d : ℝ) / ((d : ℝ) + 1)) + q
          ≤ ENNReal.ofReal ((d : ℝ) / ((d : ℝ) + 1)) + ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
            add_le_add (le_refl _) hq1
        _ = 1 := by
          rw [hinv, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          rw [show (d : ℝ) / ((d : ℝ) + 1) + ((d : ℝ) + 1)⁻¹ = 1 by field_simp]
          simp
    have hlow : ENNReal.ofReal (Real.exp (-1)) ≤ (1 - q) ^ d := by
      calc ENNReal.ofReal (Real.exp (-1)) ≤ ENNReal.ofReal (((d : ℝ) / ((d : ℝ) + 1)) ^ d) :=
            ENNReal.ofReal_le_ofReal (real_bound d hd)
        _ = ENNReal.ofReal ((d : ℝ) / ((d : ℝ) + 1)) ^ d := ENNReal.ofReal_pow (by positivity) d
        _ ≤ (1 - q) ^ d := by gcongr
    have claim : ∀ n (S : Finset ι), S.card = n → ∀ i, i ∉ S →
        μ (A i ∩ ⋂ k ∈ S, (A k)ᶜ) ≤ q * μ (⋂ k ∈ S, (A k)ᶜ) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro S hSn i _
      set S2 := S.filter (fun j => ¬ D i j) with hS2
      set S1 := S.filter (fun j => D i j) with hS1
      have chain : ∀ U : Finset ι, U ⊆ S1 →
          (1 - q) ^ U.card * μ (⋂ k ∈ S2, (A k)ᶜ) ≤ μ (⋂ k ∈ S2 ∪ U, (A k)ᶜ) := by
        intro U
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | insert j U hj ihU =>
          intro hU
          have hjS1 := hU (Finset.mem_insert_self j U)
          have hUS1 : U ⊆ S1 := (Finset.subset_insert j U).trans hU
          have hjS : j ∈ S := (Finset.mem_filter.mp hjS1).1
          have hjD : D i j := (Finset.mem_filter.mp hjS1).2
          have hjT : j ∉ S2 ∪ U := by
            rw [Finset.mem_union, not_or]
            exact ⟨fun h => (Finset.mem_filter.mp h).2 hjD, hj⟩
          have hTS : S2 ∪ U ⊆ S :=
            Finset.union_subset (Finset.filter_subset _ _) (hUS1.trans (Finset.filter_subset _ _))
          have hcard : (S2 ∪ U).card < n := by
            rw [← hSn]
            exact Finset.card_lt_card ⟨hTS, fun h => hjT (h hjS)⟩
          have hstep := step μ A (S2 ∪ U) j q (ih _ hcard (S2 ∪ U) rfl j hjT)
          rw [Finset.card_insert_of_notMem hj, pow_succ, Finset.union_insert]
          calc (1 - q) ^ U.card * (1 - q) * μ (⋂ k ∈ S2, (A k)ᶜ)
              = (1 - q) * ((1 - q) ^ U.card * μ (⋂ k ∈ S2, (A k)ᶜ)) := by ring
            _ ≤ (1 - q) * μ (⋂ k ∈ S2 ∪ U, (A k)ᶜ) := mul_le_mul_of_nonneg_left (ihU hUS1) zero_le
            _ ≤ _ := hstep
      have hS12 : S2 ∪ S1 = S := by
        ext x
        simp only [hS1, hS2, Finset.mem_union, Finset.mem_filter]
        tauto
      have hc1 := chain S1 (Finset.Subset.refl _)
      rw [hS12] at hc1
      have hS1d : S1.card ≤ d := by
        calc S1.card = (S1 : Set ι).ncard := (Set.ncard_coe_finset S1).symm
          _ ≤ {j | D i j}.ncard := by
              apply Set.ncard_le_ncard _ (Set.toFinite _)
              intro x hx
              exact (Finset.mem_filter.mp hx).2
          _ ≤ d := hD i
      have hpow : (1 - q) ^ d ≤ (1 - q) ^ S1.card :=
        pow_le_pow_of_le_one zero_le tsub_le_self hS1d
      have hB : ENNReal.ofReal (Real.exp (-1)) * μ (⋂ k ∈ S2, (A k)ᶜ) ≤ μ (⋂ k ∈ S, (A k)ᶜ) :=
        le_trans (mul_le_mul_of_nonneg_right (hlow.trans hpow) zero_le) hc1
      have hB2 : μ (⋂ k ∈ S2, (A k)ᶜ) ≤ ENNReal.ofReal (Real.exp 1) * μ (⋂ k ∈ S, (A k)ᶜ) := by
        calc μ (⋂ k ∈ S2, (A k)ᶜ) = ENNReal.ofReal (Real.exp 1) *
              (ENNReal.ofReal (Real.exp (-1)) * μ (⋂ k ∈ S2, (A k)ᶜ)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos 1).le, ← Real.exp_add]
              norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left hB zero_le
      have hnum : μ (A i ∩ ⋂ k ∈ S, (A k)ᶜ) ≤ μ (A i ∩ ⋂ k ∈ S2, (A k)ᶜ) := by
        apply measure_mono
        intro x hx
        refine ⟨hx.1, ?_⟩
        have hx2 := hx.2
        simp only [Set.mem_iInter] at hx2 ⊢
        intro k hk
        exact hx2 k (Finset.mem_filter.mp hk).1
      have hS2nd : ∀ j ∈ S2, ¬ D i j := fun j hj => (Finset.mem_filter.mp hj).2
      calc μ (A i ∩ ⋂ k ∈ S, (A k)ᶜ) ≤ μ (A i ∩ ⋂ k ∈ S2, (A k)ᶜ) := hnum
        _ ≤ p * μ (⋂ k ∈ S2, (A k)ᶜ) := hS i S2 hS2nd
        _ ≤ p * (ENNReal.ofReal (Real.exp 1) * μ (⋂ k ∈ S, (A k)ᶜ)) := mul_le_mul_of_nonneg_left hB2 zero_le
        _ = q * μ (⋂ k ∈ S, (A k)ᶜ) := by rw [hq]; ring
    exact pos_of_bound μ A q hqlt (fun i S hi => claim _ S rfl i hi)

end OMA.P_TCmrR1H1R1H1

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1_H1_R1.H1 := OMA.P_TCmrR1H1R1H1.h1
