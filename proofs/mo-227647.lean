import OMAStatements.S_mo_227647
import Mathlib.NumberTheory.ZetaValues

-- Credit: @pankajarm

open OMA.S_mo_227647

namespace OMA.P_mo_227647

noncomputable def weight (k : ℤ) : ℝ := (1 : ℝ) / (k : ℝ) ^ 2

lemma weight_nonneg (k : ℤ) : 0 ≤ weight k := by
  unfold weight
  positivity

lemma weight_sum : HasSum weight (Real.pi ^ 2 / 3) := by
  have hp : HasSum (fun n : ℕ => weight (n : ℤ)) (Real.pi ^ 2 / 6) := by
    simpa [weight] using hasSum_zeta_two
  have hn : HasSum (fun n : ℕ => weight (-(n : ℤ))) (Real.pi ^ 2 / 6) := by
    simpa [weight, neg_pow] using hp
  have hz : weight 0 = 0 := by simp [weight]
  have hs := hp.of_nat_of_neg hn
  rw [hz, sub_zero] at hs
  have h : Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6 = Real.pi ^ 2 / 3 := by ring
  rwa [h] at hs

end OMA.P_mo_227647

open OMA.P_mo_227647

theorem OMA.solution : type_of% @OMA.S_mo_227647.main := by
  constructor
  · intro s hs
    constructor
    · intro c hc hw
      have hle (k : ℤ) : ‖c k‖ ^ 2 ≤ |(k : ℝ)| ^ (2 * s) * ‖c k‖ ^ 2 := by
        by_cases hk : k = 0
        · simp [hk, hc]
        have habs : (1 : ℝ) ≤ |(k : ℝ)| := by
          exact_mod_cast Int.one_le_abs hk
        have hpow := Real.one_le_rpow habs (show 0 ≤ 2 * s by positivity)
        simpa using mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖c k‖)
      have hu := Summable.of_nonneg_of_le (fun k => sq_nonneg ‖c k‖) hle hw
      exact ⟨hu, hu.tsum_le_tsum hle hw⟩
    · let c : ℤ → ℂ := fun k => if k = 1 then 1 else 0
      have h₁ : (∑' k : ℤ, ‖c k‖ ^ 2) = 1 := by
        rw [tsum_eq_single (1 : ℤ)]
        · simp [c]
        · intro k hk
          simp [c, hk]
      have h₂ : (∑' k : ℤ, |(k : ℝ)| ^ (2 * s) * ‖c k‖ ^ 2) = 1 := by
        rw [tsum_eq_single (1 : ℤ)]
        · simp [c]
        · intro k hk
          simp [c, hk]
      exact ⟨c, by simp [c], by rw [h₁]; norm_num, h₁.trans h₂.symm⟩
  · constructor
    · intro c hc hw
      have hpoint (k : ℤ) : ‖c k‖ ^ 2 ≤ weight k * ((k : ℝ) ^ 2 * ‖c k‖ ^ 2) := by
        by_cases hk : k = 0
        · simp [hk, hc]
        have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
        unfold weight
        apply le_of_eq
        field_simp
      have henergy : 0 ≤ ∑' k : ℤ, (k : ℝ) ^ 2 * ‖c k‖ ^ 2 :=
        tsum_nonneg fun _ => by positivity
      have hconst : 0 ≤ Real.pi ^ 2 / 3 := by positivity
      have hbound (t : Finset ℤ) : (∑ k ∈ t, ‖c k‖) ≤
          Real.sqrt ((Real.pi ^ 2 / 3) * ∑' k : ℤ, (k : ℝ) ^ 2 * ‖c k‖ ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t
          (fun k _ => weight_nonneg k) (fun k _ => by positivity)
          (fun k _ => hpoint k)).trans ?_
        have ha := weight_sum.summable.sum_le_tsum t (fun k _ => weight_nonneg k)
        rw [weight_sum.tsum_eq] at ha
        have hb := hw.sum_le_tsum t (fun _ _ => by positivity)
        exact mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => by positivity) hconst
      have hu := summable_of_sum_le (fun k => norm_nonneg (c k)) hbound
      refine ⟨hu, ?_⟩
      have h := hu.tsum_le_of_sum_le hbound
      have hnonneg : 0 ≤ ∑' k : ℤ, ‖c k‖ := tsum_nonneg fun _ => norm_nonneg _
      calc
        (∑' k : ℤ, ‖c k‖) ^ 2 ≤
            (Real.sqrt ((Real.pi ^ 2 / 3) * ∑' k : ℤ, (k : ℝ) ^ 2 * ‖c k‖ ^ 2)) ^ 2 := by
          gcongr
        _ = _ := Real.sq_sqrt (mul_nonneg hconst henergy)
    · let c : ℤ → ℂ := fun k => (weight k : ℂ)
      have hn (k : ℤ) : ‖c k‖ = weight k := Complex.norm_of_nonneg (weight_nonneg k)
      have he (k : ℤ) : (k : ℝ) ^ 2 * ‖c k‖ ^ 2 = weight k := by
        rw [hn]
        by_cases hk : k = 0
        · simp [hk, weight]
        have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
        unfold weight
        field_simp
      refine ⟨c, by simp [c, weight], weight_sum.summable.congr (fun k => (he k).symm), ?_, ?_⟩
      · rw [tsum_congr hn, weight_sum.tsum_eq]
        positivity
      · rw [tsum_congr hn, tsum_congr he, weight_sum.tsum_eq]
        ring
