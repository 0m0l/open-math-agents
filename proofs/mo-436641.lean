import OMAStatements.S_mo_436641

namespace OMA.Aux_mo436641

open Filter Topology

lemma key (c a : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc : Summable c)
    (hs : ∑' k, c k ≤ 1 / 2) (ha : ∀ k, |a k - 1| ≤ c k) (ha0 : ∀ k, 0 ≤ a k) :
    |(∏' k, a k) - 1| ≤ 2 * ∑' k, c k := by
  set δ := ∑' k, c k with hδ
  have hδ0 : 0 ≤ δ := tsum_nonneg hc0
  have hck : ∀ k, c k ≤ 1 / 2 := fun k => (hc.le_tsum k (fun j _ => hc0 j)).trans hs
  by_cases hm : Multipliable a
  · have hP := hm.hasProd
    have hup : ∀ s : Finset ℕ, ∏ i ∈ s, a i ≤ Real.exp δ := by
      intro s
      calc ∏ i ∈ s, a i ≤ ∏ i ∈ s, Real.exp (c i) := by
            apply Finset.prod_le_prod (fun i _ => ha0 i)
            intro i _
            have := (abs_le.mp (ha i)).2
            have := Real.add_one_le_exp (c i)
            linarith
        _ = Real.exp (∑ i ∈ s, c i) := by rw [Real.exp_sum]
        _ ≤ Real.exp δ := Real.exp_le_exp.mpr (hc.sum_le_tsum s (fun j _ => hc0 j))
    have hlow : ∀ s : Finset ℕ, Real.exp (-(2 * δ)) ≤ ∏ i ∈ s, a i := by
      intro s
      calc Real.exp (-(2 * δ)) ≤ Real.exp (∑ i ∈ s, (-(2 * c i))) := by
            apply Real.exp_le_exp.mpr
            have := hc.sum_le_tsum s (fun j _ => hc0 j)
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
            linarith
        _ = ∏ i ∈ s, Real.exp (-(2 * c i)) := by rw [Real.exp_sum]
        _ ≤ ∏ i ∈ s, a i := by
            apply Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le)
            intro i _
            have h1 := (abs_le.mp (ha i)).1
            have hci := hck i
            have hpos : 0 < 1 - c i := by linarith
            have := Real.one_sub_inv_le_log_of_pos hpos
            have h2 : (1 - c i)⁻¹ ≤ 1 + 2 * c i := by
              rw [inv_le_iff_one_le_mul₀ hpos]
              nlinarith [hc0 i]
            have h3 : -(2 * c i) ≤ Real.log (1 - c i) := by linarith
            calc Real.exp (-(2 * c i)) ≤ Real.exp (Real.log (1 - c i)) := Real.exp_le_exp.mpr h3
              _ = 1 - c i := Real.exp_log hpos
              _ ≤ a i := by linarith
    have hPle : ∏' k, a k ≤ Real.exp δ :=
      le_of_tendsto' hP hup
    have hPge : Real.exp (-(2 * δ)) ≤ ∏' k, a k :=
      ge_of_tendsto' hP hlow
    have e1 : Real.exp δ ≤ 1 / (1 - δ) := Real.exp_bound_div_one_sub_of_interval hδ0 (by linarith)
    have e2 : 1 / (1 - δ) ≤ 1 + 2 * δ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have e3 := Real.add_one_le_exp (-(2 * δ))
    rw [abs_le]; constructor <;> linarith
  · rw [tprod_eq_one_of_not_multipliable hm]; simp; positivity

end OMA.Aux_mo436641

theorem OMA.solution : type_of% @OMA.S_mo_436641.main := by
  intro σ hσ ε hε
  open Filter Topology in
  have hs : Summable (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ) ^ (-σ)) := by
    have h := Nat.Primes.summable_rpow.mpr (show -σ < -1 by linarith)
    have hinj : Function.Injective (fun k : ℕ => (⟨Nat.nth Nat.Prime k,
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k⟩ : Nat.Primes)) := by
      intro a b hab
      exact Nat.nth_injective Nat.infinite_setOfPred_prime (congrArg Subtype.val hab)
    have h2 := h.comp_injective hinj
    convert h2 using 1
    · rfl
    · rfl
  have ht := tendsto_sum_nat_add (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ) ^ (-σ))
  set m : ℝ := min (1 / 2) (ε / 2) with hm
  have hm0 : 0 < m := lt_min (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hm0))
  refine ⟨N, fun n hn t => ?_⟩
  have hcs : Summable (fun k : ℕ => (Nat.nth Nat.Prime (k + n) : ℝ) ^ (-σ)) :=
    hs.comp_injective (add_left_injective n)
  have hlt := hN n hn
  have hm1 : m ≤ 1 / 2 := min_le_left _ _
  have hm2 : m ≤ ε / 2 := min_le_right _ _
  have := OMA.Aux_mo436641.key (fun k : ℕ => (Nat.nth Nat.Prime (k + n) : ℝ) ^ (-σ))
    (fun k => ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖)
    (fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _) hcs (by linarith) ?_ (fun k => norm_nonneg _)
  · linarith
  · intro k
    have hp : 0 < Nat.nth Nat.Prime (k + n) :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + n)).pos
    have h1 := abs_norm_sub_norm_le (1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))) 1
    rw [sub_sub_cancel_left, norm_neg, norm_one, Complex.norm_natCast_cpow_of_pos hp] at h1
    simpa using h1
