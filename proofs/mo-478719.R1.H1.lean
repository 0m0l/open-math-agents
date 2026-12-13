import OMAReductions.R_mo_478719_R1

open OMA.S_mo_478719

theorem OMA.solution : OMA.R_mo_478719_R1.H1 := by
  classical
  intro X hu
  constructor
  · refine ⟨fun _ => ∅, ?_⟩
    intro s w hw hs
    simp [win]
  · intro p hp
    obtain ⟨g, guarantee⟩ := hp
    by_contra! hpos
    let size := fun x : X => (g [x]).card
    obtain ⟨K, hK⟩ := Cardinal.exists_infinite_fiber' size hu
    have inf : (size ⁻¹' {K}).Infinite := Set.infinite_coe_iff.mp hK
    obtain ⟨m, hm⟩ := exists_nat_gt ((K : ℝ) / p)
    have mp : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hpos.le) hm
    obtain ⟨s, subset, card⟩ := inf.exists_subset_card_eq m
    let w : X → ℝ := fun _ => 1 / m
    have norm : ∑ x ∈ s, w x = 1 := by simp [w, card, mp.ne']
    have success := guarantee s w (fun x _ => by dsimp [w]; positivity) norm
    have atom (x : X) (hx : x ∈ s) : win s w g 0 [x] ≤ (K : ℝ)/m := by
      have small : (s ∩ g [x]).card ≤ K := by
        have eq : (g [x]).card = K := subset hx
        rw [← eq]
        apply Finset.card_le_card
        exact fun _ h => (Finset.mem_inter.mp h).2
      have eq : win s w g 0 [x] = ((s ∩ g [x]).card : ℝ)/m := by
        simp [win, w, div_eq_mul_inv]
      rw [eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast small) mp.le
    have total : win s w g 1 [] ≤ (K : ℝ) / m := by
      calc
        _ ≤ ∑ x ∈ s, w x * ((K : ℝ)/m) := by
          apply Finset.sum_le_sum
          intro x hx
          exact mul_le_mul_of_nonneg_left (atom x hx) (by dsimp [w]; positivity)
        _ = _ := by rw [← Finset.sum_mul, norm, one_mul]
    have sharp : (K : ℝ)/m < p := (div_lt_iff₀ mp).2 (by
      have b := (div_lt_iff₀ hpos).1 hm
      linarith [mul_comm (m : ℝ) p])
    exact (not_lt_of_ge (success.trans total)) sharp
