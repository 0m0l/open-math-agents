import OMAReductions.R_mo_506044_R1

namespace MO506044Boundary
open Finset OMA.S_mo_506044

private theorem chooseReal (n : ℕ) : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right] at h
    have hr : ((n : ℝ) + 1) * (n : ℝ) = ((n + 1).choose 2 : ℝ) * 2 := by
      exact_mod_cast h
    push_cast
    nlinarith

private theorem pairSum {v : ℕ} (W A : Finset (Fin v)) (α β : ℝ) :
    (∑ e ∈ W.powersetCard 2, twoClass A α β e) =
      α * (W.card.choose 2 : ℝ) + (1 - α) * ((W ∩ A).card.choose 2 : ℝ) +
        (β - α) * ((W \ A).card.choose 2 : ℝ) := by
  classical
  have sub : (W.powersetCard 2).filter (fun e => e ⊆ A) = (W ∩ A).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  have dis : (W.powersetCard 2).filter (fun e => Disjoint e A) = (W \ A).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    tauto
  calc
    _ = ∑ e ∈ W.powersetCard 2,
        (α + (if e ⊆ A then 1 - α else 0) + (if Disjoint e A then β - α else 0)) := by
      apply sum_congr rfl
      intro e he
      by_cases hs : e ⊆ A
      · have hd : ¬ Disjoint e A := by
          intro hd
          have hempty := disjoint_self.mp (hd.mono_right hs)
          have hcard := (mem_powersetCard.mp he).2
          simp [hempty] at hcard
        simp [twoClass, hs, hd]
      · by_cases hd : Disjoint e A <;> simp [twoClass, hs, hd]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sub, dis]
      simp only [sum_const, nsmul_eq_mul, card_powersetCard]
      ring

private theorem boundary : OMA.R_mo_506044_R1.H1 := by
  classical
  intro v k hk hv hb
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := k)
    (by simpa using hv)
  let α : ℝ := -((k : ℝ) - 2) / 2
  let β : ℝ := ((k : ℝ) - 2) * ((k : ℝ) - 1) / 2
  let C : ℝ := (k.choose 2 : ℝ)
  have hC : 0 < C := by
    change (0 : ℝ) < (k.choose 2 : ℝ)
    exact_mod_cast Nat.choose_pos hk
  have sumAt (W : Finset (Fin v)) (hW : W.card = k) :
      (∑ e ∈ W.powersetCard 2, twoClass A α β e) = if W = A then C else 0 := by
    let j := (W \ A).card
    have hjs : j ≤ k := (card_le_card sdiff_subset).trans_eq hW
    have hjc : (W ∩ A).card + j = k := (card_inter_add_card_sdiff W A).trans hW
    have hjv : j ≤ v - k := by
      have hd : W \ A ⊆ univ \ A := sdiff_subset_sdiff_left A (subset_univ W)
      simpa [j, card_sdiff_of_subset (subset_univ A), hA] using card_le_card hd
    have hj : j ≤ 2 := by rcases hb with rfl | h <;> omega
    have hz : j = 0 ↔ W = A := by
      constructor
      · intro h
        have hs : W ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
        exact eq_of_subset_of_card_le hs (by rw [hA, hW])
      · rintro rfl
        simp [j]
    rw [pairSum, hW]
    have hh : ((W ∩ A).card : ℝ) + (j : ℝ) = (k : ℝ) := by exact_mod_cast hjc
    have hi : ((W ∩ A).card : ℝ) = (k : ℝ) - (j : ℝ) := by linarith
    change α * (k.choose 2 : ℝ) + (1 - α) * ((W ∩ A).card.choose 2 : ℝ) +
        (β - α) * (j.choose 2 : ℝ) = _
    unfold C
    simp only [chooseReal, hi, ← hz, α, β]
    interval_cases j <;> norm_num <;> ring
  have hmoment (p : ℕ) (hp : p ≠ 0) : moment k p (twoClass A α β) = C ^ p := by
    unfold moment
    calc
      _ = ∑ W ∈ (univ : Finset (Fin v)).powersetCard k, (if W = A then C ^ p else 0) := by
        apply sum_congr rfl
        intro W hW
        rw [sumAt W (mem_powersetCard.mp hW).2]
        split_ifs <;> simp [hp]
      _ = _ := by simp [hA]
  refine ⟨A, α, β, ?_, ?_⟩
  · rw [hmoment 2 (by decide)]
    positivity
  · rw [hmoment 4 (by decide), hmoment 2 (by decide)]
    ring

end MO506044Boundary

/-- An explicit two-class weight concentrates the pair-sum array on one k-set.
This proves the boundary hypothesis of the reduction, not its interior claims. -/
theorem OMA.solution : OMA.R_mo_506044_R1.H1 := MO506044Boundary.boundary
