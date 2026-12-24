import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step: hypothesis H2 of the reduction. For each i in the first set and each j < h, the window
-- (i * 2h + j, i * 2h + j + h] lies inside the empty block (i * 2h, (i + 1) * 2h], so its start
-- i * 2h + j is in the second set. The map (i, j) -> i * 2h + j is injective for j < 2h, so the
-- second set has at least (first set).card * h elements.

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
  intro lo hi h
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  have key : ∀ a b : ℕ, b < 2 * h → (a * (2 * h) + b) / (2 * h) = a := by
    intro a b hb
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
  rw [show ∀ s : Finset ℕ, s.card * h = (s ×ˢ Finset.range h).card from
    fun s => by rw [Finset.card_product, Finset.card_range]]
  apply Finset.card_le_card_of_injOn (fun ij : ℕ × ℕ => ij.1 * (2 * h) + ij.2)
  · intro ij hij
    obtain ⟨i, j⟩ := ij
    have hij' : (i ∈ Finset.Ico lo hi ∧
        ((Finset.Ioc (i * (2 * h)) ((i + 1) * (2 * h))).filter Nat.Prime).card = 0) ∧ j < h := by
      simpa only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] using hij
    obtain ⟨⟨hi1, hc⟩, hj⟩ := hij'
    rw [Finset.mem_Ico] at hi1
    have hm1 : lo * (2 * h) ≤ i * (2 * h) := Nat.mul_le_mul_right _ hi1.1
    have hm2 : (i + 1) * (2 * h) ≤ hi * (2 * h) := Nat.mul_le_mul_right _ hi1.2
    have hsub : (Finset.Ioc (i * (2 * h) + j) (i * (2 * h) + j + h)).filter Nat.Prime ⊆
        (Finset.Ioc (i * (2 * h)) ((i + 1) * (2 * h))).filter Nat.Prime := by
      apply Finset.filter_subset_filter
      intro x hx
      rw [Finset.mem_Ioc] at hx ⊢
      constructor
      · omega
      · have : (i + 1) * (2 * h) = i * (2 * h) + 2 * h := by ring
        omega
    have hle := Finset.card_le_card hsub
    have hmem : i * (2 * h) + j ∈ (Finset.Ico (lo * (2 * h)) (hi * (2 * h))).filter
        (fun x => ((Finset.Ioc x (x + h)).filter Nat.Prime).card = 0) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have : (i + 1) * (2 * h) = i * (2 * h) + 2 * h := by ring
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    simpa only [Finset.mem_coe] using hmem
  · rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 heq
    have hj : j < h := by
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1
      exact h1.2
    have hj' : j' < h := by
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h2
      exact h2.2
    try simp only at heq
    have hi : i = i' := by
      have e1 := key i j (by omega)
      have e2 := key i' j' (by omega)
      rw [heq] at e1
      omega
    subst hi
    have hjj : j = j' := by omega
    subst hjj
    rfl
