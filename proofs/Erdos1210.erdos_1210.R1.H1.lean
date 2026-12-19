import OMAReductions.R_Erdos1210_erdos_1210_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos1210_erdos_1210_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ) + 1, fun n A hA_range hA_cop => ?_⟩
  let B0 : Finset ℕ := A.image (fun a => n - a)
  let B : Finset ℕ := B0.erase 1
  have hB_range : ∀ b ∈ B, 2 ≤ b ∧ b < n := by
    intro b hb
    have hb1 : b ≠ 1 := (Finset.mem_erase.mp hb).1
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hb).2
    have h1 := hA_range a ha
    omega
  have hB_cop : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n - x).Coprime (n - y) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hy).2
    have ha' := hA_range a ha
    have hb' := hA_range b hb
    rw [show n - (n - a) = a by omega, show n - (n - b) = b by omega]
    exact hA_cop a ha b hb (fun hab => hxy (hab ▸ rfl))
  have hboundQ := hC n B hB_range hB_cop
  have hboundR : (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) ≤
      (∑ p ∈ (range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + (C : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hboundQ
    simpa [Rat.cast_sum] using h
  have hsum_eq' : ∑ a ∈ A, (1 / ((n : ℝ) - (a : ℝ))) = ∑ b ∈ B0, (1 : ℝ) / (b : ℝ) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := hA_range a ha
      rw [Nat.cast_sub ha'.2.le]
    · intro a ha b hb hab
      dsimp only at hab
      have ha' := hA_range a ha
      have hb' := hA_range b hb
      omega
  have hsplit : ∑ b ∈ B0, (1 : ℝ) / (b : ℝ) ≤ (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) + 1 := by
    by_cases h1 : 1 ∈ B0
    · rw [← Finset.add_sum_erase B0 (fun b => (1 : ℝ) / (b : ℝ)) h1]
      simp [B]
      linarith
    · have hBeq : B = B0 := Finset.erase_eq_of_notMem h1
      rw [hBeq]
      linarith
  have hprime_eq : (range n).filter Prime = (range n).filter Nat.Prime := by
    ext p
    simp [Nat.prime_iff]
  rw [hsum_eq', hprime_eq]
  linarith
