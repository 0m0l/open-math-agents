import OMAReductions.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1
import Mathlib

theorem full_sq_cube (a b : ℕ) : Nat.Full 2 (a ^ 2 * b ^ 3) := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp) with h | h
  · exact (pow_dvd_pow_of_dvd (hpp.dvd_of_dvd_pow h) 2).mul_right _
  · exact ((pow_dvd_pow p (by norm_num : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd (hpp.dvd_of_dvd_pow h) 3)).mul_left _

theorem witness (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) :
    ∃ S : Multiset ℕ, Multiset.card S ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧
      a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 + a₃ ^ 2 * b₃ ^ 3 = S.sum :=
  ⟨a₁ ^ 2 * b₁ ^ 3 ::ₘ a₂ ^ 2 * b₂ ^ 3 ::ₘ {a₃ ^ 2 * b₃ ^ 3}, by simp, fun t ht => by
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact full_sq_cube _ _, by simp [add_assoc]⟩

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.H1
  intro h2
  dsimp only
  intro s p hs hp hs8 hp8 hnR
  obtain ⟨e, a₁, b₁, a₂, b₂, a₃, b₃, heq⟩ := h2 s p hs hp hs8 hp8 fun a₁ b₁ a₂ b₂ a₃ b₃ heq => by
    obtain ⟨S, hS1, hS2, hS3⟩ := witness a₁ b₁ a₂ b₂ a₃ b₃
    exact hnR ⟨S, hS1, hS2, by rw [← heq, hS3]⟩
  obtain ⟨S, hS1, hS2, hS3⟩ := witness a₁ b₁ a₂ b₂ a₃ b₃
  exact ⟨e, S, hS1, hS2, by rw [← heq, hS3]⟩
