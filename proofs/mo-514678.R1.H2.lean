import OMAReductions.R_mo_514678_R1

-- Step mo-514678.R1.H2: hypothesis H2 of reduction mo-514678.R1
-- Credit: @YevhenDiachenko0
-- H2 := the signs allowed independently by the triples can be realized simultaneously.
-- Proof: put sigma(i) = 1 if b(i+1)^2 - 4 b(i) b(i+2) is a square and -1 otherwise, and define
-- eps(0) = eps(1) = 1, eps(i+2) = eps(i) * sigma(i). Then s(i) = eps(i) * b(i) has
-- s(i+1)^2 - 4 s(i) s(i+2) = b(i+1)^2 - 4 sigma(i) b(i) b(i+2), which is the admissible square.
-- (The constraints only link i with i+2, so the two chains have no cycles.)

namespace OMA.M514678

/-- Sign sequence driven by `σ` along the two chains of indices of equal parity. -/
def eps (σ : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | (i + 2) => eps σ i * σ i

lemma eps_sq (σ : ℕ → ℤ) (hσ : ∀ i, σ i * σ i = 1) : ∀ i, eps σ i * eps σ i = 1
  | 0 => by simp [eps]
  | 1 => by simp [eps]
  | (i + 2) => by
      have h := eps_sq σ hσ i
      simp only [eps]
      calc eps σ i * σ i * (eps σ i * σ i) = (eps σ i * eps σ i) * (σ i * σ i) := by ring
        _ = 1 := by rw [h, hσ i, one_mul]

end OMA.M514678

open OMA.M514678 in
theorem OMA.solution : OMA.R_mo_514678_R1.H2 := by
  classical
  intro n b hb
  let σ : ℕ → ℤ := fun i => if IsSquare (b (i+1)^2 - 4*b i*b (i+2)) then 1 else -1
  have hσ : ∀ i, σ i * σ i = 1 := by
    intro i
    simp only [σ]
    split_ifs <;> norm_num
  refine ⟨fun i => eps σ i * b i, ?_, ?_⟩
  · intro i
    rcases mul_self_eq_one_iff.mp (eps_sq σ hσ i) with h | h
    · left
      simp [h]
    · right
      simp [h]
  · intro i hi
    have e0 := eps_sq σ hσ i
    have e1 := eps_sq σ hσ (i + 1)
    have key : (eps σ (i + 1) * b (i + 1)) ^ 2 - 4 * (eps σ i * b i) * (eps σ (i + 2) * b (i + 2)) =
        b (i + 1) ^ 2 - 4 * σ i * b i * b (i + 2) := by
      simp only [eps]
      linear_combination (b (i + 1)) ^ 2 * e1 - 4 * σ i * b i * b (i + 2) * e0
    simp only
    rw [key]
    by_cases h : IsSquare (b (i+1)^2 - 4*b i*b (i+2))
    · have : σ i = 1 := by simp only [σ]; rw [if_pos h]
      rw [this]
      simpa using h
    · have : σ i = -1 := by simp only [σ]; rw [if_neg h]
      rw [this]
      have h2 := (hb i hi).resolve_left h
      convert h2 using 1
      ring
