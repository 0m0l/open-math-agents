import OMAStatements.S_mo_72209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72209.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ q r α β T hαβ lam
    dsimp only [lam]
    calc (1 - q * T) * (1 - r * T) * (1 - α * T) * (1 - β * T)
        = 1 - (q + r + α + β) * T + (q * r + α * β + (q + r) * (α + β)) * T ^ 2 -
            ((q + r) * (α * β) + (q * r) * (α + β)) * T ^ 3 + (q * r) * (α * β) * T ^ 4 := by ring
      _ = 1 - (q + r + α + β) * T + (2 * q * r + (q + r) * (α + β)) * T ^ 2 -
            q * r * (q + r + α + β) * T ^ 3 + (q * r) ^ 2 * T ^ 4 := by rw [hαβ]; ring
  · intro K _ q r α β T hαβ hqr hT P
    dsimp only [P]
    have hmul : q * r * T ≠ 0 := mul_ne_zero hqr hT
    have hp : (q * r) ^ 2 * T ^ 4 *
        ((1 - q * (q * r * T)⁻¹) * (1 - r * (q * r * T)⁻¹) *
         (1 - α * (q * r * T)⁻¹) * (1 - β * (q * r * T)⁻¹)) =
        (r * T - 1) * (q * T - 1) * (β * T - 1) * (α * T - 1) := by
      have hq_ne : q ≠ 0 := left_ne_zero_of_mul hqr
      have hr_ne : r ≠ 0 := right_ne_zero_of_mul hqr
      have h1 : q * r * T * (1 - q * (q * r * T)⁻¹) = q * (r * T - 1) := by
        field_simp [hq_ne, hr_ne, hT]
      have h2 : q * r * T * (1 - r * (q * r * T)⁻¹) = r * (q * T - 1) := by
        field_simp [hq_ne, hr_ne, hT]
      have h3 : q * r * T * (1 - α * (q * r * T)⁻¹) = α * (β * T - 1) := by
        field_simp [hq_ne, hr_ne, hT]; linear_combination -T * hαβ
      have h4 : q * r * T * (1 - β * (q * r * T)⁻¹) = β * (α * T - 1) := by
        field_simp [hq_ne, hr_ne, hT]; linear_combination -T * hαβ
      have htot : (q * r * T) ^ 4 *
          ((1 - q * (q * r * T)⁻¹) * (1 - r * (q * r * T)⁻¹) *
           (1 - α * (q * r * T)⁻¹) * (1 - β * (q * r * T)⁻¹)) =
          (q * r) ^ 2 * ((r * T - 1) * (q * T - 1) * (β * T - 1) * (α * T - 1)) := by
        calc (q * r * T) ^ 4 *
              ((1 - q * (q * r * T)⁻¹) * (1 - r * (q * r * T)⁻¹) *
               (1 - α * (q * r * T)⁻¹) * (1 - β * (q * r * T)⁻¹))
            = (q * r * T * (1 - q * (q * r * T)⁻¹)) *
              (q * r * T * (1 - r * (q * r * T)⁻¹)) *
              (q * r * T * (1 - α * (q * r * T)⁻¹)) *
              (q * r * T * (1 - β * (q * r * T)⁻¹)) := by ring
          _ = (q * (r * T - 1)) * (r * (q * T - 1)) * (α * (β * T - 1)) * (β * (α * T - 1)) := by
                rw [h1, h2, h3, h4]
          _ = (q * r) * (α * β) * ((r * T - 1) * (q * T - 1) * (β * T - 1) * (α * T - 1)) := by ring
          _ = (q * r) ^ 2 * ((r * T - 1) * (q * T - 1) * (β * T - 1) * (α * T - 1)) := by
                rw [hαβ]; ring
      have hqrsq : (q * r) ^ 2 ≠ 0 := pow_ne_zero 2 hqr
      apply mul_left_cancel₀ hqrsq
      calc (q * r) ^ 2 * ((q * r) ^ 2 * T ^ 4 *
              ((1 - q * (q * r * T)⁻¹) * (1 - r * (q * r * T)⁻¹) *
               (1 - α * (q * r * T)⁻¹) * (1 - β * (q * r * T)⁻¹)))
          = (q * r * T) ^ 4 *
              ((1 - q * (q * r * T)⁻¹) * (1 - r * (q * r * T)⁻¹) *
               (1 - α * (q * r * T)⁻¹) * (1 - β * (q * r * T)⁻¹)) := by ring
        _ = (q * r) ^ 2 * ((r * T - 1) * (q * T - 1) * (β * T - 1) * (α * T - 1)) := htot
    rw [hp]; ring
  · intro a b c d n r m n' r' m'
    have hdisc : 4 * n' * m' - r' ^ 2 = (a * d - b * c) ^ 2 * (4 * n * m - r ^ 2) := by
      dsimp only [n', r', m']; ring
    refine ⟨hdisc, fun hdet ↦ ?_⟩
    rw [hdisc]
    rcases hdet with h1 | h1 <;> (rw [h1]; ring)
  · intro k c n r m hgcd
    rw [hgcd]; simp
  · intro n r m hn hd
    nlinarith [sq_nonneg r]
