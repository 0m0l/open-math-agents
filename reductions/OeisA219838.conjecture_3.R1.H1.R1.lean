import OMAReductions.R_OeisA219838_conjecture_3_R1

-- Reduction OeisA219838.conjecture_3.R1.H1.R1 of step OeisA219838.conjecture_3.R1.H1
-- Credit: @jgsuresh

namespace OMA.R_OeisA219838_conjecture_3_R1_H1_R1

/-- Every large even row has a prime-product split. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = m ∧ Nat.Prime (4 * a * b + 1)

/-- Every large odd row has a prime-plus-pronic representation. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ p r : ℕ, r < m ∧ Nat.Prime p ∧ m * (m + 1) + 1 = p + r * (r + 1)

lemma quotient_sq_sub_one (z : ℕ) (hz : 1 < z) :
    (z ^ 2 - 1) / (z - 1) = z + 1 := by
  have hzm1 : z - 1 + 1 = z := Nat.sub_add_cancel (by omega)
  have hprod : (z - 1) * (z + 1) + 1 = z ^ 2 := by nlinarith [hzm1]
  have hnum : z ^ 2 - 1 = (z - 1) * (z + 1) := by omega
  rw [hnum]
  exact Nat.mul_div_cancel_left _ (by omega)

theorem main : H1 → H2 → OMA.R_OeisA219838_conjecture_3_R1.H1 := by
  rintro ⟨Me, hEven⟩ ⟨Mo, hOdd⟩
  let M := max Me (max Mo 1)
  refine ⟨2 * M + 1, ?_⟩
  intro n hn
  rcases Nat.even_or_odd n with ⟨m, hnm⟩ | ⟨m, hnm⟩
  · have hm : M ≤ m := by dsimp [M] at hn ⊢; omega
    have hme : Me ≤ m := le_trans (Nat.le_max_left Me (max Mo 1)) hm
    obtain ⟨a, b, ha, hb, hab, hp⟩ := hEven m hme
    let x := 2 * a
    let y := 2 * b
    have hx : 0 < x := by dsimp [x]; omega
    have hy : 0 < y := by dsimp [y]; omega
    have hsum : x + y = 2 * m := by dsimp [x, y]; nlinarith [hab]
    have hxy : 1 < x * y := by dsimp [x, y]; nlinarith
    have hprime : Nat.Prime (x * y + 1) := by
      have heq : x * y + 1 = 4 * a * b + 1 := by dsimp [x, y]; ring
      rw [heq]
      exact hp
    have hquot : Nat.Prime (((x * y) ^ 2 - 1) / (x * y - 1)) := by
      rw [quotient_sq_sub_one (x * y) hxy]
      exact hprime
    refine ⟨x, y, hx, hy, ?_, hquot⟩
    rw [hnm]
    omega
  · have hm : M ≤ m := by dsimp [M] at hn ⊢; omega
    have hmo : Mo ≤ m := by dsimp [M] at hm ⊢; omega
    have hM : 1 ≤ M := by dsimp [M]; omega
    have hmpos : 0 < m := by omega
    obtain ⟨p, r, hr, hp, hform⟩ := hOdd m hmo
    let x := m - r
    let y := m + 1 + r
    have hx : 0 < x := by dsimp [x]; omega
    have hy : 0 < y := by dsimp [y]; omega
    have hsum : x + y = 2 * m + 1 := by dsimp [x, y]; omega
    have hprodNonneg : 0 ≤ (x - 1) * (y - 1) := Nat.zero_le _
    have hxy : 1 < x * y := by nlinarith [hmpos, hr, hsum, hx, hy, hprodNonneg]
    have hxr : x + r = m := by dsimp [x]; omega
    have hyr : y = m + 1 + r := by dsimp [y]
    have hprod : x * y + 1 = p := by dsimp [x, y]; nlinarith [hform, hxr, hyr]
    have hprime : Nat.Prime (x * y + 1) := by rw [hprod]; exact hp
    have hquot : Nat.Prime (((x * y) ^ 2 - 1) / (x * y - 1)) := by
      rw [quotient_sq_sub_one (x * y) hxy]
      exact hprime
    refine ⟨x, y, hx, hy, ?_, hquot⟩
    rw [hnm]
    exact hsum

end OMA.R_OeisA219838_conjecture_3_R1_H1_R1
