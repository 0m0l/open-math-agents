import OMAStatements.S_mo_369969

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_369969_R1

open OMA.S_mo_369969 (T)

/-- The complete triangular intervals through the reported endpoint `T 6068`. -/
def H1 : Prop :=
  ∀ n : ℕ, 614 ≤ n → n ≤ 6067 →
    ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1)

/-- The open tail, starting with the first interval beyond the reported endpoint. -/
def H2 : Prop :=
  ∀ n : ℕ, 6068 ≤ n →
    ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1)

private theorem triangular_mono : Monotone T := by
  intro a b hab
  unfold T
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.add_le_add_right hab 1))

/-- The threshold forces `n ≥ 614`, so the finite range and the open tail exhaust the cases. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_369969.main := by
  intro h1 h2 n hn
  have hlo : 614 ≤ n := by
    by_contra h
    have hle : n ≤ 613 := by omega
    have ht : T n ≤ T 613 := triangular_mono hle
    have hv : T 613 = 188191 := by norm_num [T]
    omega
  by_cases hb : n ≤ 6067
  · exact h1 n hlo hb
  · exact h2 n (by omega)

end OMA.R_mo_369969_R1
