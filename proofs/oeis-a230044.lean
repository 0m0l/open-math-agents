import OMAStatements.S_oeis_a230044

open OMA.S_oeis_a230044

-- The Pell step (s, m) -> (2m+3s+1, 3m+4s+1) preserves T m - s^2; iterating it k+1 times makes
-- s large enough that s is the floor square root of T m, so k is a value of A064784.
theorem OMA.solution : type_of% @OMA.S_oeis_a230044.main := by
  ext k
  exact ⟨fun ⟨s, m, e⟩ =>
    let ⟨s, m, e, _⟩ : ∃ s m, s ^ 2 + k = T m ∧ k + 1 ≤ s ∧ k + 1 ≤ m := (k + 1).rec
      ⟨s, m, by omega, by simp⟩
      fun _ ⟨s, m, e, _⟩ => ⟨2*m+3*s+1, 3*m+4*s+1, by grind [T], by omega⟩
    ⟨m, by omega, by rw [A064784, ← e, Nat.sqrt_add_eq' s (by omega)]; omega⟩,
   fun ⟨m, _, e⟩ => e ▸ ⟨_, m, Nat.sub_add_cancel (Nat.sqrt_le' _)⟩⟩
