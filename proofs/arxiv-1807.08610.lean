import OMAStatements.S_arxiv_1807_08610

open OMA.S_arxiv_1807_08610 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  have hneg : ∀ n a b, a < 0 → b < 0 → walks S n a b = 0 := by
    intro n a b ha hb
    cases n with
    | zero => simp only [walks]; rw [if_neg (by omega)]
    | succ n => simp only [walks]; rw [if_pos ⟨ha, hb⟩]
  have hsym : ∀ n a b, walks S n a b = walks S n b a := by
    intro n
    induction n with
    | zero => intro a b; simp only [walks, and_comm]
    | succ n ih =>
      intro a b
      simp only [walks]
      rw [ih (a - 1) (b - 1), ih (a + 1) (b + 1), ih (a - 1) b, ih a (b - 1), ih (a + 1) b,
        ih a (b + 1)]
      by_cases h : a < 0 ∧ b < 0
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
        ring
  constructor
  · simp only [lower, diag, walks]
    split_ifs <;> omega
  · intro n
    dsimp only
    have hx : x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ 1 ≤ x := by omega
    have hy2 : y ≤ -2 ∨ y = -1 ∨ 0 ≤ y := by omega
    have hrel : y < x - 1 ∨ y = x - 1 ∨ x = y ∨ x < y := by omega
    have s1 : ∀ a, walks S n (a - 1) a = walks S n a (a - 1) := fun a => hsym n _ _
    have s2 : ∀ a, walks S n a (a + 1) = walks S n (a + 1) a := fun a => hsym n _ _
    have s3 : walks S n (-1) 0 = walks S n 0 (-1) := hsym n _ _
    have s4 : walks S n 0 1 = walks S n 1 0 := hsym n _ _
    rcases hrel with hy | rfl | rfl | hy <;> rcases hx with hx | rfl | rfl | hx <;>
      rcases hy2 with h2 | h2 | h2 <;>
      simp (disch := omega) only [lower, diag, axis, origin, walks, if_pos, if_neg,
          hneg, and_true, true_and, s1, s2, s3, s4] <;>
      first | (exfalso; omega) | ring | (ring_nf; done)
