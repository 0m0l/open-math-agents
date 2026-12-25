import OMAStatements.S_mo_169064

open OMA.S_mo_169064

private noncomputable def shiftQ (a b c d t : ℤ) : HamQ :=
  ⟨(a : ℝ) + (t : ℝ) / 2, (b : ℝ) + (t : ℝ) / 2,
   (c : ℝ) + (t : ℝ) / 2, (d : ℝ) + (t : ℝ) / 2⟩

private theorem shift_mem (a b c d t : ℤ) : IsHurwitz (shiftQ a b c d t) := by
  have hm : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hm with h | h
  · have ht' : t = 2 * (t / 2) := by omega
    exact Or.inl ⟨a + t / 2, b + t / 2, c + t / 2, d + t / 2, by
      have hex : (t : ℝ) = 2 * ((t / 2 : ℤ) : ℝ) := by exact_mod_cast ht'
      ext <;> simp [shiftQ, Int.cast_add, hex] <;> ring⟩
  · have ht' : t = 2 * (t / 2) + 1 := by omega
    exact Or.inr ⟨a + t / 2, b + t / 2, c + t / 2, d + t / 2, by
      have hex : (t : ℝ) = 2 * ((t / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast ht'
      ext <;> simp [shiftQ, Int.cast_add, hex] <;> ring⟩

private theorem mem_shift (q : HamQ) (h : IsHurwitz q) :
    ∃ a b c d t : ℤ, q = shiftQ a b c d t := by
  rcases h with ⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, rfl⟩
  · exact ⟨a, b, c, d, 0, by simp [shiftQ]⟩
  · exact ⟨a, b, c, d, 1, by simp [shiftQ]⟩

private theorem shift_mul (a b c d t e f g h u : ℤ) :
    shiftQ a b c d t * shiftQ e f g h u =
      shiftQ
        (a*e - b*f - c*g - d*h - u*(b+c+d) - t*(f+g+h) - t*u)
        (a*f + b*e + c*h - d*g - u*d - t*g)
        (a*g - b*h + c*e + d*f - u*b - t*h)
        (a*h + b*g - c*f + d*e - u*c - t*f)
        ((a+b+c+d)*u + (e+f+g+h)*t + t*u) := by
  ext <;>
    simp [shiftQ, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    push_cast <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem OMA.solution : type_of% @OMA.S_mo_169064.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    let w : HamQ := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
    change w ^ 2 - w + 1 = 0 ∧ w ^ 3 = -1 ∧ w ^ 6 = 1 ∧ hnr w = 1
    have h2 : w ^ 2 = w - 1 := by
      ext <;> norm_num [w, pow_two, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    have h3 : w ^ 3 = -1 := by
      calc
        w ^ 3 = w ^ 2 * w := by rw [pow_succ]
        _ = -1 := by rw [h2, sub_mul, one_mul, ← pow_two, h2]; abel
    refine ⟨?_, h3, ?_, by norm_num [w, hnr]⟩
    · rw [h2]; abel
    · rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, h3]
      norm_num
  · rintro q (⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, rfl⟩)
    · refine ⟨a^2 + b^2 + c^2 + d^2, ?_⟩
      simp [hnr]
    · refine ⟨a^2 + b^2 + c^2 + d^2 + a + b + c + d + 1, ?_⟩
      simp [hnr]
      ring
  · intro p q hp hq
    obtain ⟨a, b, c, d, t, rfl⟩ := mem_shift p hp
    obtain ⟨e, f, g, h, u, rfl⟩ := mem_shift q hq
    rw [shift_mul]
    exact shift_mem _ _ _ _ _
  · decide
  · dsimp only
    constructor
    all_goals
      intro heq
      have hk := congrArg QuaternionAlgebra.imK heq
      norm_num [QuaternionAlgebra.imK_mul] at hk
