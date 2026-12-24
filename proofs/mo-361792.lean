import OMAStatements.S_mo_361792

-- Credit: @mjkang-estrella

namespace OMA.S_mo_361792.Pf

open OMA.S_mo_361792


theorem ρ_s0 (x : ℝ) : ρ ((cs.simple 0)) x = 2 - x := by
  rw [show ρ (cs.simple 0) = gens 0 from CoxeterSystem.lift_apply_simple _ _ _]
  simp [gens, pointReflection]

theorem ρ_s1 (x : ℝ) : ρ ((cs.simple 1)) x = -x := by
  rw [show ρ (cs.simple 1) = gens 1 from CoxeterSystem.lift_apply_simple _ _ _]
  simp [gens, pointReflection]

/-- canonical element with alcove index `m` -/
def g (m : ℤ) : W :=
  if 0 < m then (cs.simple 0) * g (1 - m) else if m < 0 then (cs.simple 1) * g (-1 - m) else 1
termination_by m.natAbs
decreasing_by all_goals omega

theorem g_pos {m : ℤ} (h : 0 < m) : g m = (cs.simple 0) * g (1 - m) := by
  rw [g]; simp [h]

theorem g_neg {m : ℤ} (h : m < 0) : g m = (cs.simple 1) * g (-1 - m) := by
  rw [g]; simp [h, not_lt.mpr h.le]

theorem g_zero : g 0 = 1 := by
  rw [g]; simp

theorem g_s0 (m : ℤ) : (cs.simple 0) * g m = g (1 - m) := by
  rcases lt_or_ge 0 m with h | h
  · rw [g_pos h, cs.simple_mul_simple_cancel_left]
  · rw [g_pos (by omega : (0:ℤ) < 1 - m)]
    congr 2; ring

theorem g_s1 (m : ℤ) : (cs.simple 1) * g m = g (-1 - m) := by
  rcases lt_or_ge m 0 with h | h
  · rw [g_neg h, cs.simple_mul_simple_cancel_left]
  · rw [g_neg (by omega : (-1 - m : ℤ) < 0)]
    congr 2; ring

theorem exists_g (w : W) : ∃ m, w = g m := by
  induction w using cs.simple_induction_left with
  | one => exact ⟨0, g_zero.symm⟩
  | mul_simple_left w i ih =>
    obtain ⟨m, rfl⟩ := ih
    fin_cases i
    · exact ⟨1 - m, g_s0 m⟩
    · exact ⟨-1 - m, g_s1 m⟩

theorem ρ_g (m : ℤ) (x : ℝ) :
    ρ (g m) x = if m % 2 = 0 then x + m else -x + (m + 1) := by
  rcases lt_trichotomy m 0 with h | h | h
  · rw [g_neg h, map_mul, Equiv.Perm.mul_apply, ρ_s1, ρ_g (-1 - m) x]
    have : (-1 - m) % 2 = 0 ↔ ¬ m % 2 = 0 := by omega
    by_cases hm : m % 2 = 0
    · rw [if_neg (by tauto), if_pos hm]; push_cast; ring
    · rw [if_pos (by tauto), if_neg hm]; push_cast; ring
  · subst h; simp [g_zero]
  · rw [g_pos h, map_mul, Equiv.Perm.mul_apply, ρ_s0, ρ_g (1 - m) x]
    have : (1 - m) % 2 = 0 ↔ ¬ m % 2 = 0 := by omega
    by_cases hm : m % 2 = 0
    · rw [if_neg (by tauto), if_pos hm]; push_cast; ring
    · rw [if_pos (by tauto), if_neg hm]; push_cast; ring
termination_by m.natAbs
decreasing_by all_goals omega

theorem floor_g (m : ℤ) : ⌊ρ (g m) (1 / 2)⌋ = m := by
  rw [ρ_g, Int.floor_eq_iff]
  split_ifs <;> constructor <;> linarith

theorem length_g_le (m : ℤ) : cs.length (g m) ≤ m.natAbs := by
  rcases lt_trichotomy m 0 with h | h | h
  · rw [g_neg h]
    have := cs.length_mul_le ((cs.simple 1)) (g (-1 - m))
    have := length_g_le (-1 - m)
    rw [cs.length_simple] at *
    omega
  · subst h; simp [g_zero]
  · rw [g_pos h]
    have := cs.length_mul_le ((cs.simple 0)) (g (1 - m))
    have := length_g_le (1 - m)
    rw [cs.length_simple] at *
    omega
termination_by m.natAbs
decreasing_by all_goals omega

theorem le_length_g : ∀ n : ℕ, ∀ m : ℤ, cs.length (g m) = n → m.natAbs ≤ n := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have h1 : g m = 1 := cs.length_eq_zero_iff.mp hm
    have := floor_g m
    rw [h1, map_one, Equiv.Perm.one_apply] at this
    have h0 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    omega
  | succ n ih =>
    intro m hm
    have hne : g m ≠ 1 := by
      intro h; rw [h, cs.length_one] at hm; omega
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
    have hd : cs.length ((cs.simple i) * g m) < cs.length (g m) := hi
    have hle := cs.length_mul_le ((cs.simple i)) ((cs.simple i) * g m)
    rw [cs.simple_mul_simple_cancel_left, cs.length_simple] at hle
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue] at hd hle
      rw [g_s0] at hd hle
      have := ih (1 - m) (by omega)
      omega
    · simp only [Fin.mk_one, Fin.isValue] at hd hle
      rw [g_s1] at hd hle
      have := ih (-1 - m) (by omega)
      omega

theorem length_g (m : ℤ) : cs.length (g m) = m.natAbs :=
  le_antisymm (length_g_le m) (le_length_g _ m rfl)

theorem image_iff (m : ℤ) : ρ (g m) '' Set.Ioo 0 1 ⊆ Set.Ioi 0 ↔ 0 ≤ m := by
  constructor
  · intro h
    by_contra hm
    push Not at hm
    have h2 := h ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    simp only [Set.mem_Ioi] at h2
    rw [ρ_g] at h2
    have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    split_ifs at h2 <;> linarith
  · intro hm
    rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    simp only [Set.mem_Ioi]
    rw [ρ_g]
    have : (0 : ℝ) ≤ m := by exact_mod_cast hm
    split_ifs <;> linarith

end OMA.S_mo_361792.Pf

open OMA.S_mo_361792 OMA.S_mo_361792.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_361792.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    obtain ⟨m, rfl⟩ := exists_g w
    rw [length_g, floor_g]
  · intro w
    obtain ⟨m, rfl⟩ := exists_g w
    rw [image_iff, g_s1, length_g, length_g]
    omega
  · intro n
    refine ⟨g n, ⟨?_, ?_⟩, ?_⟩
    · rw [length_g]; simp
    · rw [g_s1, length_g, length_g]; omega
    · rintro w ⟨h1, h2⟩
      obtain ⟨m, rfl⟩ := exists_g w
      rw [g_s1, length_g, length_g] at h2
      rw [length_g] at h1
      have : m = n := by omega
      rw [this]
