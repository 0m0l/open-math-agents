import OMAStatements.S_mo_507117

namespace OMA.R_mo_507117_R1

-- Credit: @bigdegenenergy.

/-- The two translates of the curve with cubic x³ - x have only the root points. -/
def H1 : Prop :=
  ∀ l : ℤ, l = -1 ∨ l = 2 →
    {p : ℤ × ℤ | p.2 ^ 2 = p.1 * (p.1 + 1) * (p.1 + l)} =
      ({(0, 0), (-1, 0), (-l, 0)} : Set (ℤ × ℤ))

/-- The remaining parameters admit a common bound. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ l : ℤ, l ≠ 0 → l ≠ 1 → l ≠ -1 → l ≠ 2 →
    {p : ℤ × ℤ | p.2 ^ 2 = p.1 * (p.1 + 1) * (p.1 + l)}.encard ≤ (C : ℕ∞)

theorem zero_on_symmetric_curve {x y : ℤ}
    (h : y ^ 2 = x * (x ^ 2 - 1)) : y = 0 := by
  rcases (show x ≤ -2 ∨ (-1 ≤ x ∧ x ≤ 1) ∨ 2 ≤ x by omega) with hx | hx | hx
  · have ha : 0 < x ^ 2 - 1 := by nlinarith [sq_nonneg (x + 2)]
    have hn := mul_neg_of_neg_of_pos (show x < 0 by omega) ha
    nlinarith [sq_nonneg y]
  · obtain ⟨hlo, hhi⟩ := hx
    interval_cases x <;> norm_num at h <;> simpa using h
  · have ha : 0 < x ^ 2 - 1 := by nlinarith [sq_nonneg (x - 2)]
    have hc : IsCoprime (x ^ 2 - 1) x := ⟨-1, x, by ring⟩
    obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' hc (by rw [h, mul_comm])
    rw [Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at hd
    have he : d ^ 2 = x ^ 2 - 1 := by rcases hd with hd | hd <;> nlinarith [sq_nonneg d]
    have no_square (z : ℤ) (hz : 0 ≤ z) (he : z ^ 2 = x ^ 2 - 1) : False := by
      by_cases hz' : z < x
      · have hprod := mul_nonneg (show 0 ≤ x - 1 - z by omega) (show 0 ≤ x - 1 + z by omega)
        nlinarith
      · have hprod := mul_nonneg (show 0 ≤ z - x by omega) (show 0 ≤ z + x by omega)
        nlinarith
    exact False.elim (if hn : 0 ≤ d then no_square d hn he
      else no_square (-d) (by omega) (by simpa only [neg_sq] using he))

theorem special_case : H1 := by
  intro l hl
  ext ⟨x, y⟩
  change (y ^ 2 = x * (x + 1) * (x + l)) ↔ (x, y) ∈
    ({(0, 0), (-1, 0), (-l, 0)} : Set (ℤ × ℤ))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hy : y = 0 := by
      rcases hl with rfl | rfl
      · apply zero_on_symmetric_curve (x := x)
        linear_combination h
      · apply zero_on_symmetric_curve (x := x + 1)
        linear_combination h
    subst y
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), eq_comm (a := (0 : ℤ)), mul_eq_zero] at h
    rcases h with (hx | hx) | hx
    · exact Or.inl ⟨hx, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

private theorem encard_triple_le {α : Type*} (a b c : α) :
    ({a, b, c} : Set α).encard ≤ (3 : ℕ∞) := by
  calc
    _ ≤ ({b, c} : Set α).encard + 1 := Set.encard_insert_le _ _
    _ ≤ (({c} : Set α).encard + 1) + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
    _ = 3 := by rw [Set.encard_singleton]; norm_num

theorem main : H1 → H2 → type_of% @OMA.S_mo_507117.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 3 C, ?_⟩
  intro l h0 h1l
  by_cases hs : l = -1 ∨ l = 2
  · rw [h1 l hs]
    exact (encard_triple_le _ _ _).trans (by exact_mod_cast (le_max_left 3 C))
  · exact (hC l h0 h1l (fun h => hs (Or.inl h)) (fun h => hs (Or.inr h))).trans
      (by exact_mod_cast (le_max_right 3 C))

end OMA.R_mo_507117_R1
