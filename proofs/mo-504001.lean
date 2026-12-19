import OMAStatements.S_mo_504001

-- Specializes Ilya Bogdanov's two-progression construction to X = 2.
-- Subtracting the negative odd progression from the even one gives
-- a full interval of d² odd differences, indexed by quotient and remainder.

open Finset
open scoped Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504001.main) := by
  intro h
  obtain ⟨c, f, N, h⟩ := h 2
  obtain ⟨d, q⟩ := exists_nat_gt (max (N : ℝ) (4 / c))
  have e : N < d := by
    exact_mod_cast (le_max_left (N : ℝ) _).trans_lt q
  have z : 0 < d := by omega
  let P (n : ℕ) (b : ℤ) := (range n).image fun i : ℕ => 2 * (i : ℤ) + b
  have p (n b) : (P n b).card = n := by
    rw [card_image_of_injective, card_range]
    intro i j e
    dsimp at e
    omega
  let Q := (range d).image fun j : ℕ => -2 * ((d : ℤ) * j) - 1
  let S := P d 0 ∪ Q
  obtain ⟨A, w, o, y⟩ := h S (e.le.trans (by
    rw [← p d 0]
    exact card_le_card subset_union_left))
  have D : d * d ≤ (S - S).card := by
    rw [← p (d * d) 1]
    apply card_le_card
    intro _ v
    obtain ⟨t, h, rfl⟩ := mem_image.mp v
    have j := (Nat.div_lt_iff_lt_mul z).2 (mem_range.mp h)
    refine mem_sub.mpr
      ⟨_, mem_union_left _ (mem_image.mpr ⟨t % d, mem_range.mpr (Nat.mod_lt _ z), rfl⟩),
        _, mem_union_right _ (mem_image.mpr ⟨t / d, mem_range.mpr j, rfl⟩), ?_⟩
    have := Int.mul_ediv_add_emod (t : ℤ) d
    dsimp
    omega
  let I := Ico (-(d : ℤ)) d
  let T := (I.image fun z => 2 * z) ∪ (I.image fun z => 2 * (d : ℤ) * z)
  have s : A ⊆ T := by
    intro x u
    have k := o x u 2 Nat.prime_two le_rfl
    obtain ⟨a, g, b, e, rfl⟩ := mem_sub.mp (w u)
    rcases mem_union.mp g with ha | ha <;> rcases mem_union.mp e with hb | hb <;>
      obtain ⟨i, h, rfl⟩ := mem_image.mp ha <;> obtain ⟨j, c, rfl⟩ := mem_image.mp hb
    all_goals simp only [mem_range] at h c
    · exact mem_union_left _ (mem_image.mpr ⟨(i : ℤ) - j, mem_Ico.mpr (by omega), by ring⟩)
    · omega
    · omega
    · exact mem_union_right _ (mem_image.mpr ⟨(j : ℤ) - i, mem_Ico.mpr (by omega), by ring⟩)
  have b : A.card ≤ 4 * d := by
    have t := (card_le_card s).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
    simp [I] at t
    omega
  have a : (A.card : ℝ) ≤ 4 * d := by exact_mod_cast b
  have w : (d : ℝ) * d ≤ (S - S).card := by exact_mod_cast D
  have g := mul_lt_mul_of_pos_right ((div_lt_iff₀ f).mp ((le_max_right (N : ℝ) _).trans_lt q))
    (show (0 : ℝ) < d by exact_mod_cast z)
  nlinarith [mul_le_mul_of_nonneg_left w f.le]
