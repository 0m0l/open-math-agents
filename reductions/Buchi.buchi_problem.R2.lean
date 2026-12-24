import FormalConjectures.Wikipedia.Buchi

/-!
# A square-gap reduction of Büchi's problem

Credit: @bigdegenenergy
-/

namespace OMA.R_Buchi_buchi_problem_R2

private lemma square_le {u v : ℤ} (hu : 0 ≤ u) (h : u ≤ v) : u ^ 2 ≤ v ^ 2 := by
  have h1 : 0 ≤ v - u := by omega
  have h2 : 0 ≤ v + u := by omega
  nlinarith only [mul_nonneg h1 h2]

private lemma square_lt {u v : ℤ} (hu : 0 ≤ u) (h : u < v) : u ^ 2 < v ^ 2 := by
  have h1 : 0 < v - u := by omega
  have h2 : 0 < v + u := by omega
  nlinarith only [mul_pos h1 h2]

private lemma nonneg_root {s : ℤ} (hs : IsSquare s) : ∃ y : ℤ, 0 ≤ y ∧ y ^ 2 = s := by
  obtain ⟨r, hr⟩ := hs
  refine ⟨|r|, abs_nonneg _, ?_⟩
  rw [sq_abs, pow_two, hr]

/-- An adjacent pair in the square-gap range forces the offset to vanish. -/
def H1 : Prop :=
  ∀ t a : ℤ, 0 ≤ t → 0 ≤ 4 * a + 3 * t ^ 2 →
    IsSquare (t ^ 2 + a) → IsSquare ((t + 1) ^ 2 + a) → a = 0

/-- The open remainder: exclude long positive blocks with a negative offset
    below the square-gap threshold even at the penultimate argument. -/
def H2 : Prop :=
  ∃ M : ℕ, 2 ≤ M ∧ ∀ x a : ℤ, 1 ≤ x → a < 0 →
    4 * a + 3 * (x + (M : ℤ) - 2) ^ 2 < 0 →
    ¬ (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a))

lemma square_gap : H1 := by
  intro t a ht hgap hs hs'
  obtain ⟨y, hy, hyEq⟩ := nonneg_root hs
  obtain ⟨z, hz, hzEq⟩ := nonneg_root hs'
  have hdiff : z ^ 2 - y ^ 2 = 2 * t + 1 := by nlinarith only [hyEq, hzEq]
  by_contra hne
  rcases lt_or_gt_of_ne hne with ha | ha
  · have hyt : y < t := by
      by_contra! h
      nlinarith only [square_le ht h, hyEq, ha]
    have hty : t ≤ 2 * y := by
      by_contra! h
      have hy2 : 0 ≤ 2 * y := by omega
      nlinarith only [square_lt hy2 h, hyEq, hgap]
    -- The required increment falls strictly between the first two square gaps.
    have hlow : y + 1 < z := by
      by_contra! h
      have hlt : 2 * y + 1 < 2 * t + 1 := by omega
      nlinarith only [square_le hz h, hdiff, hlt]
    have hhigh : z < y + 2 := by
      by_contra! h
      have hy2 : 0 ≤ y + 2 := by omega
      have hlt : 2 * t + 1 < 4 * y + 4 := by omega
      nlinarith only [square_le hy2 h, hdiff, hlt]
    omega
  · have hty : t < y := by
      by_contra! h
      nlinarith only [square_le hy h, hyEq, ha]
    have hyz : y < z := by
      by_contra! h
      have hgt : 0 < 2 * t + 1 := by omega
      nlinarith only [square_le hz h, hdiff, hgt]
    have hy1 : 0 ≤ y + 1 := by omega
    have hyz' : y + 1 ≤ z := by omega
    have hlt : 2 * t + 1 < 2 * y + 1 := by omega
    nlinarith only [square_le hy1 hyz', hdiff, hlt]

theorem main : H1 → H2 → type_of% @Buchi.buchi_problem := by
  intro hgap hrem
  obtain ⟨M, hM, hrem⟩ := hrem
  refine ⟨M, by omega, ?_⟩
  change Buchi.IsBuchi M
  intro x a hblock
  by_contra hne
  rcases lt_or_gt_of_ne hne with ha | ha
  · -- A negative offset is impossible at argument zero.
    have hpositive (u : ℤ) (hu : 1 ≤ u)
        (hb : ∀ n ∈ Finset.range M, IsSquare ((u + (n : ℤ)) ^ 2 + a)) : False := by
      have hpen : ((M - 2 : ℕ) : ℤ) = (M : ℤ) - 2 := Int.ofNat_sub hM
      have hlast : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := Int.ofNat_sub (by omega)
      have hp := hb (M - 2) (Finset.mem_range.mpr (by omega))
      have hl := hb (M - 1) (Finset.mem_range.mpr (by omega))
      rw [hpen] at hp
      rw [hlast] at hl
      let t : ℤ := u + (M : ℤ) - 2
      have hMt : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
      have ht : 0 ≤ t := by dsimp [t]; omega
      have hp' : IsSquare (t ^ 2 + a) := by simpa only [t, add_sub_assoc] using hp
      have hl' : IsSquare ((t + 1) ^ 2 + a) := by
        rw [show t + 1 = u + ((M : ℤ) - 1) by dsimp [t]; omega]
        exact hl
      by_cases hg : 0 ≤ 4 * a + 3 * t ^ 2
      · exact hne (hgap t a ht hg hp' hl')
      · exact hrem u a hu ha (lt_of_not_ge hg) hb
    by_cases hx : 1 ≤ x
    · exact hpositive x hx hblock
    · have hend : x + ((M - 1 : ℕ) : ℤ) < 0 := by
        by_contra! he
        let n : ℕ := (-x).toNat
        have hn : (n : ℤ) = -x := Int.toNat_of_nonneg (by omega)
        have hle : n ≤ M - 1 := by
          exact_mod_cast (show (n : ℤ) ≤ ((M - 1 : ℕ) : ℤ) by omega)
        have hs := hblock n (Finset.mem_range.mpr (by omega))
        have hs' : IsSquare a := by simpa [hn] using hs
        obtain ⟨r, _, hr⟩ := nonneg_root hs'
        nlinarith only [sq_nonneg r, hr, ha]
      -- Reverse the block and negate each argument of the squares.
      apply hpositive (-(x + ((M - 1 : ℕ) : ℤ))) (by omega)
      intro n hn
      have hn' := Finset.mem_range.mp hn
      have hcast : ((M - 1 - n : ℕ) : ℤ) = ((M - 1 : ℕ) : ℤ) - (n : ℤ) :=
        Int.ofNat_sub (by omega)
      have hs := hblock (M - 1 - n) (Finset.mem_range.mpr (by omega))
      rw [hcast] at hs
      rw [show -(x + ((M - 1 : ℕ) : ℤ)) + (n : ℤ) =
        -(x + (((M - 1 : ℕ) : ℤ) - (n : ℤ))) by omega, neg_sq]
      exact hs
  · -- For positive offsets use the first pair, reflecting that pair if necessary.
    have h0 : IsSquare (x ^ 2 + a) := by
      simpa using hblock 0 (Finset.mem_range.mpr (by omega))
    have h1 : IsSquare ((x + 1) ^ 2 + a) := by
      simpa using hblock 1 (Finset.mem_range.mpr (by omega))
    have hg (t : ℤ) : 0 ≤ 4 * a + 3 * t ^ 2 := by
      nlinarith only [ha, sq_nonneg t]
    by_cases hx : 0 ≤ x
    · exact hne (hgap x a hx (hg x) h0 h1)
    · let t : ℤ := -(x + 1)
      have ht : 0 ≤ t := by dsimp [t]; omega
      have hs : IsSquare (t ^ 2 + a) := by simpa only [t, neg_sq] using h1
      have hs' : IsSquare ((t + 1) ^ 2 + a) := by
        rw [show t + 1 = -x by dsimp [t]; omega, neg_sq]
        exact h0
      exact hne (hgap t a ht (hg t) hs hs')

end OMA.R_Buchi_buchi_problem_R2
