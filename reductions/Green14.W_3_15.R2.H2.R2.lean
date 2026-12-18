import OMAReductions.R_Green14_W_3_15_R2

-- Reduction Green14.W_3_15.R2.H2.R2 of step Green14.W_3_15.R2.H2
-- Credit: @DreamingOfClouds

/-!
A second split of Green14.W_3_15.R2.H2 by short-length backbone lemmas.

A lemma about every good colouring of the 216 positions 0..215 (no red 3-term
progression, no blue 15-term progression) transfers to the 218-position board by
translating the window by 0, 1 or 2 positions and by reflecting it. Each cell
lemma therefore makes six central cells blue. Cell 102 gives 102..104 and
113..115. Given that, cell 104 gives 104..106 and 111..113. Given both, cell 107
gives 107..110. Then 102..115 are all blue, so 116 is red because 102..116 is a
15-term progression. The three lemmas are H1, H2 and H3. H4 is the slice whose
first red point of the central interval is 116.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2

/-- Every good colouring of 0..215 has cell 102 blue. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 102 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    False

/-- With 102 and 113 blue, every good colouring of 0..215 has cell 104 blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 102 = false → c 113 = false → c 104 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    False

/-- With 102, 113, 104 and 111 blue, every good colouring of 0..215 has cell 107 blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 102 = false → c 113 = false → c 104 = false → c 111 = false →
    c 107 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    False

/-- The first red point in the central interval 102..116 is 116. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, c 116 = true →
    (∀ j, 102 ≤ j → j < 116 → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

theorem noMono_shift {b : Bool} {k n m o : ℕ} {c : ℕ → Bool}
    (h : (∀ a d : ℕ, 0 < d → a + k * d < n → ¬ ∀ t ≤ k, c (a + t * d) = b)) (hm : o + m ≤ n) : (∀ a d : ℕ, 0 < d → a + k * d < m → ¬ ∀ t ≤ k, (fun x => c (o + x)) (a + t * d) = b) := by
  intro a d hd ha hall
  apply h (o + a) d hd (by omega)
  intro t ht
  have := hall t ht
  simpa [Nat.add_assoc] using this

theorem noMono_refl {b : Bool} {k n m o : ℕ} {c : ℕ → Bool}
    (h : (∀ a d : ℕ, 0 < d → a + k * d < n → ¬ ∀ t ≤ k, c (a + t * d) = b)) (hm : o + m ≤ n) :
    (∀ a d : ℕ, 0 < d → a + k * d < m → ¬ ∀ t ≤ k, (fun x => c (o + (m - 1 - x))) (a + t * d) = b) := by
  intro a d hd ha hall
  apply h (o + (m - 1 - (a + k * d))) d hd (by omega)
  intro s hs
  have h1 := hall (k - s) (by omega)
  have e : (k - s) * d + s * d = k * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hs]
  have e2 : s * d ≤ k * d := Nat.mul_le_mul_right d hs
  have key : o + (m - 1 - (a + k * d)) + s * d = o + (m - 1 - (a + (k - s) * d)) := by
    omega
  rw [key]
  exact h1

/-- A cell lemma on `0..m-1` gives the translated cell and its mirror on `0..n-1`. -/
theorem transfer {k n m x : ℕ}
    (L : ∀ c : ℕ → Bool, (∀ a d : ℕ, 0 < d → a + 2 * d < m → ¬ ∀ t ≤ 2, c (a + t * d) = true) → (∀ a d : ℕ, 0 < d → a + k * d < m → ¬ ∀ t ≤ k, c (a + t * d) = false) → c x = false)
    (c : ℕ → Bool) (hr : (∀ a d : ℕ, 0 < d → a + 2 * d < n → ¬ ∀ t ≤ 2, c (a + t * d) = true)) (hb : (∀ a d : ℕ, 0 < d → a + k * d < n → ¬ ∀ t ≤ k, c (a + t * d) = false)) :
    ∀ o, o + m ≤ n → c (o + x) = false ∧ c (o + (m - 1 - x)) = false := by
  intro o ho
  refine ⟨L (fun y => c (o + y)) (noMono_shift hr ho) (noMono_shift hb ho), ?_⟩
  have := L (fun y => c (o + (m - 1 - y))) (noMono_refl hr ho) (noMono_refl hb ho)
  simpa using this

/-- The mirror image inside `0..215` of a cell lemma. -/
theorem mirror {x : ℕ}
    (L : ∀ c : ℕ → Bool, (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) → (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) → c x = false)
    (c : ℕ → Bool) (hr : (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true)) (hb : (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false)) :
    c (215 - x) = false := by
  have := (transfer L c hr hb 0 (by omega)).2
  simpa using this

theorem L102 (h1 : H1) :
    ∀ c : ℕ → Bool, (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) → (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) → c 102 = false := by
  intro c hr hb
  cases h : c 102 with
  | false => rfl
  | true => exact (h1 c h hr hb).elim

theorem L104 (h1 : H1) (h2 : H2) :
    ∀ c : ℕ → Bool, (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) → (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) → c 104 = false := by
  intro c hr hb
  have a := L102 h1 c hr hb
  have b := mirror (L102 h1) c hr hb
  cases h : c 104 with
  | false => rfl
  | true => exact (h2 c a b h hr hb).elim

theorem L107 (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ c : ℕ → Bool, (∀ a d : ℕ, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true) → (∀ a d : ℕ, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) → c 107 = false := by
  intro c hr hb
  have a := L102 h1 c hr hb
  have b := mirror (L102 h1) c hr hb
  have a' := L104 h1 h2 c hr hb
  have b' := mirror (L104 h1 h2) c hr hb
  cases h : c 107 with
  | false => rfl
  | true => exact (h3 c a b a' b' h hr hb).elim

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2.H2 := by
  intro h1 h2 h3 h4 c windows
  apply Classical.byContradiction
  intro noProgression
  have noRed : (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) := by
    intro a d hd ha hr
    exact noProgression ⟨true, a, d, hd, ha, hr⟩
  have noBlue : (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) := by
    intro a d hd ha hb
    exact noProgression ⟨false, a, d, hd, ha, hb⟩
  have T1 := transfer (L102 h1) c noRed noBlue
  have T2 := transfer (L104 h1 h2) c noRed noBlue
  have T3 := transfer (L107 h1 h2 h3) c noRed noBlue
  have blue : ∀ j, 102 ≤ j → j < 116 → c j = false := by
    intro j hj1 hj2
    have hj : j = 0 + 102 ∨ j = 1 + 102 ∨ j = 2 + 102 ∨
        j = 0 + (216 - 1 - 102) ∨ j = 1 + (216 - 1 - 102) ∨ j = 2 + (216 - 1 - 102) ∨
        j = 1 + 104 ∨ j = 2 + 104 ∨ j = 0 + (216 - 1 - 104) ∨ j = 1 + (216 - 1 - 104) ∨
        j = 0 + 107 ∨ j = 1 + 107 ∨ j = 2 + 107 ∨ j = 2 + (216 - 1 - 107) := by
      omega
    rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact (T1 0 (by omega)).1
    · exact (T1 1 (by omega)).1
    · exact (T1 2 (by omega)).1
    · exact (T1 0 (by omega)).2
    · exact (T1 1 (by omega)).2
    · exact (T1 2 (by omega)).2
    · exact (T2 1 (by omega)).1
    · exact (T2 2 (by omega)).1
    · exact (T2 0 (by omega)).2
    · exact (T2 1 (by omega)).2
    · exact (T3 0 (by omega)).1
    · exact (T3 1 (by omega)).1
    · exact (T3 2 (by omega)).1
    · exact (T3 2 (by omega)).2
  have red116 : c 116 = true := by
    cases h : c 116 with
    | true => rfl
    | false =>
      exact (noBlue 102 1 (by omega) (by omega) (by
        intro t ht
        rw [Nat.mul_one]
        rcases Nat.lt_or_ge t 14 with h' | h'
        · exact blue (102 + t) (by omega) (by omega)
        · have : t = 14 := by omega
          subst this
          exact h)).elim
  exact h4 c red116 blue noRed noBlue windows

end OMA.R_Green14_W_3_15_R2_H2_R2
