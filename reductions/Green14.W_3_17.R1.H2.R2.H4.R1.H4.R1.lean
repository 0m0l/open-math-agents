import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Peels four further levels off the midpoint-139 inward reflection decomposition of
`Green14.W_3_17.R1.H2.R2.H4.R1.H4` on `{0, ..., 278}`. All peeled cases are oriented by `c 128 = true`:
- `H1` excludes red first agreements at `k = 5` and blue first agreements at `k = 6, 7`.
- `H2` excludes red first agreements at `k = 4`.
- `H3` excludes red first agreements at `k = 3`.
- `H4` is the residual core (`k < 3` when red, `k < 6` when blue) with every ancestor invariant.
  It still contains the bulk of the `W(3, 17) ≤ 279` search.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1

/-- Exclude oriented late first agreements: red at `k = 5`, blue at `k = 6` or `k = 7`. -/
def H1 : Prop :=
  ∀ (c : ℕ → Bool) (k : ℕ),
    ((c (128 + k) = true ∧ k = 5) ∨ (c (128 + k) = false ∧ (k = 6 ∨ k = 7))) →
    c (128 + k) = c (150 - k) →
    c 128 = true →
    (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Exclude oriented red first agreement at the inward pair `k = 4` (`(132, 146)`). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = true →
    c (150 - 4) = true →
    c 128 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Exclude oriented red first agreement at the inward pair `k = 3` (`(131, 147)`). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = true →
    c (150 - 3) = true →
    c 128 = true →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Residual early inward-agreement core (`k < 3` when red, `k < 6` when blue). -/
def H4 : Prop :=
  ∀ (c : ℕ → Bool) (i : Fin 5) (k : ℕ),
    ((c (128 + k) = true ∧ k < 3) ∨ (c (128 + k) = false ∧ k < 6)) →
    c (128 + k) = c (150 - k) →
    (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    c 278 = false →
    c (138 - i.val) = c (139 + i.val) →
    (∀ j : ℕ, j < i.val → c (138 - j) ≠ c (139 + j)) →
    (c (138 - i.val) = true → i.val < 2) →
    (c (138 - i.val) = false → i.val = 3 → c 138 ≠ c 136) →
    (c (138 - i.val) = false → i.val = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    (∀ (b : Bool) (o : ℕ), o + 257 ≤ 279 →
      ∃ a d : ℕ, 0 < d ∧ 2 * a + (if b then 2 else 16) * d < 257 ∧
        ∀ t : ℕ, t ≤ (if b then 2 else 16) →
          c (o + (a + t * d)) = b ∨ c (o + (256 - (a + t * d))) = b) →
    (∀ n h o : ℕ, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
      ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
        a + (if b then 2 else 16) * d < n ∧
        ∀ t : ℕ, t ≤ (if b then 2 else 16) →
          c (o + min (a + t * d) (n - 1 - (a + t * d))) = b) →
    False

section Helpers

private lemma reverse_avoid {c : ℕ → Bool}
    (h : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) :
    ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (278 - (a + t * d)) = b := by
  intro b a d hd ha hc
  let L : ℕ := if b then 2 else 16
  change a + L * d < 279 at ha
  change ∀ t : ℕ, t ≤ L → c (278 - (a + t * d)) = b at hc
  let a' : ℕ := 278 - (a + L * d)
  have ha' : a' + (a + L * d) = 278 := by dsimp [a']; omega
  apply h b a' d hd (by change a' + L * d < 279; omega)
  intro t ht
  change t ≤ L at ht
  have hmul : (L - t) * d + t * d = L * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  rw [show a' + t * d = 278 - (a + (L - t) * d) by omega]
  exact hc (L - t) (by omega)

private lemma oriented_exclude {k : ℕ} {col : Bool}
    (hk_pos : 0 < k) (hk_le : k ≤ 7)
    (exclude : ∀ c : ℕ → Bool,
      c (128 + k) = col →
      c (150 - k) = col →
      c 128 = true →
      (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
      (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
      False)
    (c : ℕ → Bool)
    (hl : c (128 + k) = col)
    (hr : c (150 - k) = col)
    (hearlier : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j))
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) :
    False := by
  cases hz : c 128 with
  | true =>
    exact exclude c hl hr hz hearlier havoid
  | false =>
    have hne0 : c 128 ≠ c 150 := hearlier 0 hk_pos
    have h150 : c 150 = true := by
      cases hc150 : c 150 <;> simp_all
    let rc : ℕ → Bool := fun x => c (278 - x)
    have hrc_l : rc (128 + k) = col := by
      dsimp only [rc]
      rwa [show 278 - (128 + k) = 150 - k by omega]
    have hrc_r : rc (150 - k) = col := by
      dsimp only [rc]
      rwa [show 278 - (150 - k) = 128 + k by omega]
    have hrc_128 : rc 128 = true := by
      simpa only [rc] using h150
    have hrc_earlier : ∀ j : ℕ, j < k → rc (128 + j) ≠ rc (150 - j) := by
      intro j hj
      dsimp only [rc]
      rw [show 278 - (128 + j) = 150 - j by omega,
          show 278 - (150 - j) = 128 + j by omega]
      exact (hearlier j hj).symm
    exact exclude rc hrc_l hrc_r hrc_128 hrc_earlier (reverse_avoid havoid)


end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1.H4 := by
  intro h1 h2 h3 h4 c i k hk hsame hearlier hc278 hi1 hi2 hi3 hi4 hi5 havoid hw hf
  have key : ∀ col : Bool, c (128 + k) = col →
      ((col = true ∧ k = 5) ∨ (col = false ∧ (k = 6 ∨ k = 7))) → False := by
    intro col hcol hcase
    exact oriented_exclude (k := k) (col := col) (by omega) (by omega)
      (fun c' hl hr h0 hne hav => h1 c' k
        (by rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩
            · exact Or.inl ⟨hl, h⟩
            · exact Or.inr ⟨hl, h⟩)
        (hl.trans hr.symm) h0 hne hav)
      c hcol (hsame ▸ hcol) hearlier havoid
  rcases hk with ⟨hcol, hk⟩ | ⟨hcol, hk⟩
  · have hr : c (150 - k) = true := hsame ▸ hcol
    by_cases h5 : k = 5
    · exact key true hcol (Or.inl ⟨rfl, h5⟩)
    by_cases h4' : k = 4
    · subst h4'
      exact oriented_exclude (k := 4) (col := true) (by decide) (by decide) h2 c hcol hr hearlier havoid
    by_cases h3' : k = 3
    · subst h3'
      exact oriented_exclude (k := 3) (col := true) (by decide) (by decide) h3 c hcol hr hearlier havoid
    exact h4 c i k (Or.inl ⟨hcol, by omega⟩) hsame hearlier hc278 hi1 hi2 hi3 hi4 hi5 havoid hw hf
  · by_cases h67 : k = 6 ∨ k = 7
    · exact key false hcol (Or.inr ⟨rfl, h67⟩)
    exact h4 c i k (Or.inr ⟨hcol, by omega⟩) hsame hearlier hc278 hi1 hi2 hi3 hi4 hi5 havoid hw hf

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1
