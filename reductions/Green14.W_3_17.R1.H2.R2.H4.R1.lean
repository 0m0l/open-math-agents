import OMAReductions.R_Green14_W_3_17_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Midpoint-139 inward reflection decomposition of `Green14.W_3_17.R1.H2.R2.H4` on `{0, ..., 278}`:
- `H1` bounds the first inward reflection agreement among `(128 + k, 150 - k)` to `k < 9`
  and excludes red first agreements at `k ≥ 7` using only red 3-term progression avoidance.
- `H2` excludes blue first agreements at `k = 8` (`(136, 142)`) oriented by `c 128 = true`.
- `H3` excludes red first agreements at `k = 6` (`(134, 144)`) oriented by `c 128 = true`.
- `H4` carries the residual early inward-agreement core (`(c (128 + k) = true ∧ k < 6) ∨
  (c (128 + k) = false ∧ k < 8)`) equipped with all ancestor central, window, and folded
  invariants.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1

/-- In any red-3-AP-free coloring of `{0, ..., 278}`, the first agreement among the inward
reflection pairs `(128 + k, 150 - k)` occurs at `k < 9`, and satisfies `k < 7` when red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 279 →
      ¬ (c a = true ∧ c (a + d) = true ∧ c (a + 2 * d) = true)) →
    ∃ k : ℕ, k < 9 ∧ c (128 + k) = c (150 - k) ∧
      (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) ∧
      (c (128 + k) = true → k < 7)

/-- Exclude oriented blue first agreement at inward reflection pair `k = 8` (`(136, 142)`). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c 136 = false →
    c 142 = false →
    c 128 = true →
    (∀ j : ℕ, j < 8 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Exclude oriented red first agreement at inward reflection pair `k = 6` (`(134, 144)`). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c 134 = true →
    c 144 = true →
    c 128 = true →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Residual early inward-agreement core (`k < 6` when red, `k < 8` when blue) equipped with
all ancestor central, window, and folded progression witnesses. -/
def H4 : Prop :=
  ∀ (c : ℕ → Bool) (i : Fin 5) (k : ℕ),
    ((c (128 + k) = true ∧ k < 6) ∨ (c (128 + k) = false ∧ k < 8)) →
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
    (hk_pos : 0 < k) (hk_le : k ≤ 8)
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2.H4 := by
  classical
  intro h1 h2 h3 h4 c i hc278 hsame_i hearlier_i hred_i hblue3 hblue4 hc_noMono hwindows257 hfolded
  have hc_red279 : ∀ a d : ℕ, 0 < d → a + 2 * d < 279 →
      ¬ (c a = true ∧ c (a + d) = true ∧ c (a + 2 * d) = true) := by
    intro a d hd hb ⟨h0, h1', h2'⟩
    apply hc_noMono true a d hd (by simp; omega)
    intro t ht
    simp only [↓reduceIte] at ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simpa using h0
    · simpa using h1'
    · exact h2'
  obtain ⟨k, hk9, hsame_k, hearlier_k, hred_k⟩ := h1 c hc_red279
  cases hcol : c (128 + k) with
  | false =>
    have hr_false : c (150 - k) = false := hsame_k.symm.trans hcol
    by_cases hk8 : k < 8
    · exact h4 c i k (Or.inr ⟨hcol, hk8⟩) hsame_k hearlier_k
        hc278 hsame_i hearlier_i hred_i hblue3 hblue4 hc_noMono hwindows257 hfolded
    · have hk_eq : k = 8 := by omega
      exact oriented_exclude (k := 8) (col := false) (by decide) (by decide) h2 c
        (by simpa only [hk_eq] using hcol)
        (by simpa only [hk_eq] using hr_false)
        (by simpa only [hk_eq] using hearlier_k)
        hc_noMono
  | true =>
    have hk7 : k < 7 := hred_k hcol
    have hr_true : c (150 - k) = true := hsame_k.symm.trans hcol
    by_cases hk6 : k < 6
    · exact h4 c i k (Or.inl ⟨hcol, hk6⟩) hsame_k hearlier_k
        hc278 hsame_i hearlier_i hred_i hblue3 hblue4 hc_noMono hwindows257 hfolded
    · have hk_eq : k = 6 := by omega
      exact oriented_exclude (k := 6) (col := true) (by decide) (by decide) h3 c
        (by simpa only [hk_eq] using hcol)
        (by simpa only [hk_eq] using hr_true)
        (by simpa only [hk_eq] using hearlier_k)
        hc_noMono

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1
