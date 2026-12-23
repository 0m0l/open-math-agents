import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Peels the red first agreement `k = 2` (cells `130`, `148`) off `Green14.W_3_17.R1.H2.R1.H1.R1.H4`, using the end cells: the
last red cell `e` is in `[274, 277]`. The reflection `x ↦ 278 - x` gives `c 128 = true`, and then the
end condition holds on the right or on the left of the board.
- `H1`: the last red cell is `e ∈ [274, 277]`.
- `H2`: the first red cell is `f ∈ [1, 4]`.
- `H3`: the residual core (red `k < 2`, blue `k < 5`). It still contains the bulk of the search.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1

/-- Red first agreement at `k = 2` with last red cell `e ∈ [274, 277]`. -/
def H1 : Prop :=
  ∀ (c : ℕ → Bool) (e : ℕ),
    274 ≤ e → e ≤ 277 → c e = true →
    (∀ j : ℕ, e < j → j < 279 → c j = false) →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 2` with first red cell `f ∈ [1, 4]`. -/
def H2 : Prop :=
  ∀ (c : ℕ → Bool) (f : ℕ),
    1 ≤ f → f ≤ 4 → c f = true →
    (∀ j : ℕ, j < f → c j = false) →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Residual early inward-agreement core (red `k < 2`, blue `k < 5`) with cell `278` blue and last
red cell `e ∈ [274, 277]`. -/
def H3 : Prop :=
  ∀ (c : ℕ → Bool) (k e : ℕ),
    274 ≤ e → e ≤ 277 → c e = true →
    (∀ j : ℕ, e < j → j < 279 → c j = false) →
    ((c (128 + k) = true ∧ k < 2) ∨ (c (128 + k) = false ∧ k < 5)) →
    c (128 + k) = c (150 - k) →
    (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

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

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 c k e he1 he2 hce hcend hk hsame hearlier havoid
  by_cases hs : (c (128 + k) = true ∧ k < 2) ∨ (c (128 + k) = false ∧ k < 5)
  · exact h3 c k e he1 he2 hce hcend hs hsame hearlier havoid
  have hk2 : c (128 + k) = true ∧ k = 2 := by
    rcases hk with ⟨hc, hlt⟩ | hb
    · refine ⟨hc, ?_⟩
      by_contra hne
      exact hs (Or.inl ⟨hc, by omega⟩)
    · exact absurd (Or.inr hb) hs
  obtain ⟨hl, rfl⟩ := hk2
  have hr : c (150 - 2) = true := hsame.symm.trans hl
  cases hz : c 128 with
  | true => exact h1 c e he1 he2 hce hcend hl hr hz hearlier havoid
  | false =>
    have h150 : c 150 = true := by
      have hne := hearlier 0 (by decide)
      simp only [Nat.add_zero, Nat.sub_zero, hz] at hne
      cases h : c 150 <;> simp_all
    have hrne : ∀ j : ℕ, j < 2 → c (278 - (128 + j)) ≠ c (278 - (150 - j)) := by
      intro j hj
      rw [show 278 - (128 + j) = 150 - j by omega, show 278 - (150 - j) = 128 + j by omega]
      exact (hearlier j hj).symm
    have e1 : c (278 - (128 + 2)) = true := by rw [show 278 - (128 + 2) = 150 - 2 by omega]; exact hr
    have e2 : c (278 - (150 - 2)) = true := by rw [show 278 - (150 - 2) = 128 + 2 by omega]; exact hl
    have e3 : c (278 - 128) = true := by rw [show 278 - 128 = 150 by omega]; exact h150
    have e4 : c (278 - (278 - e)) = true := by rw [show 278 - (278 - e) = e by omega]; exact hce
    exact h2 (fun x => c (278 - x)) (278 - e) (by omega) (by omega) e4
      (fun j hj => hcend (278 - j) (by omega) (by omega)) e1 e2 e3 hrne (reverse_avoid havoid)

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1
