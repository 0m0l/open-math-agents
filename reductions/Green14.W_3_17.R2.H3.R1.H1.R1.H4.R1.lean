import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Peels the red first agreement `k = 2` (cells `130`, `148`) off `Green14.W_3_17.R2.H3.R1.H1.R1.H4`, using that cell `0` is red.
After the reflection `x ↦ 278 - x` we may assume `c 128 = true`; then cell `0` or cell `278` is red.
- `H1`: cell `0` red and cell `120` blue.
- `H2`: cell `278` red and cell `144` blue.
- `H3`: cells `0`, `120` red, or cells `278`, `144` red.
- `H4`: the residual core (red `k < 2`, blue `k < 5`). It still contains the bulk of the search.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1

/-- Red first agreement at `k = 2` with `0` red and `120` blue. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    c 0 = true → c 120 = false →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 2` with `278` red and `144` blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    c 278 = true → c 144 = false →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 2` with `0`, `120` red or `278`, `144` red. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    ((c 0 = true ∧ c 120 = true) ∨ (c 278 = true ∧ c 144 = true)) →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Residual early inward-agreement core (red `k < 2`, blue `k < 5`) with cell `0` red. -/
def H4 : Prop :=
  ∀ (c : ℕ → Bool) (k : ℕ),
    c 0 = true →
    ((c (128 + k) = true ∧ k < 2) ∨ (c (128 + k) = false ∧ k < 5)) →
    c (128 + k) = c (150 - k) →
    (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    (∀ n h o : ℕ, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
      ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
        a + (if b then 2 else 16) * d < n ∧
        ∀ t : ℕ, t ≤ (if b then 2 else 16) →
          c (o + min (a + t * d) (n - 1 - (a + t * d))) = b) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 c k h0 hk hsame hearlier havoid hfold
  by_cases hs : (c (128 + k) = true ∧ k < 2) ∨ (c (128 + k) = false ∧ k < 5)
  · exact h4 c k h0 hs hsame hearlier havoid hfold
  have hk2 : c (128 + k) = true ∧ k = 2 := by
    rcases hk with ⟨hc, hlt⟩ | hb
    · refine ⟨hc, ?_⟩
      by_contra hne
      exact hs (Or.inl ⟨hc, by omega⟩)
    · exact absurd (Or.inr hb) hs
  obtain ⟨hl, rfl⟩ := hk2
  have hr : c (150 - 2) = true := hsame.symm.trans hl
  cases hz : c 128 with
  | true =>
    cases h120 : c 120 with
    | false => exact h1 c hl hr hz h0 h120 hearlier havoid
    | true => exact h3 c hl hr hz (Or.inl ⟨h0, h120⟩) hearlier havoid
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
    have e4 : c (278 - 278) = true := by rw [show 278 - 278 = 0 by omega]; exact h0
    cases h134 : c (278 - 144) with
    | false => exact h2 (fun x => c (278 - x)) e1 e2 e3 e4 h134 hrne (reverse_avoid havoid)
    | true => exact h3 (fun x => c (278 - x)) e1 e2 e3 (Or.inr ⟨e4, h134⟩) hrne (reverse_avoid havoid)

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1
