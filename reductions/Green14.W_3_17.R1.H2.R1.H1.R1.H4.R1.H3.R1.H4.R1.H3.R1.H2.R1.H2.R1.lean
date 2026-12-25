import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split by the position of the innermost unequal reflection pair `(139 - q, 139 + q)` around the centre 139.
The pairs inside it are equal, so they fold. A reflection makes `139 - q` red and keeps `128` and `150` red. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1

private lemma mirror_avoid {c : ℕ → Bool}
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

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `12 ≤ q ≤ 116`. -/
def H1 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 12 ≤ q → q ≤ 116 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `7 ≤ q ≤ 10`. -/
def H2 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 7 ≤ q → q ≤ 10 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `4 ≤ q ≤ 6`. -/
def H3 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 4 ≤ q → q ≤ 6 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `1 ≤ q ≤ 3`. -/
def H4 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 1 ≤ q → q ≤ 3 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro k1 k2 k3 k4 c e _ _ h1 h2 hm _ hav
  have key : ∀ (c : ℕ → Bool) (q : ℕ), 1 ≤ q → q ≤ 116 →
      c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
      (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
      (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) → False := by
    intro c q h5 h6 h1 h2 h3 h4 hs hav
    have hne : q ≠ 11 := by
      rintro rfl
      exact Bool.noConfusion (h2.symm.trans h4)
    have hr : (12 ≤ q ∧ q ≤ 116) ∨ (7 ≤ q ∧ q ≤ 10) ∨ (4 ≤ q ∧ q ≤ 6) ∨ (1 ≤ q ∧ q ≤ 3) := by omega
    rcases hr with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact k1 c q ha hb h1 h2 h3 h4 hs hav
    · exact k2 c q ha hb h1 h2 h3 h4 hs hav
    · exact k3 c q ha hb h1 h2 h3 h4 hs hav
    · exact k4 c q ha hb h1 h2 h3 h4 hs hav
  have hex : ∃ q : ℕ, c (139 - q) ≠ c (139 + q) ∧ q ≤ 116 := by
    obtain ⟨i, hi1, hi2, hne⟩ := hm 12 (by omega) (Or.inl h1)
    by_cases hi : i ≤ 127
    · refine ⟨127 - i, ?_, by omega⟩
      rw [show 139 - (127 - i) = 12 + i by omega, show 139 + (127 - i) = 12 + (254 - i) by omega]
      exact hne.symm
    · refine ⟨i - 127, ?_, by omega⟩
      rw [show 139 - (i - 127) = 12 + (254 - i) by omega, show 139 + (i - 127) = 12 + i by omega]
      exact hne
  classical
  obtain ⟨hq, hq2⟩ := Nat.find_spec hex
  have hmin := fun m (h : m < Nat.find hex) => Nat.find_min hex h
  generalize Nat.find hex = q at hq hq2 hmin
  have hs : ∀ i : ℕ, i < q → c (139 - i) = c (139 + i) := by
    intro i hi
    by_contra h
    exact hmin i hi ⟨h, by omega⟩
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      exact absurd rfl hq
    · exact h
  cases hl : c (139 - q) with
  | true =>
    have hr : c (139 + q) = false := by
      cases h : c (139 + q) with
      | false => rfl
      | true => exact absurd (hl.trans h.symm) hq
    exact key c q hq1 hq2 h1 h2 hl hr hs hav
  | false =>
    have hr : c (139 + q) = true := by
      cases h : c (139 + q) with
      | true => rfl
      | false => exact absurd (hl.trans h.symm) hq
    have h1r : c (278 - 150) = true := h1
    have h2r : c (278 - 128) = true := h2
    refine key (fun x => c (278 - x)) q hq1 hq2 h2r h1r ?_ ?_ ?_ (mirror_avoid hav)
    · change c (278 - (139 - q)) = true
      rwa [show 278 - (139 - q) = 139 + q by omega]
    · change c (278 - (139 + q)) = false
      rwa [show 278 - (139 + q) = 139 - q by omega]
    · intro i hi
      change c (278 - (139 - i)) = c (278 - (139 + i))
      rw [show 278 - (139 - i) = 139 + i by omega, show 278 - (139 + i) = 139 - i by omega]
      exact (hs i hi).symm

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
