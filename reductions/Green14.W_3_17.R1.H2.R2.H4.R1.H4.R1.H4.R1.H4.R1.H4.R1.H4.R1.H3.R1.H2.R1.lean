import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Red inward agreements split into nine explicit prescribed colourings, grouped by search size. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1

/-- Prescribed cells: k = 0, i = 1, 137 red; k = 1, 128 red, i = 1, 137 blue; k = 1, 128 red, i = 1, 137 red; k = 1, 128 blue, i = 1, 137 blue; k = 1, 128 blue, i = 1, 137 red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, true), (138, true), (139, false), (140, true), (150, true), (278, false)],
      [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false)],
      [(126, false), (128, true), (129, true), (137, true), (138, true), (139, false), (140, true), (149, true), (150, false), (278, false)],
      [(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false)],
      [(126, false), (128, false), (129, true), (137, true), (138, true), (139, false), (140, true), (149, true), (150, true), (278, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Prescribed cells: k = 1, 128 blue, i = 0. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Prescribed cells: k = 0, i = 1, 137 blue; k = 1, 128 red, i = 0. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false)],
      [(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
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

/-- Prescribed cells: k = 0, i = 0. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (138, false), (139, false), (150, true), (278, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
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

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 c i k hk hi hin hc w278 w139 h126 ha hw hf
  obtain ⟨hl, hr, hn⟩ := hin
  obtain ⟨hs, hd⟩ := hc
  obtain ⟨i, hi5⟩ := i
  dsimp only at hi hs hd h126
  have hk2 : k = 0 ∨ k = 1 := by omega
  have hi2 : i = 0 ∨ i = 1 := by omega
  rcases hi2 with rfl | rfl
  · have w138 : c 138 = false := (show c 138 = c 139 from hs).trans w139
    rcases hk2 with rfl | rfl
    · have w128 : c 128 = true := hl
      have w150 : c 150 = true := hr
      exact h4 c ⟨[(128, true), (138, false), (139, false), (150, true), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w138, w139, w150, w278, and_self]⟩ ha hw hf
    · have w129 : c 129 = true := hl
      have w149 : c 149 = true := hr
      have hne : c 128 ≠ c 150 := hn 0 (by decide)
      cases w128 : c 128 with
      | true =>
        have w150 : c 150 = false := by
          cases h : c 150 with
          | false => rfl
          | true => exact absurd (w128.trans h.symm) hne
        exact h3 c ⟨[(128, true), (129, true), (138, false), (139, false), (149, true), (150, false), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, and_self]⟩ ha hw hf
      | false =>
        have w150 : c 150 = true := by
          cases h : c 150 with
          | true => rfl
          | false => exact absurd (w128.trans h.symm) hne
        exact h2 c ⟨[(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w138, w139, w149, w150, w278, and_self]⟩ ha
  · have w138 : c 138 = true := by
      cases h : c 138 with
      | true => rfl
      | false => exact absurd ((show c 138 = false from h).trans w139.symm) (hd 0 (by decide))
    have hs' : c 137 = c 140 := hs
    rcases hk2 with rfl | rfl
    · have w128 : c 128 = true := hl
      have w150 : c 150 = true := hr
      have w126 : c 126 = false := by
        cases h : c 126 with
        | false => rfl
        | true => exact absurd (h126 rfl h).1 (by decide)
      cases w137 : c 137 with
      | true =>
        have w140 : c 140 = true := hs'.symm.trans w137
        exact h1 c ⟨[(126, false), (128, true), (137, true), (138, true), (139, false), (140, true), (150, true), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, and_self]⟩ ha
      | false =>
        have w140 : c 140 = false := hs'.symm.trans w137
        exact h3 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, and_self]⟩ ha hw hf
    · have w129 : c 129 = true := hl
      have w149 : c 149 = true := hr
      have hne : c 128 ≠ c 150 := hn 0 (by decide)
      cases w128 : c 128 with
      | true =>
        have w150 : c 150 = false := by
          cases h : c 150 with
          | false => rfl
          | true => exact absurd (w128.trans h.symm) hne
        cases w137 : c 137 with
        | true =>
          have w140 : c 140 = true := hs'.symm.trans w137
          have w126 : c 126 = false := by
            cases h : c 126 with
            | false => rfl
            | true => exact Bool.noConfusion (w137.symm.trans (h126 rfl h).2.2)
          exact h1 c ⟨[(126, false), (128, true), (129, true), (137, true), (138, true), (139, false), (140, true), (149, true), (150, false), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, and_self]⟩ ha
        | false =>
          have w140 : c 140 = false := hs'.symm.trans w137
          exact h1 c ⟨[(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w137, w138, w139, w140, w149, w150, w278, and_self]⟩ ha
      | false =>
        have w150 : c 150 = true := by
          cases h : c 150 with
          | true => rfl
          | false => exact absurd (w128.trans h.symm) hne
        have w126 : c 126 = false := by
          cases h : c 126 with
          | false => rfl
          | true => exact Bool.noConfusion (w128.symm.trans (h126 rfl h).2.1)
        cases w137 : c 137 with
        | true =>
          have w140 : c 140 = true := hs'.symm.trans w137
          exact h1 c ⟨[(126, false), (128, false), (129, true), (137, true), (138, true), (139, false), (140, true), (149, true), (150, true), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, and_self]⟩ ha
        | false =>
          have w140 : c 140 = false := hs'.symm.trans w137
          exact h1 c ⟨[(126, false), (128, false), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, true), (278, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w129, w137, w138, w139, w140, w149, w150, w278, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
