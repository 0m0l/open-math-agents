import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H3` into 3 groups of cubes of one complete refutation tree
(442774 leaves for the whole red `k = 2` slice). A cube is a list of prescribed cells.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H3_R1

/-- Red first agreement at `k = 2` on the cubes listed below (3 prescribed partial colourings). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(129,false),(120,false),(144,false),(135,false),(141,false),(123,true),(156,true),(145,false),(134,false)],
      [(129,false),(120,false),(144,false),(135,false),(141,false),(123,true),(156,false)],
      [(129,false),(120,false),(144,false),(135,false),(141,false),(123,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 2` on the cubes listed below (3 prescribed partial colourings). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(129,false),(120,false),(144,true),(162,true),(105,true)],
      [(129,false),(120,false),(144,false),(135,true)],
      [(129,false),(120,false),(144,false),(135,false),(141,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red first agreement at `k = 2` on the cubes listed below (6 prescribed partial colourings). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(129,true)],
      [(129,false),(120,true)],
      [(129,false),(120,false),(144,true),(162,true),(105,false)],
      [(129,false),(120,false),(144,true),(162,false)],
      [(129,false),(120,false),(144,false),(135,false),(141,false),(123,true),(156,true),(145,true)],
      [(129,false),(120,false),(144,false),(135,false),(141,false),(123,true),(156,true),(145,false),(134,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 c hl hr h0 hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, false), (120, false), (144, false), (135, false), (141, false), (123, true), (156, true), (145, false), (134, false)], [(129, false), (120, false), (144, false), (135, false), (141, false), (123, true), (156, false)], [(129, false), (120, false), (144, false), (135, false), (141, false), (123, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (120, false), (144, true), (162, true), (105, true)], [(129, false), (120, false), (144, false), (135, true)], [(129, false), (120, false), (144, false), (135, false), (141, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, true)], [(129, false), (120, true)], [(129, false), (120, false), (144, true), (162, true), (105, false)], [(129, false), (120, false), (144, true), (162, false)], [(129, false), (120, false), (144, false), (135, false), (141, false), (123, true), (156, true), (145, true)], [(129, false), (120, false), (144, false), (135, false), (141, false), (123, true), (156, true), (145, false), (134, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with (hF | hF) | hF
    · exact h1 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF, hq⟩ hne hav
  cases e129 : c 129 with
  | true =>
    exact go [(129, true)] (by decide) (by simp [e129])
  | false =>
    cases e120 : c 120 with
    | true =>
      exact go [(129, false), (120, true)] (by decide) (by simp [e129, e120])
    | false =>
      cases e144 : c 144 with
      | true =>
        cases e162 : c 162 with
        | true =>
          cases e105 : c 105 with
          | true =>
            exact go [(129, false), (120, false), (144, true), (162, true), (105, true)] (by decide) (by simp [e129, e120, e144, e162, e105])
          | false =>
            exact go [(129, false), (120, false), (144, true), (162, true), (105, false)] (by decide) (by simp [e129, e120, e144, e162, e105])
        | false =>
          exact go [(129, false), (120, false), (144, true), (162, false)] (by decide) (by simp [e129, e120, e144, e162])
      | false =>
        cases e135 : c 135 with
        | true =>
          exact go [(129, false), (120, false), (144, false), (135, true)] (by decide) (by simp [e129, e120, e144, e135])
        | false =>
          cases e141 : c 141 with
          | true =>
            exact go [(129, false), (120, false), (144, false), (135, false), (141, true)] (by decide) (by simp [e129, e120, e144, e135, e141])
          | false =>
            cases e123 : c 123 with
            | true =>
              cases e156 : c 156 with
              | true =>
                cases e145 : c 145 with
                | true =>
                  exact go [(129, false), (120, false), (144, false), (135, false), (141, false), (123, true), (156, true), (145, true)] (by decide) (by simp [e129, e120, e144, e135, e141, e123, e156, e145])
                | false =>
                  cases e134 : c 134 with
                  | true =>
                    exact go [(129, false), (120, false), (144, false), (135, false), (141, false), (123, true), (156, true), (145, false), (134, true)] (by decide) (by simp [e129, e120, e144, e135, e141, e123, e156, e145, e134])
                  | false =>
                    exact go [(129, false), (120, false), (144, false), (135, false), (141, false), (123, true), (156, true), (145, false), (134, false)] (by decide) (by simp [e129, e120, e144, e135, e141, e123, e156, e145, e134])
              | false =>
                exact go [(129, false), (120, false), (144, false), (135, false), (141, false), (123, true), (156, false)] (by decide) (by simp [e129, e120, e144, e135, e141, e123, e156])
            | false =>
              exact go [(129, false), (120, false), (144, false), (135, false), (141, false), (123, false)] (by decide) (by simp [e129, e120, e144, e135, e141, e123])

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H3_R1
