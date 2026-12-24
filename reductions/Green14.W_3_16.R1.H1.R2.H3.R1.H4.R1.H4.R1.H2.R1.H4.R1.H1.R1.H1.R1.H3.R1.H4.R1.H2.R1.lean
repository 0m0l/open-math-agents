import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Refine the fixed cell assignments along a finite branching tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, false), (78, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, false), (84, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, true), (142, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, false), (78, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, false), (93, true), (78, false), (42, false), (60, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, false), (142, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, true), (142, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, false), (84, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, false), (93, false), (123, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, false), (142, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb hbase hc
  have dispatch : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, false), (78, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, false), (84, true)]] : List (List (ℕ × Bool))) ++
      ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, true), (142, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, false), (78, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, false), (93, true), (78, false), (42, false), (60, true)]] : List (List (ℕ × Bool))) ++
      ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, false), (142, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, true), (142, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, true)]] : List (List (ℕ × Bool))) ++
      ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, false), (84, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, false), (93, false), (123, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, false), (142, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hmem hF
    simp only [List.mem_append] at hmem
    rcases hmem with ((hmem | hmem) | hmem) | hmem
    · exact h1 c hr hb hbase ⟨F, hmem, hF⟩
    · exact h2 c hr hb hbase ⟨F, hmem, hF⟩
    · exact h3 c hr hb hbase ⟨F, hmem, hF⟩
    · exact h4 c hr hb hbase ⟨F, hmem, hF⟩
  obtain ⟨F, hF, hcells⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have e120 : c 120 = false := hcells (120, false) (by decide)
    have e122 : c 122 = false := hcells (122, false) (by decide)
    have e114 : c 114 = false := hcells (114, false) (by decide)
    have e124 : c 124 = true := hcells (124, true) (by decide)
    have e108 : c 108 = false := hcells (108, false) (by decide)
    have e129 : c 129 = true := hcells (129, true) (by decide)
    have e102 : c 102 = false := hcells (102, false) (by decide)
    have e90 : c 90 = false := hcells (90, false) (by decide)
    have e84 : c 84 = true := hcells (84, true) (by decide)
    have e132 : c 132 = false := hcells (132, false) (by decide)
    have e144 : c 144 = false := hcells (144, false) (by decide)
    have e150 : c 150 = false := hcells (150, false) (by decide)
    have e156 : c 156 = false := hcells (156, false) (by decide)
    cases e180 : c 180 with
    | true =>
      cases e142 : c 142 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, true), (142, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e180, e142])
      | false =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, true), (142, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e180, e142])
    | false =>
      cases e141 : c 141 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e180, e141])
      | false =>
        cases e105 : c 105 with
        | true =>
          exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e180, e141, e105])
        | false =>
          cases e159 : c 159 with
          | true =>
            exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e180, e141, e105, e159])
          | false =>
            cases e177 : c 177 with
            | true =>
              exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e180, e141, e105, e159, e177])
            | false =>
              cases e78 : c 78 with
              | true =>
                exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, false), (78, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e180, e141, e105, e159, e177, e78])
              | false =>
                exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, false), (78, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e180, e141, e105, e159, e177, e78])
  · have e120 : c 120 = false := hcells (120, false) (by decide)
    have e122 : c 122 = false := hcells (122, false) (by decide)
    have e114 : c 114 = false := hcells (114, false) (by decide)
    have e124 : c 124 = true := hcells (124, true) (by decide)
    have e108 : c 108 = false := hcells (108, false) (by decide)
    have e129 : c 129 = true := hcells (129, true) (by decide)
    have e102 : c 102 = false := hcells (102, false) (by decide)
    have e90 : c 90 = true := hcells (90, true) (by decide)
    have e132 : c 132 = false := hcells (132, false) (by decide)
    have e144 : c 144 = false := hcells (144, false) (by decide)
    have e150 : c 150 = true := hcells (150, true) (by decide)
    cases e112 : c 112 with
    | true =>
      exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e144, e150, e112])
    | false =>
      cases e77 : c 77 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e144, e150, e112, e77])
      | false =>
        cases e105 : c 105 with
        | true =>
          exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e144, e150, e112, e77, e105])
        | false =>
          cases e84 : c 84 with
          | true =>
            exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, false), (84, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e144, e150, e112, e77, e105, e84])
          | false =>
            exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, false), (84, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e144, e150, e112, e77, e105, e84])
  · have e120 : c 120 = false := hcells (120, false) (by decide)
    have e122 : c 122 = false := hcells (122, false) (by decide)
    have e114 : c 114 = false := hcells (114, false) (by decide)
    have e124 : c 124 = true := hcells (124, true) (by decide)
    have e108 : c 108 = false := hcells (108, false) (by decide)
    have e129 : c 129 = true := hcells (129, true) (by decide)
    have e102 : c 102 = false := hcells (102, false) (by decide)
    have e90 : c 90 = true := hcells (90, true) (by decide)
    have e132 : c 132 = true := hcells (132, true) (by decide)
    cases e118 : c 118 with
    | true =>
      exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e118])
    | false =>
      cases e142 : c 142 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, false), (142, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e118, e142])
      | false =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, false), (142, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e118, e142])
  · have e120 : c 120 = false := hcells (120, false) (by decide)
    have e122 : c 122 = false := hcells (122, false) (by decide)
    have e114 : c 114 = false := hcells (114, false) (by decide)
    have e124 : c 124 = true := hcells (124, true) (by decide)
    have e108 : c 108 = false := hcells (108, false) (by decide)
    have e129 : c 129 = true := hcells (129, true) (by decide)
    have e102 : c 102 = false := hcells (102, false) (by decide)
    have e90 : c 90 = false := hcells (90, false) (by decide)
    have e84 : c 84 = false := hcells (84, false) (by decide)
    have e132 : c 132 = true := hcells (132, true) (by decide)
    have e105 : c 105 = false := hcells (105, false) (by decide)
    have e99 : c 99 = false := hcells (99, false) (by decide)
    have e93 : c 93 = false := hcells (93, false) (by decide)
    have e123 : c 123 = true := hcells (123, true) (by decide)
    exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, false), (93, false), (123, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e105, e99, e93, e123])
  · have e120 : c 120 = false := hcells (120, false) (by decide)
    have e122 : c 122 = false := hcells (122, false) (by decide)
    have e114 : c 114 = false := hcells (114, false) (by decide)
    have e124 : c 124 = true := hcells (124, true) (by decide)
    have e108 : c 108 = false := hcells (108, false) (by decide)
    have e129 : c 129 = true := hcells (129, true) (by decide)
    have e102 : c 102 = false := hcells (102, false) (by decide)
    have e90 : c 90 = false := hcells (90, false) (by decide)
    have e84 : c 84 = false := hcells (84, false) (by decide)
    have e132 : c 132 = true := hcells (132, true) (by decide)
    have e105 : c 105 = false := hcells (105, false) (by decide)
    have e99 : c 99 = false := hcells (99, false) (by decide)
    have e93 : c 93 = true := hcells (93, true) (by decide)
    have e78 : c 78 = false := hcells (78, false) (by decide)
    have e42 : c 42 = false := hcells (42, false) (by decide)
    have e60 : c 60 = true := hcells (60, true) (by decide)
    exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, false), (93, true), (78, false), (42, false), (60, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e105, e99, e93, e78, e42, e60])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
