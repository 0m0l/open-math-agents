import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Refine the fixed cell assignments along a finite branching tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, false), (162, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, true), (142, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, false), (121, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, false), (54, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, true), (142, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, false), (54, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, false), (162, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, false), (82, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, false), (82, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, false), (121, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 c hr hb hbase hc
  have dispatch : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, false), (162, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, true), (142, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, true)]] : List (List (ℕ × Bool))) ++
      ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, false), (121, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, false), (54, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, true)]] : List (List (ℕ × Bool))) ++
      ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, true), (142, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, false), (54, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, true)]] : List (List (ℕ × Bool))) ++
      ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, false), (162, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, false), (82, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, false), (82, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, false), (121, true)]] : List (List (ℕ × Bool))) →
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
  rcases hF with rfl | rfl | rfl | rfl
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
    have e150 : c 150 = false := hcells (150, false) (by decide)
    have e156 : c 156 = false := hcells (156, false) (by decide)
    cases e186 : c 186 with
    | true =>
      cases e142 : c 142 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, true), (142, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e144, e150, e156, e186, e142])
      | false =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, true), (142, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e144, e150, e156, e186, e142])
    | false =>
      cases e162 : c 162 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, false), (162, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e144, e150, e156, e186, e162])
      | false =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, false), (162, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e132, e144, e150, e156, e186, e162])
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
    have e156 : c 156 = true := hcells (156, true) (by decide)
    cases e162 : c 162 with
    | true =>
      exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e162])
    | false =>
      cases e186 : c 186 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e162, e186])
      | false =>
        cases e66 : c 66 with
        | true =>
          exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e162, e186, e66])
        | false =>
          cases e54 : c 54 with
          | true =>
            exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, false), (54, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e162, e186, e66, e54])
          | false =>
            exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, false), (66, false), (54, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e156, e162, e186, e66, e54])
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
    have e150 : c 150 = true := hcells (150, true) (by decide)
    cases e106 : c 106 with
    | true =>
      exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e106])
    | false =>
      cases e82 : c 82 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, false), (82, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e106, e82])
      | false =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, false), (82, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e150, e106, e82])
  · have e120 : c 120 = false := hcells (120, false) (by decide)
    have e122 : c 122 = false := hcells (122, false) (by decide)
    have e114 : c 114 = false := hcells (114, false) (by decide)
    have e124 : c 124 = true := hcells (124, true) (by decide)
    have e108 : c 108 = false := hcells (108, false) (by decide)
    have e129 : c 129 = true := hcells (129, true) (by decide)
    have e102 : c 102 = true := hcells (102, true) (by decide)
    have e141 : c 141 = false := hcells (141, false) (by decide)
    have e155 : c 155 = false := hcells (155, false) (by decide)
    have e169 : c 169 = true := hcells (169, true) (by decide)
    cases e116 : c 116 with
    | true =>
      exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e141, e155, e169, e116])
    | false =>
      cases e121 : c 121 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, false), (121, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e141, e155, e169, e116, e121])
      | false =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, false), (121, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e141, e155, e169, e116, e121])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
