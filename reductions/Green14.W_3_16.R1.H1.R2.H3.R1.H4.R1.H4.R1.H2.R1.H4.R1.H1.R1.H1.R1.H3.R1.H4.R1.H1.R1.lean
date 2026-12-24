import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Refine the fixed cell assignments along a finite branching tree. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, false), (69, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, false), (69, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, true), (99, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, true), (99, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, false), (131, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, false), (131, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c hr hb hbase hc
  have dispatch : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, false), (69, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, false), (69, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, true)]] : List (List (ℕ × Bool))) ++
      ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, true), (99, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, true), (99, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, true)]] : List (List (ℕ × Bool))) ++
      ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, false), (131, false)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, true)]] : List (List (ℕ × Bool))) ++
      ([[(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, true)],
      [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, false), (131, true)]] : List (List (ℕ × Bool))) →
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
    have e102 : c 102 = true := hcells (102, true) (by decide)
    have e141 : c 141 = false := hcells (141, false) (by decide)
    have e155 : c 155 = false := hcells (155, false) (by decide)
    have e169 : c 169 = false := hcells (169, false) (by decide)
    cases e162 : c 162 with
    | true =>
      exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e141, e155, e169, e162])
    | false =>
      cases e176 : c 176 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e141, e155, e169, e162, e176])
      | false =>
        cases e190 : c 190 with
        | true =>
          exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e141, e155, e169, e162, e176, e190])
        | false =>
          cases e197 : c 197 with
          | true =>
            cases e99 : c 99 with
            | true =>
              exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, true), (99, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e141, e155, e169, e162, e176, e190, e197, e99])
            | false =>
              exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, true), (99, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e141, e155, e169, e162, e176, e190, e197, e99])
          | false =>
            exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e141, e155, e169, e162, e176, e190, e197])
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
    have e144 : c 144 = true := hcells (144, true) (by decide)
    cases e118 : c 118 with
    | true =>
      exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e118])
    | false =>
      cases e125 : c 125 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e118, e125])
      | false =>
        cases e83 : c 83 with
        | true =>
          exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e118, e125, e83])
        | false =>
          cases e69 : c 69 with
          | true =>
            exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, false), (69, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e118, e125, e83, e69])
          | false =>
            exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, false), (69, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e144, e118, e125, e83, e69])
  · have e120 : c 120 = false := hcells (120, false) (by decide)
    have e122 : c 122 = false := hcells (122, false) (by decide)
    have e114 : c 114 = false := hcells (114, false) (by decide)
    have e124 : c 124 = true := hcells (124, true) (by decide)
    have e108 : c 108 = false := hcells (108, false) (by decide)
    have e129 : c 129 = true := hcells (129, true) (by decide)
    have e102 : c 102 = false := hcells (102, false) (by decide)
    have e90 : c 90 = false := hcells (90, false) (by decide)
    have e84 : c 84 = true := hcells (84, true) (by decide)
    have e132 : c 132 = true := hcells (132, true) (by decide)
    cases e106 : c 106 with
    | true =>
      exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e106])
    | false =>
      cases e131 : c 131 with
      | true =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, false), (131, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e106, e131])
      | false =>
        exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, false), (131, false)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e106, e131])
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
    have e105 : c 105 = true := hcells (105, true) (by decide)
    exact dispatch [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, true)] (by decide) (by simp [e120, e122, e114, e124, e108, e129, e102, e90, e84, e132, e105])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
