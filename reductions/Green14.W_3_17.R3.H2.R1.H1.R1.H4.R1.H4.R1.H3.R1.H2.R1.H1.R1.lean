import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, false), (159, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, false), (159, false), (172, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, false), (159, false), (172, false), (164, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, false), (159, false), (172, false), (164, false), (176, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, false), (159, false), (172, false), (164, false), (176, false)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, true), (157, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, true), (157, false), (137, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, true), (157, false), (137, false), (117, true)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, true), (157, false), (137, false), (117, false), (112, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, true), (157, false), (137, false), (117, false), (112, false)],
      [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = false := hq (129, false) (by decide)
    have w130 : c 130 = true := hq (130, true) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w149 : c 149 = true := hq (149, true) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    cases w152 : c 152 with
    | true =>
      exact k1 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, and_self]⟩ ha
    | false =>
      cases w162 : c 162 with
      | true =>
        cases w120 : c 120 with
        | true =>
          exact k1 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w120, and_self]⟩ ha
        | false =>
          cases w159 : c 159 with
          | true =>
            exact k1 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, false), (159, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w120, w159, and_self]⟩ ha
          | false =>
            cases w172 : c 172 with
            | true =>
              exact k1 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, false), (159, false), (172, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w120, w159, w172, and_self]⟩ ha
            | false =>
              cases w164 : c 164 with
              | true =>
                exact k1 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, false), (159, false), (172, false), (164, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w120, w159, w172, w164, and_self]⟩ ha
              | false =>
                cases w176 : c 176 with
                | true =>
                  exact k1 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, false), (159, false), (172, false), (164, false), (176, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w120, w159, w172, w164, w176, and_self]⟩ ha
                | false =>
                  exact k2 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, true), (120, false), (159, false), (172, false), (164, false), (176, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w120, w159, w172, w164, w176, and_self]⟩ ha
      | false =>
        cases w156 : c 156 with
        | true =>
          exact k2 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w156, and_self]⟩ ha
        | false =>
          cases w154 : c 154 with
          | true =>
            exact k3 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w156, w154, and_self]⟩ ha
          | false =>
            cases w158 : c 158 with
            | true =>
              exact k3 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w156, w154, w158, and_self]⟩ ha
            | false =>
              cases w166 : c 166 with
              | true =>
                cases w157 : c 157 with
                | true =>
                  exact k3 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, true), (157, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w156, w154, w158, w166, w157, and_self]⟩ ha
                | false =>
                  cases w137 : c 137 with
                  | true =>
                    exact k3 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, true), (157, false), (137, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w156, w154, w158, w166, w157, w137, and_self]⟩ ha
                  | false =>
                    cases w117 : c 117 with
                    | true =>
                      exact k3 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, true), (157, false), (137, false), (117, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w156, w154, w158, w166, w157, w137, w117, and_self]⟩ ha
                    | false =>
                      cases w112 : c 112 with
                      | true =>
                        exact k3 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, true), (157, false), (137, false), (117, false), (112, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w156, w154, w158, w166, w157, w137, w117, w112, and_self]⟩ ha
                      | false =>
                        exact k4 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, true), (157, false), (137, false), (117, false), (112, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w156, w154, w158, w166, w157, w137, w117, w112, and_self]⟩ ha
              | false =>
                exact k4 c ⟨[(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, true), (152, false), (162, false), (156, false), (154, false), (158, false), (166, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w138, w152, w162, w156, w154, w158, w166, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
