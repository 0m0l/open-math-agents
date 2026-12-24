import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, false), (134, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, false), (134, false), (136, true), (162, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, false), (134, false), (136, true), (162, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, false), (134, false), (136, false), (146, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, false), (134, false), (136, false), (146, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, true), (126, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, true), (126, false), (114, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, true), (126, false), (114, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, true), (95, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, true), (95, false), (104, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, true), (95, false), (104, false), (185, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w149 : c 149 = false := hq (149, false) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w122 : c 122 = false := hq (122, false) (by decide)
    have w157 : c 157 = true := hq (157, true) (by decide)
    cases w141 : c 141 with
    | true =>
      exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w141, and_self]⟩ ha
    | false =>
      cases w140 : c 140 with
      | true =>
        exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w141, w140, and_self]⟩ ha
      | false =>
        cases w134 : c 134 with
        | true =>
          exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, false), (134, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w141, w140, w134, and_self]⟩ ha
        | false =>
          cases w136 : c 136 with
          | true =>
            cases w162 : c 162 with
            | true =>
              exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, false), (134, false), (136, true), (162, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w141, w140, w134, w136, w162, and_self]⟩ ha
            | false =>
              exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, false), (134, false), (136, true), (162, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w141, w140, w134, w136, w162, and_self]⟩ ha
          | false =>
            cases w146 : c 146 with
            | true =>
              exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, false), (134, false), (136, false), (146, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w141, w140, w134, w136, w146, and_self]⟩ ha
            | false =>
              exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, true), (141, false), (140, false), (134, false), (136, false), (146, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w141, w140, w134, w136, w146, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w149 : c 149 = false := hq (149, false) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w122 : c 122 = false := hq (122, false) (by decide)
    have w157 : c 157 = false := hq (157, false) (by decide)
    have w162 : c 162 = true := hq (162, true) (by decide)
    have w140 : c 140 = true := hq (140, true) (by decide)
    cases w126 : c 126 with
    | true =>
      exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, true), (126, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w126, and_self]⟩ ha
    | false =>
      cases w114 : c 114 with
      | true =>
        exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, true), (126, false), (114, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w126, w114, and_self]⟩ ha
      | false =>
        exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, true), (126, false), (114, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w126, w114, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w149 : c 149 = false := hq (149, false) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w122 : c 122 = false := hq (122, false) (by decide)
    have w157 : c 157 = false := hq (157, false) (by decide)
    have w162 : c 162 = true := hq (162, true) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w143 : c 143 = true := hq (143, true) (by decide)
    have w95 : c 95 = true := hq (95, true) (by decide)
    exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, true), (95, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w143, w95, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w149 : c 149 = false := hq (149, false) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w122 : c 122 = false := hq (122, false) (by decide)
    have w157 : c 157 = false := hq (157, false) (by decide)
    have w162 : c 162 = true := hq (162, true) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w143 : c 143 = true := hq (143, true) (by decide)
    have w95 : c 95 = false := hq (95, false) (by decide)
    have w104 : c 104 = true := hq (104, true) (by decide)
    exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, true), (95, false), (104, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w143, w95, w104, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w129 : c 129 = true := hq (129, true) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w131 : c 131 = false := hq (131, false) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w149 : c 149 = false := hq (149, false) (by decide)
    have w150 : c 150 = false := hq (150, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w122 : c 122 = false := hq (122, false) (by decide)
    have w157 : c 157 = false := hq (157, false) (by decide)
    have w162 : c 162 = true := hq (162, true) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w143 : c 143 = true := hq (143, true) (by decide)
    have w95 : c 95 = false := hq (95, false) (by decide)
    have w104 : c 104 = false := hq (104, false) (by decide)
    have w185 : c 185 = true := hq (185, true) (by decide)
    exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, true), (95, false), (104, false), (185, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w143, w95, w104, w185, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
