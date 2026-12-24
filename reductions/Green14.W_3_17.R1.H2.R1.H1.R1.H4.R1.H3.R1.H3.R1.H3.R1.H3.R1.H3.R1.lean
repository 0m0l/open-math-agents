import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, true), (114, false), (126, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, true), (143, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, true), (143, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, false), (182, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, false), (182, false), (187, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, false), (182, false), (187, false), (192, true), (146, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, false), (182, false), (187, false), (192, true), (146, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, false), (182, false), (187, false), (192, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, true), (177, true), (126, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, true), (177, true), (126, false), (114, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, true), (177, true), (126, false), (114, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, true), (177, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, false), (107, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, false), (107, false), (172, true), (97, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
    have w157 : c 157 = false := hq (157, false) (by decide)
    have w162 : c 162 = false := hq (162, false) (by decide)
    have w152 : c 152 = true := hq (152, true) (by decide)
    have w114 : c 114 = false := hq (114, false) (by decide)
    have w126 : c 126 = false := hq (126, false) (by decide)
    exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, true), (114, false), (126, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w114, w126, and_self]⟩ ha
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
    have w162 : c 162 = false := hq (162, false) (by decide)
    have w152 : c 152 = false := hq (152, false) (by decide)
    have w117 : c 117 = true := hq (117, true) (by decide)
    cases w172 : c 172 with
    | true =>
      cases w143 : c 143 with
      | true =>
        exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, true), (143, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w172, w143, and_self]⟩ ha
      | false =>
        exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, true), (143, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w172, w143, and_self]⟩ ha
    | false =>
      cases w177 : c 177 with
      | true =>
        exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w172, w177, and_self]⟩ ha
      | false =>
        cases w182 : c 182 with
        | true =>
          exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, false), (182, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w172, w177, w182, and_self]⟩ ha
        | false =>
          cases w187 : c 187 with
          | true =>
            exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, false), (182, false), (187, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w172, w177, w182, w187, and_self]⟩ ha
          | false =>
            cases w192 : c 192 with
            | true =>
              cases w146 : c 146 with
              | true =>
                exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, false), (182, false), (187, false), (192, true), (146, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w172, w177, w182, w187, w192, w146, and_self]⟩ ha
              | false =>
                exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, false), (182, false), (187, false), (192, true), (146, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w172, w177, w182, w187, w192, w146, and_self]⟩ ha
            | false =>
              exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, true), (172, false), (177, false), (182, false), (187, false), (192, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w172, w177, w182, w187, w192, and_self]⟩ ha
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
    have w162 : c 162 = false := hq (162, false) (by decide)
    have w152 : c 152 = false := hq (152, false) (by decide)
    have w117 : c 117 = false := hq (117, false) (by decide)
    have w112 : c 112 = true := hq (112, true) (by decide)
    cases w177 : c 177 with
    | true =>
      cases w126 : c 126 with
      | true =>
        exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, true), (177, true), (126, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w112, w177, w126, and_self]⟩ ha
      | false =>
        cases w114 : c 114 with
        | true =>
          exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, true), (177, true), (126, false), (114, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w112, w177, w126, w114, and_self]⟩ ha
        | false =>
          exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, true), (177, true), (126, false), (114, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w112, w177, w126, w114, and_self]⟩ ha
    | false =>
      exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, true), (177, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w112, w177, and_self]⟩ ha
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
    have w162 : c 162 = false := hq (162, false) (by decide)
    have w152 : c 152 = false := hq (152, false) (by decide)
    have w117 : c 117 = false := hq (117, false) (by decide)
    have w112 : c 112 = false := hq (112, false) (by decide)
    have w107 : c 107 = true := hq (107, true) (by decide)
    exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, false), (107, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w112, w107, and_self]⟩ ha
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
    have w162 : c 162 = false := hq (162, false) (by decide)
    have w152 : c 152 = false := hq (152, false) (by decide)
    have w117 : c 117 = false := hq (117, false) (by decide)
    have w112 : c 112 = false := hq (112, false) (by decide)
    have w107 : c 107 = false := hq (107, false) (by decide)
    have w172 : c 172 = true := hq (172, true) (by decide)
    have w97 : c 97 = true := hq (97, true) (by decide)
    exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, false), (117, false), (112, false), (107, false), (172, true), (97, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w117, w112, w107, w172, w97, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
