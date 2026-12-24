import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, true), (95, false), (104, false), (185, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, true), (161, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, true), (161, false), (173, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, true), (161, false), (173, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, false), (141, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, false), (141, false), (135, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, false), (141, false), (135, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, true), (114, true), (134, true)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, true), (114, true), (134, false), (141, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, true), (114, true), (134, false), (141, false)],
      [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, true), (114, false), (126, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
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
    have w185 : c 185 = false := hq (185, false) (by decide)
    exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, true), (95, false), (104, false), (185, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w143, w95, w104, w185, and_self]⟩ ha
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
    have w143 : c 143 = false := hq (143, false) (by decide)
    cases w139 : c 139 with
    | true =>
      cases w161 : c 161 with
      | true =>
        exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, true), (161, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w143, w139, w161, and_self]⟩ ha
      | false =>
        cases w173 : c 173 with
        | true =>
          exact k1 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, true), (161, false), (173, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w143, w139, w161, w173, and_self]⟩ ha
        | false =>
          exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, true), (161, false), (173, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w143, w139, w161, w173, and_self]⟩ ha
    | false =>
      cases w141 : c 141 with
      | true =>
        exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, false), (141, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w143, w139, w141, and_self]⟩ ha
      | false =>
        cases w135 : c 135 with
        | true =>
          exact k2 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, false), (141, false), (135, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w143, w139, w141, w135, and_self]⟩ ha
        | false =>
          exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, true), (140, false), (143, false), (139, false), (141, false), (135, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w140, w143, w139, w141, w135, and_self]⟩ ha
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
    have w114 : c 114 = true := hq (114, true) (by decide)
    cases w134 : c 134 with
    | true =>
      exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, true), (114, true), (134, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w114, w134, and_self]⟩ ha
    | false =>
      cases w141 : c 141 with
      | true =>
        exact k3 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, true), (114, true), (134, false), (141, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w114, w134, w141, and_self]⟩ ha
      | false =>
        exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, true), (114, true), (134, false), (141, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w114, w134, w141, and_self]⟩ ha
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
    have w126 : c 126 = true := hq (126, true) (by decide)
    exact k4 c ⟨[(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, false), (157, false), (162, false), (152, true), (114, false), (126, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w129, w130, w131, w147, w148, w149, w150, w142, w144, w132, w137, w122, w157, w162, w152, w114, w126, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
