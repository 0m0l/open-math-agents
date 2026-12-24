import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1

open Finset

def H1 : Prop := ∀ m : ℕ, 8 ≤ m →
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  (∀ (W : ℕ → ℤ) (q_top c₀ : ℤ),
    let E₄ := fun k : ℕ =>
      (∑ j ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    E₄ (m - 1) + 2 * c₀ = q_top ∧
    ∀ j < m - 1,
      (if j + 4 < m then E₄ j + 4 * E₄ (j + 1) + 6 * E₄ (j + 2) + 4 * E₄ (j + 3) + E₄ (j + 4)
       else if j + 4 = m then E₄ (m - 4) + 4 * E₄ (m - 3) + 6 * E₄ (m - 2) + 4 * E₄ (m - 1) + 2 * c₀
       else if j + 3 = m then E₄ (m - 3) + 4 * E₄ (m - 2) + 7 * E₄ (m - 1) + 8 * c₀
       else E₄ (m - 2) + 4 * E₄ (m - 1) + 6 * c₀) = W j) ∧
  (∀ (E : ℕ → ℤ) (c₀ : ℤ),
    c₀.natAbs ≤ 1 →
    (∀ k < m, (p (m - k) + E k).natAbs ≤ 2) →
    let D₄ := fun j : ℕ =>
      if j + 4 < m then E j + 4 * E (j + 1) + 6 * E (j + 2) + 4 * E (j + 3) + E (j + 4)
      else if j + 4 = m then E (m - 4) + 4 * E (m - 3) + 6 * E (m - 2) + 4 * E (m - 1) + 2 * c₀
      else if j + 3 = m then E (m - 3) + 4 * E (m - 2) + 7 * E (m - 1) + 8 * c₀
      else E (m - 2) + 4 * E (m - 1) + 6 * c₀
    (E (m - 1) + 2 * c₀).natAbs ≤ 5 ∧
    (∀ j < m - 1, (D₄ j).natAbs ≤ if j + 2 = m then 19 else 38) ∧
    (∀ r < m - 2,
      (D₄ r + if r + 1 = m - 2 then 2 * D₄ (m - 2) else D₄ (r + 1)).natAbs ≤ 74))

def H2 : Prop := ∀ m : ℕ, 8 ≤ m →
  (∀ W : ℕ → ℤ,
    (∑ j ∈ range (m - 1), W j * ((2 * m - 4).choose j : ℤ)) =
      ∑ r ∈ range (m - 2),
        (W r + if r + 1 = m - 2 then 2 * W (m - 2) else W (r + 1)) *
          ((2 * m - 5).choose r : ℤ)) ∧
  (∀ (X : ℕ → ℤ) (w_top : ℤ),
    let W := fun j : ℕ =>
      if j < m - 2 then
        (∑ r ∈ Ico j (m - 2), (-1 : ℤ) ^ (r - j) * X r) + (-1 : ℤ) ^ (m - 2 - j) * (2 * w_top)
      else if j = m - 2 then w_top else 0
    W (m - 2) = w_top ∧
    ∀ r < m - 2, W r + (if r + 1 = m - 2 then 2 * w_top else W (r + 1)) = X r) ∧
  (∀ W₀ : ℕ → ℤ,
    let w_top := W₀ (m - 2)
    let X := fun r : ℕ => W₀ r + if r + 1 = m - 2 then 2 * W₀ (m - 2) else W₀ (r + 1)
    ∀ j ≤ m - 2,
      (if j < m - 2 then
        (∑ r ∈ Ico j (m - 2), (-1 : ℤ) ^ (r - j) * X r) + (-1 : ℤ) ^ (m - 2 - j) * (2 * w_top)
       else if j = m - 2 then w_top else 0) = W₀ j)

def H3 : Prop := ∀ m : ℕ, 8 ≤ m →
  ∀ (X : ℕ → ℤ) (w_top q_top c₀ : ℤ),
    let W := fun j : ℕ =>
      if j < m - 2 then
        (∑ r ∈ Ico j (m - 2), (-1 : ℤ) ^ (r - j) * X r) + (-1 : ℤ) ^ (m - 2 - j) * (2 * w_top)
      else if j = m - 2 then w_top else 0
    ∀ k < m,
      (∑ j ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀) =
      (∑ r ∈ Ico k (m - 2),
        (-1 : ℤ) ^ (r - k) *
          ((((r - k + 1) * (r - k + 2) * (r - k + 3) * (r - k + 4) / 24 : ℕ) : ℤ) * X r)) +
        (-1 : ℤ) ^ (m - 2 - k) *
          ((((m - 1 - k) * (m - k) * (m - k) * (m - k + 1) / 12 : ℕ) : ℤ) * w_top) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)

def H4 : Prop := ∀ m : ℕ, ((94 ≤ m ∧ m ≤ 96) ∨ 103 ≤ m) →
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  ∃ (X : ℕ → ℤ) (w_top q_top c₀ : ℤ),
    c₀.natAbs ≤ 1 ∧
    q_top.natAbs ≤ 5 ∧
    w_top.natAbs ≤ 19 ∧
    (∀ r < m - 2, (X r).natAbs ≤ 74) ∧
    (∑ r ∈ range (m - 2), X r * ((2 * m - 5).choose r : ℤ)) = 0 ∧
    let E₅ := fun k : ℕ =>
      (∑ r ∈ Ico k (m - 2),
        (-1 : ℤ) ^ (r - k) *
          ((((r - k + 1) * (r - k + 2) * (r - k + 3) * (r - k + 4) / 24 : ℕ) : ℤ) * X r)) +
        (-1 : ℤ) ^ (m - 2 - k) *
          ((((m - 1 - k) * (m - k) * (m - k) * (m - k + 1) / 12 : ℕ) : ℤ) * w_top) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    (∀ k < m, (p (m - k) + E₅ k).natAbs ≤ 2) ∧
    (∑ k ∈ range m, (p (m - k) + E₅ k).natAbs) + c₀.natAbs ≤ width + 2

theorem quintic_green_necessary (h1 : H1) (h2 : H2) (h3 : H3)
    (hall : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4) : H4 := by
  intro m hm
  have hm8 : 8 ≤ m := by omega
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  obtain ⟨W, q_top, c₀, hc₀_abs, hqt_abs, hW_cap, hW_bal, hcap4, hcost4⟩ := hall m hm
  let E₄ : ℕ → ℤ := fun k =>
    (∑ j ∈ Ico k (m - 1),
      (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)) +
      (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
      (-1 : ℤ) ^ (m - k) * (2 * c₀)
  change ∀ k < m, (p (m - k) + E₄ k).natAbs ≤ 2 at hcap4
  change (∑ k ∈ range m, (p (m - k) + E₄ k).natAbs) + c₀.natAbs ≤ width + 2 at hcost4
  let D₄ : ℕ → ℤ := fun j =>
    if j + 4 < m then E₄ j + 4 * E₄ (j + 1) + 6 * E₄ (j + 2) + 4 * E₄ (j + 3) + E₄ (j + 4)
    else if j + 4 = m then E₄ (m - 4) + 4 * E₄ (m - 3) + 6 * E₄ (m - 2) + 4 * E₄ (m - 1) + 2 * c₀
    else if j + 3 = m then E₄ (m - 3) + 4 * E₄ (m - 2) + 7 * E₄ (m - 1) + 8 * c₀
    else E₄ (m - 2) + 4 * E₄ (m - 1) + 6 * c₀
  obtain ⟨_, hD₄_eq⟩ := (h1 m hm8).1 W q_top c₀
  change ∀ j < m - 1, D₄ j = W j at hD₄_eq
  obtain ⟨_, _, hX_bound_D⟩ := (h1 m hm8).2 E₄ c₀ hc₀_abs hcap4
  change ∀ r < m - 2,
    (D₄ r + if r + 1 = m - 2 then 2 * D₄ (m - 2) else D₄ (r + 1)).natAbs ≤ 74 at hX_bound_D
  let w_top : ℤ := W (m - 2)
  let X : ℕ → ℤ := fun r => W r + if r + 1 = m - 2 then 2 * W (m - 2) else W (r + 1)
  have hwt_abs : w_top.natAbs ≤ 19 := by
    have h := hW_cap (m - 2) (by omega)
    simpa only [show m - 2 + 2 = m by omega, ↓reduceIte] using h
  have hX_cap : ∀ r < m - 2, (X r).natAbs ≤ 74 := by
    intro r hr
    have hD_r := hX_bound_D r hr
    have heq_r : D₄ r + (if r + 1 = m - 2 then 2 * D₄ (m - 2) else D₄ (r + 1)) = X r := by
      dsimp only [X]
      rw [hD₄_eq r (by omega)]
      by_cases hrm : r + 1 = m - 2
      · rw [if_pos hrm, if_pos hrm, hD₄_eq (m - 2) (by omega)]
      · rw [if_neg hrm, if_neg hrm, hD₄_eq (r + 1) (by omega)]
    rw [← heq_r]
    exact hD_r
  have hpush := (h2 m hm8).1 W
  have hX_bal : ∑ r ∈ range (m - 2), X r * ((2 * m - 5).choose r : ℤ) = 0 := by
    dsimp only [X]
    linarith [hW_bal, hpush]
  let W_rec : ℕ → ℤ := fun j =>
    if j < m - 2 then
      (∑ r ∈ Ico j (m - 2), (-1 : ℤ) ^ (r - j) * X r) + (-1 : ℤ) ^ (m - 2 - j) * (2 * w_top)
    else if j = m - 2 then w_top else 0
  have hW_rec_eq : ∀ j ≤ m - 2, W_rec j = W j := (h2 m hm8).2.2 W
  have hcoll5 := h3 m hm8 X w_top q_top c₀
  let E₅ : ℕ → ℤ := fun k =>
    (∑ r ∈ Ico k (m - 2),
      (-1 : ℤ) ^ (r - k) *
        ((((r - k + 1) * (r - k + 2) * (r - k + 3) * (r - k + 4) / 24 : ℕ) : ℤ) * X r)) +
      (-1 : ℤ) ^ (m - 2 - k) *
        ((((m - 1 - k) * (m - k) * (m - k) * (m - k + 1) / 12 : ℕ) : ℤ) * w_top) +
      (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
      (-1 : ℤ) ^ (m - k) * (2 * c₀)
  have hE₅_eq_E₄ : ∀ k < m, E₅ k = E₄ k := by
    intro k hk
    have hc := hcoll5 k hk
    change (∑ j ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W_rec j)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀) = E₅ k at hc
    rw [← hc]
    dsimp only [E₄]
    congr 2
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m - 2 := by have := (mem_Ico.mp hj).2; omega
    rw [hW_rec_eq j hjm]
  refine ⟨X, w_top, q_top, c₀, hc₀_abs, hqt_abs, hwt_abs, hX_cap, hX_bal, ?_, ?_⟩
  · intro k hk
    change (p (m - k) + E₅ k).natAbs ≤ 2
    rw [hE₅_eq_E₄ k hk]
    exact hcap4 k hk
  · change (∑ k ∈ range m, (p (m - k) + E₅ k).natAbs) + c₀.natAbs ≤ width + 2
    have hsum_eq : (∑ k ∈ range m, (p (m - k) + E₅ k).natAbs) =
        ∑ k ∈ range m, (p (m - k) + E₄ k).natAbs := by
      apply sum_congr rfl
      intro k hk
      rw [hE₅_eq_E₄ k (mem_range.mp hk)]
    rw [hsum_eq]
    exact hcost4

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m hm
  have hm8 : 8 ≤ m := by omega
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  obtain ⟨X, w_top, q_top, c₀, hc₀_abs, hqt_abs, _, _, hX_bal, hcap5, hcost5⟩ := h4 m hm
  let E₅ : ℕ → ℤ := fun k =>
    (∑ r ∈ Ico k (m - 2),
      (-1 : ℤ) ^ (r - k) *
        ((((r - k + 1) * (r - k + 2) * (r - k + 3) * (r - k + 4) / 24 : ℕ) : ℤ) * X r)) +
      (-1 : ℤ) ^ (m - 2 - k) *
        ((((m - 1 - k) * (m - k) * (m - k) * (m - k + 1) / 12 : ℕ) : ℤ) * w_top) +
      (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
      (-1 : ℤ) ^ (m - k) * (2 * c₀)
  change ∀ k < m, (p (m - k) + E₅ k).natAbs ≤ 2 at hcap5
  change (∑ k ∈ range m, (p (m - k) + E₅ k).natAbs) + c₀.natAbs ≤ width + 2 at hcost5
  let W : ℕ → ℤ := fun j =>
    if j < m - 2 then
      (∑ r ∈ Ico j (m - 2), (-1 : ℤ) ^ (r - j) * X r) + (-1 : ℤ) ^ (m - 2 - j) * (2 * w_top)
    else if j = m - 2 then w_top else 0
  let E₄ : ℕ → ℤ := fun k =>
    (∑ j ∈ Ico k (m - 1),
      (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)) +
      (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
      (-1 : ℤ) ^ (m - k) * (2 * c₀)
  have hcoll5 := h3 m hm8 X w_top q_top c₀
  have hE₄_eq_E₅ : ∀ k < m, E₄ k = E₅ k := by
    intro k hk
    exact hcoll5 k hk
  have hcap4 : ∀ k < m, (p (m - k) + E₄ k).natAbs ≤ 2 := by
    intro k hk
    rw [hE₄_eq_E₅ k hk]
    exact hcap5 k hk
  let D₄ : ℕ → ℤ := fun j =>
    if j + 4 < m then E₄ j + 4 * E₄ (j + 1) + 6 * E₄ (j + 2) + 4 * E₄ (j + 3) + E₄ (j + 4)
    else if j + 4 = m then E₄ (m - 4) + 4 * E₄ (m - 3) + 6 * E₄ (m - 2) + 4 * E₄ (m - 1) + 2 * c₀
    else if j + 3 = m then E₄ (m - 3) + 4 * E₄ (m - 2) + 7 * E₄ (m - 1) + 8 * c₀
    else E₄ (m - 2) + 4 * E₄ (m - 1) + 6 * c₀
  obtain ⟨_, hD₄_eq⟩ := (h1 m hm8).1 W q_top c₀
  change ∀ j < m - 1, D₄ j = W j at hD₄_eq
  obtain ⟨_, hW_bound_D, _⟩ := (h1 m hm8).2 E₄ c₀ hc₀_abs hcap4
  change ∀ j < m - 1, (D₄ j).natAbs ≤ if j + 2 = m then 19 else 38 at hW_bound_D
  have hW_cap : ∀ j < m - 1, (W j).natAbs ≤ if j + 2 = m then 19 else 38 := by
    intro j hj
    rw [← hD₄_eq j hj]
    exact hW_bound_D j hj
  have hpush := (h2 m hm8).1 W
  obtain ⟨hW_m2, hW_adj⟩ := (h2 m hm8).2.1 X w_top
  change W (m - 2) = w_top at hW_m2
  change ∀ r < m - 2, W r + (if r + 1 = m - 2 then 2 * w_top else W (r + 1)) = X r at hW_adj
  have hpush_X :
      (∑ r ∈ range (m - 2),
        (W r + if r + 1 = m - 2 then 2 * W (m - 2) else W (r + 1)) *
          ((2 * m - 5).choose r : ℤ)) =
        ∑ r ∈ range (m - 2), X r * ((2 * m - 5).choose r : ℤ) := by
    apply sum_congr rfl
    intro r hr
    rw [hW_m2, hW_adj r (mem_range.mp hr)]
  have hW_bal : ∑ j ∈ range (m - 1), W j * ((2 * m - 4).choose j : ℤ) = 0 := by
    linarith [hpush, hpush_X, hX_bal]
  refine ⟨W, q_top, c₀, hc₀_abs, hqt_abs, hW_cap, hW_bal, hcap4, ?_⟩
  change (∑ k ∈ range m, (p (m - k) + E₄ k).natAbs) + c₀.natAbs ≤ width + 2
  have hsum_eq : (∑ k ∈ range m, (p (m - k) + E₄ k).natAbs) =
      ∑ k ∈ range m, (p (m - k) + E₅ k).natAbs := by
    apply sum_congr rfl
    intro k hk
    rw [hE₄_eq_E₅ k (mem_range.mp hk)]
  rw [hsum_eq]
  exact hcost5

end OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
