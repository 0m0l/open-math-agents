import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1

open Finset

def H1 : Prop := ∀ m : ℕ, 6 ≤ m →
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  (∀ (V : ℕ → ℤ) (q_top c₀ : ℤ),
    let E₃ := fun k : ℕ =>
      (∑ r ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    E₃ (m - 1) + 2 * c₀ = q_top ∧
    ∀ r < m - 1,
      (if r + 3 < m then E₃ r + 3 * E₃ (r + 1) + 3 * E₃ (r + 2) + E₃ (r + 3)
       else if r + 3 = m then E₃ (m - 3) + 3 * E₃ (m - 2) + 3 * E₃ (m - 1) + 2 * c₀
       else E₃ (m - 2) + 4 * E₃ (m - 1) + 6 * c₀) = V r) ∧
  (∀ (E : ℕ → ℤ) (c₀ : ℤ),
    c₀.natAbs ≤ 1 →
    (∀ k < m, (p (m - k) + E k).natAbs ≤ 2) →
    let D₃ := fun r : ℕ =>
      if r + 3 < m then E r + 3 * E (r + 1) + 3 * E (r + 2) + E (r + 3)
      else if r + 3 = m then E (m - 3) + 3 * E (m - 2) + 3 * E (m - 1) + 2 * c₀
      else E (m - 2) + 4 * E (m - 1) + 6 * c₀
    (E (m - 1) + 2 * c₀).natAbs ≤ 5 ∧
    (∀ r < m - 1, (D₃ r).natAbs ≤ 20) ∧
    (∀ j < m - 1,
      (D₃ j + if j + 1 = m - 1 then 0 else D₃ (j + 1)).natAbs ≤
        if j + 2 = m then 19 else 38))

def H2 : Prop := ∀ m : ℕ, 6 ≤ m →
  (∀ V : ℕ → ℤ,
    (∑ r ∈ range (m - 1), V r * ((2 * m - 3).choose r : ℤ)) =
      ∑ j ∈ range (m - 1),
        (V j + if j + 1 = m - 1 then 0 else V (j + 1)) *
          ((2 * m - 4).choose j : ℤ)) ∧
  (∀ W : ℕ → ℤ,
    let V := fun r : ℕ => ∑ j ∈ Ico r (m - 1), (-1 : ℤ) ^ (j - r) * W j
    ∀ j < m - 1, V j + (if j + 1 = m - 1 then 0 else V (j + 1)) = W j) ∧
  (∀ V₀ : ℕ → ℤ,
    let W := fun j : ℕ => V₀ j + if j + 1 = m - 1 then 0 else V₀ (j + 1)
    ∀ r < m - 1, (∑ j ∈ Ico r (m - 1), (-1 : ℤ) ^ (j - r) * W j) = V₀ r)

def H3 : Prop := ∀ m : ℕ, 6 ≤ m →
  ∀ (W : ℕ → ℤ) (q_top c₀ : ℤ),
    let V := fun r : ℕ => ∑ j ∈ Ico r (m - 1), (-1 : ℤ) ^ (j - r) * W j
    ∀ k < m,
      (∑ r ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀) =
      (∑ j ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)

def H4 : Prop := ∀ m : ℕ, ((94 ≤ m ∧ m ≤ 96) ∨ 103 ≤ m) →
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  ∃ (W : ℕ → ℤ) (q_top c₀ : ℤ),
    c₀.natAbs ≤ 1 ∧
    q_top.natAbs ≤ 5 ∧
    (∀ j < m - 1, (W j).natAbs ≤ if j + 2 = m then 19 else 38) ∧
    (∑ j ∈ range (m - 1), W j * ((2 * m - 4).choose j : ℤ)) = 0 ∧
    let E₄ := fun k : ℕ =>
      (∑ j ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    (∀ k < m, (p (m - k) + E₄ k).natAbs ≤ 2) ∧
    (∑ k ∈ range m, (p (m - k) + E₄ k).natAbs) + c₀.natAbs ≤ width + 2

theorem quartic_green_necessary (h1 : H1) (h2 : H2) (h3 : H3)
    (hall : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4) : H4 := by
  intro m hm
  have hm6 : 6 ≤ m := by omega
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  obtain ⟨V, q_top, c₀, hc₀_abs, hqt_abs, _, hV_bal, hcap3, hcost3⟩ := hall m hm
  let E₃ : ℕ → ℤ := fun k =>
    (∑ r ∈ Ico k (m - 1),
      (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r)) +
      (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
      (-1 : ℤ) ^ (m - k) * (2 * c₀)
  change ∀ k < m, (p (m - k) + E₃ k).natAbs ≤ 2 at hcap3
  change (∑ k ∈ range m, (p (m - k) + E₃ k).natAbs) + c₀.natAbs ≤ width + 2 at hcost3
  let D₃ : ℕ → ℤ := fun r =>
    if r + 3 < m then E₃ r + 3 * E₃ (r + 1) + 3 * E₃ (r + 2) + E₃ (r + 3)
    else if r + 3 = m then E₃ (m - 3) + 3 * E₃ (m - 2) + 3 * E₃ (m - 1) + 2 * c₀
    else E₃ (m - 2) + 4 * E₃ (m - 1) + 6 * c₀
  obtain ⟨_, hD₃_eq⟩ := (h1 m hm6).1 V q_top c₀
  change ∀ r < m - 1, D₃ r = V r at hD₃_eq
  obtain ⟨_, _, hW_bound_D⟩ := (h1 m hm6).2 E₃ c₀ hc₀_abs hcap3
  change ∀ j < m - 1,
    (D₃ j + if j + 1 = m - 1 then 0 else D₃ (j + 1)).natAbs ≤
      if j + 2 = m then 19 else 38 at hW_bound_D
  let W : ℕ → ℤ := fun j => V j + if j + 1 = m - 1 then 0 else V (j + 1)
  have hW_cap : ∀ j < m - 1, (W j).natAbs ≤ if j + 2 = m then 19 else 38 := by
    intro j hj
    have hD_j := hW_bound_D j hj
    have heq_j : D₃ j + (if j + 1 = m - 1 then 0 else D₃ (j + 1)) = W j := by
      dsimp only [W]
      rw [hD₃_eq j hj]
      by_cases hjm : j + 1 = m - 1
      · rw [if_pos hjm, if_pos hjm]
      · rw [if_neg hjm, if_neg hjm, hD₃_eq (j + 1) (by omega)]
    rw [← heq_j]
    exact hD_j
  have hpush := (h2 m hm6).1 V
  have hW_bal : ∑ j ∈ range (m - 1), W j * ((2 * m - 4).choose j : ℤ) = 0 := by
    dsimp only [W]
    linarith [hV_bal, hpush]
  let V_rec : ℕ → ℤ := fun r => ∑ j ∈ Ico r (m - 1), (-1 : ℤ) ^ (j - r) * W j
  have hV_rec_eq : ∀ r < m - 1, V_rec r = V r := (h2 m hm6).2.2 V
  have hcoll4 := h3 m hm6 W q_top c₀
  let E₄ : ℕ → ℤ := fun k =>
    (∑ j ∈ Ico k (m - 1),
      (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)) +
      (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
      (-1 : ℤ) ^ (m - k) * (2 * c₀)
  have hE₄_eq_E₃ : ∀ k < m, E₄ k = E₃ k := by
    intro k hk
    have hc := hcoll4 k hk
    change (∑ r ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V_rec r)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀) = E₄ k at hc
    rw [← hc]
    dsimp only [E₃]
    congr 2
    apply sum_congr rfl
    intro r hr
    rw [hV_rec_eq r (mem_Ico.mp hr).2]
  refine ⟨W, q_top, c₀, hc₀_abs, hqt_abs, hW_cap, hW_bal, ?_, ?_⟩
  · intro k hk
    change (p (m - k) + E₄ k).natAbs ≤ 2
    rw [hE₄_eq_E₃ k hk]
    exact hcap3 k hk
  · change (∑ k ∈ range m, (p (m - k) + E₄ k).natAbs) + c₀.natAbs ≤ width + 2
    have hsum_eq : (∑ k ∈ range m, (p (m - k) + E₄ k).natAbs) =
        ∑ k ∈ range m, (p (m - k) + E₃ k).natAbs := by
      apply sum_congr rfl
      intro k hk
      rw [hE₄_eq_E₃ k (mem_range.mp hk)]
    rw [hsum_eq]
    exact hcost3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m hm
  have hm6 : 6 ≤ m := by omega
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  obtain ⟨W, q_top, c₀, hc₀_abs, hqt_abs, _, hW_bal, hcap4, hcost4⟩ := h4 m hm
  let E₄ : ℕ → ℤ := fun k =>
    (∑ j ∈ Ico k (m - 1),
      (-1 : ℤ) ^ (j - k) * ((((j - k + 1) * (j - k + 2) * (j - k + 3) / 6 : ℕ) : ℤ) * W j)) +
      (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
      (-1 : ℤ) ^ (m - k) * (2 * c₀)
  change ∀ k < m, (p (m - k) + E₄ k).natAbs ≤ 2 at hcap4
  change (∑ k ∈ range m, (p (m - k) + E₄ k).natAbs) + c₀.natAbs ≤ width + 2 at hcost4
  let V : ℕ → ℤ := fun r => ∑ j ∈ Ico r (m - 1), (-1 : ℤ) ^ (j - r) * W j
  let E₃ : ℕ → ℤ := fun k =>
    (∑ r ∈ Ico k (m - 1),
      (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r)) +
      (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
      (-1 : ℤ) ^ (m - k) * (2 * c₀)
  have hcoll4 := h3 m hm6 W q_top c₀
  have hE₃_eq_E₄ : ∀ k < m, E₃ k = E₄ k := by
    intro k hk
    exact hcoll4 k hk
  have hcap3 : ∀ k < m, (p (m - k) + E₃ k).natAbs ≤ 2 := by
    intro k hk
    rw [hE₃_eq_E₄ k hk]
    exact hcap4 k hk
  let D₃ : ℕ → ℤ := fun r =>
    if r + 3 < m then E₃ r + 3 * E₃ (r + 1) + 3 * E₃ (r + 2) + E₃ (r + 3)
    else if r + 3 = m then E₃ (m - 3) + 3 * E₃ (m - 2) + 3 * E₃ (m - 1) + 2 * c₀
    else E₃ (m - 2) + 4 * E₃ (m - 1) + 6 * c₀
  obtain ⟨_, hD₃_eq⟩ := (h1 m hm6).1 V q_top c₀
  change ∀ r < m - 1, D₃ r = V r at hD₃_eq
  obtain ⟨_, hV_bound_D, _⟩ := (h1 m hm6).2 E₃ c₀ hc₀_abs hcap3
  change ∀ r < m - 1, (D₃ r).natAbs ≤ 20 at hV_bound_D
  have hV_cap : ∀ r < m - 1, (V r).natAbs ≤ 20 := by
    intro r hr
    rw [← hD₃_eq r hr]
    exact hV_bound_D r hr
  have hpush := (h2 m hm6).1 V
  have hV_adj := (h2 m hm6).2.1 W
  change ∀ j < m - 1, V j + (if j + 1 = m - 1 then 0 else V (j + 1)) = W j at hV_adj
  have hpush_W :
      (∑ j ∈ range (m - 1),
        (V j + if j + 1 = m - 1 then 0 else V (j + 1)) * ((2 * m - 4).choose j : ℤ)) =
        ∑ j ∈ range (m - 1), W j * ((2 * m - 4).choose j : ℤ) := by
    apply sum_congr rfl
    intro j hj
    rw [hV_adj j (mem_range.mp hj)]
  have hV_bal : ∑ r ∈ range (m - 1), V r * ((2 * m - 3).choose r : ℤ) = 0 := by
    linarith [hpush, hpush_W, hW_bal]
  refine ⟨V, q_top, c₀, hc₀_abs, hqt_abs, hV_cap, hV_bal, hcap3, ?_⟩
  change (∑ k ∈ range m, (p (m - k) + E₃ k).natAbs) + c₀.natAbs ≤ width + 2
  have hsum_eq : (∑ k ∈ range m, (p (m - k) + E₃ k).natAbs) =
      ∑ k ∈ range m, (p (m - k) + E₄ k).natAbs := by
    apply sum_congr rfl
    intro k hk
    rw [hE₃_eq_E₄ k (mem_range.mp hk)]
  rw [hsum_eq]
  exact hcost4

end OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
