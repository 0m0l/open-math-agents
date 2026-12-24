import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1

open Finset

private theorem p_laplacian_bound (s : ℕ) (hs : 1 ≤ s) :
    let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
    (p (s + 1) + 2 * p s + p (s - 1)).natAbs ≤ 2 := by
  intro p
  have hmod : s % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases hm : s % 5
  · have h1 : (s + 1) % 5 = 1 := by omega
    have h2 : (s - 1) % 5 = 4 := by omega
    dsimp only [p]
    rw [hm, h1, h2]
    decide
  · have h1 : (s + 1) % 5 = 2 := by omega
    have h2 : (s - 1) % 5 = 0 := by omega
    dsimp only [p]
    rw [hm, h1, h2]
    decide
  · have h1 : (s + 1) % 5 = 3 := by omega
    have h2 : (s - 1) % 5 = 1 := by omega
    dsimp only [p]
    rw [hm, h1, h2]
    decide
  · have h1 : (s + 1) % 5 = 4 := by omega
    have h2 : (s - 1) % 5 = 2 := by omega
    dsimp only [p]
    rw [hm, h1, h2]
    decide
  · have h1 : (s + 1) % 5 = 0 := by omega
    have h2 : (s - 1) % 5 = 3 := by omega
    dsimp only [p]
    rw [hm, h1, h2]
    decide

private theorem helmholtz_cap (m : ℕ) (E : ℕ → ℤ) (c₀ : ℤ)
    (hc₀ : c₀.natAbs ≤ 1) (hEm : E m = c₀) (hEm1 : E (m + 1) = 0)
    (hw : ∀ k < m,
      ((if (m - k) % 5 = 1 ∨ (m - k) % 5 = 4 then (1 : ℤ)
        else if (m - k) % 5 = 2 ∨ (m - k) % 5 = 3 then -1 else 0) + E k).natAbs ≤ 2) :
    ∀ j < m,
      (E j + 2 * E (j + 1) + E (j + 2) + (if j + 2 = m then c₀ else 0)).natAbs ≤
        if j + 1 = m then 5 else 10 := by
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  change ∀ k < m, (p (m - k) + E k).natAbs ≤ 2 at hw
  intro j hj
  by_cases hjm1 : j + 1 = m
  · rw [if_pos hjm1]
    have hj2_ne : j + 2 ≠ m := by omega
    rw [if_neg hj2_ne]
    have hj_eq : j = m - 1 := by omega
    have hj1_eq : j + 1 = m := hjm1
    have hj2_eq : j + 2 = m + 1 := by omega
    have hc1 := hw (m - 1) (by omega)
    rw [show m - (m - 1) = 1 by omega] at hc1
    have hp1 : p 1 = 1 := by decide
    rw [hp1] at hc1
    rw [hj2_eq, hj1_eq, hj_eq, hEm, hEm1]
    omega
  · rw [if_neg hjm1]
    by_cases hjm2 : j + 2 = m
    · rw [if_pos hjm2]
      have hj_eq : j = m - 2 := by omega
      have hj1_eq : j + 1 = m - 1 := by omega
      have hc2 := hw (m - 2) (by omega)
      have hc1 := hw (m - 1) (by omega)
      rw [show m - (m - 2) = 2 by omega] at hc2
      rw [show m - (m - 1) = 1 by omega] at hc1
      have hp2 : p 2 = -1 := by decide
      have hp1 : p 1 = 1 := by decide
      rw [hp2] at hc2
      rw [hp1] at hc1
      rw [hjm2, hj1_eq, hj_eq, hEm]
      omega
    · rw [if_neg hjm2]
      have hj1_lt : j + 1 < m := by omega
      have hj2_lt : j + 2 < m := by omega
      have hc0 := hw j hj
      have hc1 := hw (j + 1) hj1_lt
      have hc2 := hw (j + 2) hj2_lt
      let s : ℕ := m - (j + 1)
      have hs1 : 1 ≤ s := by dsimp [s]; omega
      have hlap : (p (s + 1) + 2 * p s + p (s - 1)).natAbs ≤ 2 := p_laplacian_bound s hs1
      have hs_a : m - j = s + 1 := by dsimp [s]; omega
      have hs_b : m - (j + 1) = s := rfl
      have hs_c : m - (j + 2) = s - 1 := by dsimp [s]; omega
      rw [hs_a] at hc0
      rw [hs_b] at hc1
      rw [hs_c] at hc2
      omega

def H1 : Prop := ∀ m : ℕ, 4 ≤ m →
  let cut := m / 3 + 1
  (∀ (δ q : ℕ → ℤ) (c₀ : ℤ),
    let eG := fun k : ℕ =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    let Q := fun j : ℕ =>
      if j < cut - 2 then δ j + 2 * δ (j + 1) + δ (j + 2)
      else if j = cut - 2 then δ (cut - 2) + 2 * δ (cut - 1) + eG cut
      else if j = cut - 1 then δ (cut - 1) + 2 * eG cut + eG (cut + 1)
      else q j
    let E := fun k : ℕ =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * Q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    ((∑ j ∈ range (cut - 2), (δ j + 2 * δ (j + 1) + δ (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
      (δ (cut - 2) + 2 * δ (cut - 1) + eG cut) * ((2 * m - 2).choose (cut - 2) : ℤ) +
      (δ (cut - 1) + 2 * eG cut + eG (cut + 1)) * ((2 * m - 2).choose (cut - 1) : ℤ) +
      (∑ j ∈ Ico cut m, q j * ((2 * m - 2).choose j : ℤ)) =
      ∑ j ∈ range m, Q j * ((2 * m - 2).choose j : ℤ)) ∧
    (∀ k < cut, E k = δ k) ∧
    (∀ k ∈ Ico cut (m + 1), E k = eG k)) ∧
  (∀ (Q : ℕ → ℤ) (c₀ : ℤ),
    let E := fun k : ℕ =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * Q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    (∀ j < m, E j + 2 * E (j + 1) + E (j + 2) + (if j + 2 = m then c₀ else 0) = Q j) ∧
    ((∑ j ∈ range (cut - 2), (E j + 2 * E (j + 1) + E (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
      (E (cut - 2) + 2 * E (cut - 1) + E cut) * ((2 * m - 2).choose (cut - 2) : ℤ) +
      (E (cut - 1) + 2 * E cut + E (cut + 1)) * ((2 * m - 2).choose (cut - 1) : ℤ) +
      (∑ j ∈ Ico cut m, Q j * ((2 * m - 2).choose j : ℤ)) =
      ∑ j ∈ range m, Q j * ((2 * m - 2).choose j : ℤ)))

def H2 : Prop := ∀ m : ℕ, 4 ≤ m →
  (∀ Q : ℕ → ℤ,
    (∑ j ∈ range m, Q j * ((2 * m - 2).choose j : ℤ)) =
      ∑ r ∈ range (m - 1),
        (Q r + if r + 1 = m - 1 then 2 * Q (m - 1) else Q (r + 1)) *
          ((2 * m - 3).choose r : ℤ)) ∧
  (∀ (V : ℕ → ℤ) (q_top : ℤ),
    let Q := fun j : ℕ =>
      if j < m - 1 then
        (∑ r ∈ Ico j (m - 1), (-1 : ℤ) ^ (r - j) * V r) + (-1 : ℤ) ^ (m - 1 - j) * (2 * q_top)
      else if j = m - 1 then q_top else 0
    Q (m - 1) = q_top ∧
    ∀ r < m - 1, Q r + (if r + 1 = m - 1 then 2 * q_top else Q (r + 1)) = V r) ∧
  (∀ Q₀ : ℕ → ℤ,
    let q_top := Q₀ (m - 1)
    let V := fun r : ℕ => Q₀ r + if r + 1 = m - 1 then 2 * Q₀ (m - 1) else Q₀ (r + 1)
    ∀ j ≤ m - 1,
      (if j < m - 1 then
        (∑ r ∈ Ico j (m - 1), (-1 : ℤ) ^ (r - j) * V r) + (-1 : ℤ) ^ (m - 1 - j) * (2 * q_top)
       else if j = m - 1 then q_top else 0) = Q₀ j)

def H3 : Prop := ∀ m : ℕ, 4 ≤ m →
  ∀ (V : ℕ → ℤ) (q_top c₀ : ℤ),
    let Q := fun j : ℕ =>
      if j < m - 1 then
        (∑ r ∈ Ico j (m - 1), (-1 : ℤ) ^ (r - j) * V r) + (-1 : ℤ) ^ (m - 1 - j) * (2 * q_top)
      else if j = m - 1 then q_top else 0
    ∀ k < m,
      (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * Q j)) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀) =
      (∑ r ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)

def H4 : Prop := ∀ m : ℕ, ((94 ≤ m ∧ m ≤ 96) ∨ 103 ≤ m) →
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  ∃ (V : ℕ → ℤ) (q_top c₀ : ℤ),
    c₀.natAbs ≤ 1 ∧
    q_top.natAbs ≤ 5 ∧
    (∀ r < m - 1, (V r).natAbs ≤ 20) ∧
    (∑ r ∈ range (m - 1), V r * ((2 * m - 3).choose r : ℤ)) = 0 ∧
    let E₃ := fun k : ℕ =>
      (∑ r ∈ Ico k (m - 1),
        (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r)) +
        (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    (∀ k < m, (p (m - k) + E₃ k).natAbs ≤ 2) ∧
    (∑ k ∈ range m, (p (m - k) + E₃ k).natAbs) + c₀.natAbs ≤ width + 2

theorem cubic_green_necessary (h1 : H1) (h2 : H2) (h3 : H3)
    (hall : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1.H4) : H4 := by
  intro m hm
  have hm4 : 4 ≤ m := by omega
  let cut := m / 3 + 1
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  have hcut_le : cut ≤ m := by dsimp [cut]; omega
  obtain ⟨d, q, c₀, hc₀_abs, hd_cap, _, hbal4, hmid_cap, htot_cost⟩ := hall m hm
  let δ : ℕ → ℤ := fun k => d k - p (m - k)
  let eG : ℕ → ℤ := fun k =>
    if k < m then
      (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    else if k = m then c₀ else 0
  change (∑ j ∈ range (cut - 2), (δ j + 2 * δ (j + 1) + δ (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
    (δ (cut - 2) + 2 * δ (cut - 1) + eG cut) * ((2 * m - 2).choose (cut - 2) : ℤ) +
    (δ (cut - 1) + 2 * eG cut + eG (cut + 1)) * ((2 * m - 2).choose (cut - 1) : ℤ) +
    (∑ j ∈ Ico cut m, q j * ((2 * m - 2).choose j : ℤ)) = 0 at hbal4
  change ∀ k ∈ Ico cut m, (p (m - k) + eG k).natAbs ≤ 2 at hmid_cap
  change (∑ k ∈ range cut, (d k).natAbs) + (∑ k ∈ Ico cut m, (p (m - k) + eG k).natAbs) +
    c₀.natAbs ≤ width + 2 at htot_cost
  let Q : ℕ → ℤ := fun j =>
    if j < cut - 2 then δ j + 2 * δ (j + 1) + δ (j + 2)
    else if j = cut - 2 then δ (cut - 2) + 2 * δ (cut - 1) + eG cut
    else if j = cut - 1 then δ (cut - 1) + 2 * eG cut + eG (cut + 1)
    else q j
  let E : ℕ → ℤ := fun k =>
    if k < m then
      (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * Q j)) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    else if k = m then c₀ else 0
  obtain ⟨hfuse_sum, hE_low, hE_high⟩ := (h1 m hm4).1 δ q c₀
  change (∑ j ∈ range (cut - 2), (δ j + 2 * δ (j + 1) + δ (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
    (δ (cut - 2) + 2 * δ (cut - 1) + eG cut) * ((2 * m - 2).choose (cut - 2) : ℤ) +
    (δ (cut - 1) + 2 * eG cut + eG (cut + 1)) * ((2 * m - 2).choose (cut - 1) : ℤ) +
    (∑ j ∈ Ico cut m, q j * ((2 * m - 2).choose j : ℤ)) =
    ∑ j ∈ range m, Q j * ((2 * m - 2).choose j : ℤ) at hfuse_sum
  change ∀ k < cut, E k = δ k at hE_low
  change ∀ k ∈ Ico cut (m + 1), E k = eG k at hE_high
  have hQ_bal : ∑ j ∈ range m, Q j * ((2 * m - 2).choose j : ℤ) = 0 := by
    linarith [hbal4, hfuse_sum]
  have hw_E_cap : ∀ k < m, (p (m - k) + E k).natAbs ≤ 2 := by
    intro k hk
    by_cases hkc : k < cut
    · have hEk : p (m - k) + E k = d k := by
        rw [hE_low k hkc]
        dsimp only [δ]
        ring
      rw [hEk]
      exact hd_cap k hkc
    · have hk_mem : k ∈ Ico cut m := by rw [mem_Ico]; omega
      have hk_mem1 : k ∈ Ico cut (m + 1) := by rw [mem_Ico]; omega
      rw [hE_high k hk_mem1]
      exact hmid_cap k hk_mem
  obtain ⟨hQ_pde, _⟩ := (h1 m hm4).2 Q c₀
  change ∀ j < m, E j + 2 * E (j + 1) + E (j + 2) + (if j + 2 = m then c₀ else 0) = Q j at hQ_pde
  have hEm : E m = c₀ := by
    dsimp only [E]
    rw [if_neg (by omega), if_pos rfl]
  have hEm1 : E (m + 1) = 0 := by
    dsimp only [E]
    rw [if_neg (by omega), if_neg (by omega)]
  have hQ_all_cap : ∀ j < m, (Q j).natAbs ≤ if j + 1 = m then 5 else 10 := by
    intro j hj
    rw [← hQ_pde j hj]
    exact helmholtz_cap m E c₀ hc₀_abs hEm hEm1 hw_E_cap j hj
  let q_top : ℤ := Q (m - 1)
  let V : ℕ → ℤ := fun r => Q r + if r + 1 = m - 1 then 2 * Q (m - 1) else Q (r + 1)
  have hqt_abs : q_top.natAbs ≤ 5 := by
    have h := hQ_all_cap (m - 1) (by omega)
    simpa only [show m - 1 + 1 = m by omega, ↓reduceIte] using h
  have hV_abs : ∀ r < m - 1, (V r).natAbs ≤ 20 := by
    intro r hr
    dsimp only [V]
    by_cases hrm : r + 1 = m - 1
    · rw [if_pos hrm]
      have h0 := hQ_all_cap r (by omega)
      rw [if_neg (by omega : r + 1 ≠ m)] at h0
      change (Q (m - 1)).natAbs ≤ 5 at hqt_abs
      omega
    · rw [if_neg hrm]
      have h0 := hQ_all_cap r (by omega)
      have h1_cap := hQ_all_cap (r + 1) (by omega)
      rw [if_neg (by omega : r + 1 ≠ m)] at h0
      rw [if_neg (by omega : r + 1 + 1 ≠ m)] at h1_cap
      omega
  have hpush2 := (h2 m hm4).1 Q
  have hV_bal : ∑ r ∈ range (m - 1), V r * ((2 * m - 3).choose r : ℤ) = 0 := by
    dsimp only [V]
    linarith [hQ_bal, hpush2]
  let Q_rec : ℕ → ℤ := fun j =>
    if j < m - 1 then
      (∑ r ∈ Ico j (m - 1), (-1 : ℤ) ^ (r - j) * V r) + (-1 : ℤ) ^ (m - 1 - j) * (2 * q_top)
    else if j = m - 1 then q_top else 0
  have hQ_rec_eq : ∀ j ≤ m - 1, Q_rec j = Q j := (h2 m hm4).2.2 Q
  have hcoll3 := h3 m hm4 V q_top c₀
  let E₃ : ℕ → ℤ := fun k =>
    (∑ r ∈ Ico k (m - 1),
      (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r)) +
      (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
      (-1 : ℤ) ^ (m - k) * (2 * c₀)
  have hE₃_eq_E : ∀ k < m, E₃ k = E k := by
    intro k hk
    have hc := hcoll3 k hk
    dsimp only at hc
    change (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * Q_rec j)) +
      (-1 : ℤ) ^ (m - k) * (2 * c₀) = E₃ k at hc
    rw [← hc]
    dsimp only [E]
    rw [if_pos hk]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m - 1 := by have := (mem_Ico.mp hj).2; omega
    rw [hQ_rec_eq j hjm]
  refine ⟨V, q_top, c₀, hc₀_abs, hqt_abs, hV_abs, hV_bal, ?_, ?_⟩
  · intro k hk
    change (p (m - k) + E₃ k).natAbs ≤ 2
    rw [hE₃_eq_E k hk]
    exact hw_E_cap k hk
  · change (∑ k ∈ range m, (p (m - k) + E₃ k).natAbs) + c₀.natAbs ≤ width + 2
    have hsum_eq : (∑ k ∈ range m, (p (m - k) + E₃ k).natAbs) =
        (∑ k ∈ range cut, (d k).natAbs) + (∑ k ∈ Ico cut m, (p (m - k) + eG k).natAbs) := by
      have hcongr : (∑ k ∈ range m, (p (m - k) + E₃ k).natAbs) =
          ∑ k ∈ range m, (p (m - k) + E k).natAbs := by
        apply sum_congr rfl
        intro k hk
        rw [hE₃_eq_E k (mem_range.mp hk)]
      rw [hcongr, ← Finset.sum_range_add_sum_Ico (fun k => (p (m - k) + E k).natAbs) hcut_le]
      congr 1
      · apply sum_congr rfl
        intro k hk
        have hkc : k < cut := mem_range.mp hk
        have hpe : p (m - k) + E k = d k := by
          rw [hE_low k hkc]
          dsimp only [δ]
          ring
        rw [hpe]
      · apply sum_congr rfl
        intro k hk
        have hk1 : k ∈ Ico cut (m + 1) := by
          have := mem_Ico.mp hk
          rw [mem_Ico]
          omega
        rw [hE_high k hk1]
    rw [hsum_eq]
    exact htot_cost

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m hm
  have hm4 : 4 ≤ m := by omega
  let cut := m / 3 + 1
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  have hcut_le : cut ≤ m := by dsimp [cut]; omega
  obtain ⟨V, q_top, c₀, hc₀_abs, _, _, hV_bal, hcap3, hcost3⟩ := h4 m hm
  let E₃ : ℕ → ℤ := fun k =>
    (∑ r ∈ Ico k (m - 1),
      (-1 : ℤ) ^ (r - k) * ((((r - k + 1) * (r - k + 2) / 2 : ℕ) : ℤ) * V r)) +
      (-1 : ℤ) ^ (m - 1 - k) * (((m - k : ℕ) : ℤ) ^ 2 * q_top) +
      (-1 : ℤ) ^ (m - k) * (2 * c₀)
  change ∀ k < m, (p (m - k) + E₃ k).natAbs ≤ 2 at hcap3
  change (∑ k ∈ range m, (p (m - k) + E₃ k).natAbs) + c₀.natAbs ≤ width + 2 at hcost3
  let Q : ℕ → ℤ := fun j =>
    if j < m - 1 then
      (∑ r ∈ Ico j (m - 1), (-1 : ℤ) ^ (r - j) * V r) + (-1 : ℤ) ^ (m - 1 - j) * (2 * q_top)
    else if j = m - 1 then q_top else 0
  let E : ℕ → ℤ := fun k =>
    if k < m then
      (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * Q j)) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    else if k = m then c₀ else 0
  have hcoll3 := h3 m hm4 V q_top c₀
  have hE_eq_E₃ : ∀ k < m, E k = E₃ k := by
    intro k hk
    have hc := hcoll3 k hk
    dsimp only at hc
    dsimp only [E]
    rw [if_pos hk]
    exact hc
  have hw_E_cap : ∀ k < m, (p (m - k) + E k).natAbs ≤ 2 := by
    intro k hk
    rw [hE_eq_E₃ k hk]
    exact hcap3 k hk
  obtain ⟨hQ_pde, hseam_sum⟩ := (h1 m hm4).2 Q c₀
  change ∀ j < m, E j + 2 * E (j + 1) + E (j + 2) + (if j + 2 = m then c₀ else 0) = Q j at hQ_pde
  change (∑ j ∈ range (cut - 2), (E j + 2 * E (j + 1) + E (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
    (E (cut - 2) + 2 * E (cut - 1) + E cut) * ((2 * m - 2).choose (cut - 2) : ℤ) +
    (E (cut - 1) + 2 * E cut + E (cut + 1)) * ((2 * m - 2).choose (cut - 1) : ℤ) +
    (∑ j ∈ Ico cut m, Q j * ((2 * m - 2).choose j : ℤ)) =
    ∑ j ∈ range m, Q j * ((2 * m - 2).choose j : ℤ) at hseam_sum
  have hEm : E m = c₀ := by
    dsimp only [E]
    rw [if_neg (by omega), if_pos rfl]
  have hEm1 : E (m + 1) = 0 := by
    dsimp only [E]
    rw [if_neg (by omega), if_neg (by omega)]
  have hQ_cap : ∀ j ∈ Ico cut m, (Q j).natAbs ≤ if j + 1 = m then 5 else 10 := by
    intro j hj
    have hjm : j < m := (mem_Ico.mp hj).2
    rw [← hQ_pde j hjm]
    exact helmholtz_cap m E c₀ hc₀_abs hEm hEm1 hw_E_cap j hjm
  have hpush2 := (h2 m hm4).1 Q
  obtain ⟨hQ_m1, hQ_adj⟩ := (h2 m hm4).2.1 V q_top
  change Q (m - 1) = q_top at hQ_m1
  change ∀ r < m - 1, Q r + (if r + 1 = m - 1 then 2 * q_top else Q (r + 1)) = V r at hQ_adj
  have hpush_V :
      (∑ r ∈ range (m - 1),
        (Q r + if r + 1 = m - 1 then 2 * Q (m - 1) else Q (r + 1)) *
          ((2 * m - 3).choose r : ℤ)) =
      ∑ r ∈ range (m - 1), V r * ((2 * m - 3).choose r : ℤ) := by
    apply sum_congr rfl
    intro r hr
    have hrm : r < m - 1 := mem_range.mp hr
    rw [hQ_m1, hQ_adj r hrm]
  have hQ_bal : ∑ j ∈ range m, Q j * ((2 * m - 2).choose j : ℤ) = 0 := by
    linarith [hpush2, hpush_V, hV_bal]
  let d : ℕ → ℤ := fun k => p (m - k) + E k
  have hd_cap : ∀ k < cut, (d k).natAbs ≤ 2 := by
    intro k hk
    exact hw_E_cap k (by omega)
  have hδ_eq : ∀ k : ℕ, d k - p (m - k) = E k := by
    intro k
    dsimp only [d]
    ring
  have hbal_parent :
      (∑ j ∈ range (cut - 2),
        ((d j - p (m - j)) + 2 * (d (j + 1) - p (m - (j + 1))) + (d (j + 2) - p (m - (j + 2)))) *
          ((2 * m - 2).choose j : ℤ)) +
      ((d (cut - 2) - p (m - (cut - 2))) + 2 * (d (cut - 1) - p (m - (cut - 1))) + E cut) *
        ((2 * m - 2).choose (cut - 2) : ℤ) +
      ((d (cut - 1) - p (m - (cut - 1))) + 2 * E cut + E (cut + 1)) *
        ((2 * m - 2).choose (cut - 1) : ℤ) +
      (∑ j ∈ Ico cut m, Q j * ((2 * m - 2).choose j : ℤ)) = 0 := by
    simp_rw [hδ_eq]
    linarith [hseam_sum, hQ_bal]
  refine ⟨d, Q, c₀, hc₀_abs, hd_cap, hQ_cap, hbal_parent, ?_, ?_⟩
  · intro k hk
    exact hw_E_cap k (mem_Ico.mp hk).2
  · change (∑ k ∈ range cut, (d k).natAbs) + (∑ k ∈ Ico cut m, (p (m - k) + E k).natAbs) +
      c₀.natAbs ≤ width + 2
    have hsplit : (∑ k ∈ range cut, (d k).natAbs) + (∑ k ∈ Ico cut m, (p (m - k) + E k).natAbs) =
        ∑ k ∈ range m, (p (m - k) + E₃ k).natAbs := by
      dsimp only [d]
      rw [Finset.sum_range_add_sum_Ico (fun k => (p (m - k) + E k).natAbs) hcut_le]
      apply sum_congr rfl
      intro k hk
      rw [hE_eq_E₃ k (mem_range.mp hk)]
    rw [hsplit]
    exact hcost3

end OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1
