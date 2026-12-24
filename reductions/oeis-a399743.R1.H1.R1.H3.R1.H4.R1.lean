import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1

open Finset

private theorem e_adj_u (m : ℕ) (u₀ : ℕ → ℤ) (c₀ : ℤ) :
    let e₀ := fun k : ℕ =>
      if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u₀ r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    ∀ k < m, e₀ k + (if k + 1 = m then 2 * c₀ else e₀ (k + 1)) = u₀ k := by
  intro e₀ k hk
  by_cases hkm : k + 1 = m
  · have hsing : Ico k m = {k} := by
      ext x
      simp only [mem_Ico, mem_singleton]
      omega
    have hek : e₀ k = u₀ k - 2 * c₀ := by
      dsimp only [e₀]
      rw [if_pos hk, hsing, sum_singleton, show m - k = 1 by omega]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
      ring
    rw [if_pos hkm, hek]
    ring
  · have hk1 : k + 1 < m := by omega
    have htail : (∑ r ∈ Ico (k + 1) m, (-1 : ℤ) ^ (r - k) * u₀ r) =
        - (∑ r ∈ Ico (k + 1) m, (-1 : ℤ) ^ (r - (k + 1)) * u₀ r) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro r hr
      have hrk : k + 1 ≤ r := (mem_Ico.mp hr).1
      rw [show r - k = (r - (k + 1)) + 1 by omega, pow_succ]
      ring
    have hek : e₀ k = u₀ k + (∑ r ∈ Ico (k + 1) m, (-1 : ℤ) ^ (r - k) * u₀ r) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀) := by
      dsimp only [e₀]
      rw [if_pos hk, Finset.sum_eq_sum_Ico_succ_bot hk]
      simp only [Nat.sub_self, pow_zero, one_mul]
    have hek1 : e₀ (k + 1) = (∑ r ∈ Ico (k + 1) m, (-1 : ℤ) ^ (r - (k + 1)) * u₀ r) +
        (-1 : ℤ) ^ (m - (k + 1)) * (2 * c₀) := by
      dsimp only [e₀]
      rw [if_pos hk1]
    have hpow : (-1 : ℤ) ^ (m - k) * (2 * c₀) = - ((-1 : ℤ) ^ (m - (k + 1)) * (2 * c₀)) := by
      rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]
      ring
    rw [if_neg hkm, hek, htail, hpow, hek1]
    ring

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

def H1 : Prop := ∀ m : ℕ, 4 ≤ m →
  let cut := m / 3 + 1
  ∀ δ : ℕ → ℤ,
    (∑ k ∈ range cut, δ k * ((2 * m).choose k : ℤ)) =
      (∑ j ∈ range (cut - 2), (δ j + 2 * δ (j + 1) + δ (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
        (δ (cut - 2) + 2 * δ (cut - 1)) * ((2 * m - 2).choose (cut - 2) : ℤ) +
        δ (cut - 1) * ((2 * m - 2).choose (cut - 1) : ℤ)

def H2 : Prop := ∀ m : ℕ, 4 ≤ m →
  let cut := m / 3 + 1
  (∀ (q : ℕ → ℤ) (c₀ : ℤ),
    let u := fun r : ℕ => ∑ j ∈ Ico r m, (-1 : ℤ) ^ (j - r) * q j
    let eG := fun k : ℕ =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    u cut = eG cut + eG (cut + 1) ∧
    ∀ k ≤ m,
      (if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
       else if k = m then c₀ else 0) = eG k) ∧
  (∀ u₀ : ℕ → ℤ,
    let q := fun j : ℕ => if j + 1 = m then u₀ (m - 1) else u₀ j + u₀ (j + 1)
    ∀ r < m, (∑ j ∈ Ico r m, (-1 : ℤ) ^ (j - r) * q j) = u₀ r)

def H3 : Prop := ∀ m : ℕ, 4 ≤ m →
  let cut := m / 3 + 1
  ∀ (q : ℕ → ℤ) (e_cut : ℤ),
    let u := fun r : ℕ => ∑ j ∈ Ico r m, (-1 : ℤ) ^ (j - r) * q j
    e_cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
      (∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ)) =
      e_cut * ((2 * m - 2).choose (cut - 2) : ℤ) +
        (e_cut + u cut) * ((2 * m - 2).choose (cut - 1) : ℤ) +
        (∑ j ∈ Ico cut m, q j * ((2 * m - 2).choose j : ℤ))

def H4 : Prop := ∀ m : ℕ, ((94 ≤ m ∧ m ≤ 96) ∨ 103 ≤ m) →
  let cut := m / 3 + 1
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  ∃ (d q : ℕ → ℤ) (c₀ : ℤ),
    c₀.natAbs ≤ 1 ∧
    (∀ k < cut, (d k).natAbs ≤ 2) ∧
    (∀ j ∈ Ico cut m, (q j).natAbs ≤ if j + 1 = m then 5 else 10) ∧
    let δ := fun k : ℕ => d k - p (m - k)
    let eG := fun k : ℕ =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    (∑ j ∈ range (cut - 2), (δ j + 2 * δ (j + 1) + δ (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
      (δ (cut - 2) + 2 * δ (cut - 1) + eG cut) * ((2 * m - 2).choose (cut - 2) : ℤ) +
      (δ (cut - 1) + 2 * eG cut + eG (cut + 1)) * ((2 * m - 2).choose (cut - 1) : ℤ) +
      (∑ j ∈ Ico cut m, q j * ((2 * m - 2).choose j : ℤ)) = 0 ∧
    (∀ k ∈ Ico cut m, (p (m - k) + eG k).natAbs ≤ 2) ∧
    (∑ k ∈ range cut, (d k).natAbs) + (∑ k ∈ Ico cut m, (p (m - k) + eG k).natAbs) + c₀.natAbs ≤ width + 2

theorem unified_curvature_necessary (h1 : H1) (h2 : H2) (h3 : H3)
    (hall : OMA.R_oeis_a399743_R1_H1_R1_H3_R1.H4) : H4 := by
  intro m hm
  have hm4 : 4 ≤ m := by omega
  let cut := m / 3 + 1
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  have hcut_le : cut ≤ m := by dsimp [cut]; omega
  obtain ⟨d, u₀, c₀, hc₀_abs, hd_cap, hbal, hmid_cap, htot_cost⟩ := hall m hm
  let e₀ := fun k : ℕ =>
    if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u₀ r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
    else if k = m then c₀ else 0
  change (∑ k ∈ range cut, (d k - p (m - k)) * ((2 * m).choose k : ℤ)) +
    e₀ cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
    (∑ k ∈ Ico cut m, u₀ k * ((2 * m - 1).choose k : ℤ)) = 0 at hbal
  change ∀ k ∈ Ico cut m, (p (m - k) + e₀ k).natAbs ≤ 2 at hmid_cap
  change (∑ k ∈ range cut, (d k).natAbs) + (∑ k ∈ Ico cut m, (p (m - k) + e₀ k).natAbs) +
    c₀.natAbs ≤ width + 2 at htot_cost
  let q : ℕ → ℤ := fun j => if j + 1 = m then u₀ (m - 1) else u₀ j + u₀ (j + 1)
  let u : ℕ → ℤ := fun r => ∑ j ∈ Ico r m, (-1 : ℤ) ^ (j - r) * q j
  let eG : ℕ → ℤ := fun k =>
    if k < m then
      (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    else if k = m then c₀ else 0
  have hu_eq : ∀ r < m, u r = u₀ r := (h2 m hm4).2 u₀
  obtain ⟨hseam, he_collapse⟩ := (h2 m hm4).1 q c₀
  change u cut = eG cut + eG (cut + 1) at hseam
  change ∀ k ≤ m,
    (if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
     else if k = m then c₀ else 0) = eG k at he_collapse
  have he₀_eq_eG : ∀ k ≤ m, e₀ k = eG k := by
    intro k hk
    rw [← he_collapse k hk]
    dsimp only [e₀]
    by_cases hkm : k < m
    · rw [if_pos hkm, if_pos hkm]
      congr 1
      apply sum_congr rfl
      intro r hr
      rw [hu_eq r (mem_Ico.mp hr).2]
    · rw [if_neg hkm, if_neg hkm]
  have hadj := e_adj_u m u₀ c₀
  change ∀ k < m, e₀ k + (if k + 1 = m then 2 * c₀ else e₀ (k + 1)) = u₀ k at hadj
  have hq_cap : ∀ j ∈ Ico cut m, (q j).natAbs ≤ if j + 1 = m then 5 else 10 := by
    intro j hj
    obtain ⟨hj_lo, hj_lt⟩ := mem_Ico.mp hj
    by_cases hjm1 : j + 1 = m
    · rw [if_pos hjm1]
      have hm1_mem : m - 1 ∈ Ico cut m := by
        rw [mem_Ico]
        dsimp [cut] at hj_lo ⊢
        omega
      have hc1 := hmid_cap (m - 1) hm1_mem
      rw [show m - (m - 1) = 1 by omega] at hc1
      have hp1 : p 1 = 1 := by decide
      rw [hp1] at hc1
      have hu_m1 : u₀ (m - 1) = e₀ (m - 1) + 2 * c₀ := by
        have h := hadj (m - 1) (by omega)
        simpa only [show m - 1 + 1 = m by omega, ↓reduceIte] using h.symm
      dsimp only [q]
      rw [if_pos hjm1, hu_m1]
      omega
    · rw [if_neg hjm1]
      dsimp only [q]
      rw [if_neg hjm1]
      by_cases hjm2 : j + 2 = m
      · have hj_eq : j = m - 2 := by omega
        have hj1_eq : j + 1 = m - 1 := by omega
        have hm2_mem : m - 2 ∈ Ico cut m := by rw [← hj_eq]; exact hj
        have hm1_mem : m - 1 ∈ Ico cut m := by
          rw [mem_Ico]
          omega
        have hc2 := hmid_cap (m - 2) hm2_mem
        have hc1 := hmid_cap (m - 1) hm1_mem
        rw [show m - (m - 2) = 2 by omega] at hc2
        rw [show m - (m - 1) = 1 by omega] at hc1
        have hp2 : p 2 = -1 := by decide
        have hp1 : p 1 = 1 := by decide
        rw [hp2] at hc2
        rw [hp1] at hc1
        have hu2 : u₀ j = e₀ (m - 2) + e₀ (m - 1) := by
          have h := hadj j hj_lt
          rw [if_neg hjm1, hj1_eq] at h
          rw [hj_eq] at h ⊢
          exact h.symm
        have hu1 : u₀ (j + 1) = e₀ (m - 1) + 2 * c₀ := by
          have h := hadj (j + 1) (by omega)
          rw [show j + 1 + 1 = j + 2 by omega, if_pos hjm2] at h
          rw [hj1_eq] at h ⊢
          exact h.symm
        rw [hu2, hu1]
        omega
      · have hj2_lt : j + 2 < m := by omega
        have hj1_mem : j + 1 ∈ Ico cut m := by rw [mem_Ico]; omega
        have hj2_mem : j + 2 ∈ Ico cut m := by rw [mem_Ico]; omega
        have hc0 := hmid_cap j hj
        have hc1 := hmid_cap (j + 1) hj1_mem
        have hc2 := hmid_cap (j + 2) hj2_mem
        have hu0 : u₀ j = e₀ j + e₀ (j + 1) := by
          have h := hadj j hj_lt
          rw [if_neg hjm1] at h
          exact h.symm
        have hu1 : u₀ (j + 1) = e₀ (j + 1) + e₀ (j + 2) := by
          have h := hadj (j + 1) (by omega)
          rw [show j + 1 + 1 = j + 2 by omega, if_neg hjm2] at h
          exact h.symm
        let s : ℕ := m - (j + 1)
        have hs1 : 1 ≤ s := by dsimp [s]; omega
        have hlap : (p (s + 1) + 2 * p s + p (s - 1)).natAbs ≤ 2 := p_laplacian_bound s hs1
        have hs_a : m - j = s + 1 := by dsimp [s]; omega
        have hs_b : m - (j + 1) = s := rfl
        have hs_c : m - (j + 2) = s - 1 := by dsimp [s]; omega
        rw [hs_a] at hc0
        rw [hs_b] at hc1
        rw [hs_c] at hc2
        rw [hu0, hu1]
        omega
  let δ : ℕ → ℤ := fun k => d k - p (m - k)
  have houter := h1 m hm4 δ
  change (∑ k ∈ range cut, δ k * ((2 * m).choose k : ℤ)) =
    (∑ j ∈ range (cut - 2), (δ j + 2 * δ (j + 1) + δ (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
      (δ (cut - 2) + 2 * δ (cut - 1)) * ((2 * m - 2).choose (cut - 2) : ℤ) +
      δ (cut - 1) * ((2 * m - 2).choose (cut - 1) : ℤ) at houter
  have hcentral := h3 m hm4 q (eG cut)
  change eG cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
      (∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ)) =
    eG cut * ((2 * m - 2).choose (cut - 2) : ℤ) +
      (eG cut + u cut) * ((2 * m - 2).choose (cut - 1) : ℤ) +
      (∑ j ∈ Ico cut m, q j * ((2 * m - 2).choose j : ℤ)) at hcentral
  have hu_sum_eq : (∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ)) =
      ∑ k ∈ Ico cut m, u₀ k * ((2 * m - 1).choose k : ℤ) := by
    apply sum_congr rfl
    intro k hk
    rw [hu_eq k (mem_Ico.mp hk).2]
  have he_cut_eq : e₀ cut = eG cut := he₀_eq_eG cut hcut_le
  have hseam_mul :
      (δ (cut - 1) + 2 * eG cut + eG (cut + 1)) * ((2 * m - 2).choose (cut - 1) : ℤ) =
        δ (cut - 1) * ((2 * m - 2).choose (cut - 1) : ℤ) +
          (eG cut + u cut) * ((2 * m - 2).choose (cut - 1) : ℤ) := by
    rw [hseam]
    ring
  have hseam2_mul :
      (δ (cut - 2) + 2 * δ (cut - 1) + eG cut) * ((2 * m - 2).choose (cut - 2) : ℤ) =
        (δ (cut - 2) + 2 * δ (cut - 1)) * ((2 * m - 2).choose (cut - 2) : ℤ) +
          eG cut * ((2 * m - 2).choose (cut - 2) : ℤ) := by
    ring
  have hbal_new :
      (∑ j ∈ range (cut - 2), (δ j + 2 * δ (j + 1) + δ (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
        (δ (cut - 2) + 2 * δ (cut - 1) + eG cut) * ((2 * m - 2).choose (cut - 2) : ℤ) +
        (δ (cut - 1) + 2 * eG cut + eG (cut + 1)) * ((2 * m - 2).choose (cut - 1) : ℤ) +
        (∑ j ∈ Ico cut m, q j * ((2 * m - 2).choose j : ℤ)) = 0 := by
    change (∑ k ∈ range cut, δ k * ((2 * m).choose k : ℤ)) +
      e₀ cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
      (∑ k ∈ Ico cut m, u₀ k * ((2 * m - 1).choose k : ℤ)) = 0 at hbal
    rw [he_cut_eq, ← hu_sum_eq] at hbal
    linarith [hbal, houter, hcentral, hseam_mul, hseam2_mul]
  refine ⟨d, q, c₀, hc₀_abs, hd_cap, hq_cap, hbal_new, ?_, ?_⟩
  · intro k hk
    change (p (m - k) + eG k).natAbs ≤ 2
    rw [← he₀_eq_eG k (by have := (mem_Ico.mp hk).2; omega)]
    exact hmid_cap k hk
  · change (∑ k ∈ range cut, (d k).natAbs) +
      (∑ k ∈ Ico cut m, (p (m - k) + eG k).natAbs) + c₀.natAbs ≤ width + 2
    have hmid_cost_eq : (∑ k ∈ Ico cut m, (p (m - k) + eG k).natAbs) =
        ∑ k ∈ Ico cut m, (p (m - k) + e₀ k).natAbs := by
      apply sum_congr rfl
      intro k hk
      rw [he₀_eq_eG k (by have := (mem_Ico.mp hk).2; omega)]
    rw [hmid_cost_eq]
    exact htot_cost

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399743_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 m hm
  have hm4 : 4 ≤ m := by omega
  let cut := m / 3 + 1
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  have hcut_le : cut ≤ m := by dsimp [cut]; omega
  obtain ⟨d, q, c₀, hc₀_abs, hd_cap, _, hbal_new, hmid_cap, htot_cost⟩ := h4 m hm
  let δ : ℕ → ℤ := fun k => d k - p (m - k)
  let u : ℕ → ℤ := fun r => ∑ j ∈ Ico r m, (-1 : ℤ) ^ (j - r) * q j
  let eG : ℕ → ℤ := fun k =>
    if k < m then
      (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    else if k = m then c₀ else 0
  let e : ℕ → ℤ := fun k =>
    if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
    else if k = m then c₀ else 0
  change (∑ j ∈ range (cut - 2), (δ j + 2 * δ (j + 1) + δ (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
    (δ (cut - 2) + 2 * δ (cut - 1) + eG cut) * ((2 * m - 2).choose (cut - 2) : ℤ) +
    (δ (cut - 1) + 2 * eG cut + eG (cut + 1)) * ((2 * m - 2).choose (cut - 1) : ℤ) +
    (∑ j ∈ Ico cut m, q j * ((2 * m - 2).choose j : ℤ)) = 0 at hbal_new
  change ∀ k ∈ Ico cut m, (p (m - k) + eG k).natAbs ≤ 2 at hmid_cap
  change (∑ k ∈ range cut, (d k).natAbs) + (∑ k ∈ Ico cut m, (p (m - k) + eG k).natAbs) +
    c₀.natAbs ≤ width + 2 at htot_cost
  obtain ⟨hseam, he_collapse⟩ := (h2 m hm4).1 q c₀
  change u cut = eG cut + eG (cut + 1) at hseam
  change ∀ k ≤ m, e k = eG k at he_collapse
  have houter := h1 m hm4 δ
  change (∑ k ∈ range cut, δ k * ((2 * m).choose k : ℤ)) =
    (∑ j ∈ range (cut - 2), (δ j + 2 * δ (j + 1) + δ (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
      (δ (cut - 2) + 2 * δ (cut - 1)) * ((2 * m - 2).choose (cut - 2) : ℤ) +
      δ (cut - 1) * ((2 * m - 2).choose (cut - 1) : ℤ) at houter
  have hcentral := h3 m hm4 q (eG cut)
  change eG cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
      (∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ)) =
    eG cut * ((2 * m - 2).choose (cut - 2) : ℤ) +
      (eG cut + u cut) * ((2 * m - 2).choose (cut - 1) : ℤ) +
      (∑ j ∈ Ico cut m, q j * ((2 * m - 2).choose j : ℤ)) at hcentral
  have he_cut : e cut = eG cut := he_collapse cut hcut_le
  have hseam_mul :
      (δ (cut - 1) + 2 * eG cut + eG (cut + 1)) * ((2 * m - 2).choose (cut - 1) : ℤ) =
        δ (cut - 1) * ((2 * m - 2).choose (cut - 1) : ℤ) +
          (eG cut + u cut) * ((2 * m - 2).choose (cut - 1) : ℤ) := by
    rw [hseam]
    ring
  have hseam2_mul :
      (δ (cut - 2) + 2 * δ (cut - 1) + eG cut) * ((2 * m - 2).choose (cut - 2) : ℤ) =
        (δ (cut - 2) + 2 * δ (cut - 1)) * ((2 * m - 2).choose (cut - 2) : ℤ) +
          eG cut * ((2 * m - 2).choose (cut - 2) : ℤ) := by
    ring
  have hbal :
      (∑ k ∈ range cut, (d k - p (m - k)) * ((2 * m).choose k : ℤ)) +
        e cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
        (∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ)) = 0 := by
    change (∑ k ∈ range cut, δ k * ((2 * m).choose k : ℤ)) +
      e cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
      (∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ)) = 0
    rw [he_cut]
    linarith [hbal_new, houter, hcentral, hseam_mul, hseam2_mul]
  refine ⟨d, u, c₀, hc₀_abs, hd_cap, hbal, ?_, ?_⟩
  · intro k hk
    change (p (m - k) + e k).natAbs ≤ 2
    rw [he_collapse k (by have := (mem_Ico.mp hk).2; omega)]
    exact hmid_cap k hk
  · change (∑ k ∈ range cut, (d k).natAbs) +
      (∑ k ∈ Ico cut m, (p (m - k) + e k).natAbs) + c₀.natAbs ≤ width + 2
    have hmid_cost_eq : (∑ k ∈ Ico cut m, (p (m - k) + e k).natAbs) =
        ∑ k ∈ Ico cut m, (p (m - k) + eG k).natAbs := by
      apply sum_congr rfl
      intro k hk
      rw [he_collapse k (by have := (mem_Ico.mp hk).2; omega)]
    rw [hmid_cost_eq]
    exact htot_cost

end OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1
