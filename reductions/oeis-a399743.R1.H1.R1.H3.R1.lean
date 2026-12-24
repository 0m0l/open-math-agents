import OMAReductions.R_oeis_a399743_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_oeis_a399743_R1_H1_R1_H3_R1

open Finset

private theorem fin_width_sum_eq_ico {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (cut m : ℕ) :
    (∑ i : Fin (m + 1 - cut), f (cut + i.val)) = ∑ k ∈ Ico cut (m + 1), f k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (cut + j)) (m + 1 - cut),
    ← Finset.sum_Ico_eq_sum_range f cut (m + 1)]

def H1 : Prop := ∀ (m : ℕ) (target : ℤ) (B : ℕ),
  let cut := (2 * m + 1) / 6 + 1
  let s := (List.range cut).foldr (fun k (s : ℤ × List ℤ) =>
    let w : ℤ := (2 * m).choose k
    let q := (2 * s.1 + w) / (2 * w)
    (s.1 - q * w, q :: s.2)) (target, [])
  ((∀ k < cut, (s.2[k]?.getD 0).natAbs ≤ 2) ∧
    (∑ k ∈ range cut, (s.2[k]?.getD 0).natAbs) ≤ B) ↔
  (∃ d : ℕ → ℤ,
    (∀ k < cut, (d k).natAbs ≤ 2) ∧
    (∑ k ∈ range cut, d k * ((2 * m).choose k : ℤ)) = target ∧
    (∑ k ∈ range cut, (d k).natAbs) ≤ B)

def H2 : Prop := ∀ m : ℕ,
  let cut := m / 3 + 1
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  (2 * m + 1) / 6 + 1 = cut ∧
  m + 1 - cut = (2 * m + 2) / 3 ∧
  p 0 = 0 ∧
  (∀ t : ℕ, (p t).natAbs ≤ 1) ∧
  (Nat.fib (2 * m) : ℤ) =
    (∑ k ∈ range cut, p (m - k) * ((2 * m).choose k : ℤ)) +
      (∑ k ∈ Ico cut (m + 1), p (m - k) * ((2 * m).choose k : ℤ))

def H3 : Prop := ∀ m : ℕ, 2 ≤ m →
  let cut := m / 3 + 1
  (∀ (u : ℕ → ℤ) (c₀ : ℤ),
    let e := fun k : ℕ =>
      if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    e m = c₀ ∧
    (∑ k ∈ Ico cut (m + 1), e k * ((2 * m).choose k : ℤ)) =
      e cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
        ∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ)) ∧
  (∀ e₀ : ℕ → ℤ,
    let c₀ := e₀ m
    let u := fun k : ℕ => e₀ k + if k + 1 = m then 2 * e₀ m else e₀ (k + 1)
    ∀ k ≤ m,
      (if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
       else if k = m then c₀ else 0) = e₀ k)

def H4 : Prop := ∀ m : ℕ, ((94 ≤ m ∧ m ≤ 96) ∨ 103 ≤ m) →
  let cut := m / 3 + 1
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  ∃ (d u : ℕ → ℤ) (c₀ : ℤ),
    c₀.natAbs ≤ 1 ∧
    (∀ k < cut, (d k).natAbs ≤ 2) ∧
    let e := fun k : ℕ =>
      if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    (∑ k ∈ range cut, (d k - p (m - k)) * ((2 * m).choose k : ℤ)) +
      e cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
      (∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ)) = 0 ∧
    (∀ k ∈ Ico cut m, (p (m - k) + e k).natAbs ≤ 2) ∧
    (∑ k ∈ range cut, (d k).natAbs) + (∑ k ∈ Ico cut m, (p (m - k) + e k).natAbs) + c₀.natAbs ≤ width + 2

theorem central_flux_necessary (h1 : H1) (h2 : H2) (h3 : H3)
    (hall : OMA.R_oeis_a399743_R1_H1_R1.H3) : H4 := by
  intro m hm
  have hm2 : 2 ≤ m := by omega
  let cut0 := (2 * m + 1) / 6 + 1
  let width0 := m + 1 - cut0
  let cut := m / 3 + 1
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  obtain ⟨hcut_eq, hwidth_eq, hp0, _, hfib_split⟩ := h2 m
  change cut0 = cut at hcut_eq
  change m + 1 - cut = width at hwidth_eq
  change p 0 = 0 at hp0
  change (Nat.fib (2 * m) : ℤ) =
    (∑ k ∈ range cut, p (m - k) * ((2 * m).choose k : ℤ)) +
      (∑ k ∈ Ico cut (m + 1), p (m - k) * ((2 * m).choose k : ℤ)) at hfib_split
  have hcut_le : cut ≤ m := by dsimp [cut]; omega
  obtain ⟨c, hlow_cap, hcenter_cap, hcost⟩ := hall m hm
  let target : ℤ := (Nat.fib (2 * m) : ℤ) - ∑ i : Fin width0, c i * ((2 * m).choose (cut0 + i.val) : ℤ)
  let s := (List.range cut0).foldr (fun k (s : ℤ × List ℤ) =>
    let w : ℤ := (2 * m).choose k
    let q := (2 * s.1 + w) / (2 * w)
    (s.1 - q * w, q :: s.2)) (target, [])
  change ∀ k < cut0, (s.2[k]?.getD 0).natAbs ≤ 2 at hlow_cap
  change (∑ k ∈ range cut0, (s.2[k]?.getD 0).natAbs) + (∑ i : Fin width0, (c i).natAbs) ≤
    (2 * m + 2) / 3 + 2 at hcost
  obtain ⟨d, hd_cap, hd_sum, hd_cost⟩ :=
    (h1 m target (∑ k ∈ range cut0, (s.2[k]?.getD 0).natAbs)).mp ⟨hlow_cap, le_rfl⟩
  let c_ext : ℕ → ℤ := fun k =>
    if h : k - cut0 < width0 then c ⟨k - cut0, h⟩ else 0
  have hc_ext_at (i : Fin width0) : c_ext (cut0 + i.val) = c i := by
    have hsub : cut0 + i.val - cut0 = i.val := by omega
    dsimp only [c_ext]
    rw [dif_pos (by omega : cut0 + i.val - cut0 < width0)]
    congr 1
    ext
    exact hsub
  have hc_ext_cap (k : ℕ) (hk_lo : cut ≤ k) (hk_hi : k ≤ m) :
      (c_ext k).natAbs ≤ if k = m then 1 else 2 := by
    have hlt : k - cut0 < width0 := by dsimp [width0]; omega
    let idx : Fin width0 := ⟨k - cut0, hlt⟩
    have hidx : cut0 + idx.val = k := by dsimp [idx]; omega
    have hc_idx := hcenter_cap idx
    rw [← hidx, hc_ext_at idx]
    exact hc_idx
  have hc_sum_ico : (∑ i : Fin width0, c i * ((2 * m).choose (cut0 + i.val) : ℤ)) =
      ∑ k ∈ Ico cut (m + 1), c_ext k * ((2 * m).choose k : ℤ) := by
    have hcongr : (∑ i : Fin width0, c i * ((2 * m).choose (cut0 + i.val) : ℤ)) =
        ∑ i : Fin width0, c_ext (cut0 + i.val) * ((2 * m).choose (cut0 + i.val) : ℤ) := by
      apply sum_congr rfl
      intro i _
      rw [hc_ext_at i]
    rw [hcongr]
    dsimp only [width0]
    rw [fin_width_sum_eq_ico (fun k => c_ext k * ((2 * m).choose k : ℤ)) cut0 m, hcut_eq]
  have hc_cost_ico : (∑ i : Fin width0, (c i).natAbs) =
      ∑ k ∈ Ico cut (m + 1), (c_ext k).natAbs := by
    have hcongr : (∑ i : Fin width0, (c i).natAbs) =
        ∑ i : Fin width0, (c_ext (cut0 + i.val)).natAbs := by
      apply sum_congr rfl
      intro i _
      rw [hc_ext_at i]
    rw [hcongr]
    dsimp only [width0]
    rw [fin_width_sum_eq_ico (fun k => (c_ext k).natAbs) cut0 m, hcut_eq]
  let e₀ : ℕ → ℤ := fun k => c_ext k - p (m - k)
  let c₀ : ℤ := e₀ m
  let u : ℕ → ℤ := fun k => e₀ k + if k + 1 = m then 2 * e₀ m else e₀ (k + 1)
  let e := fun k : ℕ =>
    if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
    else if k = m then c₀ else 0
  have hee : ∀ k ≤ m, e k = e₀ k := (h3 m hm2).2 e₀
  have hc₀_eq : c₀ = c_ext m := by
    dsimp only [c₀, e₀]
    rw [Nat.sub_self, hp0, sub_zero]
  have hc₀_abs : c₀.natAbs ≤ 1 := by
    rw [hc₀_eq]
    simpa only [↓reduceIte] using hc_ext_cap m hcut_le le_rfl
  have hd_cap_cut : ∀ k < cut, (d k).natAbs ≤ 2 := by
    intro k hk
    exact hd_cap k (by omega)
  have hpush : (∑ k ∈ Ico cut (m + 1), e k * ((2 * m).choose k : ℤ)) =
      e cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
        ∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ) :=
    ((h3 m hm2).1 u c₀).2
  have he_sum_eq : (∑ k ∈ Ico cut (m + 1), e k * ((2 * m).choose k : ℤ)) =
      (∑ k ∈ Ico cut (m + 1), c_ext k * ((2 * m).choose k : ℤ)) -
        (∑ k ∈ Ico cut (m + 1), p (m - k) * ((2 * m).choose k : ℤ)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have hkm : k ≤ m := by have := (mem_Ico.mp hk).2; omega
    rw [hee k hkm]
    dsimp only [e₀]
    ring
  have hd_diff_eq : (∑ k ∈ range cut, (d k - p (m - k)) * ((2 * m).choose k : ℤ)) =
      (∑ k ∈ range cut, d k * ((2 * m).choose k : ℤ)) -
        (∑ k ∈ range cut, p (m - k) * ((2 * m).choose k : ℤ)) := by
    simp_rw [sub_mul, sum_sub_distrib]
  have hd_sum0 : (∑ k ∈ range cut0, d k * ((2 * m).choose k : ℤ)) = target := hd_sum
  have hd_sum_cut : (∑ k ∈ range cut, d k * ((2 * m).choose k : ℤ)) = target := by
    rw [← hcut_eq]
    exact hd_sum0
  have hbal : (∑ k ∈ range cut, (d k - p (m - k)) * ((2 * m).choose k : ℤ)) +
      e cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
      (∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ)) = 0 := by
    dsimp only [target] at hd_sum_cut
    linarith [hpush, he_sum_eq, hd_diff_eq, hd_sum_cut, hc_sum_ico, hfib_split]
  refine ⟨d, u, c₀, hc₀_abs, hd_cap_cut, hbal, ?_, ?_⟩
  · intro k hk
    obtain ⟨hk_lo, hk_lt⟩ := mem_Ico.mp hk
    have hne : k ≠ m := by omega
    have hpe : p (m - k) + e k = c_ext k := by
      rw [hee k (by omega)]
      dsimp only [e₀]
      ring
    change (p (m - k) + e k).natAbs ≤ 2
    rw [hpe]
    simpa only [if_neg hne] using hc_ext_cap k hk_lo (by omega)
  · change (∑ k ∈ range cut, (d k).natAbs) +
      (∑ k ∈ Ico cut m, (p (m - k) + e k).natAbs) + c₀.natAbs ≤ width + 2
    have hico_split : (∑ k ∈ Ico cut (m + 1), (c_ext k).natAbs) =
        (∑ k ∈ Ico cut m, (p (m - k) + e k).natAbs) + c₀.natAbs := by
      rw [Finset.sum_Ico_succ_top hcut_le, ← hc₀_eq]
      congr 1
      apply sum_congr rfl
      intro k hk
      have hkm : k ≤ m := by have := (mem_Ico.mp hk).2; omega
      have hpe : c_ext k = p (m - k) + e k := by
        rw [hee k hkm]
        dsimp only [e₀]
        ring
      rw [hpe]
    have hd_cost0 : (∑ k ∈ range cut0, (d k).natAbs) ≤
        ∑ k ∈ range cut0, (s.2[k]?.getD 0).natAbs := hd_cost
    have hd_cost_cut : (∑ k ∈ range cut, (d k).natAbs) ≤
        ∑ k ∈ range cut0, (s.2[k]?.getD 0).natAbs := by
      rw [← hcut_eq]
      exact hd_cost0
    rw [add_assoc, ← hico_split, ← hc_cost_ico]
    exact le_trans (Nat.add_le_add_right hd_cost_cut (∑ i : Fin width0, (c i).natAbs)) hcost

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399743_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 m hm
  have hm2 : 2 ≤ m := by omega
  let cut0 := (2 * m + 1) / 6 + 1
  let width0 := m + 1 - cut0
  let cut := m / 3 + 1
  let width := (2 * m + 2) / 3
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  obtain ⟨hcut_eq, hwidth_eq, hp0, _, hfib_split⟩ := h2 m
  change cut0 = cut at hcut_eq
  change m + 1 - cut = width at hwidth_eq
  change p 0 = 0 at hp0
  change (Nat.fib (2 * m) : ℤ) =
    (∑ k ∈ range cut, p (m - k) * ((2 * m).choose k : ℤ)) +
      (∑ k ∈ Ico cut (m + 1), p (m - k) * ((2 * m).choose k : ℤ)) at hfib_split
  have hcut_le : cut ≤ m := by dsimp [cut]; omega
  obtain ⟨d, u, c₀, hc₀_abs, hd_cap, hbal, hmid_cap, htot_cost⟩ := h4 m hm
  let e := fun k : ℕ =>
    if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
    else if k = m then c₀ else 0
  change (∑ k ∈ range cut, (d k - p (m - k)) * ((2 * m).choose k : ℤ)) +
    e cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
    (∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ)) = 0 at hbal
  change ∀ k ∈ Ico cut m, (p (m - k) + e k).natAbs ≤ 2 at hmid_cap
  change (∑ k ∈ range cut, (d k).natAbs) + (∑ k ∈ Ico cut m, (p (m - k) + e k).natAbs) +
    c₀.natAbs ≤ width + 2 at htot_cost
  obtain ⟨hem, hpush⟩ := (h3 m hm2).1 u c₀
  change e m = c₀ at hem
  change (∑ k ∈ Ico cut (m + 1), e k * ((2 * m).choose k : ℤ)) =
    e cut * ((2 * m - 1).choose (cut - 1) : ℤ) +
      ∑ k ∈ Ico cut m, u k * ((2 * m - 1).choose k : ℤ) at hpush
  let w_mid : ℕ → ℤ := fun k => p (m - k) + e k
  have hw_m : w_mid m = c₀ := by
    dsimp only [w_mid]
    rw [Nat.sub_self, hp0, zero_add, hem]
  let c : Fin width0 → ℤ := fun i => w_mid (cut0 + i.val)
  let target : ℤ := (Nat.fib (2 * m) : ℤ) - ∑ i : Fin width0, c i * ((2 * m).choose (cut0 + i.val) : ℤ)
  have hc_sum_ico : (∑ i : Fin width0, c i * ((2 * m).choose (cut0 + i.val) : ℤ)) =
      (∑ k ∈ Ico cut (m + 1), p (m - k) * ((2 * m).choose k : ℤ)) +
        (∑ k ∈ Ico cut (m + 1), e k * ((2 * m).choose k : ℤ)) := by
    dsimp only [c, width0]
    rw [fin_width_sum_eq_ico (fun k => w_mid k * ((2 * m).choose k : ℤ)) cut0 m, hcut_eq]
    dsimp only [w_mid]
    simp_rw [add_mul, sum_add_distrib]
  have hd_diff_eq : (∑ k ∈ range cut, (d k - p (m - k)) * ((2 * m).choose k : ℤ)) =
      (∑ k ∈ range cut, d k * ((2 * m).choose k : ℤ)) -
        (∑ k ∈ range cut, p (m - k) * ((2 * m).choose k : ℤ)) := by
    simp_rw [sub_mul, sum_sub_distrib]
  have htarget_eq : (∑ k ∈ range cut0, d k * ((2 * m).choose k : ℤ)) = target := by
    rw [hcut_eq]
    dsimp only [target]
    rw [hc_sum_ico, hfib_split, hpush]
    rw [hd_diff_eq] at hbal
    linarith
  have hd_cap0 : ∀ k < cut0, (d k).natAbs ≤ 2 := by
    intro k hk
    exact hd_cap k (by omega)
  obtain ⟨hlow_s, hcost_s⟩ :=
    (h1 m target (∑ k ∈ range cut0, (d k).natAbs)).mpr ⟨d, hd_cap0, htarget_eq, le_rfl⟩
  refine ⟨c, hlow_s, ?_, ?_⟩
  · intro i
    by_cases him : cut0 + i.val = m
    · rw [if_pos him]
      dsimp only [c]
      rw [him, hw_m]
      exact hc₀_abs
    · rw [if_neg him]
      have hi_lt : cut + i.val < m := by
        have := i.isLt
        omega
      have hi_mem : cut0 + i.val ∈ Ico cut m := by
        rw [mem_Ico]
        omega
      exact hmid_cap (cut0 + i.val) hi_mem
  · have hc_cost_ico : (∑ i : Fin width0, (c i).natAbs) =
        (∑ k ∈ Ico cut m, (p (m - k) + e k).natAbs) + c₀.natAbs := by
      dsimp only [c, width0]
      rw [fin_width_sum_eq_ico (fun k => (w_mid k).natAbs) cut0 m, hcut_eq,
        Finset.sum_Ico_succ_top hcut_le, hw_m]
    have hcost_s_cut : (∑ k ∈ range cut0, (d k).natAbs) = ∑ k ∈ range cut, (d k).natAbs := by
      rw [hcut_eq]
    refine le_trans (Nat.add_le_add_right hcost_s (∑ i : Fin width0, (c i).natAbs)) ?_
    rw [hcost_s_cut, hc_cost_ico, ← add_assoc]
    exact htot_cost

end OMA.R_oeis_a399743_R1_H1_R1_H3_R1
