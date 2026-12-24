import OMAReductions.R_oeis_a399743_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_oeis_a399743_R1_H1_R3

open Finset

private theorem ico_split_left (k m : ℕ) (h : k < m) (f : ℕ → ℤ) :
    ∑ j ∈ Ico k m, f j = f k + ∑ j ∈ Ico (k + 1) m, f j := by
  have heq : Ico k m = insert k (Ico (k + 1) m) := by
    ext x
    simp only [mem_Ico, mem_insert]
    omega
  have hnot : k ∉ Ico (k + 1) m := by simp
  rw [heq, sum_insert hnot]

private theorem green_sum_step (k m : ℕ) (h : k + 2 ≤ m) (q : ℕ → ℤ) :
    let S := fun i : ℕ => ∑ j ∈ Ico i m, (-1 : ℤ) ^ (j - i) * (((j - i + 1 : ℕ) : ℤ) * q j)
    S k + 2 * S (k + 1) + S (k + 2) = q k := by
  intro S
  have hk0 : k < m := by omega
  have hk1 : k + 1 < m := by omega
  have hs0 : S k = q k - 2 * q (k + 1) +
      ∑ j ∈ Ico (k + 2) m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j) := by
    dsimp only [S]
    rw [ico_split_left k m hk0, ico_split_left (k + 1) m hk1]
    rw [show k + 1 - k = 1 by omega]
    simp only [Nat.sub_self, pow_zero, pow_one, Nat.zero_add, Nat.cast_one, one_mul]
    norm_num
    ring
  have hs1 : S (k + 1) = q (k + 1) +
      ∑ j ∈ Ico (k + 2) m, (-1 : ℤ) ^ (j - (k + 1)) * (((j - (k + 1) + 1 : ℕ) : ℤ) * q j) := by
    dsimp only [S]
    rw [ico_split_left (k + 1) m hk1]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add, Nat.cast_one, one_mul]
  have hcancel :
      (∑ j ∈ Ico (k + 2) m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
      2 * (∑ j ∈ Ico (k + 2) m, (-1 : ℤ) ^ (j - (k + 1)) * (((j - (k + 1) + 1 : ℕ) : ℤ) * q j)) +
      S (k + 2) = 0 := by
    dsimp only [S]
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro j hj
    have hjk : k + 2 ≤ j := (mem_Ico.mp hj).1
    let t : ℕ := j - (k + 2)
    have he2 : j - (k + 2) = t := rfl
    have he0 : j - k = t + 2 := by omega
    have he1 : j - (k + 1) = t + 1 := by omega
    have hp2 : (-1 : ℤ) ^ (t + 2) = (-1 : ℤ) ^ t := by
      rw [pow_add]
      norm_num
    have hp1 : (-1 : ℤ) ^ (t + 1) = - ((-1 : ℤ) ^ t) := by
      rw [pow_succ]
      ring
    rw [he0, he1, he2, hp2, hp1]
    push_cast
    ring
  rw [hs0, hs1]
  linarith

private theorem green_reconstruct_step (m : ℕ) (hm : 2 ≤ m) (w₀ : ℕ → ℤ) :
    let q := fun j : ℕ =>
      if j + 2 < m then w₀ j + 2 * w₀ (j + 1) + w₀ (j + 2)
      else if j + 2 = m then w₀ (m - 2) + 2 * w₀ (m - 1) + 2 * w₀ m
      else if j + 1 = m then w₀ (m - 1) + 2 * w₀ m
      else 0
    let w := fun k : ℕ =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * w₀ m)
      else if k = m then w₀ m else 0
    ∀ d : ℕ, d ≤ m → w (m - d) = w₀ (m - d) := by
  intro q w d
  induction d using Nat.twoStepInduction with
  | zero =>
    intro _
    simp [w]
  | one =>
    intro _
    have hlt : m - 1 < m := by omega
    have hsing : Ico (m - 1) m = {m - 1} := by
      ext x
      simp only [mem_Ico, mem_singleton]
      omega
    have hqm1 : q (m - 1) = w₀ (m - 1) + 2 * w₀ m := by
      dsimp only [q]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    dsimp only [w]
    rw [if_pos hlt, hsing, sum_singleton, show m - (m - 1) = 1 by omega]
    simp only [Nat.sub_self, pow_zero, pow_one, Nat.zero_add, Nat.cast_one, one_mul, hqm1]
    ring
  | more d ih0 ih1 =>
    intro hdm
    by_cases hd0 : d = 0
    · subst hd0
      have h1 := ih1 (by omega)
      have hstep := green_sum_step (m - 2) m (by omega) q
      dsimp only at hstep
      rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega] at hstep
      have hsm : (∑ j ∈ Ico m m, (-1 : ℤ) ^ (j - m) * (((j - m + 1 : ℕ) : ℤ) * q j)) = 0 := by
        simp
      rw [hsm, add_zero] at hstep
      have hqm2 : q (m - 2) = w₀ (m - 2) + 2 * w₀ (m - 1) + 2 * w₀ m := by
        dsimp only [q]
        rw [if_neg (by omega), if_pos (by omega)]
      have hwm2 : w (m - 2) =
          (∑ j ∈ Ico (m - 2) m, (-1 : ℤ) ^ (j - (m - 2)) * (((j - (m - 2) + 1 : ℕ) : ℤ) * q j)) +
            2 * w₀ m := by
        dsimp only [w]
        rw [if_pos (by omega), show m - (m - 2) = 2 by omega]
        norm_num
      have hwm1 : w (m - 1) =
          (∑ j ∈ Ico (m - 1) m, (-1 : ℤ) ^ (j - (m - 1)) * (((j - (m - 1) + 1 : ℕ) : ℤ) * q j)) -
            2 * w₀ m := by
        dsimp only [w]
        rw [if_pos (by omega), show m - (m - 1) = 1 by omega]
        norm_num
        ring
      rw [Nat.zero_add]
      linarith
    · have hd1 : 1 ≤ d := by omega
      have h0 := ih0 (by omega)
      have h1 := ih1 (by omega)
      let k : ℕ := m - (d + 2)
      have hk1_eq : k + 1 = m - (d + 1) := by omega
      have hk2_eq : k + 2 = m - d := by omega
      have hstep := green_sum_step k m (by omega) q
      dsimp only at hstep
      have hqk : q k = w₀ k + 2 * w₀ (k + 1) + w₀ (k + 2) := by
        dsimp only [q]
        rw [if_pos (by omega)]
      have hwk0 : w k =
          (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
            (-1 : ℤ) ^ (d + 2) * (2 * w₀ m) := by
        dsimp only [w]
        rw [if_pos (by omega), show m - k = d + 2 by omega]
      have hwk1 : w (k + 1) =
          (∑ j ∈ Ico (k + 1) m, (-1 : ℤ) ^ (j - (k + 1)) * (((j - (k + 1) + 1 : ℕ) : ℤ) * q j)) +
            (-1 : ℤ) ^ (d + 1) * (2 * w₀ m) := by
        dsimp only [w]
        rw [if_pos (by omega), show m - (k + 1) = d + 1 by omega]
      have hwk2 : w (k + 2) =
          (∑ j ∈ Ico (k + 2) m, (-1 : ℤ) ^ (j - (k + 2)) * (((j - (k + 2) + 1 : ℕ) : ℤ) * q j)) +
            (-1 : ℤ) ^ d * (2 * w₀ m) := by
        dsimp only [w]
        rw [if_pos (by omega), show m - (k + 2) = d by omega]
      have hbnd : (-1 : ℤ) ^ (d + 2) * (2 * w₀ m) + 2 * ((-1 : ℤ) ^ (d + 1) * (2 * w₀ m)) +
          (-1 : ℤ) ^ d * (2 * w₀ m) = 0 := by
        rw [show d + 2 = (d + 1) + 1 by omega, pow_succ, pow_succ]
        ring
      rw [← hk1_eq] at h1
      rw [← hk2_eq] at h0
      change w k = w₀ k
      linarith

def H1 : Prop := ∀ m : ℕ, ((74 ≤ m ∧ m ≤ 93) ∨ (97 ≤ m ∧ m ≤ 102)) →
  let v := fun k : ℕ => (if k % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if k % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
  let r := fun k : ℕ => v k + if k = m then 0 else v (2 * m - k)
  ∃ z : ℕ → ℤ, (∑ k ∈ range (m + 1), z k * ((2 * m).choose k : ℤ)) = 0 ∧
    (∀ k ≤ m, (r k + z k).natAbs ≤ if k = m then 1 else 2) ∧
    (∑ k ∈ range (m + 1), (r k + z k).natAbs) ≤ (2 * m + 2) / 3 + 2

def H2 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ w : ℕ → ℤ,
  (∑ k ∈ range (m + 1), w k * ((2 * m).choose k : ℤ)) =
    ∑ j ∈ range m,
      (if j + 2 < m then w j + 2 * w (j + 1) + w (j + 2)
       else if j + 2 = m then w (m - 2) + 2 * w (m - 1) + 2 * w m
       else w (m - 1) + 2 * w m) * ((2 * (m - 1)).choose j : ℤ)

def H3 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ (q : ℕ → ℤ) (c : ℤ),
  let w := fun k : ℕ =>
    if k < m then
      (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
        (-1 : ℤ) ^ (m - k) * (2 * c)
    else if k = m then c else 0
  w m = c ∧
  ∀ j < m,
    (if j + 2 < m then w j + 2 * w (j + 1) + w (j + 2)
     else if j + 2 = m then w (m - 2) + 2 * w (m - 1) + 2 * w m
     else w (m - 1) + 2 * w m) = q j

def H4 : Prop := ∀ m : ℕ, ((94 ≤ m ∧ m ≤ 96) ∨ 103 ≤ m) →
  ∃ (q : ℕ → ℤ) (c : ℤ), c.natAbs ≤ 1 ∧
    (∀ j < m, (q j).natAbs ≤ if j + 1 = m then 4 else 8) ∧
    (∑ j ∈ range m, q j * ((2 * (m - 1)).choose j : ℤ)) = (Nat.fib (2 * m) : ℤ) ∧
    let w := fun k : ℕ =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * c)
      else if k = m then c else 0
    (∀ k < m, (w k).natAbs ≤ 2) ∧
    (∑ k ∈ range m, (w k).natAbs) + c.natAbs ≤ (2 * m + 2) / 3 + 2

theorem curvature_necessary (h2 : H2) (hall : OMA.R_oeis_a399743_R1.H1) : H4 := by
  intro m hm
  have hm2 : 2 ≤ m := by omega
  have hm147 : 147 ≤ 2 * m := by omega
  let v := fun k : ℕ => (if k % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if k % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
  let r := fun k : ℕ => v k + if k = m then 0 else v (2 * m - k)
  obtain ⟨z₀, hz₀, hcap₀, hcost₀⟩ := hall m hm147
  change ∀ k ≤ m, (r k + z₀ k).natAbs ≤ if k = m then 1 else 2 at hcap₀
  change (∑ k ∈ range (m + 1), (r k + z₀ k).natAbs) ≤ (2 * m + 2) / 3 + 2 at hcost₀
  have hr_sum : ∑ k ∈ range (m + 1), r k * ((2 * m).choose k : ℤ) = (Nat.fib (2 * m) : ℤ) := by
    simpa only [r, v, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right,
      ↓reduceIte, show ∀ k : ℕ, 2 * k = 2 * m ↔ k = m by intro k; omega] using Fib743.baseline (2 * m)
  let w₀ : ℕ → ℤ := fun k => r k + z₀ k
  have hw₀_sum : ∑ k ∈ range (m + 1), w₀ k * ((2 * m).choose k : ℤ) = (Nat.fib (2 * m) : ℤ) := by
    dsimp only [w₀]
    simp_rw [add_mul, sum_add_distrib, hr_sum, hz₀, add_zero]
  have hw₀_m : (w₀ m).natAbs ≤ 1 := by
    have hc := hcap₀ m le_rfl
    rw [if_pos rfl] at hc
    exact hc
  have hw₀_lt : ∀ k < m, (w₀ k).natAbs ≤ 2 := by
    intro k hk
    have hc := hcap₀ k (by omega)
    rw [if_neg (by omega)] at hc
    exact hc
  let c : ℤ := w₀ m
  let q : ℕ → ℤ := fun j =>
    if j + 2 < m then w₀ j + 2 * w₀ (j + 1) + w₀ (j + 2)
    else if j + 2 = m then w₀ (m - 2) + 2 * w₀ (m - 1) + 2 * w₀ m
    else if j + 1 = m then w₀ (m - 1) + 2 * w₀ m
    else 0
  let w : ℕ → ℤ := fun k =>
    if k < m then
      (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
        (-1 : ℤ) ^ (m - k) * (2 * c)
    else if k = m then c else 0
  have hww : ∀ k ≤ m, w k = w₀ k := by
    intro k hk
    have hrec := green_reconstruct_step m hm2 w₀ (m - k) (by omega)
    simpa only [w, q, c, show m - (m - k) = k by omega] using hrec
  have hq_cap : ∀ j < m, (q j).natAbs ≤ if j + 1 = m then 4 else 8 := by
    intro j hj
    by_cases hjm1 : j + 1 = m
    · rw [if_pos hjm1]
      have h1 := hw₀_lt (m - 1) (by omega)
      dsimp only [q]
      rw [if_neg (by omega), if_neg (by omega), if_pos hjm1]
      omega
    · rw [if_neg hjm1]
      by_cases hjm2 : j + 2 < m
      · have h0 := hw₀_lt j (by omega)
        have h1 := hw₀_lt (j + 1) (by omega)
        have h2 := hw₀_lt (j + 2) (by omega)
        dsimp only [q]
        rw [if_pos hjm2]
        omega
      · have heq2 : j + 2 = m := by omega
        have h0 := hw₀_lt (m - 2) (by omega)
        have h1 := hw₀_lt (m - 1) (by omega)
        dsimp only [q]
        rw [if_neg hjm2, if_pos heq2]
        omega
  have hq_sum : (∑ j ∈ range m, q j * ((2 * (m - 1)).choose j : ℤ)) = (Nat.fib (2 * m) : ℤ) := by
    have hpush := h2 m hm2 w₀
    rw [← hw₀_sum, hpush]
    apply sum_congr rfl
    intro j hj
    have hjm : j < m := mem_range.mp hj
    dsimp only [q]
    by_cases h1 : j + 2 < m
    · simp only [h1, ↓reduceIte]
    · by_cases h2' : j + 2 = m
      · simp only [h1, h2', ↓reduceIte]
      · have h3' : j + 1 = m := by omega
        simp only [h1, h2', h3', ↓reduceIte]
  refine ⟨q, c, hw₀_m, hq_cap, hq_sum, ?_, ?_⟩
  · intro k hk
    change (w k).natAbs ≤ 2
    rw [hww k (by omega)]
    exact hw₀_lt k hk
  · change (∑ k ∈ range m, (w k).natAbs) + c.natAbs ≤ (2 * m + 2) / 3 + 2
    rw [sum_range_succ] at hcost₀
    have hlow_eq : (∑ k ∈ range m, (w k).natAbs) = ∑ k ∈ range m, (r k + z₀ k).natAbs := by
      apply sum_congr rfl
      intro k hk
      rw [hww k (by have := mem_range.mp hk; omega)]
    rw [hlow_eq]
    exact hcost₀

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399743_R1.H1 := by
  intro h1 h2 h3 h4 m hm
  by_cases hsmall : (74 ≤ m ∧ m ≤ 93) ∨ (97 ≤ m ∧ m ≤ 102)
  · exact h1 m hsmall
  · have hlarge : (94 ≤ m ∧ m ≤ 96) ∨ 103 ≤ m := by omega
    have hm2 : 2 ≤ m := by omega
    let v := fun k : ℕ => (if k % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if k % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
    let r := fun k : ℕ => v k + if k = m then 0 else v (2 * m - k)
    obtain ⟨q, c, hc_abs, _, hq_sum, hw_cap, hw_cost⟩ := h4 m hlarge
    let w : ℕ → ℤ := fun k =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * c)
      else if k = m then c else 0
    change ∀ k < m, (w k).natAbs ≤ 2 at hw_cap
    change (∑ k ∈ range m, (w k).natAbs) + c.natAbs ≤ (2 * m + 2) / 3 + 2 at hw_cost
    have hinv := h3 m hm2 q c
    have hwm : w m = c := hinv.1
    have hcurv : ∀ j < m,
        (if j + 2 < m then w j + 2 * w (j + 1) + w (j + 2)
         else if j + 2 = m then w (m - 2) + 2 * w (m - 1) + 2 * w m
         else w (m - 1) + 2 * w m) = q j := hinv.2
    have hw_sum : ∑ k ∈ range (m + 1), w k * ((2 * m).choose k : ℤ) = (Nat.fib (2 * m) : ℤ) := by
      rw [h2 m hm2 w, ← hq_sum]
      apply sum_congr rfl
      intro j hj
      rw [hcurv j (mem_range.mp hj)]
    have hr_sum : ∑ k ∈ range (m + 1), r k * ((2 * m).choose k : ℤ) = (Nat.fib (2 * m) : ℤ) := by
      simpa only [r, v, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right,
        ↓reduceIte, show ∀ k : ℕ, 2 * k = 2 * m ↔ k = m by intro k; omega] using Fib743.baseline (2 * m)
    let z : ℕ → ℤ := fun k => if k ≤ m then w k - r k else 0
    have hrz (k : ℕ) (hk : k ≤ m) : r k + z k = w k := by
      simp only [z, if_pos hk]
      ring
    change ∃ z' : ℕ → ℤ, (∑ k ∈ range (m + 1), z' k * ((2 * m).choose k : ℤ)) = 0 ∧
      (∀ k ≤ m, (r k + z' k).natAbs ≤ if k = m then 1 else 2) ∧
      (∑ k ∈ range (m + 1), (r k + z' k).natAbs) ≤ (2 * m + 2) / 3 + 2
    refine ⟨z, ?_, ?_, ?_⟩
    · have hz_eq : (∑ k ∈ range (m + 1), z k * ((2 * m).choose k : ℤ)) =
          ∑ k ∈ range (m + 1), (w k - r k) * ((2 * m).choose k : ℤ) := by
        apply sum_congr rfl
        intro k hk
        simp [z, Nat.lt_succ_iff.mp (mem_range.mp hk)]
      rw [hz_eq]
      simp_rw [sub_mul, sum_sub_distrib, hw_sum, hr_sum, sub_self]
    · intro k hk
      rw [hrz k hk]
      by_cases hkm : k = m
      · rw [hkm, if_pos rfl, hwm]
        exact hc_abs
      · rw [if_neg hkm]
        exact hw_cap k (by omega)
    · have hcost_eq : (∑ k ∈ range (m + 1), (r k + z k).natAbs) =
          ∑ k ∈ range (m + 1), (w k).natAbs := by
        apply sum_congr rfl
        intro k hk
        rw [hrz k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
      rw [hcost_eq, sum_range_succ, hwm]
      exact hw_cost

end OMA.R_oeis_a399743_R1_H1_R3
