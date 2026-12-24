import OMAReductions.R_oeis_a399743_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_oeis_a399743_R1_H1_R2

open Finset

private theorem ico_split_left (k m : ℕ) (h : k < m) (f : ℕ → ℤ) :
    ∑ j ∈ Ico k m, f j = f k + ∑ j ∈ Ico (k + 1) m, f j := by
  have heq : Ico k m = insert k (Ico (k + 1) m) := by
    ext x
    simp only [mem_Ico, mem_insert]
    omega
  have hnot : k ∉ Ico (k + 1) m := by simp
  rw [heq, sum_insert hnot]

private theorem reconstruct_step (m : ℕ) (z₀ : ℕ → ℤ) :
    let u := fun k : ℕ => if k < m then z₀ k + (if k + 1 = m then 2 * z₀ m else z₀ (k + 1)) else 0
    ∀ d : ℕ, 1 ≤ d → d ≤ m →
      (∑ j ∈ Ico (m - d) m, (-1 : ℤ) ^ (j - (m - d)) * u j) + (-1 : ℤ) ^ d * (2 * z₀ m) = z₀ (m - d) := by
  intro u d
  induction d with
  | zero => omega
  | succ d ih =>
    intro _ hdm
    by_cases hd0 : d = 0
    · subst hd0
      have hm1 : m - 1 < m := by omega
      have hsing : Ico (m - 1) m = {m - 1} := by
        ext x
        simp only [mem_Ico, mem_singleton]
        omega
      rw [Nat.zero_add, hsing, sum_singleton]
      have hu : u (m - 1) = z₀ (m - 1) + 2 * z₀ m := by
        dsimp only [u]
        rw [if_pos hm1, if_pos (by omega)]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one, hu]
      ring
    · have hd1 : 1 ≤ d := by omega
      have hprev := ih hd1 (by omega)
      have hlt : m - (d + 1) < m := by omega
      have hsucc : m - (d + 1) + 1 = m - d := by omega
      have hne : m - (d + 1) + 1 ≠ m := by omega
      rw [ico_split_left (m - (d + 1)) m hlt]
      have hu : u (m - (d + 1)) = z₀ (m - (d + 1)) + z₀ (m - d) := by
        dsimp only [u]
        rw [if_pos hlt, if_neg hne, hsucc]
      have htail : (∑ j ∈ Ico (m - (d + 1) + 1) m, (-1 : ℤ) ^ (j - (m - (d + 1))) * u j) =
          - (∑ j ∈ Ico (m - d) m, (-1 : ℤ) ^ (j - (m - d)) * u j) := by
        rw [hsucc, ← sum_neg_distrib]
        apply sum_congr rfl
        intro j hj
        have hjm : m - d ≤ j := (mem_Ico.mp hj).1
        have hexp : j - (m - (d + 1)) = (j - (m - d)) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      simp only [Nat.sub_self, pow_zero, one_mul, hu, htail, pow_succ]
      linarith

def H1 : Prop := ∀ m : ℕ, ((74 ≤ m ∧ m ≤ 93) ∨ (97 ≤ m ∧ m ≤ 102)) →
  let v := fun k : ℕ => (if k % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if k % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
  let r := fun k : ℕ => v k + if k = m then 0 else v (2 * m - k)
  ∃ z : ℕ → ℤ, (∑ k ∈ range (m + 1), z k * ((2 * m).choose k : ℤ)) = 0 ∧
    (∀ k ≤ m, (r k + z k).natAbs ≤ if k = m then 1 else 2) ∧
    (∑ k ∈ range (m + 1), (r k + z k).natAbs) ≤ (2 * m + 2) / 3 + 2

def H2 : Prop := ∀ m : ℕ,
  let v := fun j : ℕ => (if j % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if j % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
  let r := fun j : ℕ => v j + if j = m then 0 else v (2 * m - j)
  let p := fun d : ℕ => if d % 5 = 1 ∨ d % 5 = 4 then (1 : ℤ) else if d % 5 = 2 ∨ d % 5 = 3 then -1 else 0
  (∀ k ≤ m, r k = p (m - k)) ∧
  (∑ k ∈ range (m + 1), p (m - k) * ((2 * m).choose k : ℤ)) = (Nat.fib (2 * m) : ℤ)

def H3 : Prop := ∀ m : ℕ, 1 ≤ m → ∀ (u : ℕ → ℤ) (c : ℤ), u m = 0 →
  let z := fun k : ℕ =>
    if k < m then (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * u j) + (-1 : ℤ) ^ (m - k) * (2 * c)
    else if k = m then c else 0
  z m = c ∧
  (∀ k < m, z k + (if k + 1 = m then 2 * z m else z (k + 1)) = u k) ∧
  (∑ k ∈ range (m + 1), z k * ((2 * m).choose k : ℤ)) =
    ∑ k ∈ range m, (u k + u (k + 1)) * ((2 * (m - 1)).choose k : ℤ)

def H4 : Prop := ∀ m : ℕ, ((94 ≤ m ∧ m ≤ 96) ∨ 103 ≤ m) →
  let p := fun d : ℕ => if d % 5 = 1 ∨ d % 5 = 4 then (1 : ℤ) else if d % 5 = 2 ∨ d % 5 = 3 then -1 else 0
  ∃ (u : ℕ → ℤ) (c : ℤ), u m = 0 ∧ c.natAbs ≤ 1 ∧
    (∑ k ∈ range m, (u k + u (k + 1)) * ((2 * (m - 1)).choose k : ℤ)) = 0 ∧
    let z := fun k : ℕ =>
      if k < m then (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * u j) + (-1 : ℤ) ^ (m - k) * (2 * c)
      else if k = m then c else 0
    (∀ k < m, (p (m - k) + z k).natAbs ≤ 2) ∧
    (∑ k ∈ range m, (p (m - k) + z k).natAbs) + c.natAbs ≤ (2 * m + 2) / 3 + 2

theorem adjoint_flux_necessary (h2 : H2) (h3 : H3) (hall : OMA.R_oeis_a399743_R1.H1) : H4 := by
  intro m hm
  have hm1 : 1 ≤ m := by omega
  have hm147 : 147 ≤ 2 * m := by omega
  let v := fun k : ℕ => (if k % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if k % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
  let r := fun k : ℕ => v k + if k = m then 0 else v (2 * m - k)
  let p := fun d : ℕ => if d % 5 = 1 ∨ d % 5 = 4 then (1 : ℤ) else if d % 5 = 2 ∨ d % 5 = 3 then -1 else 0
  obtain ⟨z₀, hz₀, hcap₀, hcost₀⟩ := hall m hm147
  change ∀ k ≤ m, (r k + z₀ k).natAbs ≤ if k = m then 1 else 2 at hcap₀
  change (∑ k ∈ range (m + 1), (r k + z₀ k).natAbs) ≤ (2 * m + 2) / 3 + 2 at hcost₀
  have hrp : ∀ k ≤ m, r k = p (m - k) := (h2 m).1
  let c : ℤ := z₀ m
  let u : ℕ → ℤ := fun k => if k < m then z₀ k + (if k + 1 = m then 2 * z₀ m else z₀ (k + 1)) else 0
  have hum : u m = 0 := by simp [u]
  let z : ℕ → ℤ := fun k =>
    if k < m then (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * u j) + (-1 : ℤ) ^ (m - k) * (2 * c)
    else if k = m then c else 0
  have hzz : ∀ k ≤ m, z k = z₀ k := by
    intro k hk
    by_cases hkm : k < m
    · have hd1 : 1 ≤ m - k := by omega
      have hdm : m - k ≤ m := by omega
      have heq : m - (m - k) = k := by omega
      have hrec := reconstruct_step m z₀ (m - k) hd1 hdm
      rw [heq] at hrec
      dsimp only [z, c]
      rw [if_pos hkm]
      exact hrec
    · have heq : k = m := by omega
      rw [heq]
      simp [z, c]
  have hrm0 : r m = 0 := by
    rw [hrp m le_rfl, Nat.sub_self]
    decide
  have hc_abs : c.natAbs ≤ 1 := by
    have hcm := hcap₀ m le_rfl
    rw [if_pos rfl, hrm0, zero_add] at hcm
    exact hcm
  have horth : (∑ k ∈ range m, (u k + u (k + 1)) * ((2 * (m - 1)).choose k : ℤ)) = 0 := by
    have hstep := (h3 m hm1 u c hum).2.2
    change (∑ k ∈ range (m + 1), z k * ((2 * m).choose k : ℤ)) =
      ∑ k ∈ range m, (u k + u (k + 1)) * ((2 * (m - 1)).choose k : ℤ) at hstep
    rw [← hstep]
    have hsum_eq : (∑ k ∈ range (m + 1), z k * ((2 * m).choose k : ℤ)) =
        ∑ k ∈ range (m + 1), z₀ k * ((2 * m).choose k : ℤ) := by
      apply sum_congr rfl
      intro k hk
      rw [hzz k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    rw [hsum_eq, hz₀]
  refine ⟨u, c, hum, hc_abs, horth, ?_, ?_⟩
  · intro k hk
    have hcapk := hcap₀ k (by omega)
    rw [if_neg (by omega : k ≠ m), hrp k (by omega)] at hcapk
    change (p (m - k) + z k).natAbs ≤ 2
    rw [hzz k (by omega)]
    exact hcapk
  · change (∑ k ∈ range m, (p (m - k) + z k).natAbs) + c.natAbs ≤ (2 * m + 2) / 3 + 2
    rw [sum_range_succ] at hcost₀
    have hlow_eq : (∑ k ∈ range m, (p (m - k) + z k).natAbs) =
        ∑ k ∈ range m, (r k + z₀ k).natAbs := by
      apply sum_congr rfl
      intro k hk
      have hkm : k ≤ m := by have := mem_range.mp hk; omega
      rw [hrp k hkm, hzz k hkm]
    rw [hlow_eq]
    simpa only [hrm0, zero_add, c] using hcost₀

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399743_R1.H1 := by
  intro h1 h2 h3 h4 m hm
  by_cases hsmall : (74 ≤ m ∧ m ≤ 93) ∨ (97 ≤ m ∧ m ≤ 102)
  · exact h1 m hsmall
  · have hlarge : (94 ≤ m ∧ m ≤ 96) ∨ 103 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    let v := fun k : ℕ => (if k % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if k % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
    let r := fun k : ℕ => v k + if k = m then 0 else v (2 * m - k)
    let p := fun d : ℕ => if d % 5 = 1 ∨ d % 5 = 4 then (1 : ℤ) else if d % 5 = 2 ∨ d % 5 = 3 then -1 else 0
    have hrp : ∀ k ≤ m, r k = p (m - k) := (h2 m).1
    obtain ⟨u, c, hum, hc_abs, horth, hcap, hcost⟩ := h4 m hlarge
    let z : ℕ → ℤ := fun k =>
      if k < m then (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * u j) + (-1 : ℤ) ^ (m - k) * (2 * c)
      else if k = m then c else 0
    change ∀ k < m, (p (m - k) + z k).natAbs ≤ 2 at hcap
    change (∑ k ∈ range m, (p (m - k) + z k).natAbs) + c.natAbs ≤ (2 * m + 2) / 3 + 2 at hcost
    have hstep := h3 m hm1 u c hum
    have hzm : z m = c := hstep.1
    have hsum : (∑ k ∈ range (m + 1), z k * ((2 * m).choose k : ℤ)) =
        ∑ k ∈ range m, (u k + u (k + 1)) * ((2 * (m - 1)).choose k : ℤ) := hstep.2.2
    have hrm0 : r m = 0 := by
      rw [hrp m le_rfl, Nat.sub_self]
      decide
    change ∃ z' : ℕ → ℤ, (∑ k ∈ range (m + 1), z' k * ((2 * m).choose k : ℤ)) = 0 ∧
      (∀ k ≤ m, (r k + z' k).natAbs ≤ if k = m then 1 else 2) ∧
      (∑ k ∈ range (m + 1), (r k + z' k).natAbs) ≤ (2 * m + 2) / 3 + 2
    refine ⟨z, hsum.trans horth, ?_, ?_⟩
    · intro k hk
      by_cases hkm : k = m
      · rw [hkm, if_pos rfl, hrm0, zero_add, hzm]
        exact hc_abs
      · rw [if_neg hkm, hrp k hk]
        exact hcap k (by omega)
    · rw [sum_range_succ]
      have hlow_eq : (∑ k ∈ range m, (r k + z k).natAbs) =
          ∑ k ∈ range m, (p (m - k) + z k).natAbs := by
        apply sum_congr rfl
        intro k hk
        rw [hrp k (by have := mem_range.mp hk; omega)]
      rw [hlow_eq, hrm0, zero_add, hzm]
      exact hcost

end OMA.R_oeis_a399743_R1_H1_R2
