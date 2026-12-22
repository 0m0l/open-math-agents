import OMAReductions.R_OeisA262813_conjecture_2_R1
import Mathlib

/-! A divisor-sum approach to Sun's singleton conjecture. Completing the square
turns a positive triangular number plus a square into a binary quadratic form.
The two correction terms account for the axes and the excluded triangular index
zero. The initial range is verified from pairs of explicit witnesses. -/

namespace OMA.R_OeisA262813_conjecture_2_R1_H2_R1

open Finset

private lemma two_le {n : ℕ} (p q : ℕ × ℕ × ℕ)
    (hp : 0 < p.2.2 ∧ p.1 ^ 3 + p.2.1 ^ 2 + Nat.triangular p.2.2 = n)
    (hq : 0 < q.2.2 ∧ q.1 ^ 3 + q.2.1 ^ 2 + Nat.triangular q.2.2 = n)
    (hne : p ≠ q) : 2 ≤ OeisA262813.a n := by
  let W := ((range (n + 1)) ×ˢ ((range (n + 1)) ×ˢ Ico 1 (n + 1))).filter
    (fun t : ℕ × ℕ × ℕ => t.1 ^ 3 + t.2.1 ^ 2 + Nat.triangular t.2.2 = n)
  have card : W.card = OeisA262813.a n := by
    simp only [W, card_filter, sum_product, OeisA262813.a, beq_iff_eq]
  have mem (t : ℕ × ℕ × ℕ) (hz : 0 < t.2.2)
      (heq : t.1 ^ 3 + t.2.1 ^ 2 + Nat.triangular t.2.2 = n) : t ∈ W := by
    obtain ⟨x, y, z⟩ := t
    have pw (w k : ℕ) (hk : 0 < k) : w ≤ w ^ k := by
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · exact Nat.zero_le _
      · exact le_self_pow₀ hw (by omega)
    have ht : z ≤ Nat.triangular z := by
      unfold Nat.triangular
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      nlinarith [Nat.mul_le_mul_left z hz]
    have hx := pw x 3 (by decide)
    have hy := pw y 2 (by decide)
    change x ^ 3 + y ^ 2 + Nat.triangular z = n at heq
    simp only [W, mem_filter, mem_product, mem_range, mem_Ico]
    exact ⟨⟨by omega, by omega, hz, by omega⟩, heq⟩
  have sub : ({p, q} : Finset _) ⊆ W := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact mem _ hp.1 hp.2
    · obtain rfl := Finset.mem_singleton.mp ha
      exact mem _ hq.1 hq.2
  simpa [card, hne] using Finset.card_le_card sub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private lemma initial {n : ℕ} (hn : 0 < n) (hr : n ≤ 306) (ha : OeisA262813.a n = 1) :
    n ∈ OeisA262813.singletons := by
  let pair := fun m : ℕ =>
    let hits := (List.range 7).flatMap fun x =>
      (List.range 18).filterMap fun y =>
        let z := (Nat.sqrt (8 * (m - x ^ 3 - y ^ 2) + 1) - 1) / 2
        if 0 < z ∧ x ^ 3 + y ^ 2 + Nat.triangular z = m then some (x, y, z) else none
    match hits with
    | p :: q :: _ => (p, q)
    | _ => ((0, 0, 0), (0, 0, 0))
  let valid := fun (m : ℕ) (p : ℕ × ℕ × ℕ) =>
    decide (0 < p.2.2 ∧ p.1 ^ 3 + p.2.1 ^ 2 + Nat.triangular p.2.2 = m)
  let good := fun m : ℕ => m == 0 || decide (m ∈ OeisA262813.singletons) ||
    (valid m (pair m).1 && valid m (pair m).2 && decide ((pair m).1 ≠ (pair m).2))
  have verified : (List.range 307).all good = true := by decide +kernel
  have h := List.all_eq_true.mp verified n (List.mem_range.mpr (by omega))
  simp only [good, valid, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (hz | hmem) | ⟨⟨hp, hq⟩, hne⟩
  · omega
  · exact hmem
  · have htwo := two_le _ _ hp hq hne
    omega

private lemma norm_iff {n x : ℕ} (hx : x ^ 3 ≤ n) (y z : ℕ) :
    x ^ 3 + y ^ 2 + Nat.triangular z = n ↔
      (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * (n - x ^ 3) + 1 := by
  have ht : Nat.triangular z * 2 = z * (z + 1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one z)
  have hc := Nat.sub_add_cancel hx
  constructor <;> intro h <;> nlinarith

private lemma assemble (n : ℕ) (f : ℕ → ℤ)
    (h : ∀ r ≤ n, (2 : ℤ) * ((∑ y ∈ range (n + 1), ∑ z ∈ Ico 1 (n + 1),
      if (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 then 1 else 0 : ℕ) : ℤ) = f r) :
    (2 : ℤ) * (OeisA262813.a n : ℤ) =
      ∑ x ∈ range (n + 1), if x ^ 3 ≤ n then f (n - x ^ 3) else 0 := by
  unfold OeisA262813.a
  rw [Nat.cast_sum, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ^ 3 ≤ n
  · rw [if_pos hx, ← h _ (Nat.sub_le n (x ^ 3))]
    simp only [beq_iff_eq, norm_iff hx]
  · have hz (y z : ℕ) : x ^ 3 + y ^ 2 + Nat.triangular z ≠ n := by omega
    simp [hx, hz]

/-- The classical representation count for the binary form of discriminant -8,
in the positive triangular-index normalization. The larger cut-off N lets this
identity be substituted directly into a slice of the upstream sum. -/
def H1 : Prop := ∀ r N : ℕ, r ≤ N →
  let chi : ℕ → ℤ := fun d => if d % 8 = 1 ∨ d % 8 = 3 then 1
    else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0
  let sq : ℕ → ℤ := fun k => if k.sqrt ^ 2 = k then 1 else 0
  (2 : ℤ) * ((∑ y ∈ range (N + 1), ∑ z ∈ Ico 1 (N + 1),
    if (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 then 1 else 0 : ℕ) : ℤ) =
    (∑ d ∈ (8 * r + 1).divisors, chi d) + sq (8 * r + 1) - 2 * sq r

/-- An arithmetic lower bound for the sum of the quadratic-character divisor
sums along the shifted cubes, including their explicit square corrections. -/
def H2 : Prop := ∀ n : ℕ, 306 < n →
  let chi : ℕ → ℤ := fun d => if d % 8 = 1 ∨ d % 8 = 3 then 1
    else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0
  let sq : ℕ → ℤ := fun k => if k.sqrt ^ 2 = k then 1 else 0
  4 ≤ ∑ x ∈ range (n + 1), if x ^ 3 ≤ n then
    let r := n - x ^ 3
    (∑ d ∈ (8 * r + 1).divisors, chi d) + sq (8 * r + 1) - 2 * sq r
    else 0

theorem main : H1 → H2 → OMA.R_OeisA262813_conjecture_2_R1.H2 := by
  intro hform hlower n hn ha
  by_cases hr : n ≤ 306
  · exact initial hn hr ha
  · let chi : ℕ → ℤ := fun d => if d % 8 = 1 ∨ d % 8 = 3 then 1
      else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0
    let sq : ℕ → ℤ := fun k => if k.sqrt ^ 2 = k then 1 else 0
    let f := fun r : ℕ =>
      (∑ d ∈ (8 * r + 1).divisors, chi d) + sq (8 * r + 1) - 2 * sq r
    have heq := assemble n f (fun r h => hform r n h)
    have hb : 4 ≤ ∑ x ∈ range (n + 1), if x ^ 3 ≤ n then f (n - x ^ 3) else 0 :=
      hlower n (by omega)
    rw [← heq, ha] at hb
    norm_num at hb

end OMA.R_OeisA262813_conjecture_2_R1_H2_R1
