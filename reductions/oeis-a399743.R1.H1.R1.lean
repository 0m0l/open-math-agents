import OMAReductions.R_oeis_a399743_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_oeis_a399743_R1_H1_R1

open Finset

private theorem split_at_cut {M : Type*} [AddCommMonoid M] {total : ℕ} (f : ℕ → M)
    (cut : ℕ) (h : cut ≤ total) :
    ∑ k ∈ range total, f k = (∑ k ∈ range cut, f k) + ∑ i : Fin (total - cut), f (cut + i.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (cut + i)) (total - cut)]
  simpa only [Nat.add_sub_of_le h] using sum_range_add f cut (total - cut)

def H1 : Prop := ∀ m : ℕ, ((74 ≤ m ∧ m ≤ 93) ∨ (97 ≤ m ∧ m ≤ 102)) →
  let v := fun k : ℕ => (if k % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if k % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
  let r := fun k : ℕ => v k + if k = m then 0 else v (2 * m - k)
  ∃ z : ℕ → ℤ, (∑ k ∈ range (m + 1), z k * ((2 * m).choose k : ℤ)) = 0 ∧
    (∀ k ≤ m, (r k + z k).natAbs ≤ if k = m then 1 else 2) ∧
    (∑ k ∈ range (m + 1), (r k + z k).natAbs) ≤ (2 * m + 2) / 3 + 2

def H2 : Prop := ∀ m : ℕ,
  let cut := (2 * m + 1) / 6 + 1
  (∀ T : ℤ,
    let s := (List.range cut).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := (2 * m).choose k
      let q := (2 * s.1 + w) / (2 * w)
      (s.1 - q * w, q :: s.2)) (T, [])
    s.1 = 0 ∧ s.2.length = cut ∧
      (∑ k ∈ range cut, (s.2[k]?.getD 0) * ((2 * m).choose k : ℤ)) = T) ∧
  (∀ d : ℕ → ℤ, (∀ k < cut, (d k).natAbs ≤ 2) →
    (List.range cut).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := (2 * m).choose k
      let q := (2 * s.1 + w) / (2 * w)
      (s.1 - q * w, q :: s.2)) ((∑ k ∈ range cut, d k * ((2 * m).choose k : ℤ)), []) =
    (0, (List.range cut).map d))

def H3 : Prop := ∀ m : ℕ, ((94 ≤ m ∧ m ≤ 96) ∨ 103 ≤ m) →
  let cut := (2 * m + 1) / 6 + 1
  let width := m + 1 - cut
  ∃ c : Fin width → ℤ,
    let target := (Nat.fib (2 * m) : ℤ) - ∑ i : Fin width, c i * ((2 * m).choose (cut + i.val) : ℤ)
    let s := (List.range cut).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := (2 * m).choose k
      let q := (2 * s.1 + w) / (2 * w)
      (s.1 - q * w, q :: s.2)) (target, [])
    (∀ k < cut, (s.2[k]?.getD 0).natAbs ≤ 2) ∧
    (∀ i : Fin width, (c i).natAbs ≤ if cut + i.val = m then 1 else 2) ∧
    (∑ k ∈ range cut, (s.2[k]?.getD 0).natAbs) + (∑ i : Fin width, (c i).natAbs) ≤ (2 * m + 2) / 3 + 2

theorem central_necessary (h2 : H2) (hall : OMA.R_oeis_a399743_R1.H1) : H3 := by
  intro m hm
  have hm147 : 147 ≤ 2 * m := by omega
  let v := fun k : ℕ => (if k % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if k % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
  let r := fun k : ℕ => v k + if k = m then 0 else v (2 * m - k)
  obtain ⟨z, hz, hcap, hcost⟩ := hall m hm147
  have hr_sum : ∑ k ∈ range (m + 1), r k * ((2 * m).choose k : ℤ) = (Nat.fib (2 * m) : ℤ) := by
    simpa only [r, v, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right,
      ↓reduceIte, show ∀ k : ℕ, 2 * k = 2 * m ↔ k = m by intro k; omega] using Fib743.baseline (2 * m)
  let w : ℕ → ℤ := fun k => r k + z k
  have hw_sum : ∑ k ∈ range (m + 1), w k * ((2 * m).choose k : ℤ) = (Nat.fib (2 * m) : ℤ) := by
    dsimp only [w]
    simp_rw [add_mul, sum_add_distrib, hr_sum, hz, add_zero]
  let cut := (2 * m + 1) / 6 + 1
  let width := m + 1 - cut
  have hcut : cut ≤ m + 1 := by dsimp [cut]; omega
  let c : Fin width → ℤ := fun i => w (cut + i.val)
  refine ⟨c, ?_⟩
  have hlow_cap : ∀ k < cut, (w k).natAbs ≤ 2 := by
    intro k hk
    have hc := hcap k (by omega)
    split at hc <;> omega
  rw [split_at_cut _ cut hcut] at hw_sum hcost
  have htarget : (Nat.fib (2 * m) : ℤ) - (∑ i : Fin width, c i * ((2 * m).choose (cut + i.val) : ℤ)) =
      ∑ k ∈ range cut, w k * ((2 * m).choose k : ℤ) := by
    dsimp only [c]
    linarith
  dsimp only
  rw [htarget, (h2 m).2 w hlow_cap]
  have hget (k : ℕ) (hk : k < cut) : (((List.range cut).map w)[k]?.getD 0) = w k := by
    simp [List.getElem?_eq_getElem (by simpa using hk : k < ((List.range cut).map w).length)]
  refine ⟨fun k hk => ?_, fun i => ?_, ?_⟩
  · rw [hget k hk]
    exact hlow_cap k hk
  · have hi : cut + i.val ≤ m := by have := i.isLt; omega
    exact hcap (cut + i.val) hi
  · have hlow_eq : (∑ k ∈ range cut, (((List.range cut).map w)[k]?.getD 0).natAbs) =
        ∑ k ∈ range cut, (w k).natAbs :=
      sum_congr rfl fun k hk => congrArg Int.natAbs (hget k (mem_range.mp hk))
    change (∑ k ∈ range cut, (((List.range cut).map w)[k]?.getD 0).natAbs) +
      (∑ i : Fin width, (c i).natAbs) ≤ (2 * m + 2) / 3 + 2
    rw [hlow_eq]
    exact hcost

theorem main : H1 → H2 → H3 → OMA.R_oeis_a399743_R1.H1 := by
  intro h1 h2 h3 m hm
  by_cases hsmall : (74 ≤ m ∧ m ≤ 93) ∨ (97 ≤ m ∧ m ≤ 102)
  · exact h1 m hsmall
  · have hlarge : (94 ≤ m ∧ m ≤ 96) ∨ 103 ≤ m := by omega
    let v := fun k : ℕ => (if k % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if k % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
    let r := fun k : ℕ => v k + if k = m then 0 else v (2 * m - k)
    let cut := (2 * m + 1) / 6 + 1
    let width := m + 1 - cut
    have hcut : cut ≤ m + 1 := by dsimp [cut]; omega
    have hcut_lt : cut ≤ m := by dsimp [cut]; omega
    obtain ⟨c, hlowCap, hcenterCap, hcost⟩ := h3 m hlarge
    let target : ℤ := (Nat.fib (2 * m) : ℤ) - ∑ i : Fin width, c i * ((2 * m).choose (cut + i.val) : ℤ)
    let s := (List.range cut).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := (2 * m).choose k
      let q := (2 * s.1 + w) / (2 * w)
      (s.1 - q * w, q :: s.2)) (target, [])
    have hs_sum : (∑ k ∈ range cut, (s.2[k]?.getD 0) * ((2 * m).choose k : ℤ)) = target :=
      ((h2 m).1 target).2.2
    change ∀ k < cut, (s.2[k]?.getD 0).natAbs ≤ 2 at hlowCap
    change (∑ k ∈ range cut, (s.2[k]?.getD 0).natAbs) + (∑ i : Fin width, (c i).natAbs) ≤
      (2 * m + 2) / 3 + 2 at hcost
    let w : ℕ → ℤ := fun k =>
      if k < cut then s.2[k]?.getD 0
      else if h : k - cut < width then c ⟨k - cut, h⟩ else 0
    have hlower (k : ℕ) (hk : k < cut) : w k = s.2[k]?.getD 0 := by simp [w, hk]
    have hupper (i : Fin width) : w (cut + i.val) = c i := by
      have hnot : ¬ (cut + i.val < cut) := by omega
      simp [w, hnot, i.isLt]
    have hw_cap : ∀ k ≤ m, (w k).natAbs ≤ if k = m then 1 else 2 := by
      intro k hk
      by_cases hkc : k < cut
      · have hkm : k ≠ m := by omega
        simpa only [hlower k hkc, if_neg hkm] using hlowCap k hkc
      · have hkw : k - cut < width := by dsimp [width]; omega
        let i : Fin width := ⟨k - cut, hkw⟩
        have heq : cut + i.val = k := by dsimp [i]; omega
        simpa only [← heq, hupper i] using hcenterCap i
    have hw_sum : ∑ k ∈ range (m + 1), w k * ((2 * m).choose k : ℤ) = (Nat.fib (2 * m) : ℤ) := by
      rw [split_at_cut _ cut hcut]
      have hlow_eq : (∑ k ∈ range cut, w k * ((2 * m).choose k : ℤ)) =
          ∑ k ∈ range cut, (s.2[k]?.getD 0) * ((2 * m).choose k : ℤ) :=
        sum_congr rfl fun k hk =>
          congrArg (fun x : ℤ => x * ((2 * m).choose k : ℤ)) (hlower k (mem_range.mp hk))
      rw [hlow_eq, hs_sum]
      simp only [hupper]
      dsimp only [target]
      linarith
    have hw_cost : ∑ k ∈ range (m + 1), (w k).natAbs ≤ (2 * m + 2) / 3 + 2 := by
      rw [split_at_cut _ cut hcut]
      have hlow_eq : (∑ k ∈ range cut, (w k).natAbs) =
          ∑ k ∈ range cut, (s.2[k]?.getD 0).natAbs :=
        sum_congr rfl fun k hk => congrArg Int.natAbs (hlower k (mem_range.mp hk))
      simpa only [hlow_eq, hupper] using hcost
    have hr_sum : ∑ k ∈ range (m + 1), r k * ((2 * m).choose k : ℤ) = (Nat.fib (2 * m) : ℤ) := by
      simpa only [r, v, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right,
        ↓reduceIte, show ∀ k : ℕ, 2 * k = 2 * m ↔ k = m by intro k; omega] using Fib743.baseline (2 * m)
    let z : ℕ → ℤ := fun k => if k ≤ m then w k - r k else 0
    have hrz (k : ℕ) (hk : k ≤ m) : r k + z k = w k := by
      simp only [z, if_pos hk]
      ring
    refine ⟨z, ?_, ?_, ?_⟩
    · have hz_eq : (∑ k ∈ range (m + 1), z k * ((2 * m).choose k : ℤ)) =
          ∑ k ∈ range (m + 1), (w k - r k) * ((2 * m).choose k : ℤ) := by
        apply sum_congr rfl
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
        simp [z, hkm]
      rw [hz_eq]
      simp_rw [sub_mul, sum_sub_distrib, hw_sum, hr_sum, sub_self]
    · intro k hk
      rw [hrz k hk]
      exact hw_cap k hk
    · have hcost_eq : (∑ k ∈ range (m + 1), (r k + z k).natAbs) =
          ∑ k ∈ range (m + 1), (w k).natAbs := by
        apply sum_congr rfl
        intro k hk
        rw [hrz k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
      rw [hcost_eq]
      exact hw_cost

end OMA.R_oeis_a399743_R1_H1_R1
