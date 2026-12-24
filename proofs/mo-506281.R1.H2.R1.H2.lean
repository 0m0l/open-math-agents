import OMAReductions.R_mo_506281_R1_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
A bit at position j records a subset with sum j. Complementation inside the
proper divisors replaces the target n by the excess h. This lets us discard
large divisors and truncate the bit vector after every shift.
-/

namespace ExcessScan

open Finset

private def scan (h : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun d b => (b ||| (b <<< d)) % 2^(h+1)) 1

private theorem reach (h : ℕ) (l : List ℕ) (hl : l.Nodup) (j : ℕ) (hj : j ≤ h) :
    (scan h l).testBit j = true ↔ ∃ s ⊆ l.toFinset, ∑ x ∈ s, x = j := by
  induction l generalizing j with
  | nil =>
    change Nat.testBit (2^0) j = true ↔ _
    rw [Nat.testBit_two_pow]
    simp
  | cons d l ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hl
    change Nat.testBit ((scan h l ||| (scan h l <<< d)) % 2^(h+1)) j = true ↔ _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
      List.toFinset_cons]
    simp only [show j < h+1 by omega, decide_true, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih hn j hj, ih hn (j-d) (by omega)]
    constructor
    · rintro (⟨s, hs, he⟩ | ⟨hjd, s, hs, he⟩)
      · exact ⟨s, hs.trans (subset_insert _ _), he⟩
      · have hds : d ∉ s := fun hd' => hd (List.mem_toFinset.mp (hs hd'))
        refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
        rw [sum_insert hds, he]
        omega
    · rintro ⟨s, hs, he⟩
      by_cases hds : d ∈ s
      · have hsum := add_sum_erase s (fun x => x) hds
        right
        refine ⟨by omega, s.erase d, ?_, by omega⟩
        intro x hx
        exact (mem_insert.mp (hs (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      · left
        refine ⟨s, ?_, he⟩
        intro x hx
        exact (mem_insert.mp (hs hx)).resolve_left (fun e => hds (e ▸ hx))

private lemma flip (D : Finset ℕ) (a b : ℕ) (ht : ∑ i ∈ D, i = a+b)
    (hs : ∃ s ⊆ D, ∑ i ∈ s, i = a) : ∃ s ⊆ D, ∑ i ∈ s, i = b := by
  obtain ⟨s, hs, he⟩ := hs
  refine ⟨D \ s, sdiff_subset, ?_⟩
  have h := sum_sdiff hs (f := fun i => i)
  omega

end ExcessScan

open ExcessScan ArithmeticFunction Finset

theorem OMA.solution : OMA.R_mo_506281_R1_H2_R1.H2 := by
  intro n h hn hh he
  let l := (List.range (h+1)).filter (fun d => decide (d ∣ n ∧ d < n))
  have hl : l.Nodup := List.nodup_range.filter _
  have ht : ∑ i ∈ n.properDivisors, i = n+h := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at he
    omega
  have hab : n.Abundant := by unfold Nat.Abundant; omega
  have hit : (scan h l).testBit h = true ↔ n.Pseudoperfect := by
    rw [reach h l hl h le_rfl]
    constructor
    · rintro ⟨s, hs, heq⟩
      refine ⟨hn, flip n.properDivisors h n (by omega) ⟨s, ?_, heq⟩⟩
      intro x hx
      exact Nat.mem_properDivisors.mpr (of_decide_eq_true
        (List.mem_filter.mp (List.mem_toFinset.mp (hs hx))).2)
    · rintro ⟨_, hs⟩
      obtain ⟨s, hs, heq⟩ := flip _ n h ht hs
      refine ⟨s, ?_, heq⟩
      intro x hx
      have hle := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hx
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega), decide_eq_true (Nat.mem_properDivisors.mp (hs hx))⟩)
  change n.Abundant ∧ ¬n.Pseudoperfect ↔ (scan h l).testBit h = false
  rw [← hit]
  simp [hab]
