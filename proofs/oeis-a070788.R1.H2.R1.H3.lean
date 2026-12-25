import OMAReductions.R_oeis_a070788_R1_H2_R1
import Mathlib

-- Credit: @pankajarm. A collision at different widths forces a single carry.
open OMA.S_oeis_a070788

theorem OMA.solution : OMA.R_oeis_a070788_R1_H2_R1.H3 := by
  intro n m hlen heq L
  have hlo : 10^L ≤ m := (Nat.lt_digits_length_iff (by decide : 1 < 10) m).mp hlen
  have hsum : m + rev m < 2 * 10^L := by
    have hn : n < 10^L := Nat.lt_base_pow_length_digits (by decide)
    have hr : rev n < 10^L := by
      simpa only [rev, L, List.length_reverse] using Nat.ofDigits_lt_base_pow_length
        (l := (Nat.digits 10 n).reverse) (by decide : 1 < 10)
        (fun _ h => Nat.digits_lt_base (by decide) (List.mem_reverse.mp h))
    unfold T at heq
    omega
  have hhi : m < 2 * 10^L := by omega
  have hwidth : (Nat.digits 10 m).length = L + 1 := by
    have h : (Nat.digits 10 m).length ≤ L+1 := by
      apply (Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr
      rw [pow_succ]
      omega
    exact le_antisymm h hlen
  have hu : m % 10 = 0 := by
    have h : rev m < 10^L := by omega
    unfold rev at h
    rw [← Nat.head!_digits (by decide : (10 : ℕ) ≠ 1)]
    cases hd : Nat.digits 10 m with
    | nil => simp
    | cons d ds =>
      rw [hd, List.length_cons] at hwidth
      rw [hd, Nat.ofDigits_reverse_cons, Nat.succ.inj hwidth] at h
      have hz : d = 0 := by
        by_contra! hne
        have := Nat.mul_le_mul_left (10^L) (show 1 ≤ d by omega)
        omega
      simp [hz]
  refine ⟨hlo, hhi, hu, ?_⟩
  rw [heq, T, Nat.add_mod, hu, zero_add, Nat.mod_mod, rev]
  have hlen' : (Nat.digits 10 m).reverse.length = L+1 := by rw [List.length_reverse, hwidth]
  have hm : Nat.ofDigits 10 (Nat.digits 10 m).reverse.reverse = m := by
    rw [List.reverse_reverse, Nat.ofDigits_digits]
  cases hd : (Nat.digits 10 m).reverse with
  | nil => simp [hd] at hlen'
  | cons d ds =>
    rw [hd, List.length_cons] at hlen'
    have hw := Nat.succ.inj hlen'
    rw [hd, Nat.ofDigits_reverse_cons, hw] at hm
    have htail : Nat.ofDigits 10 ds.reverse < 10^L := by
      rw [← hw, ← List.length_reverse (as := ds)]
      apply Nat.ofDigits_lt_base_pow_length (by decide)
      intro a ha
      apply Nat.digits_lt_base (m := m) (by decide)
      rw [← List.mem_reverse, hd]
      exact List.mem_cons_of_mem d (List.mem_reverse.mp ha)
    have hone : d = 1 := by
      rcases d with _ | _ | d
      · simp at hm
        omega
      · rfl
      · have := Nat.mul_le_mul_left (10^L) (show 2 ≤ d + 1 + 1 by omega)
        omega
    rw [hone, Nat.ofDigits_cons]
    omega
