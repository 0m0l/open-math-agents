import OMAStatements.S_oeis_a342793
import Mathlib

namespace OMA.P_oeis_a342793

open OMA.S_oeis_a342793

theorem w_true (k : ℕ) : w (3 * k + 3) = true :: w k := by
  rw [show 3 * k + 3 = (3 * k + 2) + 1 by ring, w]
  rw [if_pos (by omega)]
  congr 2
  omega

theorem w_false (j : ℕ) : w (3 * (j / 2) + 1 + j % 2) = false :: w j := by
  rw [show 3 * (j / 2) + 1 + j % 2 = (3 * (j / 2) + j % 2) + 1 by ring, w]
  rw [if_neg (by omega)]
  congr 2
  omega

theorem w_inj : ∀ N : ℕ, ∀ m m' : ℕ, m + m' ≤ N → w m = w m' → m = m' := by
  intro N
  induction N with
  | zero => intro m m' h _; omega
  | succ N ih =>
    intro m m' hN h
    rcases m with _ | p <;> rcases m' with _ | p'
    · rfl
    · rw [w, w] at h; split_ifs at h <;> simp at h
    · rw [w, w] at h; split_ifs at h <;> simp at h
    · rw [w, w] at h
      split_ifs at h with h1 h2 h2
      · simp only [List.cons.injEq, true_and] at h
        have := ih _ _ (by omega) h
        omega
      · simp at h
      · simp at h
      · simp only [List.cons.injEq, true_and] at h
        have := ih _ _ (by omega) h
        omega

theorem w_surj : ∀ L : List Bool, ∃ k, w k = L := by
  intro L
  induction L with
  | nil => exact ⟨0, by rw [w]⟩
  | cons b L ih =>
    obtain ⟨j, hj⟩ := ih
    cases b
    · exact ⟨_, by rw [w_false, hj]⟩
    · exact ⟨_, by rw [w_true, hj]⟩

def g : List Bool → ℕ
  | [] => 1
  | b :: l => 2 * g l + (if b then 1 else 0)

theorem g_pos (l : List Bool) : 0 < g l := by
  induction l with
  | nil => simp [g]
  | cons b l ih => simp only [g]; omega

theorem bits_g (l : List Bool) : (g l).bits = l ++ [true] := by
  induction l with
  | nil => simp [g, Nat.one_bits]
  | cons b l ih =>
    cases b
    · simp only [g, Bool.false_eq_true, if_false, add_zero]
      rw [Nat.bit0_bits _ (g_pos l).ne', ih]; rfl
    · simp only [g, if_true]
      rw [Nat.bit1_bits, ih]; rfl

theorem g_surj : ∀ n : ℕ, 1 ≤ n → ∃ l, g l = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · exact ⟨[], by simp [g]; omega⟩
    · obtain ⟨l, hl⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨(n % 2 == 1) :: l, ?_⟩
      simp only [g, hl]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega

theorem key (l : List Bool) (k : ℕ) (hk : w k = l.reverse) : a (g l) = k + 1 := by
  have hs : {m : ℕ | 1 ≤ m ∧ w m = (Nat.bits (g l)).reverse} = {3 * k + 3} := by
    ext m
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, bits_g, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    constructor
    · rintro ⟨_, hm⟩
      rw [← hk, ← w_true] at hm
      exact w_inj _ _ _ le_rfl hm
    · rintro rfl
      exact ⟨by omega, by rw [w_true, hk] <;> simp⟩
  unfold a A342786
  rw [hs, csInf_singleton]
  omega

end OMA.P_oeis_a342793

open OMA.S_oeis_a342793 OMA.P_oeis_a342793 in
theorem OMA.solution : type_of% @OMA.S_oeis_a342793.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨l, rfl⟩ := g_surj n hn
    obtain ⟨k, hk⟩ := w_surj l.reverse
    show 1 ≤ a (g l)
    rw [key l k hk]; omega
  · intro n hn n' hn' e
    obtain ⟨l, rfl⟩ := g_surj n hn
    obtain ⟨l', rfl⟩ := g_surj n' hn'
    obtain ⟨k, hk⟩ := w_surj l.reverse
    obtain ⟨k', hk'⟩ := w_surj l'.reverse
    rw [key l k hk, key l' k' hk'] at e
    have : k = k' := by omega
    subst this
    rw [hk] at hk'
    rw [List.reverse_inj.mp hk']
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by simp at hj; omega⟩
    refine ⟨g (w k).reverse, Nat.one_le_iff_ne_zero.mpr (g_pos _).ne', ?_⟩
    exact key _ k (by simp)
