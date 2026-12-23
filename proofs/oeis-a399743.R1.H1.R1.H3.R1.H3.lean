import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H3

open Finset

private theorem center_choose_double (n : ℕ) :
    ((2 * n + 2).choose (n + 1) : ℤ) = 2 * ((2 * n + 1).choose n : ℤ) := by
  have h1 : (2 * n + 2).choose (n + 1) = (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) :=
    Nat.choose_succ_succ (2 * n + 1) n
  have h2 : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    have hsym := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
    simpa only [show 2 * n + 1 - n = n + 1 by omega] using hsym
  rw [h1, h2]
  push_cast
  ring

private theorem sum_ico_succ_shift (g : ℕ → ℤ) (b n : ℕ) :
    ∑ k ∈ Ico (b + 1) (n + 1), g k = ∑ j ∈ Ico b n, g (j + 1) := by
  rw [Finset.sum_Ico_eq_sum_range g (b + 1) (n + 1),
    Finset.sum_Ico_eq_sum_range (fun j => g (j + 1)) b n,
    show n + 1 - (b + 1) = n - b by omega]
  apply sum_congr rfl
  intro x _
  congr 1
  omega

private theorem truncated_even_to_odd (b n : ℕ) (hbn : b < n) (f : ℕ → ℤ) :
    ∑ k ∈ Ico (b + 1) (n + 2), f k * ((2 * n + 2).choose k : ℤ) =
      f (b + 1) * ((2 * n + 1).choose b : ℤ) +
        ∑ k ∈ Ico (b + 1) (n + 1),
          (f k + if k + 1 = n + 1 then 2 * f (n + 1) else f (k + 1)) * ((2 * n + 1).choose k : ℤ) := by
  rw [Finset.sum_Ico_succ_top (show b + 1 ≤ n + 1 by omega), center_choose_double n]
  rw [sum_ico_succ_shift (fun k => f k * ((2 * n + 2).choose k : ℤ)) b n]
  have hpascal : ∀ j : ℕ,
      f (j + 1) * ((2 * n + 2).choose (j + 1) : ℤ) =
        f (j + 1) * ((2 * n + 1).choose j : ℤ) + f (j + 1) * ((2 * n + 1).choose (j + 1) : ℤ) := by
    intro j
    rw [Nat.choose_succ_succ (2 * n + 1) j, Nat.cast_add]
    ring
  simp_rw [hpascal]
  rw [sum_add_distrib,
    ← sum_ico_succ_shift (fun k => f k * ((2 * n + 1).choose k : ℤ)) b n]
  rw [Finset.sum_eq_sum_Ico_succ_bot hbn (fun j => f (j + 1) * ((2 * n + 1).choose j : ℤ))]
  simp_rw [add_mul]
  rw [sum_add_distrib]
  rw [Finset.sum_Ico_succ_top (show b + 1 ≤ n by omega)
    (fun k => (if k + 1 = n + 1 then 2 * f (n + 1) else f (k + 1)) * ((2 * n + 1).choose k : ℤ))]
  have hinner : (∑ k ∈ Ico (b + 1) n,
      (if k + 1 = n + 1 then 2 * f (n + 1) else f (k + 1)) * ((2 * n + 1).choose k : ℤ)) =
      ∑ k ∈ Ico (b + 1) n, f (k + 1) * ((2 * n + 1).choose k : ℤ) := by
    apply sum_congr rfl
    intro k hk
    have hne : k + 1 ≠ n + 1 := by have := (mem_Ico.mp hk).2; omega
    rw [if_neg hne]
  rw [hinner, if_pos rfl]
  ring

private theorem forward_adj (m : ℕ) (u : ℕ → ℤ) (c₀ : ℤ) :
    let e := fun k : ℕ =>
      if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    ∀ k < m, e k + (if k + 1 = m then 2 * e m else e (k + 1)) = u k := by
  intro e k hk
  by_cases hkm : k + 1 = m
  · have hsing : Ico k m = {k} := by
      ext x
      simp only [mem_Ico, mem_singleton]
      omega
    have hek : e k = u k - 2 * c₀ := by
      dsimp only [e]
      rw [if_pos hk, hsing, sum_singleton, show m - k = 1 by omega]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
      ring
    have hem : e m = c₀ := by simp [e]
    rw [if_pos hkm, hek, hem]
    ring
  · have hk1 : k + 1 < m := by omega
    have htail : (∑ r ∈ Ico (k + 1) m, (-1 : ℤ) ^ (r - k) * u r) =
        - (∑ r ∈ Ico (k + 1) m, (-1 : ℤ) ^ (r - (k + 1)) * u r) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro r hr
      have hrk : k + 1 ≤ r := (mem_Ico.mp hr).1
      rw [show r - k = (r - (k + 1)) + 1 by omega, pow_succ]
      ring
    have hek : e k = u k + (∑ r ∈ Ico (k + 1) m, (-1 : ℤ) ^ (r - k) * u r) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀) := by
      dsimp only [e]
      rw [if_pos hk, Finset.sum_eq_sum_Ico_succ_bot hk]
      simp only [Nat.sub_self, pow_zero, one_mul]
    have hek1 : e (k + 1) = (∑ r ∈ Ico (k + 1) m, (-1 : ℤ) ^ (r - (k + 1)) * u r) +
        (-1 : ℤ) ^ (m - (k + 1)) * (2 * c₀) := by
      dsimp only [e]
      rw [if_pos hk1]
    have hpow : (-1 : ℤ) ^ (m - k) * (2 * c₀) = - ((-1 : ℤ) ^ (m - (k + 1)) * (2 * c₀)) := by
      rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]
      ring
    rw [if_neg hkm, hek, htail, hpow, hek1]
    ring

private theorem reconstruct_step (m : ℕ) (e₀ : ℕ → ℤ) :
    let u := fun k : ℕ => e₀ k + if k + 1 = m then 2 * e₀ m else e₀ (k + 1)
    ∀ d : ℕ, 1 ≤ d → d ≤ m →
      (∑ r ∈ Ico (m - d) m, (-1 : ℤ) ^ (r - (m - d)) * u r) +
        (-1 : ℤ) ^ d * (2 * e₀ m) = e₀ (m - d) := by
  intro u d
  induction d with
  | zero => omega
  | succ d ih =>
    intro _ hdm
    by_cases hd0 : d = 0
    · subst hd0
      have hsing : Ico (m - 1) m = {m - 1} := by
        ext x
        simp only [mem_Ico, mem_singleton]
        omega
      have hu : u (m - 1) = e₀ (m - 1) + 2 * e₀ m := by
        dsimp only [u]
        rw [if_pos (by omega)]
      rw [Nat.zero_add, hsing, sum_singleton]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one, hu]
      ring
    · have hd1 : 1 ≤ d := by omega
      have hprev := ih hd1 (by omega)
      have hlt : m - (d + 1) < m := by omega
      have hsucc : m - (d + 1) + 1 = m - d := by omega
      have hne : m - (d + 1) + 1 ≠ m := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      have hu : u (m - (d + 1)) = e₀ (m - (d + 1)) + e₀ (m - d) := by
        dsimp only [u]
        rw [if_neg hne, hsucc]
      have htail : (∑ r ∈ Ico (m - (d + 1) + 1) m, (-1 : ℤ) ^ (r - (m - (d + 1))) * u r) =
          - (∑ r ∈ Ico (m - d) m, (-1 : ℤ) ^ (r - (m - d)) * u r) := by
        rw [hsucc, ← sum_neg_distrib]
        apply sum_congr rfl
        intro r hr
        have hrm : m - d ≤ r := (mem_Ico.mp hr).1
        rw [show r - (m - (d + 1)) = (r - (m - d)) + 1 by omega, pow_succ]
        ring
      simp only [Nat.sub_self, pow_zero, one_mul, hu, htail, pow_succ]
      linarith

theorem prove_h3 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1.H3 := by
  intro m hm
  let cut := m / 3 + 1
  constructor
  · intro u c₀
    let e := fun k : ℕ =>
      if k < m then (∑ r ∈ Ico k m, (-1 : ℤ) ^ (r - k) * u r) + (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    have hem : e m = c₀ := by simp [e]
    refine ⟨hem, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    let b : ℕ := (n + 1) / 3
    have hcut_b : cut = b + 1 := rfl
    have hbn : b < n := by dsimp [b]; omega
    change (∑ k ∈ Ico (b + 1) (n + 2), e k * ((2 * (n + 1)).choose k : ℤ)) =
      e (b + 1) * ((2 * (n + 1) - 1).choose (b + 1 - 1) : ℤ) +
        ∑ k ∈ Ico (b + 1) (n + 1), u k * ((2 * (n + 1) - 1).choose k : ℤ)
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, show 2 * n + 2 - 1 = 2 * n + 1 by omega,
      show b + 1 - 1 = b by omega, truncated_even_to_odd b n hbn e]
    have hadj : ∀ k < n + 1,
        e k + (if k + 1 = n + 1 then 2 * e (n + 1) else e (k + 1)) = u k :=
      forward_adj (n + 1) u c₀
    congr 1
    apply sum_congr rfl
    intro k hk
    have hkn : k < n + 1 := (mem_Ico.mp hk).2
    rw [hadj k hkn]
  · intro e₀
    dsimp only
    intro k hk
    by_cases hkm : k < m
    · rw [if_pos hkm]
      have hrec := reconstruct_step m e₀ (m - k) (by omega) (by omega)
      simpa only [show m - (m - k) = k by omega] using hrec
    · have heq : k = m := by omega
      rw [if_neg hkm, if_pos heq, heq]

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1.H3 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H3.prove_h3
