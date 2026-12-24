import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1

open Finset

private theorem split_four_pieces (cut m : ℕ) (hc2 : 2 ≤ cut) (hcm : cut ≤ m) (f : ℕ → ℤ) :
    (∑ j ∈ range (cut - 2), f j) + f (cut - 2) + f (cut - 1) + (∑ j ∈ Ico cut m, f j) =
      ∑ j ∈ range m, f j := by
  let r : ℕ := cut - 2
  have hr1 : cut - 1 = r + 1 := by dsimp [r]; omega
  have hrc : cut = r + 2 := by dsimp [r]; omega
  have hr0 : cut - 2 = r := rfl
  rw [ ← Finset.sum_range_add_sum_Ico f hcm]
  rw [hr0, hr1, hrc, sum_range_succ f (r + 1), sum_range_succ f r]

private theorem sg_add_succ (k m : ℕ) (hk : k < m) (q : ℕ → ℤ) :
    let sg := fun i : ℕ => ∑ j ∈ Ico i m, (-1 : ℤ) ^ (j - i) * (((j - i + 1 : ℕ) : ℤ) * q j)
    sg k + sg (k + 1) = ∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * q j := by
  intro sg
  have hsplit_sg : sg k = q k +
      ∑ j ∈ Ico (k + 1) m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j) := by
    dsimp only [sg]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, Nat.zero_add, Nat.cast_one, one_mul]
  have hsplit_u : (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * q j) =
      q k + ∑ j ∈ Ico (k + 1) m, (-1 : ℤ) ^ (j - k) * q j := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.sub_self, pow_zero, one_mul]
  rw [hsplit_sg, hsplit_u]
  dsimp only [sg]
  rw [add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hjk : k + 1 ≤ j := (mem_Ico.mp hj).1
  let t : ℕ := j - (k + 1)
  have he1 : j - (k + 1) = t := rfl
  have he0 : j - k = t + 1 := by omega
  rw [he0, he1, pow_succ]
  push_cast
  ring

private theorem u_add_succ (j m : ℕ) (hj : j < m) (q : ℕ → ℤ) :
    let u := fun i : ℕ => ∑ r ∈ Ico i m, (-1 : ℤ) ^ (r - i) * q r
    u j + u (j + 1) = q j := by
  intro u
  have hsplit : u j = q j + ∑ r ∈ Ico (j + 1) m, (-1 : ℤ) ^ (r - j) * q r := by
    dsimp only [u]
    rw [Finset.sum_eq_sum_Ico_succ_bot hj]
    simp only [Nat.sub_self, pow_zero, one_mul]
  rw [hsplit]
  dsimp only [u]
  rw [add_assoc]
  suffices hcancel : (∑ r ∈ Ico (j + 1) m, (-1 : ℤ) ^ (r - j) * q r) +
      (∑ r ∈ Ico (j + 1) m, (-1 : ℤ) ^ (r - (j + 1)) * q r) = 0 by
    linarith
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro r hr
  have hrj : j + 1 ≤ r := (mem_Ico.mp hr).1
  rw [show r - j = (r - (j + 1)) + 1 by omega, pow_succ]
  ring

private theorem green_helmholtz_pde (m : ℕ) (q : ℕ → ℤ) (c₀ : ℤ) :
    let E := fun k : ℕ =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    ∀ j < m, E j + 2 * E (j + 1) + E (j + 2) + (if j + 2 = m then c₀ else 0) = q j := by
  intro E j hj
  let sg := fun i : ℕ => ∑ r ∈ Ico i m, (-1 : ℤ) ^ (r - i) * (((r - i + 1 : ℕ) : ℤ) * q r)
  let u := fun i : ℕ => ∑ r ∈ Ico i m, (-1 : ℤ) ^ (r - i) * q r
  by_cases hjm1 : j + 1 = m
  · rw [if_neg (by omega : j + 2 ≠ m)]
    have hEj : E j = sg j + (-1 : ℤ) ^ (m - j) * (2 * c₀) := by
      dsimp only [E, sg]
      rw [if_pos hj]
    have hEj1 : E (j + 1) = c₀ := by
      dsimp only [E]
      rw [if_neg (by omega), if_pos hjm1]
    have hEj2 : E (j + 2) = 0 := by
      dsimp only [E]
      rw [if_neg (by omega), if_neg (by omega)]
    have hsing : Ico j m = {j} := by
      ext x
      simp only [mem_Ico, mem_singleton]
      omega
    have hsgj : sg j = q j := by
      dsimp only [sg]
      rw [hsing, sum_singleton]
      simp
    rw [hEj, hEj1, hEj2, hsgj, show m - j = 1 by omega]
    ring
  · have hj1_lt : j + 1 < m := by omega
    have hsg0 := sg_add_succ j m hj q
    change sg j + sg (j + 1) = u j at hsg0
    have hsg1 := sg_add_succ (j + 1) m hj1_lt q
    change sg (j + 1) + sg (j + 2) = u (j + 1) at hsg1
    have hu0 := u_add_succ j m hj q
    change u j + u (j + 1) = q j at hu0
    have hEj : E j = sg j + (-1 : ℤ) ^ (m - j) * (2 * c₀) := by
      dsimp only [E, sg]
      rw [if_pos hj]
    have hEj1 : E (j + 1) = sg (j + 1) + (-1 : ℤ) ^ (m - (j + 1)) * (2 * c₀) := by
      dsimp only [E, sg]
      rw [if_pos hj1_lt]
    have hpow0 : (-1 : ℤ) ^ (m - j) * (2 * c₀) = - ((-1 : ℤ) ^ (m - (j + 1)) * (2 * c₀)) := by
      rw [show m - j = (m - (j + 1)) + 1 by omega, pow_succ]
      ring
    by_cases hjm2 : j + 2 = m
    · rw [if_pos hjm2]
      have hEj2 : E (j + 2) = c₀ := by
        dsimp only [E]
        rw [if_neg (by omega), if_pos hjm2]
      have hsg2 : sg (j + 2) = 0 := by
        dsimp only [sg]
        rw [hjm2]
        simp
      have hm_j1 : m - (j + 1) = 1 := by omega
      rw [hEj, hEj1, hEj2, hpow0, hm_j1]
      rw [hsg2] at hsg1
      linarith
    · rw [if_neg hjm2]
      have hj2_lt : j + 2 < m := by omega
      have hEj2 : E (j + 2) = sg (j + 2) + (-1 : ℤ) ^ (m - (j + 2)) * (2 * c₀) := by
        dsimp only [E, sg]
        rw [if_pos hj2_lt]
      have hpow1 : (-1 : ℤ) ^ (m - (j + 1)) * (2 * c₀) =
          - ((-1 : ℤ) ^ (m - (j + 2)) * (2 * c₀)) := by
        rw [show m - (j + 1) = (m - (j + 2)) + 1 by omega, pow_succ]
        ring
      rw [hEj, hEj1, hEj2, hpow0, hpow1]
      linarith

private theorem unique_of_helmholtz (m : ℕ) (E₁ E₂ : ℕ → ℤ) (c₀ : ℤ)
    (h1m : E₁ m = c₀) (h2m : E₂ m = c₀)
    (h1m1 : E₁ (m + 1) = 0) (h2m1 : E₂ (m + 1) = 0)
    (hpde : ∀ j < m,
      E₁ j + 2 * E₁ (j + 1) + E₁ (j + 2) + (if j + 2 = m then c₀ else 0) =
        E₂ j + 2 * E₂ (j + 1) + E₂ (j + 2) + (if j + 2 = m then c₀ else 0)) :
    ∀ d ≤ m + 1, E₁ (m + 1 - d) = E₂ (m + 1 - d) := by
  intro d
  induction d using Nat.twoStepInduction with
  | zero =>
    intro _
    simp [h1m1, h2m1]
  | one =>
    intro _
    simpa only [Nat.add_sub_cancel] using h1m.trans h2m.symm
  | more d ih0 ih1 =>
    intro hd
    have he0 := ih0 (by omega)
    have he1 := ih1 (by omega)
    let j : ℕ := m + 1 - (d + 2)
    have hj_lt : j < m := by dsimp [j]; omega
    have hj1 : j + 1 = m + 1 - (d + 1) := by dsimp [j]; omega
    have hj2 : j + 2 = m + 1 - d := by dsimp [j]; omega
    have hstep := hpde j hj_lt
    rw [hj1, hj2, he0, he1] at hstep
    change E₁ j = E₂ j
    linarith

theorem prove_h1 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro m hm
  let cut := m / 3 + 1
  have hcut2 : 2 ≤ cut := by dsimp [cut]; omega
  have hcut1_lt : cut + 1 < m := by dsimp [cut]; omega
  have hcut_le : cut ≤ m := by omega
  constructor
  · intro δ q c₀
    let eG := fun k : ℕ =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    let Q := fun j : ℕ =>
      if j < cut - 2 then δ j + 2 * δ (j + 1) + δ (j + 2)
      else if j = cut - 2 then δ (cut - 2) + 2 * δ (cut - 1) + eG cut
      else if j = cut - 1 then δ (cut - 1) + 2 * eG cut + eG (cut + 1)
      else q j
    let E := fun k : ℕ =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * Q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    have hsum :
        (∑ j ∈ range (cut - 2), (δ j + 2 * δ (j + 1) + δ (j + 2)) * ((2 * m - 2).choose j : ℤ)) +
          (δ (cut - 2) + 2 * δ (cut - 1) + eG cut) * ((2 * m - 2).choose (cut - 2) : ℤ) +
          (δ (cut - 1) + 2 * eG cut + eG (cut + 1)) * ((2 * m - 2).choose (cut - 1) : ℤ) +
          (∑ j ∈ Ico cut m, q j * ((2 * m - 2).choose j : ℤ)) =
        ∑ j ∈ range m, Q j * ((2 * m - 2).choose j : ℤ) := by
      rw [← split_four_pieces cut m hcut2 hcut_le (fun j => Q j * ((2 * m - 2).choose j : ℤ))]
      have hp1 : (∑ j ∈ range (cut - 2), (δ j + 2 * δ (j + 1) + δ (j + 2)) * ((2 * m - 2).choose j : ℤ)) =
          ∑ j ∈ range (cut - 2), Q j * ((2 * m - 2).choose j : ℤ) := by
        apply sum_congr rfl
        intro j hj
        have hlt : j < cut - 2 := mem_range.mp hj
        dsimp only [Q]
        rw [if_pos hlt]
      have hp2 : Q (cut - 2) = δ (cut - 2) + 2 * δ (cut - 1) + eG cut := by
        dsimp only [Q]
        rw [if_neg (by omega), if_pos rfl]
      have hp3 : Q (cut - 1) = δ (cut - 1) + 2 * eG cut + eG (cut + 1) := by
        dsimp only [Q]
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      have hp4 : (∑ j ∈ Ico cut m, q j * ((2 * m - 2).choose j : ℤ)) =
          ∑ j ∈ Ico cut m, Q j * ((2 * m - 2).choose j : ℤ) := by
        apply sum_congr rfl
        intro j hj
        have hge : cut ≤ j := (mem_Ico.mp hj).1
        dsimp only [Q]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hp1, hp2, hp3, hp4]
    let ε : ℕ → ℤ := fun k => if k < cut then δ k else eG k
    have hEm : E m = c₀ := by dsimp only [E]; rw [if_neg (by omega), if_pos rfl]
    have hεm : ε m = c₀ := by
      dsimp only [ε, eG]
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hEm1 : E (m + 1) = 0 := by dsimp only [E]; rw [if_neg (by omega), if_neg (by omega)]
    have hεm1 : ε (m + 1) = 0 := by
      dsimp only [ε, eG]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hEpde := green_helmholtz_pde m Q c₀
    change ∀ j < m, E j + 2 * E (j + 1) + E (j + 2) + (if j + 2 = m then c₀ else 0) = Q j at hEpde
    have hqpde := green_helmholtz_pde m q c₀
    change ∀ j < m, eG j + 2 * eG (j + 1) + eG (j + 2) + (if j + 2 = m then c₀ else 0) = q j at hqpde
    have hεpde : ∀ j < m, ε j + 2 * ε (j + 1) + ε (j + 2) + (if j + 2 = m then c₀ else 0) = Q j := by
      intro j hj
      by_cases hjc2 : j < cut - 2
      · dsimp only [ε, Q]
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
          if_neg (by omega : j + 2 ≠ m), if_pos hjc2]
        ring
      · by_cases hje2 : j = cut - 2
        · subst hje2
          dsimp only [ε, Q]
          rw [if_pos (by omega), if_pos (by omega), if_neg (by omega : ¬ (cut - 2 + 2 < cut)),
            if_neg (by omega : cut - 2 + 2 ≠ m), if_neg (by omega), if_pos rfl]
          rw [show cut - 2 + 1 = cut - 1 by omega, show cut - 2 + 2 = cut by omega]
          ring
        · by_cases hje1 : j = cut - 1
          · subst hje1
            dsimp only [ε, Q]
            rw [if_pos (by omega), if_neg (by omega : ¬ (cut - 1 + 1 < cut)),
              if_neg (by omega : ¬ (cut - 1 + 2 < cut)),
              if_neg (by omega : cut - 1 + 2 ≠ m),
              if_neg (by omega), if_neg (by omega), if_pos rfl]
            rw [show cut - 1 + 1 = cut by omega, show cut - 1 + 2 = cut + 1 by omega]
            ring
          · have hj_ge : cut ≤ j := by omega
            have hε0 : ε j = eG j := by dsimp only [ε]; rw [if_neg (by omega)]
            have hε1 : ε (j + 1) = eG (j + 1) := by dsimp only [ε]; rw [if_neg (by omega)]
            have hε2 : ε (j + 2) = eG (j + 2) := by dsimp only [ε]; rw [if_neg (by omega)]
            have hQj : Q j = q j := by
              dsimp only [Q]
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            rw [hε0, hε1, hε2, hQj]
            exact hqpde j hj
    have huniq : ∀ k ≤ m, E k = ε k := by
      intro k hk
      have hu := unique_of_helmholtz m E ε c₀ hEm hεm hEm1 hεm1
        (fun j hj => (hEpde j hj).trans (hεpde j hj).symm) (m + 1 - k) (by omega)
      simpa only [show m + 1 - (m + 1 - k) = k by omega] using hu
    refine ⟨hsum, ?_, ?_⟩
    · intro k hk
      change E k = δ k
      rw [huniq k (by omega)]
      dsimp only [ε]
      rw [if_pos hk]
    · intro k hk
      obtain ⟨hk_lo, hk_hi⟩ := mem_Ico.mp hk
      change E k = eG k
      rw [huniq k (by omega)]
      dsimp only [ε]
      rw [if_neg (by omega)]
  · intro Q c₀
    let E := fun k : ℕ =>
      if k < m then
        (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * Q j)) +
          (-1 : ℤ) ^ (m - k) * (2 * c₀)
      else if k = m then c₀ else 0
    have hEpde := green_helmholtz_pde m Q c₀
    change ∀ j < m, E j + 2 * E (j + 1) + E (j + 2) + (if j + 2 = m then c₀ else 0) = Q j at hEpde
    refine ⟨hEpde, ?_⟩
    rw [← split_four_pieces cut m hcut2 hcut_le (fun j => Q j * ((2 * m - 2).choose j : ℤ))]
    have hp1 : (∑ j ∈ range (cut - 2), (E j + 2 * E (j + 1) + E (j + 2)) * ((2 * m - 2).choose j : ℤ)) =
        ∑ j ∈ range (cut - 2), Q j * ((2 * m - 2).choose j : ℤ) := by
      apply sum_congr rfl
      intro j hj
      have hlt : j < cut - 2 := mem_range.mp hj
      have heq := hEpde j (by omega)
      rw [if_neg (by omega : j + 2 ≠ m), add_zero] at heq
      rw [heq]
    have hp2 : E (cut - 2) + 2 * E (cut - 1) + E cut = Q (cut - 2) := by
      have heq := hEpde (cut - 2) (by omega)
      rw [show cut - 2 + 1 = cut - 1 by omega, show cut - 2 + 2 = cut by omega,
        if_neg (by omega : cut ≠ m), add_zero] at heq
      exact heq
    have hp3 : E (cut - 1) + 2 * E cut + E (cut + 1) = Q (cut - 1) := by
      have heq := hEpde (cut - 1) (by omega)
      rw [show cut - 1 + 1 = cut by omega, show cut - 1 + 2 = cut + 1 by omega,
        if_neg (by omega : cut + 1 ≠ m), add_zero] at heq
      exact heq
    rw [hp1, hp2, hp3]

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1.prove_h1
