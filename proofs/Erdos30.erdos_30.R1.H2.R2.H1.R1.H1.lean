import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2_H1_R1
import Mathlib

-- Step Erdos30.erdos_30.R1.H2.R2.H1.R1.H1: The square of the window count is a double sum of products of indicators; for marks x <= y the two windows share x + t - y points of the range; the diagonal gives |A| t, the two off-diagonal halves agree by swapping, and pairs at distance at least t contribute nothing.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1.H1 := by
  show ∀ (A : Finset ℕ) (a b t : ℕ), A ⊆ Finset.Icc a b → (∑ j ∈ Finset.Ico a (b + t), ((A.filter (fun x => x ≤ j ∧ j < x + t)).card : ℝ) ^ 2) = (A.card : ℝ) * t + 2 * ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < t), ((t : ℝ) - ↑(p.2 - p.1))
  intro A a b t hA
  -- overlap of two windows whose left ends are x ≤ y
  have hT : ∀ x ∈ A, ∀ y ∈ A, x ≤ y →
      ∑ j ∈ Finset.Ico a (b + t), (if x ≤ j ∧ j < x + t then (1 : ℝ) else 0) *
          (if y ≤ j ∧ j < y + t then (1 : ℝ) else 0) = ((x + t - y : ℕ) : ℝ) := by
    intro x hx y hy hxy
    have hxa := Finset.mem_Icc.mp (hA hx)
    have hya := Finset.mem_Icc.mp (hA hy)
    have h1 : ∀ j ∈ Finset.Ico a (b + t), (if x ≤ j ∧ j < x + t then (1 : ℝ) else 0) *
          (if y ≤ j ∧ j < y + t then (1 : ℝ) else 0)
        = if y ≤ j ∧ j < x + t then (1 : ℝ) else 0 := by
      intro j _
      by_cases h : y ≤ j ∧ j < x + t
      · have hx' : x ≤ j ∧ j < x + t := ⟨by omega, h.2⟩
        have hy' : y ≤ j ∧ j < y + t := ⟨h.1, by omega⟩
        rw [if_pos hx', if_pos hy', if_pos h, mul_one]
      · rw [if_neg h]
        by_cases hx' : x ≤ j ∧ j < x + t
        · have hy' : ¬ (y ≤ j ∧ j < y + t) := fun hy' => h ⟨hy'.1, hx'.2⟩
          rw [if_neg hy', mul_zero]
        · rw [if_neg hx', zero_mul]
    have h2 : (Finset.Ico a (b + t)).filter (fun j => y ≤ j ∧ j < x + t) = Finset.Ico y (x + t) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        exact ⟨⟨by omega, by omega⟩, h⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_boole, h2, Nat.card_Ico]
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → ℝ, ∀ p, F p = ∑ j ∈ Finset.Ico a (b + t),
      (if p.1 ≤ j ∧ j < p.1 + t then (1 : ℝ) else 0) *
        (if p.2 ≤ j ∧ j < p.2 + t then (1 : ℝ) else 0) := ⟨_, fun _ => rfl⟩
  have hF1 : ∀ p ∈ A ×ˢ A, p.1 ≤ p.2 → F p = ((p.1 + t - p.2 : ℕ) : ℝ) := by
    intro p hp hle
    rw [hF]
    exact hT p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2 hle
  have hF2 : ∀ p ∈ A ×ˢ A, p.2 ≤ p.1 → F p = ((p.2 + t - p.1 : ℕ) : ℝ) := by
    intro p hp hle
    rw [hF, ← hT p.2 (Finset.mem_product.mp hp).2 p.1 (Finset.mem_product.mp hp).1 hle]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  -- the square of a count is a double sum of products of indicators
  have hsq : ∀ j : ℕ, ((A.filter (fun x => x ≤ j ∧ j < x + t)).card : ℝ) ^ 2
      = ∑ x ∈ A, ∑ y ∈ A, (if x ≤ j ∧ j < x + t then (1 : ℝ) else 0) *
          (if y ≤ j ∧ j < y + t then (1 : ℝ) else 0) := by
    intro j
    rw [← Finset.sum_boole, sq, Finset.sum_mul_sum]
  have hL : ∑ j ∈ Finset.Ico a (b + t), ((A.filter (fun x => x ≤ j ∧ j < x + t)).card : ℝ) ^ 2
      = ∑ p ∈ A ×ˢ A, F p := by
    rw [Finset.sum_congr rfl (fun j _ => hsq j), Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hF]
  have e0 : ∑ p ∈ A ×ˢ A, F p = ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (A ×ˢ A)), F p + ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2) (A ×ˢ A)), F p :=
    (Finset.sum_filter_add_sum_filter_not (A ×ˢ A) (fun p : ℕ × ℕ => p.1 < p.2) F).symm
  have e1 : ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2) (A ×ˢ A)), F p = ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => p.2 < p.1) (Finset.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2) (A ×ˢ A))), F p + ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => ¬ p.2 < p.1) (Finset.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2) (A ×ˢ A))), F p :=
    (Finset.sum_filter_add_sum_filter_not (Finset.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2) (A ×ˢ A)) (fun p : ℕ × ℕ => p.2 < p.1) F).symm
  have eU : ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (A ×ˢ A)), F p = ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (A ×ˢ A)), (fun p : ℕ × ℕ => ((p.1 + t - p.2 : ℕ) : ℝ)) p := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' := Finset.mem_filter.mp hp
    exact hF1 p hp'.1 (le_of_lt hp'.2)
  have eV : ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => p.2 < p.1) (Finset.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2) (A ×ˢ A))), F p = ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (A ×ˢ A)), (fun p : ℕ × ℕ => ((p.1 + t - p.2 : ℕ) : ℝ)) p := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun p _ => Prod.swap_swap p)
      (fun p _ => Prod.swap_swap p) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.2⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, hp.2⟩
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp'' := Finset.mem_filter.mp hp'.1
      exact hF2 p hp''.1 (le_of_lt hp'.2)
  have eD : ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => ¬ p.2 < p.1) (Finset.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2) (A ×ˢ A))), F p = (A.card : ℝ) * t := by
    have hd : ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => ¬ p.2 < p.1) (Finset.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2) (A ×ˢ A))), F p = ∑ x ∈ A, (t : ℝ) := by
      refine Finset.sum_nbij' Prod.fst (fun x => (x, x)) ?_ ?_ ?_ (fun x _ => rfl) ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1.1
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hx, hx⟩, lt_irrefl x⟩, lt_irrefl x⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact Prod.ext rfl (by simp only; omega)
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp'' := Finset.mem_filter.mp hp'.1
        have heq : p.1 = p.2 := by omega
        rw [hF1 p hp''.1 (le_of_eq heq)]
        have : p.1 + t - p.2 = t := by omega
        rw [this]
    rw [hd, Finset.sum_const, nsmul_eq_mul]
  have eR : ∑ p ∈ (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (A ×ˢ A)), (fun p : ℕ × ℕ => ((p.1 + t - p.2 : ℕ) : ℝ)) p
      = ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < t), ((t : ℝ) - ↑(p.2 - p.1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (A ×ˢ A)) (fun p : ℕ × ℕ => p.2 - p.1 < t) (fun p : ℕ × ℕ => ((p.1 + t - p.2 : ℕ) : ℝ))]
    have hz : ∑ p ∈ Finset.filter (fun p : ℕ × ℕ => ¬ p.2 - p.1 < t) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2) (A ×ˢ A)), (fun p : ℕ × ℕ => ((p.1 + t - p.2 : ℕ) : ℝ)) p = 0 := by
      refine Finset.sum_eq_zero (fun p hp => ?_)
      have hp' := Finset.mem_filter.mp hp
      have hp'' := Finset.mem_filter.mp hp'.1
      have : p.1 + t - p.2 = 0 := by omega
      show ((p.1 + t - p.2 : ℕ) : ℝ) = 0
      rw [this, Nat.cast_zero]
    rw [hz, add_zero, Finset.filter_filter]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' := (Finset.mem_filter.mp hp).2
    have e : p.1 + t - p.2 = t - (p.2 - p.1) := by omega
    show ((p.1 + t - p.2 : ℕ) : ℝ) = (t : ℝ) - ((p.2 - p.1 : ℕ) : ℝ)
    rw [e, Nat.cast_sub (le_of_lt hp'.2)]
  rw [hL, e0, e1, eU, eV, eD, eR]
  ring
