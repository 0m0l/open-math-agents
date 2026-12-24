import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R4_H2_R1

-- Step Erdos30.erdos_30.variants.O_one.R4.H2.R1.H1:
-- the linearized second moment of a Sidon set over windows of width `w`.

/-!
For a Sidon set `A ⊆ [1, N]`, let `f s` count the marks in the window `(s - w, s]`, for the
`N + w` right endpoints `s < N + w`.

* Every mark lies in exactly `w` windows, so the counts sum to `w * |A|`.
* `f s ^ 2` is `f s` plus twice the number of ordered pairs of marks in the window. A pair at
  distance `d` shares exactly `w - d` windows, and distinct pairs have distinct distances, so
  the squares sum to `w * |A| + 2 * ∑ d ∈ D, (w - d)` over the set `D` of positive differences.

Summing `2 * k * f s ≤ k ^ 2 + f s ^ 2` over the windows gives the claim.
-/

open Finset

namespace ET

variable (w : ℕ) (A : Finset ℕ)

/-- Marks of `A` covered by the window of width `w` with right endpoint `s`. -/
def W (s : ℕ) : Finset ℕ := A.filter fun b => b ≤ s ∧ s < b + w

/-- First moment: every mark lies in exactly `w` windows. -/
lemma first (N : ℕ) (hA : A ⊆ Icc 1 N) :
    ∑ s ∈ range (N + w), (W w A s).card = w * A.card := by
  have h : ∀ s, (W w A s).card = ∑ b ∈ A, if b ≤ s ∧ s < b + w then 1 else 0 := fun s => by
    rw [W, card_filter]
  simp_rw [h]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun b hb => ?_
  have hb' := (mem_Icc.1 (hA hb)).2
  have e : (range (N + w)).filter (fun s => b ≤ s ∧ s < b + w) = Ico b (b + w) := by
    ext s
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [← card_filter, e, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- A pair of marks at distance `d` shares exactly `w - d` windows. -/
lemma pairs (N : ℕ) (hA : A ⊆ Icc 1 N) :
    ∑ s ∈ range (N + w), ((W w A s ×ˢ W w A s).filter fun p => p.2 < p.1).card
      = ∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), (w - (p.1 - p.2)) := by
  have h : ∀ s, ((W w A s ×ˢ W w A s).filter fun p => p.2 < p.1).card
      = ∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1),
          if p.1 ≤ s ∧ s < p.2 + w then 1 else 0 := fun s => by
    rw [← card_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_product, W]
    constructor
    · rintro ⟨⟨⟨h1, h2, -⟩, h4, -, h6⟩, h7⟩
      exact ⟨⟨⟨h1, h4⟩, h7⟩, h2, h6⟩
    · rintro ⟨⟨⟨h1, h4⟩, h7⟩, h2, h6⟩
      exact ⟨⟨⟨h1, h2, by omega⟩, h4, by omega, h6⟩, h7⟩
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpA, hlt⟩ := mem_filter.1 hp
  have hb := (mem_Icc.1 (hA (mem_product.1 hpA).2)).2
  have e : (range (N + w)).filter (fun s => p.1 ≤ s ∧ s < p.2 + w) = Ico p.1 (p.2 + w) := by
    ext s
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [← card_filter, e, Nat.card_Ico]
  omega

/-- The square of a window count, split into the diagonal and the ordered pairs. -/
lemma square (s : ℕ) : (W w A s).card ^ 2
    = (W w A s).card + 2 * ((W w A s ×ˢ W w A s).filter fun p => p.2 < p.1).card := by
  rw [two_mul_card_product_filter_gt]
  rcases Nat.eq_zero_or_pos (W w A s).card with h | h
  · simp [h]
  · obtain ⟨m, hm⟩ : ∃ m, (W w A s).card = m + 1 := ⟨(W w A s).card - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring

theorem main (N w k : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    2 * k * w * A.card ≤ (N + w) * k ^ 2 + w * A.card
      + 2 * ∑ d ∈ ((A ×ˢ A).filter (fun p ↦ p.2 < p.1)).image (fun p ↦ p.1 - p.2), (w - d) := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2)
      ((A ×ˢ A).filter (fun p ↦ p.2 < p.1) : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    simp only [mem_coe, mem_filter, mem_product] at hp hq
    have h := IsSidon.eq_of_tsub hS hp.1.1 hp.1.2 hq.1.1 hq.1.2 hp.2 hq.2 he
    exact Prod.ext h.1 h.2
  rw [sum_image hinj]
  have h1 := first w A N hA
  have h2 := pairs w A N hA
  calc 2 * k * w * A.card = ∑ s ∈ range (N + w), 2 * k * (W w A s).card := by
        rw [← mul_sum, h1]; ring
    _ ≤ ∑ s ∈ range (N + w), (k ^ 2 + (W w A s).card ^ 2) :=
        sum_le_sum fun s _ => two_mul_le_add_sq k _
    _ = _ := by
        simp_rw [square]
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, ← mul_sum, h1, h2,
          smul_eq_mul]
        ring

end ET

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R4_H2_R1.H1 :=
  fun N w k A hA hS => ET.main N w k A hA hS
