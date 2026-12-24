import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R7_H2_R1

-- Step Erdos30.erdos_30.variants.O_one.R7.H2.R1.H1:
-- the Erdős–Turán upper bound for Sidon sets inside `[1, t ^ 4]`.

/-!
A Sidon set `B ⊆ [1, n]` meets the `n + u` windows `(s - u, s]` in `u * |B|` incidences, because
every mark lies in exactly `u` windows. Two distinct marks in a common window are determined by
their two distances to the right end of the window, since `B` has no repeated difference, so the
squares of the incidence counts sum to at most `u * |B| + u * u`. The Cauchy–Schwarz inequality
then gives `u * |B| ^ 2 ≤ (n + u) * (|B| + u)`. With `n = t ^ 4` and `u = t ^ 3` this forces
`|B| ≤ t ^ 2 + 2 * t`.
-/

open Finset

namespace ET

variable (u : ℕ) (B : Finset ℕ)

/-- Marks of `B` covered by the window ending at `s`. -/
def W (s : ℕ) : Finset ℕ := B.filter fun b => b ≤ s ∧ s < b + u

lemma mem_W {s b : ℕ} : b ∈ W u B s ↔ b ∈ B ∧ b ≤ s ∧ s < b + u := by simp [W]

/-- First moment: every mark lies in exactly `u` windows. -/
lemma first (n : ℕ) (hB : B ⊆ Icc 1 n) :
    ∑ s ∈ range (n + u), (W u B s).card = u * B.card := by
  have h : ∀ s, (W u B s).card = ∑ b ∈ B, if b ≤ s ∧ s < b + u then 1 else 0 := fun s => by
    rw [W, card_filter]
  simp_rw [h]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun b hb => ?_
  have hb' := (mem_Icc.1 (hB hb)).2
  have e : (range (n + u)).filter (fun s => b ≤ s ∧ s < b + u) = Ico b (b + u) := by
    ext s
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [← card_filter, e, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Second moment: Sidon sets have few repeated incidences. -/
lemma second (n : ℕ) (hS : IsSidon (B : Set ℕ)) :
    ∑ s ∈ range (n + u), (W u B s).card ^ 2 ≤ u * B.card + u * u := by
  have h : ∑ s ∈ range (n + u), (W u B s).card ^ 2
      = ((range (n + u)).sigma fun s => W u B s ×ˢ W u B s).card := by
    rw [card_sigma]; simp [sq]
  rw [h, ← card_filter_add_card_filter_not (fun x => x.2.1 = x.2.2)]
  refine Nat.add_le_add ?_ ?_
  · have e : (B ×ˢ range u).card = u * B.card := by rw [card_product, card_range, mul_comm]
    rw [← e]
    refine card_le_card_of_injOn (fun x => (x.2.1, x.1 - x.2.1)) ?_ ?_
    · rintro ⟨s, b, c⟩ hx
      simp only [mem_coe, mem_filter, mem_sigma, mem_product, mem_W] at hx
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
      exact ⟨hx.1.2.1.1, by omega⟩
    · rintro ⟨s, b, c⟩ hx ⟨s', b', c'⟩ hx' e
      simp only [mem_coe, mem_filter, mem_sigma, mem_product, mem_W] at hx hx'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, e2⟩ := e
      obtain rfl : s = s' := by omega
      obtain rfl := hx.2
      obtain rfl := hx'.2
      rfl
  · have e : (range u ×ˢ range u).card = u * u := by rw [card_product, card_range]
    rw [← e]
    refine card_le_card_of_injOn (fun x => (x.1 - x.2.1, x.1 - x.2.2)) ?_ ?_
    · rintro ⟨s, b, c⟩ hx
      simp only [mem_coe, mem_filter, mem_sigma, mem_product, mem_W] at hx
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
      omega
    · rintro ⟨s, b, c⟩ hx ⟨s', b', c'⟩ hx' e
      simp only [mem_coe, mem_filter, mem_sigma, mem_product, mem_W] at hx hx'
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨-, ⟨hb, hbs, -⟩, hc, hcs, -⟩, hne⟩ := hx
      obtain ⟨⟨-, ⟨hb', hbs', -⟩, hc', hcs', -⟩, hne'⟩ := hx'
      have key := hS b (mem_coe.2 hb) b' (mem_coe.2 hb') c' (mem_coe.2 hc') c (mem_coe.2 hc)
        (by omega)
      rcases key with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · obtain rfl : s = s' := by omega
        rfl
      · exact absurd rfl hne

/-- The Erdős–Turán inequality for a window of length `u`. -/
theorem key (n : ℕ) (hB : B ⊆ Icc 1 n) (hS : IsSidon (B : Set ℕ)) :
    u * B.card ^ 2 ≤ (n + u) * (B.card + u) := by
  have h1 := first u B n hB
  have h2 := second u B n hS
  have h3 : (∑ s ∈ range (n + u), (W u B s).card) ^ 2
      ≤ (range (n + u)).card * ∑ s ∈ range (n + u), (W u B s).card ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [h1, card_range] at h3
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · refine Nat.le_of_mul_le_mul_left ?_ hu
    calc u * (u * B.card ^ 2) = (u * B.card) ^ 2 := by ring
      _ ≤ (n + u) * (u * B.card + u * u) := h3.trans (Nat.mul_le_mul_left _ h2)
      _ = u * ((n + u) * (B.card + u)) := by ring

theorem main (t : ℕ) (B : Finset ℕ) (hB : B ⊆ Icc 1 (t ^ 4)) (hS : IsSidon (B : Set ℕ)) :
    B.card ≤ t ^ 2 + 2 * t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa using hB
  · have h := key (t ^ 3) B (t ^ 4) hB hS
    by_contra hk
    have hk' : (t + 1) ^ 2 ≤ B.card := by
      have : t ^ 2 + 2 * t + 1 ≤ B.card := by omega
      calc (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
        _ ≤ _ := this
    have h4 : t ^ 3 * B.card ^ 2 ≤ t ^ 3 * ((t + 1) * (B.card + t ^ 3)) := by
      calc _ ≤ (t ^ 4 + t ^ 3) * (B.card + t ^ 3) := h
        _ = _ := by ring
    have h5 := Nat.le_of_mul_le_mul_left h4 (by positivity)
    have h6 : t ^ 2 < B.card := by nlinarith
    have h7 : t ^ 3 < B.card * t := by nlinarith
    nlinarith

end ET

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R7_H2_R1.H1 := ET.main
