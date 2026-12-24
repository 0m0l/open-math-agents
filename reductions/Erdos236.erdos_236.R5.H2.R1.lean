import OMAReductions.R_Erdos236_erdos_236_R5

namespace OMA.R_Erdos236_erdos_236_R5_H2_R1

open Finset Filter

/-- Packing after removing the left endpoints of short pairs. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (L D : ℕ), A ⊆ range (L + 1) →
    A.card * D ≤ L + D + (∑ d ∈ range D, (A.filter fun k => k + (d + 1) ∈ A).card) * D

/-- For each fixed positive shift, simultaneous primality has zero density
among the exponents. No uniformity in the shift is required. -/
def H2 : Prop :=
  ∀ d K : ℕ, ∀ᶠ n : ℕ in atTop,
    (((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k)).filter fun k => k + (d + 1) ∈ ((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k))).card * K ≤ Nat.log 2 n

theorem H1_proven : H1 := by
  intro A L D hA
  let B := (range D).biUnion (fun d => A.filter fun k => k + (d + 1) ∈ A)
  let G := A \ B
  have sep : ∀ x ∈ G, ∀ y ∈ G, x < y → x + D ≤ y := by
    intro x hx y hy hxy
    by_contra! h
    apply (mem_sdiff.mp hx).2
    refine mem_biUnion.mpr ⟨y - x - 1, mem_range.mpr (by omega), ?_⟩
    apply mem_filter.mpr
    refine ⟨(mem_sdiff.mp hx).1, ?_⟩
    rw [show x + (y - x - 1 + 1) = y by omega]
    exact (mem_sdiff.mp hy).1
  have pack : (G ×ˢ range D).card ≤ (range (L + D)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2)
    · rintro ⟨x,i⟩ hp
      obtain ⟨hx, hi⟩ := mem_product.mp hp
      have := mem_range.mp (hA (mem_sdiff.mp hx).1)
      exact mem_range.mpr (by have := mem_range.mp hi; dsimp at *; omega)
    · rintro ⟨x,i⟩ hp ⟨y,j⟩ hq he
      simp only [mem_coe, mem_product, mem_range] at hp hq
      dsimp at he
      have e : x = y := by
        rcases lt_trichotomy x y with h | h | h
        · have := sep x hp.1 y hq.1 h
          omega
        · exact h
        · have := sep y hq.1 x hp.1 h
          omega
      exact Prod.ext e (show i = j by omega)
  rw [card_product, card_range, card_range] at pack
  have sub : A ⊆ G ∪ B := by
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union.mpr (.inr h)
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hx,h⟩))
  have bound := (card_le_card sub).trans (card_union_le G B)
  have b : B.card ≤ ∑ d ∈ range D, (A.filter fun k => k + (d + 1) ∈ A).card := card_biUnion_le
  exact (Nat.mul_le_mul_right D bound).trans (by
    rw [add_mul]
    exact Nat.add_le_add pack (Nat.mul_le_mul_right D b))

theorem main : H1 → H2 → OMA.R_Erdos236_erdos_236_R5.H2 := by
  intro pack pairs C hC
  let D := 3 * C
  have hd : 0 < D := by unfold D; omega
  have ev : ∀ᶠ n : ℕ in atTop, ∀ d ∈ range D,
      (((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k)).filter fun k => k + (d + 1) ∈ ((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k))).card * (D * D) ≤ Nat.log 2 n :=
    (eventually_all_finset (range D)).mpr fun d _ => pairs d (D * D)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  refine ⟨max N (2 ^ D), fun n hn _ => ?_⟩
  have hl : D ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (le_of_max_le_right hn)
  have hs := sum_le_sum (hN n (le_of_max_le_left hn))
  rw [← sum_mul, sum_const, card_range, smul_eq_mul, mul_comm D (Nat.log 2 n),
    ← mul_assoc] at hs
  have small := le_of_mul_le_mul_right hs hd
  have hp := pack ((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k)) (Nat.log 2 n) D (filter_subset _ _)
  rw [OMA.R_Erdos236_erdos_236_R5.f_eq]
  change C * ((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k)).card ≤ _
  rw [show ((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k)).card * D = 3 * (C * ((range (Nat.log 2 n + 1)).filter fun k => Nat.Prime (n - 2 ^ k)).card) by unfold D; ring] at hp
  omega

end OMA.R_Erdos236_erdos_236_R5_H2_R1
