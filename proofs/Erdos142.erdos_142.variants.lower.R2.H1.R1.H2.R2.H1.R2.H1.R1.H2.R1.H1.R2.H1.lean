import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R2
import Mathlib

/-!
Two classical facts.

* Cauchy–Schwarz on the representation function `r(s) = #{(a,b) ∈ A² : a + b = s}`:
  `|A|^4 = (∑_s r(s))^2 ≤ |A + A| · ∑_s r(s)^2 = |A + A| · E(A)`.
* Bertrand gives a prime `2N < p ≤ 4N`.  Reduction modulo `p` is injective on `[1, N]`, and a
  4-term progression `x₀, x₁, x₂, x₃` of residues coming from `A` satisfies `x₀ + x₂ ≡ 2x₁` and
  `x₁ + x₃ ≡ 2x₂ (mod p)` with both sides below `p`, hence is a genuine progression in `ℕ` with
  nonzero difference, contradicting 4-AP-freeness.
-/

namespace E142R2H1Ch3

open Finset

/-- A nontrivial 4-term progression inside `A` contradicts `IsAPOfLengthFree 4`. -/
theorem ap4_ch3 (A : Finset ℕ) (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (a d : ℕ) (hd : 0 < d)
    (h : ∀ i : ℕ, i < 4 → a + i * d ∈ A) : False := by
  obtain ⟨t, ht⟩ : ∃ t : Set ℕ, t = {x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < 4), a + n • d = x} :=
    ⟨_, rfl⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro m n hmn
    have h0 : a + m * d = a + n * d := hmn
    have h1 : m * d = n * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd h1
  have hset : t = ↑((Finset.range 4).image (fun n : ℕ => a + n * d)) := by
    rw [ht]
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 4 := by exact_mod_cast hn
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨n, Finset.mem_range.mpr hn', by simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_id]⟩
    · intro hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      have hn' : (n : ℕ∞) < 4 := by exact_mod_cast Finset.mem_range.mp hn
      exact ⟨n, hn', by simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_id]⟩
  have hcard : ENat.card t = 4 := by
    show Set.encard t = 4
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj]
    simp
  have hsub : t ⊆ (A : Set ℕ) := by
    rw [ht]
    rintro x ⟨n, hn, rfl⟩
    have hn' : n < 4 := by exact_mod_cast hn
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_id]
    exact h n hn'
  have hap : t.IsAPOfLength 4 := by
    unfold Set.IsAPOfLength
    refine ⟨a, d, ?_⟩
    unfold Set.IsAPOfLengthWith
    exact ⟨hcard, ht⟩
  unfold Set.IsAPOfLengthFree at hfree
  have h41 := hfree t hsub hap
  exact absurd h41 (by norm_num : ¬ ((4 : ℕ∞) ≤ 1))

/-- Additive energy as a sum of squared representation counts. -/
theorem energy_ch3 (A : Finset ℕ) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      ∑ b ∈ (A ×ˢ A).image (fun p => p.1 + p.2),
        ((A ×ˢ A).filter (fun p => p.1 + p.2 = b)).card ^ 2 := by
  calc (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card
      = ∑ x ∈ A ×ˢ A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = x.1 + x.2)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro y _
        show (if x.1 + x.2 = y.1 + y.2 then 1 else 0) = (if y.1 + y.2 = x.1 + x.2 then 1 else 0)
        by_cases hxy : x.1 + x.2 = y.1 + y.2
        · rw [if_pos hxy, if_pos hxy.symm]
        · rw [if_neg hxy, if_neg (fun h => hxy h.symm)]
    _ = ∑ b ∈ (A ×ˢ A).image (fun p => p.1 + p.2),
          ((A ×ˢ A).filter (fun p => p.1 + p.2 = b)).card ^ 2 := by
        rw [Finset.sum_comp (fun b => ((A ×ˢ A).filter (fun p => p.1 + p.2 = b)).card)
          (fun p : ℕ × ℕ => p.1 + p.2)]
        apply Finset.sum_congr rfl
        intro b _
        simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_id, sq]

theorem part1_ch3 (A : Finset ℕ) :
    A.card ^ 4 ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card *
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  rw [energy_ch3]
  have hsum : (A ×ˢ A).card = ∑ b ∈ (A ×ˢ A).image (fun p => p.1 + p.2),
      ((A ×ˢ A).filter (fun p => p.1 + p.2 = b)).card :=
    Finset.card_eq_sum_card_image _ _
  have hcs := sq_sum_le_card_mul_sum_sq (s := (A ×ˢ A).image (fun p => p.1 + p.2))
    (f := fun b => ((A ×ˢ A).filter (fun p => p.1 + p.2 = b)).card)
  rw [← hsum, Finset.card_product] at hcs
  calc A.card ^ 4 = (A.card * A.card) ^ 2 := by ring
    _ ≤ _ := hcs

end E142R2H1Ch3

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R2.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R2.H1
  intro N hN A hA hfree
  refine ⟨E142R2H1Ch3.part1_ch3 A, ?_⟩
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hbound : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N := by
    intro x hx
    exact Finset.mem_Icc.mp (hA hx)
  have hcast : ∀ x y : ℕ, x < p → y < p → (x : ZMod p) = (y : ZMod p) → x = y := by
    intro x y hx hy hxy
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hxy
    exact hxy
  refine ⟨p, hp, hlt, by omega, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := hbound x hx
    have hy' := hbound y hy
    exact hcast x y (by omega) (by omega) hxy
  · rintro ⟨a, d, hd, h⟩
    obtain ⟨x0, hx0, e0'⟩ := Finset.mem_image.mp (h 0 (by norm_num))
    have e0 : (x0 : ZMod p) = a + ((0 : ℕ) : ZMod p) * d := e0'
    obtain ⟨x1, hx1, e1'⟩ := Finset.mem_image.mp (h 1 (by norm_num))
    have e1 : (x1 : ZMod p) = a + ((1 : ℕ) : ZMod p) * d := e1'
    obtain ⟨x2, hx2, e2'⟩ := Finset.mem_image.mp (h 2 (by norm_num))
    have e2 : (x2 : ZMod p) = a + ((2 : ℕ) : ZMod p) * d := e2'
    obtain ⟨x3, hx3, e3'⟩ := Finset.mem_image.mp (h 3 (by norm_num))
    have e3 : (x3 : ZMod p) = a + ((3 : ℕ) : ZMod p) * d := e3'
    have b0 := hbound x0 hx0
    have b1 := hbound x1 hx1
    have b2 := hbound x2 hx2
    have b3 := hbound x3 hx3
    have k1 : ((x0 + x2 : ℕ) : ZMod p) = ((2 * x1 : ℕ) : ZMod p) := by
      push_cast
      rw [e0, e1, e2]
      push_cast
      ring
    have k2 : ((x1 + x3 : ℕ) : ZMod p) = ((2 * x2 : ℕ) : ZMod p) := by
      push_cast
      rw [e1, e2, e3]
      push_cast
      ring
    have l1 : x0 + x2 = 2 * x1 := hcast _ _ (by omega) (by omega) k1
    have l2 : x1 + x3 = 2 * x2 := hcast _ _ (by omega) (by omega) k2
    have hdx : d = (x1 : ZMod p) - (x0 : ZMod p) := by
      rw [e0, e1]
      push_cast
      ring
    have hne : x0 ≠ x1 := by
      intro heq
      apply hd
      rw [hdx, heq, sub_self]
    rcases Nat.lt_or_gt_of_ne hne with hlt01 | hlt01
    · apply E142R2H1Ch3.ap4_ch3 A hfree x0 (x1 - x0) (by omega)
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · rw [show x0 + 0 * (x1 - x0) = x0 by omega]
        exact hx0
      · rw [show x0 + 1 * (x1 - x0) = x1 by omega]
        exact hx1
      · rw [show x0 + 2 * (x1 - x0) = x2 by omega]
        exact hx2
      · rw [show x0 + 3 * (x1 - x0) = x3 by omega]
        exact hx3
    · apply E142R2H1Ch3.ap4_ch3 A hfree x3 (x0 - x1) (by omega)
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · rw [show x3 + 0 * (x0 - x1) = x3 by omega]
        exact hx3
      · rw [show x3 + 1 * (x0 - x1) = x2 by omega]
        exact hx2
      · rw [show x3 + 2 * (x0 - x1) = x1 by omega]
        exact hx1
      · rw [show x3 + 3 * (x0 - x1) = x0 by omega]
        exact hx0
