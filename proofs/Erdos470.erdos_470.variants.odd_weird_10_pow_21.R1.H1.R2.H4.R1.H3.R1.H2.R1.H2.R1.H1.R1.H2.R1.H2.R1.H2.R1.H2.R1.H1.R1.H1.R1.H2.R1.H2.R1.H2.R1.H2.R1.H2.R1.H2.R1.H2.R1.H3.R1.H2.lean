import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
Square-factor case of the 121-box. Every factor satisfies `q^a ≥ 121^a`, and the exponents sum to
at least 7 (six exponents ≥ 1, one ≥ 2), so `2641665·∏ qᵢ^aᵢ ≥ 2641665·121⁷ > 10²¹`, contradicting
the size hypothesis. No divisor-sum computation is needed.
-/

namespace E470B121H2

theorem pow_le_prod : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, 121 ≤ y.1) →
    121 ^ (ys.map Prod.snd).sum ≤ (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
  | [], _ => by simp
  | (q, a) :: tl, h => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hq : 121 ≤ q := h (q, a) (List.mem_cons_self ..)
    have ih := pow_le_prod tl fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hq a) ih

theorem len_le_sum : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, 0 < y.2) →
    ys.length ≤ (ys.map Prod.snd).sum
  | [], _ => by simp
  | (q, a) :: tl, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : 0 < a := h (q, a) (List.mem_cons_self ..)
    have ih := len_le_sum tl fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

theorem len_lt_sum : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, 0 < y.2) → (∃ y ∈ ys, 2 ≤ y.2) →
    ys.length + 1 ≤ (ys.map Prod.snd).sum
  | [], _, ⟨y, hy, _⟩ => by simp at hy
  | (q, a) :: tl, h, ⟨y, hy, h2⟩ => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : 0 < a := h (q, a) (List.mem_cons_self ..)
    have htl : ∀ y ∈ tl, 0 < y.2 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hy with rfl | hy'
    · have := len_le_sum tl htl
      simp at h2
      omega
    · have := len_lt_sum tl htl ⟨y, hy', h2⟩
      omega

end E470B121H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro ys hlen hys hex _ hlt
  exfalso
  have h1 := E470B121H2.pow_le_prod ys fun y hy => (hys y hy).2.1
  have h2 := E470B121H2.len_lt_sum ys (fun y hy => (hys y hy).2.2) hex
  rw [hlen] at h2
  have h3 : 121 ^ 7 ≤ 121 ^ (ys.map Prod.snd).sum := Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2641665 * 121 ^ 7 ≤ 2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod :=
    Nat.mul_le_mul_left _ (h3.trans h1)
  have h5 : (10 : ℕ) ^ 21 ≤ 2641665 * 121 ^ 7 := by norm_num
  omega
