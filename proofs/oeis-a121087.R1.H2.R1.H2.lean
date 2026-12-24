import OMAReductions.R_oeis_a121087_R1_H2_R1
import Mathlib
open Finset Filter

private theorem wedge (x d : ℝ) (hd : 0 < d) :
    max 0 (1-x) - max 0 (1-d-x) ≤ (if x ≤ 1 then d else 0) ∧
    (if x ≤ 1 then d else 0) ≤ max 0 (1+d-x) - max 0 (1-x) := by
  by_cases h : x ≤ 1
  · rw [if_pos h,max_eq_right (by linarith : 0 ≤ 1-x),
      max_eq_right (by linarith : 0 ≤ 1+d-x)]
    constructor <;> linarith [le_max_right (0:ℝ) (1-d-x)]
  · rw [if_neg h,max_eq_left (by linarith : 1-x ≤ 0),
      max_eq_left (by linarith : 1-d-x ≤ 0)]
    simpa using le_max_left (0:ℝ) (1+d-x)

theorem OMA.solution : OMA.R_oeis_a121087_R1_H2_R1.H2 := by
  classical
  let spin (a b c : ℤ) := ∀ S : ℤ → ℤ → ℤ → Prop, S 2 0 3 →
      (∀ x y z, S x y z → S y (-x) z ∧ S (-y) x z ∧
        S (x+2*(z-x-y)) (-(y+2*(z-x-y))) (z+2*(z-x-y)) ∧
        S (x+2*(z-x+y)) (-y+2*(z-x+y)) (z+2*(z-x+y))) → S a b c
  let pts (T : ℕ) := (((Icc (-(T:ℤ)) T ×ˢ Icc (-(T:ℤ)) T) ×ˢ Icc (1:ℤ) T).filter
    fun p => spin p.1.1 p.1.2 p.2)
  let ht (p : (ℤ × ℤ) × ℤ) := max (max |p.1.1| |p.1.2|) p.2
  let W (n : ℕ) (r : ℝ) :=
    (∑ p ∈ pts (2*n), max 0 (r - (ht p : ℝ)/n)) / (n:ℝ)
  change ∀ n : ℕ, 0 < n → ∀ d : ℝ, 0 < d → d < 1 →
    W n 1 - W n (1-d) ≤ d * (((pts n).card : ℝ) / n) ∧
      d * (((pts n).card : ℝ) / n) ≤ W n (1+d) - W n 1
  intro n hn d hd _
  have hn' : 0 < (n : ℝ) := by positivity
  let X := fun p => (ht p : ℝ) / n
  have cast (t : ℤ) : (t : ℝ) ≤ n ↔ t ≤ (n : ℤ) := by norm_cast
  have cut : ((pts (2*n)).filter fun p => X p ≤ 1) = pts n := by
    ext p
    rcases p with ⟨⟨x,y⟩,z⟩
    simp only [X,div_le_iff₀ hn',one_mul,cast,pts,mem_filter,mem_product,
      mem_Icc,ht,max_le_iff, abs_le]
    constructor
    · rintro ⟨⟨hp,hq⟩,hh⟩
      exact ⟨by omega,hq⟩
    · rintro ⟨hp,hq⟩
      exact ⟨⟨by omega,hq⟩,by omega⟩
  have wt : (∑ p ∈ pts (2*n), if X p ≤ 1 then d else 0) = d * (pts n).card := by
    rw [← sum_filter,cut,sum_const,nsmul_eq_mul,mul_comm]
  unfold W
  rw [← sub_div,← sub_div,← mul_div_assoc,← wt,← sum_sub_distrib,← sum_sub_distrib]
  constructor
  · exact div_le_div_of_nonneg_right (sum_le_sum fun p _ => (wedge (X p) d hd).1) hn'.le
  · exact div_le_div_of_nonneg_right (sum_le_sum fun p _ => (wedge (X p) d hd).2) hn'.le
