import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H2_R1
import Mathlib

/- KNOWN elementary square-divisor sieve. For background see Rudnick,
https://www.math.tau.ac.il/~rudnick/courses/sieves2015/squarefrees.pdf .
For the shifts in this reduction, p^e > M^3 gives a square divisor with
root above M. Count positive multiples and telescope the reciprocal tail. -/

namespace ShiftSquareTail
open Finset

lemma tail (X M : ℕ) (hm : 0 < M) :
    M * (∑ i ∈ range X, X / (M+i+1)^2) ≤ X := by
  let f : ℕ → ℝ := fun i => (X : ℝ) / (M+i)
  have h : (∑ i ∈ range X, ((X / (M+i+1)^2 : ℕ) : ℝ)) ≤ f 0 - f X := by
    rw [← sum_range_sub' f X]
    refine sum_le_sum fun i _ => ?_
    have a : (0 : ℝ) < M + (i : ℝ) := by positivity
    have b := Nat.div_mul_le_self X ((M+i+1)^2)
    have b' : ((X / (M+i+1)^2 : ℕ) : ℝ) * ((M : ℝ)+i+1)^2 ≤ X := by
      exact_mod_cast b
    unfold f
    push_cast
    rw [← add_assoc]
    field_simp
    nlinarith [show 0 ≤ ((X / (M+i+1)^2 : ℕ) : ℝ) * ((M : ℝ)+i+1) by positivity]
  have hh := h.trans (sub_le_self _ (show 0 ≤ f X by unfold f; positivity))
  simp only [f, Nat.cast_zero, add_zero] at hh
  rw [le_div_iff₀ (by positivity), mul_comm] at hh
  exact_mod_cast hh

lemma large (p e M : ℕ) (hp : p.Prime) (he : 2 ≤ e) (h : M^3 < p^e) :
    ∃ d > M, d^2 ∣ p^e := by
  refine ⟨p^(e/2), ?_, ?_⟩
  · by_contra! hl
    apply h.not_ge
    exact (pow_le_pow_right₀ hp.one_lt.le (show e ≤ e/2*3 by omega)).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left hl 3)
  · rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)

end ShiftSquareTail

open Finset ShiftSquareTail
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H2_R1.H1 := by
  intro L c
  let M := 2*c*L+1
  refine ⟨M^3, L, ?_⟩
  intro N hn
  let X := 2*N
  let S := fun j i : ℕ =>
    (range (X / (M+i+1)^2)).image (fun a => (M+i+1)^2 * (a+1) - (j+1))
  let U := (range L).biUnion fun j => (range X).biUnion (S j)
  have hu : U.card ≤ L * (∑ i ∈ range X, X / (M+i+1)^2) := by
    apply card_biUnion_le.trans
    rw [← card_range L, ← smul_eq_mul, ← sum_const, card_range]
    exact sum_le_sum fun j _ => card_biUnion_le.trans
      (sum_le_sum fun i _ => card_image_le.trans (card_range _).le)
  refine (Nat.mul_le_mul_left c (card_le_card (t := U) ?_)).trans ?_
  · intro x hx
    obtain ⟨hx, j, hj, p, e, hp, he, hbig, hd⟩ := mem_filter.mp hx
    obtain ⟨d, hdM, hdiv⟩ := large p e M hp he hbig
    obtain ⟨q, hq⟩ := hdiv.trans hd
    have hx' := mem_range.mp hx
    have hX : x+j+1 ≤ X := by unfold X; omega
    have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
    have hdX : d ≤ X := calc
      d ≤ d^2 := Nat.le_self_pow (by decide) _
      _ ≤ d^2 * q := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ X := hq ▸ hX
    refine mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_biUnion.mpr
      ⟨d-M-1, mem_range.mpr (by omega), ?_⟩⟩
    unfold S
    rw [show M+(d-M-1)+1 = d by omega]
    refine mem_image.mpr ⟨q-1, mem_range.mpr ?_, ?_⟩
    · have hle : q ≤ X / d^2 := (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < d) 2)).mpr
        (by rw [mul_comm, ← hq]; exact hX)
      omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ q), ← hq]
      omega
  · have h := tail X M (by unfold M; omega)
    have h' := Nat.mul_le_mul_left c hu
    unfold X at *
    generalize (∑ i ∈ range (2*N), 2*N / (M+i+1)^2) = t at h h'
    unfold M at h
    rw [Nat.add_mul] at h
    rw [← Nat.mul_assoc] at h'
    rw [Nat.mul_assoc 2 c, Nat.mul_assoc 2] at h
    omega
