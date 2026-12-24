import OMAStatements.S_arxiv_2508_12062
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2508_12062

lemma two_e2 {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A) :
    2 * e2 x = (e1 x) ^ 2 - ∑ i, x i ^ 2 := by
  have h1 : (e1 x) ^ 2 = ∑ i, ∑ j, x i * x j := by
    rw [e1, sq, Finset.sum_mul_sum]
  have h2 : ∑ i : Fin r, ∑ j : Fin r, (if j < i then x i * x j else 0) = e2 x := by
    rw [e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  have h3 : ∑ i : Fin r, ∑ j : Fin r, (if i = j then x i * x j else 0) = ∑ i, x i ^ 2 := by
    simp [sq]
  have h4 : ∑ i, ∑ j, x i * x j = e2 x + e2 x + ∑ i, x i ^ 2 := by
    rw [← h3]
    nth_rewrite 2 [← h2]
    rw [e2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  rw [h1, h4]; ring

lemma e1_twist {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A) (t : A) :
    e1 (twist x t) = e1 x + (r : A) * t := by
  simp [e1, twist, Finset.sum_add_distrib]

lemma e2_twist {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A) (t : A) :
    2 * e2 (twist x t) =
      2 * e2 x + 2 * ((r : A) - 1) * t * e1 x + (r : A) * ((r : A) - 1) * t ^ 2 := by
  have h : ∑ i, (twist x t i) ^ 2 = ∑ i, x i ^ 2 + 2 * t * e1 x + (r : A) * t ^ 2 := by
    simp only [twist, e1, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [two_e2, two_e2, h, e1_twist]; ring

lemma slope {n s : ℕ} {K Q : ℚ} (hn : 2 ≤ n) (hK : 0 < K)
    (h : K / (n : ℚ) ≤ Q / (s : ℚ)) : K / ((n : ℚ) + 1) < Q / (s : ℚ) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  exact lt_of_lt_of_le (div_lt_div_of_pos_left hK hn' (by linarith)) h

end OMA_Helpers

open OMA.S_arxiv_2508_12062 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_12062.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R L₁ L₂ _ _ _ _ _ c
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine LinearMap.ext fun p => ?_
      simp [higgsOp]
    · intro y
      simp [higgsOp]
    · intro ψ h
      refine LinearMap.ext fun x => ?_
      exact h (x, 0)
    · intro hc
      ext ⟨a, b⟩
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      change ((0 : L₁), c a) = (0, 0) ↔ ∃ y : L₂, ((0 : L₁), y) = (a, b)
      constructor
      · intro h
        have h1 : c a = 0 := (Prod.ext_iff.1 h).2
        have h2 : a = 0 := (map_eq_zero_iff c hc).1 h1
        exact ⟨b, by rw [h2]⟩
      · rintro ⟨y, h⟩
        have h1 : (0 : L₁) = a := (Prod.ext_iff.1 h).1
        rw [← h1, map_zero]
  · intro A _ r x t
    refine ⟨e1_twist x t, e2_twist x t, ?_⟩
    have h := e2_twist x t
    unfold bogomolov
    rw [e1_twist]
    linear_combination (r : A) * h
  · intro n c1 c2
    have hn : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have key : bogomolov (n + 1) c1 c2 / (2 * ((n : ℚ) + 1)) =
        c2 - (n : ℚ) / (2 * ((n : ℚ) + 1)) * c1 ^ 2 := by
      unfold bogomolov
      push_cast
      field_simp
      ring
    refine ⟨key, ?_⟩
    rw [← key, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact h
      · linarith
    · exact Or.inl
  · intro n s K Q hn hK
    have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    refine ⟨⟨by positivity, div_lt_div_of_pos_left hK hn' (by linarith)⟩, ?_, ?_⟩
    · intro hs _ hQ h
      have hs' : (0 : ℚ) < s := by exact_mod_cast (by omega : 0 < s)
      have h1 : K / (n : ℚ) ≤ Q / (s : ℚ) := by
        rw [neg_div] at h; linarith
      have h2 := (div_le_div_iff₀ hn' hs').1 h1
      exact ⟨by nlinarith, by nlinarith, slope hn hK h1⟩
    · intro _ h
      exact slope hn hK h
  · intro n β K hn hK
    have hn' : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have hd : (1 - ((n : ℚ) + 1) * β) * K = ((n : ℚ) + 1) * ((1 / ((n : ℚ) + 1) - β) * K) := by
      field_simp
    have a1 : 0 ≤ (1 / ((n : ℚ) + 1) - β) * K ↔ β ≤ 1 / ((n : ℚ) + 1) := by
      rw [mul_nonneg_iff_of_pos_right hK, sub_nonneg]
    have a2 : 0 < (1 / ((n : ℚ) + 1) - β) * K ↔ β < 1 / ((n : ℚ) + 1) := by
      rw [mul_pos_iff_of_pos_right hK, sub_pos]
    refine ⟨hd, a1, a2, ?_, ?_, ?_⟩
    · rw [hd, mul_nonneg_iff_of_pos_left hn', a1]
    · rw [hd, mul_pos_iff_of_pos_left hn', a2]
    · intro h0 h1
      exact ⟨a1.2 h1, by nlinarith [mul_pos h0 hK]⟩
  · intro n pa pn d K hn hp hd hK h
    have h1 : (pn : ℚ) ≤ pa := by exact_mod_cast hp
    have h2 : (0 : ℚ) ≤ d := by exact_mod_cast hd
    have h3 : 0 < (1 / ((n : ℚ) + 1)) * K := by positivity
    have h4 : (1 : ℚ) < pa := by linarith
    have h5 : 1 < pa := by exact_mod_cast h4
    exact ⟨by linarith, by omega, by omega, by omega, by omega⟩
  · intro g d hd
    refine ⟨by ring, fun h => ?_⟩
    have h2 : (0 : ℚ) < d := by exact_mod_cast hd
    have h4 : (1 : ℚ) < g := by linarith
    exact_mod_cast h4
  · intro a c ha h
    have h1 : 1 / 3 ≤ c / a := by
      rw [le_div_iff₀ ha]; linarith
    refine ⟨h1, by linarith, ?_⟩
    have h2 : c = c / a * a := by field_simp
    constructor
    · intro h3
      have h4 : c / a = 1 / 3 := by linarith
      rw [h4] at h2
      linarith
    · intro h3
      have h4 : c / a = 1 / 3 := by
        rw [div_eq_iff ha.ne']; linarith
      rw [h4]; norm_num
  · intro p d K α hd hK hα h
    have h2 : (0 : ℚ) ≤ d := by exact_mod_cast hd
    have h3 : 0 < (1 - 2 * α) * K := mul_pos (by linarith) hK
    have h4 : (1 : ℚ) < p := by linarith
    have h5 : 1 < p := by exact_mod_cast h4
    omega
