import OMAStatements.S_mo_197867
import Mathlib

namespace OMA.W247.A

open OMA.S_mo_197867

lemma sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma lat (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : (4:ℝ) ≤ (2*(a:ℝ)+b)^2 + 3*(b:ℝ)^2 := by
  have h1 : 0 < a^2+a*b+b^2 := by
    rcases h with h|h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (a+b), sq_nonneg b]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (a+b), sq_nonneg a]
  have h2 : (1:ℤ) ≤ a^2+a*b+b^2 := h1
  have h3 : (1:ℝ) ≤ (a:ℝ)^2+a*b+b^2 := by exact_mod_cast h2
  nlinarith

lemma trid (p q : Site) : sqDist (triangular p) (triangular q) =
    (2*((p.1:ℝ)-q.1)+((p.2:ℝ)-q.2))^2 + 3*((p.2:ℝ)-q.2)^2 := by
  simp only [sqDist, triangular]
  linear_combination (((p.2:ℝ)-q.2))^2 * sq3

lemma neg_case (p q : Site) (hp : p.2 < 0) (hq : 0 ≤ q.2) :
    4 < sqDist (center p) (center q) := by
  have hp' : (p.2:ℝ) ≤ -1 := by exact_mod_cast (show p.2 ≤ -1 by omega)
  have hq' : (0:ℝ) ≤ q.2 := by exact_mod_cast hq
  have hs := Real.sqrt_nonneg 3
  have h3 := sq3
  have hs1 : 1 ≤ Real.sqrt 3 := by nlinarith
  simp only [center, if_pos hp, if_neg (not_lt.mpr hq), sqDist, triangular]
  have : Real.sqrt 3 * p.2 - 2 - Real.sqrt 3 * q.2 ≤ -3 := by nlinarith
  nlinarith [sq_nonneg (2 * (p.1:ℝ) + p.2 + 1/2 - (2 * q.1 + q.2))]

lemma key (p q : Site) (h : p ≠ q) : 4 ≤ sqDist (center p) (center q) := by
  have hne : p.1 - q.1 ≠ 0 ∨ p.2 - q.2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (Prod.ext (by omega) (by omega))
  have L := lat (p.1 - q.1) (p.2 - q.2) hne
  push_cast at L
  by_cases hp : p.2 < 0 <;> by_cases hq : q.2 < 0
  · have : sqDist (center p) (center q) = sqDist (triangular p) (triangular q) := by
      simp only [center, if_pos hp, if_pos hq, sqDist]; ring
    rw [this, trid]; exact L
  · exact (neg_case p q hp (not_lt.mp hq)).le
  · have := neg_case q p hq (not_lt.mp hp)
    have e : sqDist (center p) (center q) = sqDist (center q) (center p) := by
      simp only [sqDist]; ring
    linarith
  · have : sqDist (center p) (center q) = sqDist (triangular p) (triangular q) := by
      simp only [center, if_neg hp, if_neg hq]
    rw [this, trid]; exact L

theorem aux : Function.Injective center ∧
    (∀ p q : Site, p ≠ q → Disjoint (diskInterior p) (diskInterior q)) ∧
    (∀ p q : Site, p.2 < 0 → 0 ≤ q.2 → 4 < sqDist (center p) (center q)) ∧
    (∀ p : Site, 1 ≤ p.2 ∨ p.2 ≤ -2 → ∀ d ∈ directions,
      sqDist (center p) (center (p.1 + d.1, p.2 + d.2)) = 4) := by
  refine ⟨?_, ?_, neg_case, ?_⟩
  · intro p q hpq
    by_contra h
    have := key p q h
    rw [hpq] at this
    simp [sqDist] at this
    linarith
  · intro p q h
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [diskInterior, Set.mem_ofPred_eq, sqDist] at h1 h2
    have := key p q h
    simp only [sqDist] at this
    nlinarith [sq_nonneg (x.1 - (center p).1 + (x.1 - (center q).1)),
      sq_nonneg (x.2 - (center p).2 + (x.2 - (center q).2))]
  · intro p hp d hd
    simp only [directions, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hp with hp | hp
    · have h0 : ¬ p.2 < 0 := by omega
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      · rw [center, center, if_neg h0, if_neg (by simp; omega), trid]
        push_cast; ring_nf
    · have h0 : p.2 < 0 := by omega
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      · rw [center, center, if_pos h0, if_pos (by simp; omega)]
        simp only [sqDist, triangular]
        push_cast
        first | linear_combination sq3 | linear_combination (0:ℝ) * sq3
end OMA.W247.A

theorem OMA.solution : type_of% @OMA.S_mo_197867.main := OMA.W247.A.aux
