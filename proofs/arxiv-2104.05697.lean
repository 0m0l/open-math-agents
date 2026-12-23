import OMAStatements.S_arxiv_2104_05697
import Mathlib

open OMA.S_arxiv_2104_05697 Finset

namespace OMA.P2104

/-- Upper Chu-Vandermonde: Σ_{v ≤ n} C(v,k) C(n-v,j) = C(n+1, k+j+1). -/
lemma uv (n k j : ℕ) :
    ∑ v ∈ range (n + 1), v.choose k * (n - v).choose j = (n + 1).choose (k + j + 1) := by
  induction n generalizing j with
  | zero =>
    rcases k with _ | k <;> rcases j with _ | j <;> simp [Nat.choose_succ_succ] <;>
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ n ih =>
    rw [sum_range_succ]
    rcases j with _ | j
    · have h0 := ih 0
      simp only [Nat.choose_zero_right, mul_one, Nat.sub_self] at h0 ⊢
      rw [h0, Nat.choose_succ_succ (n + 1) k]
      ring
    · have h1 : ∀ v ∈ range (n + 1), v.choose k * (n + 1 - v).choose (j + 1) =
          v.choose k * (n - v).choose j + v.choose k * (n - v).choose (j + 1) := by
        intro v hv
        rw [mem_range] at hv
        rw [show n + 1 - v = (n - v) + 1 by omega, Nat.choose_succ_succ]
        ring
      rw [sum_congr rfl h1, sum_add_distrib, ih j, ih (j + 1), Nat.sub_self,
        Nat.choose_zero_succ, mul_zero, add_zero]
      rw [show k + (j + 1) + 1 = (k + j + 1) + 1 by ring, Nat.choose_succ_succ (n + 1) (k + j + 1)]

lemma coeff_c (t j v : ℕ) (hj : j + 1 ≤ t / 2) (hv : v < t) :
    catTrap v ((t : ℤ) - 1 - j - v) j =
      (((t - 1 - v).choose j : ℕ) : ℤ) - (((t - 1 - v).choose (t - 1 - j) : ℕ) : ℤ) := by
  have ht : 2 * j + 2 ≤ t := by omega
  have e1 : (t : ℤ) - 1 - j - v + j = ((t - 1 - v : ℕ) : ℤ) := by omega
  unfold catTrap binomZ
  rw [e1]
  by_cases hjv : (j : ℤ) < v
  · rw [if_pos hjv, if_pos ⟨by positivity, by positivity⟩]
    simp only [Int.toNat_natCast]
    rw [Nat.choose_eq_zero_of_lt (n := t - 1 - v) (k := t - 1 - j) (by omega)]
    simp
  · rw [if_neg hjv]
    have h2 : (j : ℤ) < (t : ℤ) - 1 - j - v + v := by omega
    rw [if_pos h2, if_pos ⟨by positivity, by positivity⟩]
    have e3 : (j : ℤ) - v = ((j - v : ℕ) : ℤ) := by omega
    rw [e3, if_pos ⟨by positivity, by positivity⟩]
    simp only [Int.toNat_natCast]
    rw [Nat.choose_symm_of_eq_add (n := t - 1 - v) (a := j - v) (b := t - 1 - j) (by omega)]

lemma sgn1 {R : Type} [CommRing R] (k d : ℕ) :
    (-1 : R) ^ (k + d + 1) * (-1) ^ d = -(-1) ^ k := by
  have h : ((-1 : R) ^ d) * ((-1) ^ d) = 1 := by rw [← mul_pow]; simp
  calc (-1 : R) ^ (k + d + 1) * (-1) ^ d = (-1) ^ k * ((-1) ^ d * (-1) ^ d) * (-1) := by ring
    _ = -(-1) ^ k := by rw [h]; ring

lemma sgn2 {R : Type} [CommRing R] (k j : ℕ) :
    (-1 : R) ^ (j + 1) * (-1) ^ (j + 1 + k) = (-1) ^ k := by
  have h : ((-1 : R) ^ (j + 1)) * ((-1) ^ (j + 1)) = 1 := by rw [← mul_pow]; simp
  calc (-1 : R) ^ (j + 1) * (-1) ^ (j + 1 + k) = ((-1) ^ (j + 1) * (-1) ^ (j + 1)) * (-1) ^ k := by
        ring
    _ = (-1) ^ k := by rw [h]; ring

end OMA.P2104

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_05697.main := by
  intro R _ m f hf t j hj
  have ht : 2 * j + 2 ≤ t := by omega
  -- target form
  set F : ℕ → R := fun k => f ((m : ℤ) + 1 + k) with hF
  have hL : ∑ v ∈ range t, (catTrap v ((t : ℤ) - 1 - j - v) j : R) * negDelta v f ((m : ℤ) + 1) =
      ∑ k ∈ range t, (-1) ^ k * (((t.choose (k + j + 1) : ℕ) : R) -
        ((t.choose (k + (t - 1 - j) + 1) : ℕ) : R)) * F k := by
    have hext : ∀ v ∈ range t, negDelta v f ((m : ℤ) + 1) =
        ∑ k ∈ range t, (-1) ^ k * (v.choose k : R) * F k := by
      intro v hv
      rw [mem_range] at hv
      unfold negDelta
      apply sum_subset
      · intro k hk; rw [mem_range] at hk ⊢; omega
      · intro k _ hk
        rw [mem_range] at hk
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [sum_congr rfl fun v hv => by rw [hext v hv, OMA.P2104.coeff_c t j v hj (mem_range.mp hv)]]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have u : ∀ i : ℕ, ∑ v ∈ range t, (((t - 1 - v).choose i : ℕ) : R) * (v.choose k : R) =
        ((t.choose (k + i + 1) : ℕ) : R) := by
      intro i
      have := congrArg (Nat.cast : ℕ → R) (OMA.P2104.uv (t - 1) k i)
      rw [show t - 1 + 1 = t by omega] at this
      push_cast at this
      rw [← this]
      exact sum_congr rfl fun v _ => by ring
    calc ∑ v ∈ range t, (((((t - 1 - v).choose j : ℕ) : ℤ) -
            (((t - 1 - v).choose (t - 1 - j) : ℕ) : ℤ) : ℤ) : R) * ((-1) ^ k * (v.choose k : R) * F k)
        = ((∑ v ∈ range t, (((t - 1 - v).choose j : ℕ) : R) * (v.choose k : R)) -
            ∑ v ∈ range t, (((t - 1 - v).choose (t - 1 - j) : ℕ) : R) * (v.choose k : R)) *
            ((-1) ^ k * F k) := by
          rw [← sum_sub_distrib, sum_mul]
          refine sum_congr rfl fun v _ => ?_
          push_cast; ring
      _ = _ := by rw [u, u]; ring
  rw [hL]
  unfold negDelta
  rw [show range (t + 1) = range ((j + 1) + (t - j)) by congr 1; omega, sum_range_add,
    ← sum_range_reflect (fun i => (-1 : R) ^ i * (t.choose i : R) * f ((m : ℤ) - j + i)) (j + 1)]
  have hS1 : ∑ k ∈ range t, (-1) ^ k * ((t.choose (k + j + 1) : ℕ) : R) * F k =
      ∑ k ∈ range (t - j), (-1) ^ k * ((t.choose (k + j + 1) : ℕ) : R) * F k := by
    symm
    apply sum_subset
    · intro k hk; rw [mem_range] at hk ⊢; omega
    · intro k _ hk
      rw [mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hS2 : ∑ k ∈ range t, (-1) ^ k * ((t.choose (k + (t - 1 - j) + 1) : ℕ) : R) * F k =
      ∑ k ∈ range (j + 1), (-1) ^ k * ((t.choose (k + (t - 1 - j) + 1) : ℕ) : R) * F k := by
    symm
    apply sum_subset
    · intro k hk; rw [mem_range] at hk ⊢; omega
    · intro k _ hk
      rw [mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hsplit : ∑ k ∈ range t, (-1) ^ k * (((t.choose (k + j + 1) : ℕ) : R) -
        ((t.choose (k + (t - 1 - j) + 1) : ℕ) : R)) * F k =
      ∑ k ∈ range t, (-1) ^ k * ((t.choose (k + j + 1) : ℕ) : R) * F k -
        ∑ k ∈ range t, (-1) ^ k * ((t.choose (k + (t - 1 - j) + 1) : ℕ) : R) * F k := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [hsplit, hS1, hS2, mul_add, sub_eq_add_neg, add_comm]
  congr 1
  · rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    obtain ⟨d, rfl⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
    have e1 : k + d + 1 - 1 - k = d := by omega
    rw [e1]
    have e2 : (m : ℤ) - ((k + d : ℕ) : ℤ) + (d : ℤ) = 2 * m + 1 - ((m : ℤ) + 1 + k) := by
      push_cast; ring
    have e3 : t.choose d = t.choose (k + (t - 1 - (k + d)) + 1) :=
      (Nat.choose_symm_of_eq_add (by omega)).symm
    rw [e2, hf, e3]
    refine Eq.symm ?_
    calc (-1 : R) ^ (k + d + 1) * ((-1) ^ d * ((t.choose (k + (t - 1 - (k + d)) + 1) : ℕ) : R) *
          f ((m : ℤ) + 1 + k))
        = ((-1) ^ (k + d + 1) * (-1) ^ d) * ((t.choose (k + (t - 1 - (k + d)) + 1) : ℕ) : R) *
          f ((m : ℤ) + 1 + k) := by ring
      _ = _ := by rw [OMA.P2104.sgn1]; simp only [hF]; ring
  · rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [show j + 1 + k = k + j + 1 by ring]
    have e : (m : ℤ) - j + ((k + j + 1 : ℕ) : ℤ) = (m : ℤ) + 1 + k := by push_cast; ring
    rw [e, show k + j + 1 = j + 1 + k by ring]
    calc (-1 : R) ^ k * ((t.choose (j + 1 + k) : ℕ) : R) * F k
        = ((-1) ^ (j + 1) * (-1) ^ (j + 1 + k)) * ((t.choose (j + 1 + k) : ℕ) : R) * F k := by
          rw [OMA.P2104.sgn2]
      _ = _ := by simp only [hF]; ring
