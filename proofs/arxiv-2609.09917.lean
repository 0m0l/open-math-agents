import OMAStatements.S_arxiv_2609_09917
import Mathlib

open Finset

theorem omaAux_base (r q : ℕ) :
    (∑ k ∈ range (q + 1), (-1 : ℤ) ^ k * ((r + 1).choose k : ℤ))
      = (-1) ^ q * (r.choose q : ℤ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ' r q]
    push_cast
    ring

theorem omaAux_key (p : ℕ) : ∀ r q : ℕ,
    (∑ k ∈ range (q + 1), (-1 : ℤ) ^ k * ((p + 1 + r).choose k : ℤ) * ((p + q - k).choose p : ℤ))
      = (-1) ^ q * (r.choose q : ℤ) := by
  induction p with
  | zero =>
    intro r q
    have h : 0 + 1 + r = r + 1 := by omega
    simp only [h, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact omaAux_base r q
  | succ p ih =>
    intro r q
    induction q with
    | zero => simp
    | succ q ihq =>
      have hsplit : ∀ k ∈ range (q + 1 + 1),
          (-1 : ℤ) ^ k * ((p + 1 + 1 + r).choose k : ℤ) * ((p + 1 + (q + 1) - k).choose (p + 1) : ℤ)
          = (-1 : ℤ) ^ k * ((p + 1 + (r + 1)).choose k : ℤ) * ((p + (q + 1) - k).choose p : ℤ)
            + (-1 : ℤ) ^ k * ((p + 1 + 1 + r).choose k : ℤ) * ((p + (q + 1) - k).choose (p + 1) : ℤ) := by
        intro k hk
        rw [mem_range] at hk
        have h1 : p + 1 + (q + 1) - k = (p + (q + 1) - k) + 1 := by omega
        have h2 : p + 1 + (r + 1) = p + 1 + 1 + r := by omega
        rw [h1, h2, Nat.choose_succ_succ' (p + (q + 1) - k) p]
        push_cast
        ring
      rw [sum_congr rfl hsplit, sum_add_distrib, ih (r + 1) (q + 1)]
      have hlast : (∑ k ∈ range (q + 1 + 1),
            (-1 : ℤ) ^ k * ((p + 1 + 1 + r).choose k : ℤ) * ((p + (q + 1) - k).choose (p + 1) : ℤ))
          = (-1) ^ q * (r.choose q : ℤ) := by
        rw [sum_range_succ]
        have h0 : (p + (q + 1) - (q + 1)).choose (p + 1) = 0 := by
          apply Nat.choose_eq_zero_of_lt
          omega
        rw [h0, Nat.cast_zero, mul_zero, add_zero, ← ihq]
        apply sum_congr rfl
        intro k _
        have h3 : p + (q + 1) - k = p + 1 + q - k := by omega
        rw [h3]
      rw [hlast, Nat.choose_succ_succ' r q]
      push_cast
      ring

theorem omaAux_sum (m p q N : ℕ) (hN : N = m + p + q + 1) :
    (∑ k ∈ range (q + 1),
      ((m + k).choose k : ℤ) * ((p + (q - k)).choose (q - k) : ℤ) * (-1) ^ k * (N.choose (m + k) : ℤ))
      = (N.choose m : ℤ) * (-1) ^ q := by
  have hterm : ∀ k ∈ range (q + 1),
      ((m + k).choose k : ℤ) * ((p + (q - k)).choose (q - k) : ℤ) * (-1) ^ k * (N.choose (m + k) : ℤ)
      = (N.choose m : ℤ) * ((-1 : ℤ) ^ k * ((p + 1 + q).choose k : ℤ) * ((p + q - k).choose p : ℤ)) := by
    intro k hk
    rw [mem_range] at hk
    have h1 : N.choose (m + k) * (m + k).choose k = N.choose m * (p + 1 + q).choose k := by
      rw [← Nat.choose_symm_add, Nat.choose_mul (Nat.le_add_right m k)]
      have e1 : N - m = p + 1 + q := by omega
      have e2 : m + k - m = k := by omega
      rw [e1, e2]
    have h2 : (p + (q - k)).choose (q - k) = (p + q - k).choose p := by
      rw [← Nat.choose_symm_add]
      have e : p + (q - k) = p + q - k := by omega
      rw [e]
    have h1' : (N.choose (m + k) : ℤ) * ((m + k).choose k : ℤ)
        = (N.choose m : ℤ) * ((p + 1 + q).choose k : ℤ) := by
      exact_mod_cast h1
    rw [h2]
    linear_combination ((-1 : ℤ) ^ k * ((p + q - k).choose p : ℤ)) * h1'
  rw [sum_congr rfl hterm, ← mul_sum, omaAux_key p q q, Nat.choose_self, Nat.cast_one, mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09917.main := by
  intro a b ha hb
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hidx : ∀ k : ℕ, 2 * (c + 1) + k - 1 = (2 * c + 1) + k := by
    intro k; omega
  simp only [hidx]
  have h1 := omaAux_sum (2 * c + 1) (2 * a) 2 (2 * a + 2 * (c + 1) + 2) (by omega)
  have h2 := omaAux_sum (2 * c + 1) 2 (2 * a) (2 * a + 2 * (c + 1) + 2) (by omega)
  have s1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have s2 : (-1 : ℤ) ^ (2 * a) = 1 := by rw [pow_mul, s1, one_pow]
  rw [s1] at h1
  rw [s2] at h2
  exact h1.trans h2.symm
