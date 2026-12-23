import OMAStatements.S_arxiv_2410_00118
import Mathlib

open Finset

namespace OMA.P2410

/-- c_k = (1/3)_k (2/3)_k / (k!)^2. -/
def c (k : ℕ) : ℚ :=
  (∏ i ∈ range k, (1 / 3 + (i : ℚ))) * (∏ i ∈ range k, (2 / 3 + (i : ℚ))) / ((k.factorial : ℚ) ^ 2)

lemma c_succ (k : ℕ) : c (k + 1) * ((k : ℚ) + 1) ^ 2 = (k + 1 / 3) * (k + 2 / 3) * c k := by
  unfold c
  rw [prod_range_succ, prod_range_succ, Nat.factorial_succ]
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma c_closed (d : ℕ) : c d = ((3 * d).factorial : ℚ) / (27 ^ d * (d.factorial : ℚ) ^ 3) := by
  induction d with
  | zero => simp [c]
  | succ n ih =>
    have h := c_succ n
    have hn : ((n : ℚ) + 1) ^ 2 ≠ 0 := by positivity
    have hc : c (n + 1) = (n + 1 / 3) * (n + 2 / 3) * c n / ((n : ℚ) + 1) ^ 2 := by
      rw [← h]; field_simp
    rw [hc, ih, show 3 * (n + 1) = 3 * n + 2 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      show 3 * n + 2 = 3 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    have h1 : (n.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- S_d = Σ_{k<d} c_k / (d - k). -/
def S (d : ℕ) : ℚ := ∑ k ∈ range d, c k / ((d : ℚ) - k)

/-- T_d = c_d (3 H_{3d} - H_d). -/
def T (d : ℕ) : ℚ := c d * (3 * harmonic (3 * d) - harmonic d)

lemma T_rec (n : ℕ) : ((n : ℚ) + 1) ^ 2 * T (n + 1) =
    (n + 1 / 3) * (n + 2 / 3) * T n + (2 * n + 1) * c n := by
  unfold T
  rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, harmonic_succ, harmonic_succ,
    show 3 * n + 2 = 3 * n + 1 + 1 by ring, harmonic_succ, harmonic_succ]
  have h := c_succ n
  have e : ((n : ℚ) + 1) ^ 2 * (c (n + 1) * (3 * ((harmonic (3 * n) + ((3 * n + 1 : ℕ) : ℚ)⁻¹ +
      ((3 * n + 1 + 1 : ℕ) : ℚ)⁻¹ + ((3 * n + 1 + 1 + 1 : ℕ) : ℚ)⁻¹)) -
      (harmonic n + ((n + 1 : ℕ) : ℚ)⁻¹))) =
      (c (n + 1) * ((n : ℚ) + 1) ^ 2) * (3 * ((harmonic (3 * n) + ((3 * n + 1 : ℕ) : ℚ)⁻¹ +
      ((3 * n + 1 + 1 : ℕ) : ℚ)⁻¹ + ((3 * n + 1 + 1 + 1 : ℕ) : ℚ)⁻¹)) -
      (harmonic n + ((n + 1 : ℕ) : ℚ)⁻¹)) := by ring
  rw [e, h]
  have h1 : (3 * (n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (3 * (n : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma S_rec (n : ℕ) : ((n : ℚ) + 1) ^ 2 * S (n + 1) =
    (n + 1 / 3) * (n + 2 / 3) * S n + (2 * n + 1) * c n := by
  unfold S
  -- split d^2 = (d-k)^2 + 2k(d-k) + k^2
  have hA : ((n : ℚ) + 1) ^ 2 * ∑ k ∈ range (n + 1), c k / (((n + 1 : ℕ) : ℚ) - k) =
      ∑ k ∈ range (n + 1), (c k * (((n : ℚ) + 1) - k) + 2 * k * c k) +
        ∑ k ∈ range (n + 1), (k : ℚ) ^ 2 * c k / (((n : ℚ) + 1) - k) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hk' : ((n : ℚ) + 1) - k ≠ 0 := by
      have : (k : ℚ) < n + 1 := by exact_mod_cast hk
      linarith
    push_cast
    field_simp
    ring
  have hB : ∑ k ∈ range (n + 1), (k : ℚ) ^ 2 * c k / (((n : ℚ) + 1) - k) =
      ∑ j ∈ range n, (j + 1 / 3) * (j + 2 / 3) * c j / ((n : ℚ) - j) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_div, add_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [← c_succ j]
    push_cast
    ring_nf
  have hC : (n + 1 / 3 : ℚ) * (n + 2 / 3) * ∑ j ∈ range n, c j / ((n : ℚ) - j) =
      ∑ j ∈ range n, (j + 1 / 3) * (j + 2 / 3) * c j / ((n : ℚ) - j) +
        ∑ j ∈ range n, ((n : ℚ) + 1 + j) * c j := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hj' : (n : ℚ) - j ≠ 0 := by
      have : (j : ℚ) < n := by exact_mod_cast hj
      linarith
    field_simp
    ring
  have hD : ∑ k ∈ range (n + 1), (c k * (((n : ℚ) + 1) - k) + 2 * k * c k) =
      ∑ j ∈ range n, ((n : ℚ) + 1 + j) * c j + (2 * n + 1) * c n := by
    rw [sum_range_succ]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · ring
  rw [hA, hB, hC, hD]
  ring

lemma S_eq_T (d : ℕ) : S d = T d := by
  induction d with
  | zero => simp [S, T]
  | succ n ih =>
    have h1 := S_rec n
    have h2 := T_rec n
    rw [ih] at h1
    have hn : ((n : ℚ) + 1) ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hn (h1.trans h2.symm)

lemma digamma_nat (n : ℕ) :
    Complex.digamma ((n : ℂ) + 1) = (harmonic n : ℂ) - Real.eulerMascheroniConstant := by
  induction n with
  | zero => simp [Complex.digamma_one]
  | succ n ih =>
    have hs : ∀ m : ℕ, ((n : ℂ) + 1) ≠ -(m : ℂ) := by
      intro m h
      have := congrArg Complex.re h
      simp at this
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
    push_cast
    rw [Complex.digamma_apply_add_one _ hs, ih, harmonic_succ]
    push_cast
    ring

end OMA.P2410

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_00118.main := by
  intro d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hL : ∑ k ∈ Finset.range (n + 1), 1 / (((n + 1 : ℕ) : ℂ) - k) *
        ((∏ i ∈ Finset.range k, (1 / 3 + (i : ℂ))) * (∏ i ∈ Finset.range k, (2 / 3 + (i : ℂ))) /
          ((k.factorial : ℂ) ^ 2)) = ((OMA.P2410.S (n + 1) : ℚ) : ℂ) := by
    unfold OMA.P2410.S OMA.P2410.c
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hL, OMA.P2410.S_eq_T]
  unfold OMA.P2410.T
  rw [OMA.P2410.c_closed]
  have e1 : (3 : ℂ) * ((n + 1 : ℕ) : ℂ) = ((3 * n + 2 : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [e1, OMA.P2410.digamma_nat, OMA.P2410.digamma_nat,
    show 3 * (n + 1) = 3 * n + 2 + 1 by ring, harmonic_succ]
  have h1 : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((3 * n + 2 + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [show (3 : ℂ) ^ (3 * n + 2 + 1) = 27 ^ (n + 1) by
    rw [show 3 * n + 2 + 1 = 3 * (n + 1) by ring, pow_mul]; norm_num]
  have h3 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h4 : (3 * (n : ℂ) + 2 + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (3 * n + 2)
  field_simp
  ring
