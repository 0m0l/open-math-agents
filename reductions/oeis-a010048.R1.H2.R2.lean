import OMAReductions.R_oeis_a010048_R1

/-!
# Reduction R2 for OEIS A010048.R1.H2: alternating-sum exclusion + non-linear factors in ℤ[X]

Target: `OMA.R_oeis_a010048_R1.H2` (`∀ n : ℕ, Even n → 4 ≤ n → Irreducible (fibPoly n)`).

What this reduction proves unconditionally:
1. `fibonomial n 0 = 1` and `fibonomial n n = 1`.
2. The integer lift `P_Z(n) = ∑ k ∈ range (n + 1), C (fibonomial n k : ℤ) * X ^ k` is monic of
   degree `n` with constant term `1`, and casts to `fibPoly n` over `ℚ`.
3. By Gauss's Lemma (`IsPrimitive.Int.irreducible_iff_irreducible_map_cast`), irreducibility of
   `fibPoly n` in `ℚ[X]` reduces to irreducibility of `P_Z(n)` in `ℤ[X]`.
4. Any linear factor `f` of `P_Z(n)` in `ℤ[X]` has `|f.leadingCoeff| = 1` and `f.coeff 0 ∣ 1`, so
   `f` has a root in `{1, -1}`.
5. `P_Z(n).eval 1 ≥ 1 > 0`, eliminating `1` unconditionally.
6. Hence all linear factors reduce solely to `H1` (`P_Z(n).eval (-1) ≠ 0`), and remaining
   factorizations reduce to `H2` (no factorization into two degree-`≥ 2` factors in `ℤ[X]`).
-/

namespace OMA.R_oeis_a010048_R1_H2_R2

open Polynomial Finset OMA.S_oeis_a010048

private lemma fib_fact_pos (n : ℕ) : 0 < ∏ i ∈ Finset.range n, Nat.fib (i + 1) :=
  Finset.prod_pos fun _ _ => Nat.fib_pos.mpr (by omega)

private lemma fibonomial_zero (n : ℕ) : fibonomial n 0 = 1 := by
  simp [fibonomial]

private lemma fibonomial_self (n : ℕ) : fibonomial n n = 1 := by
  unfold fibonomial
  have hprod :
      (∏ i ∈ Finset.range n, Nat.fib (n - i)) =
        ∏ i ∈ Finset.range n, Nat.fib (i + 1) := by
    rw [← Finset.prod_range_reflect (fun j => Nat.fib (n - j)) n]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 1
    omega
  rw [hprod]
  exact Nat.div_self (fib_fact_pos n)

private lemma fibPolyZ_coeff (n k : ℕ) :
    (∑ i ∈ Finset.range (n + 1), C (fibonomial n i : ℤ) * X ^ i).coeff k =
      if k ≤ n then (fibonomial n k : ℤ) else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma fibPolyZ_natDegree (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), C (fibonomial n i : ℤ) * X ^ i).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [fibPolyZ_coeff, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [fibPolyZ_coeff, if_pos le_rfl, fibonomial_self]
    norm_num

private lemma fibPolyZ_monic (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), C (fibonomial n i : ℤ) * X ^ i).Monic := by
  rw [Monic.def, leadingCoeff, fibPolyZ_natDegree, fibPolyZ_coeff, if_pos le_rfl, fibonomial_self]
  norm_num

private lemma fibPolyZ_coeff_zero (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), C (fibonomial n i : ℤ) * X ^ i).coeff 0 = 1 := by
  rw [fibPolyZ_coeff, if_pos (Nat.zero_le n), fibonomial_zero]
  norm_num

private lemma fibPolyZ_map_cast (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), C (fibonomial n i : ℤ) * X ^ i).map (Int.castRingHom ℚ) =
      fibPoly n := by
  simp [fibPoly, Polynomial.map_sum]

private lemma fibPolyZ_eval_one_pos (n : ℕ) :
    0 < (∑ i ∈ Finset.range (n + 1), C (fibonomial n i : ℤ) * X ^ i).eval 1 := by
  rw [eval_finsetSum]
  have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hnonneg : ∀ i ∈ Finset.range (n + 1), 0 ≤ (C (fibonomial n i : ℤ) * X ^ i).eval 1 := by
    intro i _
    simp
  have h0 : 0 < (C (fibonomial n 0 : ℤ) * X ^ 0).eval 1 := by
    simp [fibonomial_zero]
  exact Finset.sum_pos' hnonneg ⟨0, hmem, h0⟩

private lemma fibPolyZ_eval_neg_one (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), C (fibonomial n i : ℤ) * X ^ i).eval (-1) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (fibonomial n k : ℤ) := by
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

private lemma isUnit_of_natDegree_eq_zero_int {f : ℤ[X]}
    (hf0 : f.natDegree = 0) (hf_dvd_one : f.coeff 0 ∣ 1) : IsUnit f := by
  have heq : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hf0
  rw [heq]
  exact (isUnit_iff_dvd_one.mpr hf_dvd_one).map C

private lemma root_pm_one_of_linear_dvd_fibPolyZ {n : ℕ} {f g : ℤ[X]}
    (hfg : (∑ i ∈ Finset.range (n + 1), C (fibonomial n i : ℤ) * X ^ i) = f * g)
    (hf1 : f.natDegree = 1) :
    f.eval 1 = 0 ∨ f.eval (-1) = 0 := by
  have hlc_mul : f.leadingCoeff * g.leadingCoeff = 1 := by
    have := congrArg leadingCoeff hfg
    rw [(fibPolyZ_monic n).leadingCoeff, leadingCoeff_mul] at this
    exact this.symm
  have hc0_mul : f.coeff 0 * g.coeff 0 = 1 := by
    have := congrArg (fun p : ℤ[X] => p.coeff 0) hfg
    rw [fibPolyZ_coeff_zero, mul_coeff_zero] at this
    exact this.symm
  have hlc_pm : f.coeff 1 = 1 ∨ f.coeff 1 = -1 := by
    have hu : IsUnit f.leadingCoeff := isUnit_iff_dvd_one.mpr ⟨g.leadingCoeff, hlc_mul.symm⟩
    rw [leadingCoeff, hf1] at hu
    exact Int.isUnit_iff.mp hu
  have hc0_pm : f.coeff 0 = 1 ∨ f.coeff 0 = -1 :=
    Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨g.coeff 0, hc0_mul.symm⟩)
  have heval : ∀ r : ℤ, f.eval r = f.coeff 0 + f.coeff 1 * r := by
    intro r
    rw [eval_eq_sum_range, hf1, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rcases hlc_pm with h1 | h1 <;> rcases hc0_pm with h0 | h0
  · right; rw [heval, h0, h1]; ring
  · left; rw [heval, h0, h1]; ring
  · left; rw [heval, h0, h1]; ring
  · right; rw [heval, h0, h1]; ring

/-- `H1`: For every even `n ≥ 4`, `fibPoly n` does not vanish at `-1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (fibonomial n k : ℤ)) ≠ 0

/-- `H2`: For every even `n ≥ 4`, the monic integer lift of `fibPoly n` does not factor in
`ℤ[X]` into two polynomials of degree at least `2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → ∀ f g : ℤ[X],
    (∑ k ∈ Finset.range (n + 1), C (fibonomial n k : ℤ) * X ^ k) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree → False

theorem main : H1 → H2 → OMA.R_oeis_a010048_R1.H2 := by
  intro h1 h2 n heven hn4
  rw [← fibPolyZ_map_cast n]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (fibPolyZ_monic n).isPrimitive).mp
  have hnot_unit : ¬ IsUnit (∑ i ∈ Finset.range (n + 1), C (fibonomial n i : ℤ) * X ^ i) := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [fibPolyZ_natDegree] at h0
    omega
  refine ⟨hnot_unit, ?_⟩
  intro f g hfg
  have hne : (∑ i ∈ Finset.range (n + 1), C (fibonomial n i : ℤ) * X ^ i) ≠ 0 :=
    (fibPolyZ_monic n).ne_zero
  have hf_ne : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hne)
  have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hne)
  have hsum : f.natDegree + g.natDegree = n := by
    rw [← natDegree_mul hf_ne hg_ne, ← hfg, fibPolyZ_natDegree]
  have hc0_mul : f.coeff 0 * g.coeff 0 = 1 := by
    have := congrArg (fun p : ℤ[X] => p.coeff 0) hfg
    rw [fibPolyZ_coeff_zero, mul_coeff_zero] at this
    exact this.symm
  by_cases hf0 : f.natDegree = 0
  · exact Or.inl (isUnit_of_natDegree_eq_zero_int hf0 ⟨g.coeff 0, hc0_mul.symm⟩)
  · by_cases hg0 : g.natDegree = 0
    · exact Or.inr (isUnit_of_natDegree_eq_zero_int hg0 ⟨f.coeff 0, by rw [mul_comm]; exact hc0_mul.symm⟩)
    · exfalso
      by_cases hf1 : f.natDegree = 1
      · rcases root_pm_one_of_linear_dvd_fibPolyZ hfg hf1 with hr1 | hrm1
        · have hp := congrArg (fun p : ℤ[X] => p.eval 1) hfg
          rw [eval_mul, hr1, zero_mul] at hp
          exact (fibPolyZ_eval_one_pos n).ne' hp
        · have hp := congrArg (fun p : ℤ[X] => p.eval (-1)) hfg
          rw [eval_mul, hrm1, zero_mul, fibPolyZ_eval_neg_one] at hp
          exact h1 n heven hn4 hp
      · by_cases hg1 : g.natDegree = 1
        · rcases root_pm_one_of_linear_dvd_fibPolyZ (by rw [mul_comm, hfg]) hg1 with hr1 | hrm1
          · have hp := congrArg (fun p : ℤ[X] => p.eval 1) hfg
            rw [eval_mul, hr1, mul_zero] at hp
            exact (fibPolyZ_eval_one_pos n).ne' hp
          · have hp := congrArg (fun p : ℤ[X] => p.eval (-1)) hfg
            rw [eval_mul, hrm1, mul_zero, fibPolyZ_eval_neg_one] at hp
            exact h1 n heven hn4 hp
        · exact h2 n heven hn4 f g hfg (by omega) (by omega)

end OMA.R_oeis_a010048_R1_H2_R2
