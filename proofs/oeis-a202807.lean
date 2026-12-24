import OMAStatements.S_oeis_a202807
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace OMA.P_oeis_a202807
open OMA.S_oeis_a202807

open Finset Matrix PowerSeries
open scoped PowerSeries

private def st : Matrix Row Row ℤ := fun old new => if follows old new ∧ old ≠ new then 1 else 0
private def sc (k : ℕ) : ℤ := ∑ r : Row, (st ^ k) 0 r

private def pt : ℕ → Row → ℤ
  | 0, _ => 1
  | n + 1, r => ∑ s : Row, if follows r s ∧ r ≠ s then pt n s else 0

private lemma pe (n : ℕ) (r : Row) : pt n r = ∑ s : Row, (st ^ n) r s := by
  induction n generalizing r with
  | zero => simp [pt, Matrix.one_apply]
  | succ n ih =>
    simp only [pt, ih, pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by by_cases h : follows r s ∧ r ≠ s <;> simp [st, h]

private lemma wt_bnd (row : Row) : firstHeight row + secondHeight row ≤ 6 := by fin_cases row <;> decide

private lemma ps : ∀ (k : ℕ) (i j : Row), firstHeight j + secondHeight j < firstHeight i + secondHeight i + k → (st ^ k) i j = 0
  | 0, i, j, h => by simp [show i ≠ j from by rintro rfl; omega]
  | k + 1, i, j, h => by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_eq_zero fun s _ => if hs : st i s = 0 then by simp [hs]
      else by
        have hf : follows i s ∧ i ≠ s := by_contra fun hc => hs (by simp [st, hc])
        rcases hf with ⟨⟨h1, _, h2, _⟩, hne⟩
        have hw : firstHeight i + secondHeight i < firstHeight s + secondHeight s := by
          by_contra hc; apply hne; apply Fin.ext; simp only [firstHeight, secondHeight] at *; omega
        rw [ps k s j (by omega), mul_zero]

private lemma sol : type_of% @main := by
  have exp (n : ℕ) : a (n + 1) = ∑ j ∈ range 7, (n.choose j : ℤ) * sc j := by
    have te : transition = st + 1 := by
      ext i j; by_cases h : i = j; · subst j; simp [transition, st, follows]
      · simp [transition, st, h]
    have hc := (Commute.one_right st).add_pow' n
    rw [Nat.sum_antidiagonal_eq_sum_range_succ fun i j => n.choose i • (st ^ i * (1 : Matrix Row Row ℤ) ^ j)] at hc
    simp only [one_pow, mul_one] at hc
    change ∑ r : Row, (transition ^ n) 0 r = _
    rw [te, hc]; simp only [Matrix.sum_apply, Matrix.smul_apply]; simp only [nsmul_eq_mul]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    change ∑ j ∈ range (n + 1), (n.choose j : ℤ) * sc j = _
    by_cases hn : n + 1 ≤ 7
    · exact Finset.sum_subset (range_mono hn) fun j _ hj => by
        rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega), Nat.cast_zero, zero_mul]
    · exact (Finset.sum_subset (range_mono (by omega)) fun j _ hj => by
        rw [show sc j = 0 from Finset.sum_eq_zero fun r _ => ps j 0 r (by have := wt_bnd r; simp only [mem_range] at hj; omega), mul_zero]).symm
  let bas (j : ℕ) : ℤ⟦X⟧ := X ^ (j + 1) * (invOneSubPow ℤ (j + 1)).val
  have se : mk a = ∑ j ∈ range 7, C (sc j) * bas j := by
    ext n; rw [map_sum, coeff_mk]; simp only [coeff_C_mul]
    cases n with
    | zero => simp [a, bas, coeff_X_pow_mul']
    | succ n =>
      have bc j : coeff (n + 1) (bas j) = (n.choose j : ℤ) := by
        dsimp only [bas]; rw [coeff_X_pow_mul', invOneSubPow_val_succ_eq_mk_add_choose]
        split_ifs with h; · rw [coeff_mk, show j + (n + 1 - (j + 1)) = n by omega]
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      simpa only [bc, mul_comm] using exp n
  have sc_eq k : sc k = pt k 0 := (pe k 0).symm
  have gf : ((1 - X) ^ 7 : ℤ⟦X⟧) * mk a = X * (1 - X + 11 * X ^ 2 - 12 * X ^ 3 + 6 * X ^ 4 - X ^ 5) := by
    rw [se, Finset.mul_sum, show (∑ j ∈ range 7, ((1 - X) ^ 7 : ℤ⟦X⟧) * (C (sc j) * bas j)) =
        ∑ j ∈ range 7, C (sc j) * (X ^ (j + 1) * (1 - X) ^ (6 - j)) from sum_congr rfl fun j hj => by
      have hj' := mem_range.1 hj
      rw [mul_left_comm]; congr 1
      calc ((1 - X) ^ 7 : ℤ⟦X⟧) * bas j = X ^ (j + 1) * (((1 - X) ^ ((6 - j) + (j + 1)) : ℤ⟦X⟧) * (invOneSubPow ℤ (j + 1)).val) := by
            rw [show 6 - j + (j + 1) = 7 by omega]; dsimp [bas]; ring
        _ = _ := by rw [one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sc_eq]
    rw [show pt 0 0 = 1 by decide, show pt 1 0 = 5 by decide, show pt 2 0 = 21 by decide,
      show pt 3 0 = 42 by decide, show pt 4 0 = 41 by decide, show pt 5 0 = 20 by decide, show pt 6 0 = 4 by decide]
    norm_num [map_ofNat]; ring
  refine ⟨gf, fun n hn => ?_⟩
  have h := gf
  rw [show ((1 - X) ^ 7 : ℤ⟦X⟧) * mk a = mk a - C 7 * (X ^ 1 * mk a) + C 21 * (X ^ 2 * mk a) - C 35 * (X ^ 3 * mk a) +
      C 35 * (X ^ 4 * mk a) - C 21 * (X ^ 5 * mk a) + C 7 * (X ^ 6 * mk a) - X ^ 7 * mk a by simp only [map_ofNat]; ring,
    show (X * (1 - X + 11 * X ^ 2 - 12 * X ^ 3 + 6 * X ^ 4 - X ^ 5) : ℤ⟦X⟧) =
      X ^ 1 - X ^ 2 + C 11 * X ^ 3 - C 12 * X ^ 4 + C 6 * X ^ 5 - X ^ 6 by simp only [map_ofNat]; ring] at h
  have he := congrArg (coeff n) h
  simp (disch := omega) only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow, if_true, if_false] at he
  omega

end OMA.P_oeis_a202807

theorem OMA.solution : type_of% @OMA.S_oeis_a202807.main := OMA.P_oeis_a202807.sol
