import OMAReductions.R_oeis_a357506_R1_H1_R1

/-! Alternating form of the Apéry numbers:
`∑ C(n,k)^2 C(n+k,k) = ∑ (-1)^(n+k) C(n,k) C(n+k,k)^2`.

Expand one factor `C(n+k,k) = ∑_j C(n,j) C(k,j)` (Vandermonde), swap the sums, and evaluate
the inner sum `∑_k (-1)^(n+k) C(n,k) C(n+k,k) C(k,j) = C(n,j) C(n+j,j)`: with `n = j + m` and
`k = j + i`, `C(n,k) C(k,j) = C(n,j) C(m,i)`, and what is left is an `m`-th forward difference
of `x ↦ C(x, m + j)`, which is `C(x, j)` (`fwdDiff_iter_choose`). -/

namespace OMA.Sol_oeis_a357506

open Finset

theorem fdiff (m c a : ℕ) :
    ∑ i ∈ range (m + 1), (-1 : ℤ) ^ (m - i) * (m.choose i : ℤ) * ((a + i).choose (m + c) : ℤ)
      = (a.choose c : ℤ) := by
  have h1 := fwdDiff_iter_eq_sum_shift (1 : ℕ) (fun x : ℕ => (x.choose (m + c) : ℤ)) m a
  rw [fwdDiff_iter_choose c m] at h1
  simp only [smul_eq_mul, mul_one] at h1
  exact h1.symm

theorem vdm (n k : ℕ) :
    ((n + k).choose k : ℤ) = ∑ j ∈ range (n + 1), (n.choose j : ℤ) * (k.choose j : ℤ) := by
  have h : (n + k).choose k = ∑ j ∈ range (n + 1), n.choose j * k.choose j := by
    rw [← Nat.choose_symm_add, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => n.choose a * k.choose b)]
    rw [← Finset.sum_range_reflect (fun j => n.choose j * k.choose j) (n + 1)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [show n + 1 - 1 - j = n - j by omega]
    rw [Nat.choose_symm hj']
  exact_mod_cast h

theorem inner (n j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ range (n + 1),
        (-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) * (k.choose j : ℤ)
      = (n.choose j : ℤ) * ((n + j).choose j : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + m + 1 = j + (m + 1) by omega, Finset.sum_range_add]
  have z : ∑ k ∈ range j, (-1 : ℤ) ^ (j + m + k) * ((j + m).choose k : ℤ) *
      ((j + m + k).choose k : ℤ) * (k.choose j : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
    simp
  rw [z, zero_add]
  have hf := fdiff m j (j + m + j)
  rw [← hf, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e1 : (j + m).choose (j + i) * (j + i).choose j = (j + m).choose j * m.choose i := by
    rw [Nat.choose_mul (by omega : j ≤ j + i), show j + m - j = m by omega,
      show j + i - j = i by omega]
  have e2 : (j + m + (j + i)).choose (j + i) = (j + m + j + i).choose (m + j) := by
    rw [show j + m + (j + i) = j + i + (m + j) by omega, Nat.choose_symm_add,
      show j + i + (m + j) = j + m + j + i by omega]
  have e3 : (-1 : ℤ) ^ (j + m + (j + i)) = (-1) ^ (m - i) := by
    rw [show j + m + (j + i) = (m - i) + 2 * (j + i) by omega, pow_add, pow_mul]
    norm_num
  have e1' : ((j + m).choose (j + i) : ℤ) * ((j + i).choose j : ℤ)
      = ((j + m).choose j : ℤ) * (m.choose i : ℤ) := by exact_mod_cast e1
  rw [e3, e2]
  linear_combination ((-1 : ℤ) ^ (m - i) * ((j + m + j + i).choose (m + j) : ℤ)) * e1'

end OMA.Sol_oeis_a357506

open Finset in
theorem OMA.solution : OMA.R_oeis_a357506_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a357506_R1_H1_R1.H1
  intro n
  have step1 : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n + k) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) ^ 2
      = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1), (n.choose j : ℤ) *
          ((-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) * (k.choose j : ℤ)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hv := OMA.Sol_oeis_a357506.vdm n k
    have hs : ∑ j ∈ range (n + 1), (n.choose j : ℤ) *
          ((-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) * (k.choose j : ℤ))
        = ((-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ)) *
            ∑ j ∈ range (n + 1), (n.choose j : ℤ) * (k.choose j : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hs, ← hv]
    ring
  rw [step1, Finset.sum_comm]
  have ha : (OMA.S_oeis_a357506.aperyB n : ℤ)
      = ∑ j ∈ range (n + 1), (n.choose j : ℤ) * ((n.choose j : ℤ) * ((n + j).choose j : ℤ)) := by
    unfold OMA.S_oeis_a357506.aperyB
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [ha]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [← Finset.mul_sum,
    OMA.Sol_oeis_a357506.inner n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
