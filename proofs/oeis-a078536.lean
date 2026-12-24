import OMAStatements.S_oeis_a078536
import Mathlib

/-!
The partition coefficient construction and double induction are generalized from
@colorcatalyst's accepted quaternary proof (#51652), building on @Volkopat's
earlier quaternary proof (#32629) and analogous ternary construction:
https://github.com/lefttosolve2/open-math-agents/blob/6f4a389866d3124ea241bbf55d8fd46367cb2fec/proofs/oeis-a078536.lean
https://github.com/lefttosolve2/open-math-agents/blob/6f4a389866d3124ea241bbf55d8fd46367cb2fec/proofs/oeis-a078122.lean
For @follperson, OpenAI Codex generalized the construction to every positive base,
proved the additive matrix multiplication law, and recovered the entire matrix
from its first row, first column and the shifted power relation.
-/
namespace OMA.P_oeis_a078536
open OMA.S_oeis_a078536

noncomputable def invPow (B j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun r => if B ^ j ∣ r then (1 : ℤ) else 0)
noncomputable def prodPow (B d : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range (d + 1), invPow B j
noncomputable def b (B d N : ℕ) : ℤ := PowerSeries.coeff N (prodPow B d)
noncomputable def c (B d q : ℕ) : ℤ := b B d (B ^ d * q)

lemma b_zero (B N : ℕ) : b B 0 N = 1 := by simp [b, prodPow, invPow]
lemma c_zero_left (B q : ℕ) : c B 0 q = 1 := by simp [c, b_zero]
lemma b_at_zero (B d : ℕ) : b B d 0 = 1 := by
  simp only [b, prodPow, PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [invPow]
lemma c_zero_right (B d : ℕ) : c B d 0 = 1 := by simp [c, b_at_zero]

private lemma geometric_stride (s : ℕ) (hs : s ≠ 0) :
    (1 - PowerSeries.X ^ s) *
      PowerSeries.mk (fun r => if s ∣ r then (1 : ℤ) else 0) = 1 := by
  have expand_eq : PowerSeries.expand s hs (PowerSeries.mk 1 : PowerSeries ℤ) =
      PowerSeries.mk (fun r => if s ∣ r then (1 : ℤ) else 0) := by
    ext r
    simp [PowerSeries.coeff_expand]
  have h := congrArg (PowerSeries.expand s hs)
    (PowerSeries.mk_one_mul_one_sub_eq_one ℤ)
  simpa [map_mul, map_sub, PowerSeries.expand_X, expand_eq, mul_comm] using h

lemma invPow_mul_one_sub (B : ℕ) (hB : 0 < B) (j : ℕ) :
    (1 - PowerSeries.X ^ (B ^ j)) * invPow B j = 1 :=
  geometric_stride (B ^ j) (by positivity)

lemma b_sub_step (B : ℕ) (hB : 0 < B) (d N : ℕ) (hN : B ^ (d + 1) ≤ N) :
    b B (d + 1) N - b B (d + 1) (N - B ^ (d + 1)) = b B d N := by
  have hprod : (1 - PowerSeries.X ^ (B ^ (d + 1))) * prodPow B (d + 1) = prodPow B d := by
    simp only [prodPow, Finset.prod_range_succ]
    rw [mul_left_comm, invPow_mul_one_sub B hB, mul_one]
  have hc := congr_arg (PowerSeries.coeff N) hprod
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', if_pos hN] at hc
  exact hc

lemma c_step (B : ℕ) (hB : 0 < B) (d q : ℕ) :
    c B (d + 1) (q + 1) = c B (d + 1) q + c B d (B * (q + 1)) := by
  have hle : B ^ (d + 1) ≤ B ^ (d + 1) * (q + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos q)
  have h := b_sub_step B hB d (B ^ (d + 1) * (q + 1)) hle
  have hsub : B ^ (d + 1) * (q + 1) - B ^ (d + 1) = B ^ (d + 1) * q := by
    rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]
  have h4 : B ^ (d + 1) * (q + 1) = B ^ d * (B * (q + 1)) := by
    rw [pow_succ]; ring
  rw [hsub] at h
  have h' : c B (d + 1) (q + 1) - c B (d + 1) q = c B d (B * (q + 1)) := by
    simpa only [c, h4] using h
  linarith


lemma c_conv (B : ℕ) (hB : 0 < B) : ∀ (d : ℕ) (u v : ℕ), 1 ≤ u → 1 ≤ v →
    ∑ r ∈ Finset.range (d + 1), c B (d - r) (u * B ^ r - 1) * c B r (v - 1) = c B d (u + v - 1) := by
  intro d
  induction d with
  | zero =>
    intro u v _ _
    simp [c_zero_left B]
  | succ d ihd =>
    intro u v hu hv
    -- First prove v = 1!
    have hbase : ∀ w : ℕ, 1 ≤ w →
        ∑ r ∈ Finset.range (d + 2), c B (d + 1 - r) (w * B ^ r - 1) = c B (d + 1) w := by
      intro w hw
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.sub_zero]
      have hshift : ∑ r ∈ Finset.range (d + 1), c B (d + 1 - (r + 1)) (w * B ^ (r + 1) - 1) =
          ∑ r ∈ Finset.range (d + 1), c B (d - r) ((B * w) * B ^ r - 1) * c B r (1 - 1) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Nat.sub_self, c_zero_right B, mul_one, Nat.succ_sub_succ_eq_sub]
        congr 2; rw [pow_succ']; ring
      rw [hshift, ihd (B * w) 1 (by have := Nat.mul_pos hB (show 0 < w by omega); omega) (by omega)]
      have hstep := c_step B hB d (w - 1)
      have hw1 : w - 1 + 1 = w := by omega
      rw [hw1] at hstep
      have h4w : B * w + 1 - 1 = B * w := by omega
      rw [h4w]
      linarith
    -- Now induct on v >= 1!
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    induction v' with
    | zero =>
      simp only [Nat.sub_self, c_zero_right B, mul_one, show u + (0 + 1) - 1 = u by omega]
      exact hbase u hu
    | succ v' ihv =>
      have hdiff :
          (∑ r ∈ Finset.range (d + 2), c B (d + 1 - r) (u * B ^ r - 1) * c B r (v' + 1)) -
          (∑ r ∈ Finset.range (d + 2), c B (d + 1 - r) (u * B ^ r - 1) * c B r v') =
          c B d (B * (u + v' + 1)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
        simp only [c_zero_left B, mul_one, sub_self, add_zero]
        have hterm : ∀ r ∈ Finset.range (d + 1),
            c B (d + 1 - (r + 1)) (u * B ^ (r + 1) - 1) * c B (r + 1) (v' + 1) -
            c B (d + 1 - (r + 1)) (u * B ^ (r + 1) - 1) * c B (r + 1) v' =
            c B (d - r) ((B * u) * B ^ r - 1) * c B r ((B * (v' + 1) + 1) - 1) := by
          intro r _
          rw [Nat.succ_sub_succ_eq_sub, ← mul_sub]
          have hst := c_step B hB r v'
          have hsub : c B (r + 1) (v' + 1) - c B (r + 1) v' = c B r (B * (v' + 1)) := by linarith
          rw [hsub, show u * B ^ (r + 1) = B * u * B ^ r by rw [pow_succ']; ring,
            show B * (v' + 1) + 1 - 1 = B * (v' + 1) by omega]
        rw [Finset.sum_congr rfl hterm, ihd (B * u) (B * (v' + 1) + 1) (by have := Nat.mul_pos hB (show 0 < u by omega); omega) (by omega)]
        congr 1
        rw [← Nat.add_assoc, Nat.add_sub_cancel]
        ring
      have hstep := c_step B hB d (u + v')
      have ihv' := ihv (Nat.succ_pos v')
      have h1 : u + (v' + 1 + 1) - 1 = u + v' + 1 := by omega
      have h2 : u + (v' + 1) - 1 = u + v' := by omega
      simp only [Nat.add_sub_cancel] at ihv' ⊢
      rw [h2] at ihv'
      rw [h1]
      linarith


noncomputable def kernel (B u i j : ℕ) : ℤ :=
  if j ≤ i then c B (i - j) (u * B ^ j - 1) else 0

/-- A convolution in the coefficient table gives addition of the parameters
under lower triangular matrix multiplication. -/
theorem kernel_mul (B : ℕ) (hB : 0 < B)
    (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (i j : ℕ) :
    ltMatMul (kernel B u) (kernel B v) i j = kernel B (u + v) i j := by
  by_cases h : j ≤ i
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    unfold ltMatMul
    rw [show j + d + 1 = j + (d + 1) by omega, Finset.sum_range_add]
    have hz : ∑ k ∈ Finset.range j, kernel B u (j + d) k * kernel B v k j = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [kernel, Nat.not_le.mpr (Finset.mem_range.mp hk)]
    rw [hz, zero_add]
    have identity := c_conv B hB d (u * B ^ j) (v * B ^ j) (Nat.mul_pos hu (pow_pos hB _)) (Nat.mul_pos hv (pow_pos hB _))
    rw [← Nat.add_mul] at identity
    simp only [kernel, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
    convert identity using 1
    apply Finset.sum_congr rfl
    intro r hr
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp [hrd, Nat.add_sub_add_left, pow_add, Nat.mul_assoc]
  · rw [kernel, if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    have hki := Finset.mem_range.mp hk
    simp [kernel, show ¬ j ≤ k by omega]

theorem ltMatPow_one (M : ℕ → ℕ → ℤ) : ltMatPow M 1 = M := by
  funext i j
  simp [ltMatPow, ltMatMul, ite_mul, Finset.sum_ite_eq]

theorem kernel_pow (B : ℕ) (hB : 0 < B)
    (u : ℕ) (hu : 0 < u) (m : ℕ) :
    ltMatPow (kernel B u) (m + 1) = kernel B ((m + 1) * u) := by
  induction m with
  | zero => simp [ltMatPow_one]
  | succ m ih =>
    funext i j
    change ltMatMul (ltMatPow (kernel B u) (m+1)) (kernel B u) i j = _
    rw [ih, kernel_mul B hB _ _ (Nat.mul_pos (Nat.succ_pos _) hu) hu]
    simp [Nat.succ_mul]

theorem pow_congr_rows (M N : ℕ → ℕ → ℤ) (n : ℕ)
    (eqRows : ∀ i ≤ n, ∀ j, M i j = N i j) (m : ℕ) :
    ∀ i ≤ n, ∀ j, ltMatPow M m i j = ltMatPow N m i j := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro i hi j
    simp only [ltMatPow, ltMatMul]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
    rw [ih i hi k, eqRows k hk' j]

/-- A shift of the matrix power determines each new row from the earlier rows. -/
theorem unique_shift (M T : ℕ → ℕ → ℤ) (B : ℕ)
    (initial : ∀ j, M 0 j = T 0 j) (column : ∀ i, M i 0 = T i 0)
    (ms : ∀ i j, ltMatPow M B i j = M (i+1) (j+1))
    (ts : ∀ i j, ltMatPow T B i j = T (i+1) (j+1)) : M = T := by
  funext i j
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    cases i with
    | zero => exact initial j
    | succ i =>
      cases j with
      | zero => exact column _
      | succ j =>
        rw [← ms, ← ts]
        exact pow_congr_rows M T i (fun a ha b => ih a (by omega) b) B i le_rfl j

/-- For any positive base, the shifted power, first row and first column
determine the whole matrix of partition coefficients, including its diagonal. -/
theorem partition_matrix (B : ℕ) (hB : 0 < B) (M : ℕ → ℕ → ℤ)
    (row : ∀ j, 0 < j → M 0 j = 0) (column : ∀ i, M i 0 = 1)
    (shift : ∀ i j, ltMatPow M B i j = M (i+1) (j+1)) :
    M = kernel B 1 := by
  let T := kernel B 1
  apply unique_shift M T B _ _ shift
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    have powers := kernel_pow B hB 1 (by decide) m
    change B = m + 1 at hm
    rw [← hm, Nat.mul_one] at powers
    intro i j
    change ltMatPow (kernel B 1) B i j = _
    rw [powers]
    simp [T, kernel, pow_succ']
  · intro j
    cases j with
    | zero => simp [T, kernel, column, c_zero_left]
    | succ j => simp [T, kernel, row _ (Nat.succ_pos _)]
  · intro i
    simp [T, kernel, column, c_zero_right]

end OMA.P_oeis_a078536

open OMA.P_oeis_a078536 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078536.main := by
  intro M lower column shift n k hk
  rw [partition_matrix 4 (by decide) M (lower 0) column shift]
  simp only [kernel, if_pos (le_of_lt hk), one_mul, c, b, prodPow, invPow]
  rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
