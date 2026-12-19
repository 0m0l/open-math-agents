import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1

/-!
# Two-point correlation from divisibility discrepancy and a short sum

For each dilation H < r ≤ 2H, restrict x to multiples of r up to rN.
On writing x = rn, the two factors at x and x + rd acquire the same sign,
so their product recovers the original summand. Weighting this restriction
by r gives total amplification at least H².

Subtract the unrestricted sum for each r. The resulting discrepancy has
the centered weight r times the indicator of divisibility, minus one.
In the unrestricted term, reversing the sums produces a short progression
with a moving lower endpoint. Its second moment only needs a bound twice
the upper bound for the diagonal contribution. The dilation scale is
chosen before the length N, so neither estimate requires uniformity in H.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1

open ArithmeticFunction Finset

private def corr (d N : ℕ) : ℤ :=
  ∑ n ∈ Icc 1 N, liouville n * liouville (n + d)

private def block (H : ℕ) := Ioc H (2 * H)

private def window (d H N x : ℕ) : ℤ :=
  ∑ r ∈ block H, if x ≤ r * N then liouville (x + r * d) else 0

private def discrepancy (d H N : ℕ) : ℤ :=
  ∑ r ∈ block H, ∑ x ∈ Icc 1 (r * N),
    ((if r ∣ x then (r : ℤ) else 0) - 1) * (liouville x * liouville (x + r * d))

private lemma sign_sq {n : ℕ} (hn : 0 < n) : liouville n ^ 2 = 1 := by
  rw [liouville_apply hn.ne', ← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma sign_mul {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    liouville (r * n) = liouville r * liouville n := by
  rw [liouville_apply (Nat.mul_pos hr hn).ne', liouville_apply hr.ne',
    liouville_apply hn.ne', cardFactors_mul hr.ne' hn.ne', pow_add]

private lemma dilate (d N r : ℕ) (hr : 0 < r) :
    (r : ℤ) * corr d N =
      ∑ x ∈ Icc 1 (r * N),
        (if r ∣ x then (r : ℤ) else 0) * (liouville x * liouville (x + r * d)) := by
  simp only [corr, mul_sum, ite_mul, zero_mul, ← sum_filter]
  refine sum_nbij' (r * ·) (· / r) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hn₁, Nat.mul_le_mul_left r hn₂⟩,
      dvd_mul_right _ _⟩
  · intro x hx
    obtain ⟨hx, k, rfl⟩ := mem_filter.mp hx
    rw [Nat.mul_div_cancel_left _ hr]
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hlo, Nat.le_of_mul_le_mul_left hhi hr⟩
  · exact fun n _ => Nat.mul_div_cancel_left n hr
  · exact fun x hx => Nat.mul_div_cancel' (mem_filter.mp hx).2
  · intro n hn
    have hn' : 0 < n := (mem_Icc.mp hn).1
    rw [← Nat.mul_add, sign_mul hr hn', sign_mul hr (by omega : 0 < n + d),
      mul_mul_mul_comm (liouville r) (liouville n), ← sq, sign_sq hr, one_mul]

private def mass (H : ℕ) : ℤ := ∑ r ∈ block H, (r : ℤ)

private lemma mass_lower (H : ℕ) : (H : ℤ) ^ 2 ≤ mass H := by
  have hc : (block H).card = H := by rw [block, Nat.card_Ioc]; omega
  calc
    _ = ∑ _r ∈ block H, (H : ℤ) := by rw [sum_const, hc, nsmul_eq_mul, sq]
    _ ≤ mass H := sum_le_sum fun r hr => Int.ofNat_le.mpr (mem_Ioc.mp hr).1.le

private def freeSum (d H N : ℕ) : ℤ :=
  ∑ x ∈ Icc 1 (2 * H * N), liouville x * window d H N x

private lemma reverse_sum (d H N : ℕ) :
    freeSum d H N =
      ∑ r ∈ block H, ∑ x ∈ Icc 1 (r * N), liouville x * liouville (x + r * d) := by
  simp only [freeSum, window, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have hle := Nat.mul_le_mul_right N (mem_Ioc.mp hr).2
  have he : (Icc 1 (2 * H * N)).filter (fun x => x ≤ r * N) = Icc 1 (r * N) := by
    ext x
    simp only [mem_filter, mem_Icc]
    omega
  rw [← sum_filter, he]

private lemma amplify (d H N : ℕ) :
    mass H * corr d N = discrepancy d H N + freeSum d H N := by
  rw [mass, sum_mul, discrepancy, reverse_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have hr' : 0 < r := lt_of_le_of_lt (Nat.zero_le H) (mem_Ioc.mp hr).1
  rw [dilate d N r hr', ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

private lemma free_sq (d H N : ℕ)
    (he : (∑ x ∈ Icc 1 (2 * H * N), window d H N x ^ 2) ≤ 2 * (H : ℤ) ^ 2 * N) :
    freeSum d H N ^ 2 ≤ 4 * (H : ℤ) ^ 3 * (N : ℤ) ^ 2 := by
  have hc : (∑ x ∈ Icc 1 (2 * H * N), liouville x ^ 2) = 2 * (H : ℤ) * N := by
    calc
      _ = ∑ _x ∈ Icc 1 (2 * H * N), (1 : ℤ) :=
        sum_congr rfl fun x hx => sign_sq (mem_Icc.mp hx).1
      _ = _ := by simp [Nat.card_Icc]
  have h := sum_mul_sq_le_sq_mul_sq (Icc 1 (2 * H * N)) (fun x => liouville x)
    (window d H N)
  rw [hc] at h
  exact h.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (H : ℤ) * N)).trans
    (le_of_eq (by ring)))

private lemma free_bound (d H N m : ℕ) (hH : 16 * m ^ 2 ≤ H)
    (he : (∑ x ∈ Icc 1 (2 * H * N), window d H N x ^ 2) ≤ 2 * (H : ℤ) ^ 2 * N) :
    2 * (m : ℤ) * |freeSum d H N| ≤ (H : ℤ) ^ 2 * N := by
  have hH' : 16 * (m : ℤ) ^ 2 ≤ H := by exact_mod_cast hH
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_abs]
  calc
    _ ≤ (2 * (m : ℤ)) ^ 2 * (4 * (H : ℤ) ^ 3 * (N : ℤ) ^ 2) :=
      mul_le_mul_of_nonneg_left (free_sq d H N he) (sq_nonneg _)
    _ = 16 * (m : ℤ) ^ 2 * ((H : ℤ) ^ 3 * (N : ℤ) ^ 2) := by ring
    _ ≤ (H : ℤ) * ((H : ℤ) ^ 3 * (N : ℤ) ^ 2) :=
      mul_le_mul_of_nonneg_right hH' (by positivity)
    _ = _ := by ring

/-- Averaged cancellation of the centered divisibility weights at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ m : ℕ, 1 ≤ m → ∀ B : ℕ, ∃ H ≥ B, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (m : ℤ) * |∑ r ∈ Ioc H (2 * H), ∑ x ∈ Icc 1 (r * N),
      ((if r ∣ x then (r : ℤ) else 0) - 1) * (liouville x * liouville (x + r * d))| ≤
      (H : ℤ) ^ 2 * N

/-- Mean square of truncated progression sums for each fixed step and length. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ H : ℕ, 1 ≤ H → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (∑ x ∈ Icc 1 (2 * H * N),
      (∑ r ∈ Ioc H (2 * H), if x ≤ r * N then liouville (x + r * d) else 0) ^ 2) ≤
      2 * (H : ℤ) ^ 2 * N

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1.H2 := by
  intro h₁ h₂ d hd m hm
  obtain ⟨H, hH, A, hA⟩ := h₁ d hd (2 * m) (by omega) (16 * m ^ 2)
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hH
  obtain ⟨B, hB⟩ := h₂ d hd H hp
  refine ⟨max A B, fun N hN => ?_⟩
  obtain ⟨ha, hb⟩ := max_le_iff.mp hN
  have hD : ((2 * m : ℕ) : ℤ) * |discrepancy d H N| ≤ (H : ℤ) ^ 2 * N := hA N ha
  push_cast at hD
  have hF := free_bound d H N m hH (hB N hb)
  have hw := mass_lower H
  have hw' : 0 < mass H := lt_of_lt_of_le (by positivity) hw
  change (m : ℤ) * |corr d N| ≤ N
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * mass H)
  calc
    _ = 2 * (m : ℤ) * |mass H * corr d N| := by
      rw [abs_mul, abs_of_pos hw']
      ring
    _ ≤ 2 * (m : ℤ) * (|discrepancy d H N| + |freeSum d H N|) := by
      rw [amplify]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ 2 * (H : ℤ) ^ 2 * N := by linarith only [hD, hF]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by decide))
      (by positivity)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1
