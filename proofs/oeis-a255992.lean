import OMAStatements.S_oeis_a255992

namespace OMA.Sol_oeis_a255992

open PowerSeries OMA.S_oeis_a255992 Finset

lemma c0 (k p c) : countFrom k p c 0 = 1 := by simp [countFrom, scan]

lemma cs (k p c m) : countFrom k p c (m + 1) =
    (if p ∧ c ≠ 0 then 0 else countFrom k false (if p then k - 1 else c - 1) m) +
      countFrom k true (c - 1) m := by
  simp only [countFrom, card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  cases p <;> by_cases hc : c = 0 <;> simp [hc, add_comm, scan, List.ofFn_succ]

noncomputable def F (k c : ℕ) : ℤ⟦X⟧ := mk fun m => (countFrom k false c m : ℤ)
noncomputable def G (k c : ℕ) : ℤ⟦X⟧ := mk fun m => (countFrom k true c m : ℤ)

lemma Fr (k c) : F k c = 1 + X * (F k (c - 1) + G k (c - 1)) := by
  ext (_|n) <;> simp [F, G, cs, c0, coeff_succ_X_mul, coeff_one]

lemma Gr (k c) : G k (c + 1) = 1 + X * G k c := by
  ext (_|n) <;> simp [G, cs, c0, coeff_succ_X_mul, coeff_one]

lemma G0 (k) : G k 0 = 1 + X * (G k 0 + F k (k - 1)) := by
  ext (_|n) <;> simp [F, G, cs, c0, coeff_succ_X_mul, coeff_one, add_comm]

lemma Gc (k c) : (1 - X) * G k c = 1 - X ^ c + (1 - X) * X ^ c * G k 0 := by
  induction c with
  | zero => ring
  | succ c ih => rw [Gr]; linear_combination X * ih

lemma Fc (k c : ℕ) : (1 - X) ^ 2 * F k c = 1 - ((c : ℤ⟦X⟧) + 1) * X ^ c + (c : ℤ⟦X⟧) * X ^ (c + 1) +
    (1 - X) ^ 2 * X ^ c * ((c : ℤ⟦X⟧) * G k 0 + F k 0) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Fr, Nat.add_sub_cancel]; push_cast; linear_combination X * ih + X * (1 - X) * Gc k c

theorem gf : GeneratingFunction := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have E1 := Fr (j + 1) 0
  have E2 := G0 (j + 1)
  rw [Nat.zero_sub] at E1
  rw [Nat.add_sub_cancel] at E2
  show F (j + 1) 0 * _ = _
  simp only [zsmul_eq_mul]
  push_cast
  linear_combination (-(X - 1) ^ 2 * (X * X ^ j * j + X - 1)) * E1
    + X * (X - 1) ^ 2 * E2 + X ^ 2 * Fc (j + 1) j

noncomputable def Y : ℤ⟦X⟧ := (invOneSubPow ℤ 2).val

lemma Ym : Y * (1 - X) ^ 2 = 1 := by
  rw [Y, ← invOneSubPow_inv_eq_one_sub_pow]; exact (invOneSubPow ℤ 2).val_inv

noncomputable def Q (k : ℕ) : ℤ⟦X⟧ := ((k : ℤ⟦X⟧) - 1) - ((k : ℤ⟦X⟧) - 2) * X

noncomputable def R (k L : ℕ) := Y + ∑ s ∈ range L, X ^ 2 * (X ^ k * Q k) ^ s * Y ^ (s + 2)

lemma cR (k L M) (hk : 1 ≤ k) (hM : M < k * L + 2) : coeff M (F k 0) = coeff M (R k L) := by
  have h := gf k hk
  simp only [zsmul_eq_mul] at h
  push_cast at h
  set S := ∑ s ∈ range L, (X ^ k * Q k * Y) ^ s with hS
  have hR : R k L = Y + X ^ 2 * Y ^ 2 * S := by
    rw [R, hS, mul_sum]; congr 1; exact sum_congr rfl fun s _ => by ring
  have hQ : (1 - X) ^ 2 - X ^ k * Q k = 1 - 2 * X + X ^ 2 - ((k : ℤ⟦X⟧) - 1) * X ^ k + ((k : ℤ⟦X⟧) - 2) * X ^ (k + 1) := by
    rw [Q]; ring
  rw [← hQ] at h
  have hu : IsUnit ((1 - X) ^ 2 * ((1 - X) ^ 2 - X ^ k * Q k) : ℤ⟦X⟧) := by
    rw [isUnit_iff_constantCoeff]; simp [Q, show k ≠ 0 by omega]
  rw [← sub_eq_zero, ← map_sub]
  refine X_pow_dvd_iff.mp ?_ M hM
  rw [← hu.dvd_mul_right]
  refine ⟨(Q k * Y) ^ L, ?_⟩
  change F k 0 * _ = _ at h
  rw [hR]
  linear_combination h - ((1 - X) ^ 2 - X ^ k * Q k) * Ym - X ^ 2 * Y * S * ((1 - X) ^ 2 - X ^ k * Q k) * Ym
    - X ^ 2 * S * Ym - X ^ 2 * geom_sum_mul_neg (X ^ k * Q k * Y) L - hQ

lemma cY (M : ℕ) : coeff M Y = M + 1 := by
  rw [Y, show 2 = 1 + 1 from rfl, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]; simp [add_comm]

lemma cI (s r : ℕ) : coeff r (Y ^ (s + 2)) = ((2 * s + 3 + r).choose (2 * s + 3) : ℤ) := by
  rw [Y, ← Units.val_pow_eq_pow_val, invOneSubPow_eq_inv_one_sub_pow, ← pow_mul,
    ← invOneSubPow_eq_inv_one_sub_pow, show 2 * (s + 2) = 2 * s + 3 + 1 by ring,
    invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]

lemma Qp (k s : ℕ) : Q k ^ s = ∑ j ∈ range (s + 1),
    C ((-1 : ℤ) ^ j * s.choose j * (k - 1 : ℤ) ^ (s - j) * (k - 2 : ℤ) ^ j) * X ^ j := by
  rw [show Q k = C (-(k - 2 : ℤ)) * X + C (k - 1 : ℤ) by simp [Q]; ring, add_pow]
  exact sum_congr rfl fun j _ => by
    simp only [mul_pow, ← map_pow, map_mul, map_natCast]; rw [neg_pow]; simp only [map_mul]; ring

lemma Tc (k s M : ℕ) : coeff M (X ^ 2 * (X ^ k * Q k) ^ s * Y ^ (s + 2)) =
    if 2 + k * s ≤ M then ∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * s.choose j * (k - 1 : ℤ) ^ (s - j) *
      (k - 2 : ℤ) ^ j * (((M - 2 - k * s + 2 * s + 3 - j).choose (2 * s + 3) : ℕ) : ℤ) else 0 := by
  rw [show X ^ 2 * (X ^ k * Q k) ^ s * Y ^ (s + 2) = X ^ (2 + k * s) * (Q k ^ s * Y ^ (s + 2)) by
    rw [mul_pow, ← pow_mul, pow_add]; ring, coeff_X_pow_mul']
  split_ifs
  rw [Qp, sum_mul, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', cI]
  split_ifs
  · congr 3; omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : M - 2 - k * s + 2 * s + 3 - j < 2 * s + 3)]; simp
  rfl

theorem bf : BinomialFormula := by
  intro n k hn hk
  rw [show (count k (n + k) : ℤ) = coeff (n + k) (F k 0) by simp [F, count],
    cR k (n + k + 1) (n + k) hk (by nlinarith), R, map_add, cY, map_sum]
  simp_rw [Tc]
  rw [sum_ite, sum_const_zero, add_zero]
  push_cast
  congr 1
  have := Nat.le_mul_of_pos_left n (by omega : 0 < k)
  rw [show (range (n + k + 1)).filter (fun s => 2 + k * s ≤ n + k) = range ((n + k - 2) / k + 1) by
    ext s
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega : 0 < k),
      mul_comm s k]
    have := Nat.le_mul_of_pos_left s (by omega : 0 < k)
    omega]
  exact sum_congr rfl fun s _ => by rw [mul_comm s k]

end OMA.Sol_oeis_a255992

theorem OMA.solution : type_of% @OMA.S_oeis_a255992.main :=
  ⟨OMA.Sol_oeis_a255992.gf, OMA.Sol_oeis_a255992.bf⟩
