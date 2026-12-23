import OMAStatements.S_oeis_a336973

namespace OMA.S_oeis_a336973

open PowerSeries


noncomputable def a (n : ℕ) : ℤ := a336973 n

/-- Indicator of the multiples of r. -/
def d0 (r u : ℕ) : ℤ := if u % r = 0 then 1 else 0

/-- u / r on the multiples of r, 0 elsewhere. -/
def d1 (r u : ℕ) : ℤ := if u % r = 0 then ((u / r : ℕ) : ℤ) else 0

theorem g0 (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4 := by norm_num) : mk (d0 r) * (1 - X ^ r) = 1 := by
  ext u
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk, coeff_one]
  rcases hr with rfl | rfl | rfl <;> (unfold d0; split_ifs <;> omega)

theorem g1 (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4 := by norm_num) : mk (d1 r) * (1 - X ^ r) ^ 2 = X ^ r := by
  have h2 : (C (2 : ℤ) : PowerSeries ℤ) = 2 := map_ofNat C 2
  have e : mk (d1 r) * (1 - X ^ r) ^ 2 =
      mk (d1 r) - C 2 * (mk (d1 r) * X ^ r) + mk (d1 r) * X ^ (2 * r) := by
    rw [h2]; ring
  rw [e]
  ext u
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases hr with rfl | rfl | rfl <;> (unfold d1; split_ifs <;> omega)

theorem coeff_triple (f g h : ℕ → ℤ) (m : ℕ) :
    coeff m (mk f * mk g * mk h) = ∑ s ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (s + 1),
      f u * g (s - u) * h (m - s) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f * mk g) * coeff j (mk h)) m]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f) * coeff j (mk g)) s, Finset.sum_mul]
  simp only [coeff_mk]

/-- The weight over the triples (a, b, p), with x^(3a + 4b + 2p). -/
noncomputable def P : PowerSeries ℤ :=
  C 2 * (mk (d0 3) * mk (d0 4) * mk (d0 2)) +
    C 2 * (mk (d1 3) * mk (d0 4) * mk (d0 2)) +
    C 3 * (mk (d0 3) * mk (d1 4) * mk (d0 2)) +
    (mk (d0 3) * mk (d0 4) * mk (d1 2))

/-- The triples, as pairs (s, u) = (3a + 4b, 3a) with 3a + 4b + 2p = m. -/
def prodSet (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    (fun y => y.2 ≤ y.1 ∧ y.2 % 3 = 0 ∧ (y.1 - y.2) % 4 = 0 ∧ (m - y.1) % 2 = 0)

theorem coeff_P (m : ℕ) : coeff m P = ∑ y ∈ prodSet m, (2 + 2 * ((y.2 / 3 : ℕ) : ℤ) + 3 * (((y.1 - y.2) / 4 : ℕ) : ℤ) + (((m - y.1) / 2 : ℕ) : ℤ)) := by
  have hT : coeff m P = ∑ s ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (s + 1),
      (if u % 3 = 0 ∧ (s - u) % 4 = 0 ∧ (m - s) % 2 = 0 then (2 + 2 * ((u / 3 : ℕ) : ℤ) + 3 * (((s - u) / 4 : ℕ) : ℤ) + (((m - s) / 2 : ℕ) : ℤ)) else 0) := by
    unfold P
    simp only [map_add, coeff_C_mul, coeff_triple, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun u _ => ?_))
    unfold d0 d1
    split_ifs <;> simp_all
  rw [hT, prodSet, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  dsimp only
  simp only [Finset.mem_range] at hs
  have hsub : Finset.range (s + 1) ⊆ Finset.range (m + 1) := by
    intro u hu
    simp only [Finset.mem_range] at hu ⊢
    omega
  refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
  · refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_range] at hu
    simp only [show u ≤ s by omega, true_and]
  · intro u _ hu
    simp only [Finset.mem_range] at hu
    rw [if_neg (by omega)]

/-- For sides `k ≤ i ≤ z`, put `p = i - k`, `b = z - i`, and `a = k - b - 1`.
Then the perimeter is `3 + 3a + 4b + 2p` and the weight `k + z` is `2 + 2a + 3b + p`. -/
theorem tri_prod (n : ℕ) (hn : 3 ≤ n) :
    a n = ∑ y ∈ prodSet (n - 3),
      (2 + 2 * ((y.2 / 3 : ℕ) : ℤ) + 3 * (((y.1 - y.2) / 4 : ℕ) : ℤ) +
        (((n - 3 - y.1) / 2 : ℕ) : ℤ)) := by
  unfold a a336973
  rw [Nat.cast_sum]
  apply Finset.sum_nbij'
    (fun x => (n - 3 - 2 * (x.2.1 - x.1), 3 * (x.1 + x.2.1 - x.2.2 - 1)))
    (fun y =>
      let k := 1 + y.2 / 3 + (y.1 - y.2) / 4
      let i := k + (n - 3 - y.1) / 2
      (k, i, n - i - k))
  · rintro ⟨k, i, z⟩ h
    simp [triangles, isTriangle, prodSet] at h ⊢
    omega
  · rintro ⟨s, u⟩ h
    simp [triangles, isTriangle, prodSet] at h ⊢
    omega
  · rintro ⟨k, i, z⟩ h
    simp [triangles, isTriangle] at h ⊢
    omega
  · rintro ⟨s, u⟩ h
    simp [prodSet] at h ⊢
    omega
  · rintro ⟨k, i, z⟩ h
    simp [triangles, isTriangle] at h ⊢
    omega

theorem a_coeff (n : ℕ) : a n = if 3 ≤ n then coeff (n - 3) P else 0 := by
  split_ifs with h
  · rw [tri_prod n h, coeff_P]
  · unfold a a336973
    rw [Nat.cast_sum]
    apply Finset.sum_eq_zero
    rintro ⟨k, i, z⟩ ht
    simp [triangles, isTriangle] at ht
    omega

theorem hA : mk a = X ^ 3 * P := by
  ext n
  rw [coeff_mk, a_coeff, coeff_X_pow_mul']

theorem hP : P * ((1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 2 * (1 - X ^ 2) ^ 2) =
    2 * ((1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 2)) +
      2 * (X ^ 3 * ((1 - X ^ 4) * (1 - X ^ 2))) +
      3 * (X ^ 4 * ((1 - X ^ 3) * (1 - X ^ 2))) +
      X ^ 2 * ((1 - X ^ 3) * (1 - X ^ 4)) := by
  have h2 : (C (2 : ℤ) : PowerSeries ℤ) = 2 := map_ofNat C 2
  have h3 : (C (3 : ℤ) : PowerSeries ℤ) = 3 := map_ofNat C 3
  have e : P * ((1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 2 * (1 - X ^ 2) ^ 2) =
      2 * ((mk (d0 3) * (1 - X ^ 3)) * (mk (d0 4) * (1 - X ^ 4)) * (mk (d0 2) * (1 - X ^ 2)) *
        ((1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 2))) +
      2 * ((mk (d1 3) * (1 - X ^ 3) ^ 2) * (mk (d0 4) * (1 - X ^ 4)) * (mk (d0 2) * (1 - X ^ 2)) *
        ((1 - X ^ 4) * (1 - X ^ 2))) +
      3 * ((mk (d0 3) * (1 - X ^ 3)) * (mk (d1 4) * (1 - X ^ 4) ^ 2) * (mk (d0 2) * (1 - X ^ 2)) *
        ((1 - X ^ 3) * (1 - X ^ 2))) +
      ((mk (d0 3) * (1 - X ^ 3)) * (mk (d0 4) * (1 - X ^ 4)) * (mk (d1 2) * (1 - X ^ 2) ^ 2) *
        ((1 - X ^ 3) * (1 - X ^ 4))) := by
    unfold P; rw [h2, h3]; ring
  rw [e, g0 3 , g0 4 , g0 2 , g1 3 , g1 4 , g1 2 ]
  ring

/-- Barker's g.f. with the denominator cleared. -/
theorem gf : mk a * ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2) =
    X ^ 3 * (2 + 2 * X + 3 * X ^ 2 + 3 * X ^ 3 + 5 * X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6) := by
  have hE : ((1 - X) ^ 2 * (1 + X) : PowerSeries ℤ) ≠ 0 := by
    intro h
    have := congrArg (fun p : PowerSeries ℤ => constantCoeff p) h
    simp at this
  apply mul_right_cancel₀ hE
  rw [hA]
  calc X ^ 3 * P * ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2) *
        ((1 - X) ^ 2 * (1 + X)) =
      X ^ 3 * (P * ((1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 2 * (1 - X ^ 2) ^ 2)) := by ring
    _ = X ^ 3 * (2 + 2 * X + 3 * X ^ 2 + 3 * X ^ 3 + 5 * X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6) * ((1 - X) ^ 2 * (1 + X)) := by
      rw [hP]; ring

/-- Barker's recurrence, the coefficient of x^n of the g.f. identity for n > 15. -/
theorem recurrence (n : ℕ) (hn : 15 < n) :
    a n = -a (n - 1) + 2 * a (n - 3) + 4 * a (n - 4) + 2 * a (n - 5) -
      a (n - 6) - 5 * a (n - 7) - 5 * a (n - 8) - a (n - 9) + 2 * a (n - 10) + 4 * a (n - 11) +
      2 * a (n - 12) - a (n - 14) - a (n - 15) := by
  set A : PowerSeries ℤ := mk a with hAdef
  have h2 : (C (2 : ℤ) : PowerSeries ℤ) = 2 := map_ofNat C 2
  have h4 : (C (4 : ℤ) : PowerSeries ℤ) = 4 := map_ofNat C 4
  have h5 : (C (5 : ℤ) : PowerSeries ℤ) = 5 := map_ofNat C 5
  have h3 : (C (3 : ℤ) : PowerSeries ℤ) = 3 := map_ofNat C 3
  have hD : A * ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2) =
      A + A * X ^ 1 - C 2 * (A * X ^ 3) - C 4 * (A * X ^ 4) - C 2 * (A * X ^ 5) + A * X ^ 6 +
        C 5 * (A * X ^ 7) + C 5 * (A * X ^ 8) + A * X ^ 9 - C 2 * (A * X ^ 10) -
        C 4 * (A * X ^ 11) - C 2 * (A * X ^ 12) + A * X ^ 14 + A * X ^ 15 := by
    rw [h2, h4, h5]; ring
  have hN : (X ^ 3 * (2 + 2 * X + 3 * X ^ 2 + 3 * X ^ 3 + 5 * X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6) : PowerSeries ℤ) = X ^ 3 * C 2 + X ^ 4 * C 2 + X ^ 5 * C 3 + X ^ 6 * C 3 + X ^ 7 * C 5 + X ^ 8 * C 4 + X ^ 9 * C 4 := by
    rw [h2, h3, h4, h5]; ring
  have h := congrArg (coeff n) ((hD.symm.trans gf).trans hN)
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', hAdef, coeff_mk,
    coeff_X_pow] at h
  simp (disch := omega) only [if_pos, if_neg] at h
  linear_combination h

end OMA.S_oeis_a336973

theorem OMA.solution : type_of% @OMA.S_oeis_a336973.main :=
  OMA.S_oeis_a336973.recurrence
