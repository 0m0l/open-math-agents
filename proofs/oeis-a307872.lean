import OMAStatements.S_oeis_a307872
import Mathlib

namespace OMA.S_oeis_a307872

open PowerSeries

/-- Indicator of the multiples of r. -/
def d0 (r u : ℕ) : ℤ := if u % r = 0 then 1 else 0

/-- u / r on the multiples of r, 0 elsewhere. -/
def d1 (r u : ℕ) : ℤ := if u % r = 0 then ((u / r : ℕ) : ℤ) else 0

theorem g0 (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 3 := by norm_num) : mk (d0 r) * (1 - X ^ r) = 1 := by
  ext u
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk, coeff_one]
  rcases hr with rfl | rfl | rfl <;> (unfold d0; split_ifs <;> omega)

theorem g1 (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 3 := by norm_num) : mk (d1 r) * (1 - X ^ r) ^ 2 = X ^ r := by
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

noncomputable def P : PowerSeries ℤ :=
  mk (fun u => d0 3 u + d1 3 u) * mk (d0 2) * mk (d0 1)

def indices (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    fun x => x.2 ≤ x.1 ∧ x.2 % 3 = 0 ∧ (x.1 - x.2) % 2 = 0

theorem coeff_P (m : ℕ) : coeff m P = ∑ x ∈ indices m, (1 + (x.2 / 3 : ℕ) : ℤ) := by
  rw [P, coeff_triple, indices, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsub : Finset.range (s + 1) ⊆ Finset.range (m + 1) := by
    intro u hu
    simp only [Finset.mem_range] at hs hu ⊢
    omega
  refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hle : u ≤ s := by simpa using hu
    simp only [hle, true_and, d0, d1, Nat.mod_one, ↓reduceIte, mul_one]
    split_ifs <;> simp_all
  · intro u _ hu
    simp only [Finset.mem_range] at hu
    rw [if_neg (by omega)]

noncomputable def aZ (n : ℕ) : ℤ := a n

/-- The parameters k-1, i-k and n-k-2i contribute respectively 3, 2 and 1 units
to the perimeter beyond its minimum of three. -/
theorem a_coeff (n : ℕ) : aZ n = if 3 ≤ n then coeff (n - 3) P else 0 := by
  unfold aZ a
  rw [Nat.cast_sum]
  split_ifs with hn
  · simp only [Nat.cast_sum]
    have hsum :
        (∑ x ∈ (Finset.Icc 1 (n / 3)).sigma (fun k => Finset.Icc k ((n - k) / 2)),
          (x.1 : ℤ)) =
        ∑ k ∈ Finset.Icc 1 (n / 3), ∑ _i ∈ Finset.Icc k ((n - k) / 2), (k : ℤ) := by
      rw [Finset.sum_sigma']
    rw [← hsum, coeff_P]
    apply Finset.sum_nbij'
      (fun x : Σ _ : ℕ, ℕ => (3 * (x.1 - 1) + 2 * (x.2 - x.1), 3 * (x.1 - 1)))
      (fun y => ⟨1 + y.2 / 3, 1 + y.2 / 3 + (y.1 - y.2) / 2⟩)
    · rintro ⟨k,i⟩ h
      simp [indices, Finset.mem_sigma, Finset.mem_Icc] at h ⊢
      omega
    · rintro ⟨s,u⟩ h
      simp [indices, Finset.mem_sigma, Finset.mem_Icc] at h ⊢
      omega
    · rintro ⟨k,i⟩ h
      simp [Finset.mem_sigma, Finset.mem_Icc] at h
      congr <;> dsimp <;> omega
    · rintro ⟨s,u⟩ h
      simp [indices] at h
      ext <;> simp <;> omega
    · rintro ⟨k,i⟩ h
      simp [Finset.mem_sigma, Finset.mem_Icc] at h
      dsimp
      omega
  · apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_Icc] at hk
    omega

theorem hA : mk aZ = X ^ 3 * P := by
  ext n
  rw [coeff_mk, a_coeff, coeff_X_pow_mul']

theorem hP : P * ((1 - X ^ 3) ^ 2 * (1 - X ^ 2) * (1 - X)) = 1 := by
  have hw : mk (fun u => d0 3 u + d1 3 u) * (1 - X ^ 3) ^ 2 = 1 := by
    have h : mk (fun u => d0 3 u + d1 3 u) = mk (d0 3) + mk (d1 3) := by
      ext n
      simp
    rw [h]
    calc
      (mk (d0 3) + mk (d1 3)) * (1 - X ^ 3) ^ 2 =
        (mk (d0 3) * (1 - X ^ 3)) * (1 - X ^ 3) + mk (d1 3) * (1 - X ^ 3) ^ 2 := by ring
      _ = 1 := by rw [g0 3, g1 3]; ring
  calc
    P * ((1 - X ^ 3) ^ 2 * (1 - X ^ 2) * (1 - X)) =
      (mk (fun u => d0 3 u + d1 3 u) * (1 - X ^ 3) ^ 2) *
      (mk (d0 2) * (1 - X ^ 2)) * (mk (d0 1) * (1 - X)) := by unfold P; ring
    _ = 1 := by
      have h1 : mk (d0 1) * (1 - X) = 1 := by simpa only [pow_one] using g0 1
      rw [hw, g0 2, h1, mul_one, mul_one]

theorem recurrence (n : ℕ) (hn : 9 < n) :
    aZ n = aZ (n - 1) + aZ (n - 2) + aZ (n - 3) - 2 * aZ (n - 4) - 2 * aZ (n - 5) +
      aZ (n - 6) + aZ (n - 7) + aZ (n - 8) - aZ (n - 9) := by
  let A := mk aZ
  have hD : A * ((1 - X ^ 3) ^ 2 * (1 - X ^ 2) * (1 - X)) =
      A - A * X ^ 1 - A * X ^ 2 - A * X ^ 3 + C 2 * (A * X ^ 4) +
        C 2 * (A * X ^ 5) - A * X ^ 6 - A * X ^ 7 - A * X ^ 8 + A * X ^ 9 := by
    rw [map_ofNat C 2]
    ring
  have hgf : A * ((1 - X ^ 3) ^ 2 * (1 - X ^ 2) * (1 - X)) = X ^ 3 := by
    dsimp [A]
    rw [hA, mul_assoc, hP, mul_one]
  have h := congrArg (coeff n) (hD.symm.trans hgf)
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, coeff_X_pow] at h
  simp (disch := omega) only [if_pos, if_neg] at h
  linear_combination h

end OMA.S_oeis_a307872

theorem OMA.solution : type_of% @OMA.S_oeis_a307872.main :=
  OMA.S_oeis_a307872.recurrence
