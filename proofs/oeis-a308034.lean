import OMAStatements.S_oeis_a308034

namespace OMA.S_oeis_a308034

open Finset hiding mk
open PowerSeries

lemma mem_parts {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ parts n ↔ 1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n := by
  simp only [parts, mem_filter, mem_product, mem_Icc]
  constructor
  · intro h; omega
  · intro h; omega

/-- The number of partitions into 3 parts. -/
def p (n : ℕ) : ℕ := (parts n).card

/-- The partitions of n into 3 parts that all divide n. -/
def dparts (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (parts n).filter fun t => t.1 ∣ n ∧ t.2.1 ∣ n ∧ t.2.2 ∣ n

lemma classify {n x y z : ℕ} (h1 : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hs : x + y + z = n)
    (dy : y ∣ n) (dz : z ∣ n) :
    (3 ∣ n ∧ (x, y, z) = (n / 3, n / 3, n / 3)) ∨ (4 ∣ n ∧ (x, y, z) = (n / 4, n / 4, n / 2)) ∨
      (6 ∣ n ∧ (x, y, z) = (n / 6, n / 3, n / 2)) := by
  obtain ⟨k, hk⟩ := dz
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> omega
    · exact h
  have hk3 : k ≤ 3 := by
    by_contra hc
    have : z * 4 ≤ z * k := Nat.mul_le_mul_left z (by omega)
    omega
  interval_cases k
  · obtain ⟨j, hj⟩ := dy
    have hj3 : 3 ≤ j := by
      by_contra hc
      have : y * j ≤ y * 2 := Nat.mul_le_mul_left y (by omega)
      omega
    have hj4 : j ≤ 4 := by
      by_contra hc
      have : y * 5 ≤ y * j := Nat.mul_le_mul_left y (by omega)
      omega
    interval_cases j
    · right; right
      refine ⟨⟨x, by omega⟩, ?_⟩
      simp only [Prod.mk.injEq]
      omega
    · right; left
      refine ⟨⟨y, by omega⟩, ?_⟩
      simp only [Prod.mk.injEq]
      omega
  · left
    refine ⟨⟨z, by omega⟩, ?_⟩
    simp only [Prod.mk.injEq]
    omega

/-- The three shapes, indexed by 3, 4 and 6. -/
def shape (n k : ℕ) : ℕ × ℕ × ℕ :=
  if k = 3 then (n / 3, n / 3, n / 3) else if k = 4 then (n / 4, n / 4, n / 2)
  else (n / 6, n / 3, n / 2)

lemma dparts_eq (n : ℕ) (hn : 1 ≤ n) :
    dparts n = (({3, 4, 6} : Finset ℕ).filter (· ∣ n)).image (shape n) := by
  ext ⟨x, y, z⟩
  simp only [dparts, mem_filter, mem_parts, mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨h1, hxy, hyz, hs⟩, dx, dy, dz⟩
    rcases classify h1 hxy hyz hs dy dz with ⟨h3, he⟩ | ⟨h4, he⟩ | ⟨h6, he⟩
    · exact ⟨3, ⟨by simp, h3⟩, by simp [shape, he]⟩
    · exact ⟨4, ⟨by simp, h4⟩, by simp [shape, he]⟩
    · exact ⟨6, ⟨by simp, h6⟩, by simp [shape, he]⟩
  · rintro ⟨k, ⟨hk, hkn⟩, he⟩
    rcases hk with rfl | rfl | rfl
    · simp only [shape, if_true, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨m, rfl⟩ := hkn
      refine ⟨by omega, ?_, ?_, ?_⟩ <;>
        exact ⟨3, by omega⟩
    · simp only [shape, show (4 : ℕ) ≠ 3 by norm_num, if_false, if_true, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨m, rfl⟩ := hkn
      refine ⟨by omega, ⟨4, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩⟩
    · simp only [shape, show (6 : ℕ) ≠ 3 by norm_num, show (6 : ℕ) ≠ 4 by norm_num, if_false,
        Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨m, rfl⟩ := hkn
      refine ⟨by omega, ⟨6, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩⟩

lemma dparts_card (n : ℕ) (hn : 1 ≤ n) :
    (dparts n).card = (({3, 4, 6} : Finset ℕ).filter (· ∣ n)).card := by
  rw [dparts_eq n hn]
  apply card_image_of_injOn
  intro k hk l hl hkl
  simp only [coe_filter, Set.mem_ofPred_eq, mem_insert, mem_singleton] at hk hl
  obtain ⟨hk, hkn⟩ := hk
  obtain ⟨hl, hln⟩ := hl
  rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
    simp only [shape] at hkl <;> norm_num at hkl <;> omega

lemma a_add_d (n : ℕ) : a n + (dparts n).card = p n := by
  unfold a dparts p
  rw [add_comm, ← card_filter_add_card_filter_not (s := parts n)
    (fun t => t.1 ∣ n ∧ t.2.1 ∣ n ∧ t.2.2 ∣ n)]
  congr 2
  ext t
  simp only [mem_filter]
  tauto

/-- Indicator of the multiples of r. -/
def d0 (r u : ℕ) : ℚ := if u % r = 0 then 1 else 0

theorem g0 (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6 := by norm_num) : mk (d0 r) * (1 - X ^ r) = 1 := by
  ext u
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk, coeff_one]
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> (unfold d0; split_ifs <;> norm_num <;> omega)

theorem coeff_triple (f g h : ℕ → ℚ) (m : ℕ) :
    coeff m (mk f * mk g * mk h) = ∑ s ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (s + 1),
      f u * g (s - u) * h (m - s) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f * mk g) * coeff j (mk h)) m]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f) * coeff j (mk g)) s, Finset.sum_mul]
  simp only [coeff_mk]

noncomputable def P : PowerSeries ℚ :=
  mk (d0 3) * mk (d0 2) * mk (d0 1)

def indices (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    fun x => x.2 ≤ x.1 ∧ x.2 % 3 = 0 ∧ (x.1 - x.2) % 2 = 0

theorem coeff_P (m : ℕ) : coeff m P = ∑ _x ∈ indices m, (1 : ℚ) := by
  rw [P, coeff_triple, indices, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsub : Finset.range (s + 1) ⊆ Finset.range (m + 1) := by
    intro u hu
    simp only [Finset.mem_range] at hs hu ⊢
    omega
  refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hle : u ≤ s := by simpa using hu
    simp only [hle, true_and, d0, Nat.mod_one, ↓reduceIte, mul_one]
    split_ifs <;> simp_all
  · intro u _ hu
    simp only [Finset.mem_range] at hu
    rw [if_neg (by omega)]

noncomputable def allParts : PowerSeries ℚ := mk fun n => (p n : ℚ)

/-- For x ≤ y ≤ z, the nonnegative differences x-1, y-x and z-y have weights 3, 2 and 1. -/
theorem p_coeff (n : ℕ) : (p n : ℚ) = if 3 ≤ n then coeff (n - 3) P else 0 := by
  unfold p
  split_ifs with hn
  · rw [coeff_P, ← Nat.cast_one, ← Nat.cast_sum]
    congr 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    apply Finset.card_nbij'
      (fun x => (3 * (x.1 - 1) + 2 * (x.2.1 - x.1), 3 * (x.1 - 1)))
      (fun y =>
        let k := 1 + y.2 / 3
        let i := k + (y.1 - y.2) / 2
        (k, i, n - k - i))
    · rintro ⟨k,i,z⟩ h
      simp [mem_parts, indices] at h ⊢
      omega
    · rintro ⟨s,u⟩ h
      simp [mem_parts, indices] at h ⊢
      omega
    · rintro ⟨k,i,z⟩ h
      simp [mem_parts] at h
      simp only [Prod.mk.injEq]
      omega
    · rintro ⟨s,u⟩ h
      simp [indices] at h
      simp only [Prod.mk.injEq]
      omega
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y,z⟩ h
    simp [mem_parts] at h
    omega

theorem allParts_eq : allParts = X ^ 3 * P := by
  ext n
  rw [allParts, coeff_mk, p_coeff, coeff_X_pow_mul']

noncomputable def divisorParts : PowerSeries ℚ := mk fun n => ((dparts n).card : ℚ)

theorem coeff_pos_multiples (r n : ℕ) (hr : 0 < r) :
    coeff n (X ^ r * mk (d0 r)) = if 0 < n ∧ r ∣ n then 1 else 0 := by
  rw [coeff_X_pow_mul']
  by_cases hn : r ≤ n
  · have hpos : 0 < n := hr.trans_le hn
    have hd : r ∣ n - r ↔ r ∣ n := by
      constructor
      · intro h
        simpa [Nat.sub_add_cancel hn] using dvd_add h (dvd_refl r)
      · intro h
        exact Nat.dvd_sub h (dvd_refl r)
    simp [hn, hpos, d0, ← Nat.dvd_iff_mod_eq_zero, hd]
  · have hd : ¬ r ∣ n ∨ ¬ 0 < n := by
      by_cases h : 0 < n
      · exact Or.inl fun hdiv => hn (Nat.le_of_dvd h hdiv)
      · exact Or.inr h
    simp [hn]
    tauto

theorem divisorParts_eq :
    divisorParts = X ^ 3 * mk (d0 3) + X ^ 4 * mk (d0 4) + X ^ 6 * mk (d0 6) := by
  ext n
  simp only [divisorParts, coeff_mk, map_add,
    coeff_pos_multiples 3 n (by decide), coeff_pos_multiples 4 n (by decide),
    coeff_pos_multiples 6 n (by decide)]
  cases n with
  | zero => decide +kernel
  | succ n =>
    rw [dparts_card _ (by omega)]
    split_ifs <;> simp_all [Finset.filter_insert, Finset.filter_singleton] <;> norm_num

theorem partition_difference : gf = allParts - divisorParts := by
  ext n
  simp only [gf, allParts, divisorParts, coeff_mk, map_sub]
  have h : (a n : ℚ) + ((dparts n).card : ℚ) = (p n : ℚ) := by exact_mod_cast a_add_d n
  linarith

noncomputable def D : PowerSeries ℚ :=
  (1 - X) ^ 3 * (1 + X) * (1 - X + X ^ 2) * (1 + X ^ 2) * (1 + X + X ^ 2)

noncomputable def N : PowerSeries ℚ :=
  X ^ 5 * (2 - 3 * X + 6 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 3 * X ^ 5)

theorem key : gf * D = N := by
  rw [partition_difference, allParts_eq, divisorParts_eq]
  have h1 : mk (d0 1) * (1 - X) = 1 := by simpa only [pow_one] using g0 1
  calc
    (X ^ 3 * P - (X ^ 3 * mk (d0 3) + X ^ 4 * mk (d0 4) + X ^ 6 * mk (d0 6))) * D =
      X ^ 3 * ((mk (d0 3) * (1 - X ^ 3)) * (mk (d0 2) * (1 - X ^ 2)) *
        (mk (d0 1) * (1 - X))) * ((1 + X ^ 2) * (1 - X + X ^ 2)) -
      X ^ 3 * (mk (d0 3) * (1 - X ^ 3)) * ((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) * (1 + X ^ 2)) -
      X ^ 4 * (mk (d0 4) * (1 - X ^ 4)) * ((1 - X) ^ 2 * (1 - X + X ^ 2) * (1 + X + X ^ 2)) -
      X ^ 6 * (mk (d0 6) * (1 - X ^ 6)) * ((1 - X) ^ 2 * (1 + X ^ 2)) := by unfold P D; ring
    _ = N := by rw [g0 2, g0 3, g0 4, g0 6, h1]; unfold N; ring

theorem recurrence (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4) +
      a (n - 6) - 2 * a (n - 7) + 2 * a (n - 8) - 2 * a (n - 9) + a (n - 10) := by
  have hD : gf * D = gf - C 2 * (gf * X ^ 1) + C 2 * (gf * X ^ 2) - C 2 * (gf * X ^ 3) +
      gf * X ^ 4 - gf * X ^ 6 + C 2 * (gf * X ^ 7) - C 2 * (gf * X ^ 8) + C 2 * (gf * X ^ 9) -
      gf * X ^ 10 := by unfold D; simp only [map_ofNat]; ring
  have hN : N = C 2 * X ^ 5 - C 3 * X ^ 6 + C 6 * X ^ 7 - C 6 * X ^ 8 + C 6 * X ^ 9 -
      C 3 * X ^ 10 := by unfold N; simp only [map_ofNat]; ring
  have h := congrArg (coeff n) (hD.symm.trans (key.trans hN))
  simp only [map_sub, map_add, coeff_mul_X_pow', gf, coeff_mk, coeff_C_mul, coeff_C] at h
  simp (disch := omega) only [if_pos, if_neg] at h
  apply Rat.intCast_injective
  push_cast
  linear_combination h

/-- Controls from the entry, a(1..12) = 0, 0, 0, 0, 2, 1, 4, 4, 6, 8, 10, 9, by kernel computation
from the definition. -/
example : a 1 = 0 ∧ a 5 = 2 ∧ a 6 = 1 ∧ a 7 = 4 ∧ a 10 = 8 ∧ a 11 = 10 ∧ a 12 = 9 := by
  unfold a parts
  decide +kernel

end OMA.S_oeis_a308034

open OMA.S_oeis_a308034 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a308034.main := by
  refine ⟨?_, recurrence⟩
  change gf = N * D⁻¹
  have hD : constantCoeff D ≠ 0 := by simp [D]
  calc
    gf = (gf * D) * D⁻¹ := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ hD, mul_one]
    _ = N * D⁻¹ := by rw [key]
