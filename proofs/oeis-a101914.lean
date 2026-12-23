import OMAStatements.S_oeis_a101914
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a101914

open Polynomial OMA.S_oeis_a101914

open Finset in
lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul, ← sum_filter_add_sum_filter_not _ fun p : ℕ × ℕ => p.1 ≠ p.2,
    sum_involution (fun p _ => p.swap) (fun p _ => by grind) (fun p hp _ h => by grind)
      (fun p hp => by simp at hp ⊢; omega) fun _ _ => rfl, zero_add]
  split_ifs with h
  · rw [sum_eq_single_of_mem (n / 2, n / 2) (by simp; omega) fun ⟨a, b⟩ hp hne => by simp at hp hne; omega,
      ← sq, ZMod.pow_card]
  · exact sum_eq_zero fun p hp => by simp at hp; omega

lemma coeff_pow4_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 4) = if n % 4 = 0 then PowerSeries.coeff (n / 4) f else 0 := by
  rw [show f ^ 4 = (f ^ 2) ^ 2 by ring, coeff_sq_zmod2, coeff_sq_zmod2, Nat.div_div_eq_div_mul]
  split_ifs <;> first | rfl | omega

open Finset in
lemma A2_eq (A₂ : PowerSeries (ZMod 2))
    (hA₂ : A₂ = PowerSeries.mk (fun n => (a101914 n : ZMod 2))) :
    A₂ + PowerSeries.X * A₂ ^ 5 = 1 := by
  ext (_ | m)
  · simp [hA₂, a101914]
  rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m),
    show A₂ ^ 5 = A₂ ^ 4 * A₂ by ring, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (A₂ ^ 4) * PowerSeries.coeff j A₂)]
  have hsum : ∑ i ∈ range (m + 1),
      PowerSeries.coeff i (A₂ ^ 4) * PowerSeries.coeff (m - i) A₂ =
      ∑ k : Fin (m / 4 + 1), (a101914 k.val : ZMod 2) * (a101914 (m - 4 * k.val) : ZMod 2) := by
    have hrew : ∀ i ∈ range (m + 1),
        PowerSeries.coeff i (A₂ ^ 4) * PowerSeries.coeff (m - i) A₂ =
        if i % 4 = 0 then (a101914 (i / 4) : ZMod 2) * (a101914 (m - i) : ZMod 2) else 0 := by
      intro i _
      rw [coeff_pow4_zmod2]
      split_ifs <;> simp [hA₂]
    rw [sum_congr rfl hrew, ← sum_filter]
    symm
    refine sum_bij (fun (k : Fin (m / 4 + 1)) _ => 4 * k.val) ?_ ?_ ?_ ?_
    · intro k _
      simp only [mem_filter, mem_range]
      have := k.isLt; omega
    · intro k₁ _ k₂ _ h
      ext; omega
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      exact ⟨⟨i / 4, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro k _
      simp only [show 4 * k.val / 4 = k.val by omega]
  rw [hsum, hA₂, PowerSeries.coeff_mk, a101914]
  push_cast
  ring

lemma L2 (p q : (ZMod 2)[X]) (h : (p : PowerSeries (ZMod 2)) * PowerSeries.mk (fun n => (a101914 n : ZMod 2)) = q) : p = 0 := by
  by_contra hp
  have h4 : p^4 * q + X * q^5 = p^5 := by
    rw [← coe_inj]; push_cast; rw [← h]
    linear_combination (p : PowerSeries (ZMod 2))^5 * A2_eq _ rfl
  have hq : q ≠ 0 := by rintro rfl; simp_all [eq_comm]
  have h6 := h4 ▸ natDegree_add_le (p^4*q) (X*q^5)
  have h7 := (eq_sub_of_add_eq' h4).symm ▸ natDegree_sub_le (p^5) (p^4*q)
  have := @natDegree_mul_le _ _ (p^4) q
  have := @natDegree_mul_le _ _ X (q^5)
  have := natDegree_X_mul (pow_ne_zero 5 hq)
  simp only [natDegree_pow, natDegree_X] at *
  omega

theorem prove_disproof : ¬ type_of% @OMA.S_oeis_a101914.main := by
  rintro ⟨P, Q, hP, h⟩
  obtain ⟨b, -, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have hP1 := (IsFractionRing.integerNormalization_eq_zero_iff (A := ℤ)).not.2 hP
  generalize IsLocalization.integerNormalization (nonZeroDivisors ℤ) P = P1 at hb hP1
  have hF : PowerSeries.map (algebraMap ℤ ℚ) (P1 * PowerSeries.mk a101914) = ↑(b • Q) := by
    rw [map_mul, ← polynomial_map_coe, hb]; simp [← h, mul_assoc]; rfl
  obtain ⟨Q1, hQ1⟩ := (lifts_iff_coeff_lifts (f := algebraMap ℤ ℚ) (b • Q)).2 fun n => by rw [← coeff_coe, ← hF]; exact ⟨_, rfl⟩
  have h1 : (P1 : PowerSeries ℤ) * PowerSeries.mk a101914 = Q1 :=
    PowerSeries.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hF, ← polynomial_map_coe]; exact congr_arg _ hQ1.symm)
  obtain ⟨k, R, hk, hR, rfl⟩ : ∃ k R, k ≠ 0 ∧ IsPrimitive R ∧ P1 = C k * R :=
    ⟨_, _, content_eq_zero_iff.not.2 hP1, isPrimitive_primPart _, eq_C_content_mul_primPart _⟩
  rw [coe_mul, coe_C, mul_assoc] at h1
  obtain ⟨S, rfl⟩ : C k ∣ Q1 := (C_dvd_iff_dvd_coeff _ _).2 fun i => ⟨_, by rw [← coeff_coe, ← h1, PowerSeries.coeff_C_mul]⟩
  have h2 : (R : PowerSeries ℤ) * PowerSeries.mk a101914 = S := by
    ext n; simpa [hk, -eq_intCast] using congr_arg (PowerSeries.coeff n) h1
  have h3 := congr_arg (PowerSeries.map (Int.castRingHom (ZMod 2))) h2
  rw [map_mul, ← polynomial_map_coe, ← polynomial_map_coe] at h3
  exact absurd (hR 2 ((C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simpa using congr_arg (coeff · i) (L2 _ _ h3)))) (by decide)

end OMA.P_oeis_a101914

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101914.main) :=
  OMA.P_oeis_a101914.prove_disproof
