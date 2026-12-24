import OMAStatements.S_mo_187072
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_187072

theorem sq_add_sq_mod_four (u v : ℤ) : (u ^ 2 + v ^ 2) % 4 ≠ 3 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' u <;> obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' v <;>
    ring_nf <;> omega

theorem im_diff (m : ℕ) : (Complex.I ^ m - (-Complex.I) ^ m).im =
    if m % 4 = 1 then 2 else if m % 4 = 3 then -2 else 0 := by
  have hm : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h4' : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, h4]; norm_num
  rw [hm, pow_add, pow_add, pow_mul, pow_mul, h4, h4', one_pow, one_mul, one_mul]
  have hr : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have e : (4 * (m / 4) + m % 4) % 4 = m % 4 := by omega
  rw [e]
  interval_cases (m % 4) <;> simp [pow_succ] <;> norm_num

theorem exp1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ)) =
    Complex.I := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
    (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

theorem exp3 : Complex.exp (2 * Real.pi * Complex.I * ((3 : ℕ) : ℂ) / ((4 : ℕ) : ℂ)) =
    -Complex.I := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((3 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
    (Real.pi : ℂ) / 2 * Complex.I + Real.pi * Complex.I by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]
  ring

theorem lower (L : ℕ) :
    2 * (L : ℝ) ^ 2 ≤ (twist 1 4 (16 * L ^ 2) - twist 3 4 (16 * L ^ 2)).im := by
  unfold twist
  rw [exp1, exp3, ← Finset.sum_sub_distrib, Complex.im_sum]
  set S : Finset (ℤ × ℤ) := ((Finset.range L) ×ˢ (Finset.range L)).image
    (fun st => (2 * (st.1 : ℤ) + 1, 2 * (st.2 : ℤ))) with hS
  have hinj : Function.Injective (fun st : ℕ × ℕ => (2 * (st.1 : ℤ) + 1, 2 * (st.2 : ℤ))) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega
  have hcard : S.card = L * L := by
    rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range]
  have hsub : S ⊆ disk (16 * L ^ 2) := by
    intro p hp
    rw [hS, Finset.mem_image] at hp
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := hp
    simp only [Finset.mem_product, Finset.mem_range] at hst
    simp only [disk, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hs : (s : ℤ) < L := by exact_mod_cast hst.1
    have ht : (t : ℤ) < L := by exact_mod_cast hst.2
    have h0 : (0 : ℤ) ≤ s := by positivity
    have h0' : (0 : ℤ) ≤ t := by positivity
    push_cast
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, by positivity, by nlinarith⟩
  have hval : ∀ p ∈ S, (Complex.I ^ (p.1 ^ 2 + p.2 ^ 2).toNat -
      (-Complex.I) ^ (p.1 ^ 2 + p.2 ^ 2).toNat).im = 2 := by
    intro p hp
    rw [hS, Finset.mem_image] at hp
    obtain ⟨⟨s, t⟩, _, rfl⟩ := hp
    rw [im_diff]
    have : ((2 * (s : ℤ) + 1) ^ 2 + (2 * (t : ℤ)) ^ 2).toNat % 4 = 1 := by
      have e : (2 * (s : ℤ) + 1) ^ 2 + (2 * (t : ℤ)) ^ 2 = 4 * ((s : ℤ) ^ 2 + s + t ^ 2) + 1 := by
        ring
      rw [e]
      have : (0 : ℤ) ≤ (s : ℤ) ^ 2 + s + t ^ 2 := by positivity
      omega
    simp [this]
  have hnn : ∀ p ∈ disk (16 * L ^ 2), p ∉ S → 0 ≤ (Complex.I ^ (p.1 ^ 2 + p.2 ^ 2).toNat -
      (-Complex.I) ^ (p.1 ^ 2 + p.2 ^ 2).toNat).im := by
    intro p _ _
    rw [im_diff]
    have h3 := sq_add_sq_mod_four p.1 p.2
    have : (p.1 ^ 2 + p.2 ^ 2).toNat % 4 ≠ 3 := by
      have : (0 : ℤ) ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
      omega
    split_ifs <;> simp_all
  calc 2 * (L : ℝ) ^ 2 = ∑ p ∈ S, (Complex.I ^ (p.1 ^ 2 + p.2 ^ 2).toNat -
      (-Complex.I) ^ (p.1 ^ 2 + p.2 ^ 2).toNat).im := by
        rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard]
        push_cast; ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn

end OMA.S_mo_187072

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187072.main) := by
  rintro ⟨c, hc⟩
  obtain ⟨N1, hN1⟩ := hc 1 4 (by norm_num) (by norm_num) (by norm_num) (1 / 100) (by norm_num)
  obtain ⟨N3, hN3⟩ := hc 3 4 (by norm_num) (by norm_num) (by norm_num) (1 / 100) (by norm_num)
  set L := N1 + N3 + 1 with hL
  have hx1 : 16 * L ^ 2 ≥ N1 := by nlinarith
  have hx3 : 16 * L ^ 2 ≥ N3 := by nlinarith
  have b1 := hN1 _ hx1
  have b3 := hN3 _ hx3
  have hlow := OMA.S_mo_187072.lower L
  set t1 := OMA.S_mo_187072.twist 1 4 (16 * L ^ 2)
  set t3 := OMA.S_mo_187072.twist 3 4 (16 * L ^ 2)
  push_cast at b1 b3
  set w := c 4 * (16 * (L : ℂ) ^ 2) / 4
  have hn : ‖t1 - t3‖ ≤ ‖t1 - w‖ + ‖t3 - w‖ := by
    rw [show t1 - t3 = (t1 - w) - (t3 - w) by ring]
    exact norm_sub_le _ _
  have him : (t1 - t3).im ≤ ‖t1 - t3‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hLpos : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  nlinarith
