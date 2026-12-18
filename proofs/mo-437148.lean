import OMAStatements.S_mo_437148
import Mathlib

-- Problem: mo-437148
-- Upstream: https://mathoverflow.net/questions/437148
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open UpperHalfPlane ModularForm MatrixGroups EisensteinSeries ArithmeticFunction
open OMA.S_mo_437148
namespace OMA.Aux_mo_437148
noncomputable section

abbrev D : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
abbrev F : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E4.pow 3)
abbrev G : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E6.pow 2)
abbrev c : ℂ := 65520 / 691

lemma b12 : bernoulli 12 = -691 / 2730 := by
  have b4 : bernoulli 4 = -1 / 30 := by decide +kernel
  have b6 : bernoulli 6 = 1 / 42 := by decide +kernel
  have b8 : bernoulli 8 = -1 / 30 := by
    have h := sum_bernoulli 9
    norm_num [show Nat.choose 9 2 = 36 by decide, show Nat.choose 9 4 = 126 by decide, show Nat.choose 9 6 = 84 by decide, Finset.sum_range_succ, show bernoulli 3 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide), b4, show bernoulli 5 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide), b6, show bernoulli 7 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide)] at h
    linarith
  have b10 : bernoulli 10 = 5 / 66 := by
    have h := sum_bernoulli 11
    norm_num [show Nat.choose 11 2 = 55 by decide, show Nat.choose 11 4 = 330 by decide, show Nat.choose 11 6 = 462 by decide, show Nat.choose 11 8 = 165 by decide, Finset.sum_range_succ, show bernoulli 3 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide), b4, show bernoulli 5 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide), b6, show bernoulli 7 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide), b8, show bernoulli 9 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide)] at h
    linarith
  have b12 : bernoulli 12 = -691 / 2730 := by
    have h := sum_bernoulli 13
    norm_num [show Nat.choose 13 2 = 78 by decide, show Nat.choose 13 4 = 715 by decide, show Nat.choose 13 6 = 1716 by decide, show Nat.choose 13 8 = 1287 by decide, show Nat.choose 13 10 = 286 by decide, Finset.sum_range_succ, show bernoulli 3 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide), b4, show bernoulli 5 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide), b6, show bernoulli 7 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide), b8, show bernoulli 9 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide), b10, show bernoulli 11 = 0 from bernoulli_eq_zero_of_odd (by decide) (by decide)] at h
    linarith
  exact b12

lemma e12 (m : ℕ) : (qExpansion 1 E12).coeff m =
    if m = 0 then 1 else c * (sigma 11 m : ℂ) := by
  norm_num [E12, E_qExpansion_coeff _ ⟨6, rfl⟩, b12, c]

lemma e4 (m : ℕ) : (qExpansion 1 E4).coeff m =
    if m = 0 then 1 else 240 * (sigma 3 m : ℂ) := by
  norm_num [E4, E_qExpansion_coeff _ ⟨2, rfl⟩, show bernoulli 4 = -1 / 30 by decide +kernel]

lemma e6 (m : ℕ) : (qExpansion 1 E6).coeff m =
    if m = 0 then 1 else -504 * (sigma 5 m : ℂ) := by
  norm_num [E6, E_qExpansion_coeff _ ⟨3, rfl⟩, show bernoulli 6 = 1 / 42 by decide +kernel]

lemma d0 : (qExpansion 1 D).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

lemma d1 : (qExpansion 1 D).coeff 1 = 1 := discriminant_qExpansion_coeff_one

lemma sub (f g : ModularForm 𝒮ℒ 12) (a : ℂ) (m : ℕ) :
    (qExpansion 1 (f - a • g : ModularForm 𝒮ℒ 12)).coeff m =
      (qExpansion 1 f).coeff m - a * (qExpansion 1 g).coeff m := by
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    map_sub, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, smul_eq_mul]

lemma basis (f : ModularForm 𝒮ℒ 12) (z : ℍ) :
    f z = (qExpansion 1 f).coeff 0 * E12 z +
      ((qExpansion 1 f).coeff 1 - c * (qExpansion 1 f).coeff 0) * D z := by
  let g := f - (qExpansion 1 f).coeff 0 • E12
  have hg : (qExpansion 1 g).coeff 0 = 0 := by unfold g; rw [sub, e12]; simp
  obtain ⟨a, ha⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (g.toCuspForm hg)
  have he : a • D = g := by
    ext w
    exact DFunLike.congr_fun ha w
  have h := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL a D
  change qExpansion 1 (a • D : ModularForm 𝒮ℒ 12) = _ at h
  rw [he] at h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [g, sub, PowerSeries.coeff_smul, smul_eq_mul, d1, mul_one] at h1
  have hz := DFunLike.congr_fun he z
  change a * D z = f z - (qExpansion 1 f).coeff 0 * E12 z at hz
  simp [e12, -PowerSeries.coeff_zero_eq_constantCoeff] at h1
  rw [← h1] at hz
  linear_combination -hz

lemma fexp : qExpansion 1 F = qExpansion 1 E4 ^ 3 :=
  ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E4 3

lemma gexp : qExpansion 1 G = qExpansion 1 E6 ^ 2 :=
  ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E6 2

lemma dexp : qExpansion 1 E4 ^ 3 - qExpansion 1 E6 ^ 2 =
    1728 * qExpansion 1 D := by
  have he : F - G = (1728 : ℂ) • D := by
    ext z
    change E4 z ^ 3 - E6 z ^ 2 = 1728 * ModularForm.discriminant z
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    change E4 z ^ 3 - E6 z ^ 2 = 1728 * ((E4 z ^ 3 - E6 z ^ 2) / 1728)
    ring
  rw [← fexp, ← gexp, ← ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL]
  change qExpansion 1 (F - G : ModularForm 𝒮ℒ 12) = _
  rw [he, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  exact (Nat.cast_smul_eq_nsmul ℂ 1728 _).trans (nsmul_eq_mul _ _)

lemma ff : (qExpansion 1 F).coeff 0 = 1 ∧ (qExpansion 1 F).coeff 1 = 720 := by
  rw [fexp]
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    -PowerSeries.coeff_zero_eq_constantCoeff, e4]

lemma diff (m : ℕ) : (12 : ℤ) ∣ (sigma 5 m : ℤ) - (sigma 3 m : ℤ) := by
  rw [sigma_apply, sigma_apply, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro d _
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
  push_cast
  exact (show ∀ x : ZMod 12, x ^ 5 - x ^ 3 = 0 by decide) d

abbrev liftZ := PowerSeries.map (Int.castRingHom ℂ)
def A (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun m => sigma k m
def B : PowerSeries ℤ := PowerSeries.mk fun m => (↑(sigma 5 m) - ↑(sigma 3 m) : ℤ) / 12

lemma ab : A 5 = A 3 + 12 * B := by
  ext m
  rw [map_add, ← map_ofNat (PowerSeries.C (R := ℤ)) 12, PowerSeries.coeff_C_mul]
  simp only [A, B, PowerSeries.coeff_mk, Int.mul_ediv_cancel' (diff m)]
  omega

lemma a4 : qExpansion 1 E4 = liftZ (1 + 240 * A 3) := by
  ext m
  rw [e4, PowerSeries.coeff_map, map_add, ← map_ofNat (PowerSeries.C (R := ℤ)) 240, PowerSeries.coeff_C_mul]
  by_cases h : m = 0 <;> simp [h, A, PowerSeries.coeff_one]

lemma a6 : qExpansion 1 E6 = liftZ (1 - 504 * A 5) := by
  ext m
  rw [e6, PowerSeries.coeff_map, map_sub, ← map_ofNat (PowerSeries.C (R := ℤ)) 504, PowerSeries.coeff_C_mul]
  by_cases h : m = 0 <;> simp [h, A, PowerSeries.coeff_one]

def T : PowerSeries ℤ := A 3 + 7 * B + 100 * A 3 ^ 2 + 8000 * A 3 ^ 3 - 147 * A 5 ^ 2

lemma dt : qExpansion 1 D = liftZ T := by
  apply mul_left_cancel₀ (show (1728 : PowerSeries ℂ) ≠ 0 by intro h; rw [← map_ofNat (PowerSeries.C (R := ℂ)) 1728] at h; have := congrArg PowerSeries.constantCoeff h; norm_num at this)
  rw [← dexp, a4, a6, ← map_pow, ← map_pow, ← map_sub,
    ← map_ofNat liftZ 1728, ← map_mul]
  congr 1
  unfold T
  rw [ab]
  ring

lemma sig2 (k : ℕ) : sigma k 2 = 1 + 2 ^ k := by
  rw [sigma_apply, Nat.Prime.divisors Nat.prime_two]
  simp

lemma sig3 (k : ℕ) : sigma k 3 = 1 + 3 ^ k := by
  rw [sigma_apply, Nat.Prime.divisors Nat.prime_three]
  simp

lemma small : (qExpansion 1 D).coeff 2 = -24 ∧ (qExpansion 1 D).coeff 3 = 252 := by
  have h (m : ℕ) := congrArg (PowerSeries.coeff m) dexp
  have h2 := h 2
  have h3 := h 3
  have eq (m : ℕ) (p : PowerSeries ℂ) : (1728 * p).coeff m = 1728 * p.coeff m := by
    simpa only [map_ofNat] using PowerSeries.coeff_C_mul m p (1728 : ℂ)
  rw [eq] at h2 h3
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    -PowerSeries.coeff_zero_eq_constantCoeff, e4, e6, sig2, sig3] at h2 h3
  constructor

  · change (qExpansion 1 ModularForm.discriminant).coeff 2 = _; linear_combination -h2 / 1728
  · change (qExpansion 1 ModularForm.discriminant).coeff 3 = _; linear_combination -h3 / 1728

lemma theta (f : ModularForm 𝒮ℒ 12) (h0 : (qExpansion 1 f).coeff 0 = 1)
    (h1 : (qExpansion 1 f).coeff 1 = 0) :
    f = E12 - c • D ∧ f = F - (720 : ℂ) • D := by
  constructor
  · ext z
    change f z = E12 z - c * D z
    simpa [h0, h1, sub_eq_add_neg, -PowerSeries.coeff_zero_eq_constantCoeff] using basis f z
  · ext z
    change f z = F z - 720 * D z
    rw [basis f, basis F, h0, h1, ff.1, ff.2]
    ring

lemma shell (f : ModularForm 𝒮ℒ 12) (h0 : (qExpansion 1 f).coeff 0 = 1)
    (h1 : (qExpansion 1 f).coeff 1 = 0) (m : ℕ) (hm : m ≠ 0) :
    (qExpansion 1 f).coeff m = c * ((sigma 11 m : ℂ) - (qExpansion 1 D).coeff m) := by
  rw [(theta f h0 h1).1, sub, e12, if_neg hm, mul_sub]

lemma integral (f : ModularForm 𝒮ℒ 12) (h0 : (qExpansion 1 f).coeff 0 = 1)
    (h1 : (qExpansion 1 f).coeff 1 = 0) (m : ℕ) :
    ∃ r : ℤ, (qExpansion 1 f).coeff m = r := by
  refine ⟨(((1 + 240 * A 3) ^ 3 : PowerSeries ℤ).coeff m - 720 * T.coeff m), ?_⟩
  rw [(theta f h0 h1).2, sub, fexp, a4, ← map_pow, dt, PowerSeries.coeff_map,
    PowerSeries.coeff_map]
  simp

lemma tau (m : ℕ) : ∃ t : ℤ, (qExpansion 1 D).coeff m = t := by
  exact ⟨T.coeff m, by rw [dt, PowerSeries.coeff_map]; rfl⟩

lemma cong691 (n : ℕ) (r t : ℤ) (h : (r : ℂ) = c * ((n : ℂ) - t)) :
    (691 : ℤ) ∣ (n : ℤ) - t := by
  have he : (691 : ℂ) * r = 65520 * ((n : ℂ) - t) := by
    rw [h]
    unfold c
    ring
  have hi : (691 : ℤ) * r = 65520 * ((n : ℤ) - t) := by exact_mod_cast he
  use 199 * r - 18869 * ((n : ℤ) - t)
  linear_combination -199 * hi

end
end OMA.Aux_mo_437148

open OMA.Aux_mo_437148

theorem OMA.solution : type_of% @OMA.S_mo_437148.main := by
  refine ⟨?_, basis, ⟨?_, ?_⟩, ⟨tau, ?_⟩, ⟨⟨d1, small⟩, ?_⟩⟩
  · exact ⟨by rw [e12, if_pos rfl], fun m hm => by rw [e12, if_neg hm]⟩
  · refine ⟨E12 - c • D, ⟨?_, ?_⟩, fun f hf => (theta f hf.1 hf.2).1⟩
    · rw [OMA.Aux_mo_437148.sub, e12, d0]
      simp
    · rw [OMA.Aux_mo_437148.sub, e12, d1]
      simp
  · intro f h0 h1 z
    obtain ⟨ha, hb⟩ := theta f h0 h1
    have a : f z = E12 z - c * ModularForm.discriminant z := DFunLike.congr_fun ha z
    have b : f z = E4 z ^ 3 - 720 * ModularForm.discriminant z := DFunLike.congr_fun hb z
    refine ⟨a, b, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · rw [b, discriminant_eq_E₄_cube_sub_E₆_sq]
      change E4 z ^ 3 - 720 * ((E4 z ^ 3 - E6 z ^ 2) / 1728) = _
      ring
    · change E12 z - f z = c * ModularForm.discriminant z
      rw [a, sub_sub_cancel]
    · rw [a, sub_sub_cancel, discriminant_eq_q_prod]
    · unfold deltaTao
      rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 12 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))]
      exact a.symm
    · rw [a]
      intro h
      apply mul_ne_zero (show c ≠ 0 by unfold c; norm_num) (discriminant_ne_zero z)
      linear_combination -h
  · intro f h0 h1 m hm
    have h := shell f h0 h1 m hm
    obtain ⟨r, hr⟩ := integral f h0 h1 m
    obtain ⟨t, ht⟩ := tau m
    refine ⟨h, r, t, hr, ht, cong691 _ r t ?_⟩
    rwa [hr, ht] at h
  · intro f h0 h1
    rw [shell f h0 h1 2 (by decide), shell f h0 h1 3 (by decide), small.1, small.2,
      sig2, sig3]
    norm_num [c]
