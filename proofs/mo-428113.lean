import OMAStatements.S_mo_428113

open OMA.S_mo_428113 ModularForm UpperHalfPlane EisensteinSeries
open scoped MatrixGroups

noncomputable section

namespace OMA.P428113

def sA (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (ArithmeticFunction.sigma k m : ℤ)

lemma qE4 : qExpansion 1 E₄ =
    PowerSeries.map (Int.castRingHom ℂ) (1 + PowerSeries.C 240 * sA 3) := by
  ext m
  rw [E_qExpansion_coeff (by norm_num) ⟨2, rfl⟩ m, PowerSeries.coeff_map, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sA]
  · have hb : bernoulli 4 = -1 / 30 := by decide +kernel
    have hm' : m ≠ 0 := hm.ne'
    simp [sA, hm', hb]
    norm_num

lemma qE6 : qExpansion 1 E₆ =
    PowerSeries.map (Int.castRingHom ℂ) (1 + PowerSeries.C (-504) * sA 5) := by
  ext m
  rw [E_qExpansion_coeff (by norm_num) ⟨3, rfl⟩ m, PowerSeries.coeff_map, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sA]
  · have hb : bernoulli 6 = 1 / 42 := by decide +kernel
    have hm' : m ≠ 0 := hm.ne'
    simp [sA, hm', hb]
    norm_num

def E12 : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by norm_num) (E (by norm_num : 3 ≤ 12))

lemma qE12 (m : ℕ) : (qExpansion 1 E12).coeff m =
    if m = 0 then 1 else (65520 / 691 : ℂ) * (ArithmeticFunction.sigma 11 m : ℂ) := by
  have hb : bernoulli 12 = -691 / 2730 := by decide +kernel
  have := E_qExpansion_coeff (k := 12) (by norm_num) ⟨6, rfl⟩ m
  simp only [E12, ModularForm.qExpansion_mcast]
  rw [this]
  split_ifs with h
  · rfl
  · rw [hb]
    norm_num

def F12 : ModularForm 𝒮ℒ 12 :=
  E12 - ModularForm.mcast (by decide) (E₄.pow 3)

lemma qF12 : qExpansion 1 F12 =
    qExpansion 1 E12 - qExpansion 1 E₄ * qExpansion 1 E₄ * qExpansion 1 E₄ := by
  simp only [F12, FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  ring

lemma F12_cusp : IsCuspForm F12 := by
  simp [isCuspForm_iff_coeffZero_eq_zero, qF12, qE12,
    PowerSeries.coeff_mul, -PowerSeries.coeff_zero_eq_constantCoeff,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩]

lemma F12_eq : ∃ c : ℂ, ∀ m : ℕ, (qExpansion 1 F12).coeff m =
    c * (qExpansion 1 ModularForm.discriminant).coeff m := by
  obtain ⟨g, hg⟩ := F12_cusp
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have hgE : (g : ℍ → ℂ) = F12 := congrArg DFunLike.coe hg
  refine ⟨c, fun m => ?_⟩
  have hcΔ : (c • CuspForm.discriminant : ℍ → ℂ) = g := congrArg DFunLike.coe hc
  have hgΔ := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c
      CuspForm.discriminant
  rw [hcΔ, hgE] at hgΔ
  simpa [PowerSeries.coeff_smul] using congr_arg (·.coeff m) hgΔ


def sU : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    if m = 0 then 0 else (5 * (ArithmeticFunction.sigma 3 m : ℤ) + 7 * ArithmeticFunction.sigma 5 m) / 12

lemma dvd12 (m : ℕ) : (12 : ℤ) ∣ 5 * (ArithmeticFunction.sigma 3 m : ℤ) +
    7 * (ArithmeticFunction.sigma 5 m : ℤ) := by
  have h : ∀ d : ZMod 12, 5 * d ^ 3 + 7 * d ^ 5 = 0 := by decide
  simp only [ArithmeticFunction.sigma_apply]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.dvd_sum
  intro d _
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; exact h _)

lemma lin : PowerSeries.C 720 * sA 3 + PowerSeries.C 1008 * sA 5 = PowerSeries.C 1728 * sU := by
  ext m
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sA, sU]
  · have hm' : m ≠ 0 := hm.ne'
    have := dvd12 m
    simp only [sA, sU, PowerSeries.coeff_mk, hm', if_false]
    omega

lemma exists_T : ∃ T : PowerSeries ℤ,
    (1 + PowerSeries.C 240 * sA 3) ^ 3 - (1 + PowerSeries.C (-504) * sA 5) ^ 2 =
      PowerSeries.C 1728 * T := by
  refine ⟨100 * sA 3 ^ 2 + 8000 * sA 3 ^ 3 - 147 * sA 5 ^ 2 + sU, ?_⟩
  have h := lin
  simp only [map_neg, map_ofNat] at h ⊢
  linear_combination h

def G' : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)

def D' : ModularForm 𝒮ℒ 12 := (1 / 1728 : ℂ) • G'

lemma D'_eq : (⇑D' : ℍ → ℂ) = ModularForm.discriminant := by
  funext z
  simp only [D', G', FunLike.coe_smul, FunLike.coe_sub, coe_mcast, Pi.smul_apply, Pi.sub_apply,
    coe_pow, Pi.pow_apply, smul_eq_mul]
  rw [discriminant_eq_E₄_cube_sub_E₆_sq z]
  ring

lemma qDelta : ∃ T : PowerSeries ℤ,
    qExpansion 1 ModularForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) T := by
  obtain ⟨T, hT⟩ := exists_T
  refine ⟨T, ?_⟩
  rw [← D'_eq]
  have e1 := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1 / 1728 : ℂ) G'
  have e2 : qExpansion 1 G' = qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2 := by
    simp only [G', FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have h1 : qExpansion 1 D' = (1 / 1728 : ℂ) • (qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2) := by
    rw [← e2, ← e1]
    rfl
  rw [h1, qE4, qE6, ← map_pow, ← map_pow, ← map_sub, hT]
  have h2 : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.C 1728 * T) =
      (1728 : ℂ) • PowerSeries.map (Int.castRingHom ℂ) T := by
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul,
      PowerSeries.coeff_map]
    simp
  rw [h2, smul_smul]
  norm_num


def P4 : PowerSeries ℤ := 1 + PowerSeries.C 240 * sA 3

lemma qE4' : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) P4 := qE4

lemma sig_vals : (ArithmeticFunction.sigma 3 1 = 1) ∧ (ArithmeticFunction.sigma 3 2 = 9) ∧
    (ArithmeticFunction.sigma 3 3 = 28) ∧ (ArithmeticFunction.sigma 11 2 = 2049) ∧
    (ArithmeticFunction.sigma 11 3 = 177148) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma e_vals : (P4 ^ 3).coeff 1 = 720 ∧ (P4 ^ 3).coeff 2 = 179280 ∧
    (P4 ^ 3).coeff 3 = 16954560 := by
  obtain ⟨h1, h2, h3, -, -⟩ := sig_vals
  have c0 : P4.coeff 0 = 1 := by simp [P4, sA]
  have c1 : P4.coeff 1 = 240 := by
    rw [P4, map_add, PowerSeries.coeff_C_mul]
    simp [sA, h1]
  have c2 : P4.coeff 2 = 2160 := by
    rw [P4, map_add, PowerSeries.coeff_C_mul]
    simp [sA, h2]
  have c3 : P4.coeff 3 = 6720 := by
    rw [P4, map_add, PowerSeries.coeff_C_mul]
    simp [sA, h3]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, c0, c1, c2, c3]


lemma key : ∃ T : PowerSeries ℤ,
    qExpansion 1 ModularForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) T ∧
    ∀ m : ℕ, 1 ≤ m → 65520 * (ArithmeticFunction.sigma 11 m : ℤ) + 432000 * T.coeff m =
      691 * (P4 ^ 3).coeff m := by
  obtain ⟨T, hT⟩ := qDelta
  refine ⟨T, hT, fun m hm => ?_⟩
  obtain ⟨c, hc⟩ := F12_eq
  have hF : ∀ m : ℕ, 1 ≤ m → (qExpansion 1 F12).coeff m =
      65520 / 691 * (ArithmeticFunction.sigma 11 m : ℂ) - (((P4 ^ 3).coeff m : ℤ) : ℂ) := by
    intro m hm
    have hx : ∀ x : PowerSeries ℂ, x * x * x = x ^ 3 := fun x => by ring
    rw [qF12, map_sub, qE12, qE4', hx, ← map_pow, PowerSeries.coeff_map]
    simp [Nat.one_le_iff_ne_zero.mp hm]
  have hTm : ∀ m : ℕ, (qExpansion 1 ModularForm.discriminant).coeff m = ((T.coeff m : ℤ) : ℂ) := by
    intro m
    rw [hT, PowerSeries.coeff_map]
    rfl
  have h1 := hc 1
  rw [hF 1 le_rfl, hTm 1] at h1
  have hT1 : ((T.coeff 1 : ℤ) : ℂ) = 1 := by
    rw [← hTm 1]
    exact ModularForm.discriminant_qExpansion_coeff_one
  have hh := hc m
  rw [hF m hm, hTm m] at hh
  obtain ⟨e1, -, -⟩ := e_vals
  rw [e1, hT1] at h1
  have h3 : ((65520 * (ArithmeticFunction.sigma 11 m : ℤ) + 432000 * T.coeff m : ℤ) : ℂ) =
      ((691 * (P4 ^ 3).coeff m : ℤ) : ℂ) := by
    push_cast
    have hs1 : ArithmeticFunction.sigma 11 1 = 1 := by decide +kernel
    have hc' : c = 65520 / 691 - 720 := by
      rw [hs1] at h1
      push_cast at h1
      linear_combination -h1
    rw [hc'] at hh
    linear_combination 691 * hh
  exact_mod_cast h3

theorem final : ∃ N : ℕ → ℤ,
    (∀ m : ℕ, 1 ≤ m → (N m : ℂ) = 65520 / 691 * ((ArithmeticFunction.sigma 11 m : ℂ) - tau m)) ∧
    ∀ d : ℤ, (∀ m : ℕ, 1 ≤ m → d ∣ N m) ↔ d ∣ 65520 := by
  obtain ⟨T, hT, hrel⟩ := key
  have hdiv : ∀ m : ℕ, 1 ≤ m → (691 : ℤ) ∣ (ArithmeticFunction.sigma 11 m : ℤ) - T.coeff m := by
    intro m hm
    have := hrel m hm
    omega
  have htau : ∀ m : ℕ, tau m = ((T.coeff m : ℤ) : ℂ) := by
    intro m
    rw [tau, hT, PowerSeries.coeff_map]
    rfl
  refine ⟨fun m => 65520 * (((ArithmeticFunction.sigma 11 m : ℤ) - T.coeff m) / 691), ?_, ?_⟩
  · intro m hm
    obtain ⟨k, hk⟩ := hdiv m hm
    have hk' : ((ArithmeticFunction.sigma 11 m : ℂ)) - ((T.coeff m : ℤ) : ℂ) = 691 * (k : ℂ) := by
      exact_mod_cast hk
    show ((65520 * (((ArithmeticFunction.sigma 11 m : ℤ) - T.coeff m) / 691) : ℤ) : ℂ) = _
    rw [hk, Int.mul_ediv_cancel_left _ (by norm_num), htau, hk']
    push_cast
    ring
  · intro d
    constructor
    · intro h
      obtain ⟨-, -, -, h2, h3⟩ := sig_vals
      obtain ⟨-, e2, e3⟩ := e_vals
      have r2 := hrel 2 (by norm_num)
      have r3 := hrel 3 (by norm_num)
      rw [e2, h2] at r2
      rw [e3, h3] at r3
      have d2 := h 2 (by norm_num)
      have d3 := h 3 (by norm_num)
      have n2 : (65520 * (((ArithmeticFunction.sigma 11 2 : ℤ) - T.coeff 2) / 691)) = 65520 * 3 := by
        rw [h2]
        omega
      have n3 : (65520 * (((ArithmeticFunction.sigma 11 3 : ℤ) - T.coeff 3) / 691)) = 65520 * 256 := by
        rw [h3]
        omega
      simp only [n2, n3] at d2 d3
      have h5 : d ∣ 65520 * 256 - 85 * (65520 * 3) := dvd_sub d3 (dvd_mul_of_dvd_right d2 _)
      have e5 : (65520 * 256 - 85 * (65520 * 3) : ℤ) = 65520 := by norm_num
      rwa [e5] at h5
    · intro h m _
      exact dvd_mul_of_dvd_left h _

end OMA.P428113

end

theorem OMA.solution : type_of% @OMA.S_mo_428113.main := OMA.P428113.final
