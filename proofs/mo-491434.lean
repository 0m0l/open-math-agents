import OMAStatements.S_mo_491434
import Mathlib

-- Problem: Modular forms of weight 24 and level one
-- Statement: statements/mo-491434.lean (declaration OMA.S_mo_491434.main)
-- Credit: @mjkang-estrella
-- Mathematics: the basis is Henri Cohen's (MathOverflow answer 506935); integrality of all
-- coefficients is proved here through the Eisenstein series E24 and the level-one Sturm bound.

namespace OMA.S_mo_491434

open PowerSeries
open scoped ArithmeticFunction.sigma

/-! Integer sequences and their power series -/

def cv (f g : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

lemma mk_mul_mk (f g : ℕ → ℤ) : mk f * mk g = mk (cv f g) := by
  ext n
  rw [coeff_mul, coeff_mk, cv,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk f) * coeff j (mk g))]
  simp

lemma coeff_ofNat_mul (c : ℕ) [c.AtLeastTwo] (f : ℤ⟦X⟧) (n : ℕ) :
    coeff n ((no_index (OfNat.ofNat c : ℤ⟦X⟧)) * f) = (OfNat.ofNat c : ℤ) * coeff n f := by
  rw [← map_ofNat (C : ℤ →+* ℤ⟦X⟧) c, coeff_C_mul]

def sA (n : ℕ) : ℤ := (σ 3 n : ℤ)
def sB (n : ℕ) : ℤ := (σ 5 n : ℤ)
def sC (n : ℕ) : ℤ := (5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ)) / 12
def one' (n : ℕ) : ℤ := if n = 0 then 1 else 0

lemma twelve_dvd_term (d : ℕ) : (12 : ℤ) ∣ 5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5 := by
  have h : ∀ r : Fin 12, (12 : ℤ) ∣ 5 * ((r : ℕ) : ℤ) ^ 3 + 7 * ((r : ℕ) : ℤ) ^ 5 := by decide
  have hd : (d : ℤ) = 12 * ((d / 12 : ℕ) : ℤ) + ((d % 12 : ℕ) : ℤ) := by
    have := Nat.div_add_mod d 12; omega
  have := h ⟨d % 12, Nat.mod_lt _ (by norm_num)⟩
  simp only at this
  rw [hd]
  set a : ℤ := ((d / 12 : ℕ) : ℤ)
  set r : ℤ := ((d % 12 : ℕ) : ℤ)
  have e : 5 * (12 * a + r) ^ 3 + 7 * (12 * a + r) ^ 5 = (5 * r ^ 3 + 7 * r ^ 5) +
      12 * (5 * (144 * a ^ 3 + 36 * a ^ 2 * r + 3 * a * r ^ 2) + 7 * (12 ^ 4 * a ^ 5 +
        5 * 12 ^ 3 * a ^ 4 * r + 10 * 12 ^ 2 * a ^ 3 * r ^ 2 + 10 * 12 * a ^ 2 * r ^ 3 +
          5 * a * r ^ 4)) := by ring
  rw [e]
  exact dvd_add this (dvd_mul_right _ _)

lemma twelve_dvd (n : ℕ) : (12 : ℤ) ∣ 5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ) := by
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun d _ => twelve_dvd_term d

noncomputable def A : ℤ⟦X⟧ := mk sA
noncomputable def B : ℤ⟦X⟧ := mk sB
noncomputable def Cs : ℤ⟦X⟧ := mk sC

lemma hC : 12 * Cs = 5 * A + 7 * B := by
  ext n
  simp only [Cs, A, B, coeff_ofNat_mul, map_add, coeff_mk, sC, sA, sB]
  exact Int.mul_ediv_cancel' (twelve_dvd n)

noncomputable def Q4 : ℤ⟦X⟧ := 1 + 240 * A
noncomputable def R6 : ℤ⟦X⟧ := 1 - 504 * B
noncomputable def Dz : ℤ⟦X⟧ := Cs + 100 * A ^ 2 + 8000 * A ^ 3 - 147 * B ^ 2
noncomputable def R4' : ℤ⟦X⟧ := -B + 756 * B ^ 2 - 254016 * B ^ 3 + 32006016 * B ^ 4

lemma I1 : Q4 ^ 3 - R6 ^ 2 = 1728 * Dz := by
  simp only [Q4, R6, Dz]
  linear_combination (-144 : ℤ⟦X⟧) * hC

lemma I2 : R6 ^ 4 = 1 + 2016 * R4' := by
  simp only [R6, R4']
  ring

/-! computable coefficient sequences -/

def a2 : ℕ → ℤ := cv sA sA
def a3 : ℕ → ℤ := cv a2 sA
def b2 : ℕ → ℤ := cv sB sB
def b3 : ℕ → ℤ := cv b2 sB
def b4 : ℕ → ℤ := cv b3 sB
def q4 (n : ℕ) : ℤ := one' n + 240 * sA n
def r6 (n : ℕ) : ℤ := one' n - 504 * sB n
def dz (n : ℕ) : ℤ := sC n + 100 * a2 n + 8000 * a3 n - 147 * b2 n
def r4 (n : ℕ) : ℤ := -sB n + 756 * b2 n - 254016 * b3 n + 32006016 * b4 n
def d2 : ℕ → ℤ := cv dz dz
def r62 : ℕ → ℤ := cv r6 r6
def dr2 : ℕ → ℤ := cv dz r62
def q43 : ℕ → ℤ := cv (cv q4 q4) q4
def gq : ℕ → ℤ := cv q43 dz
def tq (n : ℕ) : ℤ := 309 * d2 n + dr2 n + r4 n

lemma A2 : A ^ 2 = mk a2 := by rw [sq, A, mk_mul_mk, a2]
lemma A3 : A ^ 3 = mk a3 := by rw [pow_succ, A2, A, mk_mul_mk, a3]
lemma B2 : B ^ 2 = mk b2 := by rw [sq, B, mk_mul_mk, b2]
lemma B3 : B ^ 3 = mk b3 := by rw [pow_succ, B2, B, mk_mul_mk, b3]
lemma B4 : B ^ 4 = mk b4 := by rw [pow_succ, B3, B, mk_mul_mk, b4]

lemma one_mk : (1 : ℤ⟦X⟧) = mk one' := by
  ext n; simp [coeff_one, one']

lemma Q4_mk : Q4 = mk q4 := by
  ext n; simp [Q4, A, q4, coeff_ofNat_mul, coeff_one, one']

lemma R6_mk : R6 = mk r6 := by
  ext n; simp [R6, B, r6, coeff_ofNat_mul, coeff_one, one']

lemma Dz_mk : Dz = mk dz := by
  rw [Dz, A2, A3, B2]
  ext n; simp [Cs, dz, coeff_ofNat_mul]

lemma R4_mk : R4' = mk r4 := by
  rw [R4', B2, B3, B4]
  ext n; simp [B, r4, coeff_ofNat_mul]

lemma D2_mk : Dz ^ 2 = mk d2 := by rw [sq, Dz_mk, mk_mul_mk, d2]
lemma DR2_mk : Dz * R6 ^ 2 = mk dr2 := by rw [sq, Dz_mk, R6_mk, mk_mul_mk, mk_mul_mk, dr2, r62]
lemma G_mk : Q4 ^ 3 * Dz = mk gq := by
  rw [pow_succ, sq, Q4_mk, Dz_mk, mk_mul_mk, mk_mul_mk, mk_mul_mk, gq, q43]

lemma t_vals : tq 0 = 0 ∧ tq 1 = 0 ∧ tq 2 = 0 ∧ tq 3 = 26000 ∧ tq 4 = 19348875 ∧
    tq 5 = 3278283840 := by decide +kernel

lemma d2_vals : d2 0 = 0 ∧ d2 1 = 0 ∧ d2 2 = 1 := by decide +kernel
lemma g_vals : gq 0 = 0 ∧ gq 1 = 1 ∧ gq 2 = 696 := by decide +kernel
lemma r4_vals : r4 0 = 0 ∧ r4 1 = -1 ∧ r4 2 = 723 := by decide +kernel


/-! The modular forms and their q-expansions -/

section Forms

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries

noncomputable abbrev cφ : ℤ⟦X⟧ →+* ℂ⟦X⟧ := PowerSeries.map (Int.castRingHom ℂ)

lemma coeff_cφ (P : ℤ⟦X⟧) (n : ℕ) : coeff n (cφ P) = ((coeff n P : ℤ) : ℂ) := by
  simp [cφ, coeff_map]

lemma bern4 : bernoulli 4 = -1 / 30 := by decide +kernel
lemma bern6 : bernoulli 6 = 1 / 42 := by decide +kernel

lemma bern24 : bernoulli 24 = -236364091 / 2730 := by
  have h0 : bernoulli' 0 = 1 := bernoulli'_zero
  have h1 : bernoulli' 1 = 1/2 := bernoulli'_one
  have h2 : bernoulli' 2 = 1/6 := bernoulli'_two
  have h3 : bernoulli' 3 = 0 := bernoulli'_three
  have h4 : bernoulli' 4 = -1/30 := bernoulli'_four
  have hodd : ∀ n : ℕ, bernoulli' (2 * n + 5) = 0 := fun n =>
    bernoulli'_eq_zero_of_odd ⟨n + 2, by ring⟩ (by omega)
  have h5 := hodd 0
  have h7 := hodd 1
  have h9 := hodd 2
  have h11 := hodd 3
  have h13 := hodd 4
  have h15 := hodd 5
  have h17 := hodd 6
  have h19 := hodd 7
  have h21 := hodd 8
  have h23 := hodd 9
  norm_num at h5 h7 h9 h11 h13 h15 h17 h19 h21 h23
  have h6 : bernoulli' 6 = 1/42 := by
    rw [bernoulli'_def]; simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, Nat.choose]; norm_num
  have h8 : bernoulli' 8 = -1/30 := by
    rw [bernoulli'_def]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, Nat.choose]; norm_num
  have h10 : bernoulli' 10 = 5/66 := by
    rw [bernoulli'_def]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Nat.choose]; norm_num
  have h12 : bernoulli' 12 = -691/2730 := by
    rw [bernoulli'_def]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Nat.choose]
    norm_num
  have h14 : bernoulli' 14 = 7/6 := by
    rw [bernoulli'_def]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      Nat.choose]
    norm_num
  have h16 : bernoulli' 16 = -3617/510 := by
    rw [bernoulli'_def]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, Nat.choose]
    norm_num
  have h18 : bernoulli' 18 = 43867/798 := by
    rw [bernoulli'_def]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, h16, h17, Nat.choose]
    norm_num
  have h20 : bernoulli' 20 = -174611/330 := by
    rw [bernoulli'_def]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, h16, h17, h18, h19, Nat.choose]
    norm_num
  have h22 : bernoulli' 22 = 854513/138 := by
    rw [bernoulli'_def]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, h16, h17, h18, h19, h20, h21, Nat.choose]
    norm_num
  have h24 : bernoulli' 24 = -236364091/2730 := by
    rw [bernoulli'_def]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, h16, h17, h18, h19, h20, h21, h22, h23, Nat.choose]
    norm_num
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), h24]

lemma qE4 : qExpansion 1 E₄ = cφ Q4 := by
  ext n
  rw [coeff_cφ, Q4_mk, coeff_mk]
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [q4, one', sA]
  · simp [hn, q4, one', sA, bern4]
    norm_num

lemma qE6 : qExpansion 1 E₆ = cφ R6 := by
  ext n
  rw [coeff_cφ, R6_mk, coeff_mk]
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [r6, one', sB]
  · simp [hn, r6, one', sB, bern6]
    norm_num

noncomputable def Q3mf : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3)
noncomputable def R2mf : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₆.pow 2)
noncomputable def Dmf : ModularForm 𝒮ℒ 12 := (1 / 1728 : ℂ) • (Q3mf - R2mf)
noncomputable def F1 : ModularForm 𝒮ℒ 24 := ModularForm.mcast (by decide) (Dmf.mul Dmf)
noncomputable def DR2mf : ModularForm 𝒮ℒ 24 := ModularForm.mcast (by decide) (Dmf.mul R2mf)
noncomputable def R4mf : ModularForm 𝒮ℒ 24 := ModularForm.mcast (by decide) (E₆.pow 4)
noncomputable def F3 : ModularForm 𝒮ℒ 24 := (1 / 2016 : ℂ) • R4mf
noncomputable def F2 : ModularForm 𝒮ℒ 24 := (1 / 65 : ℂ) • ((309 : ℂ) • F1 + DR2mf + F3)
noncomputable def G1 : ModularForm 𝒮ℒ 24 := ModularForm.mcast (by decide) (Q3mf.mul Dmf)
noncomputable def E24 : ModularForm 𝒮ℒ 24 :=
  ModularForm.mcast (by decide) (E (by norm_num : 3 ≤ 24))

lemma qadd {k : ℤ} (F G : ModularForm 𝒮ℒ k) :
    qExpansion 1 ⇑(F + G) = qExpansion 1 F + qExpansion 1 G := by
  rw [FunLike.coe_add]
  exact ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL F G

lemma qsub {k : ℤ} (F G : ModularForm 𝒮ℒ k) :
    qExpansion 1 ⇑(F - G) = qExpansion 1 F - qExpansion 1 G := by
  rw [FunLike.coe_sub]
  exact ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL F G

lemma qsmul {k : ℤ} (c : ℂ) (F : ModularForm 𝒮ℒ k) :
    qExpansion 1 ⇑(c • F) = c • qExpansion 1 F := by
  rw [FunLike.coe_smul]
  exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c F

lemma qmul {a b : ℤ} (F : ModularForm 𝒮ℒ a) (G : ModularForm 𝒮ℒ b) :
    qExpansion 1 ⇑(F.mul G) = qExpansion 1 F * qExpansion 1 G :=
  ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL F G

lemma qpow {k : ℤ} (F : ModularForm 𝒮ℒ k) (n : ℕ) :
    qExpansion 1 ⇑(F.pow n) = qExpansion 1 F ^ n :=
  ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL F n

lemma qQ3 : qExpansion 1 Q3mf = cφ (Q4 ^ 3) := by
  rw [Q3mf, ModularForm.qExpansion_mcast, qpow, qE4, map_pow]

lemma qR2 : qExpansion 1 R2mf = cφ (R6 ^ 2) := by
  rw [R2mf, ModularForm.qExpansion_mcast, qpow, qE6, map_pow]

lemma qD : qExpansion 1 Dmf = cφ Dz := by
  rw [Dmf, qsmul, qsub, qQ3, qR2, ← map_sub, I1]
  ext n
  rw [coeff_smul, coeff_cφ, coeff_cφ, coeff_ofNat_mul]
  push_cast
  ring

lemma qF1 : qExpansion 1 F1 = cφ (Dz ^ 2) := by
  rw [F1, ModularForm.qExpansion_mcast, qmul, qD, sq, map_mul]

lemma qDR2 : qExpansion 1 DR2mf = cφ (Dz * R6 ^ 2) := by
  rw [DR2mf, ModularForm.qExpansion_mcast, qmul, qD, qR2, map_mul]

lemma qR4 : qExpansion 1 R4mf = cφ (R6 ^ 4) := by
  rw [R4mf, ModularForm.qExpansion_mcast, qpow, qE6, map_pow]

lemma qG1 : qExpansion 1 G1 = cφ (Q4 ^ 3 * Dz) := by
  rw [G1, ModularForm.qExpansion_mcast, qmul, qQ3, qD, map_mul]

lemma cF1 (n : ℕ) : coeff n (qExpansion 1 F1) = (d2 n : ℂ) := by
  rw [qF1, coeff_cφ, D2_mk, coeff_mk]

lemma cF3 (n : ℕ) : coeff n (qExpansion 1 F3) = (one' n : ℂ) / 2016 + (r4 n : ℂ) := by
  rw [F3, qsmul, qR4, I2, coeff_smul, coeff_cφ, map_add, coeff_ofNat_mul, R4_mk, coeff_mk,
    one_mk, coeff_mk]
  push_cast
  ring

lemma cF2 (n : ℕ) :
    coeff n (qExpansion 1 F2) = ((tq n : ℂ) + (one' n : ℂ) / 2016) / 65 := by
  rw [F2, qsmul, qadd, qadd, qsmul, coeff_smul, map_add, map_add, coeff_smul, cF1, cF3, qDR2,
    coeff_cφ, DR2_mk, coeff_mk, tq]
  push_cast
  ring

lemma cG1 (n : ℕ) : coeff n (qExpansion 1 G1) = (gq n : ℂ) := by
  rw [qG1, coeff_cφ, G_mk, coeff_mk]

lemma cE24 (n : ℕ) : coeff n (qExpansion 1 E24) =
    if n = 0 then 1 else 131040 / 236364091 * (σ 23 n : ℂ) := by
  rw [E24, ModularForm.qExpansion_mcast, E_qExpansion_coeff _ ⟨12, rfl⟩]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, if_false]
    have hb : ((bernoulli 24 : ℚ) : ℂ) = -236364091 / 2730 := by
      rw [bern24]; push_cast; ring
    push_cast
    rw [hb]
    ring

end Forms

/-! Sturm bound, the `E₂₄` identity, integrality, spanning, independence -/

section Main

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries

lemma sturm3 (G : ModularForm 𝒮ℒ 24) (h0 : coeff 0 (qExpansion 1 G) = 0)
    (h1 : coeff 1 (qExpansion 1 G) = 0) (h2 : coeff 2 (qExpansion 1 G) = 0) : G = 0 := by
  apply ModularForm.sturm_bound_levelOne
  have h3 : (3 : ℕ∞) ≤ (qExpansion 1 G).order := by
    apply PowerSeries.le_order
    intro i hi
    have hi3 : i < 3 := by exact_mod_cast hi
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
  have h24 : ((24 : ℤ).toNat / 12 : ℕ) = 2 := by decide
  rw [h24]
  exact lt_of_lt_of_le (by norm_num) h3

lemma ckey (n : ℕ) :
    coeff n (qExpansion 1 ⇑((131040 * 236364091 : ℂ) • F2 - (236364091 : ℂ) • E24 +
      (131040 : ℂ) • G1 + (131040 * 8387913 : ℂ) • F1)) =
    (131040 * 236364091 : ℂ) * (((tq n : ℂ) + (one' n : ℂ) / 2016) / 65) -
      236364091 * (if n = 0 then 1 else 131040 / 236364091 * (σ 23 n : ℂ)) +
      131040 * (gq n : ℂ) + (131040 * 8387913) * (d2 n : ℂ) := by
  rw [qadd, qadd, qsub, qsmul, qsmul, qsmul, qsmul]
  simp only [map_add, map_sub, coeff_smul, smul_eq_mul, cF1, cF2, cG1, cE24]

lemma key : (131040 * 236364091 : ℂ) • F2 - (236364091 : ℂ) • E24 +
    (131040 : ℂ) • G1 + (131040 * 8387913 : ℂ) • F1 = 0 := by
  obtain ⟨t0, t1, t2, -, -, -⟩ := t_vals
  obtain ⟨d0, d1, d2'⟩ := d2_vals
  obtain ⟨g0, g1, g2⟩ := g_vals
  have s1 : σ 23 1 = 1 := by decide +kernel
  have s2 : σ 23 2 = 8388609 := by decide +kernel
  apply sturm3
  · rw [ckey]; simp [t0, d0, g0, one']; norm_num
  · rw [ckey]; simp [t1, d1, g1, one', s1]; norm_num
  · rw [ckey]; simp [t2, d2', g2, one', s2]; norm_num

lemma pt_eq (n : ℕ) (hn : n ≠ 0) :
    236364091 * tq n = 65 * ((σ 23 n : ℤ) - gq n - 8387913 * d2 n) := by
  have h := ckey n
  rw [key, FunLike.coe_zero, qExpansion_zero, map_zero] at h
  simp only [hn, if_false, one', Int.cast_zero, zero_div, add_zero] at h
  have h' : ((236364091 * tq n : ℤ) : ℂ) =
      ((65 * ((σ 23 n : ℤ) - gq n - 8387913 * d2 n) : ℤ) : ℂ) := by
    push_cast
    linear_combination -h / 2016
  exact_mod_cast h'

lemma t_dvd (n : ℕ) : (65 : ℤ) ∣ tq n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [t_vals.1]; exact dvd_zero _
  · have hcop : IsCoprime (65 : ℤ) 236364091 := ⟨69091042, -19, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left ⟨_, pt_eq n hn⟩

lemma hF1 : ⇑F1 = b₁ := by
  funext z
  simp only [F1, Dmf, Q3mf, R2mf, smul_apply, sub_apply, smul_eq_mul, ModularForm.coe_mcast,
    ModularForm.coe_mul, ModularForm.coe_pow, Pi.mul_apply, Pi.pow_apply, b₁, D]
  ring

lemma hF3 : ⇑F3 = b₃ := by
  funext z
  simp only [F3, R4mf, smul_apply, smul_eq_mul, ModularForm.coe_mcast, ModularForm.coe_pow,
    Pi.pow_apply, b₃]
  ring

lemma hF2 : ⇑F2 = b₂ := by
  funext z
  have e1 := congrFun hF1 z
  have e3 := congrFun hF3 z
  simp only [F2, DR2mf, Dmf, Q3mf, R2mf, smul_apply, add_apply, sub_apply, smul_eq_mul,
    ModularForm.coe_mcast, ModularForm.coe_mul, ModularForm.coe_pow, Pi.mul_apply,
    Pi.pow_apply] at e1 e3 ⊢
  rw [e1, e3]
  simp only [b₁, b₂, b₃, D]
  ring

noncomputable def combo (a b c : ℂ) : ModularForm 𝒮ℒ 24 := a • F1 + b • F2 + c • F3

lemma combo_coe (a b c : ℂ) :
    ⇑(combo a b c) = fun z => a * b₁ z + b * b₂ z + c * b₃ z := by
  rw [← hF1, ← hF2, ← hF3]
  funext z
  simp [combo]

lemma ccombo (a b c : ℂ) (n : ℕ) : coeff n (qExpansion 1 (combo a b c)) =
    a * (d2 n : ℂ) + b * (((tq n : ℂ) + (one' n : ℂ) / 2016) / 65) +
      c * ((one' n : ℂ) / 2016 + (r4 n : ℂ)) := by
  rw [combo, qadd, qadd, qsmul, qsmul, qsmul]
  simp only [map_add, coeff_smul, smul_eq_mul, cF1, cF2, cF3]

lemma lat_combo (a b c : ℤ) : InLattice (combo a b c) := by
  intro n hn
  obtain ⟨s, hs⟩ := t_dvd n
  refine ⟨a * d2 n + b * s + c * r4 n, ?_⟩
  have h1 : one' n = 0 := by simp only [one']; split_ifs <;> omega
  rw [ccombo, hs, h1]
  push_cast
  ring

lemma InLattice_congr {f g : ModularForm 𝒮ℒ 24} (h : ⇑f = ⇑g) : InLattice f ↔ InLattice g := by
  simp only [InLattice, h]

lemma spans (f : ModularForm 𝒮ℒ 24) (hf : InLattice f) :
    ∃ a b c : ℤ, ⇑f = fun z => (a : ℂ) * b₁ z + (b : ℂ) * b₂ z + (c : ℂ) * b₃ z := by
  obtain ⟨m1, hm1⟩ := hf 1 le_rfl
  obtain ⟨m2, hm2⟩ := hf 2 (by norm_num)
  obtain ⟨m3, hm3⟩ := hf 3 (by norm_num)
  obtain ⟨m4, hm4⟩ := hf 4 (by norm_num)
  obtain ⟨m5, hm5⟩ := hf 5 (by norm_num)
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := t_vals
  obtain ⟨d0, d1, d2'⟩ := d2_vals
  obtain ⟨r0, r1, r2⟩ := r4_vals
  set a0 := coeff 0 (qExpansion 1 f) with ha0
  set y : ℂ := 131040 * a0 + 65 * m1 with hy
  have hfe : f = combo ((m2 + 723 * m1 : ℤ) : ℂ) y ((-m1 : ℤ) : ℂ) := by
    rw [← sub_eq_zero]
    apply sturm3
    · rw [qsub, map_sub, ccombo, ← ha0, hy, t0, d0, r0]
      simp only [one', if_true]
      push_cast
      ring
    · rw [qsub, map_sub, ccombo, hm1, t1, d1, r1]
      simp only [one']
      push_cast
      ring
    · rw [qsub, map_sub, ccombo, hm2, t2, d2', r2]
      simp only [one']
      push_cast
      ring
  have hc : ∀ n : ℕ, 3 ≤ n → coeff n (qExpansion 1 f) =
      ((m2 + 723 * m1 : ℤ) : ℂ) * (d2 n : ℂ) + y * ((tq n : ℂ) / 65) + ((-m1 : ℤ) : ℂ) * (r4 n : ℂ) := by
    intro n hn
    have h1 : one' n = 0 := by simp only [one']; split_ifs <;> omega
    conv_lhs => rw [hfe]
    rw [ccombo, h1]
    push_cast
    ring
  have e3 := hc 3 (by norm_num)
  have e4 := hc 4 (by norm_num)
  have e5 := hc 5 (by norm_num)
  rw [hm3, t3] at e3
  rw [hm4, t4] at e4
  rw [hm5, t5] at e5
  have hY : y = ((67560890929 * (m3 - (m2 + 723 * m1) * d2 3 + m1 * r4 3) -
      90783245 * (m4 - (m2 + 723 * m1) * d2 4 + m1 * r4 4) -
      9 * (m5 - (m2 + 723 * m1) * d2 5 + m1 * r4 5) : ℤ) : ℂ) := by
    push_cast at e3 e4 e5 ⊢
    linear_combination (-67560890929 : ℂ) * e3 + 90783245 * e4 + 9 * e5
  refine ⟨m2 + 723 * m1, 67560890929 * (m3 - (m2 + 723 * m1) * d2 3 + m1 * r4 3) -
      90783245 * (m4 - (m2 + 723 * m1) * d2 4 + m1 * r4 4) -
      9 * (m5 - (m2 + 723 * m1) * d2 5 + m1 * r4 5), -m1, ?_⟩
  rw [← hY, ← combo_coe]
  exact congrArg _ hfe

lemma indep (a b c : ℤ)
    (h : (fun z => (a : ℂ) * b₁ z + (b : ℂ) * b₂ z + (c : ℂ) * b₃ z) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [← combo_coe] at h
  have hq : ∀ n, coeff n (qExpansion 1 (combo a b c)) = 0 := by
    intro n
    rw [h, qExpansion_zero, map_zero]
  obtain ⟨t0, t1, t2, -, -, -⟩ := t_vals
  obtain ⟨d0, d1, d2'⟩ := d2_vals
  obtain ⟨r0, r1, r2⟩ := r4_vals
  have e0 := hq 0
  have e1 := hq 1
  have e2 := hq 2
  rw [ccombo, t0, d0, r0] at e0
  rw [ccombo, t1, d1, r1] at e1
  rw [ccombo, t2, d2', r2] at e2
  simp only [one', if_true] at e0 e1 e2
  push_cast at e0 e1 e2
  have hc : (c : ℂ) = 0 := by linear_combination -e1
  have ha : (a : ℂ) = 0 := by linear_combination e2 + 723 * e1
  have hb : (b : ℂ) = 0 := by linear_combination 131040 * e0 - 65 * hc
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hc⟩

theorem main_proof :
    (∀ a b c : ℤ, ∃ f : ModularForm 𝒮ℒ 24, InLattice f ∧
        ⇑f = fun z => (a : ℂ) * b₁ z + (b : ℂ) * b₂ z + (c : ℂ) * b₃ z) ∧
    (∀ f : ModularForm 𝒮ℒ 24, InLattice f ↔
        ∃ a b c : ℤ, ⇑f = fun z => (a : ℂ) * b₁ z + (b : ℂ) * b₂ z + (c : ℂ) * b₃ z) ∧
    (∀ a b c : ℤ,
        (fun z => (a : ℂ) * b₁ z + (b : ℂ) * b₂ z + (c : ℂ) * b₃ z) = 0 →
          a = 0 ∧ b = 0 ∧ c = 0) := by
  refine ⟨fun a b c => ⟨combo a b c, lat_combo a b c, combo_coe a b c⟩,
    fun f => ⟨spans f, ?_⟩, indep⟩
  rintro ⟨a, b, c, h⟩
  rw [InLattice_congr (h.trans (combo_coe a b c).symm)]
  exact lat_combo a b c

end Main

end OMA.S_mo_491434

theorem OMA.solution : type_of% @OMA.S_mo_491434.main := OMA.S_mo_491434.main_proof
