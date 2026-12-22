import OMAStatements.S_mo_163339
import Mathlib

namespace OMA.P163339

open OMA.S_mo_163339

lemma zm : ∀ a b : ZMod 3, a ^ 2 - 2 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide

lemma zm2 : ∀ a b a' b' : ZMod 3, a ^ 2 - 2 * b ^ 2 = 1 → a' ^ 2 - 2 * b' ^ 2 = 1 →
    (a * a' + 2 * b * b') ^ 2 - (a * b' + b * a') ^ 2 = (a ^ 2 - b ^ 2) * (a' ^ 2 - b' ^ 2) := by
  decide

lemma z3 : (3 : ZMod 3) = 0 := by decide
lemma z6 : (6 : ZMod 3) = 0 := by decide
lemma z9 : (9 : ZMod 3) = 0 := by decide

lemma ker_lt (a : ℤ_[3]) (h : PadicInt.toZMod a = 0) : ‖a‖ < 1 := by
  have : a ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
    rw [← PadicInt.ker_toZMod]; exact h
  exact PadicInt.mem_nonunits.mp this

lemma redz (a : ℤ_[3]) (h : PadicInt.toZMod a = 0) : ∃ a', a = 3 * a' := by
  obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd a).mp (ker_lt a h)
  exact ⟨c, by rw [hc]; norm_cast⟩

lemma L (a b c d e : ℤ_[3]) (h : a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 9 * e) :
    PadicInt.toZMod a = 0 ∧ PadicInt.toZMod b = 0 ∧ PadicInt.toZMod c = 0 ∧
      PadicInt.toZMod d = 0 := by
  have h1 := congrArg PadicInt.toZMod h
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, z3, z6, z9] at h1
  have hab := zm (PadicInt.toZMod a) (PadicInt.toZMod b) (by linear_combination h1)
  obtain ⟨a', rfl⟩ := redz a hab.1
  obtain ⟨b', rfl⟩ := redz b hab.2
  have h3ne : (3 : ℤ_[3]) ≠ 0 := by norm_num
  have h2 : c ^ 2 - 2 * d ^ 2 = 3 * (a' ^ 2 - 2 * b' ^ 2 - e) := by
    apply mul_left_cancel₀ h3ne
    linear_combination (-1 : ℤ_[3]) * h
  have h4 := congrArg PadicInt.toZMod h2
  simp only [map_sub, map_mul, map_pow, map_ofNat, z3, zero_mul] at h4
  have hcd := zm _ _ h4
  have t3 : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by rw [map_ofNat]; exact z3
  refine ⟨?_, ?_, hcd.1, hcd.2⟩ <;> simp [map_mul, t3]

lemma norm_ge_three (z : ℚ_[3]) (h : 1 < ‖z‖) : 3 ≤ ‖z‖ := by
  have hz : z ≠ 0 := by rintro rfl; norm_num at h
  rw [Padic.norm_eq_zpow_neg_valuation hz] at h ⊢
  have hv : 0 < -z.valuation := by
    by_contra hc
    push Not at hc
    have := zpow_le_one_of_nonpos₀ (a := ((3:ℕ):ℝ)) (by norm_num) hc
    linarith
  calc (3:ℝ) = ((3:ℕ):ℝ) ^ (1:ℤ) := by norm_num
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)

lemma norm_nine : ‖(9 : ℚ_[3])‖ = 1 / 9 := by
  have := Padic.norm_p (p := 3)
  rw [show (9 : ℚ_[3]) = ((3:ℕ):ℚ_[3]) * ((3:ℕ):ℚ_[3]) by norm_num, norm_mul, this]
  norm_num

lemma integral (a b c d : ℚ_[3]) (h : a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 1) :
    ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1 := by
  set M := max (max ‖a‖ ‖b‖) (max ‖c‖ ‖d‖) with hMdef
  suffices hM : M ≤ 1 by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine le_trans ?_ hM <;> simp [hMdef]
  by_contra hM
  push Not at hM
  obtain ⟨z, hzM⟩ : ∃ z : ℚ_[3], ‖z‖ = M := by
    rcases max_choice (max ‖a‖ ‖b‖) (max ‖c‖ ‖d‖) with h1 | h1 <;> rw [hMdef, h1]
    · rcases max_choice ‖a‖ ‖b‖ with h2 | h2 <;> rw [h2]
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
    · rcases max_choice ‖c‖ ‖d‖ with h2 | h2 <;> rw [h2]
      · exact ⟨c, rfl⟩
      · exact ⟨d, rfl⟩
  have hz3 : 3 ≤ ‖z‖ := norm_ge_three z (hzM ▸ hM)
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz3; linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have ha : ‖a‖ ≤ ‖z‖ := by rw [hzM]; simp [hMdef]
  have hb : ‖b‖ ≤ ‖z‖ := by rw [hzM]; simp [hMdef]
  have hc : ‖c‖ ≤ ‖z‖ := by rw [hzM]; simp [hMdef]
  have hd : ‖d‖ ≤ ‖z‖ := by rw [hzM]; simp [hMdef]
  have key : ∀ w : ℚ_[3], ‖w‖ ≤ ‖z‖ → ‖w / z‖ ≤ 1 := by
    intro w hw; rw [norm_div, div_le_one hzpos]; exact hw
  have he : ‖1 / (9 * z ^ 2)‖ ≤ 1 := by
    rw [norm_div, norm_mul, norm_pow, norm_nine, norm_one, div_le_one (by positivity)]
    nlinarith
  let a' : ℤ_[3] := ⟨a / z, key a ha⟩
  let b' : ℤ_[3] := ⟨b / z, key b hb⟩
  let c' : ℤ_[3] := ⟨c / z, key c hc⟩
  let d' : ℤ_[3] := ⟨d / z, key d hd⟩
  let e : ℤ_[3] := ⟨1 / (9 * z ^ 2), he⟩
  have heq : a' ^ 2 - 2 * b' ^ 2 - 3 * c' ^ 2 + 6 * d' ^ 2 = 9 * e := by
    apply PadicInt.ext
    simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow]
    show (a / z) ^ 2 - ((2:ℤ_[3]):ℚ_[3]) * (b / z) ^ 2 - ((3:ℤ_[3]):ℚ_[3]) * (c / z) ^ 2
      + ((6:ℤ_[3]):ℚ_[3]) * (d / z) ^ 2 = ((9:ℤ_[3]):ℚ_[3]) * (1 / (9 * z ^ 2))
    have h2 : ((2:ℤ_[3]):ℚ_[3]) = 2 := rfl
    have h3 : ((3:ℤ_[3]):ℚ_[3]) = 3 := rfl
    have h6 : ((6:ℤ_[3]):ℚ_[3]) = 6 := rfl
    have h9 : ((9:ℤ_[3]):ℚ_[3]) = 9 := rfl
    rw [h2, h3, h6, h9]
    field_simp
    linear_combination h
  obtain ⟨ra, rb, rc, rd⟩ := L a' b' c' d' e heq
  have lt : ∀ w : ℚ_[3], ∀ hw : ‖w / z‖ ≤ 1,
      PadicInt.toZMod (⟨w / z, hw⟩ : ℤ_[3]) = 0 → ‖w‖ < ‖z‖ := by
    intro w hw hr
    have := ker_lt _ hr
    have this' : ‖w / z‖ < 1 := this
    rwa [norm_div, div_lt_one hzpos] at this'
  have := max_lt (max_lt (lt a _ ra) (lt b _ rb)) (max_lt (lt c _ rc) (lt d _ rd))
  rw [← hMdef, ← hzM] at this
  exact lt_irrefl _ this

lemma normeq (x : D) (hx : x ∈ unitary D) :
    x.re ^ 2 - 2 * x.imI ^ 2 - 3 * x.imJ ^ 2 + 6 * x.imK ^ 2 = 1 := by
  have := congrArg QuaternionAlgebra.re (Unitary.star_mul_self_of_mem hx)
  simp [QuaternionAlgebra.re_mul] at this
  linear_combination this

lemma integ (x : D) (hx : x ∈ unitary D) :
    ‖x.re‖ ≤ 1 ∧ ‖x.imI‖ ≤ 1 ∧ ‖x.imJ‖ ≤ 1 ∧ ‖x.imK‖ ≤ 1 :=
  integral _ _ _ _ (normeq x hx)

noncomputable def lift (z : ℚ_[3]) : ℤ_[3] := if h : ‖z‖ ≤ 1 then ⟨z, h⟩ else 0

lemma coe_lift (z : ℚ_[3]) (h : ‖z‖ ≤ 1) : ((lift z : ℤ_[3]) : ℚ_[3]) = z := by
  have e : lift z = (⟨z, h⟩ : ℤ_[3]) := dif_pos h
  rw [e]

noncomputable def chi (x : unitary D) : ZMod 3 :=
  PadicInt.toZMod (lift x.1.re) ^ 2 - PadicInt.toZMod (lift x.1.imI) ^ 2

lemma rel (x : unitary D) :
    PadicInt.toZMod (lift x.1.re) ^ 2 - 2 * PadicInt.toZMod (lift x.1.imI) ^ 2 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := integ x.1 x.2
  have e : lift x.1.re ^ 2 - 2 * lift x.1.imI ^ 2 - 3 * lift x.1.imJ ^ 2
      + 6 * lift x.1.imK ^ 2 = 1 := by
    apply PadicInt.ext
    simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
      coe_lift _ h1, coe_lift _ h2, coe_lift _ h3, coe_lift _ h4]
    exact normeq x.1 x.2
  have := congrArg PadicInt.toZMod e
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, z3, z6, zero_mul,
    sub_zero, add_zero] at this
  exact this

lemma mul_re (x y : unitary D) : lift (x * y).1.re = lift x.1.re * lift y.1.re
    + 2 * lift x.1.imI * lift y.1.imI + 3 * lift x.1.imJ * lift y.1.imJ
    - 6 * lift x.1.imK * lift y.1.imK := by
  obtain ⟨h1, h2, h3, h4⟩ := integ x.1 x.2
  obtain ⟨k1, k2, k3, k4⟩ := integ y.1 y.2
  obtain ⟨m1, -, -, -⟩ := integ (x * y).1 (x * y).2
  apply PadicInt.ext
  simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul,
    coe_lift _ h1, coe_lift _ h2, coe_lift _ h3, coe_lift _ h4,
    coe_lift _ k1, coe_lift _ k2, coe_lift _ k3, coe_lift _ k4, coe_lift _ m1]
  have c2 : ((2:ℤ_[3]):ℚ_[3]) = 2 := rfl
  have c3 : ((3:ℤ_[3]):ℚ_[3]) = 3 := rfl
  have c6 : ((6:ℤ_[3]):ℚ_[3]) = 6 := rfl
  rw [c2, c3, c6]
  have : ((x * y : unitary D) : D).re = (x:D).re * (y:D).re + 2 * (x:D).imI * (y:D).imI
      + 3 * (x:D).imJ * (y:D).imJ + 0 * 3 * (x:D).imJ * (y:D).imK
      - 2 * 3 * (x:D).imK * (y:D).imK := rfl
  rw [this]
  ring

lemma mul_imI (x y : unitary D) : lift (x * y).1.imI = lift x.1.re * lift y.1.imI
    + lift x.1.imI * lift y.1.re
    - 3 * (lift x.1.imJ * lift y.1.imK - lift x.1.imK * lift y.1.imJ) := by
  obtain ⟨h1, h2, h3, h4⟩ := integ x.1 x.2
  obtain ⟨k1, k2, k3, k4⟩ := integ y.1 y.2
  obtain ⟨-, m2, -, -⟩ := integ (x * y).1 (x * y).2
  apply PadicInt.ext
  simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul,
    coe_lift _ h1, coe_lift _ h2, coe_lift _ h3, coe_lift _ h4,
    coe_lift _ k1, coe_lift _ k2, coe_lift _ k3, coe_lift _ k4, coe_lift _ m2]
  have c3 : ((3:ℤ_[3]):ℚ_[3]) = 3 := rfl
  rw [c3]
  have : ((x * y : unitary D) : D).imI = (x:D).re * (y:D).imI + (x:D).imI * (y:D).re
      + 0 * (x:D).imI * (y:D).imI - 3 * (x:D).imJ * (y:D).imK
      + 3 * (x:D).imK * (y:D).imJ := rfl
  rw [this]
  ring

lemma chi_mul (x y : unitary D) : chi (x * y) = chi x * chi y := by
  unfold chi
  rw [mul_re, mul_imI]
  simp only [map_sub, map_add, map_mul, map_ofNat, z3, z6, zero_mul, sub_zero, add_zero]
  exact zm2 _ _ _ _ (rel x) (rel y)

lemma lift_nat (n : ℕ) : lift (n : ℚ_[3]) = (n : ℤ_[3]) := by
  apply PadicInt.ext
  rw [coe_lift _ (Padic.norm_int_le_one (n : ℤ) |> fun h => by simpa using h)]
  rfl

lemma chi_one : chi 1 = 1 := by
  unfold chi
  have h1 : (1 : unitary D).1.re = ((1:ℕ) : ℚ_[3]) := by simp
  have h2 : (1 : unitary D).1.imI = ((0:ℕ) : ℚ_[3]) := by simp
  rw [h1, h2, lift_nat, lift_nat]
  simp

noncomputable def chiHom : unitary D →* ZMod 3 where
  toFun := chi
  map_one' := chi_one
  map_mul' := chi_mul

noncomputable def g0 : D := ⟨3, 2, 0, 0⟩

lemma g0_mem : g0 ∈ unitary D := by
  rw [Unitary.mem_iff]
  constructor <;> ext <;> simp [g0] <;> norm_num

end OMA.P163339

open OMA.P163339 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163339.main) := by
  intro hP
  have hk := Abelianization.commutator_subset_ker chiHom.toHomUnits
  rw [hP.commutator_eq_top] at hk
  have hmem : (⟨g0, g0_mem⟩ : unitary OMA.S_mo_163339.D) ∈ chiHom.toHomUnits.ker :=
    hk (Subgroup.mem_top _)
  rw [MonoidHom.mem_ker] at hmem
  have hv := congrArg Units.val hmem
  simp only [MonoidHom.coe_toHomUnits, Units.val_one] at hv
  change chi ⟨g0, g0_mem⟩ = 1 at hv
  unfold chi at hv
  have h1 : (⟨g0, g0_mem⟩ : unitary OMA.S_mo_163339.D).1.re = ((3:ℕ) : ℚ_[3]) := by
    simp [g0]
  have h2 : (⟨g0, g0_mem⟩ : unitary OMA.S_mo_163339.D).1.imI = ((2:ℕ) : ℚ_[3]) := by
    simp [g0]
  rw [h1, h2, lift_nat, lift_nat, map_natCast, map_natCast] at hv
  revert hv
  decide
