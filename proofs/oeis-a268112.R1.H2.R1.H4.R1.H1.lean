import OMAReductions.R_oeis_a268112_R1_H2_R1_H4_R1
import Mathlib

/-
Finite 638-node 11-adic tree certificate for Boyd J_11 (depth <= 29, max v_11 = 3):
expresses H(11*n + r) = H(n)/11 + S_rat n + R_rat n r, reduces S_rat and R_rat
modulo 11^M (M <= 32) via geometric series + Stirling-falling-factorial power sums,
and verifies all 638 nodes and non-J_11 branch rejections with decide +kernel.
-/

open Finset OMA.S_oeis_a268112 OMA.R_oeis_a268112_R1_H2_R1_H4_R1

private lemma eleven_prime : Nat.Prime 11 := by decide

private lemma not_dvd_pow_eleven {d : ℕ} (hd : ¬ 11 ∣ d) (M : ℕ) :
    Nat.Coprime d (11 ^ M) :=
  (eleven_prime.coprime_iff_not_dvd.mpr hd).symm.pow_right M

private def ratMod (M : ℕ) (x : ℚ) : ZMod (11 ^ M) :=
  (x.num : ZMod (11 ^ M)) * ((x.den : ZMod (11 ^ M)))⁻¹

private lemma ratMod_eq_of_div {M : ℕ} {x : ℚ} (hx : ¬ 11 ∣ x.den)
    {a : ℤ} {d : ℕ} (hd : ¬ 11 ∣ d) (hxeq : x = (a : ℚ) / (d : ℚ)) :
    ratMod M x = (a : ZMod (11 ^ M)) * ((d : ZMod (11 ^ M)))⁻¹ := by
  have hd0 : d ≠ 0 := fun h => hd (by rw [h]; simp)
  have hx0 : x.den ≠ 0 := x.den_nz
  have hq : (x.num : ℚ) / (x.den : ℚ) = (a : ℚ) / (d : ℚ) := by
    rw [Rat.num_div_den, hxeq]
  have hz : x.num * (d : ℤ) = a * (x.den : ℤ) := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast hx0) (by exact_mod_cast hd0)).mp hq
  have hzm : (x.num : ZMod (11 ^ M)) * (d : ZMod (11 ^ M)) =
      (a : ZMod (11 ^ M)) * (x.den : ZMod (11 ^ M)) := by
    have := congrArg (Int.cast (R := ZMod (11 ^ M))) hz
    simpa using this
  have hcx : (x.den : ZMod (11 ^ M)) * ((x.den : ZMod (11 ^ M)))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one x.den (not_dvd_pow_eleven hx M)
  have hcd : (d : ZMod (11 ^ M)) * ((d : ZMod (11 ^ M)))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one d (not_dvd_pow_eleven hd M)
  calc ratMod M x = (x.num : ZMod (11 ^ M)) * ((x.den : ZMod (11 ^ M)))⁻¹ := rfl
    _ = (x.num : ZMod (11 ^ M)) * ((d : ZMod (11 ^ M)) * ((d : ZMod (11 ^ M)))⁻¹) *
          ((x.den : ZMod (11 ^ M)))⁻¹ := by rw [hcd, mul_one]
    _ = ((x.num : ZMod (11 ^ M)) * (d : ZMod (11 ^ M))) *
          ((d : ZMod (11 ^ M)))⁻¹ * ((x.den : ZMod (11 ^ M)))⁻¹ := by ring
    _ = ((a : ZMod (11 ^ M)) * (x.den : ZMod (11 ^ M))) *
          ((d : ZMod (11 ^ M)))⁻¹ * ((x.den : ZMod (11 ^ M)))⁻¹ := by rw [hzm]
    _ = (a : ZMod (11 ^ M)) * ((x.den : ZMod (11 ^ M)) * ((x.den : ZMod (11 ^ M)))⁻¹) *
          ((d : ZMod (11 ^ M)))⁻¹ := by ring
    _ = (a : ZMod (11 ^ M)) * ((d : ZMod (11 ^ M)))⁻¹ := by rw [hcx, mul_one]

private lemma ratMod_add {M : ℕ} {x y : ℚ} (hx : ¬ 11 ∣ x.den) (hy : ¬ 11 ∣ y.den) :
    ¬ 11 ∣ (x + y).den ∧ ratMod M (x + y) = ratMod M x + ratMod M y := by
  have hmul : ¬ 11 ∣ x.den * y.den := eleven_prime.not_dvd_mul hx hy
  have hden : ¬ 11 ∣ (x + y).den := fun h => hmul (dvd_trans h (Rat.add_den_dvd x y))
  refine ⟨hden, ?_⟩
  have hx0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have hxy : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hx0, hy0]
  rw [ratMod_eq_of_div hden hmul hxy]
  have hcx : (x.den : ZMod (11 ^ M)) * ((x.den : ZMod (11 ^ M)))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one x.den (not_dvd_pow_eleven hx M)
  have hcy : (y.den : ZMod (11 ^ M)) * ((y.den : ZMod (11 ^ M)))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one y.den (not_dvd_pow_eleven hy M)
  have hinv : (((x.den * y.den : ℕ) : ZMod (11 ^ M)))⁻¹ =
      ((x.den : ZMod (11 ^ M)))⁻¹ * ((y.den : ZMod (11 ^ M)))⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    push_cast
    calc ((x.den : ZMod (11 ^ M)) * (y.den : ZMod (11 ^ M))) *
            (((x.den : ZMod (11 ^ M)))⁻¹ * ((y.den : ZMod (11 ^ M)))⁻¹)
        = ((x.den : ZMod _) * ((x.den : ZMod _))⁻¹) *
            ((y.den : ZMod _) * ((y.den : ZMod _))⁻¹) := by ring
      _ = 1 := by rw [hcx, hcy, mul_one]
  rw [hinv]
  push_cast
  calc ((x.num : ZMod _) * (y.den : ZMod _) + (y.num : ZMod _) * (x.den : ZMod _)) *
          (((x.den : ZMod _))⁻¹ * ((y.den : ZMod _))⁻¹)
      = (x.num : ZMod _) * ((x.den : ZMod _))⁻¹ * ((y.den : ZMod _) * ((y.den : ZMod _))⁻¹) +
          (y.num : ZMod _) * ((y.den : ZMod _))⁻¹ * ((x.den : ZMod _) * ((x.den : ZMod _))⁻¹) := by
          ring
    _ = ratMod M x + ratMod M y := by rw [hcx, hcy, mul_one, mul_one]; rfl

private lemma ratMod_sum {M : ℕ} {α : Type*} (s : Finset α) (f : α → ℚ)
    (hf : ∀ i ∈ s, ¬ 11 ∣ (f i).den) :
    ¬ 11 ∣ (∑ i ∈ s, f i).den ∧ ratMod M (∑ i ∈ s, f i) = ∑ i ∈ s, ratMod M (f i) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp [ratMod, eleven_prime.not_dvd_one]
  · intro a t hat ih hf
    have ha : ¬ 11 ∣ (f a).den := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, ¬ 11 ∣ (f i).den := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨ht_den, ht_mod⟩ := ih ht
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    obtain ⟨hs_den, hs_mod⟩ := ratMod_add (M := M) ha ht_den
    exact ⟨hs_den, by rw [hs_mod, ht_mod]⟩

private lemma ratMod_inv_nat {M d : ℕ} (hd : ¬ 11 ∣ d) :
    ¬ 11 ∣ ((1 : ℚ) / (d : ℚ)).den ∧ ratMod M ((1 : ℚ) / (d : ℚ)) = ((d : ZMod (11 ^ M)))⁻¹ := by
  have hd0 : d ≠ 0 := fun h => hd (by rw [h]; simp)
  let r : ℚ := ⟨1, d, hd0, Nat.coprime_one_left d⟩
  have hr : r = (1 : ℚ) / (d : ℚ) := by rw [← Rat.num_div_den r]; rfl
  have hden : ¬ 11 ∣ ((1 : ℚ) / (d : ℚ)).den := by rw [← hr]; exact hd
  refine ⟨hden, ?_⟩
  have h := ratMod_eq_of_div (M := M) hden hd (a := 1) (d := d) (by push_cast; rfl)
  simpa using h

private lemma dvd_num_iff_dvd_val {M e : ℕ} (_he : 1 ≤ e) (heM : e ≤ M)
    {x : ℚ} (hx : ¬ 11 ∣ x.den) :
    (11 : ℤ) ^ e ∣ x.num ↔ 11 ^ e ∣ (ratMod M x).val := by
  have : NeZero (11 ^ M) := ⟨pow_ne_zero M (by decide)⟩
  let z := ratMod M x
  have hcx : (x.den : ZMod (11 ^ M)) * ((x.den : ZMod (11 ^ M)))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one x.den (not_dvd_pow_eleven hx M)
  have hzm : ((z.val : ℤ) : ZMod (11 ^ M)) * (x.den : ZMod (11 ^ M)) =
      (x.num : ZMod (11 ^ M)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val z]
    dsimp [z, ratMod]
    rw [mul_assoc, mul_comm ((x.den : ZMod (11 ^ M)))⁻¹, hcx, mul_one]
  have hz0 : (((z.val : ℤ) * (x.den : ℤ) - x.num : ℤ) : ZMod (11 ^ M)) = 0 := by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [← Int.cast_natCast z.val, hzm, sub_self]
  have hM_dvd : ((11 ^ M : ℕ) : ℤ) ∣ (z.val : ℤ) * (x.den : ℤ) - x.num :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz0
  have he_dvd : (11 : ℤ) ^ e ∣ (z.val : ℤ) * (x.den : ℤ) - x.num :=
    dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 11 heM) hM_dvd
  have hcop : IsCoprime ((11 : ℤ) ^ e) (x.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using (not_dvd_pow_eleven hx e).symm)
  have hiff : (11 : ℤ) ^ e ∣ x.num ↔ (11 : ℤ) ^ e ∣ (z.val : ℤ) * (x.den : ℤ) := by
    obtain ⟨w, hw⟩ := he_dvd
    constructor
    · intro h1; exact ⟨w + x.num / (11 : ℤ) ^ e, by
        obtain ⟨q, hq⟩ := h1
        rw [hq] at hw ⊢
        rw [Int.mul_ediv_cancel_left q (pow_ne_zero e (by decide))]
        linarith⟩
    · intro h2; exact ⟨(z.val : ℤ) * (x.den : ℤ) / (11 : ℤ) ^ e - w, by
        obtain ⟨q, hq⟩ := h2
        rw [hq] at hw ⊢
        rw [Int.mul_ediv_cancel_left q (pow_ne_zero e (by decide))]
        linarith⟩
  have hmul_iff : (11 : ℤ) ^ e ∣ (z.val : ℤ) * (x.den : ℤ) ↔ (11 : ℤ) ^ e ∣ (z.val : ℤ) :=
    ⟨fun h => hcop.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩
  rw [hiff, hmul_iff]
  exact Int.natCast_dvd_natCast

private lemma ratMod_div_eleven_of_val {M cM val : ℕ} (hcM : 1 ≤ cM) (hcMM : cM + 1 ≤ M)
    {x : ℚ} (hx : ¬ 11 ∣ x.den) (hval : (ratMod M x).val = val) (hval11 : 11 ∣ val) :
    ¬ 11 ∣ (x / 11).den ∧
      ratMod cM (x / 11) = ((val / 11 : ℕ) : ZMod (11 ^ cM)) := by
  have : NeZero (11 ^ M) := ⟨pow_ne_zero M (by decide)⟩
  have : NeZero (11 ^ cM) := ⟨pow_ne_zero cM (by decide)⟩
  have hdvd : (11 : ℤ) ∣ x.num :=
    (dvd_num_iff_dvd_val (M := M) (e := 1) le_rfl (by omega) hx).mpr (hval ▸ hval11)
  obtain ⟨q, hq⟩ := hdvd
  have hx0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxdiv : x / 11 = (q : ℚ) / (x.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, hq]
    push_cast
    ring
  have hmul_den : (x / 11).num * (x.den : ℤ) = q * ((x / 11).den : ℤ) := by
    have h0 : ((x / 11).den : ℚ) ≠ 0 := by exact_mod_cast (x / 11).den_nz
    have h1 : ((x / 11).num : ℚ) / ((x / 11).den : ℚ) = (q : ℚ) / (x.den : ℚ) := by
      rw [Rat.num_div_den, hxdiv]
    exact_mod_cast (div_eq_div_iff h0 hx0).mp h1
  have hden_dvd : (x / 11).den ∣ x.den := by
    have hcop : Nat.Coprime (x / 11).den (x / 11).num.natAbs := (x / 11).reduced.symm
    have hd1 : ((x / 11).den : ℤ) ∣ (x / 11).num * (x.den : ℤ) := by
      rw [hmul_den]; exact dvd_mul_left _ _
    have hd2 : (x / 11).den ∣ (x / 11).num.natAbs * x.den := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd1
    exact hcop.dvd_of_dvd_mul_left hd2
  have hden11 : ¬ 11 ∣ (x / 11).den := fun h => hx (dvd_trans h hden_dvd)
  refine ⟨hden11, ?_⟩
  have hcx1 : (x.den : ZMod (11 ^ M)) * ((x.den : ZMod (11 ^ M)))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one x.den (not_dvd_pow_eleven hx M)
  have hzm1 : ((val : ℤ) : ZMod (11 ^ M)) * (x.den : ZMod (11 ^ M)) =
      (x.num : ZMod (11 ^ M)) := by
    rw [Int.cast_natCast, ← hval, ZMod.natCast_zmod_val, ratMod, mul_assoc]
    rw [mul_comm ((x.den : ZMod (11 ^ M)))⁻¹ (x.den : ZMod (11 ^ M)), hcx1, mul_one]
  have hdvd_M : (11 : ℤ) ^ M ∣ (val : ℤ) * (x.den : ℤ) - 11 * q := by
    rw [← hq]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [← Int.cast_natCast val, hzm1, sub_self]
  have hdvd_cM1 : (11 : ℤ) ^ (cM + 1) ∣ (val : ℤ) * (x.den : ℤ) - 11 * q :=
    dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 11 hcMM) hdvd_M
  have hv11 : (val : ℤ) = 11 * ((val / 11 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hval11).symm
  have hdvd_cM : (11 : ℤ) ^ cM ∣ ((val / 11 : ℕ) : ℤ) * (x.den : ℤ) - q := by
    have hmul11 : (11 : ℤ) * (11 : ℤ) ^ cM ∣
        (11 : ℤ) * (((val / 11 : ℕ) : ℤ) * (x.den : ℤ) - q) := by
      rw [← pow_succ']
      calc (11 : ℤ) ^ (cM + 1) ∣ (val : ℤ) * (x.den : ℤ) - 11 * q := hdvd_cM1
        _ = (11 : ℤ) * (((val / 11 : ℕ) : ℤ) * (x.den : ℤ) - q) := by rw [hv11]; ring
    exact (Int.mul_dvd_mul_iff_left (by decide)).mp hmul11
  have hzm : ((val / 11 : ℕ) : ZMod (11 ^ cM)) * (x.den : ZMod (11 ^ cM)) =
      (q : ZMod (11 ^ cM)) := by
    have h0 : ((((val / 11 : ℕ) : ℤ) * (x.den : ℤ) - q : ℤ) : ZMod (11 ^ cM)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_cM
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h0
    exact sub_eq_zero.mp h0
  have hcx : (x.den : ZMod (11 ^ cM)) * ((x.den : ZMod (11 ^ cM)))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one x.den (not_dvd_pow_eleven hx cM)
  rw [ratMod_eq_of_div hden11 hx hxdiv]
  calc (q : ZMod (11 ^ cM)) * ((x.den : ZMod (11 ^ cM)))⁻¹
      = (((val / 11 : ℕ) : ZMod (11 ^ cM)) * (x.den : ZMod (11 ^ cM))) *
          ((x.den : ZMod (11 ^ cM)))⁻¹ := by
          rw [← hzm]
    _ = ((val / 11 : ℕ) : ZMod (11 ^ cM)) := by rw [mul_assoc, hcx, mul_one]

private def inv11 : ℕ → ℕ
  | 1 => 1
  | 2 => 1055688837267627642772807627104961
  | 3 => 1407585116356836857030410169473281
  | 4 => 1583533255901441464159211440657441
  | 5 => 1689102139628204228436492203367937
  | 6 => 1759481395446046071288012711841601
  | 7 => 904876146229395122376692251804252
  | 8 => 1847455465218348374852413347433681
  | 9 => 469195038785612285676803389824427
  | 10 => 1900239907081729756991053728788929
  | _ => 0

private lemma inv11_mul_ok :
    (List.range 10).all (fun k => ((k + 1) * inv11 (k + 1)) % 11 ^ 32 == 1) = true := by
  decide +kernel

private lemma inv11_zmod {M i : ℕ} (_hM : 1 ≤ M) (hM32 : M ≤ 32)
    (hi1 : 1 ≤ i) (hi10 : i ≤ 10) :
    (i : ZMod (11 ^ M)) * (inv11 i : ZMod (11 ^ M)) = 1 := by
  have hk : i - 1 ∈ List.range 10 := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp inv11_mul_ok (i - 1) hk
  simp only [beq_iff_eq] at hrow
  have hi_eq : i - 1 + 1 = i := by omega
  rw [hi_eq] at hrow
  have hge : 1 ≤ i * inv11 i := by
    by_contra h0
    have hz : i * inv11 i = 0 := by omega
    rw [hz] at hrow
    norm_num at hrow
  have hdvd32 : 11 ^ 32 ∣ i * inv11 i - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hdvdM : (11 : ℤ) ^ M ∣ ((i * inv11 i : ℕ) : ℤ) - 1 := by
    have hd1 : 11 ^ M ∣ i * inv11 i - 1 := dvd_trans (Nat.pow_dvd_pow 11 hM32) hdvd32
    obtain ⟨w, hw⟩ := hd1
    exact ⟨(w : ℤ), by exact_mod_cast (by omega : i * inv11 i - 1 = 11 ^ M * w)⟩
  have hzm : ((i * inv11 i : ℕ) : ZMod (11 ^ M)) - 1 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdM
    simpa [Int.cast_sub, Int.cast_natCast, Int.cast_one] using h0
  rw [Nat.cast_mul] at hzm
  exact sub_eq_zero.mp hzm

private lemma geom_inv_zmod {M b i : ℕ} (hM : 1 ≤ M) (hM32 : M ≤ 32)
    (hi1 : 1 ≤ i) (hi10 : i ≤ 10) :
    (((11 * b + i : ℕ) : ZMod (11 ^ M)))⁻¹ =
      ∑ t ∈ Finset.range M,
        (-11 : ZMod (11 ^ M)) ^ t * (b : ZMod (11 ^ M)) ^ t *
          (inv11 i : ZMod (11 ^ M)) ^ (t + 1) := by
  apply ZMod.inv_eq_of_mul_eq_one
  have hi_u : (i : ZMod (11 ^ M)) * (inv11 i : ZMod (11 ^ M)) = 1 :=
    inv11_zmod hM hM32 hi1 hi10
  let r : ZMod (11 ^ M) := (-11 : ZMod (11 ^ M)) * (b : ZMod (11 ^ M)) * (inv11 i : ZMod (11 ^ M))
  have hrM : r ^ M = 0 := by
    dsimp [r]
    have h11pow : (11 : ZMod (11 ^ M)) ^ M = 0 := by
      rw [show (11 : ZMod (11 ^ M)) = ((11 : ℕ) : ZMod (11 ^ M)) by norm_num, ← Nat.cast_pow]
      exact ZMod.natCast_self (11 ^ M)
    rw [mul_pow, mul_pow, neg_pow, h11pow]
    simp
  have hsum : (1 - r) * ∑ t ∈ Finset.range M, r ^ t = 1 := by
    rw [mul_comm, geom_sum_mul_neg]
    simp [hrM]
  have hrhs : ∑ t ∈ Finset.range M,
        (-11 : ZMod (11 ^ M)) ^ t * (b : ZMod (11 ^ M)) ^ t *
          (inv11 i : ZMod (11 ^ M)) ^ (t + 1) =
      (inv11 i : ZMod (11 ^ M)) * ∑ t ∈ Finset.range M, r ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [r]
    ring
  rw [hrhs]
  push_cast
  calc ((11 : ZMod (11 ^ M)) * (b : ZMod (11 ^ M)) + (i : ZMod (11 ^ M))) *
          ((inv11 i : ZMod (11 ^ M)) * ∑ t ∈ Finset.range M, r ^ t)
      = ((i : ZMod _) * (inv11 i : ZMod _) -
          (-11 : ZMod _) * (b : ZMod _) * (inv11 i : ZMod _)) * ∑ t ∈ Finset.range M, r ^ t := by
          ring
    _ = (1 - r) * ∑ t ∈ Finset.range M, r ^ t := by rw [hi_u]
    _ = 1 := hsum

private def stirlingFact : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | t + 1, k + 1 => (k + 1) * (stirlingFact t k + stirlingFact t (k + 1))

private lemma stirlingFact_eq_zero_of_lt : ∀ {t k : ℕ}, t < k → stirlingFact t k = 0
  | 0, _ + 1, _ => rfl
  | t' + 1, k + 1, h => by
    have h1 : t' < k := by omega
    have h2 : t' < k + 1 := by omega
    simp [stirlingFact, stirlingFact_eq_zero_of_lt h1, stirlingFact_eq_zero_of_lt h2]

private lemma choose_mul_self (b k : ℕ) :
    b.choose k * b = (k + 1) * b.choose (k + 1) + k * b.choose k := by
  by_cases hkb : k ≤ b
  · have h1 : b.choose k * (b - k) = (k + 1) * b.choose (k + 1) := by
      have := Nat.choose_succ_right_eq b k
      linarith
    calc b.choose k * b = b.choose k * ((b - k) + k) := by rw [Nat.sub_add_cancel hkb]
      _ = b.choose k * (b - k) + k * b.choose k := by ring
      _ = (k + 1) * b.choose (k + 1) + k * b.choose k := by rw [h1]
  · have hb1 : b.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hb2 : b.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hb1, hb2]

private lemma pow_eq_sum_stirling_choose : ∀ t b : ℕ,
    b ^ t = ∑ k ∈ Finset.range (t + 1), stirlingFact t k * b.choose k
  | 0, b => by simp [stirlingFact]
  | t + 1, b => by
    rw [pow_succ, pow_eq_sum_stirling_choose t b, Finset.sum_mul]
    simp_rw [mul_assoc, choose_mul_self, mul_add, Finset.sum_add_distrib]
    let g : ℕ → ℕ := fun k => if k = 0 then 0 else k * stirlingFact t (k - 1)
    have hshift : ∑ x ∈ Finset.range (t + 1), stirlingFact t x * ((x + 1) * b.choose (x + 1)) =
        ∑ k ∈ Finset.range (t + 2), g k * b.choose k := by
      conv_rhs => rw [Finset.sum_range_succ']
      dsimp [g]
      simp only [if_pos rfl, if_neg (Nat.succ_ne_zero _), zero_mul, add_zero,
        Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hsecond : ∑ x ∈ Finset.range (t + 1), stirlingFact t x * (x * b.choose x) =
        ∑ k ∈ Finset.range (t + 2), k * stirlingFact t k * b.choose k := by
      rw [Finset.sum_range_succ (fun k => k * stirlingFact t k * b.choose k) (t + 1),
        stirlingFact_eq_zero_of_lt (Nat.lt_succ_self t)]
      simp only [mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hshift, hsecond, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases k with
    | zero => simp [stirlingFact, g]
    | succ k' =>
      simp only [stirlingFact, g, if_neg (Nat.succ_ne_zero k'), Nat.add_sub_cancel]
      ring

private lemma sum_range_choose : ∀ n k : ℕ,
    ∑ b ∈ Finset.range n, b.choose k = n.choose (k + 1)
  | 0, k => by simp
  | n + 1, k => by
    rw [Finset.sum_range_succ, sum_range_choose n k, Nat.choose_succ_succ n k]
    ring

private lemma sum_range_pow_eq (n t : ℕ) :
    ∑ b ∈ Finset.range n, b ^ t =
      ∑ k ∈ Finset.range (t + 1), stirlingFact t k * n.choose (k + 1) := by
  simp_rw [pow_eq_sum_stirling_choose t]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, sum_range_choose]

private def descMod (n : ℕ) : ℕ → ℕ → ℕ
  | 0, D => 1 % D
  | k + 1, D => (descMod n k D * ((n - k) % D)) % D

private lemma descMod_eq (n : ℕ) : ∀ k D : ℕ, descMod n k D = n.descFactorial k % D
  | 0, D => by simp [descMod]
  | k + 1, D => by
    rw [descMod, descMod_eq n k D, Nat.descFactorial_succ, Nat.mul_comm (n - k)]
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod]

private def chooseMod (n k M : ℕ) : ℕ :=
  descMod n (k + 1) (11 ^ M * (k + 1).factorial) / (k + 1).factorial

private lemma chooseMod_zmod (n k M : ℕ) :
    (chooseMod n k M : ZMod (11 ^ M)) = (n.choose (k + 1) : ZMod (11 ^ M)) := by
  dsimp [chooseMod]
  rw [descMod_eq]
  have hfact : (k + 1).factorial * n.choose (k + 1) = n.descFactorial (k + 1) :=
    (Nat.descFactorial_eq_factorial_mul_choose n (k + 1)).symm
  have hpos : 0 < (k + 1).factorial := Nat.factorial_pos (k + 1)
  let B := 11 ^ M
  let F := (k + 1).factorial
  let a := n.descFactorial (k + 1)
  have hdiv : a = (B * F) * (a / (B * F)) + a % (B * F) := (Nat.div_add_mod a (B * F)).symm
  have hdvd_a : F ∣ a := ⟨n.choose (k + 1), hfact.symm⟩
  have hdvd_r : F ∣ a % (B * F) := by
    have h1 : F ∣ (B * F) * (a / (B * F)) := dvd_mul_of_dvd_left (dvd_mul_left F B) _
    exact (Nat.dvd_add_right h1).mp (hdiv ▸ hdvd_a)
  have hq : a = F * (B * (a / (B * F)) + (a % (B * F)) / F) := by
    calc a = (B * F) * (a / (B * F)) + a % (B * F) := hdiv
      _ = F * (B * (a / (B * F))) + F * ((a % (B * F)) / F) := by
        rw [Nat.mul_div_cancel' hdvd_r]; ring
      _ = F * (B * (a / (B * F)) + (a % (B * F)) / F) := by ring
  have hch : n.choose (k + 1) = B * (a / (B * F)) + (a % (B * F)) / F :=
    Nat.eq_of_mul_eq_mul_left hpos (hfact.trans hq)
  rw [hch]
  push_cast [B]
  rw [show (11 : ZMod (11 ^ M)) ^ M = ((11 ^ M : ℕ) : ZMod (11 ^ M)) by push_cast; rfl,
    ZMod.natCast_self, zero_mul, zero_add]

private def getD (xs : List ℕ) (k : ℕ) : ℕ :=
  match xs, k with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs', k' + 1 => getD xs' k'

private lemma getD_eq_getElem : ∀ (xs : List ℕ) (j : ℕ) (hj : j < xs.length), getD xs j = xs[j]
  | [], _j, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs', j' + 1, hj => getD_eq_getElem xs' j' (Nat.lt_of_succ_lt_succ hj)

private lemma getD_map_range (f : ℕ → ℕ) : ∀ (n k : ℕ), k < n →
    getD ((List.range n).map f) k = f k := by
  intro n k hk
  rw [getD_eq_getElem ((List.range n).map f) k (by simpa using hk)]
  simp [List.getElem_map, List.getElem_range]

private lemma sum_map_range (f : ℕ → ℕ) : ∀ n : ℕ,
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, sum_map_range f n, Finset.sum_range_succ]

private lemma sum_map_range' (f : ℕ → ℕ) : ∀ len start : ℕ,
    ((List.range' start len).map f).sum = ∑ i ∈ Finset.range len, f (start + i)
  | 0, _ => by simp
  | len' + 1, start => by
    simp only [List.range', List.map_cons, List.sum_cons, Finset.sum_range_succ']
    rw [sum_map_range' f len' (start + 1)]
    simp only [add_zero]
    rw [add_comm (f start)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; omega

private def sumPowFromChs (chs : List ℕ) (M t : ℕ) : ℕ :=
  ((List.range (t + 1)).map fun k => stirlingFact t k * getD chs k).sum % 11 ^ M

private lemma sumPowFromChs_zmod (n M t : ℕ) (ht : t < M) :
    (sumPowFromChs ((List.range M).map fun k => chooseMod n k M) M t : ZMod (11 ^ M)) =
      ∑ b ∈ Finset.range n, (b : ZMod (11 ^ M)) ^ t := by
  dsimp [sumPowFromChs]
  rw [ZMod.natCast_mod, sum_map_range]
  have hsum : ∑ k ∈ Finset.range (t + 1),
        stirlingFact t k * getD ((List.range M).map fun k => chooseMod n k M) k =
      ∑ k ∈ Finset.range (t + 1), stirlingFact t k * chooseMod n k M := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkt : k < t + 1 := Finset.mem_range.mp hk
    rw [getD_map_range (fun k => chooseMod n k M) M k (by omega)]
  rw [hsum]
  push_cast
  have hpow : (∑ b ∈ Finset.range n, (b : ZMod (11 ^ M)) ^ t) =
      ((∑ b ∈ Finset.range n, b ^ t : ℕ) : ZMod (11 ^ M)) := by push_cast; rfl
  rw [hpow, sum_range_pow_eq]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chooseMod_zmod]

private def geomAcc (mod step u : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc % mod
  | t + 1, acc, cp, cu =>
    geomAcc mod step u t ((acc + cp * cu) % mod) ((cp * step) % mod) ((cu * u) % mod)

private lemma geomAcc_zmod (M step u : ℕ) : ∀ (k acc cp cu : ℕ),
    (geomAcc (11 ^ M) step u k acc cp cu : ZMod (11 ^ M)) =
      (acc : ZMod (11 ^ M)) + (cp : ZMod (11 ^ M)) * (cu : ZMod (11 ^ M)) *
        ∑ t ∈ Finset.range k, (step : ZMod (11 ^ M)) ^ t * (u : ZMod (11 ^ M)) ^ t
  | 0, acc, cp, cu => by simp [geomAcc, ZMod.natCast_mod]
  | k + 1, acc, cp, cu => by
    rw [geomAcc, geomAcc_zmod M step u k]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, Finset.sum_range_succ']
    rw [Finset.mul_sum]
    calc (acc : ZMod (11 ^ M)) + (cp : ZMod (11 ^ M)) * (cu : ZMod (11 ^ M)) +
          ∑ x ∈ Finset.range k, ((cp : ZMod (11 ^ M)) * (step : ZMod (11 ^ M))) *
            ((cu : ZMod (11 ^ M)) * (u : ZMod (11 ^ M))) *
            ((step : ZMod (11 ^ M)) ^ x * (u : ZMod (11 ^ M)) ^ x)
        = (acc : ZMod (11 ^ M)) + (cp : ZMod (11 ^ M)) * (cu : ZMod (11 ^ M)) +
          ∑ x ∈ Finset.range k, (cp : ZMod (11 ^ M)) * (cu : ZMod (11 ^ M)) *
            ((step : ZMod (11 ^ M)) ^ (x + 1) * (u : ZMod (11 ^ M)) ^ (x + 1)) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ = (acc : ZMod (11 ^ M)) + (cp : ZMod (11 ^ M)) * (cu : ZMod (11 ^ M)) *
          (∑ x ∈ Finset.range k, (step : ZMod (11 ^ M)) ^ (x + 1) * (u : ZMod (11 ^ M)) ^ (x + 1) +
            (step : ZMod (11 ^ M)) ^ 0 * (u : ZMod (11 ^ M)) ^ 0) := by
          simp only [pow_zero, mul_one]
          rw [mul_add, mul_one, ← Finset.mul_sum]
          ring

private def geomPowAcc (mod step u : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], acc, _, _ => acc % mod
  | p :: ps, acc, cp, cu =>
    geomPowAcc mod step u ps ((acc + (cp * p % mod) * cu) % mod)
      ((cp * step) % mod) ((cu * u) % mod)

private lemma geomPowAcc_zmod (M step u : ℕ) (f : ℕ → ℕ) : ∀ (len start acc cp cu : ℕ),
    (geomPowAcc (11 ^ M) step u ((List.range' start len).map f) acc cp cu : ZMod (11 ^ M)) =
      (acc : ZMod (11 ^ M)) +
        ∑ t ∈ Finset.range len,
          (cp : ZMod (11 ^ M)) * (step : ZMod (11 ^ M)) ^ t *
            (f (start + t) : ZMod (11 ^ M)) * (cu : ZMod (11 ^ M)) * (u : ZMod (11 ^ M)) ^ t
  | 0, _, acc, cp, cu => by simp [geomPowAcc, ZMod.natCast_mod]
  | len + 1, start, acc, cp, cu => by
    simp only [List.range', List.map_cons, geomPowAcc]
    rw [geomPowAcc_zmod M step u f len (start + 1)]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, Finset.sum_range_succ']
    calc (acc : ZMod (11 ^ M)) + (cp : ZMod (11 ^ M)) * (f start : ZMod (11 ^ M)) * (cu : ZMod (11 ^ M)) +
          ∑ x ∈ Finset.range len,
            ((cp : ZMod (11 ^ M)) * (step : ZMod (11 ^ M))) * (step : ZMod (11 ^ M)) ^ x *
              (f (start + 1 + x) : ZMod (11 ^ M)) *
              ((cu : ZMod (11 ^ M)) * (u : ZMod (11 ^ M))) * (u : ZMod (11 ^ M)) ^ x
        = (acc : ZMod (11 ^ M)) + (cp : ZMod (11 ^ M)) * (f start : ZMod (11 ^ M)) * (cu : ZMod (11 ^ M)) +
          ∑ x ∈ Finset.range len,
            (cp : ZMod (11 ^ M)) * (step : ZMod (11 ^ M)) ^ (x + 1) *
              (f (start + (x + 1)) : ZMod (11 ^ M)) *
              (cu : ZMod (11 ^ M)) * (u : ZMod (11 ^ M)) ^ (x + 1) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show start + 1 + x = start + (x + 1) by omega]
          ring
      _ = _ := by
          simp only [add_zero, pow_zero, mul_one]
          ring

private def S_nat (n M : ℕ) : ℕ :=
  if n = 0 then 0 else
  let mod := 11 ^ M
  let neg11 := if M ≤ 1 then 0 else mod - 11
  let chs := (List.range M).map fun k => chooseMod n k M
  let pows := (List.range M).map fun t => sumPowFromChs chs M t
  ((List.range' 1 10).map fun i =>
    geomPowAcc mod neg11 (inv11 i % mod) pows 0 1 (inv11 i % mod)).sum % mod

private def R_nat (n r M : ℕ) : ℕ :=
  let mod := 11 ^ M
  let neg11 := if M ≤ 1 then 0 else mod - 11
  let step := (neg11 * (n % mod)) % mod
  ((List.range' 1 r).map fun i =>
    geomAcc mod step (inv11 i % mod) M 0 1 (inv11 i % mod)).sum % mod

private def S_rat (n : ℕ) : ℚ :=
  ∑ b ∈ Finset.range n, ∑ i ∈ Finset.Icc (1 : ℕ) 10, (1 : ℚ) / ((11 : ℚ) * b + i)

private def R_rat (n r : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc (1 : ℕ) r, (1 : ℚ) / ((11 : ℚ) * n + i)

private lemma H_step (n r : ℕ) : H (11 * n + r) = H n / 11 + S_rat n + R_rat n r := by
  have hp := partial_block 11 n r
  have hf := full_blocks eleven_prime n
  have h11 : (11 : ℚ) ≠ 0 := by decide
  push_cast at hf
  rw [hp]
  have hdiv : H (11 * n) = H n / 11 + S_rat n := by
    apply mul_left_cancel₀ h11
    rw [hf, mul_add]
    dsimp [S_rat]
    field_simp [h11]
  rw [hdiv]
  dsimp [R_rat]

private lemma not_dvd_eleven_mul_add (b i : ℕ) (hi1 : 1 ≤ i) (hi10 : i ≤ 10) :
    ¬ 11 ∣ 11 * b + i := by
  intro h
  have hd : 11 ∣ i := (Nat.dvd_add_right (dvd_mul_right 11 b)).mp h
  have hle : 11 ≤ i := Nat.le_of_dvd hi1 hd
  omega

private lemma neg11_zmod (M : ℕ) :
    ((if M ≤ 1 then 0 else 11 ^ M - 11 : ℕ) : ZMod (11 ^ M)) = (-11 : ZMod (11 ^ M)) := by
  by_cases hM : M ≤ 1
  · simp only [hM, ↓reduceIte, Nat.cast_zero]
    have hM01 : M = 0 ∨ M = 1 := by omega
    rcases hM01 with rfl | rfl
    · simp; exact Subsingleton.elim _ _
    · change (0 : ZMod 11) = (-11 : ZMod 11)
      decide
  · simp only [hM, ↓reduceIte]
    have h11 : 11 ≤ 11 ^ M := by
      have : 11 ^ 1 ≤ 11 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    rw [Nat.cast_sub h11, ZMod.natCast_self (11 ^ M), zero_sub]
    simp

private lemma S_rat_mod {n M : ℕ} (hM : 1 ≤ M) (hM32 : M ≤ 32) :
    ¬ 11 ∣ (S_rat n).den ∧ ratMod M (S_rat n) = (S_nat n M : ZMod (11 ^ M)) := by
  have hinner : ∀ b ∈ Finset.range n,
      ¬ 11 ∣ (∑ i ∈ Finset.Icc (1 : ℕ) 10, (1 : ℚ) / ((11 : ℚ) * b + i)).den := by
    intro b _
    exact (ratMod_sum (M := M) (Finset.Icc (1 : ℕ) 10)
      (fun i : ℕ => (1 : ℚ) / ((11 : ℚ) * b + i)) fun i hi => by
      obtain ⟨hi1, hi10⟩ := Finset.mem_Icc.mp hi
      simpa [Nat.cast_add, Nat.cast_mul] using
        (ratMod_inv_nat (M := M) (not_dvd_eleven_mul_add b i hi1 hi10)).1).1
  have hden : ¬ 11 ∣ (S_rat n).den :=
    (ratMod_sum (M := M) (Finset.range n) _ hinner).1
  refine ⟨hden, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    rw [S_rat]
    simp [S_nat, ratMod]
  have hsum : ratMod M (S_rat n) =
      ∑ b ∈ Finset.range n, ∑ i ∈ Finset.Icc (1 : ℕ) 10, (((11 * b + i : ℕ) : ZMod (11 ^ M)))⁻¹ := by
    have hs := (ratMod_sum (M := M) (Finset.range n) _ hinner).2
    rw [S_rat, hs]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hi := ratMod_sum (M := M) (Finset.Icc (1 : ℕ) 10)
      (fun i : ℕ => (1 : ℚ) / ((11 : ℚ) * b + i)) fun i hi => by
        obtain ⟨hi1, hi10⟩ := Finset.mem_Icc.mp hi
        simpa [Nat.cast_add, Nat.cast_mul] using
          (ratMod_inv_nat (M := M) (not_dvd_eleven_mul_add b i hi1 hi10)).1
    rw [hi.2]
    refine Finset.sum_congr rfl fun i hi_mem => ?_
    obtain ⟨hi1, hi10⟩ := Finset.mem_Icc.mp hi_mem
    have h1 := (ratMod_inv_nat (M := M) (not_dvd_eleven_mul_add b i hi1 hi10)).2
    simpa [Nat.cast_add, Nat.cast_mul] using h1
  rw [hsum, Finset.sum_comm]
  have hgeom : ∑ i ∈ Finset.Icc (1 : ℕ) 10, ∑ b ∈ Finset.range n,
        (((11 * b + i : ℕ) : ZMod (11 ^ M)))⁻¹ =
      ∑ i ∈ Finset.Icc (1 : ℕ) 10, ∑ t ∈ Finset.range M,
        (-11 : ZMod (11 ^ M)) ^ t * (∑ b ∈ Finset.range n, (b : ZMod (11 ^ M)) ^ t) *
          (inv11 i : ZMod (11 ^ M)) ^ (t + 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi10⟩ := Finset.mem_Icc.mp hi
    simp_rw [geom_inv_zmod hM hM32 hi1 hi10]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    ring
  rw [hgeom]
  dsimp [S_nat]
  rw [if_neg hn0, ZMod.natCast_mod, sum_map_range']
  have hIcc : Finset.Icc (1 : ℕ) 10 =
      (Finset.range 10).map ⟨fun k : ℕ => 1 + k, add_right_injective 1⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    constructor
    · intro hx; refine ⟨x - 1, by omega, ?_⟩; change 1 + (x - 1) = x; omega
    · rintro ⟨k, hk, hk_eq⟩; change 1 + k = x at hk_eq; omega
  rw [hIcc, Finset.sum_map, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let chs := (List.range M).map fun k => chooseMod n k M
  let f : ℕ → ℕ := fun t => sumPowFromChs chs M t
  have hgp := geomPowAcc_zmod M (if M ≤ 1 then 0 else 11 ^ M - 11) (inv11 (1 + i) % 11 ^ M) f M 0 0 1 (inv11 (1 + i) % 11 ^ M)
  rw [← List.range_eq_range'] at hgp
  rw [hgp]
  simp only [Nat.cast_zero, zero_add, ZMod.natCast_mod, neg11_zmod, Nat.cast_one, one_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htM : t < M := Finset.mem_range.mp ht
  dsimp [f, chs]
  rw [sumPowFromChs_zmod n M t htM]
  ring

private lemma R_rat_mod {n r M : ℕ} (hM : 1 ≤ M) (hM32 : M ≤ 32) (hr : r < 11) :
    ¬ 11 ∣ (R_rat n r).den ∧ ratMod M (R_rat n r) = (R_nat n r M : ZMod (11 ^ M)) := by
  have hsum := ratMod_sum (M := M) (Finset.Icc (1 : ℕ) r)
    (fun i : ℕ => (1 : ℚ) / ((11 : ℚ) * n + i)) fun i hi => by
      obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
      simpa [Nat.cast_add, Nat.cast_mul] using
        (ratMod_inv_nat (M := M) (not_dvd_eleven_mul_add n i hi1 (by omega))).1
  refine ⟨hsum.1, ?_⟩
  rw [R_rat, hsum.2]
  have hrhs : ∑ i ∈ Finset.Icc (1 : ℕ) r, ratMod M ((1 : ℚ) / ((11 : ℚ) * n + i)) =
      ∑ i ∈ Finset.Icc (1 : ℕ) r, (((11 * n + i : ℕ) : ZMod (11 ^ M)))⁻¹ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
    simpa [Nat.cast_add, Nat.cast_mul] using
      (ratMod_inv_nat (M := M) (not_dvd_eleven_mul_add n i hi1 (by omega))).2
  rw [hrhs]
  dsimp [R_nat]
  rw [ZMod.natCast_mod, sum_map_range']
  have hIcc : Finset.Icc (1 : ℕ) r =
      (Finset.range r).map ⟨fun k : ℕ => 1 + k, add_right_injective 1⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    constructor
    · intro hx; refine ⟨x - 1, by omega, ?_⟩; change 1 + (x - 1) = x; omega
    · rintro ⟨k, hk, hk_eq⟩; change 1 + k = x at hk_eq; omega
  rw [hIcc, Finset.sum_map, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : (⟨fun k : ℕ => 1 + k, add_right_injective 1⟩ : ℕ ↪ ℕ) i = 1 + i := rfl
  rw [hid]
  have hir : i < r := Finset.mem_range.mp hi
  rw [geom_inv_zmod hM hM32 (by omega) (by omega)]
  have hga := geomAcc_zmod M ((if M ≤ 1 then 0 else 11 ^ M - 11) * (n % 11 ^ M) % 11 ^ M)
    (inv11 (1 + i) % 11 ^ M) M 0 1 (inv11 (1 + i) % 11 ^ M)
  rw [hga]
  simp only [Nat.cast_zero, zero_add, ZMod.natCast_mod, Nat.cast_mul, neg11_zmod,
    Nat.cast_one, one_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

private def hMod11 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 7 | 3 => 0 | 4 => 3 | 5 => 1
  | 6 => 3 | 7 => 0 | 8 => 7 | 9 => 1 | 10 => 0 | _ => 0

private lemma inv11_one_eq (b i : ℕ) (hi1 : 1 ≤ i) (hi10 : i ≤ 10) :
    (((11 * b + i : ℕ) : ZMod (11 ^ 1)))⁻¹ = (inv11 i : ZMod (11 ^ 1)) := by
  apply ZMod.inv_eq_of_mul_eq_one
  have h11 : ((11 * b + i : ℕ) : ZMod (11 ^ 1)) = (i : ZMod (11 ^ 1)) := by
    push_cast
    have : (11 : ZMod (11 ^ 1)) = 0 := by simpa using ZMod.natCast_self 11
    rw [this, zero_mul, zero_add]
  rw [h11]
  exact inv11_zmod le_rfl (by decide) hi1 hi10

private lemma S_rat_mod_one (n : ℕ) : ratMod 1 (S_rat n) = 0 := by
  have hinner : ∀ b ∈ Finset.range n,
      ¬ 11 ∣ (∑ i ∈ Finset.Icc (1 : ℕ) 10, (1 : ℚ) / ((11 : ℚ) * b + i)).den := by
    intro b _
    exact (ratMod_sum (M := 1) (Finset.Icc (1 : ℕ) 10)
      (fun i : ℕ => (1 : ℚ) / ((11 : ℚ) * b + i)) fun i hi => by
      obtain ⟨hi1, hi10⟩ := Finset.mem_Icc.mp hi
      simpa [Nat.cast_add, Nat.cast_mul] using
        (ratMod_inv_nat (M := 1) (not_dvd_eleven_mul_add b i hi1 hi10)).1).1
  have hs := (ratMod_sum (M := 1) (Finset.range n) _ hinner).2
  rw [S_rat, hs]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hi := ratMod_sum (M := 1) (Finset.Icc (1 : ℕ) 10)
    (fun i : ℕ => (1 : ℚ) / ((11 : ℚ) * b + i)) fun i hi => by
      obtain ⟨hi1, hi10⟩ := Finset.mem_Icc.mp hi
      simpa [Nat.cast_add, Nat.cast_mul] using
        (ratMod_inv_nat (M := 1) (not_dvd_eleven_mul_add b i hi1 hi10)).1
  rw [hi.2]
  have hsum : ∑ i ∈ Finset.Icc (1 : ℕ) 10, ratMod 1 ((1 : ℚ) / ((11 : ℚ) * b + i)) =
      ∑ i ∈ Finset.Icc (1 : ℕ) 10, (inv11 i : ZMod (11 ^ 1)) := by
    refine Finset.sum_congr rfl fun i hi_mem => ?_
    obtain ⟨hi1, hi10⟩ := Finset.mem_Icc.mp hi_mem
    rw [show (1 : ℚ) / ((11 : ℚ) * b + i) = (1 : ℚ) / (((11 * b + i : ℕ) : ℚ)) by push_cast; rfl]
    rw [(ratMod_inv_nat (M := 1) (not_dvd_eleven_mul_add b i hi1 hi10)).2]
    exact inv11_one_eq b i hi1 hi10
  rw [hsum]
  decide

private lemma R_rat_mod_one (n r : ℕ) (hr : r < 11) :
    ratMod 1 (R_rat n r) = (hMod11 r : ZMod (11 ^ 1)) := by
  have hi := ratMod_sum (M := 1) (Finset.Icc (1 : ℕ) r)
    (fun i : ℕ => (1 : ℚ) / ((11 : ℚ) * n + i)) fun i hi => by
      obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
      simpa [Nat.cast_add, Nat.cast_mul] using
        (ratMod_inv_nat (M := 1) (not_dvd_eleven_mul_add n i hi1 (by omega))).1
  rw [R_rat, hi.2]
  have hsum : ∑ i ∈ Finset.Icc (1 : ℕ) r, ratMod 1 ((1 : ℚ) / ((11 : ℚ) * n + i)) =
      ∑ i ∈ Finset.Icc (1 : ℕ) r, (inv11 i : ZMod (11 ^ 1)) := by
    refine Finset.sum_congr rfl fun i hi_mem => ?_
    obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi_mem
    rw [show (1 : ℚ) / ((11 : ℚ) * n + i) = (1 : ℚ) / (((11 * n + i : ℕ) : ℚ)) by push_cast; rfl]
    rw [(ratMod_inv_nat (M := 1) (not_dvd_eleven_mul_add n i hi1 (by omega))).2]
    exact inv11_one_eq n i hi1 (by omega)
  rw [hsum]
  interval_cases r <;> decide

private def stepValNat (M val_n n r : ℕ) : ℕ :=
  (val_n / 11 + S_nat n M + R_nat n r M) % 11 ^ M

private inductive CertNode where
  | mk (n M val : ℕ) (chs : List (ℕ × CertNode)) : CertNode

private def CertNode.n : CertNode → ℕ
  | CertNode.mk n _ _ _ => n

private def CertNode.M : CertNode → ℕ
  | CertNode.mk _ M _ _ => M

private def CertNode.val : CertNode → ℕ
  | CertNode.mk _ _ val _ => val

private def CertNode.chs : CertNode → List (ℕ × CertNode)
  | CertNode.mk _ _ _ chs => chs

private def getChild (r : ℕ) : List (ℕ × CertNode) → Option CertNode
  | [] => none
  | (r', ch) :: rest => if r' == r then some ch else getChild r rest

private lemma getChild_mem (r : ℕ) : ∀ (chs : List (ℕ × CertNode)) (ch : CertNode),
    getChild r chs = some ch → (r, ch) ∈ chs
  | [], _, h => by simp [getChild] at h
  | (r', ch') :: rest, ch, h => by
    dsimp [getChild] at h
    split_ifs at h with hr
    · have hr' : r' = r := beq_iff_eq.mp hr
      cases h
      subst hr'
      simp
    · exact List.mem_cons_of_mem _ (getChild_mem r rest ch h)

mutual
private def certCheck : CertNode → Bool
  | CertNode.mk n M val chs =>
    2 ≤ M && M ≤ 32 && val < 11 ^ M && val % 11 == 0 &&
    (n < 11 || (4 ≤ M && !(val % 11 ^ 4 == 0))) &&
    ((List.range 11).all fun r =>
      (getChild r chs).isSome || !((val / 11 + hMod11 r) % 11 == 0)) &&
    certCheckList n M val chs

private def certCheckList (n M val : ℕ) : List (ℕ × CertNode) → Bool
  | [] => true
  | (r, ch) :: rest =>
    r < 11 && ch.n == 11 * n + r && 1 ≤ ch.M && ch.M + 1 ≤ M &&
      ch.val == stepValNat ch.M val n r && certCheck ch && certCheckList n M val rest
end

private lemma certCheckList_mem (n M val : ℕ) :
    ∀ (chs : List (ℕ × CertNode)) (r : ℕ) (ch : CertNode),
      certCheckList n M val chs = true → (r, ch) ∈ chs →
      r < 11 ∧ ch.n = 11 * n + r ∧ 1 ≤ ch.M ∧ ch.M + 1 ≤ M ∧
        ch.val = stepValNat ch.M val n r ∧ certCheck ch = true
  | [], _, _, _, hmem => by simp at hmem
  | (r', ch') :: rest, r, ch, hchk, hmem => by
    simp only [certCheckList, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      exact ⟨by simpa using hchk.1.1.1.1.1.1, by simpa using hchk.1.1.1.1.1.2,
        by simpa using hchk.1.1.1.1.2, by simpa using hchk.1.1.1.2,
        by simpa using hchk.1.1.2, hchk.1.2⟩
    · exact certCheckList_mem n M val rest r ch hchk.2 htail

private def node_16542888095 : CertNode :=
  CertNode.mk 16542888095 8 88009218 [(1, CertNode.mk 181971769046 7 13697915 [(1, CertNode.mk 2001689459507 6 839179 [(2, CertNode.mk 22018584054579 4 13266 []), (8, CertNode.mk 22018584054585 5 31669 [(4, CertNode.mk 242204424600439 4 8184 []), (6, CertNode.mk 242204424600441 4 2475 [])])]), (5, CertNode.mk 2001689459511 4 10791 []), (9, CertNode.mk 2001689459515 4 14476 [])]), (5, CertNode.mk 181971769050 5 156981 [(2, CertNode.mk 2001689459552 4 12419 []), (8, CertNode.mk 2001689459558 4 4675 [])]), (9, CertNode.mk 181971769054 4 1507 [])]

private def node_2664258292016611 : CertNode :=
  CertNode.mk 2664258292016611 8 28431007 [(0, CertNode.mk 29306841212182721 4 11451 []), (3, CertNode.mk 29306841212182724 4 8778 []), (7, CertNode.mk 29306841212182728 7 17001578 [(1, CertNode.mk 322375253334010009 6 971619 [(1, CertNode.mk 3546127786674110100 5 473 [(1, CertNode.mk 39007405653415211101 4 2090 []), (5, CertNode.mk 39007405653415211105 4 7392 []), (9, CertNode.mk 39007405653415211109 4 4906 [])]), (5, CertNode.mk 3546127786674110104 5 150249 [(4, CertNode.mk 39007405653415211148 4 2981 []), (6, CertNode.mk 39007405653415211150 4 198 [])]), (9, CertNode.mk 3546127786674110108 4 6072 [])]), (5, CertNode.mk 322375253334010013 4 9229 []), (9, CertNode.mk 322375253334010017 4 9834 [])]), (10, CertNode.mk 29306841212182731 4 4675 [])]

private def node_16542947836 : CertNode :=
  CertNode.mk 16542947836 13 33700794139540 [(1, CertNode.mk 181972426197 4 7920 []), (5, CertNode.mk 181972426201 12 1721568901107 [(1, CertNode.mk 2001696688212 6 451902 [(4, CertNode.mk 22018663570336 4 2519 []), (6, CertNode.mk 22018663570338 5 2871 [(4, CertNode.mk 242205299273722 4 12980 []), (6, CertNode.mk 242205299273724 4 3454 [])])]), (5, CertNode.mk 2001696688216 11 31085596586 [(1, CertNode.mk 22018663570377 6 891088 [(2, CertNode.mk 242205299274149 4 6732 []), (8, CertNode.mk 242205299274155 5 158114 [(4, CertNode.mk 2664258292015709 4 11693 []), (6, CertNode.mk 2664258292015711 4 7315 [])])]), (5, CertNode.mk 22018663570381 4 11319 []), (9, CertNode.mk 22018663570385 10 834513691 [(2, CertNode.mk 242205299274237 9 270140211 [(4, node_2664258292016611), (6, CertNode.mk 2664258292016613 4 2563 [])]), (8, CertNode.mk 242205299274243 4 8789 [])])]), (9, CertNode.mk 2001696688220 7 17935313 [(4, CertNode.mk 22018663570424 4 13706 []), (6, CertNode.mk 22018663570426 6 827926 [(2, CertNode.mk 242205299274688 5 129151 [(2, CertNode.mk 2664258292021570 4 2277 []), (8, CertNode.mk 2664258292021576 4 8305 [])]), (8, CertNode.mk 242205299274694 4 10659 [])])])]), (9, CertNode.mk 181972426205 6 541838 [(0, CertNode.mk 2001696688255 4 1584 []), (3, CertNode.mk 2001696688258 5 43670 [(1, CertNode.mk 22018663570839 4 11803 []), (5, CertNode.mk 22018663570843 4 7568 []), (9, CertNode.mk 22018663570847 4 5346 [])]), (7, CertNode.mk 2001696688262 4 8404 []), (10, CertNode.mk 2001696688265 4 2068 [])])]

private def node_102718 : CertNode :=
  CertNode.mk 102718 18 2465044636969926990 [(0, CertNode.mk 1129898 5 152548 [(4, CertNode.mk 12428882 4 7326 []), (6, CertNode.mk 12428884 4 12606 [])]), (3, CertNode.mk 1129901 12 933425621887 [(1, CertNode.mk 12428912 9 765486898 [(0, CertNode.mk 136718032 4 13750 []), (3, CertNode.mk 136718035 8 48840077 [(0, CertNode.mk 1503898385 4 12980 []), (3, CertNode.mk 1503898388 7 7474533 [(0, CertNode.mk 16542882268 6 418506 [(4, CertNode.mk 181971704952 5 48928 [(2, CertNode.mk 2001688754474 4 2882 []), (8, CertNode.mk 2001688754480 4 11264 [])]), (6, CertNode.mk 181971704954 5 125840 [(0, CertNode.mk 2001688754494 4 2970 []), (3, CertNode.mk 2001688754497 4 14377 []), (7, CertNode.mk 2001688754501 4 6347 []), (10, CertNode.mk 2001688754504 4 13739 [])])]), (3, CertNode.mk 16542882271 4 6347 []), (7, CertNode.mk 16542882275 4 6919 []), (10, CertNode.mk 16542882278 5 73535 [(4, CertNode.mk 181971705062 4 704 []), (6, CertNode.mk 181971705064 4 14179 [])])]), (7, CertNode.mk 1503898392 6 1354804 [(4, CertNode.mk 16542882316 5 84502 [(2, CertNode.mk 181971705478 4 5390 []), (8, CertNode.mk 181971705484 4 5907 [])]), (6, CertNode.mk 16542882318 5 154143 [(1, CertNode.mk 181971705499 4 2332 []), (5, CertNode.mk 181971705503 4 1034 []), (9, CertNode.mk 181971705507 4 5863 [])])]), (10, CertNode.mk 1503898395 4 2090 [])]), (7, CertNode.mk 136718039 4 9856 []), (10, CertNode.mk 136718042 4 14597 [])]), (5, CertNode.mk 12428916 11 280501581206 [(0, CertNode.mk 136718076 4 5401 []), (3, CertNode.mk 136718079 5 34815 [(4, CertNode.mk 1503898873 4 6556 []), (6, CertNode.mk 1503898875 4 2739 [])]), (7, CertNode.mk 136718083 10 24411860198 [(4, CertNode.mk 1503898917 9 1536513825 [(2, CertNode.mk 16542888089 4 9636 []), (8, node_16542888095)]), (6, CertNode.mk 1503898919 6 514360 [(1, CertNode.mk 16542888110 5 149545 [(1, CertNode.mk 181971769211 4 5720 []), (5, CertNode.mk 181971769215 4 10296 []), (9, CertNode.mk 181971769219 4 429 [])]), (5, CertNode.mk 16542888114 4 4499 []), (9, CertNode.mk 16542888118 4 11990 [])])]), (10, CertNode.mk 136718086 4 2739 [])]), (9, CertNode.mk 12428920 4 1529 [])]), (7, CertNode.mk 1129905 17 179355485205520756 [(4, CertNode.mk 12428959 4 4015 []), (6, CertNode.mk 12428961 16 8165738647880319 [(4, CertNode.mk 136718575 4 11209 []), (6, CertNode.mk 136718577 15 874499614849157 [(1, CertNode.mk 1503904348 14 376859604107228 [(2, CertNode.mk 16542947830 4 3608 []), (8, node_16542947836)]), (5, CertNode.mk 1503904352 4 2134 []), (9, CertNode.mk 1503904356 4 8173 [])])])]), (10, CertNode.mk 1129908 7 17187412 [(4, CertNode.mk 12428992 6 1674849 [(4, CertNode.mk 136718916 5 40139 [(4, CertNode.mk 1503908080 4 8415 []), (6, CertNode.mk 1503908082 4 13464 [])]), (6, CertNode.mk 136718918 4 14091 [])]), (6, CertNode.mk 12428994 4 6182 [])])]

private def node_102721 : CertNode :=
  CertNode.mk 102721 9 303085277 [(0, CertNode.mk 1129931 4 55 []), (3, CertNode.mk 1129934 4 12848 []), (7, CertNode.mk 1129938 8 131446282 [(1, CertNode.mk 12429319 7 18525936 [(1, CertNode.mk 136722510 5 148192 [(4, CertNode.mk 1503947614 4 3586 []), (6, CertNode.mk 1503947616 4 3817 [])]), (5, CertNode.mk 136722514 4 3817 []), (9, CertNode.mk 136722518 6 1014948 [(0, CertNode.mk 1503947698 4 4664 []), (3, CertNode.mk 1503947701 5 35739 [(2, CertNode.mk 16543424713 4 3784 []), (8, CertNode.mk 16543424719 4 6149 [])]), (7, CertNode.mk 1503947705 5 85052 [(1, CertNode.mk 16543424756 4 13464 []), (5, CertNode.mk 16543424760 4 13992 []), (9, CertNode.mk 16543424764 4 7216 [])]), (10, CertNode.mk 1503947708 4 10472 [])])]), (5, CertNode.mk 12429323 4 14190 []), (9, CertNode.mk 12429327 4 12012 [])]), (10, CertNode.mk 1129941 4 1144 [])]

private def node_2664516695911438 : CertNode :=
  CertNode.mk 2664516695911438 9 1697319382 [(1, CertNode.mk 29309683655025819 7 2675519 [(4, CertNode.mk 322406520205284013 4 10340 []), (6, CertNode.mk 322406520205284015 6 1394932 [(2, CertNode.mk 3546471722258124167 5 3553 [(2, CertNode.mk 39011188944839365839 4 4169 []), (8, CertNode.mk 39011188944839365845 4 12859 [])]), (8, CertNode.mk 3546471722258124173 4 9086 [])])]), (5, CertNode.mk 29309683655025823 6 1532817 [(1, CertNode.mk 322406520205284054 4 1474 []), (5, CertNode.mk 322406520205284058 5 134596 [(2, CertNode.mk 3546471722258124640 4 6512 []), (8, CertNode.mk 3546471722258124646 4 6512 [])]), (9, CertNode.mk 322406520205284062 4 143 [])]), (9, CertNode.mk 29309683655025827 8 100266980 [(4, CertNode.mk 322406520205284101 4 12859 []), (6, CertNode.mk 322406520205284103 7 15695680 [(2, CertNode.mk 3546471722258125135 6 397331 [(4, CertNode.mk 39011188944839376489 4 2321 []), (6, CertNode.mk 39011188944839376491 5 128062 [(2, CertNode.mk 429123078393233141403 4 7689 []), (8, CertNode.mk 429123078393233141409 4 10197 [])])]), (8, CertNode.mk 3546471722258125141 4 660 [])])])]

private def node_2664516695919544 : CertNode :=
  CertNode.mk 2664516695919544 9 442544960 [(2, CertNode.mk 29309683655114986 4 7458 []), (8, CertNode.mk 29309683655114992 8 28559498 [(1, CertNode.mk 322406520206264913 4 2596 []), (5, CertNode.mk 322406520206264917 7 9203128 [(1, CertNode.mk 3546471722268914088 6 956626 [(0, CertNode.mk 39011188944958054968 5 102333 [(4, CertNode.mk 429123078394538604652 4 13893 []), (6, CertNode.mk 429123078394538604654 4 12881 [])]), (3, CertNode.mk 39011188944958054971 4 8239 []), (7, CertNode.mk 39011188944958054975 4 11440 []), (10, CertNode.mk 39011188944958054978 5 91201 [(4, CertNode.mk 429123078394538604762 4 13321 []), (6, CertNode.mk 429123078394538604764 4 7436 [])])]), (5, CertNode.mk 3546471722268914092 4 12001 []), (9, CertNode.mk 3546471722268914096 5 15004 [(0, CertNode.mk 39011188944958055056 4 5599 []), (3, CertNode.mk 39011188944958055059 4 374 []), (7, CertNode.mk 39011188944958055063 4 9152 []), (10, CertNode.mk 39011188944958055066 4 2090 [])])]), (9, CertNode.mk 322406520206264921 7 3239170 [(0, CertNode.mk 3546471722268914131 4 12540 []), (3, CertNode.mk 3546471722268914134 4 4048 []), (7, CertNode.mk 3546471722268914138 6 274912 [(0, CertNode.mk 39011188944958055518 4 8657 []), (3, CertNode.mk 39011188944958055521 5 31702 [(0, CertNode.mk 429123078394538610731 4 6754 []), (3, CertNode.mk 429123078394538610734 4 13497 []), (7, CertNode.mk 429123078394538610738 4 9471 []), (10, CertNode.mk 429123078394538610741 4 3850 [])]), (7, CertNode.mk 39011188944958055525 4 11528 []), (10, CertNode.mk 39011188944958055528 4 4906 [])]), (10, CertNode.mk 3546471722268914141 4 13024 [])])])]

private def node_429123078394538868463 : CertNode :=
  CertNode.mk 429123078394538868463 8 28691157 [(0, CertNode.mk 4720353862339927553093 4 1100 []), (3, CertNode.mk 4720353862339927553096 4 561 []), (7, CertNode.mk 4720353862339927553100 7 17515564 [(4, CertNode.mk 51923892485739203084104 4 9218 []), (6, CertNode.mk 51923892485739203084106 6 907709 [(4, CertNode.mk 571162817343131233925170 4 2310 []), (6, CertNode.mk 571162817343131233925172 5 77484 [(2, CertNode.mk 6282790990774443573176894 4 13134 []), (8, CertNode.mk 6282790990774443573176900 4 880 [])])])]), (10, CertNode.mk 4720353862339927553103 4 4730 [])]

private def node_69110700898518879377665748 : CertNode :=
  CertNode.mk 69110700898518879377665748 8 165066264 [(0, CertNode.mk 760217709883707673154323228 7 2457235 [(4, CertNode.mk 8362394808720784404697555512 4 9328 []), (6, CertNode.mk 8362394808720784404697555514 6 550759 [(4, CertNode.mk 91986342895928628451673110658 5 123530 [(1, CertNode.mk 1011849771855214912968404217239 4 1386 []), (5, CertNode.mk 1011849771855214912968404217243 4 14223 []), (9, CertNode.mk 1011849771855214912968404217247 4 6567 [])]), (6, CertNode.mk 91986342895928628451673110660 4 4499 [])])]), (3, CertNode.mk 760217709883707673154323231 4 5742 []), (7, CertNode.mk 760217709883707673154323235 4 4136 []), (10, CertNode.mk 760217709883707673154323238 6 1759549 [(4, CertNode.mk 8362394808720784404697555622 4 2244 []), (6, CertNode.mk 8362394808720784404697555624 5 158136 [(1, CertNode.mk 91986342895928628451673111865 4 1001 []), (5, CertNode.mk 91986342895928628451673111869 4 66 []), (9, CertNode.mk 91986342895928628451673111873 4 2596 [])])])]

private def node_429123078394538868915 : CertNode :=
  CertNode.mk 429123078394538868915 13 26592681699485 [(2, CertNode.mk 4720353862339927558067 12 1622901615555 [(1, CertNode.mk 51923892485739203138738 5 21659 [(0, CertNode.mk 571162817343131234526118 4 13343 []), (3, CertNode.mk 571162817343131234526121 4 3707 []), (7, CertNode.mk 571162817343131234526125 4 12353 []), (10, CertNode.mk 571162817343131234526128 4 12859 [])]), (5, CertNode.mk 51923892485739203138742 11 181419298071 [(1, CertNode.mk 571162817343131234526163 10 12815197890 [(2, CertNode.mk 6282790990774443579787795 9 2315390902 [(0, CertNode.mk 69110700898518879377665745 4 4653 []), (3, node_69110700898518879377665748), (7, CertNode.mk 69110700898518879377665752 4 7634 []), (10, CertNode.mk 69110700898518879377665755 4 5621 [])]), (8, CertNode.mk 6282790990774443579787801 4 6908 [])]), (5, CertNode.mk 571162817343131234526167 4 11440 []), (9, CertNode.mk 571162817343131234526171 5 44330 [(2, CertNode.mk 6282790990774443579787883 4 9262 []), (8, CertNode.mk 6282790990774443579787889 4 1628 [])])]), (9, CertNode.mk 51923892485739203138746 4 8041 [])]), (8, CertNode.mk 4720353862339927558073 4 13849 [])]

private def node_429123078394538873969 : CertNode :=
  CertNode.mk 429123078394538873969 7 6499031 [(0, CertNode.mk 4720353862339927613659 4 3729 []), (3, CertNode.mk 4720353862339927613662 4 6831 []), (7, CertNode.mk 4720353862339927613666 6 1250458 [(2, CertNode.mk 51923892485739203750328 4 10703 []), (8, CertNode.mk 51923892485739203750334 5 136235 [(1, CertNode.mk 571162817343131241253675 4 5764 []), (5, CertNode.mk 571162817343131241253679 4 12111 []), (9, CertNode.mk 571162817343131241253683 4 14058 [])])]), (10, CertNode.mk 4720353862339927613669 4 1430 [])]

private def node_2664516695919546 : CertNode :=
  CertNode.mk 2664516695919546 18 2112425205109978143 [(4, CertNode.mk 29309683655115010 17 13456875468835227 [(1, CertNode.mk 322406520206265111 6 72226 [(1, CertNode.mk 3546471722268916222 4 6919 []), (5, CertNode.mk 3546471722268916226 5 136367 [(0, CertNode.mk 39011188944958078486 4 2596 []), (3, CertNode.mk 39011188944958078489 4 14223 []), (7, CertNode.mk 39011188944958078493 4 10835 []), (10, CertNode.mk 39011188944958078496 4 11913 [])]), (9, CertNode.mk 3546471722268916230 4 5137 [])]), (5, CertNode.mk 322406520206265115 16 20264030127326535 [(0, CertNode.mk 3546471722268916265 6 313258 [(1, CertNode.mk 39011188944958078916 5 81114 [(2, CertNode.mk 429123078394538868078 4 7392 []), (8, CertNode.mk 429123078394538868084 4 7524 [])]), (5, CertNode.mk 39011188944958078920 4 11022 []), (9, CertNode.mk 39011188944958078924 4 5984 [])]), (3, CertNode.mk 3546471722268916268 10 1543805120 [(0, CertNode.mk 39011188944958078948 4 7821 []), (3, CertNode.mk 39011188944958078951 9 2287458701 [(2, node_429123078394538868463), (8, CertNode.mk 429123078394538868469 4 4664 [])]), (7, CertNode.mk 39011188944958078955 4 11022 []), (10, CertNode.mk 39011188944958078958 4 2255 [])]), (7, CertNode.mk 3546471722268916272 15 3843041888218093 [(0, CertNode.mk 39011188944958078992 14 221924067371094 [(0, CertNode.mk 429123078394538868912 4 4499 []), (3, node_429123078394538868915), (7, CertNode.mk 429123078394538868919 4 12001 []), (10, CertNode.mk 429123078394538868922 4 7887 [])]), (3, CertNode.mk 39011188944958078995 4 9009 []), (7, CertNode.mk 39011188944958078999 5 103906 [(4, CertNode.mk 429123078394538868993 4 4664 []), (6, CertNode.mk 429123078394538868995 4 13200 [])]), (10, CertNode.mk 39011188944958079002 6 260029 [(0, CertNode.mk 429123078394538869022 5 138831 [(2, CertNode.mk 4720353862339927559244 4 3124 []), (8, CertNode.mk 4720353862339927559250 4 8855 [])]), (3, CertNode.mk 429123078394538869025 5 36102 [(2, CertNode.mk 4720353862339927559277 4 13981 []), (8, CertNode.mk 4720353862339927559283 4 7997 [])]), (7, CertNode.mk 429123078394538869029 4 10835 []), (10, CertNode.mk 429123078394538869032 5 8998 [(2, CertNode.mk 4720353862339927559354 4 4191 []), (8, CertNode.mk 4720353862339927559360 4 6809 [])])])]), (10, CertNode.mk 3546471722268916275 8 2068847 [(1, CertNode.mk 39011188944958079026 4 7194 []), (5, CertNode.mk 39011188944958079030 4 9570 []), (9, CertNode.mk 39011188944958079034 7 14761923 [(2, CertNode.mk 429123078394538869376 4 9812 []), (8, CertNode.mk 429123078394538869382 6 1737318 [(0, CertNode.mk 4720353862339927563202 4 6083 []), (3, CertNode.mk 4720353862339927563205 5 6765 [(1, CertNode.mk 51923892485739203195256 4 9900 []), (5, CertNode.mk 51923892485739203195260 4 8206 []), (9, CertNode.mk 51923892485739203195264 4 1870 [])]), (7, CertNode.mk 4720353862339927563209 4 5423 []), (10, CertNode.mk 4720353862339927563212 4 5115 [])])])])]), (9, CertNode.mk 322406520206265119 10 9897932462 [(4, CertNode.mk 3546471722268916313 9 768327780 [(2, CertNode.mk 39011188944958079445 4 495 []), (8, CertNode.mk 39011188944958079451 8 134417976 [(2, CertNode.mk 429123078394538873963 4 7117 []), (8, node_429123078394538873969)])]), (6, CertNode.mk 3546471722268916315 4 13970 [])])]), (6, CertNode.mk 29309683655115012 4 14058 [])]

private def node_2664516695941315 : CertNode :=
  CertNode.mk 2664516695941315 9 408390114 [(1, CertNode.mk 29309683655354466 8 205859962 [(0, CertNode.mk 322406520208899126 4 5401 []), (3, CertNode.mk 322406520208899129 7 14395491 [(0, CertNode.mk 3546471722297890419 4 187 []), (3, CertNode.mk 3546471722297890422 4 2816 []), (7, CertNode.mk 3546471722297890426 6 558052 [(0, CertNode.mk 39011188945276794686 4 7777 []), (3, CertNode.mk 39011188945276794689 5 28039 [(4, CertNode.mk 429123078398044741583 4 1584 []), (6, CertNode.mk 429123078398044741585 4 10472 [])]), (7, CertNode.mk 39011188945276794693 5 149193 [(0, CertNode.mk 429123078398044741623 4 7876 []), (3, CertNode.mk 429123078398044741626 4 13134 []), (7, CertNode.mk 429123078398044741630 4 583 []), (10, CertNode.mk 429123078398044741633 4 1463 [])]), (10, CertNode.mk 39011188945276794696 4 10681 [])]), (10, CertNode.mk 3546471722297890429 4 3938 [])]), (7, CertNode.mk 322406520208899133 4 3443 []), (10, CertNode.mk 322406520208899136 4 10241 [])]), (5, CertNode.mk 29309683655354470 4 2453 []), (9, CertNode.mk 29309683655354474 4 11517 [])]

private def node_2664516695951044 : CertNode :=
  CertNode.mk 2664516695951044 7 17151618 [(1, CertNode.mk 29309683655461485 4 1606 []), (5, CertNode.mk 29309683655461489 6 273339 [(0, CertNode.mk 322406520210076379 5 81598 [(2, CertNode.mk 3546471722310840171 4 3003 []), (8, CertNode.mk 3546471722310840177 4 2563 [])]), (3, CertNode.mk 322406520210076382 4 10461 []), (7, CertNode.mk 322406520210076386 4 10219 []), (10, CertNode.mk 322406520210076389 5 60302 [(2, CertNode.mk 3546471722310840281 4 9944 []), (8, CertNode.mk 3546471722310840287 4 6391 [])])]), (9, CertNode.mk 29309683655461493 5 122980 [(2, CertNode.mk 322406520210076425 4 198 []), (8, CertNode.mk 322406520210076431 4 13013 [])])]

private def node_2664516695951096 : CertNode :=
  CertNode.mk 2664516695951096 8 105960591 [(2, CertNode.mk 29309683655462058 7 16360091 [(2, CertNode.mk 322406520210082640 6 414711 [(2, CertNode.mk 3546471722310909042 5 145970 [(2, CertNode.mk 39011188945419999464 4 7073 []), (8, CertNode.mk 39011188945419999470 4 7898 [])]), (8, CertNode.mk 3546471722310909048 4 5709 [])]), (8, CertNode.mk 322406520210082646 4 6072 [])]), (8, CertNode.mk 29309683655462064 4 5632 [])]

private def node_16544552321 : CertNode :=
  CertNode.mk 16544552321 23 466639852719029440575938 [(4, CertNode.mk 181990075535 22 25418948624871007236118 [(2, CertNode.mk 2001890830887 12 861396457757 [(4, CertNode.mk 22020799139761 4 2640 []), (6, CertNode.mk 22020799139763 11 146671699768 [(0, CertNode.mk 242228790537393 5 93280 [(1, CertNode.mk 2664516695911324 4 5093 []), (5, CertNode.mk 2664516695911328 4 3003 []), (9, CertNode.mk 2664516695911332 4 2079 [])]), (3, CertNode.mk 242228790537396 4 6677 []), (7, CertNode.mk 242228790537400 4 12320 []), (10, CertNode.mk 242228790537403 10 17447815693 [(1, CertNode.mk 2664516695911434 4 11044 []), (5, node_2664516695911438), (9, CertNode.mk 2664516695911442 4 6556 [])])])]), (8, CertNode.mk 2001890830893 21 40174549027663889344 [(0, CertNode.mk 22020799139823 4 8404 []), (3, CertNode.mk 22020799139826 4 1221 []), (7, CertNode.mk 22020799139830 20 196643133053366429221 [(0, CertNode.mk 242228790538130 5 28765 [(4, CertNode.mk 2664516695919434 4 792 []), (6, CertNode.mk 2664516695919436 4 5951 [])]), (3, CertNode.mk 242228790538133 4 2321 []), (7, CertNode.mk 242228790538137 4 1265 []), (10, CertNode.mk 242228790538140 19 41709705634387048907 [(4, node_2664516695919544), (6, node_2664516695919546)])]), (10, CertNode.mk 22020799139833 4 781 [])])]), (6, CertNode.mk 181990075537 13 27225593494473 [(0, CertNode.mk 2001890830907 7 10069466 [(4, CertNode.mk 22020799139981 4 13343 []), (6, CertNode.mk 22020799139983 6 441397 [(1, CertNode.mk 242228790539814 4 4004 []), (5, CertNode.mk 242228790539818 5 152262 [(2, CertNode.mk 2664516695938000 4 4972 []), (8, CertNode.mk 2664516695938006 4 11264 [])]), (9, CertNode.mk 242228790539822 4 517 [])])]), (3, CertNode.mk 2001890830910 12 713131364198 [(0, CertNode.mk 22020799140010 11 91340816853 [(1, CertNode.mk 242228790540111 4 561 []), (5, CertNode.mk 242228790540115 5 26059 [(2, CertNode.mk 2664516695941267 4 9713 []), (8, CertNode.mk 2664516695941273 4 12859 [])]), (9, CertNode.mk 242228790540119 10 11284399830 [(4, CertNode.mk 2664516695941313 4 220 []), (6, node_2664516695941315)])]), (3, CertNode.mk 22020799140013 4 3344 []), (7, CertNode.mk 22020799140017 5 132902 [(2, CertNode.mk 242228790540189 4 3366 []), (8, CertNode.mk 242228790540195 4 275 [])]), (10, CertNode.mk 22020799140020 5 152328 [(1, CertNode.mk 242228790540221 4 14223 []), (5, CertNode.mk 242228790540225 4 5709 []), (9, CertNode.mk 242228790540229 4 7678 [])])]), (7, CertNode.mk 2001890830914 4 11814 []), (10, CertNode.mk 2001890830917 11 219127242312 [(4, CertNode.mk 22020799140091 10 5346069432 [(0, CertNode.mk 242228790541001 4 616 []), (3, CertNode.mk 242228790541004 8 213075676 [(0, node_2664516695951044), (3, CertNode.mk 2664516695951047 4 3707 []), (7, CertNode.mk 2664516695951051 5 148874 [(2, CertNode.mk 29309683655461563 4 825 []), (8, CertNode.mk 29309683655461569 4 5720 [])]), (10, CertNode.mk 2664516695951054 5 58674 [(1, CertNode.mk 29309683655461595 4 8371 []), (5, CertNode.mk 29309683655461599 4 11836 []), (9, CertNode.mk 29309683655461603 4 11143 [])])]), (7, CertNode.mk 242228790541008 9 1712693455 [(2, CertNode.mk 2664516695951090 5 21769 [(1, CertNode.mk 29309683655461991 4 3168 []), (5, CertNode.mk 29309683655461995 4 7029 []), (9, CertNode.mk 29309683655461999 4 2497 [])]), (8, node_2664516695951096)]), (10, CertNode.mk 242228790541011 4 4488 [])]), (6, CertNode.mk 22020799140093 8 23464243 [(2, CertNode.mk 242228790541025 7 18440686 [(2, CertNode.mk 2664516695951277 4 7205 []), (8, CertNode.mk 2664516695951283 6 53163 [(2, CertNode.mk 29309683655464115 4 1034 []), (8, CertNode.mk 29309683655464121 5 134156 [(4, CertNode.mk 322406520210105335 4 10241 []), (6, CertNode.mk 322406520210105337 4 1749 [])])])]), (8, CertNode.mk 242228790541031 4 3278 [])])])])]

private def node_16544552331 : CertNode :=
  CertNode.mk 16544552331 7 7342247 [(4, CertNode.mk 181990075645 6 1589687 [(1, CertNode.mk 2001890832096 5 148830 [(0, CertNode.mk 22020799153056 4 12925 []), (3, CertNode.mk 22020799153059 4 10428 []), (7, CertNode.mk 22020799153063 4 803 []), (10, CertNode.mk 22020799153066 4 462 [])]), (5, CertNode.mk 2001890832100 4 7755 []), (9, CertNode.mk 2001890832104 4 5907 [])]), (6, CertNode.mk 181990075647 4 8987 [])]

private def node_2664516891141855 : CertNode :=
  CertNode.mk 2664516891141855 7 8619160 [(4, CertNode.mk 29309685802560409 6 110396 [(2, CertNode.mk 322406543828164501 5 68728 [(0, CertNode.mk 3546471982109809511 4 7821 []), (3, CertNode.mk 3546471982109809514 4 7524 []), (7, CertNode.mk 3546471982109809518 4 4752 []), (10, CertNode.mk 3546471982109809521 4 12782 [])]), (8, CertNode.mk 322406543828164507 4 12496 [])]), (6, CertNode.mk 29309685802560411 4 187 [])]

private def node_16544553533 : CertNode :=
  CertNode.mk 16544553533 12 512703311659 [(4, CertNode.mk 181990088867 4 10549 []), (6, CertNode.mk 181990088869 11 112252118220 [(2, CertNode.mk 2001890977561 4 11638 []), (8, CertNode.mk 2001890977567 10 16559037055 [(1, CertNode.mk 22020800753238 9 1776853892 [(1, CertNode.mk 242228808285619 4 13860 []), (5, CertNode.mk 242228808285623 8 79245122 [(2, node_2664516891141855), (8, CertNode.mk 2664516891141861 5 23683 [(4, CertNode.mk 29309685802560475 4 10725 []), (6, CertNode.mk 29309685802560477 4 1144 [])])]), (9, CertNode.mk 242228808285627 4 14377 [])]), (5, CertNode.mk 22020800753242 7 17051848 [(2, CertNode.mk 242228808285664 6 747054 [(0, CertNode.mk 2664516891142304 4 13585 []), (3, CertNode.mk 2664516891142307 4 2882 []), (7, CertNode.mk 2664516891142311 5 14267 [(1, CertNode.mk 29309685802565422 4 11869 []), (5, CertNode.mk 29309685802565426 4 8888 []), (9, CertNode.mk 29309685802565430 4 1265 [])]), (10, CertNode.mk 2664516891142314 4 5236 [])]), (8, CertNode.mk 242228808285670 6 965580 [(0, CertNode.mk 2664516891142370 4 10461 []), (3, CertNode.mk 2664516891142373 4 6182 []), (7, CertNode.mk 2664516891142377 5 94622 [(0, CertNode.mk 29309685802566147 4 12232 []), (3, CertNode.mk 29309685802566150 4 3091 []), (7, CertNode.mk 29309685802566154 4 11352 []), (10, CertNode.mk 29309685802566157 4 7150 [])]), (10, CertNode.mk 2664516891142380 4 4169 [])])]), (9, CertNode.mk 22020800753246 4 10219 [])])])]

private def node_102728 : CertNode :=
  CertNode.mk 102728 28 85525277631688785065081127562 [(0, CertNode.mk 1130008 4 8976 []), (3, CertNode.mk 1130011 4 9460 []), (7, CertNode.mk 1130015 27 6657609487612802496891035054 [(2, CertNode.mk 12430167 26 885555581717185496163388518 [(0, CertNode.mk 136731837 25 725153371498287794049383 [(4, CertNode.mk 1504050211 24 1776952870725483475798697 [(0, node_16544552321), (3, CertNode.mk 16544552324 4 13387 []), (7, CertNode.mk 16544552328 6 1636767 [(0, CertNode.mk 181990075608 5 71236 [(4, CertNode.mk 2001890831692 4 12639 []), (6, CertNode.mk 2001890831694 4 1826 [])]), (3, CertNode.mk 181990075611 4 10549 []), (7, CertNode.mk 181990075615 4 7436 []), (10, CertNode.mk 181990075618 5 31548 [(4, CertNode.mk 2001890831802 4 1485 []), (6, CertNode.mk 2001890831804 4 440 [])])]), (10, node_16544552331)]), (6, CertNode.mk 1504050213 4 1650 [])]), (3, CertNode.mk 136731840 4 13827 []), (7, CertNode.mk 136731844 5 33561 [(2, CertNode.mk 1504050286 4 2805 []), (8, CertNode.mk 1504050292 4 9394 [])]), (10, CertNode.mk 136731847 14 344755058858111 [(4, CertNode.mk 1504050321 13 28824099113557 [(2, node_16544553533), (8, CertNode.mk 16544553539 6 1325797 [(0, CertNode.mk 181990088929 4 3278 []), (3, CertNode.mk 181990088932 5 66638 [(4, CertNode.mk 2001890978256 4 8239 []), (6, CertNode.mk 2001890978258 4 5511 [])]), (7, CertNode.mk 181990088936 4 10483 []), (10, CertNode.mk 181990088939 4 10296 [])])]), (6, CertNode.mk 1504050323 7 14705581 [(4, CertNode.mk 16544553557 4 2981 []), (6, CertNode.mk 16544553559 6 734096 [(1, CertNode.mk 181990089150 5 95106 [(0, CertNode.mk 2001890980650 4 10703 []), (3, CertNode.mk 2001890980653 4 704 []), (7, CertNode.mk 2001890980657 4 2090 []), (10, CertNode.mk 2001890980660 4 902 [])]), (5, CertNode.mk 181990089154 4 517 []), (9, CertNode.mk 181990089158 4 10549 [])])])])]), (8, CertNode.mk 12430173 4 660 [])]), (10, CertNode.mk 1130018 4 264 [])]

private def node_116416 : CertNode :=
  CertNode.mk 116416 8 128299006 [(2, CertNode.mk 1280578 7 6576878 [(2, CertNode.mk 14086360 4 1584 []), (8, CertNode.mk 14086366 6 1339701 [(1, CertNode.mk 154950027 4 6633 []), (5, CertNode.mk 154950031 4 11044 []), (9, CertNode.mk 154950035 5 68288 [(2, CertNode.mk 1704450387 4 3333 []), (8, CertNode.mk 1704450393 4 13244 [])])])]), (8, CertNode.mk 1280584 6 728409 [(1, CertNode.mk 14086425 4 187 []), (5, CertNode.mk 14086429 5 115192 [(0, CertNode.mk 154950719 4 3333 []), (3, CertNode.mk 154950722 4 2013 []), (7, CertNode.mk 154950726 4 4554 []), (10, CertNode.mk 154950729 4 7326 [])]), (9, CertNode.mk 14086433 4 2189 [])])]

private def root_3 : CertNode :=
  CertNode.mk 3 2 22 []

private def root_7 : CertNode :=
  CertNode.mk 7 32 2066133867223785529426780641619711 [(0, CertNode.mk 77 31 182306138706610431586988875236122 [(1, CertNode.mk 848 30 330633246690112408258309522275 [(0, CertNode.mk 9328 7 2304445 [(0, CertNode.mk 102608 6 1263647 [(2, CertNode.mk 1128690 5 72952 [(1, CertNode.mk 12415591 4 2013 []), (5, CertNode.mk 12415595 4 2365 []), (9, CertNode.mk 12415599 4 4972 [])]), (8, CertNode.mk 1128696 4 5115 [])]), (3, CertNode.mk 102611 4 7205 []), (7, CertNode.mk 102615 5 98659 [(2, CertNode.mk 1128767 4 9691 []), (8, CertNode.mk 1128773 4 9020 [])]), (10, CertNode.mk 102618 5 131692 [(2, CertNode.mk 1128800 4 4213 []), (8, CertNode.mk 1128806 4 6468 [])])]), (3, CertNode.mk 9331 7 4059231 [(2, CertNode.mk 102643 4 8734 []), (8, CertNode.mk 102649 6 578347 [(4, CertNode.mk 1129143 5 8272 [(2, CertNode.mk 12420575 4 4631 []), (8, CertNode.mk 12420581 4 6116 [])]), (6, CertNode.mk 1129145 4 627 [])])]), (7, CertNode.mk 9335 4 1309 []), (10, CertNode.mk 9338 29 311061468888484633534694506335 [(0, node_102718), (3, node_102721), (7, CertNode.mk 102725 4 4862 []), (10, node_102728)])]), (5, CertNode.mk 852 5 121814 [(4, CertNode.mk 9376 4 14553 []), (6, CertNode.mk 9378 4 12738 [])]), (9, CertNode.mk 856 4 7876 [])]), (3, CertNode.mk 80 5 12870 [(2, CertNode.mk 882 4 10659 []), (8, CertNode.mk 888 4 440 [])]), (7, CertNode.mk 84 4 1045 []), (10, CertNode.mk 87 11 126826997231 [(1, CertNode.mk 958 4 4631 []), (5, CertNode.mk 962 10 22842420282 [(1, CertNode.mk 10583 9 1571698040 [(0, CertNode.mk 116413 5 74052 [(0, CertNode.mk 1280543 4 6732 []), (3, CertNode.mk 1280546 4 8085 []), (7, CertNode.mk 1280550 4 14355 []), (10, CertNode.mk 1280553 4 2134 [])]), (3, node_116416), (7, CertNode.mk 116420 4 7117 []), (10, CertNode.mk 116423 5 92202 [(0, CertNode.mk 1280653 4 14432 []), (3, CertNode.mk 1280656 4 6083 []), (7, CertNode.mk 1280660 4 11671 []), (10, CertNode.mk 1280663 4 8382 [])])]), (5, CertNode.mk 10587 4 1958 []), (9, CertNode.mk 10591 6 1433366 [(0, CertNode.mk 116501 5 61336 [(1, CertNode.mk 1281512 4 12474 []), (5, CertNode.mk 1281516 4 6754 []), (9, CertNode.mk 1281520 4 869 [])]), (3, CertNode.mk 116504 5 2871 [(4, CertNode.mk 1281548 4 5588 []), (6, CertNode.mk 1281550 4 5885 [])]), (7, CertNode.mk 116508 4 1001 []), (10, CertNode.mk 116511 5 28545 [(1, CertNode.mk 1281622 4 8899 []), (5, CertNode.mk 1281626 4 10428 []), (9, CertNode.mk 1281630 4 10461 [])])])]), (9, CertNode.mk 966 4 13695 [])])]

private def root_10 : CertNode :=
  CertNode.mk 10 7 14298328 [(0, CertNode.mk 110 4 4180 []), (3, CertNode.mk 113 4 12892 []), (7, CertNode.mk 117 6 1345971 [(4, CertNode.mk 1291 5 56474 [(4, CertNode.mk 14205 4 7359 []), (6, CertNode.mk 14207 4 9504 [])]), (6, CertNode.mk 1293 4 12859 [])]), (10, CertNode.mk 120 4 11440 [])]

private lemma roots_cert_ok :
    certCheck root_3 = true ∧ certCheck root_7 = true ∧ certCheck root_10 = true := by
  decide +kernel

private lemma roots_rat_ok :
    (¬ 11 ∣ (H 1).den ∧ ¬ (11 : ℤ) ∣ (H 1).num) ∧
    (¬ 11 ∣ (H 2).den ∧ ¬ (11 : ℤ) ∣ (H 2).num) ∧
    (¬ 11 ∣ (H 3).den ∧ (ratMod root_3.M (H 3)).val = root_3.val) ∧
    (¬ 11 ∣ (H 4).den ∧ ¬ (11 : ℤ) ∣ (H 4).num) ∧
    (¬ 11 ∣ (H 5).den ∧ ¬ (11 : ℤ) ∣ (H 5).num) ∧
    (¬ 11 ∣ (H 6).den ∧ ¬ (11 : ℤ) ∣ (H 6).num) ∧
    (¬ 11 ∣ (H 7).den ∧ (ratMod root_7.M (H 7)).val = root_7.val) ∧
    (¬ 11 ∣ (H 8).den ∧ ¬ (11 : ℤ) ∣ (H 8).num) ∧
    (¬ 11 ∣ (H 9).den ∧ ¬ (11 : ℤ) ∣ (H 9).num) ∧
    (¬ 11 ∣ (H 10).den ∧ (ratMod root_10.M (H 10)).val = root_10.val) := by
  have h1 : H 1 = 1 := by simp [H]
  have h2 : H 2 = 3 / 2 := by simp [H, Finset.sum_Icc_succ_top]; norm_num
  have h3 : H 3 = 11 / 6 := by simp [H, Finset.sum_Icc_succ_top]; norm_num
  have h4 : H 4 = 25 / 12 := by simp [H, Finset.sum_Icc_succ_top]; norm_num
  have h5 : H 5 = 137 / 60 := by simp [H, Finset.sum_Icc_succ_top]; norm_num
  have h6 : H 6 = 49 / 20 := by simp [H, Finset.sum_Icc_succ_top]; norm_num
  have h7 : H 7 = 363 / 140 := by simp [H, Finset.sum_Icc_succ_top]; norm_num
  have h8 : H 8 = 761 / 280 := by simp [H, Finset.sum_Icc_succ_top]; norm_num
  have h9 : H 9 = 7129 / 2520 := by simp [H, Finset.sum_Icc_succ_top]; norm_num
  have h10 : H 10 = 7381 / 2520 := by simp [H, Finset.sum_Icc_succ_top]; norm_num
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
  · refine ⟨by norm_num, ?_⟩
    change (ratMod 2 (11 / 6 : ℚ)).val = root_3.val
    have hq : (11 / 6 : ℚ) = ((11 : ℤ) : ℚ) / ((6 : ℕ) : ℚ) := by norm_num
    rw [ratMod_eq_of_div (M := 2) (by norm_num) (by decide) hq]
    decide +kernel
  · refine ⟨by norm_num, ?_⟩
    change (ratMod 32 (363 / 140 : ℚ)).val = root_7.val
    have hq : (363 / 140 : ℚ) = ((363 : ℤ) : ℚ) / ((140 : ℕ) : ℚ) := by norm_num
    rw [ratMod_eq_of_div (M := 32) (by norm_num) (by decide) hq]
    decide +kernel
  · refine ⟨by norm_num, ?_⟩
    change (ratMod 7 (7381 / 2520 : ℚ)).val = root_10.val
    have hq : (7381 / 2520 : ℚ) = ((7381 : ℤ) : ℚ) / ((2520 : ℕ) : ℚ) := by norm_num
    rw [ratMod_eq_of_div (M := 7) (by norm_num) (by decide) hq]
    decide +kernel

private lemma step_of_cert (n M val : ℕ) (hM32 : M ≤ 32)
    (hval11 : val % 11 = 0)
    (hden_n : ¬ 11 ∣ (H n).den) (hval_n : (ratMod M (H n)).val = val)
    (cM cval r : ℕ) (hcM1 : 1 ≤ cM) (hcMM : cM + 1 ≤ M) (hr : r < 11)
    (hcval : cval = stepValNat cM val n r) :
    ¬ 11 ∣ (H (11 * n + r)).den ∧ (ratMod cM (H (11 * n + r))).val = cval := by
  have : NeZero (11 ^ cM) := ⟨pow_ne_zero cM (by decide)⟩
  have hdiv_all := ratMod_div_eleven_of_val hcM1 hcMM hden_n hval_n (Nat.dvd_of_mod_eq_zero hval11)
  have hS := S_rat_mod (n := n) (M := cM) hcM1 (by omega)
  have hR := R_rat_mod (n := n) (r := r) (M := cM) hcM1 (by omega) hr
  have h12 := ratMod_add (M := cM) hdiv_all.1 hS.1
  have h123 := ratMod_add (M := cM) h12.1 hR.1
  rw [← H_step n r] at h123
  refine ⟨h123.1, ?_⟩
  rw [h123.2, h12.2, hdiv_all.2, hS.2, hR.2]
  have hcast : ((val / 11 : ℕ) : ZMod (11 ^ cM)) + (S_nat n cM : ZMod (11 ^ cM)) +
      (R_nat n r cM : ZMod (11 ^ cM)) =
      ((val / 11 + S_nat n cM + R_nat n r cM : ℕ) : ZMod (11 ^ cM)) := by
    push_cast; rfl
  rw [hcast, ZMod.val_natCast, hcval, stepValNat]

private lemma reject_of_cert (n M val : ℕ) (h2M : 2 ≤ M) (hval11 : val % 11 = 0)
    (hden_n : ¬ 11 ∣ (H n).den) (hval_n : (ratMod M (H n)).val = val)
    (r : ℕ) (hr : r < 11) (hrej : (val / 11 + hMod11 r) % 11 ≠ 0) :
    ¬ (11 : ℤ) ∣ (H (11 * n + r)).num := by
  have : NeZero (11 ^ 1) := ⟨by decide⟩
  have hdiv_all := ratMod_div_eleven_of_val (M := M) (cM := 1) le_rfl h2M hden_n hval_n
    (Nat.dvd_of_mod_eq_zero hval11)
  have hS_den := (S_rat_mod (n := n) (M := 1) le_rfl (by decide)).1
  have hR_den := (R_rat_mod (n := n) (r := r) (M := 1) le_rfl (by decide) hr).1
  have h12 := ratMod_add (M := 1) hdiv_all.1 hS_den
  have h123 := ratMod_add (M := 1) h12.1 hR_den
  rw [← H_step n r] at h123
  have hmod1 : ratMod 1 (H (11 * n + r)) = ((val / 11 + hMod11 r : ℕ) : ZMod (11 ^ 1)) := by
    rw [h123.2, h12.2, hdiv_all.2, S_rat_mod_one n, R_rat_mod_one n r hr, add_zero]
    push_cast; rfl
  have hval_eq : (ratMod 1 (H (11 * n + r))).val = (val / 11 + hMod11 r) % 11 := by
    rw [hmod1, ZMod.val_natCast]
    rfl
  intro hdvd
  have h11 := (dvd_num_iff_dvd_val (M := 1) (e := 1) le_rfl le_rfl h123.1).mp hdvd
  rw [hval_eq, pow_one] at h11
  exact hrej (Nat.eq_zero_of_dvd_of_lt h11 (Nat.mod_lt _ (by decide)))

private lemma certCheck_fields (nd : CertNode) (h : certCheck nd = true) :
    2 ≤ nd.M ∧ nd.M ≤ 32 ∧ nd.val < 11 ^ nd.M ∧ nd.val % 11 = 0 ∧
      (nd.n < 11 ∨ (4 ≤ nd.M ∧ ¬ nd.val % 11 ^ 4 = 0)) ∧
      (∀ r < 11, (∃ ch, getChild r nd.chs = some ch) ∨ (nd.val / 11 + hMod11 r) % 11 ≠ 0) ∧
      certCheckList nd.n nd.M nd.val nd.chs = true := by
  cases nd with
  | mk n M val chs =>
    simp only [certCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h
    refine ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, ?_, ?_, h.2⟩
    · rcases h.1.1.2 with hlt | ⟨h4, hn4⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨h4, fun hz => by
          change val % 11 ^ 4 = 0 at hz
          rw [hz] at hn4
          simp at hn4⟩
    · intro r hr
      rcases h.1.2 r hr with hs | hn
      · cases hget : getChild r chs with
        | none => simp [hget] at hs
        | some ch => exact Or.inl ⟨ch, hget⟩
      · exact Or.inr fun hz => by
          change (val / 11 + hMod11 r) % 11 = 0 at hz
          rw [hz] at hn
          simp at hn

private lemma walk_cert : ∀ (t : ℕ) (nd : CertNode),
    certCheck nd = true → ¬ 11 ∣ (H nd.n).den → (ratMod nd.M (H nd.n)).val = nd.val →
    1 ≤ nd.n →
    ∀ m : ℕ, (∀ j : ℕ, 1 ≤ j → 1 ≤ m / 11 ^ j → (11 : ℤ) ∣ (H (m / 11 ^ j)).num) →
    m / 11 ^ t = nd.n → 11 ≤ m → ¬ (11 : ℤ) ^ 4 ∣ (H m).num
  | 0, nd, hchk, hden, hval, _, m, _, hdiv, hm11 => by
    simp only [pow_zero, Nat.div_one] at hdiv
    subst hdiv
    obtain ⟨_, _, _, _, hnode, _, _⟩ := certCheck_fields nd hchk
    rcases hnode with hlt | ⟨h4, hn4⟩
    · omega
    · intro hdvd4
      have hd := (dvd_num_iff_dvd_val (M := nd.M) (e := 4) (by decide) h4 hden).mp hdvd4
      rw [hval] at hd
      exact hn4 (Nat.mod_eq_zero_of_dvd hd)
  | t + 1, nd, hchk, hden, hval, hnd1, m, hpref, hdiv, hm11 => by
    obtain ⟨h2M, hM32, _, hval11, _, hbranch, hlist⟩ := certCheck_fields nd hchk
    let p := m / 11 ^ t
    let r := p % 11
    have hr : r < 11 := Nat.mod_lt _ (by decide)
    have hp_div : p / 11 = nd.n := by
      dsimp [p]
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      exact hdiv
    have hp_eq : 11 * nd.n + r = p := by
      rw [← hp_div]
      exact Nat.div_add_mod p 11
    have hp_pos : 1 ≤ p := by omega
    rcases hbranch r hr with ⟨ch, hget⟩ | hrej
    · have hmem := getChild_mem r nd.chs ch hget
      obtain ⟨_, hcn, hcM1, hcMM, hcval, hch_chk⟩ := certCheckList_mem _ _ _ _ r ch hlist hmem
      have hstep := step_of_cert nd.n nd.M nd.val hM32 hval11 hden hval ch.M ch.val r
        hcM1 hcMM hr hcval
      rw [← hcn] at hstep
      exact walk_cert t ch hch_chk hstep.1 hstep.2 (by omega) m hpref
        (hp_eq.symm.trans hcn.symm) hm11
    · have hnot := reject_of_cert nd.n nd.M nd.val h2M hval11 hden hval r hr hrej
      rw [hp_eq] at hnot
      by_cases ht0 : t = 0
      · subst ht0
        have hp_m : p = m := by simp [p]
        rw [hp_m] at hnot
        intro hdvd4
        exact hnot (dvd_trans (by decide : (11 : ℤ) ∣ 11 ^ 4) hdvd4)
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        exact absurd (hpref t ht1 hp_pos) hnot

private lemma exists_root_pow : ∀ k : ℕ, 11 ≤ k →
    ∃ t : ℕ, 1 ≤ t ∧ 1 ≤ k / 11 ^ t ∧ k / 11 ^ t < 11 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk11
    by_cases hlt : k / 11 < 11
    · exact ⟨1, le_rfl, Nat.div_pos hk11 (by decide), by simpa using hlt⟩
    · obtain ⟨t, ht1, hlo, hhi⟩ := ih (k / 11) (Nat.div_lt_self (by omega) (by decide)) (by omega)
      refine ⟨t + 1, by omega, ?_, ?_⟩
      · rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hlo
      · rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hhi

theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1_H4_R1.H1 := by
  intro k hk11 hpref
  obtain ⟨t, ht1, hlo, hhi⟩ := exists_root_pow k hk11
  have hdvd_rt : (11 : ℤ) ∣ (H (k / 11 ^ t)).num := hpref t ht1 hlo
  have hrc := roots_cert_ok
  have hrr := roots_rat_ok
  have hrt_mem : k / 11 ^ t = 1 ∨ k / 11 ^ t = 2 ∨ k / 11 ^ t = 3 ∨ k / 11 ^ t = 4 ∨
      k / 11 ^ t = 5 ∨ k / 11 ^ t = 6 ∨ k / 11 ^ t = 7 ∨ k / 11 ^ t = 8 ∨
      k / 11 ^ t = 9 ∨ k / 11 ^ t = 10 := by omega
  rcases hrt_mem with h | h | h | h | h | h | h | h | h | h
  · rw [h] at hdvd_rt; exact absurd hdvd_rt hrr.1.2
  · rw [h] at hdvd_rt; exact absurd hdvd_rt hrr.2.1.2
  · exact walk_cert t root_3 hrc.1 hrr.2.2.1.1 hrr.2.2.1.2 (by decide) k hpref h hk11
  · rw [h] at hdvd_rt; exact absurd hdvd_rt hrr.2.2.2.1.2
  · rw [h] at hdvd_rt; exact absurd hdvd_rt hrr.2.2.2.2.1.2
  · rw [h] at hdvd_rt; exact absurd hdvd_rt hrr.2.2.2.2.2.1.2
  · exact walk_cert t root_7 hrc.2.1 hrr.2.2.2.2.2.2.1.1 hrr.2.2.2.2.2.2.1.2 (by decide) k hpref h hk11
  · rw [h] at hdvd_rt; exact absurd hdvd_rt hrr.2.2.2.2.2.2.2.1.2
  · rw [h] at hdvd_rt; exact absurd hdvd_rt hrr.2.2.2.2.2.2.2.2.1.2
  · exact walk_cert t root_10 hrc.2.2 hrr.2.2.2.2.2.2.2.2.2.1 hrr.2.2.2.2.2.2.2.2.2.2 (by decide) k hpref h hk11
