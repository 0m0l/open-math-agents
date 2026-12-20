import OMAStatements.S_mo_283096

open OMA.S_mo_283096
open scoped BigOperators

namespace OMA.P_mo_283096

private lemma count_gap {q a b : ℝ} (hq : 1 < q) (ha : 1 ≤ a) (hab : a < b) :
    (gapIntegers q a b).Finite ∧
    ((gapIntegers q a b).ncard : ℝ) ≤
      (b - a) * (1 - q⁻¹)⁻¹ + Real.log b / Real.log q + 1 := by
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hb : 1 < b := ha.trans_lt hab
  have hlogb : 0 ≤ Real.log b / Real.log q :=
    div_nonneg (Real.log_pos hb).le hlogq.le
  let K := ⌊Real.log b / Real.log q⌋₊ + 1
  let row (k : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.Ioc ⌊a / q ^ k⌋₊ ⌊b / q ^ k⌋₊).image (Prod.mk k)
  let U := (Finset.range K).biUnion row
  have hsub : gapIntegers q a b ⊆ (U : Set (ℕ × ℕ)) := by
    rintro ⟨k, m⟩ hm
    change Odd m ∧ a < q ^ k * (m : ℝ) ∧ q ^ k * (m : ℝ) < b at hm
    obtain ⟨hmOdd, hlo, hhi⟩ := hm
    have hpow : 0 < q ^ k := pow_pos hq0 k
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmOdd.pos
    have hqb : q ^ k < b := by
      exact (le_mul_of_one_le_right hpow.le hm1).trans_lt hhi
    have hk : k ≤ ⌊Real.log b / Real.log q⌋₊ := by
      apply (Nat.le_floor_iff hlogb).mpr
      apply (le_div_iff₀ hlogq).mpr
      rw [← Real.log_pow]
      exact Real.log_le_log hpow hqb.le
    have hmlo : ⌊a / q ^ k⌋₊ < m := by
      have hx : a / q ^ k < (m : ℝ) :=
        (div_lt_iff₀ hpow).mpr (by simpa only [mul_comm] using hlo)
      exact (Nat.floor_lt (div_nonneg (by linarith) hpow.le)).mpr hx
    have hmhi : m ≤ ⌊b / q ^ k⌋₊ := by
      apply Nat.le_floor
      apply (le_div_iff₀ hpow).mpr
      simpa [mul_comm] using hhi.le
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
        Finset.mem_image.mpr ⟨m, Finset.mem_Ioc.mpr ⟨hmlo, hmhi⟩, rfl⟩⟩
  have hrow (k : ℕ) : ((row k).card : ℝ) ≤ (b - a) * (q⁻¹) ^ k + 1 := by
    have hpow : 0 < q ^ k := pow_pos hq0 k
    have hfloor : ⌊a / q ^ k⌋₊ ≤ ⌊b / q ^ k⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right hab.le hpow.le)
    change (((Finset.Ioc ⌊a / q ^ k⌋₊ ⌊b / q ^ k⌋₊).image (Prod.mk k)).card : ℝ) ≤ _
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      Nat.card_Ioc, Nat.cast_sub hfloor]
    rw [inv_pow, ← div_eq_mul_inv, sub_div]
    have h₁ := Nat.floor_le (show 0 ≤ b / q ^ k from div_nonneg (by linarith) hpow.le)
    have h₂ := Nat.lt_floor_add_one (a / q ^ k)
    linarith
  refine ⟨U.finite_toSet.subset hsub, ?_⟩
  have hcard : (gapIntegers q a b).ncard ≤ U.card := by
    simpa using Set.ncard_le_ncard hsub U.finite_toSet
  have hK : (K : ℝ) ≤ Real.log b / Real.log q + 1 := by
    simpa [K] using add_le_add_right (Nat.floor_le hlogb) (1 : ℝ)
  have hgeom : (∑ k ∈ Finset.range K, (q⁻¹) ^ k) ≤ (1 - q⁻¹)⁻¹ := by
    calc
      _ ≤ 1 / (1 - q⁻¹) := by
        apply (le_div_iff₀ (sub_pos.mpr ((inv_lt_one₀ hq0).mpr hq))).mpr
        rw [geom_sum_mul_neg]
        exact sub_le_self _ (pow_nonneg (inv_nonneg.mpr hq0.le) _)
      _ = _ := one_div _
  calc
    ((gapIntegers q a b).ncard : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ k ∈ Finset.range K, ((row k).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.range K) (t := row))
    _ ≤ ∑ k ∈ Finset.range K, ((b - a) * (q⁻¹) ^ k + 1) :=
      Finset.sum_le_sum fun k _ => hrow k
    _ = (b - a) * (∑ k ∈ Finset.range K, (q⁻¹) ^ k) + (K : ℝ) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (b - a) * (1 - q⁻¹)⁻¹ + (Real.log b / Real.log q + 1) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hgeom (sub_nonneg.mpr hab.le)) hK
    _ = _ := by ring

private lemma log_le_log_add_gap {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    Real.log b ≤ Real.log a + (b - a) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hdiv : (b - a) / a ≤ b - a := by
    apply (div_le_iff₀ ha0).mpr
    exact le_mul_of_one_le_right (sub_nonneg.mpr hab.le) ha
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hlog
  rw [sub_div, div_self ha0.ne'] at hdiv
  linarith

lemma cramer_perturbation : type_of% @OMA.S_mo_283096.main := by
  intro q hq _ hCramer
  obtain ⟨C, hC, N, hN⟩ := hCramer
  have hq0 : 0 < q := by linarith
  have hlogq := Real.log_pos hq
  have hgeom : 0 < (1 - q⁻¹)⁻¹ := by
    exact inv_pos.mpr (sub_pos.mpr ((inv_lt_one₀ hq0).mpr hq))
  refine ⟨C * (1 - q⁻¹)⁻¹ + (1 + C) / Real.log q + 1, by positivity, N, ?_⟩
  intro n hn
  let a := tailPrime n
  let b := tailPrime (n + 1)
  have hp := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ha3 : 3 ≤ a := by
    change (3 : ℝ) ≤ (Nat.nth Nat.Prime (n + 1) : ℝ)
    exact_mod_cast (Nat.nth_prime_one_eq_three ▸ hp.monotone (show 1 ≤ n + 1 by omega))
  have ha : 1 ≤ a := by linarith
  have hab : a < b := by
    change (Nat.nth Nat.Prime (n + 1) : ℝ) < (Nat.nth Nat.Prime (n + 1 + 1) : ℝ)
    exact_mod_cast hp (Nat.lt_succ_self (n + 1))
  have hg : b - a ≤ C * Real.log a ^ 2 := hN n hn
  obtain ⟨hfinite, hcount⟩ := count_gap hq ha hab
  refine ⟨hfinite, hcount.trans ?_⟩
  have hl : 1 ≤ Real.log a := by
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    exact Real.exp_one_lt_three.le.trans ha3
  have hlsq : Real.log a ≤ Real.log a ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ Real.log a by linarith)]
  have hlb : Real.log b ≤ (1 + C) * Real.log a ^ 2 := by
    linarith [log_le_log_add_gap ha hab]
  calc
    (b - a) * (1 - q⁻¹)⁻¹ + Real.log b / Real.log q + 1
        ≤ (C * Real.log a ^ 2) * (1 - q⁻¹)⁻¹ +
          ((1 + C) * Real.log a ^ 2) / Real.log q + Real.log a ^ 2 :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hg hgeom.le)
          (div_le_div_of_nonneg_right hlb hlogq.le))
        (hl.trans hlsq)
    _ = _ := by change _ = (_ + _ + 1) * Real.log a ^ 2; ring

end OMA.P_mo_283096

theorem OMA.solution : type_of% @OMA.S_mo_283096.main :=
  OMA.P_mo_283096.cramer_perturbation
