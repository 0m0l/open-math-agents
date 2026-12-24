import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# Hecke stability of the odd-power span of `Δ` modulo 2

We prove `H1` of `PartitionParity.bellaiche_nicolas.even_explicit.R1.H2.R1.H1.R1`: for every odd
prime `p` and every `k : ℕ`, the mod-2 Hecke operator `T_p` sends `Δ ^ (2 * k + 1)` into the
`ZMod 2`-linear span of `{Δ ^ (2 * r + 1) | r : ℕ}`, where `Δ = ∑_{j odd} q ^ (j ^ 2)` mod 2.

Following Nicolas and Serre (*Formes modulaires modulo 2 : l'ordre de nilpotence des opérateurs de
Hecke*, C. R. Acad. Sci. Paris 350 (2012), Section 2, Formula (7)):
1. Using `Δ = (E₄ ^ 3 - E₆ ^ 2) / 1728` and the `q`-expansions of `E₄` and `E₆`, we show that
   `E₄` and `Δ` have integral `q`-expansions with `E₄ ≡ 1 (mod 2)` and
   `Δ ≡ ∑_{j odd} q ^ (j ^ 2) (mod 2)`.
2. We construct the classical Hecke operator `T_p : ModularForm 𝒮ℒ wt → ModularForm 𝒮ℒ wt` via
   the `p + 1` double-coset matrices `!![p, 0; 0, 1]` and `!![1, b; 0, p]` (`0 ≤ b < p`) and prove
   its `q`-expansion formula.
3. For `m = 2 * k + 1`, we express `T_p (Δ ^ m)` integrally in the Victor Miller basis
   `{E₄ ^ (3 * (m - r)) * Δ ^ r | 1 ≤ r ≤ m}` using `ModularForm.sturm_bound_levelOne_nat`, and
   reduce modulo 2 to obtain a `ZMod 2`-linear combination of `Δ ^ r` (`1 ≤ r ≤ m`).
4. Since `T_p (Δ ^ m)` has vanishing even-indexed coefficients while `Δ ^ r` has order `r` and
   leading coefficient `1`, all even powers `r` have coefficient `0`, leaving a combination of odd
   powers of `Δ`.
-/

namespace PartitionParityH1

open Complex UpperHalfPlane ModularGroup ModularForm SlashInvariantForm SlashInvariantFormClass
  ModularFormClass CuspFormClass MatrixGroups EisensteinSeries ArithmeticFunction

open scoped Classical Manifold ModularForm MatrixGroups Real

private lemma intCastRingHom_apply {R : Type*} [Ring R] (z : ℤ) :
    Int.castRingHom R z = (z : R) := rfl

/- ### Part 1: Integral and mod-2 `q`-expansions of `E₄`, `E₆`, and `Δ` -/

private noncomputable def delta2 : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun i : ℕ =>
    if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0

private noncomputable def heckeMod2 (p : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n : ℕ =>
    PowerSeries.coeff (p * n) f + if p ∣ n then PowerSeries.coeff (n / p) f else 0

private def fDiv (d : ℕ) : ℕ := (5 * d ^ 3 + 7 * d ^ 5) / 12

private lemma five_cube_add_seven_fifth_mod_24 (d : ℕ) :
    (5 * d ^ 3 + 7 * d ^ 5) % 24 = if Odd d then 12 else 0 := by
  have hmod : (5 * d ^ 3 + 7 * d ^ 5) % 24 = (5 * (d % 24) ^ 3 + 7 * (d % 24) ^ 5) % 24 := by
    have h1 : d ≡ d % 24 [MOD 24] := (Nat.mod_modEq d 24).symm
    exact ((h1.pow 3).mul_left 5).add ((h1.pow 5).mul_left 7)
  have hodd : Odd d ↔ Odd (d % 24) := by
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  rw [hmod]
  simp only [hodd]
  have hr : d % 24 < 24 := Nat.mod_lt d (by decide)
  interval_cases (d % 24) <;> decide

private lemma twelve_mul_fDiv (d : ℕ) : 12 * fDiv d = 5 * d ^ 3 + 7 * d ^ 5 := by
  have h := five_cube_add_seven_fifth_mod_24 d
  dsimp only [fDiv]
  split_ifs at h <;> omega

private lemma fDiv_mod2 (d : ℕ) : (fDiv d : ZMod 2) = if Odd d then 1 else 0 := by
  have h := five_cube_add_seven_fifth_mod_24 d
  have hpar : fDiv d % 2 = if Odd d then 1 else 0 := by
    dsimp only [fDiv]
    split_ifs at h ⊢ <;> omega
  rw [← Nat.mod_add_div (fDiv d) 2, Nat.cast_add, Nat.cast_mul, hpar]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, add_zero]
  split_ifs <;> simp

private noncomputable def AInt : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (ArithmeticFunction.sigma 3 n : ℤ)

private noncomputable def BInt : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (ArithmeticFunction.sigma 5 n : ℤ)

private noncomputable def DInt : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else ((∑ d ∈ n.divisors, fDiv d : ℕ) : ℤ)

private noncomputable def E4Int : PowerSeries ℤ := 1 + PowerSeries.C 240 * AInt

private noncomputable def E6Int : PowerSeries ℤ := 1 - PowerSeries.C 504 * BInt

private noncomputable def DeltaInt : PowerSeries ℤ :=
  DInt + PowerSeries.C 100 * AInt ^ 2 - PowerSeries.C 147 * BInt ^ 2 +
    PowerSeries.C 8000 * AInt ^ 3

private lemma twelve_mul_DInt :
    PowerSeries.C 12 * DInt = PowerSeries.C 5 * AInt + PowerSeries.C 7 * BInt := by
  ext n
  simp only [PowerSeries.coeff_C_mul, map_add, DInt, AInt, BInt, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hnat : 12 * ∑ d ∈ n.divisors, fDiv d =
        5 * ArithmeticFunction.sigma 3 n + 7 * ArithmeticFunction.sigma 5 n := by
      rw [Finset.mul_sum, ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => twelve_mul_fDiv d
    exact_mod_cast hnat

private lemma mul_1728_DeltaInt :
    PowerSeries.C 1728 * DeltaInt = E4Int ^ 3 - E6Int ^ 2 := by
  have h12 : PowerSeries.C 1728 * DInt =
      PowerSeries.C 720 * AInt + PowerSeries.C 1008 * BInt := by
    have h1 : PowerSeries.C (1728 : ℤ) * DInt =
        PowerSeries.C 144 * (PowerSeries.C 12 * DInt) := by
      rw [← mul_assoc, ← map_mul]
      norm_num
    rw [h1, twelve_mul_DInt, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    norm_num
  have hC : ∀ a b : ℤ, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) := fun a b =>
    (map_mul PowerSeries.C a b).symm
  dsimp only [DeltaInt, E4Int, E6Int]
  calc PowerSeries.C 1728 *
        (DInt + PowerSeries.C 100 * AInt ^ 2 - PowerSeries.C 147 * BInt ^ 2 +
          PowerSeries.C 8000 * AInt ^ 3)
      = PowerSeries.C 1728 * DInt +
          (PowerSeries.C 1728 * PowerSeries.C 100) * AInt ^ 2 -
          (PowerSeries.C 1728 * PowerSeries.C 147) * BInt ^ 2 +
          (PowerSeries.C 1728 * PowerSeries.C 8000) * AInt ^ 3 := by ring
    _ = (PowerSeries.C 720 * AInt + PowerSeries.C 1008 * BInt) +
          PowerSeries.C 172800 * AInt ^ 2 -
          PowerSeries.C 254016 * BInt ^ 2 +
          PowerSeries.C 13824000 * AInt ^ 3 := by
        rw [h12, hC, hC, hC]; norm_num
    _ = (1 + PowerSeries.C 240 * AInt) ^ 3 - (1 - PowerSeries.C 504 * BInt) ^ 2 := by
        have h720 : PowerSeries.C (720 : ℤ) = 3 * PowerSeries.C 240 := by
          rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 by simp, hC]; norm_num
        have h1008 : PowerSeries.C (1008 : ℤ) = 2 * PowerSeries.C 504 := by
          rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 by simp, hC]; norm_num
        have h172800 : PowerSeries.C (172800 : ℤ) = 3 * PowerSeries.C 240 ^ 2 := by
          rw [sq, show (3 : PowerSeries ℤ) = PowerSeries.C 3 by simp, hC, hC]; norm_num
        have h254016 : PowerSeries.C (254016 : ℤ) = PowerSeries.C 504 ^ 2 := by
          rw [sq, hC]; norm_num
        have h13824000 : PowerSeries.C (13824000 : ℤ) = PowerSeries.C 240 ^ 3 := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq, hC, hC]; norm_num
        rw [h720, h1008, h172800, h254016, h13824000]
        ring

private lemma qExpansion_E4_eq :
    qExpansion 1 (E₄ : ModularForm 𝒮ℒ 4) = E4Int.map (Int.castRingHom ℂ) := by
  have hβ : -(2 * (4 : ℕ) / bernoulli 4 : ℂ) = 240 := by
    have h1 := E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 1
    have h2 : (qExpansion 1 (E (k := 4) (by norm_num))).coeff 1 = 240 := E₄_qExpansion_coeff_one
    rw [h2] at h1
    simp only [one_ne_zero, ↓reduceIte, ArithmeticFunction.sigma_one, Nat.cast_one, mul_one] at h1
    exact h1.symm
  ext m
  rw [PowerSeries.coeff_map]
  change (qExpansion 1 (E (k := 4) (by norm_num))).coeff m = _
  rw [E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ m]
  simp only [E4Int, AInt, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk]
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, intCastRingHom_apply, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, hβ]
    simp

private lemma qExpansion_E6_eq :
    qExpansion 1 (E₆ : ModularForm 𝒮ℒ 6) = E6Int.map (Int.castRingHom ℂ) := by
  have hβ : -(2 * (6 : ℕ) / bernoulli 6 : ℂ) = -504 := by
    have h1 := E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ 1
    have h2 : (qExpansion 1 (E (k := 6) (by norm_num))).coeff 1 = -504 := E₆_qExpansion_coeff_one
    rw [h2] at h1
    simp only [one_ne_zero, ↓reduceIte, ArithmeticFunction.sigma_one, Nat.cast_one, mul_one] at h1
    exact h1.symm
  ext m
  rw [PowerSeries.coeff_map]
  change (qExpansion 1 (E (k := 6) (by norm_num))).coeff m = _
  rw [E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ m]
  simp only [E6Int, BInt, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk]
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, intCastRingHom_apply, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, hβ]
    ring

private noncomputable def deltaMF : ModularForm 𝒮ℒ 12 := CuspForm.discriminant

private lemma qExpansion_deltaMF_eq :
    qExpansion 1 deltaMF = DeltaInt.map (Int.castRingHom ℂ) := by
  have hform : (1728 : ℂ) • deltaMF =
      ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2) := by
    ext z
    change (1728 : ℂ) * ModularForm.discriminant z = E₄ z ^ 3 - E₆ z ^ 2
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z]
    ring
  have hq := congrArg (qExpansion 1) (congrArg DFunLike.coe hform)
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    qExpansion_E4_eq, qExpansion_E6_eq, ← map_pow, ← map_pow, ← map_sub,
    ← mul_1728_DeltaInt] at hq
  ext n
  have hn := congrArg (PowerSeries.coeff n) hq
  simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_map,
    PowerSeries.coeff_C_mul, intCastRingHom_apply, Int.cast_mul, Int.cast_ofNat] at hn
  rw [PowerSeries.coeff_map, intCastRingHom_apply]
  have h1728 : (1728 : ℂ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h1728 hn

private lemma map_E4Int_mod2 : E4Int.map (Int.castRingHom (ZMod 2)) = 1 := by
  ext n
  simp only [E4Int, PowerSeries.coeff_map, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, intCastRingHom_apply, Int.cast_mul]
  have h240 : ((240 : ℤ) : ZMod 2) = 0 := by decide
  rw [h240, zero_mul, add_zero]
  split_ifs <;> simp

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    (f ^ 2).coeff n = if Even n then f.coeff (n / 2) else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have hsq : ∀ x : ZMod 2, x * x = x := by decide
  have hpair : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 ≠ p.2),
      f.coeff p.1 * f.coeff p.2 = 0 := by
    let s := (Finset.HasAntidiagonal.antidiagonal n).filter fun p => p.1 < p.2
    let t := (Finset.HasAntidiagonal.antidiagonal n).filter fun p => p.2 < p.1
    have hsplit : (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 ≠ p.2) = s ∪ t := by
      ext p
      simp only [s, t, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hp, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, h⟩ | ⟨hp, h⟩) <;> exact ⟨hp, by omega⟩
    have hdisj : Disjoint s t := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      simp only [s, t, Finset.mem_filter] at hp1 hp2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hst : ∑ p ∈ t, f.coeff p.1 * f.coeff p.2 = ∑ p ∈ s, f.coeff p.1 * f.coeff p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [s, t, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        omega
      · intro p1 _ p2 _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [s, t, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        omega
      · intro p _
        exact mul_comm _ _
    rw [hst, h2]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal n)
    (fun p => p.1 = p.2)]
  have hne : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => ¬ p.1 = p.2),
      f.coeff p.1 * f.coeff p.2 = 0 := hpair
  rw [hne, add_zero]
  by_cases hev : Even n
  · rw [if_pos hev]
    obtain ⟨m, rfl⟩ := hev
    have hdiag : (Finset.HasAntidiagonal.antidiagonal (m + m)).filter (fun p => p.1 = p.2) =
        {(m, m)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton,
        Prod.mk.injEq]
      omega
    rw [hdiag, Finset.sum_singleton, hsq, show (m + m) / 2 = m by omega]
  · rw [if_neg hev]
    have hdiag : (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 = p.2) = ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.notMem_empty,
        iff_false]
      rintro ⟨hab, rfl⟩
      exact hev ⟨a, hab.symm⟩
    rw [hdiag, Finset.sum_empty]

private lemma odd_divisors_mul_two (m : ℕ) (hm : m ≠ 0) :
    (2 * m).divisors.filter Odd = m.divisors.filter Odd := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or, hm, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hd, hodd⟩
    refine ⟨?_, hodd⟩
    have hcop : Nat.Coprime d 2 := by
      rw [Nat.coprime_two_right]
      exact hodd
    exact hcop.dvd_of_dvd_mul_left hd
  · rintro ⟨hd, hodd⟩
    exact ⟨dvd_mul_of_dvd_right hd 2, hodd⟩

private lemma card_divisors_zmod2_of_odd (n : ℕ) (hn : Odd n) :
    ((n.divisors.card : ℕ) : ZMod 2) =
      if ∃ j : ℕ, Odd j ∧ n = j ^ 2 then 1 else 0 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hn
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  let s := n.divisors.filter fun d => d < n / d
  let t := n.divisors.filter fun d => n / d < d
  let e := n.divisors.filter fun d => d = n / d
  have hdisj_st : Disjoint s t := Finset.disjoint_left.mpr fun d h1 h2 => by
    simp only [s, t, Finset.mem_filter] at h1 h2; omega
  have hdisj_e : Disjoint (s ∪ t) e := Finset.disjoint_left.mpr fun d h1 h2 => by
    simp only [s, t, e, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hunion : n.divisors = (s ∪ t) ∪ e := by
    ext d
    simp only [s, t, e, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd; rcases lt_trichotomy d (n / d) with h | h | h
      · exact Or.inl (Or.inl ⟨hd, h⟩)
      · exact Or.inr ⟨hd, h⟩
      · exact Or.inl (Or.inr ⟨hd, h⟩)
    · rintro ((⟨hd, _⟩ | ⟨hd, _⟩) | ⟨hd, _⟩) <;> exact hd
  have hcard_st : s.card = t.card := by
    refine Finset.card_bij (fun d _ => n / d) ?_ ?_ ?_
    · intro d hd
      simp only [s, t, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hn0⟩, ?_⟩
      rw [Nat.div_div_self hd.1.1 hn0]
      exact hd.2
    · intro d1 h1 d2 h2 heq
      simp only [s, Finset.mem_filter, Nat.mem_divisors] at h1 h2
      have h1' := Nat.div_div_self h1.1.1 hn0
      have h2' := Nat.div_div_self h2.1.1 hn0
      rw [← h1', ← h2', heq]
    · intro d hd
      simp only [s, t, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      refine ⟨n / d, ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hn0⟩, ?_⟩, Nat.div_div_self hd.1.1 hn0⟩
      rw [Nat.div_div_self hd.1.1 hn0]
      exact hd.2
  rw [hunion, Finset.card_union_of_disjoint hdisj_e, Finset.card_union_of_disjoint hdisj_st,
    hcard_st, Nat.cast_add, Nat.cast_add, h2, zero_add]
  by_cases hex : ∃ j : ℕ, Odd j ∧ n = j ^ 2
  · rw [if_pos hex]
    obtain ⟨j, _, hj⟩ := hex
    have hj0 : 0 < j := by
      by_contra h0
      have : j = 0 := by omega
      subst this; simp at hj; exact hn0 hj
    have he_eq : e = {j} := by
      ext d
      simp only [e, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd, _⟩, hdeq⟩
        have hsq : d * d = n := by
          conv_lhs => rhs; rw [hdeq]
          exact Nat.mul_div_cancel' hd
        have : d ^ 2 = j ^ 2 := by rw [sq, hsq, hj]
        nlinarith
      · rintro rfl
        refine ⟨⟨⟨d, by rw [hj, sq]⟩, hn0⟩, ?_⟩
        rw [hj, sq, Nat.mul_div_cancel d hj0]
    rw [he_eq, Finset.card_singleton, Nat.cast_one]
  · rw [if_neg hex]
    have he_eq : e = ∅ := by
      ext d
      simp only [e, Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hd, _⟩, hdeq⟩
      apply hex
      have hsq : d * d = n := by
        conv_lhs => rhs; rw [hdeq]
        exact Nat.mul_div_cancel' hd
      have hodd_d : Odd d := by
        rcases Nat.even_or_odd d with ⟨k, rfl⟩ | hodd
        · exfalso
          have : Even n := ⟨k * (k + k), by rw [← hsq]; ring⟩
          exact (Nat.not_even_iff_odd.mpr hn) this
        · exact hodd
      exact ⟨d, hodd_d, by rw [sq, hsq]⟩
    rw [he_eq, Finset.card_empty, Nat.cast_zero]

private lemma map_DeltaInt_mod2 : DeltaInt.map (Int.castRingHom (ZMod 2)) = delta2 := by
  let B2 : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    if n = 0 then 0 else ((n.divisors.filter Odd).card : ZMod 2)
  have hB2 : BInt.map (Int.castRingHom (ZMod 2)) = B2 := by
    ext n
    simp only [BInt, B2, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      rw [intCastRingHom_apply, Int.cast_natCast, ArithmeticFunction.sigma_apply, Nat.cast_sum,
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Nat.cast_pow, ← Nat.mod_add_div d 2, Nat.cast_add, Nat.cast_mul]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, add_zero]
      rcases Nat.mod_two_eq_zero_or_one d with hd | hd
      · simp [hd]
      · simp [hd]
  have hD2 : DInt.map (Int.castRingHom (ZMod 2)) = B2 := by
    ext n
    simp only [DInt, B2, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      rw [intCastRingHom_apply, Int.cast_natCast, Nat.cast_sum, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [fDiv_mod2 d]
      split_ifs <;> simp
  have hDelta2 : DeltaInt.map (Int.castRingHom (ZMod 2)) = B2 + B2 ^ 2 := by
    simp only [DeltaInt, map_add, map_sub, map_mul, map_pow, PowerSeries.map_C,
      intCastRingHom_apply, hD2, hB2]
    have h100 : ((100 : ℤ) : ZMod 2) = 0 := by decide
    have h147 : ((147 : ℤ) : ZMod 2) = 1 := by decide
    have h8000 : ((8000 : ℤ) : ZMod 2) = 0 := by decide
    have hC0 : PowerSeries.C (0 : ZMod 2) = 0 := map_zero _
    have hC1 : PowerSeries.C (1 : ZMod 2) = 1 := map_one _
    have hnegB : -(B2 ^ 2) = B2 ^ 2 := by
      have hneg2 : ∀ x : ZMod 2, -x = x := by decide
      ext n
      simp [hneg2]
    rw [h100, h147, h8000, hC0, hC1, zero_mul, add_zero, one_mul, zero_mul, add_zero,
      sub_eq_add_neg, hnegB]
  rw [hDelta2]
  ext n
  rw [map_add, coeff_sq_zmod2]
  simp only [B2, delta2, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst hn
    have hnot : ¬ ∃ j : ℕ, Odd j ∧ 0 = j ^ 2 := by
      rintro ⟨j, hodd, hj⟩
      have : j = 0 := by nlinarith
      subst this; exact Nat.not_odd_zero hodd
    rw [if_pos rfl, if_pos Even.zero, if_neg hnot]
    simp
  · simp only [hn, ↓reduceIte]
    rcases Nat.even_or_odd n with hev | hodd
    · rw [if_pos hev]
      have hnot : ¬ ∃ j : ℕ, Odd j ∧ n = j ^ 2 := by
        rintro ⟨j, hjodd, rfl⟩
        have : Odd (j ^ 2) := hjodd.pow
        exact (Nat.not_even_iff_odd.mpr this) hev
      rw [if_neg hnot]
      obtain ⟨m, rfl⟩ := hev
      have hm0 : m ≠ 0 := by omega
      have hhalf : (m + m) / 2 = m := by omega
      rw [hhalf, if_neg hm0, show m + m = 2 * m by omega, odd_divisors_mul_two m hm0]
      have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      exact h2 _
    · have hnotev : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
      rw [if_neg hnotev, add_zero]
      have hfilt : n.divisors.filter Odd = n.divisors := by
        rw [Finset.filter_eq_self]
        intro d hd
        exact hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
      rw [hfilt]
      exact card_divisors_zmod2_of_odd n hodd

/- ### Part 2: Classical Hecke operator `T_p` on `ModularForm 𝒮ℒ wt` -/

private noncomputable def matInf (p : ℕ) (hp : p.Prime) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, hp.ne_zero])

private noncomputable def matB (p : ℕ) (hp : p.Prime) (b : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (b : ℝ); 0, (p : ℝ)]
    (by simp [Matrix.det_fin_two, hp.ne_zero])

private lemma val_matInf (p : ℕ) (hp : p.Prime) :
    (matInf p hp : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := rfl

private lemma val_matB (p : ℕ) (hp : p.Prime) (b : ℕ) :
    (matB p hp b : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (b : ℝ); 0, (p : ℝ)] := rfl

private lemma det_matInf (p : ℕ) (hp : p.Prime) : (matInf p hp).det.val = (p : ℝ) := by
  simp [matInf, Matrix.det_fin_two]

private lemma det_matB (p : ℕ) (hp : p.Prime) (b : ℕ) : (matB p hp b).det.val = (p : ℝ) := by
  simp [matB, Matrix.det_fin_two]

private lemma coe_SL_map_apply (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ⟨A, hA⟩ : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) i j = (A i j : ℝ) := rfl

private def matTp (p : ℕ) : SL(2, ℤ) :=
  ⟨!![1, (p : ℤ); 0, 1], by simp [Matrix.det_fin_two_of]⟩

private lemma matInf_mul_T (p : ℕ) (hp : p.Prime) :
    matInf p hp * (ModularGroup.T : GL (Fin 2) ℝ) =
      (matTp p : GL (Fin 2) ℝ) * matInf p hp := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, val_matInf, ModularGroup.coe_T, matTp,
      coe_SL_map_apply]

private lemma matB_mul_T_lt (p : ℕ) (hp : p.Prime) (b : ℕ) :
    matB p hp b * (ModularGroup.T : GL (Fin 2) ℝ) = matB p hp (b + 1) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, val_matB, ModularGroup.coe_T, Nat.cast_add,
      Nat.cast_one, add_comm]

private lemma matB_last_mul_T (p : ℕ) (hp : p.Prime) :
    matB p hp (p - 1) * (ModularGroup.T : GL (Fin 2) ℝ) =
      (ModularGroup.T : GL (Fin 2) ℝ) * matB p hp 0 := by
  have hp1 : 1 ≤ p := hp.one_le
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, val_matB, ModularGroup.coe_T, Nat.cast_sub hp1]

private lemma matInf_mul_S (p : ℕ) (hp : p.Prime) :
    matInf p hp * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * matB p hp 0 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, val_matInf, val_matB, ModularGroup.coe_S]

private lemma matB_zero_mul_S (p : ℕ) (hp : p.Prime) :
    matB p hp 0 * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * matInf p hp := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, val_matInf, val_matB, ModularGroup.coe_S]

private noncomputable def invNeg (p : ℕ) (b : ℕ) : ℕ := (-(b : ZMod p)⁻¹).val

private lemma invNeg_mem_Ico {p b : ℕ} (hp : p.Prime) (hb : b ∈ Finset.Ico 1 p) :
    invNeg p b ∈ Finset.Ico 1 p := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [Finset.mem_Ico] at hb ⊢
  have hne : (b : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hne' : (-(b : ZMod p)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hne)
  have hval_ne : invNeg p b ≠ 0 := by
    intro h0
    apply hne'
    have h1 : ((invNeg p b : ℕ) : ZMod p) = -(b : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
    rw [h0, Nat.cast_zero] at h1
    exact h1.symm
  have hlt : invNeg p b < p := ZMod.val_lt _
  omega

private lemma invNeg_invNeg {p b : ℕ} (hp : p.Prime) (hb : b ∈ Finset.Ico 1 p) :
    invNeg p (invNeg p b) = b := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [Finset.mem_Ico] at hb
  dsimp only [invNeg]
  have hcast : (((-(b : ZMod p)⁻¹).val : ℕ) : ZMod p) = -(b : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
  rw [hcast, inv_neg, inv_inv, neg_neg, ZMod.val_natCast_of_lt hb.2]

private lemma matB_mul_S_eq_gamma {p b : ℕ} (hp : p.Prime) (hb : b ∈ Finset.Ico 1 p) :
    ∃ γ : SL(2, ℤ),
      matB p hp b * (ModularGroup.S : GL (Fin 2) ℝ) =
        (γ : GL (Fin 2) ℝ) * matB p hp (invNeg p b) := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [Finset.mem_Ico] at hb
  have hne : (b : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hmul : ((b * invNeg p b + 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      show (invNeg p b : ZMod p) = -(b : ZMod p)⁻¹ from ZMod.natCast_zmod_val _,
      mul_neg, mul_inv_cancel₀ hne, neg_add_cancel]
  have hdvd : p ∣ b * invNeg p b + 1 := (ZMod.natCast_eq_zero_iff _ p).mp hmul
  obtain ⟨q, hq⟩ := hdvd
  have hdet : Matrix.det !![(b : ℤ), -(q : ℤ); (p : ℤ), -(invNeg p b : ℤ)] = 1 := by
    rw [Matrix.det_fin_two_of]
    have hqz : (b : ℤ) * (invNeg p b : ℤ) + 1 = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
    linarith
  refine ⟨⟨!![(b : ℤ), -(q : ℤ); (p : ℤ), -(invNeg p b : ℤ)], hdet⟩, ?_⟩
  have hqr : (b : ℝ) * (invNeg p b : ℝ) + 1 = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, val_matB, ModularGroup.coe_S,
      coe_SL_map_apply] <;>
    linarith

private noncomputable def heckeFun (p : ℕ) (hp : p.Prime) (wt : ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  (f ∣[wt] matInf p hp) + ∑ b ∈ Finset.range p, (f ∣[wt] matB p hp b)

private lemma heckeFun_slash_T (p : ℕ) (hp : p.Prime) (wt : ℤ) (f : ModularForm 𝒮ℒ wt) :
    heckeFun p hp wt f ∣[wt] ModularGroup.T = heckeFun p hp wt f := by
  have hinv : ∀ γ : SL(2, ℤ), (f : ℍ → ℂ) ∣[wt] (γ : GL (Fin 2) ℝ) = f :=
    fun γ => f.slash_action_eq' _ ⟨γ, rfl⟩
  dsimp only [heckeFun]
  rw [SlashAction.add_slash, SlashAction.sum_slash]
  congr 1
  · rw [SL_slash, ← SlashAction.slash_mul, matInf_mul_T, SlashAction.slash_mul, hinv]
  · refine Finset.sum_bij (fun b _ => (b + 1) % p) ?_ ?_ ?_ ?_
    · intro b _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    · intro b1 hb1 b2 hb2 heq
      rw [Finset.mem_range] at hb1 hb2
      by_cases h1 : b1 + 1 < p <;> by_cases h2 : b2 + 1 < p
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
      · have hb2' : b2 + 1 = p := by omega
        rw [Nat.mod_eq_of_lt h1, hb2', Nat.mod_self] at heq; omega
      · have hb1' : b1 + 1 = p := by omega
        rw [hb1', Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
      · omega
    · intro b hb
      rw [Finset.mem_range] at hb
      by_cases h0 : b = 0
      · refine ⟨p - 1, Finset.mem_range.mpr (by have := hp.pos; omega), ?_⟩
        rw [Nat.sub_add_cancel hp.one_le, Nat.mod_self, h0]
      · refine ⟨b - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hb]
    · intro b hb
      rw [Finset.mem_range] at hb
      rw [SL_slash, ← SlashAction.slash_mul]
      by_cases hlt : b + 1 < p
      · rw [Nat.mod_eq_of_lt hlt, matB_mul_T_lt]
      · have hb' : b = p - 1 := by omega
        have hmod : (b + 1) % p = 0 := by rw [hb', Nat.sub_add_cancel hp.one_le, Nat.mod_self]
        rw [hmod, hb', matB_last_mul_T, SlashAction.slash_mul, hinv]

private lemma heckeFun_slash_S (p : ℕ) (hp : p.Prime) (wt : ℤ) (f : ModularForm 𝒮ℒ wt) :
    heckeFun p hp wt f ∣[wt] ModularGroup.S = heckeFun p hp wt f := by
  have hinv : ∀ γ : SL(2, ℤ), (f : ℍ → ℂ) ∣[wt] (γ : GL (Fin 2) ℝ) = f :=
    fun γ => f.slash_action_eq' _ ⟨γ, rfl⟩
  have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext b
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hp.pos
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
  have hdecomp : heckeFun p hp wt f =
      (((f : ℍ → ℂ) ∣[wt] matInf p hp) + ((f : ℍ → ℂ) ∣[wt] matB p hp 0)) +
        ∑ b ∈ Finset.Ico 1 p, ((f : ℍ → ℂ) ∣[wt] matB p hp b) := by
    ext τ
    change ((f : ℍ → ℂ) ∣[wt] matInf p hp) τ +
      (∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[wt] matB p hp b)) τ = _
    rw [hsplit, Finset.sum_insert hnotmem]
    simp only [Pi.add_apply]
    ring
  rw [hdecomp, SlashAction.add_slash, SlashAction.add_slash, SlashAction.sum_slash]
  congr 1
  · rw [SL_slash, ← SlashAction.slash_mul, matInf_mul_S, SlashAction.slash_mul, hinv,
      SL_slash, ← SlashAction.slash_mul, matB_zero_mul_S, SlashAction.slash_mul, hinv, add_comm]
  · refine Finset.sum_bij (fun b _ => invNeg p b) ?_ ?_ ?_ ?_
    · intro b hb; exact invNeg_mem_Ico hp hb
    · intro b1 hb1 b2 hb2 heq
      have h1 := invNeg_invNeg hp hb1
      have h2 := invNeg_invNeg hp hb2
      rw [← h1, ← h2, heq]
    · intro b hb
      exact ⟨invNeg p b, invNeg_mem_Ico hp hb, invNeg_invNeg hp hb⟩
    · intro b hb
      obtain ⟨γ, hγ⟩ := matB_mul_S_eq_gamma hp hb
      rw [SL_slash, ← SlashAction.slash_mul, hγ, SlashAction.slash_mul, hinv]

private noncomputable def heckeOp (p : ℕ) (hp : p.Prime) (wt : ℤ) (f : ModularForm 𝒮ℒ wt) :
    ModularForm 𝒮ℒ wt where
  toFun := heckeFun p hp wt f
  slash_action_eq' A hA := by
    obtain ⟨γ, rfl⟩ := hA
    exact slash_action_generators_SL2Z (heckeFun_slash_S p hp wt f)
      (heckeFun_slash_T p hp wt f) γ
  holo' := by
    dsimp only [heckeFun]
    refine (f.holo'.slash wt (matInf p hp)).add ?_
    have hsum : ∀ s : Finset ℕ,
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (∑ b ∈ s, ((f : ℍ → ℂ) ∣[wt] matB p hp b)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact fun _ => mdifferentiableAt_const
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (f.holo'.slash wt (matB p hp a)).add ih
    exact hsum (Finset.range p)
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (heckeFun_slash_S p hp wt f)
      (heckeFun_slash_T p hp wt f) γ]
    dsimp only [heckeFun]
    have hbdd_inf : IsBoundedAtImInfty ((f : ℍ → ℂ) ∣[wt] matInf p hp) :=
      (ModularFormClass.bdd_at_infty f).slash wt (by simp [val_matInf])
    have hbdd_sum : ∀ s : Finset ℕ, IsBoundedAtImInfty (∑ b ∈ s, ((f : ℍ → ℂ) ∣[wt] matB p hp b)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact zero_form_isBoundedAtImInfty
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((ModularFormClass.bdd_at_infty f).slash wt (by simp [val_matB])).add ih
    exact hbdd_inf.add (hbdd_sum (Finset.range p))

private lemma coe_matInf_smul (p : ℕ) (hp : p.Prime) (τ : ℍ) :
    ((matInf p hp • τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
  have hdet : 0 < (matInf p hp).det.val := by
    rw [det_matInf]
    exact_mod_cast hp.pos
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, val_matInf]

private lemma coe_matB_smul (p : ℕ) (hp : p.Prime) (b : ℕ) (τ : ℍ) :
    ((matB p hp b • τ : ℍ) : ℂ) = ((τ : ℂ) + (b : ℂ)) / (p : ℂ) := by
  have hdet : 0 < (matB p hp b).det.val := by
    rw [det_matB]
    exact_mod_cast hp.pos
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, val_matB]

private lemma slash_matInf_apply (p : ℕ) (hp : p.Prime) (wt : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[wt] matInf p hp) τ = (p : ℂ) ^ (wt - 1) * f (matInf p hp • τ) := by
  have hdet : 0 < (matInf p hp).det.val := by
    rw [det_matInf]
    exact_mod_cast hp.pos
  have hdenom : UpperHalfPlane.denom (matInf p hp) τ = 1 := by
    simp [UpperHalfPlane.denom, val_matInf]
  rw [ModularForm.slash_apply, hdenom, one_zpow, mul_one, det_matInf,
    abs_of_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p), Complex.ofReal_natCast]
  dsimp only [UpperHalfPlane.σ]
  rw [if_pos hdet, ContinuousAlgEquiv.refl_apply, mul_comm]

private lemma slash_matB_apply (p : ℕ) (hp : p.Prime) (wt : ℤ) (f : ℍ → ℂ) (b : ℕ) (τ : ℍ) :
    (f ∣[wt] matB p hp b) τ = (p : ℂ)⁻¹ * f (matB p hp b • τ) := by
  have hdet : 0 < (matB p hp b).det.val := by
    rw [det_matB]
    exact_mod_cast hp.pos
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdenom : UpperHalfPlane.denom (matB p hp b) τ = (p : ℂ) := by
    simp [UpperHalfPlane.denom, val_matB]
  rw [ModularForm.slash_apply, hdenom, det_matB,
    abs_of_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p), Complex.ofReal_natCast]
  dsimp only [UpperHalfPlane.σ]
  rw [if_pos hdet, ContinuousAlgEquiv.refl_apply, mul_assoc, ← zpow_add₀ hp0,
    show wt - 1 + -wt = (-1 : ℤ) by ring, zpow_neg_one, mul_comm]

private lemma sum_root_of_unity (p : ℕ) (hp : p.Prime) (m : ℕ) :
    (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * m * b / p) =
      if p ∣ m then 1 else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / p)
  have hpow : ∀ b : ℕ, Complex.exp (2 * Real.pi * Complex.I * m * b / p) = ζ ^ b := by
    intro b
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  by_cases hdvd : p ∣ m
  · rw [if_pos hdvd]
    obtain ⟨k, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [Nat.cast_mul, show 2 * ↑Real.pi * Complex.I * ((p : ℂ) * (k : ℂ)) / (p : ℂ) =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp [hp0],
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hζ1, hp0]
  · rw [if_neg hdvd]
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmk : (m : ℂ) / (p : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        have : 2 * ↑Real.pi * Complex.I * ((m : ℂ) / (p : ℂ)) =
            2 * ↑Real.pi * Complex.I * (k : ℂ) := by
          calc 2 * ↑Real.pi * Complex.I * ((m : ℂ) / (p : ℂ))
              = 2 * ↑Real.pi * Complex.I * (m : ℂ) / (p : ℂ) := by ring
            _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
            _ = 2 * ↑Real.pi * Complex.I * (k : ℂ) := by ring
        exact this
      have hmz : (m : ℂ) = (p : ℂ) * (k : ℂ) := by
        have := congrArg (· * (p : ℂ)) hmk
        simp only [div_mul_cancel₀ _ hp0] at this
        rw [this, mul_comm]
      have hmi : (m : ℤ) = (p : ℤ) * k := by exact_mod_cast hmz
      have hkd : (p : ℤ) ∣ (m : ℤ) := ⟨k, hmi⟩
      exact hdvd (Int.ofNat_dvd.mp hkd)
    have hζp : ζ ^ p = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul,
        show (p : ℂ) * (2 * ↑Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) =
          (m : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp [hp0],
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hsum0 : ∑ b ∈ Finset.range p, ζ ^ b = 0 := by
      have hgeom := geom_sum_mul ζ p
      rw [hζp, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)
    rw [hsum0, mul_zero]

private lemma qExpansion_heckeOp_coeff (p : ℕ) (hp : p.Prime) (wt : ℤ) (f : ModularForm 𝒮ℒ wt)
    (n : ℕ) :
    (qExpansion 1 (heckeOp p hp wt f)).coeff n =
      (qExpansion 1 f).coeff (p * n) +
        if p ∣ n then (p : ℂ) ^ (wt - 1) * (qExpansion 1 f).coeff (n / p) else 0 := by
  set c : ℕ → ℂ := fun m => (qExpansion 1 f).coeff m
  set d : ℕ → ℂ := fun n =>
    c (p * n) + if p ∣ n then (p : ℂ) ^ (wt - 1) * c (n / p) else 0
  suffices hsum : ∀ τ : ℍ,
      HasSum (fun m => d m • Function.Periodic.qParam (1 : ℝ) τ ^ m) (heckeOp p hp wt f τ) by
    have huniq := ModularFormClass.qExpansion_coeff_unique (F := ModularForm 𝒮ℒ wt) (Γ := 𝒮ℒ)
      (k := wt) (h := 1) (c := d) (f := heckeOp p hp wt f)
      one_pos one_mem_strictPeriods_SL hsum n
    exact huniq.symm
  intro τ
  have hmul_inj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne_zero
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  /- Term 1: ((f : ℍ → ℂ) ∣[wt] matInf p hp) τ -/
  have hq_inf : Function.Periodic.qParam (1 : ℝ) ((matInf p hp • τ : ℍ) : ℂ) =
      Function.Periodic.qParam (1 : ℝ) τ ^ p := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, coe_matInf_smul]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have h1_base : HasSum (fun m : ℕ => ((p : ℂ) ^ (wt - 1) * c m) *
      Function.Periodic.qParam (1 : ℝ) τ ^ (p * m)) (((f : ℍ → ℂ) ∣[wt] matInf p hp) τ) := by
    rw [slash_matInf_apply]
    have h0 := (ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL
      (matInf p hp • τ)).mul_left ((p : ℂ) ^ (wt - 1))
    have hfun : (fun i : ℕ => (p : ℂ) ^ (wt - 1) * ((qExpansion 1 f).coeff i *
        Function.Periodic.qParam (1 : ℝ) ((matInf p hp • τ : ℍ) : ℂ) ^ i)) =
        (fun m : ℕ => ((p : ℂ) ^ (wt - 1) * c m) *
          Function.Periodic.qParam (1 : ℝ) τ ^ (p * m)) := by
      ext m
      rw [hq_inf, ← pow_mul]
      dsimp only [c]
      ring
    rwa [hfun] at h0
  have h1 : HasSum (fun m : ℕ =>
      (if p ∣ m then (p : ℂ) ^ (wt - 1) * c (m / p) else 0) *
        Function.Periodic.qParam (1 : ℝ) τ ^ m)
      (((f : ℍ → ℂ) ∣[wt] matInf p hp) τ) := by
    refine (hmul_inj.hasSum_iff ?_).mp ?_
    · intro x hx
      have hndvd : ¬ p ∣ x := fun ⟨k, hk⟩ => hx ⟨k, hk.symm⟩
      simp [hndvd]
    · convert h1_base using 1
      ext m
      simp [dvd_mul_right, Nat.mul_div_right m hp.pos]
  /- Term 2: ∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[wt] matB p hp b) τ -/
  have hq_b : ∀ b : ℕ, Function.Periodic.qParam (1 : ℝ) ((matB p hp b • τ : ℍ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * τ / p) *
        Complex.exp (2 * Real.pi * Complex.I * b / p) := by
    intro b
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, coe_matB_smul, ← Complex.exp_add]
    congr 1
    ring
  have h2_each : ∀ b ∈ Finset.range p,
      HasSum (fun m : ℕ => (p : ℂ)⁻¹ * (c m * Complex.exp (2 * Real.pi * Complex.I * τ / p) ^ m *
        Complex.exp (2 * Real.pi * Complex.I * m * b / p)))
        (((f : ℍ → ℂ) ∣[wt] matB p hp b) τ) := by
    intro b _
    rw [slash_matB_apply]
    have h0 := (ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL
      (matB p hp b • τ)).mul_left (p : ℂ)⁻¹
    have hfun : (fun i : ℕ => (p : ℂ)⁻¹ * ((qExpansion 1 f).coeff i *
        Function.Periodic.qParam (1 : ℝ) ((matB p hp b • τ : ℍ) : ℂ) ^ i)) =
        (fun m : ℕ => (p : ℂ)⁻¹ * (c m * Complex.exp (2 * Real.pi * Complex.I * τ / p) ^ m *
          Complex.exp (2 * Real.pi * Complex.I * m * b / p))) := by
      ext m
      have hpow_b : Complex.exp (2 * Real.pi * Complex.I * b / p) ^ m =
          Complex.exp (2 * Real.pi * Complex.I * m * b / p) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        ring
      rw [hq_b b, mul_pow, hpow_b]
      dsimp only [c]
      ring
    rwa [hfun] at h0
  have h2_sum := hasSum_sum h2_each
  have h2_collapsed : HasSum (fun m : ℕ =>
      (if p ∣ m then c m * Complex.exp (2 * Real.pi * Complex.I * τ / p) ^ m else 0))
      (∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[wt] matB p hp b) τ) := by
    convert h2_sum using 1
    ext m
    have hfac : ∑ b ∈ Finset.range p, (p : ℂ)⁻¹ *
        (c m * Complex.exp (2 * Real.pi * Complex.I * τ / p) ^ m *
          Complex.exp (2 * Real.pi * Complex.I * m * b / p)) =
        c m * Complex.exp (2 * Real.pi * Complex.I * τ / p) ^ m *
          ((p : ℂ)⁻¹ * ∑ b ∈ Finset.range p,
            Complex.exp (2 * Real.pi * Complex.I * m * b / p)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hfac, sum_root_of_unity p hp m]
    split_ifs <;> simp
  have h2 : HasSum (fun n : ℕ => c (p * n) * Function.Periodic.qParam (1 : ℝ) τ ^ n)
      (∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[wt] matB p hp b) τ) := by
    have hback := (hmul_inj.hasSum_iff (f := fun m : ℕ =>
        if p ∣ m then c m * Complex.exp (2 * Real.pi * Complex.I * τ / p) ^ m else 0) ?_).mpr
      h2_collapsed
    · convert hback using 1
      ext n
      simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, Function.Periodic.qParam,
        Complex.ofReal_one, div_one]
      congr 1
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      field_simp [hp0]
      rw [Nat.cast_mul]
      ring
    · intro x hx
      have hndvd : ¬ p ∣ x := fun ⟨k, hk⟩ => hx ⟨k, hk.symm⟩
      simp [hndvd]
  /- Combine Term 2 + Term 1 -/
  have hcomb := h2.add h1
  have hval : (∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[wt] matB p hp b) τ) +
      ((f : ℍ → ℂ) ∣[wt] matInf p hp) τ = heckeOp p hp wt f τ := by
    change (∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[wt] matB p hp b) τ) +
        ((f : ℍ → ℂ) ∣[wt] matInf p hp) τ =
      ((f : ℍ → ℂ) ∣[wt] matInf p hp) τ +
        (∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[wt] matB p hp b)) τ
    rw [Finset.sum_apply]
    ring
  rw [hval] at hcomb
  convert hcomb using 1
  ext n
  dsimp only [d]
  rw [smul_eq_mul, add_mul]

/- ### Part 3: Integral Victor Miller basis and Sturm bound -/

private noncomputable def vmBasis (m r : ℕ) : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) :=
  if hr : r ≤ m then
    ModularForm.mcast (by push_cast; omega)
      ((E₄.pow (3 * (m - r))).mul (deltaMF.pow r))
  else 0

private noncomputable def vmBasisInt (m r : ℕ) : PowerSeries ℤ :=
  E4Int ^ (3 * (m - r)) * DeltaInt ^ r

private lemma qExpansion_vmBasis {m r : ℕ} (hr : r ≤ m) :
    qExpansion 1 (vmBasis m r) = (vmBasisInt m r).map (Int.castRingHom ℂ) := by
  simp only [vmBasis, hr, ↓reduceDIte, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    qExpansion_E4_eq, qExpansion_deltaMF_eq, vmBasisInt, map_mul, map_pow]

private lemma DeltaInt_coeff_zero : DeltaInt.coeff 0 = 0 := by
  have h := congrArg (PowerSeries.coeff 0) qExpansion_deltaMF_eq
  have h0 : (qExpansion 1 deltaMF).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  rw [h0, PowerSeries.coeff_map, intCastRingHom_apply] at h
  exact_mod_cast h.symm

private lemma DeltaInt_coeff_one : DeltaInt.coeff 1 = 1 := by
  have h := congrArg (PowerSeries.coeff 1) qExpansion_deltaMF_eq
  have h1 : (qExpansion 1 deltaMF).coeff 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
  rw [h1, PowerSeries.coeff_map, intCastRingHom_apply] at h
  exact_mod_cast h.symm

private lemma E4Int_coeff_zero : E4Int.coeff 0 = 1 := by
  simp [E4Int, AInt]

private lemma coeff_pow_lt {R : Type*} [CommSemiring R] {f : PowerSeries R}
    (hf0 : f.coeff 0 = 0) : ∀ r j : ℕ, j < r → (f ^ r).coeff j = 0 := by
  intro r
  induction r with
  | zero => intro j hj; omega
  | succ r ih =>
    intro j hj
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, hf0, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_pow_self {R : Type*} [CommSemiring R] {f : PowerSeries R}
    (hf0 : f.coeff 0 = 0) (hf1 : f.coeff 1 = 1) : ∀ r : ℕ, (f ^ r).coeff r = 1 := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hmem : (r, 1) ∈ Finset.HasAntidiagonal.antidiagonal (r + 1) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [Finset.sum_eq_single (r, 1)]
    · rw [ih, hf1, mul_one]
    · intro p hp hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, hf0, mul_zero]
      · have hp1 : p.1 < r := by
          rcases lt_or_eq_of_le (show p.1 ≤ r by omega) with hlt | heq
          · exact hlt
          · exfalso; apply hne; exact Prod.ext heq (by omega)
        rw [coeff_pow_lt hf0 r p.1 hp1, zero_mul]
    · intro hnot; exact (hnot hmem).elim

private lemma vmBasisInt_coeff_lt (m r j : ℕ) (hj : j < r) :
    (vmBasisInt m r).coeff j = 0 := by
  dsimp only [vmBasisInt]
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_pow_lt DeltaInt_coeff_zero r p.2 (by omega), mul_zero]

private lemma vmBasisInt_coeff_self (m r : ℕ) : (vmBasisInt m r).coeff r = 1 := by
  dsimp only [vmBasisInt]
  rw [PowerSeries.coeff_mul]
  have hmem : (0, r) ∈ Finset.HasAntidiagonal.antidiagonal r := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  rw [Finset.sum_eq_single (0, r)]
  · have he0 : (E4Int ^ (3 * (m - r))).coeff 0 = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
        E4Int_coeff_zero, one_pow]
    rw [he0, coeff_pow_self DeltaInt_coeff_zero DeltaInt_coeff_one r, one_mul]
  · intro p hp hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2 : p.2 < r := by
      rcases lt_or_eq_of_le (show p.2 ≤ r by omega) with hlt | heq
      · exact hlt
      · exfalso; apply hne; exact Prod.ext (by omega) heq
    rw [coeff_pow_lt DeltaInt_coeff_zero r p.2 hp2, mul_zero]
  · intro hnot; exact (hnot hmem).elim

private lemma qExpansion_finset_sum {ι : Type*} {wt : ℤ} (s : Finset ι)
    (g : ι → ModularForm 𝒮ℒ wt) :
    qExpansion 1 (⇑(∑ i ∈ s, g i)) = ∑ i ∈ s, qExpansion 1 ⇑(g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [UpperHalfPlane.qExpansion_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hcoe : (⇑(g a + ∑ i ∈ s, g i) : ℍ → ℂ) = ⇑(g a) + ⇑(∑ i ∈ s, g i) := rfl
    rw [hcoe, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, ih]

private lemma victor_miller_int_span (m : ℕ) (F : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ))
    (FInt : PowerSeries ℤ) (hF : qExpansion 1 F = FInt.map (Int.castRingHom ℂ))
    (hF0 : FInt.coeff 0 = 0) :
    ∃ c : ℕ → ℤ, FInt = ∑ r ∈ Finset.Icc 1 m, PowerSeries.C (c r) * vmBasisInt m r := by
  have hstep : ∀ t ≤ m, ∃ c : ℕ → ℤ, ∀ j ≤ t,
      (FInt - ∑ r ∈ Finset.Icc 1 t, PowerSeries.C (c r) * vmBasisInt m r).coeff j = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      simp [hF0]
    | succ t ih =>
      intro ht
      obtain ⟨c, hc⟩ := ih (by omega)
      set R := FInt - ∑ r ∈ Finset.Icc 1 t, PowerSeries.C (c r) * vmBasisInt m r
      let c' : ℕ → ℤ := fun r => if r = t + 1 then R.coeff (t + 1) else c r
      refine ⟨c', fun j hj => ?_⟩
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : t + 1 ∉ Finset.Icc 1 t := by simp
      have hsum_eq : ∑ r ∈ Finset.Icc 1 t, PowerSeries.C (c' r) * vmBasisInt m r =
          ∑ r ∈ Finset.Icc 1 t, PowerSeries.C (c r) * vmBasisInt m r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrne : r ≠ t + 1 := by simp only [Finset.mem_Icc] at hr; omega
        simp [c', hrne]
      rw [hIcc, Finset.sum_insert hnotmem, hsum_eq, add_comm, ← sub_sub]
      change (R - PowerSeries.C (c' (t + 1)) * vmBasisInt m (t + 1)).coeff j = 0
      rw [map_sub, PowerSeries.coeff_C_mul]
      simp only [c', ↓reduceIte]
      by_cases hjt : j ≤ t
      · rw [hc j hjt, vmBasisInt_coeff_lt m (t + 1) j (by omega), mul_zero, sub_zero]
      · have hjeq : j = t + 1 := by omega
        subst hjeq
        rw [vmBasisInt_coeff_self, mul_one, sub_self]
  obtain ⟨c, hc⟩ := hstep m le_rfl
  refine ⟨c, ?_⟩
  set RInt : PowerSeries ℤ := FInt - ∑ r ∈ Finset.Icc 1 m, PowerSeries.C (c r) * vmBasisInt m r
  set R : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) :=
    F - ∑ r ∈ Finset.Icc 1 m, (c r : ℂ) • vmBasis m r
  have hqR : qExpansion 1 R = RInt.map (Int.castRingHom ℂ) := by
    dsimp only [R, RInt]
    have hsub : (⇑(F - ∑ r ∈ Finset.Icc 1 m, (c r : ℂ) • vmBasis m r) : ℍ → ℂ) =
        ⇑F - ⇑(∑ r ∈ Finset.Icc 1 m, (c r : ℂ) • vmBasis m r) := rfl
    rw [hsub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      qExpansion_finset_sum, hF, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
    have hsmul : (⇑((c r : ℂ) • vmBasis m r) : ℍ → ℂ) = (c r : ℂ) • ⇑(vmBasis m r) := rfl
    rw [hsmul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      qExpansion_vmBasis hrm, map_mul, PowerSeries.map_C, intCastRingHom_apply]
    ext n
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul]
  have hR_coeff : ∀ j ≤ m, (qExpansion 1 R).coeff j = 0 := by
    intro j hj
    rw [hqR, PowerSeries.coeff_map, hc j hj, intCastRingHom_apply, Int.cast_zero]
  have hord : ((12 * m / 12 : ℕ) : ℕ∞) < (qExpansion 1 R).order := by
    have hdiv : 12 * m / 12 = m := by omega
    rw [hdiv]
    by_cases hq0 : qExpansion 1 R = 0
    · simp [hq0]
    · have hne : (qExpansion 1 R).order ≠ ⊤ := fun h => hq0 (PowerSeries.order_eq_top.mp h)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hk]
      have hk_nz : (qExpansion 1 R).coeff k ≠ 0 :=
        (PowerSeries.order_eq_nat.mp hk.symm).1
      have hmk : m < k := by
        by_contra hle
        exact hk_nz (hR_coeff k (by omega))
      exact_mod_cast hmk
  have hR0 : R = 0 := ModularForm.sturm_bound_levelOne_nat hord
  have hRInt0 : RInt = 0 := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) hqR
    rw [hR0, show ((0 : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) : ℍ → ℂ) = 0 from rfl,
      UpperHalfPlane.qExpansion_zero, PowerSeries.coeff_map, intCastRingHom_apply] at hn
    have h0C : (0 : PowerSeries ℂ).coeff n = 0 := map_zero _
    have h0Z : (0 : PowerSeries ℤ).coeff n = 0 := map_zero _
    rw [h0C] at hn
    rw [h0Z]
    exact_mod_cast hn.symm
  exact sub_eq_zero.mp hRInt0

/- ### Part 4: Parity of coefficients and stripping even powers of `Δ` mod 2 -/

private lemma delta2_coeff_zero : delta2.coeff 0 = 0 := by
  simp only [delta2, PowerSeries.coeff_mk]
  rw [if_neg]
  rintro ⟨j, hodd, hj⟩
  have : j = 0 := by nlinarith
  subst this
  exact Nat.not_odd_zero hodd

private lemma delta2_coeff_one : delta2.coeff 1 = 1 := by
  simp only [delta2, PowerSeries.coeff_mk]
  rw [if_pos ⟨1, odd_one, by norm_num⟩]

private lemma delta2_coeff_even {n : ℕ} (hn : Even n) : delta2.coeff n = 0 := by
  simp only [delta2, PowerSeries.coeff_mk]
  rw [if_neg]
  rintro ⟨j, hodd, rfl⟩
  exact (Nat.not_even_iff_odd.mpr hodd.pow) hn

private lemma delta2_pow_odd_coeff_even :
    ∀ k n : ℕ, Even n → (delta2 ^ (2 * k + 1)).coeff n = 0 := by
  intro k
  induction k with
  | zero =>
    intro n hn
    simpa using delta2_coeff_even hn
  | succ k ih =>
    intro n hn
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_sq_zmod2]
    by_cases hp2 : Even p.2
    · have hp1 : Even p.1 := by
        obtain ⟨a, ha⟩ := hn
        obtain ⟨b, hb⟩ := hp2
        exact ⟨a - b, by omega⟩
      rw [ih p.1 hp1, zero_mul]
    · rw [if_neg hp2, mul_zero]

private lemma heckeMod2_delta2_pow_odd_coeff_even {p k n : ℕ} (hp : Odd p) (hn : Even n) :
    (heckeMod2 p (delta2 ^ (2 * k + 1))).coeff n = 0 := by
  simp only [heckeMod2, PowerSeries.coeff_mk]
  have h1 : (delta2 ^ (2 * k + 1)).coeff (p * n) = 0 :=
    delta2_pow_odd_coeff_even k (p * n) (hn.mul_left p)
  rw [h1, zero_add]
  split_ifs with hdvd
  · have hdiv : Even (n / p) := by
      rcases Nat.even_or_odd (n / p) with hev | hodd
      · exact hev
      · exfalso
        have : Odd n := by
          rw [← Nat.mul_div_cancel' hdvd]
          exact hp.mul hodd
        exact (Nat.not_even_iff_odd.mpr this) hn
    exact delta2_pow_odd_coeff_even k (n / p) hdiv
  · rfl

private lemma map_vmBasisInt_mod2 (m r : ℕ) :
    (vmBasisInt m r).map (Int.castRingHom (ZMod 2)) = delta2 ^ r := by
  dsimp only [vmBasisInt]
  rw [map_mul, map_pow, map_pow, map_E4Int_mod2, map_DeltaInt_mod2, one_pow, one_mul]

private lemma heckeMod2_mem_odd_span (p k : ℕ) (hp : p.Prime) (hp_odd : Odd p) :
    heckeMod2 p (delta2 ^ (2 * k + 1)) ∈
      Submodule.span (ZMod 2) (Set.range fun r : ℕ => delta2 ^ (2 * r + 1)) := by
  set m : ℕ := 2 * k + 1
  let Δm : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) :=
    ModularForm.mcast (by push_cast; ring) (deltaMF.pow m)
  let F : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := heckeOp p hp ((12 * m : ℕ) : ℤ) Δm
  let FInt : PowerSeries ℤ := PowerSeries.mk fun n =>
    (DeltaInt ^ m).coeff (p * n) +
      if p ∣ n then (p : ℤ) ^ (12 * m - 1) * (DeltaInt ^ m).coeff (n / p) else 0
  have hqΔm : qExpansion 1 Δm = (DeltaInt ^ m).map (Int.castRingHom ℂ) := by
    dsimp only [Δm]
    rw [ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      qExpansion_deltaMF_eq, map_pow]
  have hqF : qExpansion 1 F = FInt.map (Int.castRingHom ℂ) := by
    ext n
    rw [qExpansion_heckeOp_coeff, hqΔm, PowerSeries.coeff_map]
    simp only [FInt, PowerSeries.coeff_mk, PowerSeries.coeff_map, intCastRingHom_apply,
      Int.cast_add]
    congr 1
    split_ifs with hdvd
    · have hexp : (((12 * m : ℕ) : ℤ) - 1) = ((12 * m - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
      push_cast
      rfl
    · simp
  have hF0 : FInt.coeff 0 = 0 := by
    simp only [FInt, PowerSeries.coeff_mk, mul_zero, dvd_zero, ↓reduceIte, Nat.zero_div]
    rw [coeff_pow_lt DeltaInt_coeff_zero m 0 (by omega), mul_zero, add_zero]
  obtain ⟨c, hc⟩ := victor_miller_int_span m F FInt hqF hF0
  have hFmod2 : FInt.map (Int.castRingHom (ZMod 2)) = heckeMod2 p (delta2 ^ m) := by
    have hDpow : (DeltaInt ^ m).map (Int.castRingHom (ZMod 2)) = delta2 ^ m := by
      rw [map_pow, map_DeltaInt_mod2]
    have hp2 : ((p : ℤ) : ZMod 2) = 1 := by
      rw [Int.cast_natCast, ← Nat.mod_add_div p 2, Nat.cast_add, Nat.cast_mul]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, add_zero, Nat.odd_iff.mp hp_odd, Nat.cast_one]
    ext n
    rw [PowerSeries.coeff_map]
    simp only [FInt, heckeMod2, PowerSeries.coeff_mk, intCastRingHom_apply, Int.cast_add]
    have hcoeff : ∀ j : ℕ, (((DeltaInt ^ m).coeff j : ℤ) : ZMod 2) = (delta2 ^ m).coeff j := by
      intro j
      have h := congrArg (PowerSeries.coeff j) hDpow
      rw [PowerSeries.coeff_map, intCastRingHom_apply] at h
      exact h
    rw [hcoeff (p * n)]
    congr 1
    split_ifs with hdvd
    · rw [Int.cast_mul, Int.cast_pow, hp2, one_pow, one_mul, hcoeff (n / p)]
    · simp
  have hlin : heckeMod2 p (delta2 ^ m) =
      ∑ r ∈ Finset.Icc 1 m, (c r : ZMod 2) • delta2 ^ r := by
    rw [← hFmod2, hc, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, PowerSeries.map_C, intCastRingHom_apply, map_vmBasisInt_mod2]
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul]
  have heven_zero : ∀ j ≤ m, ∀ r ∈ Finset.Icc 1 j, Even r → (c r : ZMod 2) = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ r hr
      simp at hr
    | succ j ih =>
      intro hj r hr hrev
      by_cases hrj : r ≤ j
      · exact ih (by omega) r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, hrj⟩) hrev
      · have hreq : r = j + 1 := by
          have := Finset.mem_Icc.mp hr
          omega
        subst hreq
        have hLHS := heckeMod2_delta2_pow_odd_coeff_even (k := k) hp_odd hrev
        have hcoeff := congrArg (PowerSeries.coeff (j + 1)) hlin
        rw [hLHS, map_sum] at hcoeff
        have hmem : j + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hj⟩
        rw [Finset.sum_eq_single (j + 1)] at hcoeff
        · rw [PowerSeries.coeff_smul, smul_eq_mul,
            coeff_pow_self delta2_coeff_zero delta2_coeff_one (j + 1), mul_one] at hcoeff
          exact hcoeff.symm
        · intro s hs hsne
          rw [PowerSeries.coeff_smul, smul_eq_mul]
          rcases lt_or_gt_of_ne hsne with hlt | hgt
          · rcases Nat.even_or_odd s with hsev | hsodd
            · have hs0 := ih (by omega) s
                (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by omega⟩) hsev
              rw [hs0, zero_mul]
            · obtain ⟨t, rfl⟩ := hsodd
              rw [delta2_pow_odd_coeff_even t (j + 1) hrev, mul_zero]
          · rw [coeff_pow_lt delta2_coeff_zero s (j + 1) hgt, mul_zero]
        · intro hnot; exact (hnot hmem).elim
  rw [hlin]
  refine Submodule.sum_mem _ fun r hr => ?_
  rcases Nat.even_or_odd r with hrev | hrodd
  · rw [heven_zero m le_rfl r hr hrev, zero_smul]
    exact Submodule.zero_mem _
  · obtain ⟨t, rfl⟩ := hrodd
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

end PartitionParityH1

theorem OMA.solution :
    OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1_H1_R1.H1 := by
  intro p k hp hp_odd
  exact PartitionParityH1.heckeMod2_mem_odd_span p k hp hp_odd
