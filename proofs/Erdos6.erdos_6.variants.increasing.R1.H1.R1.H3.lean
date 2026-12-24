import OMAReductions.R_Erdos6_erdos_6_variants_increasing_R1_H1_R1
import Mathlib
open ArithmeticFunction renaming vonMangoldt_nonneg → 𝒞,vonMangoldt_apply_prime → 𝒩,vonMangoldt_eq_zero_iff → 𝒰,vonMangoldt_apply_pow → 𝒼
open Complex renaming ofReal_natCast → 𝓚,ofReal_sum → 𝓦,ofReal_inv → 𝓧,ofReal_re → 𝓩,re_sum → 𝓽,re_ofReal_mul → 𝓾,re → 𝓿,ofReal_zero → 𝔀,ofReal_mul → 𝔁,norm_real → 𝔂,norm_conj → 𝔃,add_re → 𝔄,abs_re_le_norm → 𝔅
open Finset renaming Icc → 𝒝,mem_filter → 𝒠,univ → 𝒡,mem_Icc → 𝒢,range → 𝒥,sum_congr → 𝒦,sum_le_sum → 𝒧,sum_le_sum_of_subset_of_nonneg → 𝒨,sum_const → 𝒯,sum_nonneg → 𝒱,sum_filter → 𝒲,mul_sum → 𝒳,sum_sub_distrib → 𝒶,sum_insert → 𝒾,mem_range → 𝓀,mem_erase → 𝓁,sum_add_distrib → 𝓂,sum_mul → 𝓄,mem_powerset → 𝓆,mem_biUnion → 𝓉,mem_image → 𝓌,prod_dvd_prod_of_subset → 𝓍,sum_image_le_of_nonneg → 𝓎,sum_comm → 𝓐,sum_bij → 𝓓,prod_inv_distrib → 𝓙,sum_union_inter → 𝓛,biUnion_insert → 𝓠,add_sum_erase → 𝓡,prod_one_add → 𝓣,induction_on → 𝓥,prod_nonneg → 𝓨,prod_congr → 𝓫,mem_insert → 𝓬,prod_pos → 𝓱,mem_univ → 𝓲,mem_Ico → 𝓳,Ico → 𝓸,sup'_le → 𝔆,sum_singleton → 𝔇,sum_sigma → 𝔈,sum_image → 𝔉,sum_empty → 𝔊,prod_mul_distrib → 𝔋,prod_le_prod' → 𝔌,prod_le_prod → 𝔍,prod_const → 𝔎,mem_sigma → 𝔏,le_sup' → 𝔐,image_subset_iff → 𝔑,filter_subset → 𝔒,erase_subset → 𝔓,dvd_prod_of_mem → 𝔔,card_univ → 𝔕,card_le_card → 𝔖,card_filter_le → 𝔗,card_erase_add_one → 𝔘,abs_sum_le_sum_abs → 𝔙,Icc_subset_Icc_right → 𝔚,Icc_eq_empty → 𝔛
open Fintype renaming card_le_one_iff_subsingleton → 𝓅,card → 𝓘
open Nat renaming prime_of_mem_primeFactors → 𝒣,Coprime → 𝒤,cast_pos → 𝒭,mul_div_cancel' → 𝒴,le_div_iff_mul_le → 𝒸,sqrt → 𝒹,mul_div_cancel_left → 𝒺,totient_pos → 𝒽,prod_primeFactors_dvd → 𝒿,card_Icc → 𝓃,mem_primeFactors → 𝓇,le_log_of_pow_le → 𝓈,le_of_dvd → 𝓊,Prime → 𝓑,le_floor_iff → 𝓒,cast_nonneg → 𝓔,floor_le → 𝓢,pow_log_le_self → 𝓯,add_sub_cancel → 𝓰,le_induction → 𝓵,totient → 𝓹,mul_pos → 𝓺,ModEq → 𝓼
open Nat.Prime renaming coprime_iff_not_dvd → 𝒻
open Real renaming log → 𝒜,log_le_log → 𝒬,log_nonneg → 𝒷,log_pow → 𝓋,sqrt → 𝓏,exp → 𝓖,log_natCast_nonneg → 𝓜,add_one_le_exp → 𝓪,log_two_gt_d9 → 𝓭,exp_one_lt_d9 → 𝓮,exp_le_exp → 𝓴,log_mul → 𝓶,log_exp → 𝓷,norm_of_nonneg → 𝔟,log_prod → 𝔡,log_pos → 𝔢,log_lt_log → 𝔣,log_div → 𝔤,le_sqrt_of_sq_le → 𝔥,exp_sum → 𝔦,exp_pos → 𝔧
open ZMod renaming isUnit_iff_coprime → 𝒵,card_units_eq_totient → 𝓗,natCast_eq_natCast_iff → 𝔜,inv_mul_eq_one_of_isUnit → 𝔝,cast_natCast → 𝔞


-- Port of proofs/Erdos6.erdos_6.variants.decreasing.R1.H1.R1.H3.lean by @marcusbuffett (PR #5424) onto the identical hypothesis statement of this step.

/-!
# From primitive character sums to arithmetic progression errors

The arithmetic progression and conductor estimates are adapted from
@nil-commits, Arithmetica4, commit 023f6441c22a9ca0db1670e351e8ac44f00555ea,
under Apache-2.0. The source files are RHDirect/ElementaryEquiv,
Stage2DirichletAP, Stage5DirichletLZeroFree, Stage8BarbanDavenport and
Stage11BombieriVinogradov. Arithmetica4 builds on Mathlib4 under Apache-2.0.
The final summation below removes higher prime powers in each progression.
Credit: @marcusbuffett.
-/

noncomputable section

open Complex DirichletCharacter Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect

def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒥 (⌊x⌋₊ + 1), Λ n

end RHDirect
end

noncomputable section

open Complex DirichletCharacter Finset RHDirect
open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect.Stage2DirichletAP

theorem conj_dirichletChar_eq_apply_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) :
    starRingEnd ℂ (χ a) = χ a⁻¹ := by
  have hstar : starRingEnd ℂ (χ a) = (χ a)⁻¹ := by
    have h1 : starRingEnd ℂ (χ a) = χ⁻¹ a := by
      simpa [RCLike.star_def] using MulChar.star_apply' χ a
    exact h1.trans (MulChar.inv_apply_eq_inv' χ a)
  rw [hstar]
  have hmul : χ a⁻¹ * χ a = 1 := by
    rw [← map_mul, (𝔝 ha a).mpr rfl, map_one]
  exact (eq_inv_of_mul_eq_one_left hmul).symm

theorem isUnit_zmod_of_coprime {q a : ℕ} (hcop : 𝒤 a q) :
    IsUnit (a : ZMod q) :=
  (𝒵 a q).mpr hcop

theorem char_orthogonality_indicator_zmod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (b : ZMod q) :
    (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * χ b =
      if b = a then 1 else 0 := by
  have hphi_ne : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (𝒽.mpr (NeZero.pos q)).ne'
  have hsum :
      ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * χ b =
        if a = b then (q.totient : ℂ) else 0 := by
    have hcongr :
        ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * χ b =
          ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ b := 𝒦 rfl fun χ _ => by rw [conj_dirichletChar_eq_apply_inv χ ha]
    rw [hcongr]
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b
  rw [hsum]
  by_cases hba : b = a
  · subst hba
    simp [hphi_ne]
  · have hab : a ≠ b := Ne.symm hba
    simp [hba, hab]

theorem char_orthogonality_indicator_nat {q a : ℕ} [NeZero q] (hcop : 𝒤 a q) (n : ℕ) :
    (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ (a : ZMod q)) * χ (n : ZMod q) =
      if n ≡ a [MOD q] then 1 else 0 := by
  have h := char_orthogonality_indicator_zmod (isUnit_zmod_of_coprime hcop) (n : ZMod q)
  simpa only [𝔜] using h

theorem principal_char_apply_nat {q : ℕ} (n : ℕ) :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) = if 𝒤 n q then 1 else 0 := by
  by_cases hcop : 𝒤 n q
  · simp [hcop, MulChar.one_apply (isUnit_zmod_of_coprime hcop)]
  · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcop ((𝒵 n q).mp hu)
    simp [hcop, MulChar.map_nonunit _ hnu]

def chebyshevPsiAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒥 (⌊x⌋₊ + 1), if n ≡ a [MOD q] then Λ n else 0

def chebyshevThetaAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒥 (⌊x⌋₊ + 1), if n.Prime ∧ n ≡ a [MOD q] then 𝒜 (n : ℝ) else 0

def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒥 (⌊x⌋₊ + 1), if n.Prime then 𝒜 (n : ℝ) else 0

def chebyshevPsiChar {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ 𝒥 (⌊x⌋₊ + 1), χ (n : ZMod q) * (Λ n : ℂ)

def chebyshevPsiCoprime (q : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒥 (⌊x⌋₊ + 1), if 𝒤 n q then Λ n else 0

theorem chebyshevThetaAP_le_chebyshevPsiAP (q a : ℕ) (x : ℝ) :
    chebyshevThetaAP q a x ≤ chebyshevPsiAP q a x := by
  apply 𝒧
  intro n _
  by_cases hmod : n ≡ a [MOD q]
  · by_cases hp : n.Prime
    · simp [hmod, hp, 𝒩 hp]
    · simp [hmod, hp, 𝒞]
  · simp [hmod]

theorem chebyshevPsiAP_eq_char_sum {q a : ℕ} [NeZero q] (hcop : 𝒤 a q) (x : ℝ) :
    (chebyshevPsiAP q a x : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ (a : ZMod q)) * chebyshevPsiChar χ x := by
  unfold chebyshevPsiAP chebyshevPsiChar
  rw [𝓦]
  calc
    ∑ n ∈ 𝒥 (⌊x⌋₊ + 1), ((if n ≡ a [MOD q] then Λ n else 0 : ℝ) : ℂ)
        = ∑ n ∈ 𝒥 (⌊x⌋₊ + 1),
            ((q.totient : ℂ)⁻¹ *
              ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ (a : ZMod q)) * χ (n : ZMod q)) *
            (Λ n : ℂ) := by
          refine 𝒦 rfl fun n _ => ?_
          rw [char_orthogonality_indicator_nat hcop n]
          split_ifs <;> simp
    _ = (q.totient : ℂ)⁻¹ *
          ∑ n ∈ 𝒥 (⌊x⌋₊ + 1),
            ∑ χ : DirichletCharacter ℂ q,
              starRingEnd ℂ (χ (a : ZMod q)) * (χ (n : ZMod q) * (Λ n : ℂ)) := by
          rw [𝒳]
          refine 𝒦 rfl fun n _ => ?_
          rw [mul_assoc, 𝓄]
          congr 1
          refine 𝒦 rfl fun χ _ => ?_
          ring
    _ = (q.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            starRingEnd ℂ (χ (a : ZMod q)) *
              ∑ n ∈ 𝒥 (⌊x⌋₊ + 1), χ (n : ZMod q) * (Λ n : ℂ) := by
          congr 1
          rw [𝓐]
          refine 𝒦 rfl fun χ _ => ?_
          rw [𝒳]

theorem chebyshevPsiChar_one_eq_coprime (q : ℕ) (x : ℝ) :
    chebyshevPsiChar (1 : DirichletCharacter ℂ q) x = (chebyshevPsiCoprime q x : ℂ) := by
  unfold chebyshevPsiChar chebyshevPsiCoprime
  rw [𝓦]
  refine 𝒦 rfl fun n _ => ?_
  rw [principal_char_apply_nat]
  split_ifs <;> simp

open Classical in

theorem chebyshevPsiAP_eq_principal_add_nonprincipal {q a : ℕ} [NeZero q]
    (hcop : 𝒤 a q) (x : ℝ) :
    (chebyshevPsiAP q a x : ℂ) =
      (q.totient : ℂ)⁻¹ * (chebyshevPsiCoprime q x : ℂ) +
        (q.totient : ℂ)⁻¹ *
          ∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
            starRingEnd ℂ (χ (a : ZMod q)) * chebyshevPsiChar χ x := by
  rw [chebyshevPsiAP_eq_char_sum hcop x]
  have hsplit := 𝓡 (𝒡 : Finset (DirichletCharacter ℂ q))
    (fun χ => starRingEnd ℂ (χ (a : ZMod q)) * chebyshevPsiChar χ x) (𝓲 1)
  rw [← hsplit, mul_add]
  congr 1
  have h1 : (1 : DirichletCharacter ℂ q) (a : ZMod q) = 1 :=
    MulChar.one_apply (isUnit_zmod_of_coprime hcop)
  rw [h1, map_one, one_mul, chebyshevPsiChar_one_eq_coprime]

open Classical in

theorem chebyshevPsiAP_eq_principal_add_nonprincipal_re {q a : ℕ} [NeZero q]
    (hcop : 𝒤 a q) (x : ℝ) :
    chebyshevPsiAP q a x =
      chebyshevPsiCoprime q x / (q.totient : ℝ) +
        (q.totient : ℝ)⁻¹ *
          ∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
            (starRingEnd ℂ (χ (a : ZMod q)) * chebyshevPsiChar χ x).re := by
  have h := congrArg 𝓿 (chebyshevPsiAP_eq_principal_add_nonprincipal hcop x)
  rw [𝓩, 𝔄] at h
  have h1 : ((q.totient : ℂ)⁻¹ * (chebyshevPsiCoprime q x : ℂ)).re =
      chebyshevPsiCoprime q x / (q.totient : ℝ) := by
    rw [← 𝓚, ← 𝓧, ← 𝔁, 𝓩,
      div_eq_inv_mul]
  have h2 :
      ((q.totient : ℂ)⁻¹ *
        ∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
          starRingEnd ℂ (χ (a : ZMod q)) * chebyshevPsiChar χ x).re =
      (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
          (starRingEnd ℂ (χ (a : ZMod q)) * chebyshevPsiChar χ x).re := by
    rw [← 𝓚, ← 𝓧, 𝓾, 𝓽]
  rw [h1, h2] at h
  exact h

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using 𝓥 with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓠, 𝒾 ha]
    have hunion :
        ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← 𝓛]
      linarith [𝒱 (s := t a ∩ s.biUnion t) (f := f) fun b _ => hf b]
    linarith

private lemma log_pow_natLog_le {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N) {x : ℝ}
    (hNx : (N : ℝ) ≤ x) :
    (Nat.log p N : ℝ) * 𝒜 (p : ℝ) ≤ 𝒜 x := by
  have hpow : p ^ Nat.log p N ≤ N := 𝓯 p (by omega)
  have hpowR : ((p : ℝ) ^ Nat.log p N) ≤ x :=
    le_trans (by exact_mod_cast hpow) hNx
  have hpos : (0 : ℝ) < (p : ℝ) ^ Nat.log p N := pow_pos (𝒭.mpr hp.pos) _
  calc (Nat.log p N : ℝ) * 𝒜 (p : ℝ)
      = 𝒜 ((p : ℝ) ^ Nat.log p N) := (𝓋 (p : ℝ) (Nat.log p N)).symm
    _ ≤ 𝒜 x := 𝒬 hpos hpowR

private lemma sum_vonMangoldt_primePow_le_log {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N)
    {x : ℝ} (hNx : (N : ℝ) ≤ x) (a : ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ (𝒝 a (Nat.log p N)).image (fun k => p ^ k), Λ n ≤ 𝒜 x := by
  calc ∑ n ∈ (𝒝 a (Nat.log p N)).image (fun k => p ^ k), Λ n
      ≤ ∑ k ∈ 𝒝 a (Nat.log p N), Λ (p ^ k) := 𝓎 fun _ _ => 𝒞
    _ = ∑ _k ∈ 𝒝 a (Nat.log p N), 𝒜 (p : ℝ) := by
        refine 𝒦 rfl fun k hk => ?_
        have hk0 : k ≠ 0 := by
          rw [𝒢] at hk; omega
        rw [𝒼 hk0, 𝒩 hp]
    _ = ((𝒝 a (Nat.log p N)).card : ℝ) * 𝒜 (p : ℝ) := by
        rw [𝒯, nsmul_eq_mul]
    _ ≤ (Nat.log p N : ℝ) * 𝒜 (p : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (𝓜 p)
        have hcard : (𝒝 a (Nat.log p N)).card ≤ Nat.log p N := by
          rw [𝓃]; omega
        exact_mod_cast hcard
    _ ≤ 𝒜 x := log_pow_natLog_le hp hN hNx

theorem two_pow_card_primeFactors_le {q : ℕ} (hq : 0 < q) :
    2 ^ q.primeFactors.card ≤ q := by
  have h1 : 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by
    rw [𝔎]
  rw [h1]
  calc ∏ _p ∈ q.primeFactors, (2 : ℕ)
      ≤ ∏ p ∈ q.primeFactors, p := 𝔌 fun p hp => (𝒣 hp).two_le
    _ ≤ q := 𝓊 hq (𝒿 q)

theorem card_primeFactors_le_log_div_log_two {q : ℕ} (hq : 0 < q) :
    (q.primeFactors.card : ℝ) ≤ 𝒜 (q : ℝ) / 𝒜 2 := by
  have hlog2 : 0 < 𝒜 2 := 𝔢 (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hle : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by
    exact_mod_cast two_pow_card_primeFactors_le hq
  calc (q.primeFactors.card : ℝ) * 𝒜 2
      = 𝒜 ((2 : ℝ) ^ q.primeFactors.card) := (𝓋 2 q.primeFactors.card).symm
    _ ≤ 𝒜 (q : ℝ) := 𝒬 (by positivity) hle

theorem chebyshevPsi_sub_chebyshevPsiCoprime_bounds {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ chebyshevPsi x - chebyshevPsiCoprime q x ∧
      chebyshevPsi x - chebyshevPsiCoprime q x ≤ (q.primeFactors.card : ℝ) * 𝒜 x := by
  have hdiff :
      chebyshevPsi x - chebyshevPsiCoprime q x =
        ∑ n ∈ (𝒥 (⌊x⌋₊ + 1)).filter (fun n => ¬ 𝒤 n q ∧ IsPrimePow n), Λ n := by
    unfold chebyshevPsi chebyshevPsiCoprime
    rw [← 𝒶, 𝒲]
    refine 𝒦 rfl fun n _ => ?_
    by_cases hcop : 𝒤 n q
    · rw [if_pos hcop, if_neg (fun h => h.1 hcop), sub_self]
    · by_cases hpp : IsPrimePow n
      · rw [if_neg hcop, if_pos ⟨hcop, hpp⟩, sub_zero]
      · have h0 : Λ n = 0 := 𝒰.mpr hpp
        rw [if_neg hcop, if_neg (fun h => hpp h.2), sub_zero, h0]
  rw [hdiff]
  refine ⟨𝒱 fun _ _ => 𝒞, ?_⟩
  have hN : 1 ≤ ⌊x⌋₊ := (𝓒 (by linarith)).mpr (by exact_mod_cast hx)
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := 𝓢 (by linarith)
  have hsub :
      (𝒥 (⌊x⌋₊ + 1)).filter (fun n => ¬ 𝒤 n q ∧ IsPrimePow n) ⊆
        q.primeFactors.biUnion (fun p => (𝒝 1 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k)) := by
    intro n hn
    simp only [𝒠, 𝓀, 𝓉, 𝓌, 𝒢] at hn ⊢
    obtain ⟨hnle, hncop, hpp⟩ := hn
    obtain ⟨p, k, hp, hkpos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hpq : p ∣ q := by
      by_contra hndvd
      have hpcop : 𝒤 p q := (𝒻 hp).mpr hndvd
      exact hncop (hpcop.pow_left k)
    refine ⟨p, 𝓇.mpr ⟨hp, hpq, hq.ne'⟩, k, ⟨hkpos, ?_⟩, rfl⟩
    exact 𝓈 hp.one_lt (by omega)
  calc ∑ n ∈ (𝒥 (⌊x⌋₊ + 1)).filter (fun n => ¬ 𝒤 n q ∧ IsPrimePow n), Λ n
      ≤ ∑ n ∈ q.primeFactors.biUnion
          (fun p => (𝒝 1 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k)), Λ n := 𝒨 hsub fun _ _ _ => 𝒞
    _ ≤ ∑ p ∈ q.primeFactors,
          ∑ n ∈ (𝒝 1 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k), Λ n :=
        sum_biUnion_le_of_nonneg _ _ (fun n => Λ n) (fun _ => 𝒞)
    _ ≤ ∑ _p ∈ q.primeFactors, 𝒜 x := by
        refine 𝒧 fun p hp => ?_
        exact sum_vonMangoldt_primePow_le_log (𝒣 hp) hN hNx 1 le_rfl
    _ = (q.primeFactors.card : ℝ) * 𝒜 x := by
        rw [𝒯, nsmul_eq_mul]

theorem chebyshevPsi_sub_chebyshevPsiCoprime_le_log {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 1 ≤ x) :
    chebyshevPsi x - chebyshevPsiCoprime q x ≤ (𝒜 (q : ℝ) / 𝒜 2) * 𝒜 x :=
  (chebyshevPsi_sub_chebyshevPsiCoprime_bounds hq hx).2.trans
    (mul_le_mul_of_nonneg_right (card_primeFactors_le_log_div_log_two hq) (𝒷 hx))

open Classical in

theorem chebyshevPsi_sub_chebyshevTheta_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ chebyshevPsi x - chebyshevTheta x ∧
      chebyshevPsi x - chebyshevTheta x ≤ 𝓏 x * 𝒜 x := by
  have hdiff :
      chebyshevPsi x - chebyshevTheta x =
        ∑ n ∈ (𝒥 (⌊x⌋₊ + 1)).filter (fun n => ¬ n.Prime ∧ IsPrimePow n), Λ n := by
    unfold chebyshevPsi chebyshevTheta
    rw [← 𝒶, 𝒲]
    refine 𝒦 rfl fun n _ => ?_
    by_cases hp : n.Prime
    · simp [hp, 𝒩 hp]
    · by_cases hpp : IsPrimePow n
      · simp [hp, hpp]
      · have h0 : Λ n = 0 := 𝒰.mpr hpp
        simp [hp, hpp, h0]
  rw [hdiff]
  refine ⟨𝒱 fun _ _ => 𝒞, ?_⟩
  have hN : 1 ≤ ⌊x⌋₊ := (𝓒 (by linarith)).mpr (by exact_mod_cast hx)
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := 𝓢 (by linarith)
  set P : Finset ℕ := (𝒝 2 (𝒹 ⌊x⌋₊)).filter 𝓑
  have hsub :
      (𝒥 (⌊x⌋₊ + 1)).filter (fun n => ¬ n.Prime ∧ IsPrimePow n) ⊆
        P.biUnion (fun p => (𝒝 2 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k)) := by
    intro n hn
    simp only [𝒠, 𝓀, 𝓉, 𝓌, 𝒢, P] at hn ⊢
    obtain ⟨hnle, hnp, hpp⟩ := hn
    obtain ⟨p, k, hp, hkpos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hnp
      exact hnp hp
    have hp2_le : p * p ≤ ⌊x⌋₊ := by
      have hsq : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      rw [sq] at hsq
      omega
    have hp_sqrt : p ≤ 𝒹 ⌊x⌋₊ := Nat.le_sqrt.mpr hp2_le
    refine ⟨p, ⟨⟨hp.two_le, hp_sqrt⟩, hp⟩, k, ⟨hk2, ?_⟩, rfl⟩
    exact 𝓈 hp.one_lt (by omega)
  have hP_card : (P.card : ℝ) ≤ 𝓏 x := by
    have hcard_nat : P.card ≤ 𝒹 ⌊x⌋₊ := by
      calc P.card ≤ (𝒝 2 (𝒹 ⌊x⌋₊)).card := 𝔗 _ _
        _ ≤ 𝒹 ⌊x⌋₊ := by rw [𝓃]; omega
    have hsqrt_le : (𝒹 ⌊x⌋₊ : ℝ) ≤ 𝓏 x := by
      have hsq : (𝒹 ⌊x⌋₊ : ℝ) ^ 2 ≤ x := by
        have hnat : 𝒹 ⌊x⌋₊ * 𝒹 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.sqrt_le ⌊x⌋₊
        have hR : (𝒹 ⌊x⌋₊ : ℝ) * (𝒹 ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
          exact_mod_cast hnat
        rw [sq]
        exact hR.trans hNx
      exact 𝔥 hsq
    exact (by exact_mod_cast hcard_nat : (P.card : ℝ) ≤ (𝒹 ⌊x⌋₊ : ℝ)).trans hsqrt_le
  calc ∑ n ∈ (𝒥 (⌊x⌋₊ + 1)).filter (fun n => ¬ n.Prime ∧ IsPrimePow n), Λ n
      ≤ ∑ n ∈ P.biUnion (fun p => (𝒝 2 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k)), Λ n := 𝒨 hsub fun _ _ _ => 𝒞
    _ ≤ ∑ p ∈ P, ∑ n ∈ (𝒝 2 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k), Λ n :=
        sum_biUnion_le_of_nonneg _ _ (fun n => Λ n) (fun _ => 𝒞)
    _ ≤ ∑ _p ∈ P, 𝒜 x := by
        refine 𝒧 fun p hp => ?_
        have hpr : p.Prime := (𝒠.mp hp).2
        exact sum_vonMangoldt_primePow_le_log hpr hN hNx 2 (by norm_num)
    _ = (P.card : ℝ) * 𝒜 x := by rw [𝒯, nsmul_eq_mul]
    _ ≤ 𝓏 x * 𝒜 x :=
        mul_le_mul_of_nonneg_right hP_card (𝒷 hx)

theorem chebyshevPsiAP_sub_chebyshevThetaAP_le (q a : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    chebyshevPsiAP q a x - chebyshevThetaAP q a x ≤ 𝓏 x * 𝒜 x := by
  have hle : chebyshevPsiAP q a x - chebyshevThetaAP q a x ≤ chebyshevPsi x - chebyshevTheta x := by
    unfold chebyshevPsiAP chebyshevThetaAP chebyshevPsi chebyshevTheta
    rw [← 𝒶, ← 𝒶]
    refine 𝒧 fun n _ => ?_
    by_cases hmod : n ≡ a [MOD q]
    · by_cases hp : n.Prime <;> simp [hmod, hp]
    · by_cases hp : n.Prime
      · simp [hmod, hp, 𝒩 hp]
      · simp [hmod, hp, 𝒞]
  exact hle.trans (chebyshevPsi_sub_chebyshevTheta_bounds hx).2

end RHDirect.Stage2DirichletAP
end

noncomputable section

open Complex DirichletCharacter Finset MeasureTheory Set Filter Topology

open scoped BigOperators ArithmeticFunction.vonMangoldt

namespace RHDirect.Stage5DirichletLZeroFree

theorem harmonic_sum_le_log_add_one {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ 𝒝 1 m, ((k : ℝ))⁻¹ ≤ 𝒜 (m : ℝ) + 1 := by
  induction m, hm using 𝓵 with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : 𝒝 1 (k + 1) = insert (k + 1) (𝒝 1 k) := by
      ext n; simp only [𝒢, 𝓬]; omega
    have hnot : k + 1 ∉ 𝒝 1 k := by simp
    rw [hIcc, 𝒾 hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := 𝒭.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ 𝒜 ((k + 1 : ℕ) : ℝ) - 𝒜 (k : ℝ) := by
      have hexp := 𝓪 (-(((k + 1                   : ℕ) : ℝ))⁻¹)
      have hdiv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = -(((k + 1 : ℕ) : ℝ))⁻¹ + 1 := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      rw [← hdiv] at hexp
      have hlog := 𝒬 (div_pos hk_pos hk1_pos) hexp
      rw [𝔤 hk_pos.ne' hk1_pos.ne', 𝓷] at hlog
      linarith
    linarith

end RHDirect.Stage5DirichletLZeroFree
end

noncomputable section

open Complex DirichletCharacter Finset MeasureTheory Set Filter Topology RHDirect
open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage8BarbanDavenport

theorem changeLevel_apply_nat_of_coprime {d q : ℕ} (hd : d ∣ q)
    (ψ : DirichletCharacter ℂ d) {n : ℕ} (hcop : 𝒤 n q) :
    DirichletCharacter.changeLevel hd ψ (n : ZMod q) = ψ (n : ZMod d) := by
  have hu : IsUnit (n : ZMod q) := Stage2DirichletAP.isUnit_zmod_of_coprime hcop
  have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd hu.unit
  have hspec : ((hu.unit : (ZMod q)ˣ) : ZMod q) = (n : ZMod q) := hu.unit_spec
  rw [hspec, 𝔞 hd] at h1
  exact h1

theorem three_le_conductor_of_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : 3 ≤ χ.conductor := by
  have hne0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hne1 : χ.conductor ≠ 1 := by
    intro h1
    apply hχ
    have hprim := χ.changeLevel_primitiveCharacter
    have hψ1 : χ.primitiveCharacter = 1 := by
      have : NeZero χ.conductor := ⟨hne0⟩
      have hcard : 𝓘 (ZMod χ.conductor)ˣ = 1 := by
        rw [𝓗, h1]; norm_num
      have hsub : Subsingleton (ZMod χ.conductor)ˣ := 𝓅.mp hcard.le
      ext u
      rw [Subsingleton.elim u 1]
      simp
    rw [← hprim, hψ1, map_one]
  have hne2 : χ.conductor ≠ 2 := by
    intro h2
    have hprim_is := χ.primitiveCharacter_isPrimitive
    have : NeZero χ.conductor := ⟨hne0⟩
    have hψ1 : χ.primitiveCharacter = 1 := by
      have hcard : 𝓘 (ZMod χ.conductor)ˣ = 1 := by
        rw [𝓗, h2]; norm_num
      have hsub : Subsingleton (ZMod χ.conductor)ˣ := 𝓅.mp hcard.le
      ext u
      rw [Subsingleton.elim u 1]
      simp
    have hc : χ.primitiveCharacter.conductor = χ.conductor := hprim_is
    rw [hψ1, DirichletCharacter.conductor_one] at hc
    omega
  omega

theorem card_primeFactors_not_dvd_le_log {q d : ℕ} (hq : 0 < q) (hd3 : 3 ≤ d) (hdq : d ∣ q) :
    ((q.primeFactors.filter (fun p => ¬ p ∣ d)).card : ℝ) ≤ 𝒜 (q : ℝ) := by
  set S : Finset ℕ := q.primeFactors.filter (fun p => ¬ p ∣ d)
  have hS_cop : 𝒤 (∏ p ∈ S, p) d := by
    refine 𝒤.prod_left fun p hp => ?_
    have hmem := 𝒠.mp hp
    have hpr : p.Prime := 𝒣 hmem.1
    exact (𝒻 hpr).mpr hmem.2
  have hS_dvd : (∏ p ∈ S, p) ∣ q :=
    (𝓍 _ _ _ (𝔒 _ _)).trans
      (𝒿 q)
  have hmul_dvd : d * (∏ p ∈ S, p) ∣ q := (hS_cop.symm).mul_dvd_of_dvd_of_dvd hdq hS_dvd
  have hmul_le : ((d : ℝ) * ∏ p ∈ S, (p : ℝ)) ≤ (q : ℝ) := by
    have hnat : d * ∏ p ∈ S, p ≤ q := 𝓊 hq hmul_dvd
    rw [← Nat.cast_prod, ← Nat.cast_mul]
    exact_mod_cast hnat
  have hprod_pos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) := 𝓱 fun p hp => 𝒭.mpr (𝒣 (𝒠.mp hp).1).pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog_ge : 𝒜 (d : ℝ) + ∑ p ∈ S, 𝒜 (p : ℝ) ≤ 𝒜 (q : ℝ) := by
    have h1 := 𝒬 (mul_pos hd_pos hprod_pos) hmul_le
    rw [𝓶 hd_pos.ne' hprod_pos.ne', 𝔡 fun p hp => (𝒭.mpr (𝒣 (𝒠.mp hp).1).pos).ne'] at h1
    exact h1
  have hlog3_gt1 : (1 : ℝ) < 𝒜 (3 : ℝ) := by
    have he3 : 𝓖 1 < (3 : ℝ) := by linarith [𝓮]
    exact (𝓷 1).symm.trans_lt (𝔣 (𝔧 1) he3)
  have hlogd_ge1 : (1 : ℝ) ≤ 𝒜 (d : ℝ) :=
    hlog3_gt1.le.trans (𝒬 (by norm_num) (by exact_mod_cast hd3))
  by_cases h2 : 2 ∈ S
  · have hsum_split : ∑ p ∈ S, 𝒜 (p : ℝ) = 𝒜 2 + ∑ p ∈ S.erase 2, 𝒜 (p : ℝ) := by
      rw [← 𝓡 S (fun p => 𝒜 (p : ℝ)) h2]
      norm_num
    have herase_ge : ((S.erase 2).card : ℝ) ≤ ∑ p ∈ S.erase 2, 𝒜 (p : ℝ) := by
      calc ((S.erase 2).card : ℝ)
          = ∑ _p ∈ S.erase 2, (1 : ℝ) := by rw [𝒯, nsmul_eq_mul, mul_one]
        _ ≤ ∑ p ∈ S.erase 2, 𝒜 (p        : ℝ) := by
            refine 𝒧 fun p hp => ?_
            have hne2 : p ≠ 2 := (𝓁.mp hp).1
            have hpr : p.Prime := 𝒣 (𝒠.mp (𝓁.mp hp).2).1
            have hp3 : 3 ≤ p := by have := hpr.two_le; omega
            exact hlog3_gt1.le.trans (𝒬 (by norm_num) (by exact_mod_cast hp3))
    have hcard_eq : (S.card : ℝ) = ((S.erase 2).card : ℝ) + 1 := by
      have hnat : (S.erase 2).card + 1 = S.card := 𝔘 h2
      exact_mod_cast hnat.symm
    have hlog2_nn : 0 ≤ 𝒜 (2 : ℝ) := 𝒷 (by norm_num)
    linarith
  · have hsum_ge : (S.card : ℝ) ≤ ∑ p ∈ S, 𝒜 (p : ℝ) := by
      calc (S.card : ℝ)
          = ∑ _p ∈ S, (1 : ℝ) := by rw [𝒯, nsmul_eq_mul, mul_one]
        _ ≤ ∑ p ∈ S, 𝒜 (p        : ℝ) := by
            refine 𝒧 fun p hp => ?_
            have hne2 : p ≠ 2 := fun h => h2 (h ▸ hp)
            have hpr : p.Prime := 𝒣 (𝒠.mp hp).1
            have hp3 : 3 ≤ p := by have := hpr.two_le; omega
            exact hlog3_gt1.le.trans (𝒬 (by norm_num) (by exact_mod_cast hp3))
    linarith

private lemma sum_biUnion_le_of_nonneg_local {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using 𝓥 with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓠, 𝒾 ha]
    have hunion :
        ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← 𝓛]
      linarith [𝒱 (s := t a ∩ s.biUnion t) (f := f) fun b _ => hf b]
    linarith

theorem norm_chebyshevPsiChar_sub_primitive_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖Stage2DirichletAP.chebyshevPsiChar χ x -
        Stage2DirichletAP.chebyshevPsiChar χ.primitiveCharacter x‖ ≤ 𝒜 (q : ℝ) * 𝒜 x := by
  set d : ℕ := χ.conductor
  set ψ : DirichletCharacter ℂ d := χ.primitiveCharacter
  have hdq : d ∣ q := χ.conductor_dvd_level
  have hch : DirichletCharacter.changeLevel hdq ψ = χ := χ.changeLevel_primitiveCharacter
  have hd3 : 3 ≤ d := three_le_conductor_of_ne_one hχ
  have hdiff_eq :
      Stage2DirichletAP.chebyshevPsiChar χ x - Stage2DirichletAP.chebyshevPsiChar ψ x =
        ∑ n ∈ 𝒥 (⌊x⌋₊ + 1), (χ (n : ZMod q) - ψ (n : ZMod d)) * (Λ n : ℂ) := by
    unfold Stage2DirichletAP.chebyshevPsiChar
    rw [← 𝒶]
    refine 𝒦 rfl fun n _ => ?_
    ring
  rw [hdiff_eq]
  set T : Finset ℕ :=
    (𝒥 (⌊x⌋₊ + 1)).filter (fun n => ¬ 𝒤 n q ∧ 𝒤 n d ∧ IsPrimePow n)
  have hnorm_le :
      ‖∑ n ∈ 𝒥 (⌊x⌋₊ + 1), (χ (n : ZMod q) - ψ (n : ZMod d)) * (Λ n : ℂ)‖ ≤
        ∑ n ∈ T, Λ n := by
    refine (norm_sum_le _ _).trans ?_
    rw [𝒲]
    refine 𝒧 fun n _ => ?_
    by_cases hpp : IsPrimePow n
    · by_cases hcopq : 𝒤 n q
      · have hval : χ (n : ZMod q) = ψ (n : ZMod d) := by
          rw [← hch]
          exact changeLevel_apply_nat_of_coprime hdq ψ hcopq
        rw [hval, sub_self, zero_mul, norm_zero]
        split_ifs <;> [exact 𝒞; exact le_rfl]
      · by_cases hcopd : 𝒤 n d
        · rw [if_pos ⟨hcopq, hcopd, hpp⟩]
          have hχ0 : χ (n : ZMod q) = 0 :=
            MulChar.map_nonunit χ fun hu => hcopq ((𝒵 n q).mp hu)
          rw [hχ0, zero_sub, norm_mul, norm_neg, 𝔂, 𝔟 𝒞]
          exact (mul_le_mul_of_nonneg_right (ψ.norm_le_one _) 𝒞).trans_eq (one_mul _)
        · have hχ0 : χ (n : ZMod q) = 0 :=
            MulChar.map_nonunit χ fun hu => hcopq ((𝒵 n q).mp hu)
          have hψ0 : ψ (n : ZMod d) = 0 :=
            MulChar.map_nonunit ψ fun hu => hcopd ((𝒵 n d).mp hu)
          rw [hχ0, hψ0, sub_self, zero_mul, norm_zero, if_neg (fun h => hcopd h.2.1)]
    · have h0 : Λ n = 0 := 𝒰.mpr hpp
      rw [h0, 𝔀, mul_zero, norm_zero, if_neg (fun h => hpp h.2.2)]
  set S : Finset ℕ := q.primeFactors.filter (fun p => ¬ p ∣ d)
  have hN : 1 ≤ ⌊x⌋₊ := (𝓒 (by linarith)).mpr (by exact_mod_cast hx)
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := 𝓢 (by linarith)
  have hsub : T ⊆ S.biUnion (fun p => (𝒝 1 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k)) := by
    intro n hn
    simp only [T, S, 𝒠, 𝓀, 𝓉, 𝓌, 𝒢] at hn ⊢
    obtain ⟨hnle, hncopq, hcopd, hpp⟩ := hn
    obtain ⟨p, k, hp, hkpos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hpq : p ∣ q := by
      by_contra hndvd
      exact hncopq (((𝒻 hp).mpr hndvd).pow_left k)
    have hnpd : ¬ p ∣ d := by
      intro hpd
      have hdiv : p ∣ (p ^ k).gcd d := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpd
      rw [hcopd.gcd_eq_one] at hdiv
      exact hp.not_dvd_one hdiv
    refine ⟨p, ⟨𝓇.mpr ⟨hp, hpq, NeZero.ne q⟩, hnpd⟩, k, ⟨hkpos, ?_⟩, rfl⟩
    exact 𝓈 hp.one_lt (by omega)
  have hT_le : ∑ n ∈ T, Λ n ≤ (S.card : ℝ) * 𝒜 x := by
    calc ∑ n ∈ T, Λ n
        ≤ ∑ n ∈ S.biUnion (fun p => (𝒝 1 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k)), Λ n := 𝒨 hsub fun _ _ _ => 𝒞
      _ ≤ ∑ p ∈ S, ∑ n ∈ (𝒝 1 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k), Λ n :=
          sum_biUnion_le_of_nonneg_local _ _ (fun n => Λ n) (fun _ => 𝒞)
      _ ≤ ∑ _p ∈ S, 𝒜 x := by
          refine 𝒧 fun p hp => ?_
          have hpr : p.Prime := 𝒣 (𝒠.mp hp).1
          calc ∑ n ∈ (𝒝 1 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k), Λ n
              ≤ ∑ k ∈ 𝒝 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k) := 𝓎 fun _ _ => 𝒞
            _ = ∑ _k ∈ 𝒝 1 (Nat.log p ⌊x⌋₊), 𝒜 (p : ℝ) := by
                refine 𝒦 rfl fun k hk => ?_
                have hk0 : k ≠ 0 := by rw [𝒢] at hk; omega
                rw [𝒼 hk0, 𝒩 hpr]
            _ = ((𝒝 1 (Nat.log p ⌊x⌋₊)).card          : ℝ) * 𝒜 (p : ℝ) := by
                rw [𝒯, nsmul_eq_mul]
            _ ≤ (Nat.log p ⌊x⌋₊ : ℝ) * 𝒜 (p : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (𝓜 p)
                have hcard : (𝒝 1 (Nat.log p ⌊x⌋₊)).card ≤ Nat.log p ⌊x⌋₊ := by
                  rw [𝓃]; omega
                exact_mod_cast hcard
            _ = 𝒜 ((p : ℝ) ^ Nat.log p ⌊x⌋₊) := (𝓋 (p : ℝ) _).symm
            _ ≤ 𝒜 x := by
                have hpow : p ^ Nat.log p ⌊x⌋₊ ≤ ⌊x⌋₊ := 𝓯 p (by omega)
                exact 𝒬 (pow_pos (𝒭.mpr hpr.pos) _)
                  ((by exact_mod_cast hpow : ((p : ℝ) ^ Nat.log p ⌊x⌋₊) ≤ (⌊x⌋₊ : ℝ)).trans hNx)
      _ = (S.card : ℝ) * 𝒜 x := by rw [𝒯, nsmul_eq_mul]
  exact (hnorm_le.trans hT_le).trans
    (mul_le_mul_of_nonneg_right (card_primeFactors_not_dvd_le_log (NeZero.pos q) hd3 hdq)
      (𝒷 hx))

theorem totient_mul_ge_mul_totient (d m : ℕ) : d.totient * m.totient ≤ (d * m).totient :=
  Nat.totient_super_multiplicative d m

theorem div_totient_eq_sum_powerset {m : ℕ} (hm : 0 < m) :
    (m : ℝ) / (m.totient : ℝ) =
      ∑ s ∈ m.primeFactors.powerset, ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
  have htot := Nat.totient_eq_mul_prod_factors m
  have htotR : (m.totient : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hq := congrArg (Rat.cast : ℚ → ℝ) htot
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast, Rat.cast_one] using hq
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒭.mpr hm
  have hprod_eq : (m : ℝ) / (m.totient : ℝ) = ∏ p ∈ m.primeFactors, (1 + ((p : ℝ) - 1)⁻¹) := by
    rw [htotR, div_mul_eq_div_div, div_self hm_pos.ne', one_div, ← 𝓙]
    refine 𝓫 rfl fun p hp => ?_
    have hpr : p.Prime := 𝒣 hp
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
    ring
  rw [hprod_eq, 𝓣]

private lemma sum_inv_mul_sub_one_le_one (M : ℕ) :
    ∑ k ∈ 𝒝 2 M, ((k : ℝ) * ((k : ℝ) - 1))⁻¹ ≤ 1 := by
  by_cases hM : M < 2
  · have : 𝒝 2 M = ∅ := 𝔛 (by omega)
    rw [this, 𝔊]; norm_num
  · push Not at hM
    have hstrong : ∀ n : ℕ, 2 ≤ n →
        ∑ k ∈ 𝒝 2 n, ((k : ℝ) * ((k : ℝ) - 1))⁻¹ = 1 - (n : ℝ)⁻¹ := by
      intro n hn
      induction n, hn using 𝓵 with
      | base =>
        have h2 : 𝒝 2 2 = {2} := by ext x; simp
        rw [h2, 𝔇]; norm_num
      | succ k hk ih =>
        have hIcc : 𝒝 2 (k + 1) = insert (k + 1) (𝒝 2 k) := by
          ext x; simp only [𝒢, 𝓬]; omega
        rw [hIcc, 𝒾 (by simp), ih]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        push_cast
        have hsub1 : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
        rw [hsub1]
        field_simp [hk_pos.ne', (by linarith : (k : ℝ) + 1 ≠ 0)]
        ring
    rw [hstrong M hM]
    linarith [inv_nonneg.mpr (𝓔 (α := ℝ) M)]

theorem sum_inv_totient_le_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ 𝒝 1 M, (m.totient : ℝ)⁻¹ ≤ 6 * 𝒜 (2 * (M : ℝ)) := by
  set P : Finset ℕ := (𝒝 1 M).filter 𝓑
  set H : ℝ := ∑ k ∈ 𝒝 1 M, ((k : ℝ))⁻¹
  have hH_le : H ≤ 2 * 𝒜 (2 * (M : ℝ)) := by
    have h1 := Stage5DirichletLZeroFree.harmonic_sum_le_log_add_one hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := 𝒭.mpr hM
    have hlog2M : 𝒜 (2 * (M : ℝ)) = 𝒜 2 + 𝒜 (M : ℝ) := 𝓶 (by norm_num) hM_pos.ne'
    have hlog2_gt : (1 / 2 : ℝ) < 𝒜 2 := by linarith [𝓭]
    have hlogM_nn : 0 ≤ 𝒜 (M : ℝ) := 𝒷 (by exact_mod_cast hM)
    linarith
  have hstep1 :
      ∑ m ∈ 𝒝 1 M, (m.totient : ℝ)⁻¹ =
        ∑ m ∈ 𝒝 1 M,
          ∑ s ∈ P.powerset,
            if (∏ p ∈ s, p) ∣ m then ((m : ℝ))⁻¹ * ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ else 0 := by
    refine 𝒦 rfl fun m hm => ?_
    have hm_pos : 0 < m := (𝒢.mp hm).1
    have hm_le : m ≤ M := (𝒢.mp hm).2
    have hmR_pos : (0 : ℝ) < (m : ℝ) := 𝒭.mpr hm_pos
    have hexp := div_totient_eq_sum_powerset hm_pos
    have hinv : (m.totient : ℝ)⁻¹ = ((m : ℝ))⁻¹ * ((m : ℝ) / (m.totient : ℝ)) := by
      field_simp [hmR_pos.ne']
    rw [hinv, hexp, 𝒳, ← 𝒲]
    refine 𝒦 ?_ (fun _ _ => rfl)
    ext s
    simp only [𝓆, 𝒠, P]
    constructor
    · intro hs
      refine ⟨fun p hp => ?_, ?_⟩
      · have hmem := hs hp
        have hpr : p.Prime := 𝒣 hmem
        have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hmem
        exact 𝒠.mpr ⟨𝒢.mpr ⟨hpr.pos, (𝓊 hm_pos hpm).trans hm_le⟩, hpr⟩
      · exact (𝓍 _ _ _ hs).trans (𝒿 m)
    · rintro ⟨hsP, hdvd⟩ p hp
      have hpr : p.Prime := (𝒠.mp (hsP hp)).2
      have hpm : p ∣ m := (𝔔 _ hp).trans hdvd
      exact 𝓇.mpr ⟨hpr, hpm, hm_pos.ne'⟩
  rw [hstep1, 𝓐]
  have hinner : ∀ s ∈ P.powerset,
      ∑ m ∈ 𝒝 1 M,
          (if (∏ p ∈ s, p) ∣ m then ((m : ℝ))⁻¹ * ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ else 0) ≤
        H * ∏ p ∈ s, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
    intro s hs
    set r : ℕ := ∏ p ∈ s, p
    have hr_pos : 0 < r := 𝓱 fun p hp =>
      (𝒠.mp (𝓆.mp hs hp)).2.pos
    have hrR_pos : (0 : ℝ) < (r : ℝ) := 𝒭.mpr hr_pos
    rw [← 𝒲, ← 𝓄]
    have hbij :
        ∑ m ∈ (𝒝 1 M).filter (fun m => r ∣ m), ((m : ℝ))⁻¹ =
          ((r : ℝ))⁻¹ * ∑ k ∈ 𝒝 1 (M / r), ((k : ℝ))⁻¹ := by
      rw [𝒳]
      refine 𝓓 (fun m _ => m / r) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [𝒠, 𝒢] at hm ⊢
        obtain ⟨⟨hm1, hmM⟩, ⟨k, hk⟩⟩ := hm
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk
          omega
        rw [hk, 𝒺 _ hr_pos]
        exact ⟨hk1, (𝒸 hr_pos).mpr (by rw [mul_comm]; omega)⟩
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [𝒠] at hm₁ hm₂
        have h1 : r * (m₁ / r) = m₁ := 𝒴 hm₁.2
        have h2 : r * (m₂ / r) = m₂ := 𝒴 hm₂.2
        rw [← h1, ← h2, h]
      · intro k hk
        simp only [𝒢] at hk
        refine ⟨r * k, ?_, 𝒺 k hr_pos⟩
        simp only [𝒠, 𝒢]
        refine ⟨⟨𝓺 hr_pos hk.1, ?_⟩, dvd_mul_right r k⟩
        exact (𝒸 hr_pos).mp hk.2 |> fun h => by rwa [mul_comm] at h
      · intro m hm
        simp only [𝒠] at hm
        have h1 : (r : ℝ) * ((m / r : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast 𝒴 hm.2
        rw [← h1, mul_inv]
    have hHsub : ∑ k ∈ 𝒝 1 (M / r), ((k : ℝ))⁻¹ ≤ H := by
      refine 𝒨 ?_ fun _ _ _ => inv_nonneg.mpr (𝓔 _)
      exact 𝔚 (Nat.div_le_self M r)
    have hprod_nn : 0 ≤ ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := 𝓨 fun p hp => by
        have hpr : p.Prime := (𝒠.mp (𝓆.mp hs hp)).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        exact inv_nonneg.mpr (by linarith)
    have hprod_merge :
        ((r : ℝ))⁻¹ * ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ = ∏ p ∈ s, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
      have hr_cast : (r : ℝ) = ∏ p ∈ s, (p : ℝ) := by simp [r]
      rw [hr_cast, ← 𝓙, ← 𝔋]
      refine 𝓫 rfl fun p _ => (mul_inv _ _).symm
    calc (∑ m ∈ (𝒝 1 M).filter (fun m => r ∣ m), ((m : ℝ))⁻¹) * ∏ p ∈ s, ((p : ℝ) - 1)⁻¹
        = (((r : ℝ))⁻¹ * ∑ k ∈ 𝒝 1 (M / r), ((k : ℝ))⁻¹) * ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
          rw [hbij]
      _ ≤ (((r : ℝ))⁻¹ * H) * ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by gcongr
      _ = H * (((r : ℝ))⁻¹ * ∏ p ∈ s, ((p : ℝ) - 1)⁻¹) := by ring
      _ = H * ∏ p ∈ s, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by rw [hprod_merge]
  have hprod_le3 : ∏ p ∈ P, (1 + ((p : ℝ) * ((p : ℝ) - 1))⁻¹) ≤ 3 := by
    calc ∏ p ∈ P, (1 + ((p : ℝ) * ((p : ℝ) - 1))⁻¹)
        ≤ ∏ p ∈ P, 𝓖 (((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
          refine 𝔍 (fun p hp => ?_) (fun p _ => ?_)
          · have hpr : p.Prime := (𝒠.mp hp).2
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
            have hnn : 0 ≤ ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := inv_nonneg.mpr (by nlinarith)
            linarith
          · linarith [𝓪 (((p : ℝ) * ((p : ℝ) - 1))⁻¹)]
      _ = 𝓖 (∑ p ∈ P, ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := (𝔦 _ _).symm
      _ ≤ 𝓖 (∑ k ∈ 𝒝 2 M, ((k : ℝ) * ((k : ℝ) - 1))⁻¹) := by
          apply 𝓴.mpr
          refine 𝒨 ?_ fun k hk _ => ?_
          · intro p hp
            have hmem := 𝒠.mp hp
            exact 𝒢.mpr ⟨hmem.2.two_le, (𝒢.mp hmem.1).2⟩
          · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (𝒢.mp hk).1
            exact inv_nonneg.mpr (by nlinarith)
      _ ≤ 𝓖 1 := 𝓴.mpr (sum_inv_mul_sub_one_le_one M)
      _ ≤ 3 := by linarith [𝓮]
  calc ∑ s ∈ P.powerset,
          ∑ m ∈ 𝒝 1 M,
            (if (∏ p ∈ s, p) ∣ m then ((m : ℝ))⁻¹ * ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ else 0)
      ≤ ∑ s ∈ P.powerset, H * ∏ p ∈ s, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := 𝒧 hinner
    _ = H * ∑ s ∈ P.powerset, ∏ p ∈ s, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := (𝒳 _ _ _).symm
    _ = H * ∏ p ∈ P, (1 + ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by rw [𝓣]
    _ ≤ (2 * 𝒜 (2 * (M        : ℝ))) * 3 :=
        mul_le_mul hH_le hprod_le3 (𝓨 fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (𝒠.mp hp).2.two_le
          have hnn : 0 ≤ ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := inv_nonneg.mpr (by nlinarith)
          linarith) (by
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          have : 0 ≤ 𝒜 (2 * (M : ℝ)) := 𝒷 (by linarith)
          linarith)
    _ = 6 * 𝒜 (2 * (M : ℝ)) := by ring

theorem sum_inv_totient_dvd_le {d Q : ℕ} (hd : 1 ≤ d) (hdQ : d ≤ Q) :
    ∑ q ∈ (𝒝 1 Q).filter (fun q => d ∣ q), (q.totient : ℝ)⁻¹ ≤
      (6 / (d.totient : ℝ)) * 𝒜 (2 * (Q : ℝ) / (d : ℝ)) := by
  have hd_pos : 0 < d := hd
  have hM : 1 ≤ Q / d := (𝒸 hd_pos).mpr (by omega)
  have hphi_d_pos : (0 : ℝ) < (d.totient : ℝ) := 𝒭.mpr (𝒽.mpr hd_pos)
  have hbij :
      ∑ q ∈ (𝒝 1 Q).filter (fun q => d ∣ q), (q.totient : ℝ)⁻¹ =
        ∑ m ∈ 𝒝 1 (Q / d), ((d * m).totient : ℝ)⁻¹ := by
    refine 𝓓 (fun q _ => q / d) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [𝒠, 𝒢] at hq ⊢
      obtain ⟨⟨hq1, hqQ⟩, ⟨m, hm⟩⟩ := hq
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      rw [hm, 𝒺 _ hd_pos]
      exact ⟨hm1, (𝒸 hd_pos).mpr (by rw [mul_comm]; omega)⟩
    · intro q₁ hq₁ q₂ hq₂ h
      simp only [𝒠] at hq₁ hq₂
      rw [← 𝒴 hq₁.2, ← 𝒴 hq₂.2, h]
    · intro m hm
      simp only [𝒢] at hm
      refine ⟨d * m, ?_, 𝒺 m hd_pos⟩
      simp only [𝒠, 𝒢]
      refine ⟨⟨𝓺 hd_pos hm.1, ?_⟩, dvd_mul_right d m⟩
      have := (𝒸 hd_pos).mp hm.2
      rwa [mul_comm] at this
    · intro q hq
      simp only [𝒠] at hq
      rw [𝒴 hq.2]
  rw [hbij]
  have hstep :
      ∑ m ∈ 𝒝 1 (Q / d), ((d * m).totient : ℝ)⁻¹ ≤
        (d.totient : ℝ)⁻¹ * ∑ m ∈ 𝒝 1 (Q / d), (m.totient : ℝ)⁻¹ := by
    rw [𝒳]
    refine 𝒧 fun m hm => ?_
    have hm_pos : 0 < m := (𝒢.mp hm).1
    have hphi_m_pos : (0 : ℝ) < (m.totient : ℝ) := 𝒭.mpr (𝒽.mpr hm_pos)
    have hmul : (d.totient : ℝ) * (m.totient : ℝ) ≤ ((d * m).totient : ℝ) := by
      exact_mod_cast totient_mul_ge_mul_totient d m
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hphi_d_pos hphi_m_pos) hmul
  have hlog_le : 𝒜 (2 * ((Q / d : ℕ) : ℝ)) ≤ 𝒜 (2 * (Q : ℝ) / (d : ℝ)) := by
    have hdiv_le : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hpos : (0 : ℝ) < 2 * ((Q / d : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((Q / d : ℕ) : ℝ) := by exact_mod_cast hM
      linarith
    exact 𝒬 hpos (by linarith [show 2 * ((Q               : ℝ) / (d : ℝ)) = 2 * (Q : ℝ) / (d : ℝ) by ring])
  calc ∑ m ∈ 𝒝 1 (Q / d), ((d * m).totient : ℝ)⁻¹
      ≤ (d.totient : ℝ)⁻¹ * ∑ m ∈ 𝒝 1 (Q / d), (m.totient : ℝ)⁻¹ := hstep
    _ ≤ (d.totient : ℝ)⁻¹ * (6 * 𝒜 (2 * ((Q / d : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_inv_totient_le_log hM) (inv_nonneg.mpr hphi_d_pos.le)
    _ ≤ (d.totient : ℝ)⁻¹ * (6 * 𝒜 (2 * (Q : ℝ) / (d : ℝ))) := by
        gcongr
    _ = (6 / (d.totient : ℝ)) * 𝒜 (2 * (Q : ℝ) / (d : ℝ)) := by ring

end RHDirect.Stage8BarbanDavenport
end

noncomputable section

open Complex DirichletCharacter Finset Set Filter Topology RHDirect
open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage11BombieriVinogradov

def psiAPMaxError (q : ℕ) (x : ℝ) : ℝ :=
  if h : ((𝒥 q).filter (fun a => 𝒤 a q)).Nonempty then
    ((𝒥 q).filter (fun a => 𝒤 a q)).sup' h
      (fun a => |Stage2DirichletAP.chebyshevPsiAP q a x - x / (q.totient : ℝ)|)
  else 0

private lemma chebyshevPsiAP_mod (q a : ℕ) (x : ℝ) :
    Stage2DirichletAP.chebyshevPsiAP q a x = Stage2DirichletAP.chebyshevPsiAP q (a % q) x := by
  unfold Stage2DirichletAP.chebyshevPsiAP
  refine 𝒦 rfl fun n _ => ?_
  have hiff : n ≡ a [MOD q] ↔ n ≡ a % q [MOD q] := by
    simp [𝓼]
  by_cases h : n ≡ a [MOD q]
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

theorem abs_chebyshevPsiAP_sub_le_psiAPMaxError {q a : ℕ} (hq : 0 < q) (hcop : 𝒤 a q)
    (x : ℝ) :
    |Stage2DirichletAP.chebyshevPsiAP q a x - x / (q.totient : ℝ)| ≤ psiAPMaxError q x := by
  have hmem : a % q ∈ (𝒥 q).filter (fun b => 𝒤 b q) := by
    refine 𝒠.mpr ⟨𝓀.mpr (Nat.mod_lt a hq), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop.gcd_eq_one
  unfold psiAPMaxError
  rw [dif_pos ⟨a % q, hmem⟩, chebyshevPsiAP_mod q a x]
  exact 𝔐 (f := fun b =>
    |Stage2DirichletAP.chebyshevPsiAP q b x - x / (q.totient : ℝ)|) hmem

theorem psiAPMaxError_le_of_forall {q : ℕ} {x M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a : ℕ, 𝒤 a q →
      |Stage2DirichletAP.chebyshevPsiAP q a x - x / (q.totient : ℝ)| ≤ M) :
    psiAPMaxError q x ≤ M := by
  unfold psiAPMaxError
  split_ifs with hne
  · refine 𝔆 hne _ fun a ha => h a (𝒠.mp ha).2
  · exact hM

open Classical in

private lemma psiAPMaxError_le_prim_divisors {q Q : ℕ} [NeZero q] (hqQ : q ≤ Q)
    {x : ℝ} (hx : 3 ≤ x) (hQx : (Q : ℝ) ≤ x) :
    psiAPMaxError q x ≤
      (q.totient : ℝ)⁻¹ * (|RHDirect.chebyshevPsi x - x| + 2 * (𝒜 x) ^ 2) +
      (𝒜 x) ^ 2 +
      (q.totient : ℝ)⁻¹ *
        ∑ d ∈ (𝒝 3 Q).filter (fun d => d ∣ q),
          ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := by
  have hq1 : 1 ≤ q := NeZero.pos q
  have hx1 : 1 ≤ x := by linarith
  have hlogx_nn : 0 ≤ 𝒜 x := 𝒷 hx1
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := 𝒭.mpr (𝒽.mpr hq1)
  have hRHS_nn : 0 ≤
      (q.totient : ℝ)⁻¹ * (|RHDirect.chebyshevPsi x - x| + 2 * (𝒜 x) ^ 2) +
      (𝒜 x) ^ 2 +
      (q.totient : ℝ)⁻¹ *
        ∑ d ∈ (𝒝 3 Q).filter (fun d => d ∣ q),
          ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := by
    have hsum_nn : 0 ≤ ∑ d ∈ (𝒝 3 Q).filter (fun d => d ∣ q),
        ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := 𝒱 fun _ _ => 𝒱 fun _ _ => norm_nonneg _
    positivity
  refine psiAPMaxError_le_of_forall hRHS_nn fun a hcop => ?_
  rw [Stage2DirichletAP.chebyshevPsiAP_eq_principal_add_nonprincipal_re hcop x]
  have hsplit_eq :
      Stage2DirichletAP.chebyshevPsiCoprime q x / (q.totient : ℝ) +
          (q.totient : ℝ)⁻¹ *
            ∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
              (starRingEnd ℂ (χ (a : ZMod q)) * Stage2DirichletAP.chebyshevPsiChar χ x).re -
          x / (q.totient : ℝ) =
      (q.totient : ℝ)⁻¹ * (Stage2DirichletAP.chebyshevPsiCoprime q x - x) +
      (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
          (starRingEnd ℂ (χ (a : ZMod q)) * Stage2DirichletAP.chebyshevPsiChar χ x).re := by
    ring
  rw [hsplit_eq]
  
  have hlogq : 𝒜 (q : ℝ) ≤ 𝒜 x := 𝒬 (𝒭.mpr hq1) ((by exact_mod_cast hqQ : (q : ℝ) ≤ (Q : ℝ)).trans hQx)
  have hprinc : |Stage2DirichletAP.chebyshevPsiCoprime q x - x| ≤
      |RHDirect.chebyshevPsi x - x| + 2 * (𝒜 x) ^ 2 := by
    have hcop_bd := Stage2DirichletAP.chebyshevPsi_sub_chebyshevPsiCoprime_le_log hq1 hx1
    have hcop_nn := (Stage2DirichletAP.chebyshevPsi_sub_chebyshevPsiCoprime_bounds hq1 hx1).1
    have hlog2_gt : (1 / 2 : ℝ) < 𝒜 2 := by linarith [𝓭]
    have hdiff_le : RHDirect.chebyshevPsi x - Stage2DirichletAP.chebyshevPsiCoprime q x ≤
        2 * (𝒜 x) ^ 2 := by
      have h1 : 𝒜 (q : ℝ) / 𝒜 2 ≤ 2 * 𝒜 x := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 𝒜 2)]; nlinarith
      calc RHDirect.chebyshevPsi x - Stage2DirichletAP.chebyshevPsiCoprime q x
          ≤ (𝒜 (q : ℝ) / 𝒜 2) * 𝒜 x := hcop_bd
        _ ≤ (2 * 𝒜 x) * 𝒜 x := mul_le_mul_of_nonneg_right h1 hlogx_nn
        _ = 2 * (𝒜 x) ^ 2 := by ring
    have heq : Stage2DirichletAP.chebyshevPsiCoprime q x - x =
        (RHDirect.chebyshevPsi x - x) - (RHDirect.chebyshevPsi x - Stage2DirichletAP.chebyshevPsiCoprime q x) := by
      ring
    rw [heq]
    calc |(RHDirect.chebyshevPsi x - x) - (RHDirect.chebyshevPsi x - Stage2DirichletAP.chebyshevPsiCoprime q x)|
        ≤ |RHDirect.chebyshevPsi x - x| + |RHDirect.chebyshevPsi x - Stage2DirichletAP.chebyshevPsiCoprime q x| :=
          abs_sub _ _
      _ = |RHDirect.chebyshevPsi x - x| + (RHDirect.chebyshevPsi x - Stage2DirichletAP.chebyshevPsiCoprime q x) := by
          rw [abs_of_nonneg hcop_nn]
      _ ≤ |RHDirect.chebyshevPsi x - x| + 2 * (𝒜 x) ^ 2 := by linarith
  
  have hnonprinc :
      |∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
          (starRingEnd ℂ (χ (a : ZMod q)) * Stage2DirichletAP.chebyshevPsiChar χ x).re| ≤
        (q.totient : ℝ) * (𝒜 x) ^ 2 +
        ∑ d ∈ (𝒝 3 Q).filter (fun d => d ∣ q),
          ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := by
    have hstep1 :
        |∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
            (starRingEnd ℂ (χ (a : ZMod q)) * Stage2DirichletAP.chebyshevPsiChar χ x).re| ≤
          ∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
            (‖Stage2DirichletAP.chebyshevPsiChar χ.primitiveCharacter x‖ + (𝒜 x) ^ 2) := by
      refine (𝔙 _ _).trans (𝒧 fun χ hχ => ?_)
      have hχne : χ ≠ 1 := (𝓁.mp hχ).1
      have hre : |(starRingEnd ℂ (χ (a : ZMod q)) * Stage2DirichletAP.chebyshevPsiChar χ x).re| ≤
          ‖Stage2DirichletAP.chebyshevPsiChar χ x‖ := by
        calc |(starRingEnd ℂ (χ (a : ZMod q)) * Stage2DirichletAP.chebyshevPsiChar χ x).re|
            ≤ ‖starRingEnd ℂ (χ (a : ZMod q)) * Stage2DirichletAP.chebyshevPsiChar χ x‖ := 𝔅 _
          _ = ‖χ (a : ZMod q)‖ * ‖Stage2DirichletAP.chebyshevPsiChar χ x‖ := by
              rw [norm_mul, 𝔃]
          _ ≤ 1 * ‖Stage2DirichletAP.chebyshevPsiChar χ x‖ :=
              mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
          _ = ‖Stage2DirichletAP.chebyshevPsiChar χ x‖ := one_mul _
      have htr := Stage8BarbanDavenport.norm_chebyshevPsiChar_sub_primitive_le hχne hx1
      have hdiff : ‖Stage2DirichletAP.chebyshevPsiChar χ x -
          Stage2DirichletAP.chebyshevPsiChar χ.primitiveCharacter x‖ ≤ (𝒜 x) ^ 2 := by
        calc _ ≤ 𝒜 (q : ℝ) * 𝒜 x := htr
          _ ≤ 𝒜 x * 𝒜 x := mul_le_mul_of_nonneg_right hlogq hlogx_nn
          _ = (𝒜 x) ^ 2 := by ring
      have htri : ‖Stage2DirichletAP.chebyshevPsiChar χ x‖ ≤
          ‖Stage2DirichletAP.chebyshevPsiChar χ.primitiveCharacter x‖ +
            ‖Stage2DirichletAP.chebyshevPsiChar χ x -
              Stage2DirichletAP.chebyshevPsiChar χ.primitiveCharacter x‖ := by
        simpa using norm_add_le (Stage2DirichletAP.chebyshevPsiChar χ.primitiveCharacter x)
          (Stage2DirichletAP.chebyshevPsiChar χ x - Stage2DirichletAP.chebyshevPsiChar χ.primitiveCharacter x)
      linarith
    
    set target : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
      ((𝒝 3 Q).filter (fun d => d ∣ q)).sigma fun d =>
        𝒡.filter fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive
    let toPrim : DirichletCharacter ℂ q → (Σ d : ℕ, DirichletCharacter ℂ d) :=
      fun χ => ⟨χ.conductor, χ.primitiveCharacter⟩
    let induceFrom : (Σ d : ℕ, DirichletCharacter ℂ d) → DirichletCharacter ℂ q :=
      fun p => if h : p.1 ∣ q then DirichletCharacter.changeLevel h p.2 else 1
    have hind_eq : ∀ χ : DirichletCharacter ℂ q, induceFrom (toPrim χ) = χ := fun χ => by
      dsimp only [induceFrom, toPrim]
      rw [dif_pos χ.conductor_dvd_level, χ.changeLevel_primitiveCharacter]
    have hinj : Set.InjOn toPrim ((𝒡.erase (1 : DirichletCharacter ℂ q)) : Set (DirichletCharacter ℂ q)) := by
      intro χ₁ _ χ₂ _ h
      rw [← hind_eq χ₁, ← hind_eq χ₂, h]
    have hmaps : ∀ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q), toPrim χ ∈ target := by
      intro χ hχ
      have hχne : χ ≠ 1 := (𝓁.mp hχ).1
      have hd3 : 3 ≤ χ.conductor := Stage8BarbanDavenport.three_le_conductor_of_ne_one hχne
      have hdq : χ.conductor ∣ q := χ.conductor_dvd_level
      have hdle : χ.conductor ≤ Q := (𝓊 hq1 hdq).trans hqQ
      simp only [target, toPrim, 𝔏, 𝒠, 𝒢, 𝓲, true_and]
      exact ⟨⟨⟨hd3, hdle⟩, hdq⟩, χ.primitiveCharacter_isPrimitive⟩
    have hprim_sum :
        ∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
            ‖Stage2DirichletAP.chebyshevPsiChar χ.primitiveCharacter x‖ ≤
          ∑ d ∈ (𝒝 3 Q).filter (fun d => d ∣ q),
            ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := by
      have hsig :
          ∑ p ∈ target, ‖Stage2DirichletAP.chebyshevPsiChar p.2 x‖ =
            ∑ d ∈ (𝒝 3 Q).filter (fun d => d ∣ q),
              ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
                ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := 𝔈 _ _ _
      rw [← hsig]
      calc ∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
              ‖Stage2DirichletAP.chebyshevPsiChar (toPrim χ).2 x‖
          = ∑ p ∈ (𝒡.erase (1 : DirichletCharacter ℂ q)).image toPrim,
              ‖Stage2DirichletAP.chebyshevPsiChar p.2 x‖ :=
            (𝔉 (f := fun p : Σ d : ℕ, DirichletCharacter ℂ d =>
              ‖Stage2DirichletAP.chebyshevPsiChar p.2 x‖) hinj).symm
        _ ≤ ∑ p ∈ target, ‖Stage2DirichletAP.chebyshevPsiChar p.2 x‖ := 𝒨 (𝔑.mpr hmaps)
              fun _ _ _ => norm_nonneg _
    have hcard_le : ((𝒡.erase (1 : DirichletCharacter ℂ q)).card : ℝ) ≤ (q.totient : ℝ) := by
      have htot : 𝓘 (DirichletCharacter ℂ q) = q.totient := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      have hnat : (𝒡.erase (1 : DirichletCharacter ℂ q)).card ≤ q.totient := by
        calc _ ≤ (𝒡 : Finset (DirichletCharacter ℂ q)).card := 𝔖 (𝔓 _ _)
          _ = q.totient := by rw [𝔕, htot]
      exact_mod_cast hnat
    rw [𝓂, 𝒯, nsmul_eq_mul] at hstep1
    have herr := mul_le_mul_of_nonneg_right hcard_le (sq_nonneg (𝒜 x))
    linarith
  
  have h1 : |(q.totient : ℝ)⁻¹ * (Stage2DirichletAP.chebyshevPsiCoprime q x - x) +
      (q.totient : ℝ)⁻¹ * ∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
        (starRingEnd ℂ (χ (a : ZMod q)) * Stage2DirichletAP.chebyshevPsiChar χ x).re| ≤
      (q.totient : ℝ)⁻¹ * |Stage2DirichletAP.chebyshevPsiCoprime q x - x| +
      (q.totient : ℝ)⁻¹ * |∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
        (starRingEnd ℂ (χ (a : ZMod q)) * Stage2DirichletAP.chebyshevPsiChar χ x).re| := by
    calc _ ≤ |(q.totient : ℝ)⁻¹ * (Stage2DirichletAP.chebyshevPsiCoprime q x - x)| +
            |(q.totient : ℝ)⁻¹ * ∑ χ ∈ 𝒡.erase (1 : DirichletCharacter ℂ q),
              (starRingEnd ℂ (χ (a : ZMod q)) * Stage2DirichletAP.chebyshevPsiChar χ x).re| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hphi_pos)]
  have h2 := mul_le_mul_of_nonneg_left hprinc (inv_nonneg.mpr hphi_pos.le)
  have h3 := mul_le_mul_of_nonneg_left hnonprinc (inv_nonneg.mpr hphi_pos.le)
  have hcancel : (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * (𝒜 x) ^ 2 +
      ∑ d ∈ (𝒝 3 Q).filter (fun d => d ∣ q),
        ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖) =
      (𝒜 x) ^ 2 + (q.totient : ℝ)⁻¹ *
        ∑ d ∈ (𝒝 3 Q).filter (fun d => d ∣ q),
          ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hphi_pos.ne', one_mul]
  linarith

open Classical in

theorem sum_psiAPMaxError_le_prim_sum {Q : ℕ} (hQ : 1 ≤ Q) {x : ℝ} (hx : 3 ≤ x)
    (hQx : (Q : ℝ) ≤ x) :
    ∑ q ∈ 𝒝 1 Q, psiAPMaxError q x ≤
      12 * 𝒜 x * (|RHDirect.chebyshevPsi x - x| + 2 * (𝒜 x) ^ 2) +
      (Q : ℝ) * (𝒜 x) ^ 2 +
      12 * 𝒜 x *
        ∑ k ∈ 𝓸 2 Q,
          (1 / (𝓹 (k + 1) : ℝ)) *
            ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ (k + 1) => ψ.IsPrimitive),
              ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := by
  have hlog2Q : 𝒜 (2 * (Q : ℝ)) ≤ 2 * 𝒜 x := by
    have hle : 2 * (Q : ℝ) ≤ x ^ 2 := by nlinarith
    calc 𝒜 (2 * (Q        : ℝ)) ≤ 𝒜 (x ^ 2) := 𝒬 (by positivity) hle
      _ = 2 * 𝒜 x := by rw [𝓋]; push_cast; ring
  have hsum_inv : ∑ q ∈ 𝒝 1 Q, (q.totient : ℝ)⁻¹ ≤ 12 * 𝒜 x := by
    calc ∑ q ∈ 𝒝 1 Q, (q.totient          : ℝ)⁻¹
        ≤ 6 * 𝒜 (2 * (Q : ℝ)) := Stage8BarbanDavenport.sum_inv_totient_le_log hQ
      _ ≤ 12 * 𝒜 x := by linarith
  have hper : ∀ q ∈ 𝒝 1 Q,
      psiAPMaxError q x ≤
        (q.totient : ℝ)⁻¹ * (|RHDirect.chebyshevPsi x - x| + 2 * (𝒜 x) ^ 2) +
        (𝒜 x) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ d ∈ (𝒝 3 Q).filter (fun d => d ∣ q),
            ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := by
    intro q hq
    have hq1 : 1 ≤ q := (𝒢.mp hq).1
    have hqQ : q ≤ Q := (𝒢.mp hq).2
    have : NeZero q := ⟨by omega⟩
    exact psiAPMaxError_le_prim_divisors hqQ hx hQx
  have hsum_all := 𝒧 hper
  rw [𝓂, 𝓂, ← 𝓄, 𝒯, 𝓃, 𝓰, nsmul_eq_mul] at hsum_all
  
  have hswap :
      ∑ q ∈ 𝒝 1 Q, (q.totient : ℝ)⁻¹ *
          ∑ d ∈ (𝒝 3 Q).filter (fun d => d ∣ q),
            ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ =
        ∑ d ∈ 𝒝 3 Q,
          (∑ q ∈ (𝒝 1 Q).filter (fun q => d ∣ q), (q.totient : ℝ)⁻¹) *
            ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := by
    have h1 : ∀ q ∈ 𝒝 1 Q,
        (q.totient : ℝ)⁻¹ *
          ∑ d ∈ (𝒝 3 Q).filter (fun d => d ∣ q),
            ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ =
        ∑ d ∈ 𝒝 3 Q,
          if d ∣ q then
            (q.totient : ℝ)⁻¹ *
              ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
                ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖
          else 0 := by
      intro q _
      rw [𝒳, 𝒲]
    rw [𝒦 rfl h1, 𝓐]
    refine 𝒦 rfl fun d _ => ?_
    rw [← 𝒲, ← 𝓄]
  have hd_bound :
      ∑ d ∈ 𝒝 3 Q,
          (∑ q ∈ (𝒝 1 Q).filter (fun q => d ∣ q), (q.totient : ℝ)⁻¹) *
            ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ ≤
        12 * 𝒜 x *
          ∑ k ∈ 𝓸 2 Q,
            (1 / (𝓹 (k + 1) : ℝ)) *
              ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ (k + 1) => ψ.IsPrimitive),
                ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := by
    have hle1 :
        ∑ d ∈ 𝒝 3 Q,
            (∑ q ∈ (𝒝 1 Q).filter (fun q => d ∣ q), (q.totient : ℝ)⁻¹) *
              ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
                ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ ≤
          ∑ d ∈ 𝒝 3 Q,
            (12 * 𝒜 x * (1 / (d.totient : ℝ))) *
              ∑ ψ ∈ 𝒡.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
                ‖Stage2DirichletAP.chebyshevPsiChar ψ x‖ := by
      refine 𝒧 fun d hd => ?_
      have hd1 : 1 ≤ d := by have := (𝒢.mp hd).1; omega
      have hdQ : d ≤ Q := (𝒢.mp hd).2
      have hdiv := Stage8BarbanDavenport.sum_inv_totient_dvd_le hd1 hdQ
      have hlog_le : 𝒜 (2 * (Q : ℝ) / (d : ℝ)) ≤ 2 * 𝒜 x := by
        have h1 : 2 * (Q : ℝ) / (d : ℝ) ≤ 2 * (Q : ℝ) :=
          div_le_self (by positivity) (by exact_mod_cast hd1)
        exact (𝒬 (by positivity) h1).trans hlog2Q
      have hcoef : ∑ q ∈ (𝒝 1 Q).filter (fun q => d ∣ q), (q.totient : ℝ)⁻¹ ≤
          12 * 𝒜 x * (1 / (d.totient : ℝ)) := by
        have hphi_pos : (0 : ℝ) < (d.totient : ℝ) := 𝒭.mpr (𝒽.mpr hd1)
        calc _ ≤ (6 / (d.totient : ℝ)) * 𝒜 (2 * (Q : ℝ) / (d : ℝ)) := hdiv
          _ ≤ (6 / (d.totient : ℝ)) * (2 * 𝒜 x) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = 12 * 𝒜 x * (1 / (d.totient : ℝ)) := by ring
      exact mul_le_mul_of_nonneg_right hcoef (𝒱 fun _ _ => norm_nonneg _)
    refine hle1.trans_eq ?_
    rw [𝒳]
    symm
    refine 𝓓 (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [𝓳, 𝒢] at hk ⊢; omega
    · intro k₁ _ k₂ _ h; omega
    · intro d hd; simp only [𝒢] at hd
      exact ⟨d - 1, 𝓳.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; ring
  have h1_le := mul_le_mul_of_nonneg_right hsum_inv (by positivity : 0 ≤ |RHDirect.chebyshevPsi x - x| + 2 * (𝒜 x) ^ 2)
  linarith

end RHDirect.Stage11BombieriVinogradov
end

open Finset Real RHDirect RHDirect.Stage2DirichletAP RHDirect.Stage11BombieriVinogradov
open scoped Classical ArithmeticFunction.vonMangoldt

theorem OMA.solution : OMA.R_Erdos6_erdos_6_variants_increasing_R1_H1_R1.H3 := by
  classical
  intro x hx Q hQ hQx a ha
  have hsum := sum_psiAPMaxError_le_prim_sum hQ hx hQx
  have per (q : ℕ) (hq : q ∈ Icc 1 Q) :
      |∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p%q=a q%q), log p -
        x/(q.totient:ℝ)| ≤ sqrt x*log x + psiAPMaxError q x := by
    have heq : (∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p%q=a q%q), log p) =
        chebyshevThetaAP q (a q) x := by
      simp only [chebyshevThetaAP, sum_filter, 𝓼]
      apply sum_congr rfl
      intro p hp
      by_cases h : p.Prime ∧ p%q=a q%q <;> simp [h]
    rw [heq]
    calc
      _ ≤ |chebyshevThetaAP q (a q) x - chebyshevPsiAP q (a q) x| +
          |chebyshevPsiAP q (a q) x - x/(q.totient:ℝ)| := abs_sub_le _ _ _
      _ ≤ _ := by
        apply add_le_add
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (chebyshevThetaAP_le_chebyshevPsiAP _ _ _))]
          exact chebyshevPsiAP_sub_chebyshevThetaAP_le _ _ (by linarith)
        · exact abs_chebyshevPsiAP_sub_le_psiAPMaxError (mem_Icc.mp hq).1 (ha q) x
  have sum := sum_le_sum per
  rw [sum_add_distrib, sum_const, 𝓃, 𝓰, nsmul_eq_mul] at sum
  have hnn : 0 ≤ (Q:ℝ)*(sqrt x*log x) := mul_nonneg (𝓔 _) (mul_nonneg (sqrt_nonneg _) (log_nonneg (by linarith)))
  dsimp [RHDirect.chebyshevPsi,chebyshevPsiChar] at hsum
  linarith only [sum,hsum,hnn]
