import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Signed Fourier estimates for the prime boxes. -/
-- Credit: @ZJU-LAPUTA
-- The port incorporates Apache-2.0 Lean material from Bombieri-Vinogradov in Lean 0.1.4,
-- PrimeNumberTheoremAnd, and subfish-zhou/goldbach-lean at 9d4c3a4010d42aedd9e7231bf94386019cfffccc.
-- Lean module boundaries and application lemmas have been adapted for this submission.
namespace AnalyticNumberTheory.LargeSieve
end AnalyticNumberTheory.LargeSieve
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.CommonModulusLS
end TwinH2.CommonModulusLS
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
section
namespace TwinH2.PrimeConditions
private theorem totient_square_bounds (n : ℕ) :
    (n % 2 = 1 → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp]
      have hp1 : 1 ≤ p ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      have hpk : p ^ k ≤ (p ^ k) ^ 2 := by nlinarith
      by_cases hp2 : p = 2
      · subst p
        constructor
        · intro hodd
          simp [pow_succ, Nat.mul_mod] at hodd
        · simp only [Nat.reduceSub, mul_one, pow_succ]
          nlinarith
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
        have hbase : p ≤ (p - 1) ^ 2 := by nlinarith
        have hprod := Nat.mul_le_mul hpk hbase
        have hbound : p ^ (k + 1) ≤ (p ^ k * (p - 1)) ^ 2 := by
          rw [pow_succ]
          nlinarith [hprod]
        exact ⟨fun _ => hbound, by omega⟩
  | coprime m n hm hn hmn ihm ihn =>
    rw [Nat.totient_mul hmn]
    have hoddm (ho : (m * n) % 2 = 1) : m % 2 = 1 := by
      have hlt := Nat.mod_lt m (by omega : 0 < 2)
      by_contra h
      have hz : m % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    have hoddn (ho : (m * n) % 2 = 1) : n % 2 = 1 := by
      have hlt := Nat.mod_lt n (by omega : 0 < 2)
      by_contra h
      have hz : n % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    constructor
    · intro ho
      have hprod := Nat.mul_le_mul (ihm.1 (hoddm ho)) (ihn.1 (hoddn ho))
      simpa [mul_pow] using hprod
    · by_cases hm0 : m % 2 = 0
      · have hn1 : n % 2 = 1 := by
          have hlt := Nat.mod_lt n (by omega : 0 < 2)
          by_contra h
          have hn0 : n % 2 = 0 := by omega
          exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2)
            (Nat.dvd_of_mod_eq_zero hm0) (Nat.dvd_of_mod_eq_zero hn0) hmn
        have hprod := Nat.mul_le_mul ihm.2 (ihn.1 hn1)
        nlinarith [hprod]
      · have hm1 : m % 2 = 1 := by
          have := Nat.mod_lt m (by omega : 0 < 2)
          omega
        have hprod := Nat.mul_le_mul (ihm.1 hm1) ihn.2
        nlinarith [hprod]
theorem le_two_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (totient_square_bounds n).2
theorem reciprocal_totient_le_two_div_sqrt {q : ℕ} (hq : 0 < q) :
    (1 : ℝ) / q.totient ≤ 2 / Real.sqrt q := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hqR
  have hbound : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
    exact_mod_cast le_two_totient_sq q
  have hsquare := Real.sq_sqrt hqR.le
  have hroot : Real.sqrt q ≤ 2 * (q.totient : ℝ) := by nlinarith
  exact (div_le_div_iff₀ hφ hs).2 (by simpa using hroot)
end TwinH2.PrimeConditions
end
section
section
open ArithmeticFunction hiding log
open Nat hiding log
open Finset Topology
open BigOperators Filter Real Classical Asymptotics
open MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega Chebyshev
open Classical in
noncomputable def pi (x : ℝ) : ℝ :=
  Nat.primeCounting ⌊x⌋₊
end
end
section
section
noncomputable def Real.primeCountingZMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard
namespace BombieriVinogradov
noncomputable def primeCounting (x : ℝ) : ℝ :=
  pi x
end BombieriVinogradov
end
end
section
namespace BombieriVinogradov.PrimeCountingConversion
def primeProgressionNat (N q : Nat) (a : ZMod q) : Nat :=
  ((Finset.Icc 1 N).filter (fun n : Nat => And n.Prime ((n : ZMod q) = a))).card
def primeGlobalNat (N : Nat) : Nat :=
  ((Finset.Icc 1 N).filter Nat.Prime).card
end BombieriVinogradov.PrimeCountingConversion
end
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeGlobalNat_eq_primeCounting (N : Nat) :
    primeGlobalNat N = N.primeCounting := by
  unfold primeGlobalNat
  calc
    ((Finset.Icc 1 N).filter Nat.Prime).card = N.primesLE.card :=
      congrArg Finset.card (Nat.primesLE_eq_filter_Icc_one N).symm
    _ = N.primeCounting := Nat.primesLE_card_eq_primeCounting N
theorem primeProgressionNat_eq_primeCountingZMod {x : Real} (hx : 0 <= x)
    (q : Nat) (a : ZMod q) :
    primeProgressionNat (Nat.floor x) q a = Real.primeCountingZMod x q a := by
  let S : Set Nat := {n | And n.Prime (And ((n : ZMod q) = a) ((n : Real) <= x))}
  have hSubset : S <= Set.Iic (Nat.floor x) := by
    intro n hn
    exact Nat.le_floor hn.2.2
  have hFinite : S.Finite := (Set.finite_Iic (Nat.floor x)).subset hSubset
  have hSet : {n : Nat | And n.Prime
      (And ((n : ZMod q) = a) ((n : Real) <= x))} = S := by rfl
  unfold Real.primeCountingZMod
  rw [hSet, Set.ncard_eq_toFinset_card S hFinite]
  unfold primeProgressionNat
  apply congrArg Finset.card
  ext n
  rw [hFinite.mem_toFinset]
  apply Iff.intro
  case mp =>
    intro hn
    have hData := Finset.mem_filter.mp hn
    have hRange := Finset.mem_Icc.mp hData.1
    have hnCast : (n : Real) <= (Nat.floor x : Real) := Nat.cast_le.mpr hRange.2
    exact And.intro hData.2.1
      (And.intro hData.2.2 (hnCast.trans (Nat.floor_le hx)))
  case mpr =>
    intro hn
    have hUpper : n <= Nat.floor x := Nat.le_floor hn.2.2
    exact Finset.mem_filter.mpr
      (And.intro (Finset.mem_Icc.mpr (And.intro hn.1.one_le hUpper))
        (And.intro hn.1 hn.2.1))
end BombieriVinogradov.PrimeCountingConversion
end
section
section
open Finset Nat Real
namespace BombieriVinogradov
noncomputable def primeDiscrepancy (x : Real) (q : Nat) (a : (ZMod q)ˣ) : Real :=
  |(Real.primeCountingZMod x q a : Real) - primeCounting x / q.totient|
end BombieriVinogradov
end
end
section
open Filter Finset
open BombieriVinogradov.PrimeCountingConversion
namespace TwinH2.PrimeConditions
theorem primeProgressionNat_le_div_add_one (N q : ℕ) (a : ZMod q) :
    primeProgressionNat N q a ≤ N / q + 1 := by
  classical
  let S := (Icc 1 N).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a)
  have hinj : Set.InjOn (fun n : ℕ => n / q) S := by
    intro m hm n hn he
    have hcast : (m : ZMod q) = n :=
      (mem_filter.mp hm).2.2.trans (mem_filter.mp hn).2.2.symm
    have hmod : m % q = n % q := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
    change m / q = n / q at he
    calc
      m = m % q + q * (m / q) := (Nat.mod_add_div m q).symm
      _ = n % q + q * (n / q) := by rw [hmod, he]
      _ = n := Nat.mod_add_div n q
  have himage : S.image (fun n => n / q) ⊆ range (N / q + 1) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
  calc
    primeProgressionNat N q a = S.card := rfl
    _ = (S.image (fun n => n / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (N / q + 1)).card := card_le_card himage
    _ = _ := card_range _
theorem primeGlobalNat_le (N : ℕ) : primeGlobalNat N ≤ N := by
  unfold primeGlobalNat
  calc
    _ ≤ (Icc 1 N).card := card_filter_le _ _
    _ = N := by simp
theorem primeCounting_le {x : ℝ} (hx : 0 ≤ x) :
    BombieriVinogradov.primeCounting x ≤ x := by
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x
  rw [← primeGlobalNat_eq_primeCounting]
  exact (Nat.cast_le.mpr (primeGlobalNat_le _)).trans (Nat.floor_le hx)
theorem primeCountingZMod_le {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q)
    (a : ZMod q) :
    (Real.primeCountingZMod x q a : ℝ) ≤ x / q + 1 := by
  rw [← primeProgressionNat_eq_primeCountingZMod hx]
  have hn := Nat.mul_le_mul_left q (primeProgressionNat_le_div_add_one ⌊x⌋₊ q a)
  have hd := Nat.mul_div_le ⌊x⌋₊ q
  have hb : q * primeProgressionNat ⌊x⌋₊ q a ≤ ⌊x⌋₊ + q := by
    nlinarith
  have hcast : (q : ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤ x + q :=
    (by exact_mod_cast hb : (q : ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤
      (⌊x⌋₊ : ℝ) + q).trans (add_le_add (Nat.floor_le hx) le_rfl)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh : (primeProgressionNat ⌊x⌋₊ q a : ℝ) ≤ (x + (q : ℝ)) / q :=
    (le_div_iff₀ hqR).2 (by simpa [mul_comm] using hcast)
  calc
    _ ≤ (x + q) / q := hh
    _ = x / q + 1 := by field_simp
theorem large_modulus_scalar {x : ℝ} (hx : 1 ≤ x) {q : ℕ}
    (hq : 0 < q) (hlarge : x ^ (1/3 : ℝ) ≤ (q : ℝ)) :
    x / q + 1 + 2*x / Real.sqrt q ≤ 4 * x ^ (5/6 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : 0 < x ^ (1/6 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hsix : x ^ (1/6 : ℝ) ≤ x ^ (1/3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hsqrt : x ^ (1/6 : ℝ) ≤ Real.sqrt q := by
    calc
      _ = Real.sqrt (x ^ (1/3 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
        norm_num
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt hlarge
  have hdiv : x / x ^ (1/6 : ℝ) = x ^ (5/6 : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) / x ^ (1/6 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) - 1/6) := (Real.rpow_sub hx0 _ _).symm
      _ = _ := by norm_num
  have hqbound : x / q ≤ x ^ (5/6 : ℝ) := by
    rw [← hdiv]
    exact div_le_div_of_nonneg_left hx0.le hpow (hsix.trans hlarge)
  have hsbound : 2 * x / Real.sqrt q ≤ 2 * x ^ (5/6 : ℝ) := by
    calc
      _ ≤ 2 * x / x ^ (1/6 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hpow hsqrt
      _ = _ := by rw [mul_div_assoc, hdiv]
  have hone : 1 ≤ x ^ (5/6 : ℝ) := Real.one_le_rpow hx (by norm_num)
  linarith
theorem log_rpow_le_rpow_eventually (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ A ≤ x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop A hδ).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hb hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) A),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) δ), one_mul] using hb
end TwinH2.PrimeConditions
end
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
noncomputable def classDefect (q r p : ℕ) : ℝ :=
  (if p % q = r % q then 1 else 0) -
    (if p.Coprime q then 1 else 0) / (q.totient : ℝ)
theorem abs_classDefect_le_one {q : ℕ} (hq : 0 < q) (r p : ℕ) :
    |classDefect q r p| ≤ 1 := by
  have hnat : 1 ≤ q.totient := Nat.totient_pos.mpr hq
  have hφ : (1:ℝ) ≤ (q.totient:ℝ) := by exact_mod_cast hnat
  have hpos : (0:ℝ) < (q.totient:ℝ) := by linarith
  have hlo : 0 ≤ (1:ℝ) / (q.totient:ℝ) := by positivity
  have hhi : (1:ℝ) / (q.totient:ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  unfold classDefect
  split_ifs <;> rw [abs_le] <;> constructor <;> (try simp only [zero_div]) <;> linarith
theorem prime_deletion_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {d : ℕ}
    (hd : d ≠ 0) (f : ℕ → ℝ) (hf : ∀ p ∈ s, |f p| ≤ 1) :
    |(∑ p ∈ s.filter (fun p => p.Coprime d), f p) - ∑ p ∈ s, f p| ≤
      (d.primeFactors.card : ℝ) := by
  classical
  let bad := s.filter (fun p => ¬p.Coprime d)
  have hsub : bad ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hps, hnc⟩ := Finset.mem_filter.mp hp
    have hpprime := hs p hps
    have hdvd : p ∣ d := by
      by_contra hn
      exact hnc (hpprime.coprime_iff_not_dvd.mpr hn)
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hdvd, hd⟩
  have hpart := Finset.sum_filter_add_sum_filter_not s (fun p => p.Coprime d) f
  have he : (∑ p ∈ s.filter (fun p => p.Coprime d), f p) - ∑ p ∈ s, f p =
      -(∑ p ∈ bad, f p) := by
    rw [← hpart]
    dsimp only [bad]
    abel
  rw [he, abs_neg]
  calc
    _ ≤ ∑ p ∈ bad, |f p| := by simpa only [Real.norm_eq_abs] using (norm_sum_le bad f)
    _ ≤ ∑ _ ∈ bad, (1:ℝ) := Finset.sum_le_sum (fun p hp => hf p (Finset.mem_filter.mp hp).1)
    _ = (bad.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (Finset.card_le_card hsub)
theorem siegelWalfisz_auxiliary (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {q d : ℕ} (hq : 0 < q) (hd : d ≠ 0) (r : ℕ) :
    |∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p| ≤
      |∑ p ∈ s, classDefect q r p| + (d.primeFactors.card:ℝ) := by
  have h := prime_deletion_bound s hs hd (classDefect q r)
    (fun p _ => abs_classDefect_le_one hq r p)
  let u := ∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p
  let v := ∑ p ∈ s, classDefect q r p
  change |u - v| ≤ _ at h
  change |u| ≤ |v| + _
  calc
    |u| = |(u-v) + v| := by rw [sub_add_cancel]
    _ ≤ |u-v| + |v| := abs_add_le _ _
    _ ≤ _ := by linarith
end TwinH2.PrimeConditions
end
section
open Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
noncomputable def ordinaryDefect (s : Finset ℕ) (q r : ℕ) : ℝ :=
  ((s.filter (fun p => p % q = r % q)).card : ℝ) - (s.card : ℝ) / q.totient
theorem short_prime_two_corrections (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {q d : ℕ}
    (hq : 0 < q) (hd : d ≠ 0) (r : ℕ) :
    |∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p| ≤ |ordinaryDefect s q r| +
      (q.primeFactors.card : ℝ) / q.totient + (d.primeFactors.card : ℝ) := by
  classical
  let G : ℝ := ((s.filter (fun p => p.Coprime q)).card : ℝ)
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcount : |G - (s.card : ℝ)| ≤ (q.primeFactors.card : ℝ) := by
    simpa [G] using prime_deletion_bound s hs hq.ne' (fun _ => (1:ℝ)) (by simp)
  have hsum : (∑ p ∈ s, classDefect q r p) =
      ordinaryDefect s q r - (G - s.card) / q.totient := by
    simp only [classDefect, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_boole,
      ordinaryDefect, G]
    ring
  have hsieve := siegelWalfisz_auxiliary s hs hq hd r
  rw [hsum] at hsieve
  refine hsieve.trans (add_le_add ?_ le_rfl)
  apply (abs_sub _ _).trans
  rw [abs_div, abs_of_pos hφ]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hcount hφ.le)
end TwinH2.PrimeConditions
end
section
open Filter Finset
open scoped BigOperators
open BombieriVinogradov.PrimeCountingConversion
namespace TwinH2.PrimeConditions
noncomputable def endpointPrimes (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter Nat.Prime
noncomputable def shortPrimeInterval (u v : ℝ) : Finset ℕ :=
  endpointPrimes v \ endpointPrimes u
noncomputable def centeredPrimeEndpoint (x : ℝ) (q r : ℕ) : ℝ :=
  ∑ p ∈ endpointPrimes x, classDefect q r p
theorem endpointPrimes_prime {x : ℝ} {p : ℕ} (hp : p ∈ endpointPrimes x) : p.Prime :=
  (mem_filter.mp hp).2
theorem endpointPrimes_mono {u v : ℝ} (huv : u ≤ v) :
    endpointPrimes u ⊆ endpointPrimes v := by
  apply filter_subset_filter
  exact Icc_subset_Icc_right (Nat.floor_mono huv)
theorem mem_endpointPrimes {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    p ∈ endpointPrimes x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  constructor
  · intro hp
    obtain ⟨hI, hP⟩ := mem_filter.mp hp
    exact ⟨hP, (Nat.cast_le.mpr (mem_Icc.mp hI).2).trans (Nat.floor_le hx)⟩
  · rintro ⟨hP, hpx⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hP.one_le, Nat.le_floor hpx⟩, hP⟩
theorem mem_shortPrimeInterval {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (p : ℕ) :
    p ∈ shortPrimeInterval u v ↔ p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v := by
  constructor
  · intro hp
    obtain ⟨hpv, hpu⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hP, hv⟩ := (mem_endpointPrimes (hu.trans huv) p).mp hpv
    refine ⟨hP, ?_, hv⟩
    exact lt_of_not_ge (fun h => hpu ((mem_endpointPrimes hu p).mpr ⟨hP, h⟩))
  · rintro ⟨hP, hpu, hpv⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_endpointPrimes (hu.trans huv) p).mpr ⟨hP, hpv⟩, ?_⟩
    intro h
    exact (not_le_of_gt hpu) ((mem_endpointPrimes hu p).mp h).2
theorem endpointPrimes_card (x : ℝ) :
    ((endpointPrimes x).card : ℝ) = BombieriVinogradov.primeCounting x := by
  change (primeGlobalNat ⌊x⌋₊ : ℝ) = (Nat.primeCounting ⌊x⌋₊ : ℝ)
  rw [primeGlobalNat_eq_primeCounting]
theorem endpointPrimes_residue_card {x : ℝ} (hx : 0 ≤ x) (q r : ℕ) :
    ((endpointPrimes x).filter (fun p => p % q = r % q)).card =
      Real.primeCountingZMod x q (r : ZMod q) := by
  rw [← primeProgressionNat_eq_primeCountingZMod hx]
  unfold endpointPrimes primeProgressionNat
  rw [filter_filter]
  congr 1
  ext p
  simp only [mem_filter, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
theorem ordinaryDefect_endpoint {x : ℝ} (hx : 0 ≤ x) {q r : ℕ} (hr : r.Coprime q) :
    |ordinaryDefect (endpointPrimes x) q r| =
      BombieriVinogradov.primeDiscrepancy x q (ZMod.unitOfCoprime r hr) := by
  unfold ordinaryDefect BombieriVinogradov.primeDiscrepancy
  rw [endpointPrimes_residue_card hx, endpointPrimes_card, ZMod.coe_unitOfCoprime]
theorem primeFactors_card_le (q : ℕ) : q.primeFactors.card ≤ q := by
  have hsub : q.primeFactors ⊆ Icc 1 q := by
    intro p hp
    obtain ⟨hpP, hpq, hq⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hpP.one_le, Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpq⟩
  calc
    _ ≤ (Icc 1 q).card := card_le_card hsub
    _ = q := by simp
theorem centeredPrimeEndpoint_le_ordinary {x : ℝ} {q r : ℕ} (hq : 0 < q) :
    |centeredPrimeEndpoint x q r| ≤ |ordinaryDefect (endpointPrimes x) q r| + q := by
  have h := short_prime_two_corrections (endpointPrimes x)
    (fun p hp => endpointPrimes_prime hp) hq (by decide : (1 : ℕ) ≠ 0) r
  have h' : |centeredPrimeEndpoint x q r| ≤ |ordinaryDefect (endpointPrimes x) q r| +
      (q.primeFactors.card : ℝ) / q.totient := by
    simpa [centeredPrimeEndpoint] using h
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcorrection : (q.primeFactors.card : ℝ) / q.totient ≤ q := by
    calc
      _ ≤ (q.primeFactors.card : ℝ) := div_le_self (Nat.cast_nonneg _) hφ
      _ ≤ (q : ℝ) := by exact_mod_cast primeFactors_card_le q
  exact h'.trans (add_le_add le_rfl hcorrection)
theorem centeredPrimeEndpoint_trivial {x : ℝ} (hx : 0 ≤ x) {q r : ℕ}
    (hq : 0 < q) :
    |centeredPrimeEndpoint x q r| ≤ x / q + 1 + 2*x / Real.sqrt q := by
  classical
  let s := endpointPrimes x
  have hAP : (((s.filter (fun p => p % q = r % q)).card : ℕ) : ℝ) ≤ x / q + 1 := by
    dsimp only [s]
    rw [endpointPrimes_residue_card hx]
    exact primeCountingZMod_le hx hq _
  have htotal : ((s.filter (fun p => p.Coprime q)).card : ℝ) ≤ x := by
    calc
      _ ≤ (s.card : ℝ) := by exact_mod_cast card_filter_le s (fun p : ℕ => p.Coprime q)
      _ = BombieriVinogradov.primeCounting x := endpointPrimes_card x
      _ ≤ x := primeCounting_le hx
  have hsum : centeredPrimeEndpoint x q r =
      ((s.filter (fun p => p % q = r % q)).card : ℝ) -
        ((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient := by
    simp only [centeredPrimeEndpoint, classDefect, s, sum_sub_distrib,
      ← sum_div, sum_boole]
  rw [hsum]
  calc
    _ ≤ |((s.filter (fun p => p % q = r % q)).card : ℝ)| +
      |((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient| := abs_sub _ _
    _ = ((s.filter (fun p => p % q = r % q)).card : ℝ) +
      ((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ (x / q + 1) + x / (q.totient : ℝ) :=
      add_le_add hAP (div_le_div_of_nonneg_right htotal (Nat.cast_nonneg _))
    _ ≤ (x / q + 1) + 2*x / Real.sqrt q := by
      apply add_le_add le_rfl
      have hφ := mul_le_mul_of_nonneg_left (reciprocal_totient_le_two_div_sqrt hq) hx
      convert hφ using 1 <;> ring
theorem centeredPrimeInterval_eq_sub {u v : ℝ} (huv : u ≤ v) (q r : ℕ) :
    (∑ p ∈ shortPrimeInterval u v, classDefect q r p) =
      centeredPrimeEndpoint v q r - centeredPrimeEndpoint u q r := by
  exact sum_sdiff_eq_sub (endpointPrimes_mono huv)
theorem primeFactors_card_le_divisors_card {d : ℕ} (hd : d ≠ 0) :
    d.primeFactors.card ≤ d.divisors.card := by
  apply card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1, hd⟩
theorem divisors_card_pos {d : ℕ} (hd : d ≠ 0) : 0 < d.divisors.card := by
  apply card_pos.mpr
  exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hd⟩⟩
end TwinH2.PrimeConditions
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
def primitiveCharacters (q : Nat) : Finset (DirichletCharacter Complex q) := by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive
def intervalCharacterSum (a : Int -> Complex) (M : Int) (N q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Ioc M (M + (N : Int)), a n * chi (n : ZMod q)
def unitCharacterSum {q : Nat} (a : (ZMod q)ˣ -> Complex)
    (chi : DirichletCharacter Complex q) : Complex := by
  letI : Fintype (ZMod q)ˣ := Fintype.ofFinite _
  exact ∑ x, a x * chi (x : ZMod q)
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem star_stdAddChar_apply {q : Nat} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hq : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply hq (φ := ZMod.stdAddChar) x)
theorem stdAddCharOrthogonality {q : Nat} [NeZero q] (x y : ZMod q) :
    (∑ a : ZMod q,
        star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) =
      if x = y then (q : Complex) else 0 := by
  have rearrange (a : ZMod q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [star_stdAddChar_apply, ← AddChar.map_add_eq_mul, rearrange]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := ZMod q) (R' := Complex) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
def additiveTransform {q : Nat} [NeZero q] (f : ZMod q -> Complex)
    (a : ZMod q) : Complex :=
  ∑ x, f x * ZMod.stdAddChar (x * a)
theorem additiveParseval {q : Nat} [NeZero q] (f : ZMod q -> Complex) :
    (∑ a : ZMod q, star (additiveTransform f a) * additiveTransform f a) =
      (q : Complex) * ∑ x, star (f x) * f x := by
  classical
  unfold additiveTransform
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  have rearrange (a x y : ZMod q) :
      star (ZMod.stdAddChar (x * a)) * star (f x) *
          (f y * ZMod.stdAddChar (y * a)) =
        (star (f x) * f y) *
          (star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [stdAddCharOrthogonality]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
noncomputable local instance unitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
theorem primitiveSum_le_all (q : Nat) (f : DirichletCharacter Complex q -> Real)
    (hf : ∀ chi, 0 <= f chi) :
    ∑ chi ∈ primitiveCharacters q, f chi <= ∑ chi, f chi := by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s := primitiveCharacters q) hf
theorem star_character_apply_unit {q : Nat} (chi : DirichletCharacter Complex q)
    (x : (ZMod q)ˣ) :
    star (chi (x : ZMod q)) = chi ((x : ZMod q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
theorem characterOrthogonalityOnUnits {q : Nat} [NeZero q]
    (x y : (ZMod q)ˣ) :
    (∑ chi : DirichletCharacter Complex q,
        star (chi (x : ZMod q)) * chi (y : ZMod q)) =
      if x = y then (q.totient : Complex) else 0 := by
  simp_rw [star_character_apply_unit]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex)
      x.isUnit (y : ZMod q))
theorem characterParseval {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    (∑ chi : DirichletCharacter Complex q,
        star (unitCharacterSum a chi) * unitCharacterSum a chi) =
      (q.totient : Complex) * ∑ x, star (a x) * a x := by
  classical
  unfold unitCharacterSum
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, y]
    rw [Finset.sum_comm]
  have rearrange (chi : DirichletCharacter Complex q) (x y : (ZMod q)ˣ) :
      star (chi (x : ZMod q)) * star (a x) *
          (a y * chi (y : ZMod q)) =
        (star (a x) * a y) *
          (star (chi (x : ZMod q)) * chi (y : ZMod q)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [characterOrthogonalityOnUnits]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
theorem characterParseval_normSq {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    (∑ chi : DirichletCharacter Complex q, ‖unitCharacterSum a chi‖ ^ 2) =
      (q.totient : Real) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self, RCLike.star_def] using
    (characterParseval a)
theorem primitiveCharacterParseval_le {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum a chi‖ ^ 2 <=
      (q.totient : Real) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ <= ∑ chi : DirichletCharacter Complex q,
        ‖unitCharacterSum a chi‖ ^ 2 :=
      primitiveSum_le_all q _ (fun chi => sq_nonneg ‖unitCharacterSum a chi‖)
    _ = _ := characterParseval_normSq a
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem dirichletCharacterEnergy {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) :
    (∑ x : ZMod q, star (chi x) * chi x) = (q.totient : Complex) := by
  calc
    _ = ∑ x : ZMod q, (star chi * chi) x := by
      simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : ZMod q, (1 : DirichletCharacter Complex q) x := by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      exact ZMod.card_units_eq_totient q
theorem gaussSumShiftParseval {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) :
    (∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q : Complex) * (q.totient : Complex) := by
  calc
    _ = ∑ a : ZMod q,
        star (additiveTransform (fun x => chi x) a) *
          additiveTransform (fun x => chi x) a := by
      simp only [additiveTransform, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : Complex) * ∑ x : ZMod q, star (chi x) * chi x :=
      additiveParseval (fun x => chi x)
    _ = _ := by rw [dirichletCharacterEnergy]
theorem gaussSumShiftEnergy_of_isPrimitive {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    (∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q.totient : Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchi]
  simp_rw [star_mul]
  have rearrange (a : ZMod q) :
      star (gaussSum chi ZMod.stdAddChar) * star (chi⁻¹ a) *
          (chi⁻¹ a * gaussSum chi ZMod.stdAddChar) =
        (star (chi⁻¹ a) * chi⁻¹ a) *
          (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) := by
    ring
  simp_rw [rearrange]
  rw [← Finset.sum_mul]
  rw [dirichletCharacterEnergy (chi := chi⁻¹)]
theorem gaussSum_star_mul_self_of_isPrimitive {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar =
      (q : Complex) := by
  have htotient : (q.totient : Complex) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply mul_left_cancel₀ htotient
  calc
    (q.totient : Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) =
      ∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a) :=
      (gaussSumShiftEnergy_of_isPrimitive hchi).symm
    _ = (q : Complex) * (q.totient : Complex) := gaussSumShiftParseval chi
    _ = (q.totient : Complex) * (q : Complex) := by ring
theorem normSq_gaussSum_stdAddChar {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    Complex.normSq (gaussSum chi ZMod.stdAddChar) = (q : Real) := by
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simpa only [RCLike.star_def] using gaussSum_star_mul_self_of_isPrimitive hchi
theorem norm_gaussSum_stdAddChar_sq {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    ‖gaussSum chi ZMod.stdAddChar‖ ^ 2 = (q : Real) := by
  rw [← Complex.normSq_eq_norm_sq]
  exact normSq_gaussSum_stdAddChar hchi
end BombieriVinogradov.LargeSieve
end
end
section
namespace BombieriVinogradov.LargeSieve
def unitFraction {q : Nat} (a : (ZMod q)ˣ) : Rat :=
  (a.val.val : Rat) / (q : Rat)
theorem unitFraction_coprime {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    Nat.Coprime a.val.val q := by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit
theorem unitFraction_den {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    (unitFraction a).den = q := by
  have hqInt : (0 : Int) < q := by exact_mod_cast NeZero.pos q
  have hcInt : Nat.Coprime (a.val.val : Int).natAbs (q : Int).natAbs := by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  have hden : ((unitFraction a).den : Int) = (q : Int) := by
    simpa [unitFraction] using Rat.den_div_eq_of_coprime hqInt hcInt
  exact Int.ofNat_inj.mp hden
theorem unitFraction_num {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    (unitFraction a).num = (a.val.val : Int) := by
  have hqInt : (0 : Int) < q := by exact_mod_cast NeZero.pos q
  have hcInt : Nat.Coprime (a.val.val : Int).natAbs (q : Int).natAbs := by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  simpa [unitFraction] using Rat.num_div_eq_of_coprime hqInt hcInt
abbrev FareyIndex (Q : Nat) :=
  Sigma fun q : {q : Nat // q ∈ Finset.Icc 1 Q} => (ZMod q.1)ˣ
def fareyValue {Q : Nat} (i : FareyIndex Q) : Rat :=
  unitFraction i.2
theorem fareyValue_den {Q : Nat} (i : FareyIndex Q) :
    (fareyValue i).den = i.1.1 := by
  let _ : NeZero i.1.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.1.2).1⟩
  exact unitFraction_den i.2
theorem fareyValue_injective (Q : Nat) :
    Function.Injective (fareyValue (Q := Q)) := by
  intro x y hxy
  have hxpos : 0 < x.1.1 := (Finset.mem_Icc.mp x.1.2).1
  have hypos : 0 < y.1.1 := (Finset.mem_Icc.mp y.1.2).1
  let _ : NeZero x.1.1 := ⟨hxpos.ne'⟩
  let _ : NeZero y.1.1 := ⟨hypos.ne'⟩
  have hq : x.1.1 = y.1.1 := by
    calc
      x.1.1 = (fareyValue x).den := (fareyValue_den x).symm
      _ = (fareyValue y).den := congrArg Rat.den hxy
      _ = y.1.1 := fareyValue_den y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at hq
          have hqr : q = r := Subtype.ext hq
          subst r
          have hnum : (a.val.val : Int) = (b.val.val : Int) := by
            calc
              (a.val.val : Int) = (unitFraction a).num := (unitFraction_num a).symm
              _ = (unitFraction b).num := congrArg Rat.num hxy
              _ = (b.val.val : Int) := unitFraction_num b
          have habNat : a.val.val = b.val.val := Int.ofNat_inj.mp hnum
          have habZMod : a.val = b.val := ZMod.val_injective q.1 habNat
          have hab : a = b := Units.ext habZMod
          subst b
          rfl
end BombieriVinogradov.LargeSieve
end
section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
def additivePhase (x : Real) : Complex :=
  circleMap 0 1 (2 * Real.pi * x)
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
def fareyIndices (Q : Nat) : Finset (FareyIndex Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    letI : Fintype (ZMod q.1)ˣ := Fintype.ofFinite _
    exact Finset.univ
end BombieriVinogradov.LargeSieve
end
end
section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
noncomputable local instance characterReductionUnitFintype
    (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
theorem additivePhase_int_unitFraction {q : Nat} [NeZero q]
    (n : Int) (u : (ZMod q)ˣ) :
    additivePhase ((n : Real) * (unitFraction u : Real)) =
      ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) := by
  rw [show (n : ZMod q) * (u : ZMod q) =
    (n * u.val.val : Int) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [additivePhase, circleMap_zero]
  unfold unitFraction
  push_cast
  field_simp [NeZero.ne q]
theorem sum_units_eq_sum_residues {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) (f : ZMod q -> Complex) :
    ∑ u : (ZMod q)ˣ, chi (u : ZMod q) * f u =
      ∑ x : ZMod q, chi x * f x := by
  classical
  let s : Finset (ZMod q) := Finset.univ.filter IsUnit
  have hunits : (∑ u : (ZMod q)ˣ, chi (u : ZMod q) * f u) =
      ∑ x ∈ s, chi x * f x := by
    apply Finset.sum_bij (s := (Finset.univ : Finset (ZMod q)ˣ))
      (t := s) (fun u hu => (u : ZMod q))
    · intro u hu
      simp [s, u.isUnit]
    · intro u hu v hv huv
      exact Units.ext huv
    · intro x hx
      have hxunit : IsUnit x := by simpa [s] using hx
      exact ⟨hxunit.unit, Finset.mem_univ _, hxunit.unit_spec⟩
    · intro u hu
      rfl
  rw [hunits]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hxuniv hxnot
  have hxnonunit : ¬IsUnit x := by simpa [s] using hxnot
  rw [MulChar.map_nonunit chi hxnonunit, zero_mul]
def intervalAdditiveResidueSum (a : Int -> Complex) (M : Int) (N q : Nat)
    [NeZero q] (u : (ZMod q)ˣ) : Complex :=
  ∑ n ∈ Ioc M (M + (N : Int)),
    a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))
theorem gauss_mul_intervalCharacterSum {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi)
    (a : Int -> Complex) (M : Int) (N : Nat) :
    gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi =
      unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹ := by
  classical
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  have hshift (n : Int) :
      ∑ u : (ZMod q)ˣ,
          chi⁻¹ (u : ZMod q) *
            ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) =
        chi (n : ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar := by
    calc
      _ = ∑ x : ZMod q,
          chi⁻¹ x * ZMod.stdAddChar ((n : ZMod q) * x) :=
        sum_units_eq_sum_residues chi⁻¹ _
      _ = gaussSum chi⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchiInv (n : ZMod q))
  unfold intervalCharacterSum unitCharacterSum intervalAdditiveResidueSum
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    gaussSum chi⁻¹ ZMod.stdAddChar * (a n * chi (n : ZMod q)) =
        a n * (chi (n : ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar) := by ring
    _ = a n * ∑ u : (ZMod q)ˣ,
        chi⁻¹ (u : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) := by
      rw [hshift n]
    _ = ∑ u : (ZMod q)ˣ,
        a n * (chi⁻¹ (u : ZMod q) *
          ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))) := by
      rw [Finset.mul_sum]
    _ = ∑ u : (ZMod q)ˣ,
        a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) *
          chi⁻¹ (u : ZMod q) := by
      apply Finset.sum_congr rfl
      intro u hu
      ring
theorem q_mul_norm_intervalCharacterSum_sq {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi)
    (a : Int -> Complex) (M : Int) (N : Nat) :
    (q : Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
      ‖unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹‖ ^ 2 := by
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  calc
    (q : Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
        ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ ^ 2 *
          ‖intervalCharacterSum a M N q chi‖ ^ 2 := by
      rw [norm_gaussSum_stdAddChar_sq hchiInv]
    _ = ‖gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi‖ ^ 2 := by
      rw [norm_mul]
      ring
    _ = _ := by
      rw [gauss_mul_intervalCharacterSum hchi a M N]
theorem sum_primitive_inv (q : Nat) (f : DirichletCharacter Complex q -> Real) :
    ∑ chi ∈ primitiveCharacters q, f chi⁻¹ =
      ∑ chi ∈ primitiveCharacters q, f chi := by
  classical
  apply Finset.sum_bij (s := primitiveCharacters q) (t := primitiveCharacters q)
    (fun chi hchi => chi⁻¹)
  · intro chi hchi
    have hprimitive : DirichletCharacter.IsPrimitive chi := by
      simpa [primitiveCharacters] using hchi
    have hinv : DirichletCharacter.IsPrimitive chi⁻¹ := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hprimitive
    simpa [primitiveCharacters] using hinv
  · intro chi hchi psi hpsi heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro psi hpsi
    refine ⟨psi⁻¹, ?_, ?_⟩
    · have hprimitive : DirichletCharacter.IsPrimitive psi := by
        simpa [primitiveCharacters] using hpsi
      have hinv : DirichletCharacter.IsPrimitive psi⁻¹ := by
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
        exact hprimitive
      simpa [primitiveCharacters] using hinv
    · simp
  · intro chi hchi
    rfl
theorem weightedPrimitiveCharacterSum_le_additive {q : Nat} [NeZero q]
    (a : Int -> Complex) (M : Int) (N : Nat) :
    ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖intervalCharacterSum a M N q chi‖ ^ 2 <=
      ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
  classical
  let b : (ZMod q)ˣ -> Complex := intervalAdditiveResidueSum a M N q
  let S : Real := ∑ chi ∈ primitiveCharacters q,
    ‖intervalCharacterSum a M N q chi‖ ^ 2
  let E : Real := ∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2
  have hscaled : (q : Real) * S =
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hprimitive : DirichletCharacter.IsPrimitive chi := by
      simpa [primitiveCharacters] using hchi
    exact q_mul_norm_intervalCharacterSum_sq hprimitive a M N
  have hinv :
      (∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2) =
        ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 := by
    exact sum_primitive_inv q (fun chi => ‖unitCharacterSum b chi‖ ^ 2)
  have hparseval :
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 <=
        (q.totient : Real) * E := by
    simpa [E] using primitiveCharacterParseval_le b
  have hcore : (q : Real) * S <= (q.totient : Real) * E := by
    rw [hscaled, hinv]
    exact hparseval
  have hphi : 0 < (q.totient : Real) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  change ((q : Real) / (q.totient : Real)) * S <= E
  calc
    ((q : Real) / (q.totient : Real)) * S =
        ((q : Real) * S) / (q.totient : Real) := by ring
    _ <= ((q.totient : Real) * E) / (q.totient : Real) := by
      exact (div_le_div_iff_of_pos_right hphi).2 hcore
    _ = E := by field_simp
theorem sum_fareyIndices_eq_sum_attach {Q : Nat} (f : FareyIndex Q -> Real) :
    ∑ i ∈ fareyIndices Q, f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u : (ZMod q.1)ˣ, f ⟨q, u⟩ := by
  unfold fareyIndices
  rw [Finset.sum_sigma]
def modulusAdditiveEnergy (a : Int -> Complex) (M : Int) (N q : Nat) : Real :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2
theorem modulusAdditiveEnergy_eq {q : Nat} [NeZero q]
    (a : Int -> Complex) (M : Int) (N : Nat) :
    modulusAdditiveEnergy a M N q =
      ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
  simp [modulusAdditiveEnergy, NeZero.ne q]
end BombieriVinogradov.LargeSieve
end
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
section
open Finset
namespace BombieriVinogradov
theorem sum_character_range_modulus_eq_zero {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    ∑ n ∈ range N, chi n = 0 := by
  calc
    ∑ n ∈ range N, chi n = ∑ a : ZMod N, chi a := by
      refine Finset.sum_bij (s := range N) (t := univ)
        (f := fun n : ℕ => chi n) (g := fun a : ZMod N => chi a)
        (fun n _hn => (n : ZMod N)) ?_ ?_ ?_ ?_
      · intro n hn
        simp
      · intro a ha b hb hab
        have hval := congrArg ZMod.val hab
        simpa [ZMod.val_natCast_of_lt (mem_range.mp ha),
          ZMod.val_natCast_of_lt (mem_range.mp hb)] using hval
      · intro a ha
        exact ⟨a.val, mem_range.mpr a.val_lt, a.natCast_zmod_val⟩
      · intro n hn
        rfl
    _ = 0 := chi.sum_eq_zero_of_ne_one hchi
end BombieriVinogradov
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem primitiveCharacter_ne_one_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp
end BombieriVinogradov.DirichletCharacter
end
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem card_nonprincipal_add_one_eq_totient {N : Nat} [NeZero N] :
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient := by
  have hCard := Finset.card_erase_add_one
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [Finset.card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard
end BombieriVinogradov.DirichletCharacter
end
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem card_primitive_nonprincipal_le_totient {N : Nat} [NeZero N] :
    ((LargeSieve.primitiveCharacters N).erase 1).card <= N.totient := by
  calc
    ((LargeSieve.primitiveCharacters N).erase 1).card <=
        (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card :=
      Finset.card_le_card (Finset.erase_subset_erase 1
        (Finset.subset_univ (LargeSieve.primitiveCharacters N)))
    _ <= (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 :=
      Nat.le_succ _
    _ = N.totient := card_nonprincipal_add_one_eq_totient
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem primitive_sigma_eq_of_lift_eq {d e N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (he : Dvd.dvd e N)
    (chi : _root_.DirichletCharacter Complex d) (psi : _root_.DirichletCharacter Complex e)
    (hchi : chi.IsPrimitive) (hpsi : psi.IsPrimitive)
    (h : _root_.DirichletCharacter.changeLevel hd chi =
      _root_.DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) =
      Sigma.mk e psi := by
  have hConductor := congrArg
    (fun eta : _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl
theorem primitiveCharacter_sigma_changeLevel_eq {d N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (chi : _root_.DirichletCharacter Complex d)
    (hchi : chi.IsPrimitive) :
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter :
        Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) = Sigma.mk d chi := by
  exact primitive_sigma_eq_of_lift_eq
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter
end BombieriVinogradov.DirichletCharacter
end
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem sum_nonprincipal_eq_sum_primitive_conductors {N : Nat} [NeZero N]
    (F : (q : Nat) -> _root_.DirichletCharacter Complex q -> Real) :
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter) =
    Finset.sum N.divisors (fun q =>
      Finset.sum ((LargeSieve.primitiveCharacters q).erase 1) (F q)) := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    apply Finset.mem_erase.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (Finset.mem_univ _)
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (Finset.mem_sigma.mpr (And.intro
        (Nat.mem_divisors.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (Finset.mem_erase.mpr (And.intro
          (primitiveCharacter_ne_one_of_ne_one chi (Finset.mem_erase.mp hchi).1)
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (primitiveCharacter_sigma_changeLevel_eq
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2)).symm
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem principal_natCast_eq_indicator (N n : Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n : ZMod N) =
      if Nat.Coprime n N then 1 else 0 := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
end BombieriVinogradov.DirichletCharacter
end
section
open Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
class EndpointEvidence : Prop where
  bound : ∀ {A : ℝ}, 1 ≤ A →
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ x ^ (1/3 : ℝ) →
    ∀ a : (ZMod q)ˣ, BombieriVinogradov.primeDiscrepancy x q a ≤ C*x/(Real.log x)^A
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem prime_residue_endpoint {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ x ^ (1/3 : ℝ) →
      ∀ a : (ZMod q)ˣ, BombieriVinogradov.primeDiscrepancy x q a ≤ C*x/(Real.log x)^A := h2EndpointInstance.bound hA
end
end TwinH2.PrimeConditions
end
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem five_sixths_le_log_quotient {x A : ℝ} (hx : 1 < x)
    (hlog : (Real.log x)^A ≤ x^(1/6 : ℝ)) :
    x^(5/6 : ℝ) ≤ x / (Real.log x)^A := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < (Real.log x)^A := Real.rpow_pos_of_pos (Real.log_pos hx) _
  apply (le_div_iff₀ hl).2
  calc
    x^(5/6 : ℝ) * (Real.log x)^A ≤ x^(5/6 : ℝ) * x^(1/6 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem centered_prime_endpoint_all_moduli {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 0 < q →
      ∀ r : ℕ, r.Coprime q →
      |centeredPrimeEndpoint x q r| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C, hC, hsmall⟩ := prime_residue_endpoint hA
  refine ⟨C+4, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),
    log_rpow_le_rpow_eventually A (by norm_num : (0:ℝ)<1/6)] with x hx hlog
  intro q hq r hr
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : 0 < (Real.log x)^A := Real.rpow_pos_of_pos (Real.log_pos hx1) _
  have hpower := five_sixths_le_log_quotient hx1 hlog
  by_cases hqsmall : (q:ℝ) ≤ x^(1/3 : ℝ)
  · have hs := hsmall x hx q hq hqsmall (ZMod.unitOfCoprime r hr)
    rw [← ordinaryDefect_endpoint hx0.le hr] at hs
    have hqbound : (q:ℝ) ≤ x / (Real.log x)^A :=
      hqsmall.trans ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans hpower)
    calc
      _ ≤ |ordinaryDefect (endpointPrimes x) q r| + q :=
        centeredPrimeEndpoint_le_ordinary hq
      _ ≤ C*x/(Real.log x)^A + x/(Real.log x)^A := add_le_add hs hqbound
      _ = (C+1)*x/(Real.log x)^A := by ring
      _ ≤ (C+4)*x/(Real.log x)^A :=
        div_le_div_of_nonneg_right (by nlinarith) hl.le
  · have hlarge : x^(1/3 : ℝ) ≤ (q:ℝ) := le_of_lt (lt_of_not_ge hqsmall)
    calc
      _ ≤ x/q + 1 + 2*x/Real.sqrt q := centeredPrimeEndpoint_trivial hx0.le hq
      _ ≤ 4*x^(5/6 : ℝ) := large_modulus_scalar hx1.le hq hlarge
      _ ≤ 4*(x/(Real.log x)^A) := mul_le_mul_of_nonneg_left hpower (by norm_num)
      _ ≤ (C+4)*(x/(Real.log x)^A) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (C+4)*x/(Real.log x)^A := by ring
end
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem centered_prime_interval_all_moduli {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q : ℕ, 0 < q → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ shortPrimeInterval u v, classDefect q r p| ≤ C*T/(Real.log T)^A := by
  obtain ⟨C, hC, he⟩ := centered_prime_endpoint_all_moduli hA
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 he
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max T₀ 3)] with T hT
  have hT0 : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hpT : 0 < (Real.log T)^A := Real.rpow_pos_of_pos hlogT _
  have hscale (x : ℝ) (hx : T ≤ x) (hx2 : x ≤ 2*T) :
      C*x/(Real.log x)^A ≤ 2*C*T/(Real.log T)^A := by
    have hx0 : 0 ≤ x := hTpos.le.trans hx
    have hlogx : Real.log T ≤ Real.log x := Real.log_le_log hTpos hx
    have hpow : (Real.log T)^A ≤ (Real.log x)^A :=
      Real.rpow_le_rpow hlogT.le hlogx (by linarith)
    calc
      _ ≤ C*x/(Real.log T)^A :=
        div_le_div_of_nonneg_left (by positivity) hpT hpow
      _ ≤ C*(2*T)/(Real.log T)^A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hC.le) hpT.le
      _ = _ := by ring
  intro u v hTu huv hvT q hq r hr
  have hu := (hT₀ u (hT0.trans hTu) q hq r hr).trans (hscale u hTu (huv.trans hvT))
  have hv := (hT₀ v (hT0.trans (hTu.trans huv)) q hq r hr).trans
    (hscale v (hTu.trans huv) hvT)
  rw [centeredPrimeInterval_eq_sub huv]
  calc
    _ ≤ |centeredPrimeEndpoint v q r| + |centeredPrimeEndpoint u q r| := abs_sub _ _
    _ ≤ 2*C*T/(Real.log T)^A + 2*C*T/(Real.log T)^A := add_le_add hv hu
    _ = _ := by ring
end
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem prime_interval_siegelWalfisz {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C, hC, hinterval⟩ := centered_prime_interval_all_moduli hA
  refine ⟨C+1, by linarith, ?_⟩
  filter_upwards [hinterval, eventually_ge_atTop (3:ℝ),
    log_rpow_le_rpow_eventually A (by norm_num : (0:ℝ)<1)] with T hT hT3 hlog
  intro u v hTu huv hvT q d hq hd r hr
  have hlogT : 0 < (Real.log T)^A :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hbase : 1 ≤ T/(Real.log T)^A := by
    apply (le_div_iff₀ hlogT).2
    simpa only [one_mul, Real.rpow_one] using hlog
  have hτ : (1:ℝ) ≤ d.divisors.card := by exact_mod_cast divisors_card_pos hd.ne'
  have hω : (d.primeFactors.card : ℝ) ≤ d.divisors.card := by
    exact_mod_cast primeFactors_card_le_divisors_card hd.ne'
  have he := siegelWalfisz_auxiliary (shortPrimeInterval u v)
    (fun p hp => endpointPrimes_prime (Finset.mem_sdiff.mp hp).1) hq hd.ne' r
  have hc := hT u v hTu huv hvT q hq r hr
  calc
    _ ≤ |∑ p ∈ shortPrimeInterval u v, classDefect q r p| + d.primeFactors.card := he
    _ ≤ C*T/(Real.log T)^A + (d.divisors.card : ℝ) := add_le_add hc hω
    _ ≤ C*(T/(Real.log T)^A)*(d.divisors.card : ℝ) +
        (T/(Real.log T)^A)*(d.divisors.card : ℝ) := by
      apply add_le_add
      · have hmul := mul_le_mul_of_nonneg_left hτ
          (mul_nonneg hC.le (by linarith : 0 ≤ T/(Real.log T)^A))
        simpa only [mul_one, mul_div_assoc] using hmul
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hbase
          (Nat.cast_nonneg d.divisors.card)
    _ = (C+1)*T*(d.divisors.card : ℝ)/(Real.log T)^A := by ring
end
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem prime_interval_siegelWalfisz_any_power (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C,hC,h⟩ := prime_interval_siegelWalfisz (A := max 1 A) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (3:ℝ)] with T hT hlog hT3
  intro u v hTu huv hvT q d hq hd r hr
  have hp : (Real.log T)^A ≤ (Real.log T)^(max 1 A) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
  exact (hT u v hTu huv hvT q d hq hd r hr).trans
    (div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (by linarith : 0 < Real.log T) A) hp)
end
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem prime_interval_siegelWalfisz_complex (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          (classDefect q r p : ℂ)‖ ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C,hC,h⟩ := prime_interval_siegelWalfisz_any_power A
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT
  intro u v hTu huv hvT q d hq hd r hr
  simpa only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] using
    hT u v hTu huv hvT q d hq hd r hr
end
end TwinH2.PrimeConditions
end
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem character_residue_expansion (s : Finset ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ p ∈ s, χ (p : ZMod q)) =
      ∑ r ∈ range q, χ (r : ZMod q) *
        ∑ p ∈ s, (classDefect q r p : ℂ) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  have hz : (∑ r ∈ range q, χ (r : ZMod q)) = 0 :=
    BombieriVinogradov.sum_character_range_modulus_eq_zero χ hχ
  have he (p : ℕ) :
      (∑ r ∈ range q, χ (r : ZMod q) *
        (classDefect q r p : ℂ)) = χ (p : ZMod q) := by
    have hi :
        (∑ r ∈ range q, χ (r : ZMod q) *
          (if p % q = r % q then (1 : ℂ) else 0)) = χ (p : ZMod q) := by
      calc
        _ = ∑ r ∈ range q, if r = p % q then χ (r : ZMod q) else 0 := by
          apply sum_congr rfl
          intro r hr
          have hrmod : r % q = r := Nat.mod_eq_of_lt (mem_range.mp hr)
          rw [hrmod]
          by_cases hp : r = p % q
          · simp [hp]
          · simp [hp, Ne.symm hp]
        _ = χ ((p % q : ℕ) : ZMod q) := by
          simp [Nat.mod_lt _ hq]
        _ = χ (p : ZMod q) := by simp
    simp only [classDefect, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, apply_ite, Complex.ofReal_one,
      Complex.ofReal_zero]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, hi, ← sum_mul, hz, zero_mul, sub_zero]
  calc
    _ = ∑ p ∈ s, ∑ r ∈ range q,
        χ (r : ZMod q) * (classDefect q r p : ℂ) := by
      apply sum_congr rfl
      intro p _
      exact (he p).symm
    _ = ∑ r ∈ range q, ∑ p ∈ s,
        χ (r : ZMod q) * (classDefect q r p : ℂ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [mul_sum]
theorem character_norm_le_residue_bound (s : Finset ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {K : ℝ} (hK : 0 ≤ K)
    (hres : ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ s, (classDefect q r p : ℂ)‖ ≤ K) :
    ‖∑ p ∈ s, χ (p : ZMod q)‖ ≤ (q : ℝ)*K := by
  classical
  rw [character_residue_expansion s hq χ hχ]
  calc
    _ ≤ ∑ r ∈ range q, ‖χ (r : ZMod q) *
        ∑ p ∈ s, (classDefect q r p : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range q, K := by
      apply sum_le_sum
      intro r _
      by_cases hr : r.Coprime q
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hres r hr)
      · have hzero : χ (r : ZMod q) = 0 :=
          χ.map_nonunit (fun hu => hr ((ZMod.isUnit_iff_coprime r q).mp hu))
        simpa only [hzero, zero_mul, norm_zero] using hK
    _ = _ := by simp
end TwinH2.PrimeConditions
end
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
def OrderOneAt (Q : ℝ) (weight : ArithmeticFunction ℂ) : Prop :=
  (∀ n : ℕ, Q < n → weight n = 0) ∧ (∀ n : ℕ, ‖weight n‖ ≤ 1)
noncomputable def boxPrimes (u : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*u⌋₊).filter (fun p => u < (p:ℝ) ∧ p.Prime)
noncomputable def boxModuli (Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter (fun d => d.Coprime 2)
end TwinH2
end
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem boxPrimes_eq_shortPrimeInterval {T : ℝ} (hT : 0 ≤ T) :
    TwinH2.boxPrimes T = shortPrimeInterval T (2*T) := by
  classical
  ext p
  rw [mem_shortPrimeInterval hT (by linarith)]
  simp only [TwinH2.boxPrimes, mem_filter, mem_Icc, Nat.le_floor_iff (by positivity : 0 ≤ 2*T)]
  constructor
  · rintro ⟨⟨_,hp2⟩,hp1,hp⟩
    exact ⟨hp,hp1,hp2⟩
  · rintro ⟨hp,hp1,hp2⟩
    exact ⟨⟨hp.one_le,hp2⟩,hp1,hp⟩
end TwinH2.PrimeConditions
end
section
open Finset Filter Real
open scoped BigOperators
namespace TwinH2.Dispersion
noncomputable section
def factorRange (R : ℝ) : Finset ℕ := Icc 1 ⌊R⌋₊
def h2BoxAngles (a b c : ℝ) : Prop :=
  9/100 ≤ a ∧ a ≤ 21/100 ∧ 39/100 ≤ b ∧ 39/100 ≤ c ∧ a+b+c = 1
end
end TwinH2.Dispersion
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
def blockKernel (P D : Finset ℕ) (S : ℝ) (g : ℕ → ℂ) (q m : ℕ) : ℂ :=
  ∑ n ∈ P, ∑ r ∈ factorRange S,
    if q*r ∈ D then g r * (classDefect (q*r) 2 (m*n) : ℂ) else 0
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical ComplexConjugate
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
def blockAtom (D : Finset ℕ) (g : ℕ → ℂ) (q m : ℕ) (t : ℕ×ℕ) : ℂ :=
  if q*t.2 ∈ D then g t.2 * (classDefect (q*t.2) 2 (m*t.1) : ℂ) else 0
theorem blockKernel_eq_sum_atoms (P D : Finset ℕ) (S : ℝ)
    (g : ℕ → ℂ) (q m : ℕ) :
    blockKernel P D S g q m =
      ∑ t ∈ P.product (factorRange S), blockAtom D g q m t := by
  unfold blockKernel blockAtom
  exact (sum_product' P (factorRange S) (fun n r =>
    if q*r ∈ D then g r * (classDefect (q*r) 2 (m*n) : ℂ) else 0)).symm
theorem norm_sum_sq_cast {ι : Type*} (T : Finset ι) (F : ι → ℂ) :
    ((‖∑ t ∈ T, F t‖ ^ 2 : ℝ) : ℂ) =
      ∑ t₁ ∈ T, ∑ t₂ ∈ T, F t₁ * conj (F t₂) := by
  calc
    _ = (∑ t ∈ T, F t) * conj (∑ t ∈ T, F t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = _ := by
      rw [map_sum, sum_mul]
      simp only [mul_sum]
end TwinH2.Linnik
end
end
section
open TwinH2.PrimeConditions
namespace TwinH2.Dispersion
theorem coprime_of_product_congruent_two {q m n : ℕ}
    (hq : q.Coprime 2) (h : Nat.ModEq q (m*n) 2) :
    m.Coprime q ∧ n.Coprime q := by
  have hp : (m*n).Coprime q := by
    change Nat.gcd (m*n) q = 1
    rw [h.gcd_eq]
    exact hq.symm
  exact Nat.coprime_mul_iff_left.mp hp
theorem classDefect_eq_zero_of_not_coprime {q k : ℕ}
    (hq : q.Coprime 2) (hk : ¬ k.Coprime q) :
    classDefect q 2 k = 0 := by
  have hmod : ¬ k%q=2%q := by
    intro he
    have hm : Nat.ModEq q k 2 := he
    apply hk
    change Nat.gcd k q = 1
    rw [hm.gcd_eq]
    exact hq.symm
  simp only [classDefect,if_neg hmod,if_neg hk,zero_div,sub_self]
end TwinH2.Dispersion
end
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb
theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))
def crtCompatible (d1 d2 n1 n2 : ℕ) : Prop :=
  n1.Coprime d1 ∧ n2.Coprime d2 ∧ Nat.ModEq (d1.gcd d2) n1 n2
def productCRTResidue (d1 d2 n1 n2 : ℕ) : ℤ :=
  if h : crtCompatible d1 d2 n1 n2 then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 (2 : ℤ))
  else 0
theorem productCRTResidue_spec {d1 d2 n1 n2 : ℕ}
    (hc : crtCompatible d1 d2 n1 n2) :
    ∀ m : ℤ, (Int.ModEq d1 (m*n1) 2 ∧ Int.ModEq d2 (m*n2) 2) ↔
      Int.ModEq (d1.lcm d2) m (productCRTResidue d1 d2 n1 n2) := by
  simpa only [productCRTResidue, dif_pos hc] using
    (Classical.choose_spec
      (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 (2 : ℤ))).2.2
theorem nat_product_modEq_iff (d m n : ℕ) :
    Nat.ModEq d (m*n) 2 ↔ Int.ModEq d ((m:ℤ)*n) 2 := by
  constructor
  · intro h
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr h
  · intro h
    apply Int.natCast_modEq_iff.mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
theorem product_residues_compatible {d1 d2 m n1 n2 : ℕ}
    (hd1 : d1.Coprime 2) (hd2 : d2.Coprime 2)
    (h1 : Nat.ModEq d1 (m*n1) 2) (h2 : Nat.ModEq d2 (m*n2) 2) :
    crtCompatible d1 d2 n1 n2 := by
  obtain ⟨hm1,hn1⟩ := coprime_of_product_congruent_two hd1 h1
  obtain ⟨_,hn2⟩ := coprime_of_product_congruent_two hd2 h2
  have hm := hm1.of_dvd_right (Nat.gcd_dvd_left d1 d2)
  have hg1 := h1.of_dvd (Nat.gcd_dvd_left d1 d2)
  have hg2 := h2.of_dvd (Nat.gcd_dvd_right d1 d2)
  exact ⟨hn1,hn2,Nat.ModEq.cancel_left_of_coprime hm.symm (hg1.trans hg2.symm)⟩
end TwinH2.Linnik
end
end
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow
@[simp]
theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one
theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]
theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)
theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp
theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)
private theorem multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl
theorem fouvryTau_mul_le (k l n : ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _
theorem fouvryTau_sq_le (k n : ℕ) : fouvryTau k n ^ 2 ≤ fouvryTau (k ^ 2) n := by
  simpa only [pow_two] using fouvryTau_mul_le k k n
theorem fouvryTau_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau k n ^ r ≤ fouvryTau (k ^ r) n := by
  induction r with
  | zero => simp [fouvryTau_order_one hn]
  | succ r ih =>
    calc
      _ = fouvryTau k n ^ r * fouvryTau k n := pow_succ _ _
      _ ≤ fouvryTau (k ^ r) n * fouvryTau k n := Nat.mul_le_mul_right _ ih
      _ ≤ fouvryTau (k ^ r * k) n := fouvryTau_mul_le _ _ _
      _ = _ := by rw [pow_succ]
theorem le_totient_mul_fouvryTau_two (n : ℕ) :
    n ≤ n.totient * fouvryTau 2 n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * fouvryTau 2 n := by simp [fouvryTau_two, Nat.mul_comm]
theorem fouvryTau_div_totient_le (k n : ℕ) :
    (fouvryTau k n : ℝ) / n.totient ≤ (fouvryTau (2 * k) n : ℝ) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound : (n : ℝ) ≤ (n.totient : ℝ) * fouvryTau 2 n := by
    exact_mod_cast le_totient_mul_fouvryTau_two n
  have hprod : (fouvryTau 2 n : ℝ) * fouvryTau k n ≤ fouvryTau (2 * k) n := by
    exact_mod_cast fouvryTau_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n : ℝ) * n ≤
        (fouvryTau k n : ℝ) * (n.totient * (fouvryTau 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((fouvryTau 2 n : ℝ) * fouvryTau k n) * n.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le
private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹
private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)
private theorem reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    reciprocalSum M ≤ reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)
private theorem reciprocalSum_le_log (N : ℕ) :
    reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [reciprocalSum, harmonic_eq_sum_Icc, heq]
private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (fouvryTau k n : ℝ) / n
  map_zero' := by simp
private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (fouvryTau (k + 1) n : ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2 : ℕ) : ℝ) / n =
    ((fouvryTau k d.1 : ℝ) / d.1) * ((fouvryTau 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]
private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1 : ℝ) / d.1) *
              ((fouvryTau 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)
theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)
theorem sum_fouvryTau_div_totient_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n.totient) ≤
      (1 + Real.log x) ^ (2 * k) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (2 * k) n : ℝ) / n :=
      sum_le_sum (fun n _ => fouvryTau_div_totient_le k n)
    _ ≤ _ := sum_fouvryTau_div_le_real _ hx
private theorem sum_fouvryTau_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * reciprocalSum N ^ k := by
  induction k generalizing N with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    have : ∑ n ∈ Ioc 0 N, fouvryTau 1 n = N := by
      simpa [fouvryTau] using ArithmeticFunction.sum_Ioc_zeta N
    exact_mod_cast this.le
  | succ k ih =>
    have hrec : ∑ n ∈ Ioc 0 N, fouvryTau (k + 1 + 1) n =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), fouvryTau (k + 1) n := by
      change (∑ n ∈ Ioc 0 N,
        (ArithmeticFunction.zeta ^ (k + 1 + 1)) n) = _
      rw [pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hd).1.ne', one_mul]
      rfl
    rw [show (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1 + 1) n : ℝ)) =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), (fouvryTau (k + 1) n : ℝ) by
          exact_mod_cast hrec]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, (N / d : ℕ) * reciprocalSum (N / d) ^ k :=
        sum_le_sum (fun d _ => ih (N / d))
      _ ≤ ∑ d ∈ Ioc 0 N, ((N : ℝ) / d) * reciprocalSum N ^ k := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul
        · exact Nat.cast_div_le
        · exact pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_mono (Nat.div_le_self _ _)) _
        · exact pow_nonneg (reciprocalSum_nonneg _) _
        · positivity
      _ = N * reciprocalSum N ^ (k + 1) := by
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, reciprocalSum, pow_succ]
        ring
theorem sum_fouvryTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * (1 + Real.log N) ^ k := by
  refine (sum_fouvryTau_le_harmonic k N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_le_log _) _) (by positivity)
theorem sum_fouvryTau_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ)) ≤
      x * (1 + Real.log x) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hlog : 1 + Real.log (⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega))
      (Nat.floor_le (by linarith : 0 ≤ x))
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hfloor)
    linarith
  simpa only [Nat.succ_sub_one] using
    (sum_fouvryTau_le j ⌊x⌋₊).trans
      (mul_le_mul (Nat.floor_le (by linarith)) (pow_le_pow_left₀ hnonneg hlog j)
        (pow_nonneg hnonneg j) (by linarith : 0 ≤ x))
theorem sum_fouvryTau_sq_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ 2) ≤
      x * (1 + Real.log x) ^ (k ^ 2 - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ 2) n : ℝ) := by
      apply sum_le_sum
      intro n _
      exact_mod_cast fouvryTau_sq_le k n
    _ ≤ _ := sum_fouvryTau_le_real (by nlinarith) hx
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
section
open Real Filter Finset
open scoped Topology BigOperators
namespace TwinH2
theorem boxPrimes_card_le_twice {u : ℝ} (hu : 0 ≤ u) :
    ((boxPrimes u).card : ℝ) ≤ 2*u := by
  calc
    _ ≤ ((Finset.Icc 1 ⌊2*u⌋₊).card : ℝ) := by
      exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 ⌊2*u⌋₊) _)
    _ = (⌊2*u⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ _ := Nat.floor_le (by positivity)
end TwinH2
end
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
theorem scaledDyadicCutoff_hasCompactSupport {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (scaledDyadicCutoff M) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (scaledDyadicCutoff_tsupport_subset hM)
def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
def scaledDyadicCutoffSchwartz (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))
private theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
private theorem scaledDyadicCutoffSchwartz_apply (M : ℝ) (hM : 0 < M) (x : ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x : ℂ) := rfl
theorem scaledDyadicCutoff_fourier {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (fun x ↦ (scaledDyadicCutoff M x : ℂ)) w =
      M • (𝓕 dyadicCutoffSchwartz) (M * w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : x / M * (M * w) = x * w := by
    field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x / M * (M * w))) •
        dyadicCutoffSchwartz (x / M) := by
      simp only [hphase, dyadicCutoffSchwartz_apply, scaledDyadicCutoff]
    _ = |M| • ∫ x : ℝ, Real.fourierChar (-(x * (M * w))) •
        dyadicCutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ ↦ Real.fourierChar (-(x * (M * w))) • dyadicCutoffSchwartz x) M
    _ = _ := by rw [abs_of_pos hM]
theorem schwartz_norm_le_rapidDecay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := by
  let B : ℝ := 2 ^ k *
    (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  change (1 + |x|) ^ k * ‖f x‖ ≤ B at h
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_poisson_rescaled {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) =
      ∑' h : ℤ, (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
        fourier h (b / D : UnitAddCircle) := by
  have hMD : 0 < M / D := div_pos hM hD
  have hscale (z : ℤ) :
      (b / D + (z : ℝ)) / (M / D) = (b + D * z) / M := by
    field_simp
  convert (scaledDyadicCutoffSchwartz (M / D) hMD).tsum_eq_tsum_fourier (b / D)
      using 1
  · apply tsum_congr
    intro z
    simp only [scaledDyadicCutoffSchwartz_apply, scaledDyadicCutoff, hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v : ℂ ↦ v * fourier h (b / D : UnitAddCircle))
      (scaledDyadicCutoff_fourier hMD h).symm
theorem poisson_decay_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := by
  have hA : 0 < 1 + t * (n : ℝ) := by positivity
  have hB : 0 < 1 + t * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ t / ((1 + t * n) * (1 + t * (n + 1))) := by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _ = _ := by field_simp; ring
theorem poisson_decay_sum_range_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n : ℝ) + 1))) :=
      Finset.sum_le_sum (fun n _ ↦ poisson_decay_step ht n)
    _ = 1 - 1 / (1 + t * (N : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, div_one]
        using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (1 + t * (n : ℝ))) N
    _ ≤ 1 := sub_le_self _ (by positivity)
theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2
theorem poissonNonzeroDecay_summable_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2
  have ha : Summable a := poisson_decay_summable_nat ht
  have hbound : (∑' n : ℕ, a n) ≤ 1 := poisson_decay_tsum_nat_le ht
  have hnat (n : ℕ) : poissonNonzeroDecay t ((n : ℤ) + 1) = a n := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [poissonNonzeroDecay, hn, abs_mul, abs_of_pos ht,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), a]
  have hneg (n : ℕ) : poissonNonzeroDecay t (-((n : ℤ) + 1)) = a n := by
    simpa only [poissonNonzeroDecay, neg_eq_zero, Int.cast_neg, mul_neg, abs_neg]
      using hnat n
  have hpos : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (n : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
  have hminus : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (-((n : ℤ) + 1))) := by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus, tsum_eq_zero_add']
  · simp only [Nat.cast_zero, show poissonNonzeroDecay t 0 = 0 from rfl,
      zero_add, Nat.cast_add, Nat.cast_one, hnat, hneg]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)
theorem dyadicCutoffPoissonRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) ∧
        ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 2
  refine ⟨2 * C, by positivity, fun t ht x ↦ ?_⟩
  obtain ⟨hmajor, hsum⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) :
      ‖dyadicCutoffPoissonRemainder t x h‖ ≤ C * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, hh]
    · simp only [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, if_neg hh,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one]
      calc
        _ ≤ t * (C / (1 + |t * h|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = _ := by ring
  have hnorm : Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC.le
    _ = 2 * C := by ring
theorem scaledDyadicCutoff_poisson_mainTerm {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
        (M / D) • (𝓕 dyadicCutoffSchwartz) 0 =
      ∑' h : ℤ, dyadicCutoffPoissonRemainder (M / D) (b / D) h := by
  obtain ⟨C, _, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  have hr := (hbound (M / D) (div_pos hM hD) (b / D)).1.of_norm
  let f : ℤ → ℂ := fun h ↦
    (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
      fourier h (b / D : UnitAddCircle)
  have hs : Summable (Function.update f 0 0) := by
    apply hr.congr
    intro h
    by_cases hh : h = 0 <;>
      simp [f, dyadicCutoffPoissonRemainder, hh]
  have heq := Summable.tsum_eq_add_tsum_ite' (f := f) 0 hs
  rw [scaledDyadicCutoff_poisson_rescaled hM hD]
  change (∑' h : ℤ, f h) - _ = _
  rw [heq]
  simp only [f, Int.cast_zero, mul_zero, fourier_zero, mul_one,
    add_sub_cancel_left, dyadicCutoffPoissonRemainder]
theorem scaledDyadicCutoff_poisson_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M D : ℝ, 0 < M → 0 < D → ∀ b : ℝ,
      ‖(∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
          (M / D) • (𝓕 dyadicCutoffSchwartz) 0‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  refine ⟨C, hC, fun M D hM hD b ↦ ?_⟩
  rw [scaledDyadicCutoff_poisson_mainTerm hM hD]
  exact (hbound (M / D) (div_pos hM hD) (b / D)).2
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
def coprimeMass (N : Finset ℕ) (β : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ N, if n.Coprime q then β n else 0
theorem coprime_of_product_congruent {a : ℤ} {q m n : ℕ}
    (ha : Int.gcd a q = 1) (h : Int.ModEq q ((m : ℤ) * n) a) :
    m.Coprime q ∧ n.Coprime q := by
  have hg : Int.gcd ((m : ℤ) * n) q = 1 := by
    rw [← Int.gcd_emod ((m : ℤ) * n) q, h.eq, Int.gcd_emod, ha]
  have hmn : (m * n).Coprime q := by
    simpa [Int.gcd, Int.natAbs_mul] using hg
  exact Nat.coprime_mul_iff_left.mp hmn
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
theorem sum_moebius_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  simpa only [ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply] using h
theorem coprime_indicator_eq_moebius {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (if m.Coprime q then (1 : ℝ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hg : m.gcd q ≠ 0 :=
    (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hq)).ne'
  have hd : q.divisors.filter (fun d => d ∣ m) = (m.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq, hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, hd, sum_moebius_divisors]
theorem coprime_weight_eq_moebius
    (S : Finset ℕ) (w : ℕ → ℝ) {q : ℕ} (hq : q ≠ 0) :
    (∑ m ∈ S, if m.Coprime q then w m else 0) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m then w m else 0 := by
  calc
    _ = ∑ m ∈ S,
        (∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) *
          w m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← coprime_indicator_eq_moebius hq]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> simp
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
def coprimePrefix (H q : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 H, if m.Coprime q then 1 else 0
theorem coprimePrefix_eq_divisor_sum (H : ℕ) {q : ℕ} (hq : q ≠ 0) :
    coprimePrefix H q =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (H / d : ℕ) := by
  rw [coprimePrefix, coprime_weight_eq_moebius (Ioc 0 H) (fun _ => 1) hq]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div]
theorem coprimePrefix_period (q : ℕ) :
    coprimePrefix q q = (q.totient : ℝ) := by
  have hI : Ioc 0 q = Ico 1 (1 + q) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  unfold coprimePrefix
  simp_rw [Nat.coprime_comm]
  rw [← Finset.sum_filter, hI]
  simp [Nat.filter_coprime_Ico_eq_totient]
theorem moebius_density {q : ℕ} (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
      (q.totient : ℝ) / (q : ℝ) := by
  rw [← coprimePrefix_period, coprimePrefix_eq_divisor_sum q hq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  field_simp
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))
theorem scaledDyadicCutoff_finset_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S)
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ S, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun m ↦
    if Int.ModEq q (m : ℤ) a then (scaledDyadicCutoff M m : ℂ) else 0
  let g : ℤ → ℂ := fun z ↦ (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ)
  have hnonneg (z : Function.support g) : 0 ≤ a + (q : ℤ) * z.val := by
    have hz : scaledDyadicCutoff M ((a : ℝ) + q * z.val) ≠ 0 := by
      simpa only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using z.property
    have hp := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
    have hp' : (0 : ℝ) ≤ a + (q : ℝ) * z.val := by linarith
    exact_mod_cast hp'
  let i : Function.support g → ℕ := fun z ↦ (a + (q : ℤ) * z.val).toNat
  have hcast (z : Function.support g) : (i z : ℤ) = a + (q : ℤ) * z.val :=
    Int.toNat_of_nonneg (hnonneg z)
  have hi : Function.Injective i := by
    intro z z' h
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hcast, hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel he)
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : Int.ModEq q (m : ℤ) a ∧ scaledDyadicCutoff M m ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff,
        Complex.ofReal_eq_zero, Classical.not_imp] using hm
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he : a + (q : ℤ) * z = m := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = m := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [Function.mem_support, g, heR, ne_eq, Complex.ofReal_eq_zero] using hm'.2
    refine ⟨⟨z, hg⟩, ?_⟩
    simp only [i, he, Int.toNat_natCast]
  have hfg (z : Function.support g) : f (i z) = g z := by
    have hc : Int.ModEq q (i z : ℤ) a := by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by ring⟩
    have hr : (i z : ℝ) = (a : ℝ) + (q : ℝ) * z.val := by
      exact_mod_cast hcast z
    simp only [f, hc, if_pos, hr, g]
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw : scaledDyadicCutoff M m = 0 := by
        by_contra hw
        exact hm (hS m hw)
      simp [f, hw]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hfg
theorem scaledDyadicCutoff_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a
def dyadicCutoffMass : ℝ := ((𝓕 dyadicCutoffSchwartz) 0).re
theorem scaledDyadicCutoff_finset_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q : ℕ, 0 < q → ∀ a : ℤ,
      |(∑ m ∈ S, if Int.ModEq q (m : ℤ) a then scaledDyadicCutoff M m else 0) -
          (M / q) * dyadicCutoffMass| ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_poisson_uniform_error
  refine ⟨C, hC, fun M hM S hS q hq a ↦ ?_⟩
  have h := hbound M q hM (by exact_mod_cast hq) a
  rw [← scaledDyadicCutoff_finset_progression_eq_tsum hM S hS hq a] at h
  apply (Complex.abs_re_le_norm _).trans h |>.trans_eq'
  congr 1
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, dyadicCutoffMass]
theorem scaledDyadicCutoff_finset_multiples_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ d : ℕ, 0 < d →
      |(∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS d hd ↦ ?_⟩
  simpa only [Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast]
    using hbound M hM S hS d hd 0
theorem scaledDyadicCutoff_finset_coprime_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q : ℕ, q ≠ 0 →
      |(∑ m ∈ S, if m.Coprime q then scaledDyadicCutoff M m else 0) -
          (M * dyadicCutoffMass) * (q.totient : ℝ) / q| ≤ C * q.divisors.card := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_multiples_uniform_error
  refine ⟨C, hC, fun M hM S hS q hq ↦ ?_⟩
  calc
    _ = |∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass)| := by
      rw [coprime_weight_eq_moebius S _ hq, mul_div_assoc, ← moebius_density hq,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ q.divisors, C := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa using mul_le_mul hmu (hbound M hM S hS d (Nat.pos_of_mem_divisors hd))
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by simp [mul_comm]
theorem exists_progression_for_divisor_congruence {q d n : ℕ}
    (hd : d.Coprime q) (hn : n.Coprime q) (a : ℤ) :
    ∃ b : ℤ, ∀ m : ℕ,
      (d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a) ↔ Int.ModEq (q * d : ℕ) (m : ℤ) b := by
  obtain ⟨y, hy⟩ := Int.mod_coprime (Nat.coprime_mul_iff_left.mpr ⟨hd, hn⟩)
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  let b : ℤ := d * y * a
  have hb : Int.ModEq q (b * n) a := by
    simpa only [b, Nat.cast_mul, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm]
      using hy.mul_right a
  have hb0 : Int.ModEq d b 0 := Int.modEq_zero_iff_dvd.mpr ⟨y * a, by dsimp [b]; ring⟩
  refine ⟨b, fun m ↦ ?_⟩
  have hc : Int.ModEq q ((m : ℤ) * n) a ↔ Int.ModEq q (m : ℤ) b := by
    constructor
    · intro h
      have h' := (h.trans hb.symm).mul_right v
      have hm' : Int.ModEq q ((m : ℤ) * n * v) m := by
        simpa only [mul_assoc, mul_one] using hv.mul_left (m : ℤ)
      have hb' : Int.ModEq q (b * n * v) b := by
        simpa only [mul_assoc, mul_one] using hv.mul_left b
      exact hm'.symm.trans (h'.trans hb')
    · intro h
      exact (h.mul_right n).trans hb
  have hd' : d ∣ m ↔ Int.ModEq d (m : ℤ) b := by
    rw [← Int.natCast_dvd_natCast, ← Int.modEq_zero_iff_dvd]
    exact ⟨fun h ↦ h.trans hb0.symm, fun h ↦ h.trans hb0⟩
  rw [hc, hd', and_comm]
  exact Int.modEq_and_modEq_iff_modEq_mul (by simpa using hd.symm)
theorem scaledDyadicCutoff_finset_divisor_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q d n : ℕ, 0 < q → 0 < d → d.Coprime q → n.Coprime q → ∀ a : ℤ,
      |(∑ m ∈ S,
          if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass / q) / d| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS q d n hq hd hdq hn a ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_progression_for_divisor_congruence hdq hn a
  have h := hbound M hM S hS (q * d) (Nat.mul_pos hq hd) b
  simp_rw [← hb] at h
  have he : (M * dyadicCutoffMass / q) / d = M / (q * d : ℕ) * dyadicCutoffMass := by
    push_cast
    ring
  rw [he]
  exact h
theorem coprime_product_progression_weight_eq_moebius
    (S : Finset ℕ) (w : ℕ → ℝ) {q r n : ℕ} (hr : r ≠ 0)
    {a : ℤ} (ha : Int.gcd a q = 1) :
    (∑ m ∈ S, if m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0) =
      ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q), (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0 := by
  classical
  calc
    _ = ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0 := by
      simp only [ite_and]
      exact coprime_weight_eq_moebius S
        (fun m ↦ if Int.ModEq q ((m : ℤ) * n) a then w m else 0) hr
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hdq : d.Coprime q
      · simp only [if_pos hdq]
      · rw [if_neg hdq]
        have hz : (∑ m ∈ S,
            if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          apply if_neg
          intro hm
          exact hdq (Nat.Coprime.of_dvd_left hm.1 (coprime_of_product_congruent ha hm.2).1)
        rw [hz, mul_zero]
theorem scaledDyadicCutoff_finset_coprime_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q r n : ℕ, 0 < q → r ≠ 0 → n.Coprime q → ∀ a : ℤ, Int.gcd a q = 1 →
      |(∑ m ∈ S, if m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
          then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass / q) *
          ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d| ≤ C * r.divisors.card := by
  classical
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_divisor_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS q r n hq hr hn a ha ↦ ?_⟩
  calc
    _ = |∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d : ℝ) *
          ((∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (M * dyadicCutoffMass / q) / d)| := by
      rw [coprime_product_progression_weight_eq_moebius S _ hr ha,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        |(ArithmeticFunction.moebius d : ℝ) *
          ((∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (M * dyadicCutoffMass / q) / d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ r.divisors.filter (fun d ↦ d.Coprime q), C := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdr, hdq⟩ := Finset.mem_filter.mp hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa using mul_le_mul hmu
        (hbound M hM S hS q d n hq (Nat.pos_of_mem_divisors hdr) hdq hn a)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = C * (r.divisors.filter (fun d ↦ d.Coprime q)).card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_filter_le r.divisors (fun d ↦ d.Coprime q)) hC.le
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def pairSmoothSupport (M : ℝ) : Finset ℕ :=
  dyadicCutoffNatSupport M ∪ dyadicCutoffNatSupport (2*M)
def smoothWeightedBlockEnergy (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  ∑ q ∈ factorRange R, (q:ℝ) *
    ∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m *
      ‖blockKernel P D S g q m‖^2
def pairSmoothBlockEnergy (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  smoothWeightedBlockEnergy P D R S g M +
    smoothWeightedBlockEnergy P D R S g (2*M)
end TwinH2.Linnik
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
def WCompatible (q r n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂
instance wCompatibleDecidable (q r n₁ n₂ : ℕ) : Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))
theorem scaledDyadicCutoff_progression_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (b : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq q (m : ℤ) b then scaledDyadicCutoff M m else 0) =
        (M / q) * dyadicCutoffMass +
          (∑' h : ℤ, dyadicCutoffPoissonRemainder (M / q) ((b : ℝ) / q) h).re := by
  have he := congrArg Complex.re
    (scaledDyadicCutoff_poisson_mainTerm (D := (q : ℝ)) hM
      (by exact_mod_cast hq) (b : ℝ))
  rw [← scaledDyadicCutoff_progression_eq_tsum hM hq b] at he
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def weightedPairCount (T : Finset ℕ) (w : ℕ → ℝ)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] : ℝ :=
  ∑ m ∈ T, if P m ∧ Q m then w m else 0
def weightedCenteredCorrelation (T : Finset ℕ) (w : ℕ → ℝ)
    (d1 d2 n1 n2 : ℕ) : ℝ :=
  ∑ m ∈ T, w m * classDefect d1 2 (m*n1) * classDefect d2 2 (m*n2)
private theorem weighted_centered_indicator (P U Q V : Prop)
    [Decidable P] [Decidable U] [Decidable Q] [Decidable V] (x y w : ℝ) :
    w*((if P then (1:ℝ) else 0)-(if U then (1:ℝ) else 0)/x)*
      ((if Q then (1:ℝ) else 0)-(if V then (1:ℝ) else 0)/y) =
      (if P ∧ Q then w else 0) - (if P ∧ V then w else 0)/y -
        (if U ∧ Q then w else 0)/x + (if U ∧ V then w else 0)/(x*y) := by
  by_cases hP : P <;> by_cases hU : U <;> by_cases hQ : Q <;> by_cases hV : V <;>
    simp only [hP,hU,hQ,hV,if_true,if_false,and_self,and_true,and_false,false_and,true_and]
    <;> ring
theorem weightedCenteredCorrelation_eq_four_counts (T : Finset ℕ) (w : ℕ → ℝ)
    (d1 d2 n1 n2 : ℕ) :
    weightedCenteredCorrelation T w d1 d2 n1 n2 =
      weightedPairCount T w (fun m => Nat.ModEq d1 (m*n1) 2)
        (fun m => Nat.ModEq d2 (m*n2) 2) -
      weightedPairCount T w (fun m => Nat.ModEq d1 (m*n1) 2)
        (fun m => (m*n2).Coprime d2) / (d2.totient:ℝ) -
      weightedPairCount T w (fun m => (m*n1).Coprime d1)
        (fun m => Nat.ModEq d2 (m*n2) 2) / (d1.totient:ℝ) +
      weightedPairCount T w (fun m => (m*n1).Coprime d1)
        (fun m => (m*n2).Coprime d2) / ((d1.totient:ℝ)*(d2.totient:ℝ)) := by
  unfold weightedCenteredCorrelation weightedPairCount
  rw [sum_div,sum_div,sum_div,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  unfold classDefect Nat.ModEq
  exact weighted_centered_indicator
    (m*n1%d1=2%d1) ((m*n1).Coprime d1)
    (m*n2%d2=2%d2) ((m*n2).Coprime d2)
    (d1.totient:ℝ) (d2.totient:ℝ) (w m)
theorem weighted_atom_correlation_sum (T D : Finset ℕ) (w : ℕ → ℝ)
    (g : ℕ → ℂ) (q : ℕ) (t1 t2 : ℕ×ℕ) :
    (∑ m ∈ T, (w m:ℂ)*blockAtom D g q m t1*conj (blockAtom D g q m t2)) =
      if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
        (g t1.2*conj (g t2.2))*
          (weightedCenteredCorrelation T w (q*t1.2) (q*t2.2) t1.1 t2.1:ℂ)
      else 0 := by
  by_cases h1 : q*t1.2 ∈ D <;> by_cases h2 : q*t2.2 ∈ D
  · simp only [blockAtom,h1,h2,if_true,and_self,map_mul,Complex.conj_ofReal,
      weightedCenteredCorrelation,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
    apply sum_congr rfl
    intro m hm
    ring
  · simp [blockAtom,h1,h2]
  · simp [blockAtom,h1,h2]
  · simp [blockAtom,h1,h2]
theorem weighted_block_square_eq_correlations (T P D : Finset ℕ) (w : ℕ → ℝ)
    (S : ℝ) (g : ℕ → ℂ) (q : ℕ) :
    ((∑ m ∈ T, w m*‖blockKernel P D S g q m‖^2:ℝ):ℂ) =
      ∑ t1 ∈ P.product (factorRange S), ∑ t2 ∈ P.product (factorRange S),
        if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
          (g t1.2*conj (g t2.2))*
            (weightedCenteredCorrelation T w (q*t1.2) (q*t2.2) t1.1 t2.1:ℂ)
        else 0 := by
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,blockKernel_eq_sum_atoms,norm_sum_sq_cast,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t1 ht1
  rw [sum_comm]
  apply sum_congr rfl
  intro t2 ht2
  simpa only [mul_assoc] using weighted_atom_correlation_sum T D w g q t1 t2
theorem smoothWeightedBlockEnergy_eq_correlations (P D : Finset ℕ)
    (R S : ℝ) (g : ℕ → ℂ) (M : ℝ) :
    smoothWeightedBlockEnergy P D R S g M =
      (∑ q ∈ factorRange R,
        ∑ t1 ∈ P.product (factorRange S), ∑ t2 ∈ P.product (factorRange S),
          if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
            (q:ℂ)*(g t1.2*conj (g t2.2))*
              (weightedCenteredCorrelation (dyadicCutoffNatSupport M)
                (fun m => scaledDyadicCutoff M m) (q*t1.2) (q*t2.2) t1.1 t2.1:ℂ)
          else 0).re := by
  have he : (smoothWeightedBlockEnergy P D R S g M:ℂ) =
      ∑ q ∈ factorRange R,
        ∑ t1 ∈ P.product (factorRange S), ∑ t2 ∈ P.product (factorRange S),
          if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
            (q:ℂ)*(g t1.2*conj (g t2.2))*
              (weightedCenteredCorrelation (dyadicCutoffNatSupport M)
                (fun m => scaledDyadicCutoff M m) (q*t1.2) (q*t2.2) t1.1 t2.1:ℂ)
          else 0 := by
    unfold smoothWeightedBlockEnergy
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro q hq
    rw [Complex.ofReal_mul,weighted_block_square_eq_correlations]
    simp only [mul_sum,Complex.ofReal_natCast]
    apply sum_congr rfl
    intro t1 ht1
    apply sum_congr rfl
    intro t2 ht2
    split_ifs <;> ring
  simpa only [Complex.ofReal_re] using congrArg Complex.re he
def crtZeroFrequency (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  if crtCompatible d1 d2 n1 n2 then (M/(d1.lcm d2))*dyadicCutoffMass else 0
def crtNonzeroFrequency (M : ℝ) (d1 d2 n1 n2 : ℕ) (h : ℤ) : ℂ :=
  if crtCompatible d1 d2 n1 n2 then
    dyadicCutoffPoissonRemainder (M/(d1.lcm d2))
      ((TwinH2.Linnik.productCRTResidue d1 d2 n1 n2:ℝ)/(d1.lcm d2)) h
  else 0
theorem weighted_residue_pair_eq_poisson {M : ℝ} (hM : 0 < M)
    {d1 d2 n1 n2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (ho1 : d1.Coprime 2) (ho2 : d2.Coprime 2) :
    weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
      (fun m => Nat.ModEq d1 (m*n1) 2) (fun m => Nat.ModEq d2 (m*n2) 2) =
      crtZeroFrequency M d1 d2 n1 n2 +
        (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re := by
  by_cases hc : crtCompatible d1 d2 n1 n2
  · simp only [crtZeroFrequency,crtNonzeroFrequency,if_pos hc]
    have he : weightedPairCount (dyadicCutoffNatSupport M)
        (fun m => scaledDyadicCutoff M m)
        (fun m => Nat.ModEq d1 (m*n1) 2) (fun m => Nat.ModEq d2 (m*n2) 2) =
        ∑ m ∈ dyadicCutoffNatSupport M,
          if Int.ModEq (d1.lcm d2) (m:ℤ) (TwinH2.Linnik.productCRTResidue d1 d2 n1 n2)
            then scaledDyadicCutoff M m else 0 := by
      apply sum_congr rfl
      intro m hm
      have hi := (and_congr (nat_product_modEq_iff d1 m n1)
        (nat_product_modEq_iff d2 m n2)).trans (TwinH2.Linnik.productCRTResidue_spec hc (m:ℤ))
      simp only [hi]
    rw [he]
    exact scaledDyadicCutoff_progression_eq_main_add_fourier hM
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd1.ne' hd2.ne')) _
  · simp only [crtZeroFrequency,crtNonzeroFrequency,if_neg hc,tsum_zero,Complex.zero_re,add_zero]
    apply sum_eq_zero
    intro m hm
    exact if_neg (fun hh => hc (product_residues_compatible ho1 ho2 hh.1 hh.2))
def poissonCenteredExpression (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  crtZeroFrequency M d1 d2 n1 n2 +
    (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re -
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => Nat.ModEq d1 (m*n1) 2) (fun m => (m*n2).Coprime d2)/(d2.totient:ℝ) -
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => (m*n1).Coprime d1) (fun m => Nat.ModEq d2 (m*n2) 2)/(d1.totient:ℝ) +
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => (m*n1).Coprime d1) (fun m => (m*n2).Coprime d2)/
      ((d1.totient:ℝ)*(d2.totient:ℝ))
theorem weightedCenteredCorrelation_eq_poisson {M : ℝ} (hM : 0 < M)
    {d1 d2 n1 n2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (ho1 : d1.Coprime 2) (ho2 : d2.Coprime 2) :
    weightedCenteredCorrelation (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
      d1 d2 n1 n2 = poissonCenteredExpression M d1 d2 n1 n2 := by
  rw [weightedCenteredCorrelation_eq_four_counts,weighted_residue_pair_eq_poisson hM hd1 hd2 ho1 ho2]
  rfl
end TwinH2.Linnik
end
end
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
private theorem totient_real_prod (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (algebraMap ℚ ℝ) (Nat.totient_eq_mul_prod_factors n)
  simpa only [map_natCast, map_mul, map_sub, map_one, map_inv₀, map_prod] using h
theorem restricted_moebius_density_prod (q : ℕ) {r : ℕ} (hr : r ≠ 0) :
    (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d : ℝ) / d) =
        ∏ p ∈ r.primeFactors.filter (fun p ↦ p.Coprime q), (1 - (p : ℝ)⁻¹) := by
  let t := r.primeFactors.filter (fun p ↦ p.Coprime q)
  let k := ∏ p ∈ t, p
  have ht : ∀ p ∈ t, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hk : k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (ht p hp).ne_zero
  have hkr : k ∣ r :=
    (Finset.prod_dvd_prod_of_subset t r.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd r)
  have hkq : k.Coprime q :=
    Nat.Coprime.prod_left fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsub : k.divisors ⊆ r.divisors.filter (fun d ↦ d.Coprime q) := by
    intro d hd
    have hdk := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdk.trans hkr, hr⟩, hkq.of_dvd_left hdk⟩
  have hsum :
      (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d : ℝ) / d) =
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) / d := by
    symm
    apply Finset.sum_subset hsub
    intro d hd hdk
    have hsf : ¬Squarefree d := by
      intro hsf
      apply hdk
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hk⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsf]
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp,
            hpd.trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1), hr⟩,
          (Finset.mem_filter.mp hd).2.of_dvd_left hpd⟩
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
  rw [hsum, moebius_density hk, totient_real_prod, Nat.primeFactors_prod ht]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  exact mul_div_cancel_left₀ _ hkR
theorem restricted_moebius_density {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d : ℝ) / d) / q =
        ((q * r).totient : ℝ) / ((q.totient : ℝ) * (q * r : ℕ)) := by
  have hfilter : r.primeFactors.filter (fun p ↦ p.Coprime q) =
      r.primeFactors \ q.primeFactors := by
    ext p
    by_cases hp : p ∈ r.primeFactors
    · simp only [Finset.mem_filter, Finset.mem_sdiff, hp, true_and,
        (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd,
        Nat.mem_primeFactors_of_ne_zero hq, Nat.prime_of_mem_primeFactors hp]
    · simp [hp]
  have hprod :
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ r.primeFactors \ q.primeFactors, (1 - (p : ℝ)⁻¹)) =
        ∏ p ∈ (q * r).primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [Nat.primeFactors_mul hq hr, ← Finset.prod_union
      (Finset.disjoint_left.mpr fun p hp hpd ↦ (Finset.mem_sdiff.mp hpd).2 hp),
      Finset.union_sdiff_self_eq_union]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hqrR : ((q * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hphi : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  rw [restricted_moebius_density_prod q hr, hfilter]
  apply (div_eq_div_iff hqR (mul_ne_zero hphi hqrR)).mpr
  rw [totient_real_prod q, totient_real_prod (q * r)]
  calc
    _ = ((q : ℝ) * (q * r : ℕ)) *
        ((∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
          ∏ p ∈ r.primeFactors \ q.primeFactors, (1 - (p : ℝ)⁻¹)) := by ring
    _ = _ := by rw [hprod]; ring
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
def betaReducedResidues (δ : ℕ) : Finset ℕ :=
  (Finset.range δ).filter (fun b ↦ b.Coprime δ)
theorem betaReducedResidues_card (δ : ℕ) :
    (betaReducedResidues δ).card = δ.totient := by
  simp only [betaReducedResidues, Nat.totient_eq_card_coprime, Nat.coprime_comm]
def betaResidueMass (N : Finset ℕ) (β : ℕ → ℝ) (q δ b : ℕ) : ℝ :=
  ∑ n ∈ N, if n.Coprime q ∧ Nat.ModEq δ n b then β n else 0
private theorem sum_betaReducedResidues_indicator {δ n : ℕ}
    (hδ : 0 < δ) (hn : n.Coprime δ) (z : ℝ) :
    (∑ b ∈ betaReducedResidues δ, if Nat.ModEq δ n b then z else 0) = z := by
  have hm : n % δ ∈ betaReducedResidues δ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hδ), ?_⟩
    change (n % δ).gcd δ = 1
    rw [(Nat.mod_modEq n δ).gcd_eq, hn.gcd_eq_one]
  rw [Finset.sum_eq_single (n % δ)]
  · simp [Nat.ModEq]
  · intro b hb hne
    apply if_neg
    intro he
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have he' : n % δ = b := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb'] using he
    exact hne he'.symm
  · exact fun h ↦ (h hm).elim
theorem sum_betaResidueMass (N : Finset ℕ) (β : ℕ → ℝ)
    {q δ : ℕ} (hδ : 0 < δ) (hdq : δ ∣ q) :
    (∑ b ∈ betaReducedResidues δ, betaResidueMass N β q δ b) =
      coprimeMass N β q := by
  unfold betaResidueMass coprimeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Coprime q
  · have hn' := hn
    simp only [Nat.Coprime] at hn ⊢
    simp only [hn, true_and, if_true]
    exact sum_betaReducedResidues_indicator hδ (hn'.of_dvd_right hdq) _
  · simp [hn]
private theorem beta_pair_indicator {q r n₁ n₂ : ℕ}
    (hq : 0 < q) (z₁ z₂ : ℝ) :
    (∑ b ∈ betaReducedResidues (q.gcd r),
      (if n₁.Coprime q ∧ Nat.ModEq (q.gcd r) n₁ b then z₁ else 0) *
      (if n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₂ b then z₂ else 0)) =
        if WCompatible q r n₁ n₂ then z₁ * z₂ else 0 := by
  classical
  by_cases h₁ : n₁.Coprime q
  · by_cases h₂ : n₂.Coprime r
    · have h₁' := h₁
      simp only [Nat.Coprime] at h₁ h₂
      simp only [WCompatible, Nat.Coprime, h₁, h₂, true_and]
      by_cases hc : Nat.ModEq (q.gcd r) n₁ n₂
      · rw [if_pos hc]
        have he (b : ℕ) :
            Nat.ModEq (q.gcd r) n₁ b ↔ Nat.ModEq (q.gcd r) n₂ b :=
          ⟨fun h ↦ hc.symm.trans h, fun h ↦ hc.trans h⟩
        simp_rw [← he]
        simp only [ite_mul_ite, mul_zero]
        exact sum_betaReducedResidues_indicator (Nat.gcd_pos_of_pos_left r hq)
          (h₁'.of_dvd_right (Nat.gcd_dvd_left q r)) _
      · rw [if_neg hc]
        apply Finset.sum_eq_zero
        intro b _
        by_cases hb : Nat.ModEq (q.gcd r) n₁ b
        · have hb' : ¬Nat.ModEq (q.gcd r) n₂ b :=
            fun h ↦ hc (hb.trans h.symm)
          simp [hb']
        · simp [hb]
    · simp [h₂, WCompatible]
  · simp [h₁, WCompatible]
theorem compatible_beta_sum_eq_residue_products
    (N : Finset ℕ) (β : ℕ → ℝ) {q r : ℕ} (hq : 0 < q) :
    (∑ n₁ ∈ N, ∑ n₂ ∈ N,
      if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0) =
        ∑ b ∈ betaReducedResidues (q.gcd r),
          betaResidueMass N β q (q.gcd r) b *
          betaResidueMass N β r (q.gcd r) b := by
  classical
  simp only [betaResidueMass, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₂ _
  exact (beta_pair_indicator hq (β n₁) (β n₂)).symm
def betaCovariance (N : Finset ℕ) (β : ℕ → ℝ) (q r : ℕ) : ℝ :=
  ∑ b ∈ betaReducedResidues (q.gcd r),
    (betaResidueMass N β q (q.gcd r) b -
      coprimeMass N β q / ((q.gcd r).totient : ℝ)) *
    (betaResidueMass N β r (q.gcd r) b -
      coprimeMass N β r / ((q.gcd r).totient : ℝ))
theorem beta_covariance_identity
    (N : Finset ℕ) (β : ℕ → ℝ) {q r : ℕ} (hq : 0 < q) :
    (∑ b ∈ betaReducedResidues (q.gcd r),
      betaResidueMass N β q (q.gcd r) b *
      betaResidueMass N β r (q.gcd r) b) -
        coprimeMass N β q * coprimeMass N β r / ((q.gcd r).totient : ℝ) =
      betaCovariance N β q r := by
  have hδ := Nat.gcd_pos_of_pos_left r hq
  have hφ : ((q.gcd r).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hδ).ne'
  unfold betaCovariance
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, betaReducedResidues_card,
    sum_betaResidueMass N β hδ (Nat.gcd_dvd_left q r),
    sum_betaResidueMass N β hδ (Nat.gcd_dvd_right q r)]
  field_simp
  ring
theorem totient_pair_density_eq_lcm {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ((q * r).totient : ℝ) /
        ((q.totient : ℝ) * (r.totient : ℝ) * (q * r : ℕ)) =
      1 / ((q.lcm r : ℝ) * ((q.gcd r).totient : ℝ)) := by
  have hφq : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  have hφr : (r.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr)).ne'
  have hqr : ((q * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hl : (q.lcm r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero hq hr)
  have hφδ : ((q.gcd r).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left r (Nat.pos_of_ne_zero hq))).ne'
  have ht : ((q.gcd r).totient : ℝ) * ((q * r).totient : ℝ) =
      (q.totient : ℝ) * (r.totient : ℝ) * (q.gcd r : ℝ) := by
    exact_mod_cast Nat.totient_gcd_mul_totient_mul q r
  have hlcm : (q.gcd r : ℝ) * (q.lcm r : ℝ) = (q * r : ℕ) := by
    exact_mod_cast Nat.gcd_mul_lcm q r
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hφq hφr) hqr)
    (mul_ne_zero hl hφδ)).mpr
  calc
    _ = (((q.gcd r).totient : ℝ) * ((q * r).totient : ℝ)) * (q.lcm r : ℝ) := by ring
    _ = _ := by rw [ht, mul_assoc _ (q.gcd r : ℝ), hlcm, one_mul]
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def mixedSmoothCount (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => Nat.ModEq d1 (m*n1) 2) (fun m => (m*n2).Coprime d2)
def coprimeSmoothCount (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => (m*n1).Coprime d1) (fun m => (m*n2).Coprime d2)
def principalZeroMode (M : ℝ) (d1 d2 : ℕ) : ℝ :=
  (M*dyadicCutoffMass)/((d1.lcm d2:ℝ)*((d1.gcd d2).totient:ℝ))
def centeredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  (M*dyadicCutoffMass/(d1.lcm d2:ℝ))*
    ((if Nat.ModEq (d1.gcd d2) n1 n2 then (1:ℝ) else 0)-1/((d1.gcd d2).totient:ℝ))
theorem mixed_zero_density {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2) (M : ℝ) :
    ((M*dyadicCutoffMass/d1)*
      ∑ t ∈ d2.divisors.filter (fun t => t.Coprime d1), (ArithmeticFunction.moebius t:ℝ)/t)/
        (d2.totient:ℝ) = principalZeroMode M d1 d2 := by
  calc
    _ = (M*dyadicCutoffMass)*
      ((∑ t ∈ d2.divisors.filter (fun t => t.Coprime d1),
        (ArithmeticFunction.moebius t:ℝ)/t)/d1)/(d2.totient:ℝ) := by ring
    _ = (M*dyadicCutoffMass)*
      (((d1*d2).totient:ℝ)/((d1.totient:ℝ)*(d1*d2:ℕ)))/(d2.totient:ℝ) := by
      rw [restricted_moebius_density hd1.ne' hd2.ne']
    _ = (M*dyadicCutoffMass)*
      (((d1*d2).totient:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)*(d1*d2:ℕ))) := by ring
    _ = _ := by rw [totient_pair_density_eq_lcm hd1.ne' hd2.ne']; unfold principalZeroMode; ring
theorem coprime_zero_density {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2) (M : ℝ) :
    ((M*dyadicCutoffMass)*((d1*d2).totient:ℝ)/(d1*d2:ℕ))/
      ((d1.totient:ℝ)*(d2.totient:ℝ)) = principalZeroMode M d1 d2 := by
  calc
    _ = (M*dyadicCutoffMass)*
      (((d1*d2).totient:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)*(d1*d2:ℕ))) := by ring
    _ = _ := by rw [totient_pair_density_eq_lcm hd1.ne' hd2.ne']; unfold principalZeroMode; ring
theorem principalZeroMode_comm (M : ℝ) (d1 d2 : ℕ) :
    principalZeroMode M d1 d2 = principalZeroMode M d2 d1 := by
  simp only [principalZeroMode,Nat.lcm_comm,Nat.gcd_comm]
theorem mixedSmoothCount_normalized_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 n1 n2 : ℕ,
      0 < d1 → 0 < d2 → d1.Coprime 2 → n1.Coprime d1 → n2.Coprime d2 →
      |mixedSmoothCount M d1 d2 n1 n2/(d2.totient:ℝ)-principalZeroMode M d1 d2| ≤
        C*(d2.divisors.card:ℝ)/(d2.totient:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := scaledDyadicCutoff_finset_coprime_progression_uniform_error
  refine ⟨C,hC,fun M hM d1 d2 n1 n2 hd1 hd2 ho1 hn1 hn2 => ?_⟩
  have ha : Int.gcd (2:ℤ) d1 = 1 := by change Nat.Coprime 2 d1; exact ho1.symm
  have hb := hbound M hM (dyadicCutoffNatSupport M)
    (scaledDyadicCutoff_mem_natSupport hM) d1 d2 n1 hd1 hd2.ne' hn1 2 ha
  have he : mixedSmoothCount M d1 d2 n1 n2 =
      ∑ m ∈ dyadicCutoffNatSupport M,
        if m.Coprime d2 ∧ Int.ModEq d1 ((m:ℤ)*n1) 2 then scaledDyadicCutoff M m else 0 := by
    unfold mixedSmoothCount weightedPairCount
    apply sum_congr rfl
    intro m hm
    have hc : (m*n2).Coprime d2 ↔ m.Coprime d2 := by
      rw [Nat.coprime_mul_iff_left]
      exact and_iff_left hn2
    simp only [hc,nat_product_modEq_iff,and_comm]
  have hφ : (0:ℝ) < (d2.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd2)
  rw [← mixed_zero_density hd1 hd2 M,← sub_div,abs_div,
    abs_of_pos hφ,he]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)
theorem coprimeSmoothCount_normalized_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 n1 n2 : ℕ,
      0 < d1 → 0 < d2 → n1.Coprime d1 → n2.Coprime d2 →
      |coprimeSmoothCount M d1 d2 n1 n2/((d1.totient:ℝ)*(d2.totient:ℝ))-
          principalZeroMode M d1 d2| ≤
        C*((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := scaledDyadicCutoff_finset_coprime_uniform_error
  refine ⟨C,hC,fun M hM d1 d2 n1 n2 hd1 hd2 hn1 hn2 => ?_⟩
  have hb := hbound M hM (dyadicCutoffNatSupport M)
    (scaledDyadicCutoff_mem_natSupport hM) (d1*d2) (mul_ne_zero hd1.ne' hd2.ne')
  have he : coprimeSmoothCount M d1 d2 n1 n2 =
      ∑ m ∈ dyadicCutoffNatSupport M,
        if m.Coprime (d1*d2) then scaledDyadicCutoff M m else 0 := by
    unfold coprimeSmoothCount weightedPairCount
    apply sum_congr rfl
    intro m hm
    have hc1 : (m*n1).Coprime d1 ↔ m.Coprime d1 := by
      rw [Nat.coprime_mul_iff_left]
      exact and_iff_left hn1
    have hc2 : (m*n2).Coprime d2 ↔ m.Coprime d2 := by
      rw [Nat.coprime_mul_iff_left]
      exact and_iff_left hn2
    simp only [hc1,hc2,Nat.coprime_mul_iff_right]
  have hφ : (0:ℝ) < (d1.totient:ℝ)*(d2.totient:ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1))
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd2))
  rw [← coprime_zero_density hd1 hd2 M,← sub_div,abs_div,
    abs_of_pos hφ,he]
  exact div_le_div_of_nonneg_right hb (by positivity)
theorem crtZeroFrequency_sub_principal {d1 d2 n1 n2 : ℕ}
    (hn1 : n1.Coprime d1) (hn2 : n2.Coprime d2) (M : ℝ) :
    crtZeroFrequency M d1 d2 n1 n2-principalZeroMode M d1 d2 =
      centeredZeroMode M d1 d2 n1 n2 := by
  by_cases hc : Nat.ModEq (d1.gcd d2) n1 n2
  · have hp : crtCompatible d1 d2 n1 n2 := ⟨hn1,hn2,hc⟩
    simp only [crtZeroFrequency,if_pos hp,principalZeroMode,centeredZeroMode,if_pos hc]
    ring
  · have hp : ¬ crtCompatible d1 d2 n1 n2 := fun h => hc h.2.2
    simp only [crtZeroFrequency,if_neg hp,principalZeroMode,centeredZeroMode,if_neg hc]
    ring
theorem centeredCorrelation_zero_mode_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 n1 n2 : ℕ,
      0 < d1 → 0 < d2 → d1.Coprime 2 → d2.Coprime 2 →
      n1.Coprime d1 → n2.Coprime d2 →
      |weightedCenteredCorrelation (dyadicCutoffNatSupport M)
          (fun m => scaledDyadicCutoff M m) d1 d2 n1 n2 -
        centeredZeroMode M d1 d2 n1 n2 -
          (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re| ≤
      C*((d2.divisors.card:ℝ)/(d2.totient:ℝ)+(d1.divisors.card:ℝ)/(d1.totient:ℝ)+
        ((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ))) := by
  obtain ⟨CU,hCU,hU⟩ := coprimeSmoothCount_normalized_uniform
  obtain ⟨CV,hCV,hV⟩ := mixedSmoothCount_normalized_uniform
  refine ⟨CU+CV,by positivity,fun M hM d1 d2 n1 n2 hd1 hd2 ho1 ho2 hn1 hn2 => ?_⟩
  have h1 := hV M hM d1 d2 n1 n2 hd1 hd2 ho1 hn1 hn2
  have h2 := hV M hM d2 d1 n2 n1 hd2 hd1 ho2 hn2 hn1
  rw [← principalZeroMode_comm M d1 d2] at h2
  have h3 := hU M hM d1 d2 n1 n2 hd1 hd2 hn1 hn2
  let x := mixedSmoothCount M d1 d2 n1 n2/(d2.totient:ℝ)-principalZeroMode M d1 d2
  let y := mixedSmoothCount M d2 d1 n2 n1/(d1.totient:ℝ)-principalZeroMode M d1 d2
  let z := coprimeSmoothCount M d1 d2 n1 n2/((d1.totient:ℝ)*(d2.totient:ℝ))-
    principalZeroMode M d1 d2
  have he : weightedCenteredCorrelation (dyadicCutoffNatSupport M)
      (fun m => scaledDyadicCutoff M m) d1 d2 n1 n2 -
        centeredZeroMode M d1 d2 n1 n2 -
          (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re = -x-y+z := by
    rw [weightedCenteredCorrelation_eq_poisson hM hd1 hd2 ho1 ho2,
      ← crtZeroFrequency_sub_principal hn1 hn2 M]
    dsimp [x,y,z,poissonCenteredExpression,mixedSmoothCount,coprimeSmoothCount]
    have hcomm : weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
        (fun m => (m*n1).Coprime d1) (fun m => Nat.ModEq d2 (m*n2) 2) =
        weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
        (fun m => Nat.ModEq d2 (m*n2) 2) (fun m => (m*n1).Coprime d1) := by
      simp only [weightedPairCount,and_comm]
    rw [hcomm]
    ring
  rw [he]
  have habs : |-x-y+z| ≤ |x|+|y|+|z| := by
    calc
      _ ≤ |-x-y|+|z| := abs_add_le _ _
      _ ≤ (|x|+|y|)+|z| := add_le_add
        (by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (-x) (-y)) le_rfl
  apply habs.trans
  have hnon1 : 0 ≤ (d2.divisors.card:ℝ)/(d2.totient:ℝ) := by positivity
  have hnon2 : 0 ≤ (d1.divisors.card:ℝ)/(d1.totient:ℝ) := by positivity
  have hnon3 : 0 ≤ ((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)) := by positivity
  rw [mul_div_assoc] at h1 h2 h3
  change |x| ≤ _ at h1
  change |y| ≤ _ at h2
  change |z| ≤ _ at h3
  calc
    _ ≤ CV*((d2.divisors.card:ℝ)/(d2.totient:ℝ))+
        CV*((d1.divisors.card:ℝ)/(d1.totient:ℝ))+
        CU*(((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ))) :=
      add_le_add (add_le_add h1 h2) h3
    _ ≤ (CU+CV)*((d2.divisors.card:ℝ)/(d2.totient:ℝ))+
        (CU+CV)*((d1.divisors.card:ℝ)/(d1.totient:ℝ))+
        (CU+CV)*(((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ))) :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCU.le) hnon1)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCU.le) hnon2))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCV.le) hnon3)
    _ = _ := by ring
def unitCenteredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  if n1.Coprime d1 ∧ n2.Coprime d2 then centeredZeroMode M d1 d2 n1 n2 else 0
theorem weightedCenteredCorrelation_eq_zero_of_nonunit_left
    (T : Finset ℕ) (w : ℕ → ℝ) {d1 d2 n1 n2 : ℕ}
    (ho1 : d1.Coprime 2) (hn1 : ¬ n1.Coprime d1) :
    weightedCenteredCorrelation T w d1 d2 n1 n2 = 0 := by
  apply sum_eq_zero
  intro m hm
  have hmn : ¬ (m*n1).Coprime d1 := fun h => hn1 (Nat.coprime_mul_iff_left.mp h).2
  rw [classDefect_eq_zero_of_not_coprime ho1 hmn,mul_zero,zero_mul]
theorem weightedCenteredCorrelation_eq_zero_of_nonunit_right
    (T : Finset ℕ) (w : ℕ → ℝ) {d1 d2 n1 n2 : ℕ}
    (ho2 : d2.Coprime 2) (hn2 : ¬ n2.Coprime d2) :
    weightedCenteredCorrelation T w d1 d2 n1 n2 = 0 := by
  apply sum_eq_zero
  intro m hm
  have hmn : ¬ (m*n2).Coprime d2 := fun h => hn2 (Nat.coprime_mul_iff_left.mp h).2
  rw [classDefect_eq_zero_of_not_coprime ho2 hmn,mul_zero]
theorem guarded_centered_zero_mode_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 n1 n2 : ℕ,
      0 < d1 → 0 < d2 → d1.Coprime 2 → d2.Coprime 2 →
      |weightedCenteredCorrelation (dyadicCutoffNatSupport M)
          (fun m => scaledDyadicCutoff M m) d1 d2 n1 n2 -
        unitCenteredZeroMode M d1 d2 n1 n2 -
          (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re| ≤
      C*((d2.divisors.card:ℝ)/(d2.totient:ℝ)+(d1.divisors.card:ℝ)/(d1.totient:ℝ)+
        ((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ))) := by
  obtain ⟨C,hC,hbound⟩ := centeredCorrelation_zero_mode_uniform
  refine ⟨C,hC,fun M hM d1 d2 n1 n2 hd1 hd2 ho1 ho2 => ?_⟩
  by_cases hu : n1.Coprime d1 ∧ n2.Coprime d2
  · simpa only [unitCenteredZeroMode,if_pos hu] using
      hbound M hM d1 d2 n1 n2 hd1 hd2 ho1 ho2 hu.1 hu.2
  · have hz : weightedCenteredCorrelation (dyadicCutoffNatSupport M)
        (fun m => scaledDyadicCutoff M m) d1 d2 n1 n2 = 0 := by
      rcases not_and_or.mp hu with hn1 | hn2
      · exact weightedCenteredCorrelation_eq_zero_of_nonunit_left _ _ ho1 hn1
      · exact weightedCenteredCorrelation_eq_zero_of_nonunit_right _ _ ho2 hn2
    have hc : ¬ crtCompatible d1 d2 n1 n2 := fun h => hu ⟨h.1,h.2.1⟩
    simp only [hz,unitCenteredZeroMode,if_neg hu,crtNonzeroFrequency,if_neg hc,
      tsum_zero,Complex.zero_re,sub_zero,abs_zero]
    positivity
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def commonWeightedPairSum (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℝ) : ℂ :=
  ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
    if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
      (q : ℂ)*(g r1*star (g r2))*
        ((∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2) : ℂ)
    else 0
def smoothPairCorrelation (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  weightedCenteredCorrelation (dyadicCutoffNatSupport M)
    (fun m => scaledDyadicCutoff M m) d1 d2 n1 n2
def nonzeroPairContribution (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re
def principalPairRemainder (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  smoothPairCorrelation M d1 d2 n1 n2 - unitCenteredZeroMode M d1 d2 n1 n2 -
    nonzeroPairContribution M d1 d2 n1 n2
theorem principalPairRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 n1 n2 : ℕ,
      0 < d1 → 0 < d2 → d1.Coprime 2 → d2.Coprime 2 →
      |principalPairRemainder M d1 d2 n1 n2| ≤
      C*((d2.divisors.card:ℝ)/(d2.totient:ℝ)+(d1.divisors.card:ℝ)/(d1.totient:ℝ)+
        ((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ))) := by
  simpa only [principalPairRemainder,smoothPairCorrelation,nonzeroPairContribution] using
    guarded_centered_zero_mode_uniform
theorem commonWeightedPairSum_norm_le (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℝ)
    (B : ℕ → ℕ → ℝ) (hg : ∀ r ∈ Icc 1 S, ‖g r‖ ≤ 1)
    (hB : ∀ d1 d2, 0 ≤ B d1 d2)
    (hF : ∀ d1 ∈ D, ∀ d2 ∈ D, ∀ n1 ∈ P, ∀ n2 ∈ P,
      |F d1 d2 n1 n2| ≤ B d1 d2) :
    ‖commonWeightedPairSum P D R S g keep F‖ ≤
      (P.card : ℝ)^2 *
        ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
          (q : ℝ)*B (q*r1) (q*r2) := by
  have hinner (d1 d2 : ℕ) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) :
      |∑ n1 ∈ P, ∑ n2 ∈ P, F d1 d2 n1 n2| ≤ (P.card : ℝ)^2*B d1 d2 := by
    calc
      _ ≤ ∑ n1 ∈ P, |∑ n2 ∈ P, F d1 d2 n1 n2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n1 ∈ P, ∑ n2 ∈ P, B d1 d2 := by
        apply sum_le_sum
        intro n1 hn1
        exact (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum (fun n2 hn2 => hF d1 hd1 d2 hd2 n1 hn1 n2 hn2))
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  have hpoint (q r1 r2 : ℕ) (hq : q ∈ Icc 1 R)
      (hr1 : r1 ∈ Icc 1 S) (hr2 : r2 ∈ Icc 1 S) :
      ‖if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
          (q : ℂ)*(g r1*star (g r2))*
            ((∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2) : ℂ)
        else 0‖ ≤
      (P.card : ℝ)^2*((q : ℝ)*B (q*r1) (q*r2)) := by
    by_cases hc : q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2
    · rw [if_pos hc]
      have hgg : ‖g r1*star (g r2)‖ ≤ 1 := by
        rw [norm_mul,norm_star]
        simpa only [one_mul] using mul_le_mul (hg r1 hr1) (hg r2 hr2)
          (norm_nonneg (g r2)) (by norm_num : (0:ℝ)≤1)
      calc
        _ = (q : ℝ)*‖g r1*star (g r2)‖*
            |∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2| := by
          simp only [← Complex.ofReal_sum,norm_mul,Complex.norm_natCast,
            Complex.norm_real,Real.norm_eq_abs]
        _ ≤ (q : ℝ)*|∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2| := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgg (Nat.cast_nonneg q))
            (abs_nonneg (∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2))
        _ ≤ (q : ℝ)*((P.card : ℝ)^2*B (q*r1) (q*r2)) :=
          mul_le_mul_of_nonneg_left (hinner _ _ hc.1 hc.2.1) (Nat.cast_nonneg q)
        _ = _ := by ring
    · rw [if_neg hc,norm_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg q) (hB _ _))
  unfold commonWeightedPairSum
  calc
    _ ≤ ∑ q ∈ Icc 1 R,
        ‖∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
          if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
            (q : ℂ)*(g r1*star (g r2))*
              ((∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2) : ℂ)
          else 0‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
        (P.card : ℝ)^2*((q : ℝ)*B (q*r1) (q*r2)) := by
      apply sum_le_sum
      intro q hq
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro r1 hr1
      refine (norm_sum_le _ _).trans ?_
      exact sum_le_sum (fun r2 hr2 => hpoint q r1 r2 hq hr1 hr2)
    _ = _ := by simp only [mul_sum]
theorem commonWeightedPairSum_add (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop)
    (F G : ℕ → ℕ → ℕ → ℕ → ℝ) :
    commonWeightedPairSum P D R S g keep (fun d1 d2 n1 n2 =>
      F d1 d2 n1 n2 + G d1 d2 n1 n2) =
    commonWeightedPairSum P D R S g keep F + commonWeightedPairSum P D R S g keep G := by
  unfold commonWeightedPairSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r1 hr1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r2 hr2
  by_cases hc : q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2
  · simp only [if_pos hc,sum_add_distrib,Complex.ofReal_add,mul_add]
  · simp only [if_neg hc,add_zero]
end TwinH2.Linnik
end
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.PrimeConditions
theorem short_prime_divisor_card_le_six {Y a θ : ℝ} {d : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd : 0 < d) (hdY : (d : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) :
    (P.filter (fun p => p ∣ d)).card ≤ 6 := by
  let S := P.filter (fun p => p ∣ d)
  have hsub : S ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hpP,hpd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hpP).1,hpd,hd.ne'⟩
  have hdiv : (∏ p ∈ S,p) ∣ d :=
    (prod_dvd_prod_of_subset S d.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd d)
  have hprod : (∏ p ∈ S,(p : ℝ)) ≤ d := by
    have h : ((∏ p ∈ S,p : ℕ) : ℝ) ≤ d :=
      Nat.cast_le.mpr (Nat.le_of_dvd hd hdiv)
    simpa only [Nat.cast_prod] using h
  have hY0 : 0 < Y := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hbase : (Y^a)^S.card ≤ ∏ p ∈ S,(p : ℝ) := by
    calc
      _ = ∏ _p ∈ S,Y^a := by simp
      _ ≤ _ := prod_le_prod
        (fun _ _ => (Real.rpow_pos_of_pos hY0 _).le)
        (fun p hp => (hP p (mem_filter.mp hp).1).2.le)
  by_contra hn
  have hc : 7 ≤ S.card := by dsimp [S]; omega
  have hcR : (7:ℝ) ≤ S.card := by exact_mod_cast hc
  have hp : Y^(7*a) ≤ (Y^a)^S.card := by
    calc
      _ ≤ Y^(a*(S.card:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hY.le (by nlinarith)
      _ = _ := by rw [Real.rpow_mul hY0.le,Real.rpow_natCast]
  have hθa : θ < 7*a := by linarith
  have hlt : Y^θ < Y^(7*a) := Real.rpow_lt_rpow_of_exponent_lt hY hθa
  exact (not_le_of_gt hlt) (hp.trans (hbase.trans (hprod.trans hdY)))
theorem short_prime_nonunit_card_le_six {Y a θ : ℝ} {d : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd : 0 < d) (hdY : (d : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) :
    (P.filter (fun p => ¬p.Coprime d)).card ≤ 6 := by
  have heq : P.filter (fun p => ¬p.Coprime d) =
      P.filter (fun p => p ∣ d) := by
    apply filter_congr
    intro p hp
    rw [(hP p hp).1.coprime_iff_not_dvd]
    simp
  rw [heq]
  exact short_prime_divisor_card_le_six hY ha hθ hd hdY P hP
end TwinH2.PrimeConditions
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.PrimeConditions
theorem short_prime_unit_mask_norm_le_six {Y a θ : ℝ} {d : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd : 0 < d) (hdY : (d : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ))
    (F : ℕ → ℂ) (hF : ∀ p ∈ P, ‖F p‖ ≤ 1) :
    ‖(∑ p ∈ P,F p) - (∑ p ∈ P.filter (fun p => p.Coprime d),F p)‖ ≤ 6 := by
  have hpart : (∑ p ∈ P,F p) =
      (∑ p ∈ P.filter (fun p => p.Coprime d),F p) +
      (∑ p ∈ P.filter (fun p => ¬p.Coprime d),F p) := by
    simp only [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    by_cases h : p.Coprime d <;> simp [h]
  rw [hpart,add_sub_cancel_left]
  calc
    _ ≤ ∑ p ∈ P.filter (fun p => ¬p.Coprime d),‖F p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P.filter (fun p => ¬p.Coprime d),(1:ℝ) :=
      sum_le_sum (fun p hp => hF p (mem_filter.mp hp).1)
    _ = ((P.filter (fun p => ¬p.Coprime d)).card : ℝ) := by simp
    _ ≤ 6 := by
      exact_mod_cast short_prime_nonunit_card_le_six hY ha hθ hd hdY P hP
end TwinH2.PrimeConditions
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def shortResidueCenter (P : Finset ℕ) (G b : ℕ) : ℝ :=
  betaResidueMass P (fun _ => 1) G G b -
    coprimeMass P (fun _ => 1) G / (G.totient : ℝ)
def shortResidueVariance (P : Finset ℕ) (G : ℕ) : ℝ :=
  ∑ b ∈ betaReducedResidues G, (shortResidueCenter P G b)^2
theorem shortResidueVariance_le_card_sq (P : Finset ℕ) {G : ℕ}
    (hG : 0 < G) : shortResidueVariance P G ≤ (P.card : ℝ)^2 := by
  have hm0 (b : ℕ) : 0 ≤ betaResidueMass P (fun _ => 1) G G b := by
    unfold betaResidueMass
    exact sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hm1 (b : ℕ) : betaResidueMass P (fun _ => 1) G G b ≤ (P.card : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ P, (1 : ℝ) := by
        unfold betaResidueMass
        exact sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
      _ = _ := by simp
  have ht : coprimeMass P (fun _ => 1) G ≤ (P.card : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ P, (1 : ℝ) := by
        unfold coprimeMass
        exact sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
      _ = _ := by simp
  have hid := beta_covariance_identity P (fun _ => 1) (q := G) (r := G) hG
  simp only [Nat.gcd_self, betaCovariance] at hid
  have he : shortResidueVariance P G =
      (∑ b ∈ betaReducedResidues G, (betaResidueMass P (fun _ => 1) G G b)^2) -
        (coprimeMass P (fun _ => 1) G)^2 / (G.totient : ℝ) := by
    simpa only [shortResidueVariance, shortResidueCenter, pow_two] using hid.symm
  rw [he]
  calc
    _ ≤ ∑ b ∈ betaReducedResidues G,
        (betaResidueMass P (fun _ => 1) G G b)^2 := by
      exact sub_le_self _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ ≤ (P.card : ℝ) * ∑ b ∈ betaReducedResidues G,
        betaResidueMass P (fun _ => 1) G G b := by
      rw [mul_sum]
      apply sum_le_sum
      intro b hb
      have := mul_le_mul_of_nonneg_right (hm1 b) (hm0 b)
      simpa only [pow_two] using this
    _ = (P.card : ℝ) * coprimeMass P (fun _ => 1) G := by
      rw [sum_betaResidueMass P (fun _ => 1) hG (dvd_refl G)]
    _ ≤ (P.card : ℝ)^2 := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg P.card)
theorem centered_unit_mask_eq (P : Finset ℕ) {G d : ℕ} (hGd : G ∣ d) (b : ℕ) :
    betaResidueMass P (fun _ => 1) d G b -
        coprimeMass P (fun _ => 1) d / (G.totient : ℝ) =
      shortResidueCenter P G b -
        shortResidueCenter (P.filter (fun n => ¬n.Coprime d)) G b := by
  have hr : betaResidueMass P (fun _ => 1) G G b =
      betaResidueMass P (fun _ => 1) d G b +
      betaResidueMass (P.filter (fun n => ¬n.Coprime d)) (fun _ => 1) G G b := by
    simp only [betaResidueMass, sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    by_cases hnd : n.Coprime d
    · have hnG := hnd.of_dvd_right hGd
      simp only [Nat.Coprime] at hnd hnG ⊢
      by_cases hb : Nat.ModEq G n b <;> simp [hnd, hnG, hb]
    · by_cases hnG : n.Coprime G <;> by_cases hb : Nat.ModEq G n b <;>
        simp [hnd, hnG, hb]
  have ht : coprimeMass P (fun _ => 1) G =
      coprimeMass P (fun _ => 1) d +
      coprimeMass (P.filter (fun n => ¬n.Coprime d)) (fun _ => 1) G := by
    simp only [coprimeMass, sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    by_cases hnd : n.Coprime d
    · have hnG := hnd.of_dvd_right hGd
      simp only [Nat.Coprime] at hnd hnG ⊢
      simp [hnd, hnG]
    · by_cases hnG : n.Coprime G <;> simp [hnd, hnG]
  unfold shortResidueCenter
  rw [hr, ht]
  ring
theorem abs_centered_product_le (x e1 e2 : ℝ) :
    |(x-e1)*(x-e2)| ≤ 2*x^2+e1^2+e2^2 := by
  apply abs_le.mpr
  constructor <;>
    nlinarith [sq_nonneg (x+e1), sq_nonneg (x+e2),
      sq_nonneg ((x-e1)+(x-e2)), sq_nonneg ((x-e1)-(x-e2))]
theorem betaCovariance_le_variance_removed (P : Finset ℕ) {d1 d2 : ℕ}
    (hd1 : 0 < d1) :
    |betaCovariance P (fun _ => 1) d1 d2| ≤
      2*shortResidueVariance P (d1.gcd d2) +
      ((P.filter (fun n => ¬n.Coprime d1)).card : ℝ)^2 +
      ((P.filter (fun n => ¬n.Coprime d2)).card : ℝ)^2 := by
  let G := d1.gcd d2
  have hG : 0 < G := Nat.gcd_pos_of_pos_left d2 hd1
  have he : betaCovariance P (fun _ => 1) d1 d2 =
      ∑ b ∈ betaReducedResidues G,
        (shortResidueCenter P G b -
          shortResidueCenter (P.filter (fun n => ¬n.Coprime d1)) G b) *
        (shortResidueCenter P G b -
          shortResidueCenter (P.filter (fun n => ¬n.Coprime d2)) G b) := by
    unfold betaCovariance
    apply sum_congr rfl
    intro b hb
    rw [centered_unit_mask_eq P (Nat.gcd_dvd_left d1 d2),
      centered_unit_mask_eq P (Nat.gcd_dvd_right d1 d2)]
  rw [he]
  calc
    _ ≤ ∑ b ∈ betaReducedResidues G,
        |(shortResidueCenter P G b -
          shortResidueCenter (P.filter (fun n => ¬n.Coprime d1)) G b) *
        (shortResidueCenter P G b -
          shortResidueCenter (P.filter (fun n => ¬n.Coprime d2)) G b)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ betaReducedResidues G,
        (2*(shortResidueCenter P G b)^2 +
         (shortResidueCenter (P.filter (fun n => ¬n.Coprime d1)) G b)^2 +
         (shortResidueCenter (P.filter (fun n => ¬n.Coprime d2)) G b)^2) :=
      sum_le_sum (fun _ _ => abs_centered_product_le _ _ _)
    _ = 2*shortResidueVariance P G +
        shortResidueVariance (P.filter (fun n => ¬n.Coprime d1)) G +
        shortResidueVariance (P.filter (fun n => ¬n.Coprime d2)) G := by
      simp only [shortResidueVariance, sum_add_distrib, mul_sum]
    _ ≤ _ := by
      have h1 := shortResidueVariance_le_card_sq (P.filter (fun n => ¬n.Coprime d1)) hG
      have h2 := shortResidueVariance_le_card_sq (P.filter (fun n => ¬n.Coprime d2)) hG
      dsimp only [G] at *
      linarith
theorem short_prime_betaCovariance_le {Y a θ : ℝ} {d1 d2 : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hd1Y : (d1 : ℝ) ≤ Y^θ) (hd2Y : (d2 : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) :
    |betaCovariance P (fun _ => 1) d1 d2| ≤
      2*shortResidueVariance P (d1.gcd d2) + 72 := by
  have h1 := TwinH2.PrimeConditions.short_prime_nonunit_card_le_six
    hY ha hθ hd1 hd1Y P hP
  have h2 := TwinH2.PrimeConditions.short_prime_nonunit_card_le_six
    hY ha hθ hd2 hd2Y P hP
  have h1R : ((P.filter (fun n => ¬n.Coprime d1)).card : ℝ) ≤ 6 := by exact_mod_cast h1
  have h2R : ((P.filter (fun n => ¬n.Coprime d2)).card : ℝ) ≤ 6 := by exact_mod_cast h2
  have hn1 : (0:ℝ) ≤ (P.filter (fun n => ¬n.Coprime d1)).card := Nat.cast_nonneg _
  have hn2 : (0:ℝ) ≤ (P.filter (fun n => ¬n.Coprime d2)).card := Nat.cast_nonneg _
  have hb := betaCovariance_le_variance_removed P hd1 (d2 := d2)
  nlinarith
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
namespace TwinH2.Linnik
def finitePrimeCharacterSum (P : Finset ℕ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ P, χ (p : ZMod q)
def nonprincipalCharacterEnergy (P : Finset ℕ) (q : ℕ) [NeZero q] : ℝ :=
  (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
    ‖finitePrimeCharacterSum P q χ‖^2) / (q.totient : ℝ)
def primitiveDivisorCharacterEnergy (P : Finset ℕ) (q : ℕ) : ℝ :=
  (∑ d ∈ q.divisors, ∑ χ ∈ (primitiveCharacters d).erase 1,
    ‖finitePrimeCharacterSum P d χ‖^2) / (q.totient : ℝ)
theorem changeLevel_nat_full_mask {d q : ℕ} (hdq : d ∣ q)
    (χ : DirichletCharacter ℂ d) (n : ℕ) :
    DirichletCharacter.changeLevel hdq χ (n : ZMod q) =
      if n.Coprime q then χ (n : ZMod d) else 0 := by
  by_cases hnq : n.Coprime q
  · rw [if_pos hnq]
    have hh := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hdq
      (Nat.isCoprime_iff_coprime.mpr hnq)
    simpa only [Int.cast_natCast] using hh
  · rw [if_neg hnq]
    exact (DirichletCharacter.changeLevel hdq χ).map_nonunit
      (by simpa only [ZMod.isUnit_iff_coprime] using hnq)
theorem finite_character_sum_eq_primitive_mask (P : Finset ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    finitePrimeCharacterSum P q χ =
      ∑ p ∈ P.filter (fun p => p.Coprime q),
        χ.primitiveCharacter (p : ZMod χ.conductor) := by
  unfold finitePrimeCharacterSum
  conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
  simp only [changeLevel_nat_full_mask, sum_filter]
theorem short_prime_primitive_sum_difference {Y a θ : ℝ} {q : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hq : 0 < q) (hqY : (q : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ))
    (χ : DirichletCharacter ℂ q) :
    ‖finitePrimeCharacterSum P q χ -
      finitePrimeCharacterSum P χ.conductor χ.primitiveCharacter‖ ≤ 6 := by
  rw [finite_character_sum_eq_primitive_mask]
  unfold finitePrimeCharacterSum
  rw [norm_sub_rev]
  exact TwinH2.PrimeConditions.short_prime_unit_mask_norm_le_six
    hY ha hθ hq hqY P hP
    (fun p => χ.primitiveCharacter (p : ZMod χ.conductor))
    (fun p hp => χ.primitiveCharacter.norm_le_one _)
theorem norm_sq_le_primitive_plus (z w : ℂ) (h : ‖z-w‖ ≤ 6) :
    ‖z‖^2 ≤ 2*‖w‖^2+72 := by
  have hz : ‖z‖ ≤ ‖w‖+6 := by
    calc
      ‖z‖ = ‖(z-w)+w‖ := by congr 1; ring
      _ ≤ ‖z-w‖+‖w‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hs := mul_self_le_mul_self (norm_nonneg z) hz
  nlinarith [sq_nonneg (‖w‖-6)]
theorem short_prime_nonprincipal_energy_le {Y a θ : ℝ} {q : ℕ} [NeZero q]
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hqY : (q : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) :
    nonprincipalCharacterEnergy P q ≤ 2*primitiveDivisorCharacterEnergy P q+72 := by
  let F := fun (d : ℕ) (χ : DirichletCharacter ℂ d) =>
    ‖finitePrimeCharacterSum P d χ‖^2
  have hsum :
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖finitePrimeCharacterSum P q χ‖^2) ≤
      2*(∑ d ∈ q.divisors, ∑ χ ∈ (primitiveCharacters d).erase 1,
        ‖finitePrimeCharacterSum P d χ‖^2) + 72*(q.totient : ℝ) := by
    calc
      _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          (2*F χ.conductor χ.primitiveCharacter+72) := by
        apply sum_le_sum
        intro χ hχ
        exact norm_sq_le_primitive_plus _ _
          (short_prime_primitive_sum_difference hY ha hθ (NeZero.pos q) hqY P hP χ)
      _ = 2*(∑ d ∈ q.divisors, ∑ χ ∈ (primitiveCharacters d).erase 1,
          ‖finitePrimeCharacterSum P d χ‖^2) +
          72*((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        rw [BombieriVinogradov.DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors F]
        dsimp only [F]
        ring
      _ ≤ _ := by
        have hc := BombieriVinogradov.DirichletCharacter.card_nonprincipal_add_one_eq_totient (N := q)
        have hcR : ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) ≤ (q.totient : ℝ) := by
          exact_mod_cast (by omega : (univ.erase (1 : DirichletCharacter ℂ q)).card ≤ q.totient)
        linarith
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  unfold nonprincipalCharacterEnergy primitiveDivisorCharacterEnergy
  calc
    _ ≤ (2*(∑ d ∈ q.divisors, ∑ χ ∈ (primitiveCharacters d).erase 1,
        ‖finitePrimeCharacterSum P d χ‖^2) + 72*(q.totient : ℝ))/(q.totient : ℝ) :=
      div_le_div_of_nonneg_right hsum hφ.le
    _ = _ := by field_simp
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem nat_character_pair_orthogonality {q : ℕ} [NeZero q] (n1 n2 : ℕ) :
    (∑ χ : DirichletCharacter ℂ q,
      star (χ (n1 : ZMod q)) * χ (n2 : ZMod q)) =
      if WCompatible q q n1 n2 then (q.totient : ℂ) else 0 := by
  by_cases hn1 : n1.Coprime q
  · let u : (ZMod q)ˣ := ZMod.unitOfCoprime n1 hn1
    have hu : (u : ZMod q) = (n1 : ZMod q) := rfl
    have hs (χ : DirichletCharacter ℂ q) :
        star (χ (n1 : ZMod q)) = χ ((n1 : ZMod q)⁻¹) := by
      simpa only [hu] using star_character_apply_unit χ u
    simp_rw [hs]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
      ((ZMod.isUnit_iff_coprime n1 q).mpr hn1)]
    have he : WCompatible q q n1 n2 ↔ (n1 : ZMod q) = (n2 : ZMod q) := by
      constructor
      · intro h
        apply (ZMod.natCast_eq_natCast_iff n1 n2 q).mpr
        simpa only [Nat.gcd_self] using h.2.2
      · intro h
        have hn2 : n2.Coprime q := (ZMod.isUnit_iff_coprime n2 q).mp
          (h ▸ (ZMod.isUnit_iff_coprime n1 q).mpr hn1)
        exact ⟨hn1, hn2, by
          simpa only [Nat.gcd_self] using (ZMod.natCast_eq_natCast_iff n1 n2 q).mp h⟩
    simp only [he]
  · have hz (χ : DirichletCharacter ℂ q) : χ (n1 : ZMod q) = 0 :=
      χ.map_nonunit (by simpa only [ZMod.isUnit_iff_coprime] using hn1)
    have hc : ¬WCompatible q q n1 n2 := fun h => hn1 h.1
    simp only [hz, star_zero, zero_mul, sum_const_zero, if_neg hc]
theorem finite_prime_character_parseval (P : Finset ℕ) {q : ℕ} [NeZero q] :
    (∑ χ : DirichletCharacter ℂ q, ‖finitePrimeCharacterSum P q χ‖^2) =
      (q.totient : ℝ) * ∑ b ∈ betaReducedResidues q,
        (betaResidueMass P (fun _ => 1) q q b)^2 := by
  have hC :
      (∑ χ : DirichletCharacter ℂ q,
        star (finitePrimeCharacterSum P q χ) * finitePrimeCharacterSum P q χ) =
      (q.totient : ℂ) * ∑ b ∈ betaReducedResidues q,
        (betaResidueMass P (fun _ => 1) q q b : ℂ)^2 := by
    calc
      _ = ∑ n1 ∈ P, ∑ n2 ∈ P, ∑ χ : DirichletCharacter ℂ q,
          star (χ (n1 : ZMod q)) * χ (n2 : ZMod q) := by
        simp only [finitePrimeCharacterSum, star_sum, sum_mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro n1 hn1
        rw [sum_comm]
      _ = ∑ n1 ∈ P, ∑ n2 ∈ P,
          if WCompatible q q n1 n2 then (q.totient : ℂ) else 0 := by
        simp_rw [nat_character_pair_orthogonality]
      _ = (q.totient : ℂ) * ∑ n1 ∈ P, ∑ n2 ∈ P,
          if WCompatible q q n1 n2 then (1 : ℂ) else 0 := by
        simp_rw [mul_sum]
        apply sum_congr rfl
        intro n1 hn1
        apply sum_congr rfl
        intro n2 hn2
        split_ifs <;> simp
      _ = _ := by
        congr 1
        have hr := compatible_beta_sum_eq_residue_products P (fun _ => 1)
          (q := q) (r := q) (NeZero.pos q)
        have hrC := congrArg Complex.ofReal hr
        push_cast at hrC
        simpa only [Nat.gcd_self, one_mul, pow_two, apply_ite,
          Complex.ofReal_one, Complex.ofReal_zero] using hrC
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self, RCLike.star_def] using hC
theorem finite_prime_character_principal (P : Finset ℕ) (q : ℕ) :
    finitePrimeCharacterSum P q 1 = (coprimeMass P (fun _ => 1) q : ℂ) := by
  unfold finitePrimeCharacterSum coprimeMass
  push_cast
  apply sum_congr rfl
  intro p hp
  rw [BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator]
  split_ifs <;> simp
theorem shortResidueVariance_eq_character_energy (P : Finset ℕ)
    {q : ℕ} [NeZero q] :
    shortResidueVariance P q = nonprincipalCharacterEnergy P q := by
  classical
  letI : DecidableEq (DirichletCharacter ℂ q) := fun x y => FunLike.toDecidableEq x y
  have h1 : ‖finitePrimeCharacterSum P q 1‖^2 =
      (coprimeMass P (fun _ => 1) q)^2 := by
    rw [finite_prime_character_principal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs := sum_erase_add (univ : Finset (DirichletCharacter ℂ q))
    (fun χ => ‖finitePrimeCharacterSum P q χ‖^2)
    (mem_univ (1 : DirichletCharacter ℂ q))
  rw [h1, finite_prime_character_parseval] at hs
  have hid := beta_covariance_identity P (fun _ => 1) (q := q) (r := q) (NeZero.pos q)
  simp only [Nat.gcd_self, betaCovariance] at hid
  have he : shortResidueVariance P q =
      (∑ b ∈ betaReducedResidues q, (betaResidueMass P (fun _ => 1) q q b)^2) -
        (coprimeMass P (fun _ => 1) q)^2 / (q.totient : ℝ) := by
    simpa only [shortResidueVariance, shortResidueCenter, pow_two] using hid.symm
  have hφ : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  unfold nonprincipalCharacterEnergy
  rw [he]
  apply (eq_div_iff hφ).mpr
  field_simp
  simpa only [mul_comm] using (eq_sub_of_add_eq hs).symm
theorem short_prime_betaCovariance_le_primitive {Y a θ : ℝ} {d1 d2 : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hd1Y : (d1 : ℝ) ≤ Y^θ) (hd2Y : (d2 : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) :
    |betaCovariance P (fun _ => 1) d1 d2| ≤
      4*primitiveDivisorCharacterEnergy P (d1.gcd d2)+216 := by
  letI : NeZero (d1.gcd d2) := ⟨(Nat.gcd_pos_of_pos_left d2 hd1).ne'⟩
  have hGle : ((d1.gcd d2 : ℕ) : ℝ) ≤ (d1 : ℝ) := by
    exact_mod_cast Nat.gcd_le_left d2 hd1
  have hGY : ((d1.gcd d2 : ℕ) : ℝ) ≤ Y^θ := hGle.trans hd1Y
  have hc := short_prime_betaCovariance_le hY ha hθ hd1 hd2 hd1Y hd2Y P hP
  rw [shortResidueVariance_eq_character_energy] at hc
  have he := short_prime_nonprincipal_energy_le hY ha hθ hGY P hP
  linarith
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem unitCenteredZeroMode_expand (M : ℝ) (d1 d2 n1 n2 : ℕ) :
    unitCenteredZeroMode M d1 d2 n1 n2 =
      (M*dyadicCutoffMass/(d1.lcm d2 : ℝ))*
      ((if WCompatible d1 d2 n1 n2 then (1 : ℝ) else 0) -
       (if n1.Coprime d1 then (1 : ℝ) else 0)*
         (if n2.Coprime d2 then (1 : ℝ) else 0)/((d1.gcd d2).totient : ℝ)) := by
  unfold unitCenteredZeroMode centeredZeroMode WCompatible
  by_cases h1 : n1.Coprime d1 <;> by_cases h2 : n2.Coprime d2 <;>
    by_cases h3 : Nat.ModEq (d1.gcd d2) n1 n2
  all_goals
    simp only [Nat.Coprime] at h1 h2 ⊢
    simp [h1,h2,h3]
theorem sum_unitCenteredZeroMode_eq_covariance (P : Finset ℕ) (M : ℝ)
    {d1 d2 : ℕ} (hd1 : 0 < d1) :
    (∑ n1 ∈ P, ∑ n2 ∈ P, unitCenteredZeroMode M d1 d2 n1 n2) =
      (M*dyadicCutoffMass/(d1.lcm d2 : ℝ))*betaCovariance P (fun _ => 1) d1 d2 := by
  have hc := compatible_beta_sum_eq_residue_products P (fun _ => 1)
    (q := d1) (r := d2) hd1
  simp only [mul_one] at hc
  calc
    _ = (M*dyadicCutoffMass/(d1.lcm d2 : ℝ))*
        ((∑ n1 ∈ P, ∑ n2 ∈ P, if WCompatible d1 d2 n1 n2 then (1 : ℝ) else 0) -
          coprimeMass P (fun _ => 1) d1 * coprimeMass P (fun _ => 1) d2 /
            ((d1.gcd d2).totient : ℝ)) := by
      simp only [unitCenteredZeroMode_expand, coprimeMass, mul_sub, mul_sum,
        sum_sub_distrib, sum_div, sum_mul]
      congr 1
      exact sum_comm
    _ = _ := by
      rw [hc, beta_covariance_identity P (fun _ => 1) hd1]
theorem short_prime_unitCenteredZeroMode_sum_le {Y a θ : ℝ} {d1 d2 : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hd1Y : (d1 : ℝ) ≤ Y^θ) (hd2Y : (d2 : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) (M : ℝ) :
    |∑ n1 ∈ P, ∑ n2 ∈ P, unitCenteredZeroMode M d1 d2 n1 n2| ≤
      |M*dyadicCutoffMass/(d1.lcm d2 : ℝ)| *
        (4*primitiveDivisorCharacterEnergy P (d1.gcd d2)+216) := by
  rw [sum_unitCenteredZeroMode_eq_covariance P M hd1, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (short_prime_betaCovariance_le_primitive hY ha hθ hd1 hd2 hd1Y hd2Y P hP)
    (abs_nonneg _)
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
def commonHarmonic (S : ℕ) : ℝ := ∑ r ∈ Icc 1 S, 1/(r : ℝ)
theorem commonHarmonic_nonneg (S : ℕ) : 0 ≤ commonHarmonic S := by
  exact sum_nonneg (fun _ _ => by positivity)
theorem sum_one_div_multiples_eq (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) =
      commonHarmonic (S/h)/(h : ℝ) := by
  rw [← sum_filter]
  symm
  rw [commonHarmonic, sum_div]
  refine sum_bij (fun k _ => h*k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_filter, mem_Icc]
    have hk' := mem_Icc.mp hk
    exact ⟨⟨Nat.mul_pos hh hk'.1,
      (Nat.mul_le_mul_left h hk'.2).trans (Nat.mul_div_le S h)⟩,
      dvd_mul_right h k⟩
  · intro k1 hk1 k2 hk2 he
    exact Nat.eq_of_mul_eq_mul_left hh he
  · intro r hr
    rw [mem_filter, mem_Icc] at hr
    refine ⟨r/h, ?_, Nat.mul_div_cancel' hr.2⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hr.2) hh,
      Nat.div_le_div_right hr.1.2⟩
  · intro k hk
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
theorem sum_one_div_multiples_le (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) ≤
      commonHarmonic S/(h : ℝ) := by
  rw [sum_one_div_multiples_eq S h hh]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold commonHarmonic
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self S h))
  intro r hr hnot
  positivity
theorem common_lcm_weight {q r1 r2 : ℕ}
    (hq : 0 < q) (hr1 : 0 < r1) (hr2 : 0 < r2) :
    (q : ℝ)/((q*r1).lcm (q*r2) : ℝ) =
      (r1.gcd r2 : ℝ)/((r1 : ℝ)*r2) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hr10 : (r1 : ℝ) ≠ 0 := by positivity
  have hr20 : (r2 : ℝ) ≠ 0 := by positivity
  have hl0 : (r1.lcm r2 : ℝ) ≠ 0 := by
    exact_mod_cast Nat.lcm_ne_zero hr1.ne' hr2.ne'
  have hm : (r1.gcd r2 : ℝ)*(r1.lcm r2 : ℝ) = (r1 : ℝ)*r2 := by
    exact_mod_cast Nat.gcd_mul_lcm r1 r2
  rw [Nat.lcm_mul_left]
  push_cast
  field_simp
  nlinarith [hm]
theorem common_gcd_pair_weight_le (q S : ℕ) (hq : 0 < q)
    (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) :
    (∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
      ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) ≤
      (commonHarmonic S)^2 * ∑ h ∈ Icc 1 S, E (q*h)/(h : ℝ) := by
  have hpoint (r1 r2 : ℕ) (hr1 : r1 ∈ Icc 1 S) (hr2 : r2 ∈ Icc 1 S) :
      ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2)) ≤
      ∑ h ∈ Icc 1 S, if h ∣ r1 ∧ h ∣ r2 then
        (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
    have hp1 : 0 < r1 := (mem_Icc.mp hr1).1
    have hp2 : 0 < r2 := (mem_Icc.mp hr2).1
    have hg : r1.gcd r2 ∈ Icc 1 S := mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left r2 hp1,
        (Nat.gcd_le_left r2 hp1).trans (mem_Icc.mp hr1).2⟩
    have hs := single_le_sum (s := Icc 1 S)
      (f := fun h => if h ∣ r1 ∧ h ∣ r2 then
        (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0)
      (fun h hh => by have he := hE (q*h); split_ifs <;> positivity) hg
    rw [if_pos ⟨Nat.gcd_dvd_left r1 r2, Nat.gcd_dvd_right r1 r2⟩] at hs
    rw [common_lcm_weight hq hp1 hp2, Nat.gcd_mul_left]
    calc
      _ = (r1.gcd r2 : ℝ)*E (q*(r1.gcd r2))/((r1 : ℝ)*r2) := by ring
      _ ≤ _ := hs
  calc
    _ ≤ ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S, ∑ h ∈ Icc 1 S,
        if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
      exact sum_le_sum (fun r1 hr1 => sum_le_sum (fun r2 hr2 => hpoint r1 r2 hr1 hr2))
    _ = ∑ h ∈ Icc 1 S, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
        if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
      calc
        _ = ∑ r1 ∈ Icc 1 S, ∑ h ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
            if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
          apply sum_congr rfl
          intro r1 hr1
          exact sum_comm
        _ = _ := sum_comm
    _ = ∑ h ∈ Icc 1 S, (h : ℝ)*E (q*h)*
        (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0)^2 := by
      apply sum_congr rfl
      intro h hh
      rw [pow_two, sum_mul_sum]
      simp only [mul_sum]
      apply sum_congr rfl
      intro r1 hr1
      apply sum_congr rfl
      intro r2 hr2
      by_cases h1 : h ∣ r1 <;> by_cases h2 : h ∣ r2 <;>
        simp only [h1, h2, true_and, false_and, and_false, if_true, if_false,
          mul_zero, zero_mul, div_eq_mul_inv, mul_inv_rev] <;> ring
    _ ≤ ∑ h ∈ Icc 1 S, (h : ℝ)*E (q*h)*(commonHarmonic S/(h : ℝ))^2 := by
      apply sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (hE _))
      have hnon : 0 ≤ ∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0 := by
        exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
      simpa only [pow_two] using mul_self_le_mul_self hnon
        (sum_one_div_multiples_le S h (mem_Icc.mp hh).1)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro h hh
      have hh0 : (h : ℝ) ≠ 0 := by
        have hp : 0 < h := (mem_Icc.mp hh).1
        exact_mod_cast hp.ne'
      field_simp <;> ring
theorem common_gcd_lcm_sum_le (R S : ℕ) (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) :
    (∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
      ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) ≤
      (1+Real.log (S : ℝ))^2 *
        ∑ h ∈ Icc 1 S, (1/(h : ℝ))*∑ q ∈ Icc 1 R, E (q*h) := by
  have hH := BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log S
  have hH2 : (commonHarmonic S)^2 ≤ (1+Real.log (S : ℝ))^2 := by
    simpa only [commonHarmonic, pow_two] using
      mul_self_le_mul_self (commonHarmonic_nonneg S) hH
  calc
    _ ≤ ∑ q ∈ Icc 1 R, (commonHarmonic S)^2 *
        ∑ h ∈ Icc 1 S, E (q*h)/(h : ℝ) :=
      sum_le_sum (fun q hq => common_gcd_pair_weight_le q S (mem_Icc.mp hq).1 E hE)
    _ = (commonHarmonic S)^2 *
        ∑ h ∈ Icc 1 S, (1/(h : ℝ))*∑ q ∈ Icc 1 R, E (q*h) := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro h hh
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hH2 (by
      exact sum_nonneg (fun h hh => mul_nonneg (by positivity)
        (sum_nonneg (fun q hq => hE _))))
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem primitiveDivisorCharacterEnergy_nonneg (P : Finset ℕ) (q : ℕ) :
    0 ≤ primitiveDivisorCharacterEnergy P q := by
  unfold primitiveDivisorCharacterEnergy
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
def weightedCenteredZeroMode (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) : ℂ :=
  ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
    if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
      (q : ℂ)*(g r1*star (g r2))*
        ((∑ n1 ∈ P, ∑ n2 ∈ P,
          unitCenteredZeroMode M (q*r1) (q*r2) n1 n2) : ℂ)
    else 0
theorem weightedCenteredZeroMode_le {Y a θ M : ℝ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128) (hM : 0 < M)
    (P D : Finset ℕ) (R S : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ))
    (hD : ∀ d ∈ D, (d : ℝ) ≤ Y^θ)
    (g : ℕ → ℂ) (hg : ∀ r ∈ Icc 1 S, ‖g r‖ ≤ 1)
    (keep : ℕ → ℕ → ℕ → Prop) :
    ‖weightedCenteredZeroMode P D R S g keep M‖ ≤
      M*|dyadicCutoffMass| *(1+Real.log (S : ℝ))^2 *
        ∑ h ∈ Icc 1 S, (1/(h : ℝ))*∑ q ∈ Icc 1 R,
          (4*primitiveDivisorCharacterEnergy P (q*h)+216) := by
  let E : ℕ → ℝ := fun d => 4*primitiveDivisorCharacterEnergy P d+216
  have hE (d : ℕ) : 0 ≤ E d := by
    have hp := primitiveDivisorCharacterEnergy_nonneg P d
    dsimp only [E]
    positivity
  let K : ℝ := M*|dyadicCutoffMass|
  have hK : 0 ≤ K := mul_nonneg hM.le (abs_nonneg _)
  have hpoint (q r1 r2 : ℕ) (hq : q ∈ Icc 1 R)
      (hr1 : r1 ∈ Icc 1 S) (hr2 : r2 ∈ Icc 1 S) :
      ‖if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
          (q : ℂ)*(g r1*star (g r2))*
            ((∑ n1 ∈ P, ∑ n2 ∈ P,
              unitCenteredZeroMode M (q*r1) (q*r2) n1 n2) : ℂ)
        else 0‖ ≤
      K*(((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) := by
    by_cases hc : q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2
    · rw [if_pos hc]
      have hq0 : 0 < q := (mem_Icc.mp hq).1
      have hr10 : 0 < r1 := (mem_Icc.mp hr1).1
      have hr20 : 0 < r2 := (mem_Icc.mp hr2).1
      have hz := short_prime_unitCenteredZeroMode_sum_le hY ha hθ
        (Nat.mul_pos hq0 hr10) (Nat.mul_pos hq0 hr20)
        (hD _ hc.1) (hD _ hc.2.1) P hP M
      have hl0 : (0:ℝ) ≤ ((q*r1).lcm (q*r2) : ℝ) := Nat.cast_nonneg _
      rw [abs_div, abs_mul, abs_of_pos hM,abs_of_nonneg hl0] at hz
      have hgg : ‖g r1*star (g r2)‖ ≤ 1 := by
        rw [norm_mul, norm_star]
        have hh := mul_le_mul (hg r1 hr1) (hg r2 hr2)
          (norm_nonneg (g r2)) (by norm_num : (0:ℝ) ≤ 1)
        simpa only [one_mul] using hh
      calc
        _ = (q : ℝ)*‖g r1*star (g r2)‖*
            |∑ n1 ∈ P, ∑ n2 ∈ P, unitCenteredZeroMode M (q*r1) (q*r2) n1 n2| := by
          simp only [norm_mul, Complex.norm_natCast, ← Complex.ofReal_sum,
            Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (q : ℝ)*
            |∑ n1 ∈ P, ∑ n2 ∈ P, unitCenteredZeroMode M (q*r1) (q*r2) n1 n2| := by
          have hh := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgg (Nat.cast_nonneg q))
            (abs_nonneg (∑ n1 ∈ P, ∑ n2 ∈ P,
              unitCenteredZeroMode M (q*r1) (q*r2) n1 n2))
          simpa only [mul_one] using hh
        _ ≤ (q : ℝ)*(K/((q*r1).lcm (q*r2) : ℝ)*E ((q*r1).gcd (q*r2))) :=
          mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg q)
        _ = _ := by ring
    · rw [if_neg hc, norm_zero]
      exact mul_nonneg hK (mul_nonneg (by positivity) (hE _))
  unfold weightedCenteredZeroMode
  calc
    _ ≤ ∑ q ∈ Icc 1 R,
        ‖∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
          if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
            (q : ℂ)*(g r1*star (g r2))*
              ((∑ n1 ∈ P, ∑ n2 ∈ P,
                unitCenteredZeroMode M (q*r1) (q*r2) n1 n2) : ℂ)
          else 0‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
        K*(((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) := by
      apply sum_le_sum
      intro q hq
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro r1 hr1
      refine (norm_sum_le _ _).trans ?_
      exact sum_le_sum (fun r2 hr2 => hpoint q r1 r2 hq hr1 hr2)
    _ = K*(∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
        ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) := by
      simp only [mul_sum]
    _ ≤ K*((1+Real.log (S : ℝ))^2 *
        ∑ h ∈ Icc 1 S, (1/(h : ℝ))*∑ q ∈ Icc 1 R, E (q*h)) :=
      mul_le_mul_of_nonneg_left (common_gcd_lcm_sum_le R S E hE) hK
    _ = _ := by dsimp only [K,E]; ring
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical ComplexConjugate
open TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem sum_two_products_by_factors (P S : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ t1 ∈ P.product S, ∑ t2 ∈ P.product S, f t1.1 t1.2 t2.1 t2.2) =
      ∑ r1 ∈ S, ∑ r2 ∈ S, ∑ n1 ∈ P, ∑ n2 ∈ P, f n1 r1 n2 r2 := by
  calc
    _ = ∑ n1 ∈ P, ∑ r1 ∈ S, ∑ t2 ∈ P.product S, f n1 r1 t2.1 t2.2 :=
      sum_product' P S (fun n1 r1 => ∑ t2 ∈ P.product S, f n1 r1 t2.1 t2.2)
    _ = ∑ n1 ∈ P, ∑ r1 ∈ S, ∑ n2 ∈ P, ∑ r2 ∈ S, f n1 r1 n2 r2 :=
      sum_congr rfl fun n1 _ => sum_congr rfl fun r1 _ => sum_product' P S (f n1 r1)
    _ = ∑ r1 ∈ S, ∑ n1 ∈ P, ∑ n2 ∈ P, ∑ r2 ∈ S, f n1 r1 n2 r2 := sum_comm
    _ = ∑ r1 ∈ S, ∑ n1 ∈ P, ∑ r2 ∈ S, ∑ n2 ∈ P, f n1 r1 n2 r2 :=
      sum_congr rfl fun r1 _ => sum_congr rfl fun n1 _ => sum_comm
    _ = _ := sum_congr rfl fun r1 _ => sum_comm
theorem commonWeightedPairSum_eq_product_sum (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    commonWeightedPairSum P D R S g (fun _ _ _ => True) F =
      ∑ q ∈ Icc 1 R, ∑ t1 ∈ P.product (Icc 1 S), ∑ t2 ∈ P.product (Icc 1 S),
        if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
          (q:ℂ)*(g t1.2*conj (g t2.2))*(F (q*t1.2) (q*t2.2) t1.1 t2.1:ℂ)
        else 0 := by
  simp only [commonWeightedPairSum, and_true]
  apply sum_congr rfl
  intro q hq
  rw [sum_two_products_by_factors P (Icc 1 S) (fun n1 r1 n2 r2 =>
    if q*r1 ∈ D ∧ q*r2 ∈ D then
      (q:ℂ)*(g r1*conj (g r2))*(F (q*r1) (q*r2) n1 n2:ℂ) else 0)]
  apply sum_congr rfl
  intro r1 hr1
  apply sum_congr rfl
  intro r2 hr2
  by_cases hc : q*r1 ∈ D ∧ q*r2 ∈ D
  · simp only [if_pos hc,Complex.ofReal_sum,mul_sum] <;> rfl
  · simp only [if_neg hc,sum_const_zero]
theorem smoothWeightedBlockEnergy_eq_commonPairSum (P D : Finset ℕ)
    (R S : ℕ) (g : ℕ → ℂ) (M : ℝ) :
    smoothWeightedBlockEnergy P D (R:ℝ) (S:ℝ) g M =
      (commonWeightedPairSum P D R S g (fun _ _ _ => True) (smoothPairCorrelation M)).re := by
  rw [smoothWeightedBlockEnergy_eq_correlations,commonWeightedPairSum_eq_product_sum]
  simp only [factorRange,Nat.floor_natCast,smoothPairCorrelation]
theorem commonWeightedPairSum_three_terms (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) :
    commonWeightedPairSum P D R S g keep (smoothPairCorrelation M) =
      commonWeightedPairSum P D R S g keep (unitCenteredZeroMode M) +
      commonWeightedPairSum P D R S g keep (nonzeroPairContribution M) +
      commonWeightedPairSum P D R S g keep (principalPairRemainder M) := by
  have he : smoothPairCorrelation M = fun d1 d2 n1 n2 =>
      unitCenteredZeroMode M d1 d2 n1 n2 + nonzeroPairContribution M d1 d2 n1 n2 +
        principalPairRemainder M d1 d2 n1 n2 := by
    funext d1 d2 n1 n2
    unfold principalPairRemainder
    ring
  rw [he,commonWeightedPairSum_add,commonWeightedPairSum_add]
theorem weightedCenteredZeroMode_eq_commonPairSum (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) :
    weightedCenteredZeroMode P D R S g keep M =
      commonWeightedPairSum P D R S g keep (unitCenteredZeroMode M) := rfl
theorem smoothWeightedBlockEnergy_three_terms (P D : Finset ℕ)
    (R S : ℕ) (g : ℕ → ℂ) (M : ℝ) :
    smoothWeightedBlockEnergy P D (R:ℝ) (S:ℝ) g M =
      (weightedCenteredZeroMode P D R S g (fun _ _ _ => True) M).re +
      (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution M)).re +
      (commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder M)).re := by
  rw [smoothWeightedBlockEnergy_eq_commonPairSum,commonWeightedPairSum_three_terms,
    ← weightedCenteredZeroMode_eq_commonPairSum]
  simp only [Complex.add_re]
end TwinH2.Linnik
end
end
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
theorem complexCauchySchwarz {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * star (y i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖y i‖ ^ 2) := by
  calc
    ‖∑ i ∈ s, x i * star (y i)‖ ≤ ∑ i ∈ s, ‖x i * star (y i)‖ :=
      norm_sum_le s _
    _ = ∑ i ∈ s, ‖x i‖ * ‖y i‖ := by simp only [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖y i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖x i‖) (fun i => ‖y i‖)
theorem largeSieveDuality_primalToDual {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (A : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hPrimal : ∀ a : κ → ℂ,
      ∑ i ∈ s, ‖∑ j ∈ t, A i j * a j‖ ^ 2 ≤ C * ∑ j ∈ t, ‖a j‖ ^ 2) :
    ∀ b : ι → ℂ,
      ∑ j ∈ t, ‖∑ i ∈ s, star (A i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  intro b
  let bStar : κ → ℂ := fun j => ∑ i ∈ s, star (A i j) * b i
  let AAb : ι → ℂ := fun i => ∑ j ∈ t, A i j * bStar j
  have hsquare : (∑ j ∈ t, ‖bStar j‖ ^ 2) =
      ‖∑ i ∈ s, b i * star (AAb i)‖ := by
    have hnonneg : 0 ≤ (∑ j ∈ t, ‖bStar j‖ ^ 2 : ℝ) :=
      Finset.sum_nonneg (fun j hj => sq_nonneg _)
    symm
    calc
      ‖∑ i ∈ s, b i * star (AAb i)‖
          = ‖∑ i ∈ s, ∑ j ∈ t, b i * star (A i j) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            calc
              b i * star (∑ j ∈ t, A i j * bStar j)
                  = b i * (∑ j ∈ t, star (A i j) * star (bStar j)) := by
                    congr 1
                    exact (map_sum (starRingEnd ℂ) (fun j => A i j * bStar j) t).trans
                      (Finset.sum_congr rfl (fun j hj =>
                        map_mul (starRingEnd ℂ) (A i j) (bStar j)))
              _ = ∑ j ∈ t, b i * (star (A i j) * star (bStar j)) := by
                    rw [Finset.mul_sum]
              _ = ∑ j ∈ t, b i * star (A i j) * star (bStar j) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [← mul_assoc]
      _ = ‖∑ j ∈ t, ∑ i ∈ s, b i * star (A i j) * star (bStar j)‖ := by
            congr 1
            rw [Finset.sum_comm]
      _ = ‖∑ j ∈ t, (∑ i ∈ s, b i * star (A i j)) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Finset.sum_mul]
      _ = ‖∑ j ∈ t, (∑ i ∈ s, star (A i j) * b i) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            simp [mul_comm]
      _ = ‖∑ j ∈ t, bStar j * star (bStar j)‖ := rfl
      _ = ‖((∑ j ∈ t, ‖bStar j‖ ^ 2 : ℝ) : ℂ)‖ := by
            congr 1
            rw [Complex.ofReal_sum]
            apply Finset.sum_congr rfl
            intro j hj
            exact (Complex.mul_conj (bStar j)).trans (by rw [Complex.normSq_eq_norm_sq])
      _ = ∑ j ∈ t, ‖bStar j‖ ^ 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hcs : ‖∑ i ∈ s, b i * star (AAb i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖AAb i‖ ^ 2) := by
    exact complexCauchySchwarz s b AAb
  have hnorm : (∑ i ∈ s, ‖AAb i‖ ^ 2) ≤ C * ∑ j ∈ t, ‖bStar j‖ ^ 2 := by
    simpa [AAb] using hPrimal bStar
  have hchain : (∑ j ∈ t, ‖bStar j‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (C * ∑ j ∈ t, ‖bStar j‖ ^ 2) := by
    calc
      (∑ j ∈ t, ‖bStar j‖ ^ 2) = ‖∑ i ∈ s, b i * star (AAb i)‖ := hsquare
      _ ≤
          Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖AAb i‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (C * ∑ j ∈ t, ‖bStar j‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            exact Real.sqrt_le_sqrt hnorm
  by_cases hD0 : (∑ j ∈ t, ‖bStar j‖ ^ 2) = 0
  · rw [hD0]
    exact mul_nonneg hC (Finset.sum_nonneg (fun i hi => sq_nonneg _))
  · have hDpos : 0 < (∑ j ∈ t, ‖bStar j‖ ^ 2) :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun j hj => sq_nonneg _)) (Ne.symm hD0)
    have hS : 0 ≤ ∑ i ∈ s, ‖b i‖ ^ 2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
    have hCD : 0 ≤ C * ∑ j ∈ t, ‖bStar j‖ ^ 2 :=
      mul_nonneg hC (Finset.sum_nonneg (fun j hj => sq_nonneg _))
    have hsq2 := pow_le_pow_left₀ hDpos.le hchain 2
    rw [mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hCD] at hsq2
    nlinarith
theorem largeSieveDuality {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (A : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ a : κ → ℂ, ∑ i ∈ s, ‖∑ j ∈ t, A i j * a j‖ ^ 2 ≤ C * ∑ j ∈ t, ‖a j‖ ^ 2) ↔
      (∀ b : ι → ℂ, ∑ j ∈ t, ‖∑ i ∈ s, star (A i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ s, ‖b i‖ ^ 2) := by
  constructor
  · exact largeSieveDuality_primalToDual s t A hC
  · intro hDual a
    have hPrim := largeSieveDuality_primalToDual (s := t) (t := s)
      (A := fun j i => star (A i j)) hC hDual
    simpa [star_star] using hPrim a
end
end AnalyticNumberTheory.LargeSieve
end
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
theorem fract_nonneg (x : ℝ) : 0 ≤ Int.fract x :=
  Int.fract_nonneg x
theorem fract_lt_one (x : ℝ) : Int.fract x < 1 :=
  Int.fract_lt_one x
noncomputable def distToInt (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)
theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  dsimp [distToInt]
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · have h' : 1 - Int.fract x ≤ 1 / 2 := by linarith
    exact le_trans (min_le_right _ _) h'
noncomputable def charReal (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (x : ℂ)) * Complex.I)
private lemma norm_charReal (x : ℝ) : ‖charReal x‖ = 1 := by
  dsimp [charReal]
  simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
theorem charReal_nat_mul (n : ℕ) (x : ℝ) : charReal (n * x) = (charReal x) ^ n := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((n * x : ℝ) : ℂ)) * Complex.I =
      n • ((2 * Real.pi * (x : ℂ)) * Complex.I) by
        rw [nsmul_eq_mul]
        norm_num [Complex.ofReal_mul]
        ring]
  rw [Complex.exp_nsmul]
theorem charReal_add (a b : ℝ) : charReal (a + b) = charReal a * charReal b := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((a + b : ℝ) : ℂ)) * Complex.I =
      (2 * Real.pi * (a : ℂ)) * Complex.I + (2 * Real.pi * (b : ℂ)) * Complex.I by
        rw [Complex.ofReal_add]
        ring]
  rw [Complex.exp_add]
theorem mul_charReal_arg (c : ℂ) :
    (2 * Real.pi * c) * Complex.I = c * (2 * Real.pi * Complex.I) := by
  ring
theorem charReal_eq_charReal_fract (x : ℝ) : charReal x = charReal (Int.fract x) := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  conv_lhs => rw [hx]
  rw [charReal_add]
  have he : charReal ((⌊x⌋ : ℝ)) = 1 := by
    dsimp [charReal]
    rw [show (2 * Real.pi * (⌊x⌋ : ℂ)) * Complex.I =
        (⌊x⌋ : ℂ) * (2 * Real.pi * Complex.I) by
          exact mul_charReal_arg (⌊x⌋ : ℂ)]
    rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [he, mul_one]
theorem geomSum_exp_eq_geomSeries (N : ℕ) {x : ℝ} (hz : charReal x ≠ 1) :
    (∑ n ∈ Finset.range N, charReal (n * x)) = (charReal (N * x) - 1) / (charReal x - 1) := by
  rw [Finset.sum_congr rfl (fun n hn => charReal_nat_mul n x)]
  rw [charReal_nat_mul N x]
  exact geom_sum_eq hz N
theorem geomSum_exp_bound_trivial (N : ℕ) (x : ℝ) :
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ N := by
  calc
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ ∑ n ∈ Finset.range N, ‖charReal (n * x)‖ :=
      norm_sum_le _ _
    _ = N := by simp only [norm_charReal, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
theorem abs_charReal_sub_one (x : ℝ) :
    ‖charReal x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : charReal x = (Complex.exp (Real.pi * (x : ℂ) * Complex.I)) ^ 2 := by
    dsimp [charReal]
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  have h2 : (1 : ℂ) = Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
      Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    simp
  have hsq : charReal x - 1 = Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
      (Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
        Complex.exp (-(Real.pi * (x : ℂ) * Complex.I))) := by
    rw [h1, h2]
    ring
  have hsub : Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
      Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)) =
      2 * Complex.I * Complex.sin (Real.pi * (x : ℂ)) := by
    rw [Complex.exp_mul_I]
    rw [show -(Real.pi * (x : ℂ) * Complex.I) = -(Real.pi * (x : ℂ)) * Complex.I by ring]
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  calc
    ‖charReal x - 1‖ = ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
        (Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
          Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)))‖ := by rw [hsq]
    _ = ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I)‖ *
          ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
            Complex.exp (-(Real.pi * (x : ℂ) * Complex.I))‖ := by rw [norm_mul]
    _ = 1 * ‖2 * Complex.I * Complex.sin (Real.pi * (x : ℂ))‖ := by
          rw [hsub]
          congr 1
          simpa using Complex.norm_exp_ofReal_mul_I (Real.pi * x)
    _ = 2 * |Real.sin (Real.pi * x)| := by
          have hsin : Complex.sin (Real.pi * (x : ℂ)) = (Real.sin (Real.pi * x) : ℂ) := by
            have harg : Real.pi * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul]
            rw [harg, ← Complex.ofReal_sin]
          rw [norm_mul, norm_mul, Complex.norm_I, hsin, Complex.norm_real]
          norm_num
theorem abs_sin_pi_mul_ge_two_min (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * min t (1 - t) ≤ |Real.sin (Real.pi * t)| := by
  have hsmall (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
      2 * u ≤ Real.sin (Real.pi * u) := by
    have hangle0 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
    have hangle1 : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin hangle0 hangle1
    field_simp [Real.pi_ne_zero] at hsin ⊢
    exact hsin
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith : t ≤ 1 - t)]
    exact (hsmall t ht0 ht).trans (le_abs_self _)
  · rw [min_eq_right (by linarith : 1 - t ≤ t)]
    have hreflect : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [show Real.pi * t = Real.pi - Real.pi * (1 - t) by ring, Real.sin_pi_sub]
    rw [hreflect]
    exact (hsmall (1 - t) (sub_nonneg.mpr ht1) (by linarith)).trans (le_abs_self _)
theorem charReal_ne_one_of_not_int {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    charReal x ≠ 1 := by
  have hx' : Int.fract x ≠ 0 := Int.fract_ne_zero_iff.mpr hx
  have hpos : 0 < ‖charReal x - 1‖ := by
    rw [charReal_eq_charReal_fract, abs_charReal_sub_one]
    have ht0 : 0 < Int.fract x := lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx')
    have hs : 0 < Real.sin (Real.pi * Int.fract x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
        (by nlinarith [fract_lt_one x, Real.pi_pos])
    have hsinabs : 0 < |Real.sin (Real.pi * Int.fract x)| := abs_pos.mpr (ne_of_gt hs)
    nlinarith [hsinabs]
  intro h
  have hzero : ‖charReal x - 1‖ = 0 := by simp [h]
  exact (ne_of_gt hpos) hzero
theorem geomSum_exp_bound_far (N : ℕ) {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ 1 / (2 * distToInt x) := by
  have hz : charReal x ≠ 1 := charReal_ne_one_of_not_int hx
  have hx' : Int.fract x ≠ 0 := Int.fract_ne_zero_iff.mpr hx
  have hd : 0 < 2 * distToInt x := by
    have hd0 : 0 < distToInt x := by
      dsimp [distToInt]
      exact lt_min (lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx'))
        (by linarith [fract_lt_one x])
    nlinarith
  have hsin : 2 * distToInt x ≤ |Real.sin (Real.pi * Int.fract x)| := by
    dsimp [distToInt]
    exact abs_sin_pi_mul_ge_two_min (Int.fract x) (fract_nonneg x) (le_of_lt (fract_lt_one x))
  have hs : 0 < |Real.sin (Real.pi * Int.fract x)| := hd.trans_le hsin
  calc
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖
        = ‖(charReal (N * x) - 1) / (charReal x - 1)‖ := by
          rw [geomSum_exp_eq_geomSeries N hz]
    _ = ‖charReal (N * x) - 1‖ / ‖charReal x - 1‖ := by rw [norm_div]
    _ ≤ 2 / ‖charReal x - 1‖ := by
          have htop : ‖charReal (N * x) - 1‖ ≤ 2 := by
            simpa only [norm_charReal, norm_one, one_add_one_eq_two] using
              norm_sub_le (charReal (N * x)) (1 : ℂ)
          exact div_le_div_of_nonneg_right htop (norm_nonneg _)
    _ = 1 / |Real.sin (Real.pi * Int.fract x)| := by
          have hz1' : ‖charReal x - 1‖ = 2 * |Real.sin (Real.pi * Int.fract x)| := by
            rw [charReal_eq_charReal_fract x, abs_charReal_sub_one]
          rw [hz1']
          field_simp [hs]
    _ ≤ 1 / (2 * distToInt x) := by
          exact one_div_le_one_div_of_le hd hsin
theorem charReal_neg (x : ℝ) : charReal (-x) = star (charReal x) := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((-x : ℝ) : ℂ)) * Complex.I =
      -((2 * Real.pi * (x : ℂ)) * Complex.I) by
        rw [Complex.ofReal_neg]
        ring]
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [Complex.conj_ofNat]
  rw [Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring
theorem charReal_sub (a b : ℝ) : charReal (a - b) = charReal a * star (charReal b) := by
  rw [sub_eq_add_neg, charReal_add, charReal_neg]
noncomputable def charRealSubIcc (M : ℤ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * x)
lemma charRealSubIcc_succ (M : ℤ) (N : ℕ) (x : ℝ) :
    charRealSubIcc M (N + 1) x =
      charRealSubIcc M N x + charReal (((M + N + 1 : ℤ) : ℝ) * x) := by
  dsimp [charRealSubIcc]
  have hIcc : Finset.Icc (M + 1) (M + (N + 1) : ℤ) =
      insert (M + N + 1) (Finset.Icc (M + 1) (M + N)) := by
    ext n
    simp [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmem : M + N + 1 ∉ Finset.Icc (M + 1) (M + N) := by
    rw [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hmem]
  simp [add_comm]
theorem charRealSubIcc_eq_shift (M : ℤ) (N : ℕ) (x : ℝ) :
    charRealSubIcc M N x =
      charReal (((M + 1 : ℤ) : ℝ) * x) * ∑ k ∈ Finset.range N, charReal ((k : ℝ) * x) := by
  induction N with
  | zero =>
      dsimp [charRealSubIcc]
      simp
  | succ N ih =>
      rw [charRealSubIcc_succ, ih]
      rw [Finset.sum_range_succ]
      have htop : charReal (((M + N + 1 : ℤ) : ℝ) * x) =
          charReal (((M + 1 : ℤ) : ℝ) * x) * charReal ((N : ℝ) * x) := by
        have hz : (((M + N + 1 : ℤ) : ℝ) * x) =
            (((M + 1 : ℤ) : ℝ) * x) + ((N : ℝ) * x) := by
          have hzℤ : (M + N + 1 : ℤ) = (M + 1) + (N : ℤ) := by omega
          rw [hzℤ]
          push_cast
          ring
        rw [hz, charReal_add]
      rw [htop]
      ring
theorem geomSum_exp_bound_Icc_trivial (M : ℤ) (N : ℕ) (x : ℝ) :
    ‖charRealSubIcc M N x‖ ≤ N := by
  rw [charRealSubIcc_eq_shift, norm_mul, norm_charReal, one_mul]
  exact geomSum_exp_bound_trivial N x
theorem geomSum_exp_bound_Icc_far (M : ℤ) (N : ℕ) {x : ℝ}
    (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    ‖charRealSubIcc M N x‖ ≤ 1 / (2 * distToInt x) := by
  rw [charRealSubIcc_eq_shift, norm_mul, norm_charReal, one_mul]
  exact geomSum_exp_bound_far N hx
theorem geomSum_exp_bound_Icc (M : ℤ) (N : ℕ) (x : ℝ) :
    ‖charRealSubIcc M N x‖ ≤ N ∧
      ((¬ ∃ k : ℤ, (k : ℝ) = x) →
        ‖charRealSubIcc M N x‖ ≤ 1 / (2 * distToInt x)) := by
  constructor
  · exact geomSum_exp_bound_Icc_trivial M N x
  · intro hx
    exact geomSum_exp_bound_Icc_far M N hx
end
end AnalyticNumberTheory.LargeSieve
end
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
theorem normSq_sum_eq_sum_mul_star {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    (‖∑ x ∈ s, c x‖ : ℂ) ^ 2 = ∑ x ∈ s, ∑ y ∈ s, c x * star (c y) := by
  have hcast : (‖∑ x ∈ s, c x‖ : ℂ) ^ 2 = ((‖∑ x ∈ s, c x‖ ^ 2 : ℝ) : ℂ) :=
    (map_pow (algebraMap ℝ ℂ) (‖∑ x ∈ s, c x‖) 2).symm
  rw [hcast]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change (∑ x ∈ s, c x) * star (∑ x ∈ s, c x) = _
  rw [star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
theorem dualExpansion {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (φ : ι → κ → ℂ) (b : κ → ℂ) :
    (∑ n ∈ s, ‖∑ x ∈ t, star (φ n x) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) * (∑ n ∈ s, star (φ n x) * φ n y) := by
  let f : ι → κ → κ → ℂ := fun n x y => b x * star (b y) * (star (φ n x) * φ n y)
  calc
    (∑ n ∈ s, ‖∑ x ∈ t, star (φ n x) * b x‖ ^ 2)
        = ∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, (star (φ n x) * b x) * star (star (φ n y) * b y) := by
          push_cast
          apply Finset.sum_congr rfl
          intro n hn
          rw [normSq_sum_eq_sum_mul_star]
    _ = ∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, f n x y := by
          apply Finset.sum_congr rfl; intro n hn
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          have hst : star (star (φ n y) * b y) = star (b y) * φ n y := by
            rw [star_mul, star_star]
          rw [hst]
          simp [f]
          ring
    _ = ∑ x ∈ t, ∑ y ∈ t, ∑ n ∈ s, f n x y := by
          calc
            (∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, f n x y)
                = ∑ x ∈ t, ∑ n ∈ s, ∑ y ∈ t, f n x y := by
                  rw [Finset.sum_comm]
            _ = ∑ x ∈ t, ∑ y ∈ t, ∑ n ∈ s, f n x y := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [Finset.sum_comm]
    _ = ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) * (∑ n ∈ s, star (φ n x) * φ n y) := by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          simp [f]
          rw [← Finset.mul_sum]
theorem charReal_cross (n : ℤ) (x y : ℝ) :
    star (charReal ((n : ℝ) * x)) * charReal ((n : ℝ) * y) =
      star (charReal ((n : ℝ) * (x - y))) := by
  rw [mul_sub, charReal_sub, star_mul, star_star, mul_comm]
theorem dualQuadraticIdentity (s : Finset ℤ) (t : Finset ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ s, ‖∑ x ∈ t, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) *
        (∑ n ∈ s, star (charReal ((n : ℝ) * (x - y)))) := by
  simpa only [charReal_cross] using
    dualExpansion s t (fun n x => charReal ((n : ℝ) * x)) b
theorem dualQuadraticIdentity_Icc (M : ℤ) (N : ℕ) (t : Finset ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ t, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) *
        (∑ n ∈ Finset.Icc (M + 1) (M + N), star (charReal ((n : ℝ) * (x - y)))) :=
  dualQuadraticIdentity (Finset.Icc (M + 1) (M + N)) t b
end
end AnalyticNumberTheory.LargeSieve
end
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
def wellSpacedReal (X : Finset ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, x ∈ X → ∀ ⦃y : ℝ⦄, y ∈ X → x ≠ y → δ ≤ distToInt (x - y)
theorem distToInt_le_sub (z : ℝ) (k : ℤ) : distToInt z ≤ |z - (k : ℝ)| := by
  dsimp [distToInt]
  by_cases hk : (k : ℝ) ≤ ⌊z⌋
  · have hnonneg : 0 ≤ z - (k : ℝ) := by
      have hz : (k : ℝ) ≤ z := le_trans hk (Int.floor_le z)
      linarith
    have hz : z - (k : ℝ) = Int.fract z + ((⌊z⌋ : ℝ) - (k : ℝ)) := by
      rw [← Int.self_sub_floor z]
      ring
    rw [abs_of_nonneg hnonneg, hz]
    have h1 : Int.fract z ≤ Int.fract z + ((⌊z⌋ : ℝ) - (k : ℝ)) := by linarith
    exact le_trans (min_le_left _ _) h1
  · have hklt : ⌊z⌋ < (k : ℝ) := lt_of_not_ge hk
    have hkz : ⌊z⌋ < k := by exact_mod_cast hklt
    have hk1 : ⌊z⌋ + 1 ≤ k := by omega
    have hk1r : (⌊z⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
    have hnonneg : 0 ≤ (k : ℝ) - z := by
      have hzlt : z < (k : ℝ) := lt_of_lt_of_le (Int.lt_floor_add_one z) hk1r
      linarith
    have hz : (k : ℝ) - z = ((k : ℝ) - (⌊z⌋ : ℝ)) - Int.fract z := by
      rw [← Int.self_sub_floor z]
      ring
    rw [abs_sub_comm, abs_of_nonneg hnonneg, hz]
    have h1 : 1 - Int.fract z ≤ ((k : ℝ) - (⌊z⌋ : ℝ)) - Int.fract z := by
      have hkdiff : 1 ≤ (k : ℝ) - (⌊z⌋ : ℝ) := by linarith
      linarith [Int.fract_lt_one z]
    exact le_trans (min_le_right _ _) h1
theorem distToInt_le_fract (a b : ℝ) :
    distToInt (a - b) ≤ |Int.fract a - Int.fract b| := by
  have hsub : a - b - ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) = Int.fract a - Int.fract b := by
    rw [← Int.self_sub_floor a, ← Int.self_sub_floor b]
    ring
  have hd := distToInt_le_sub (a - b) (⌊a⌋ - ⌊b⌋)
  simpa [hsub] using hd
theorem distToInt_neg (w : ℝ) : distToInt (-w) = distToInt w := by
  unfold distToInt
  by_cases hw : Int.fract w = 0
  · rw [Int.fract_neg_eq_zero.mpr hw, hw]
  · rw [Int.fract_neg hw, sub_sub_cancel, min_comm]
theorem distToInt_sub_comm (a b : ℝ) : distToInt (a - b) = distToInt (b - a) := by
  simpa only [neg_sub] using distToInt_neg (b - a)
theorem distToInt_eq_zero_iff (z : ℝ) : distToInt z = 0 ↔ ∃ k : ℤ, (k : ℝ) = z := by
  have hfract : distToInt z = 0 ↔ Int.fract z = 0 := by
    unfold distToInt
    rw [min_eq_iff]
    have hright : 0 < 1 - Int.fract z := sub_pos.mpr (Int.fract_lt_one z)
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · linarith
    · intro h
      exact Or.inl ⟨h, h.le.trans hright.le⟩
  exact hfract.trans Int.fract_eq_zero_iff
theorem sepCard_le_interval (a L : ℝ) {δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (S : Finset ℝ)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + L)
    (hsep : ∀ ⦃x : ℝ⦄, x ∈ S → ∀ ⦃y : ℝ⦄, y ∈ S → x ≠ y → δ ≤ |x - y|) :
    (S.card : ℝ) ≤ L / δ + 1 := by
  have hmain : ∀ n : ℕ, ∀ S : Finset ℝ, S.card = n →
      ∀ L : ℝ, 0 ≤ L → (∀ x ∈ S, a ≤ x ∧ x ≤ a + L) →
      (∀ ⦃x : ℝ⦄, x ∈ S → ∀ ⦃y : ℝ⦄, y ∈ S → x ≠ y → δ ≤ |x - y|) →
      (S.card : ℝ) ≤ L / δ + 1 := by
    intro n
    induction n with
    | zero =>
        intro S hcard L' hL' hS' hsep'
        have h0 : (S.card : ℝ) = 0 := by simp [hcard]
        rw [h0]
        have h1 : 0 ≤ L' / δ := div_nonneg hL' (le_of_lt hδ)
        nlinarith
    | succ n ih =>
        intro S hcard L' hL' hS' hsep'
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        let m : ℝ := S.max' hne
        let S' : Finset ℝ := S.erase m
        have hm : m ∈ S := S.max'_mem hne
        have hcard' : S'.card + 1 = S.card := by
          dsimp [S']
          exact Finset.card_erase_add_one hm
        have hcardS' : S'.card = n := by omega
        have hS'' : ∀ x ∈ S', a ≤ x ∧ x ≤ m - δ := by
          intro x hx
          have hxS : x ∈ S := (Finset.erase_subset m S) hx
          have hxm : x ≤ m := by
            dsimp [m]
            exact S.le_max' x hxS
          have hxne : x ≠ m := (Finset.mem_erase.mp hx).1
          have hδx : δ ≤ m - x := by
            simpa only [abs_of_nonneg (sub_nonneg.mpr hxm)] using hsep' hm hxS hxne.symm
          exact ⟨(hS' x hxS).1, by linarith⟩
        have hsep'' : ∀ ⦃x : ℝ⦄, x ∈ S' → ∀ ⦃y : ℝ⦄, y ∈ S' → x ≠ y → δ ≤ |x - y| := by
          intro x hx y hy hxy
          exact hsep' (Finset.erase_subset m S hx) (Finset.erase_subset m S hy) hxy
        by_cases hS'empty : S' = ∅
        · have hS'card0 : S'.card = 0 := by
            simpa using congrArg Finset.card hS'empty
          have hcardS : S.card = 1 := by omega
          have hc1 : (S.card : ℝ) = 1 := by exact_mod_cast hcardS
          rw [hc1]
          have h1 : 0 ≤ L' / δ := div_nonneg hL' (le_of_lt hδ)
          nlinarith
        · have hS'ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'empty
          rcases hS'ne with ⟨w, hw⟩
          have hw1 : a ≤ w := (hS'' w hw).1
          have hw2 : w ≤ m - δ := (hS'' w hw).2
          have hL'' : 0 ≤ m - δ - a := by linarith
          have hIH := ih S' hcardS' (m - δ - a) hL''
            (by
              intro x hx
              have hx' := hS'' x hx
              exact ⟨hx'.1, by linarith [hx'.2]⟩) hsep''
          have hmle : m ≤ a + L' := (hS' m hm).2
          calc
            (S.card : ℝ) = (S'.card : ℝ) + 1 := by
              exact_mod_cast hcard'.symm
            _ ≤ ((m - δ - a) / δ + 1) + 1 := by linarith [hIH]
            _ = (m - a) / δ + 1 := by
              field_simp [hδ.ne']
              ring
            _ ≤ L' / δ + 1 := by
              have hma : m - a ≤ L' := by linarith
              have hd : (m - a) / δ ≤ L' / δ := div_le_div_of_nonneg_right hma (le_of_lt hδ)
              linarith
  exact hmain S.card S rfl L hL hS hsep
private lemma distToInt_sub_le_fract_sub (x y z : ℝ) :
    distToInt (y - z) ≤ |Int.fract (x - y) - Int.fract (x - z)| := by
  have h := distToInt_le_fract (x - y) (x - z)
  rw [show (x - y) - (x - z) = -(y - z) by ring, distToInt_neg] at h
  exact h
theorem wellSpaced_fract_left_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((X.filter fun y => Int.fract (x - y) ≤ r).card : ℝ) ≤ r / δ + 1 := by
  let S : Finset ℝ := X.filter fun y => Int.fract (x - y) ≤ r
  let T : Finset ℝ := S.image fun y => Int.fract (x - y)
  have hcard : T.card = S.card := by
    dsimp [T]
    apply Finset.card_image_of_injOn
    intro y hy z hz hfz
    by_contra hyz
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    have hdiff : |Int.fract (x - y) - Int.fract (x - z)| = 0 := by
      have hfz' : Int.fract (x - y) = Int.fract (x - z) := by simpa using hfz
      rw [hfz']
      norm_num
    linarith
  have hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ r := by
    intro t ht
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    exact ⟨Int.fract_nonneg (x - y), (Finset.mem_filter.mp hy).2⟩
  have hTsep : ∀ ⦃t : ℝ⦄, t ∈ T → ∀ ⦃u : ℝ⦄, u ∈ T → t ≠ u → δ ≤ |t - u| := by
    intro t ht u hu htu
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    rcases (Finset.mem_image.mp hu) with ⟨z, hz, rfl⟩
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hyz : y ≠ z := by
      intro hyz
      apply htu
      congr
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    linarith
  have hcardT : (T.card : ℝ) ≤ r / δ + 1 :=
    sepCard_le_interval 0 r hδ hr T (by simpa using hT) hTsep
  change (S.card : ℝ) ≤ r / δ + 1
  rw [← hcard]
  exact hcardT
theorem wellSpaced_fract_right_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((X.filter fun y => 1 - Int.fract (x - y) ≤ r).card : ℝ) ≤ r / δ + 1 := by
  let S : Finset ℝ := X.filter fun y => 1 - Int.fract (x - y) ≤ r
  let T : Finset ℝ := S.image fun y => Int.fract (x - y)
  have hcard : T.card = S.card := by
    dsimp [T]
    apply Finset.card_image_of_injOn
    intro y hy z hz hfz
    by_contra hyz
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    have hdiff : |Int.fract (x - y) - Int.fract (x - z)| = 0 := by
      have hfz' : Int.fract (x - y) = Int.fract (x - z) := by simpa using hfz
      rw [hfz']
      norm_num
    linarith
  have hT : ∀ t ∈ T, 1 - r ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    have hyr : 1 - Int.fract (x - y) ≤ r := (Finset.mem_filter.mp hy).2
    exact ⟨by linarith, le_of_lt (Int.fract_lt_one (x - y))⟩
  have hTsep : ∀ ⦃t : ℝ⦄, t ∈ T → ∀ ⦃u : ℝ⦄, u ∈ T → t ≠ u → δ ≤ |t - u| := by
    intro t ht u hu htu
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    rcases (Finset.mem_image.mp hu) with ⟨z, hz, rfl⟩
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hyz : y ≠ z := by
      intro hyz
      apply htu
      congr
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    linarith
  have hcardT : (T.card : ℝ) ≤ r / δ + 1 :=
    sepCard_le_interval (1 - r) r hδ hr T (by simpa [sub_add_cancel] using hT) hTsep
  change (S.card : ℝ) ≤ r / δ + 1
  rw [← hcard]
  exact hcardT
theorem wellSpaced_ball_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (_hr1 : r ≤ 1 / 2) :
    ((X.filter fun y => distToInt (x - y) ≤ r).card : ℝ) ≤ 2 * r / δ + 2 := by
  let B : Finset ℝ := X.filter fun y => distToInt (x - y) ≤ r
  let L : Finset ℝ := X.filter fun y => Int.fract (x - y) ≤ r
  let R : Finset ℝ := X.filter fun y => 1 - Int.fract (x - y) ≤ r
  have hsub : B ⊆ L ∪ R := by
    intro y hy
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hyB : distToInt (x - y) ≤ r := (Finset.mem_filter.mp hy).2
    have hmin : min (Int.fract (x - y)) (1 - Int.fract (x - y)) ≤ r := by
      dsimp [distToInt] at hyB
      exact hyB
    rcases (min_le_iff.mp hmin) with hf | hf
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hyX, hf⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hyX, hf⟩))
  have hB : B.card ≤ L.card + R.card := by
    have h1 : B.card ≤ (L ∪ R).card := Finset.card_le_card hsub
    exact le_trans h1 (Finset.card_union_le L R)
  have hL : (L.card : ℝ) ≤ r / δ + 1 := wellSpaced_fract_left_card_le X hδ hws x hr0
  have hR : (R.card : ℝ) ≤ r / δ + 1 := wellSpaced_fract_right_card_le X hδ hws x hr0
  calc
    (B.card : ℝ) ≤ (L.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hB
    _ ≤ (r / δ + 1) + (r / δ + 1) := by linarith
    _ = 2 * r / δ + 2 := by ring
theorem charReal_zero : charReal 0 = 1 := by
  dsimp [charReal]
  simp
theorem charRealSubIcc_zero (M : ℤ) (N : ℕ) : charRealSubIcc M N 0 = (N : ℂ) := by
  simp [charRealSubIcc_eq_shift, charReal_zero]
theorem charRealSubIcc_neg (M : ℤ) (N : ℕ) (z : ℝ) :
    charRealSubIcc M N (-z) = star (charRealSubIcc M N z) := by
  simp only [charRealSubIcc, mul_neg, charReal_neg, star_sum]
theorem charRealSubIcc_norm_sym (M : ℤ) (N : ℕ) (x y : ℝ) :
    ‖charRealSubIcc M N (x - y)‖ = ‖charRealSubIcc M N (y - x)‖ := by
  rw [show y - x = -(x - y) from (neg_sub x y).symm, charRealSubIcc_neg, norm_star]
theorem shell_geom_bound {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) {J : ℕ}
    (hJ : (1 / 2 : ℝ) ^ J < ρ) :
    1 / (2 * ρ) ≤
      ∑ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
  let p : ℕ → Prop := fun j => (1 / 2 : ℝ) ^ j < ρ
  have hp : ∃ j, p j := ⟨J, hJ⟩
  let k : ℕ := Nat.find hp
  have hk : p k := Nat.find_spec hp
  have hkmin : ∀ j < k, ¬p j := by
    intro j hj hj'
    have hle : Nat.find hp ≤ j := Nat.find_min' hp hj'
    omega
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with hk0 | hk1
    · have : (1 : ℝ) < ρ := by simpa [p, hk0] using hk
      linarith
    · have : (1 / 2 : ℝ) < ρ := by simpa [p, hk1] using hk
      linarith
  have hkJ : k ≤ J := by
    by_contra h
    have hJk : J < k := lt_of_not_ge h
    have hnp : ¬p J := hkmin J hJk
    exact hnp hJ
  have hρk : (1 / 2 : ℝ) ^ k < ρ := hk
  have h2ρ : (1 / 2 : ℝ) ^ (k - 1) < 2 * ρ := by
    have hmul : 2 * ((1 / 2 : ℝ) ^ k) < 2 * ρ := by
      exact mul_lt_mul_of_pos_left hρk (by norm_num : 0 < (2 : ℝ))
    have hred : 2 * ((1 / 2 : ℝ) ^ k) = (1 / 2 : ℝ) ^ (k - 1) := by
      have hkform : k = (k - 1) + 1 := by omega
      nth_rewrite 1 [hkform]
      rw [pow_succ']
      ring_nf
    rwa [hred] at hmul
  have hbound : 1 / (2 * ρ) < (2 : ℝ) ^ (k - 1) := by
    have hpos1 : 0 < (1 / 2 : ℝ) ^ (k - 1) := pow_pos (by norm_num) (k - 1)
    have hpos2 : 0 < 2 * ρ := by nlinarith [hρ0]
    have h1 : 1 / (2 * ρ) < 1 / ((1 / 2 : ℝ) ^ (k - 1)) :=
      one_div_lt_one_div_of_lt hpos1 h2ρ
    have h2 : 1 / ((1 / 2 : ℝ) ^ (k - 1)) = (2 : ℝ) ^ (k - 1) := by
      rw [one_div_pow]
      field_simp
    simpa [h2] using h1
  have hind : ∀ j ∈ Finset.Icc 2 k, ρ ≤ (1 / 2 : ℝ) ^ (j - 1) := by
    intro j hj
    have hj' : 2 ≤ j ∧ j ≤ k := Finset.mem_Icc.mp hj
    have hj1 : j - 1 < k := by omega
    have hnp : ¬p (j - 1) := hkmin (j - 1) hj1
    dsimp [p] at hnp
    exact le_of_not_gt hnp
  have hcong : (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1)) =
      ∑ j ∈ Finset.Icc 2 k,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (hind j hj)]
    ring
  have hsub : Finset.Icc 2 k ⊆ Finset.Icc 2 J := Finset.Icc_subset_Icc (by norm_num) hkJ
  have hnonneg : ∀ j ∈ Finset.Icc 2 J, j ∉ Finset.Icc 2 k →
      0 ≤ (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    intro j hj hjn
    by_cases hc : ρ ≤ (1 / 2 : ℝ) ^ (j - 1)
    · rw [if_pos hc]
      positivity
    · rw [if_neg hc]
      positivity
  have hsum_low : (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1)) ≤
      ∑ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    calc
      (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1))
          = ∑ j ∈ Finset.Icc 2 k,
              (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := hcong
      _ ≤ ∑ j ∈ Finset.Icc 2 J,
              (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hlast : (2 : ℝ) ^ (k - 1) ≤ ∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1) := by
    have hnon : ∀ j ∈ Finset.Icc 2 k, 0 ≤ (2 : ℝ) ^ (j - 1) := by
      intro j hj
      positivity
    have hk2mem : k ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩
    exact Finset.single_le_sum hnon hk2mem
  exact le_of_lt (lt_of_lt_of_le hbound (le_trans hlast hsum_low))
theorem half_pow_mul_two_pow (m : ℕ) : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
  rw [one_div_pow]
  exact div_mul_cancel₀ (1 : ℝ) (pow_ne_zero m (by norm_num))
theorem half_pow_le_half {m : ℕ} (hm : 1 ≤ m) : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
  rw [one_div_pow]
  have h2m : 2 ≤ (2 : ℝ) ^ m := by
    have hpow1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    simpa using hpow1
  have hpos : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  exact one_div_le_one_div_of_le (by norm_num : 0 < (2 : ℝ)) h2m
noncomputable def largeSieveBound (N : ℕ) (δ : ℝ) : ℝ :=
  (N : ℝ) + (2 * (Nat.ceil (Real.log (1 / δ) / Real.log 2) : ℝ) + 12) / δ
theorem largeSieveBound_nonneg (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ largeSieveBound N δ := by
  unfold largeSieveBound
  positivity
theorem log2_ceil_half_lt {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1) :
    (1 / 2 : ℝ) ^ (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 1) < δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : Real.log (1 / δ) / Real.log 2 <
      (Nat.ceil (Real.log (1 / δ) / Real.log 2) : ℝ) + 1 := by
    have hle := Nat.le_ceil (Real.log (1 / δ) / Real.log 2)
    linarith
  have hlog := (div_lt_iff₀ hlog2).mp hceil
  apply (Real.log_lt_log_iff (pow_pos (by norm_num) _) hδ).mp
  rw [Real.log_pow]
  simp only [Nat.cast_add, Nat.cast_one, one_div, Real.log_inv] at hlog ⊢
  nlinarith
theorem log2_ceil_two_pow_lt {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (2 : ℝ) ^ Nat.ceil (Real.log (1 / δ) / Real.log 2) < 2 / δ := by
  let a : ℝ := Real.log (1 / δ) / Real.log 2
  let K : ℕ := Nat.ceil a
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : 1 < (2 : ℝ))
  have ha0 : 0 ≤ a := by
    dsimp [a]
    have h1d : 1 ≤ 1 / δ := one_le_one_div hδ hδ1
    have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg h1d
    exact div_nonneg hlog (le_of_lt hlog2pos)
  have hK : (K : ℝ) < a + 1 := by
    dsimp [K]
    exact Nat.ceil_lt_add_one ha0
  have hmono : (2 : ℝ) ^ (K : ℝ) < (2 : ℝ) ^ (a + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hK
  have hmono' : (2 : ℝ) ^ K < (2 : ℝ) ^ (a + 1) := by
    simpa [Real.rpow_natCast] using hmono
  have h2a : (2 : ℝ) ^ a = 1 / δ := by
    dsimp [a]
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
    have harg : Real.log 2 * (Real.log (1 / δ) / Real.log 2) = Real.log (1 / δ) := by
      field_simp [hlog2pos.ne']
    have hpos : 0 < 1 / δ := by positivity
    calc
      Real.exp (Real.log 2 * (Real.log (1 / δ) / Real.log 2))
          = Real.exp (Real.log (1 / δ)) := by rw [harg]
      _ = 1 / δ := Real.exp_log hpos
  have h2 : (2 : ℝ) ^ (a + 1) = 2 / δ := by
    calc
      (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ a * (2 : ℝ) ^ 1 := Real.rpow_add (by norm_num) a 1
      _ = (1 / δ) * 2 := by
        rw [h2a]
        norm_num
      _ = 2 / δ := by ring
  exact lt_of_lt_of_eq hmono' h2
theorem wellSpacedRowSum (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (X : Finset ℝ)
    (hws : wellSpacedReal X δ) (x : ℝ) (hx : x ∈ X) :
    (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖) ≤ largeSieveBound N δ := by
  by_cases hδhalf : δ ≤ 1 / 2
  · let K : ℕ := Nat.ceil (Real.log (1 / δ) / Real.log 2)
    let J : ℕ := K + 1
    have hδle1 : δ ≤ 1 := le_trans hδhalf (by norm_num)
    have hJδ : (1 / 2 : ℝ) ^ J < δ := by
      dsimp [J, K]
      exact log2_ceil_half_lt hδ hδle1
    have hsplit : (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖) =
        (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
      calc
        (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖)
            = ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ + ‖charRealSubIcc M N (x - x)‖ := by
              exact (Finset.sum_erase_add X (fun y => ‖charRealSubIcc M N (x - y)‖) hx).symm
        _ = ‖charRealSubIcc M N (x - x)‖ + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
              rw [add_comm]
        _ = (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
              have hz : charRealSubIcc M N 0 = (N : ℂ) := charRealSubIcc_zero M N
              rw [show x - x = 0 by ring, hz]
              norm_num
    have hfar : (∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖) ≤
        ∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)) := by
      apply Finset.sum_le_sum
      intro y hy
      have hyX : y ∈ X := (Finset.erase_subset x X) hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hδy0 : δ ≤ distToInt (y - x) := hws hyX hx hyx
      have hδy : δ ≤ distToInt (x - y) := by
        rwa [distToInt_sub_comm y x] at hδy0
      have hnotint : ¬ ∃ k : ℤ, (k : ℝ) = x - y := by
        intro hk
        have h0 : distToInt (x - y) = 0 := (distToInt_eq_zero_iff (x - y)).mpr hk
        linarith
      exact (geomSum_exp_bound_Icc M N (x - y)).2 hnotint
    have hpt : ∀ y ∈ X.erase x,
        1 / (2 * distToInt (x - y)) ≤
          ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
            if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
      intro y hy
      have hyX : y ∈ X := (Finset.erase_subset x X) hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hδy0 : δ ≤ distToInt (y - x) := hws hyX hx hyx
      have hδy : δ ≤ distToInt (x - y) := by
        rwa [distToInt_sub_comm y x] at hδy0
      have hρ0 : 0 < distToInt (x - y) := lt_of_lt_of_le hδ hδy
      have hρ : distToInt (x - y) ≤ 1 / 2 := distToInt_le_half (x - y)
      have hJρ : (1 / 2 : ℝ) ^ J < distToInt (x - y) := lt_of_lt_of_le hJδ hδy
      exact shell_geom_bound hρ0 hρ hJρ
    have hshell : (∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y))) ≤
        ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
          ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
      calc
        (∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)))
            ≤ ∑ y ∈ X.erase x,
                ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
                  if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
                  exact Finset.sum_le_sum hpt
        _ = ∑ j ∈ Finset.Icc 2 J,
                ∑ y ∈ X.erase x, (2 : ℝ) ^ (j - 1) *
                  if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
                  rw [Finset.sum_comm]
        _ ≤ ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
              ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              have hle : (∑ y ∈ X.erase x, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) ≤
                  (∑ y ∈ X, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) := by
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x X)
                  (by intro y hy hyneg; positivity)
              have hb : (∑ y ∈ X, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) =
                  (2 : ℝ) ^ (j - 1) *
                    ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
                rw [← Finset.mul_sum]
                congr 1
                exact Finset.sum_boole (fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)) X
              rw [← hb]
              exact hle
    have hballs : ∀ j ∈ Finset.Icc 2 J,
        ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) ≤
          2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2 := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm1 : 1 ≤ j - 1 := by omega
      have hjr : (1 / 2 : ℝ) ^ (j - 1) ≤ 1 / 2 := half_pow_le_half hjm1
      have hjr0 : 0 ≤ (1 / 2 : ℝ) ^ (j - 1) := by positivity
      exact wellSpaced_ball_card_le X hδ hws x hjr0 hjr
    have hshell2 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
          ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ)) ≤
        ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hballs j hj) (pow_nonneg (by norm_num) (j - 1))
    have hterm : ∀ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2) =
          (2 : ℝ) / δ + (2 : ℝ) ^ j := by
      intro j hj
      have hcancel : (1 / 2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (j - 1) = 1 :=
        half_pow_mul_two_pow (j - 1)
      have h1 : (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ) = (2 : ℝ) / δ := by
        calc
          (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ)
              = (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1)) / δ := by ring
          _ = 2 * ((1 / 2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (j - 1)) / δ := by ring
          _ = 2 / δ := by rw [hcancel]; ring
      have h2 : (2 : ℝ) ^ (j - 1) * 2 = (2 : ℝ) ^ j := by
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        have hjj : j - 1 + 1 = j := by omega
        nth_rewrite 2 [← hjj]
        rw [pow_succ]
      calc
        (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)
            = (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ) + (2 : ℝ) ^ (j - 1) * 2 := by ring
        _ = (2 : ℝ) / δ + (2 : ℝ) ^ j := by rw [h1, h2]
    have hshell3 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) =
        (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) := by
      have hcong : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) =
          ∑ j ∈ Finset.Icc 2 J, ((2 : ℝ) / δ + (2 : ℝ) ^ j) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm j hj
      rw [hcong, Finset.sum_add_distrib]
    have hcardJ : ((Finset.Icc 2 J).card : ℝ) ≤ (J : ℝ) + 1 := by
      have hsub : Finset.Icc 2 J ⊆ Finset.range (J + 1) := by
        intro j hj
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hc : (Finset.Icc 2 J).card ≤ (Finset.range (J + 1)).card := Finset.card_le_card hsub
      have hcr : (Finset.range (J + 1)).card = J + 1 := by simp
      have hc' : (Finset.Icc 2 J).card ≤ J + 1 := by
        rw [hcr] at hc
        exact hc
      exact_mod_cast hc'
    have hsum2 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) ≤ (2 * (K : ℝ) + 4) / δ := by
      have hsc : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) =
          (2 / δ) * ((Finset.Icc 2 J).card : ℝ) := by
        rw [Finset.sum_const]
        simp [nsmul_eq_mul]
        ring
      rw [hsc]
      have hpos : 0 ≤ 2 / δ := by positivity
      have hm : (2 / δ) * ((Finset.Icc 2 J).card : ℝ) ≤ (2 / δ) * ((J : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hcardJ hpos
      have hcalc : (2 / δ) * ((J : ℝ) + 1) = (2 * (K : ℝ) + 4) / δ := by
        have hJ : (J : ℝ) = (K : ℝ) + 1 := by
          simp [J]
        rw [hJ]
        ring
      exact le_trans hm (le_of_eq hcalc)
    have hsumj : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ (J + 1) := by
      have hsub : Finset.Icc 2 J ⊆ Finset.range (J + 1) := by
        intro j hj
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hle : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤
          ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj hjn => by positivity)
      have hgeom : (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j) = (2 : ℝ) ^ (J + 1) - 1 := by
        have hg := geom_sum_mul (2 : ℝ) (J + 1)
        have htwo : (2 : ℝ) - 1 = 1 := by norm_num
        rw [htwo] at hg
        simpa using hg
      calc
        (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := hle
        _ = (2 : ℝ) ^ (J + 1) - 1 := hgeom
        _ ≤ (2 : ℝ) ^ (J + 1) := by linarith
    have hpowK : (2 : ℝ) ^ (K + 2) ≤ 8 / δ := by
      have hK : (2 : ℝ) ^ K < 2 / δ := log2_ceil_two_pow_lt hδ hδle1
      calc
        (2 : ℝ) ^ (K + 2) = (2 : ℝ) ^ K * (2 : ℝ) ^ 2 := by
          rw [pow_add]
        _ ≤ (2 / δ) * 4 := by nlinarith [hK]
        _ = 8 / δ := by ring
    have hpowJ : (2 : ℝ) ^ (J + 1) ≤ 8 / δ := by
      dsimp [J]
      simpa [Nat.add_assoc] using hpowK
    calc
      (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖)
          = (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := hsplit
      _ ≤ (N : ℝ) + ∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hfar
      _ ≤ (N : ℝ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
            ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hshell
      _ ≤ (N : ℝ) + (∑ j ∈ Finset.Icc 2 J,
            (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hshell2
      _ = (N : ℝ) + ((∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j)) := by
            rw [hshell3]
      _ ≤ (N : ℝ) + ((2 * (K : ℝ) + 4) / δ + (2 : ℝ) ^ (J + 1)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) (add_le_add hsum2 hsumj)
      _ ≤ (N : ℝ) + (2 * (K : ℝ) + 12) / δ := by
            have h1 : (2 * (K : ℝ) + 4) / δ + (2 : ℝ) ^ (J + 1) ≤ (2 * (K : ℝ) + 4) / δ + 8 / δ := by
              exact add_le_add (le_rfl : (2 * (K : ℝ) + 4) / δ ≤ (2 * (K : ℝ) + 4) / δ) hpowJ
            have h2 : (2 * (K : ℝ) + 4) / δ + 8 / δ = (2 * (K : ℝ) + 12) / δ := by ring
            linarith
      _ = largeSieveBound N δ := by
            dsimp [largeSieveBound, K]
  ·
    have hX : X = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hx, ?_⟩
      intro y hy
      by_contra hyx
      have hsep := hws hy hx hyx
      have hhalf := distToInt_le_half (y - x)
      linarith
    have hbound : (N : ℝ) ≤ largeSieveBound N δ := by
      unfold largeSieveBound
      exact le_add_of_nonneg_right (by positivity)
    simpa [hX, charRealSubIcc_zero] using hbound
theorem quadraticFormBound {ι : Type*} (s : Finset ι) (K : ι → ι → ℂ) (b : ι → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hsym : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ = ‖K y x‖)
    (hrow : ∀ x ∈ s, (∑ y ∈ s, ‖K x y‖) ≤ C) :
    ‖(∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y : ℂ)‖ ≤ C * ∑ x ∈ s, ‖b x‖ ^ 2 := by
  let u : ι × ι → ℝ := fun p => ‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)
  let v : ι × ι → ℝ := fun p => ‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)
  have htri : ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖ ≤
      ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := by
    calc
      ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖
          ≤ ∑ x ∈ s, ‖∑ y ∈ s, b x * star (b y) * K x y‖ :=
            norm_sum_le s (fun x => ∑ y ∈ s, b x * star (b y) * K x y)
      _ ≤ ∑ x ∈ s, ∑ y ∈ s, ‖b x * star (b y) * K x y‖ := by
            apply Finset.sum_le_sum
            intro x hx
            exact norm_sum_le s (fun y => b x * star (b y) * K x y)
      _ = ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := by
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [norm_mul, norm_mul, norm_star]
  have hsumU : (∑ p ∈ s ×ˢ s, u p ^ 2) ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
    calc
      (∑ p ∈ s ×ˢ s, (‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)) ^ 2)
          = ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ ^ 2 * ‖K x y‖ := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      _ = ∑ x ∈ s, ‖b x‖ ^ 2 * (∑ y ∈ s, ‖K x y‖) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ s, ‖b x‖ ^ 2 * C := by
            apply Finset.sum_le_sum
            intro x hx
            exact mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _)
      _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
  have hsumV : (∑ p ∈ s ×ˢ s, v p ^ 2) ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
    calc
      (∑ p ∈ s ×ˢ s, (‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)) ^ 2)
          = ∑ x ∈ s, ∑ y ∈ s, ‖b y‖ ^ 2 * ‖K x y‖ := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      _ = ∑ y ∈ s, ‖b y‖ ^ 2 * (∑ x ∈ s, ‖K x y‖) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro y hy
            rw [Finset.mul_sum]
      _ ≤ ∑ y ∈ s, ‖b y‖ ^ 2 * C := by
            apply Finset.sum_le_sum
            intro y hy
            have hxy : (∑ x ∈ s, ‖K x y‖) = ∑ x ∈ s, ‖K y x‖ := by
              apply Finset.sum_congr rfl
              intro x hx
              exact hsym x hx y hy
            have hle : (∑ x ∈ s, ‖K y x‖) ≤ C := hrow y hy
            rw [hxy]
            exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
  have hcs : (∑ p ∈ s ×ˢ s, u p * v p) ≤
      Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ s) u v
  have htri2 : ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖ ≤
      ∑ p ∈ s ×ˢ s, u p * v p := by
    calc
      ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖
          ≤ ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := htri
      _ = ∑ p ∈ s ×ˢ s, ‖b p.1‖ * ‖b p.2‖ * ‖K p.1 p.2‖ := by
            rw [Finset.sum_product]
      _ = ∑ p ∈ s ×ˢ s, u p * v p := by
            apply Finset.sum_congr rfl
            intro p hp
            dsimp [u, v]
            have hsq : Real.sqrt (‖K p.1 p.2‖) * Real.sqrt (‖K p.1 p.2‖) = ‖K p.1 p.2‖ := by
              rw [← pow_two, Real.sq_sqrt (norm_nonneg _)]
            calc
              ‖b p.1‖ * ‖b p.2‖ * ‖K p.1 p.2‖
                  = (‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)) *
                      (‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)) := by
                    conv_lhs =>
                      rw [hsq.symm]
                    ring
              _ = u p * v p := rfl
  have hS : 0 ≤ ∑ x ∈ s, ‖b x‖ ^ 2 := Finset.sum_nonneg (fun x hx => sq_nonneg _)
  have hCS : 0 ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := mul_nonneg hC hS
  calc
    ‖(∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y : ℂ)‖
        ≤ ∑ p ∈ s ×ˢ s, u p * v p := htri2
    _ ≤ Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) := hcs
    _ ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
          have hU : Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) ≤
              Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
            (Real.sqrt_le_sqrt_iff hCS).2 hsumU
          have hV : Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) ≤
              Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
            (Real.sqrt_le_sqrt_iff hCS).2 hsumV
          calc
            Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2)
                ≤ Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) * Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
                  mul_le_mul hU hV (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
                  rw [← pow_two, Real.sq_sqrt hCS]
theorem largeSieveDual_wellSpaced (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (X : Finset ℝ) (hws : wellSpacedReal X δ) (b : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2)
      ≤ largeSieveBound N δ * (∑ x ∈ X, ‖b x‖ ^ 2) := by
  let S : ℝ := ∑ n ∈ Finset.Icc (M + 1) (M + N),
    ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hnorm : S = ‖(S : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hS]
  have hdq := dualQuadraticIdentity_Icc M N X b
  have hinner : ∀ x y : ℝ,
      (∑ n ∈ Finset.Icc (M + 1) (M + N), star (charReal ((n : ℝ) * (x - y)))) =
        star (charRealSubIcc M N (x - y)) := by
    intro x y
    have hm1 := star_sum (s := Finset.Icc (M + 1) (M + N))
      (fun n : ℤ => charReal ((n : ℝ) * (x - y)))
    exact hm1.symm
  have hqb := quadraticFormBound X (fun x y => star (charRealSubIcc M N (x - y))) b
    (largeSieveBound_nonneg N hδ)
    (by
      intro x hx y hy
      rw [norm_star, norm_star, charRealSubIcc_norm_sym])
    (by
      intro x hx
      simpa [norm_star] using wellSpacedRowSum M N hδ X hws x hx)
  have hchain : (↑(∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ X, ∑ y ∈ X, b x * star (b y) * star (charRealSubIcc M N (x - y)) := by
    rw [hdq]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [hinner x y]
  calc
    S = ‖(S : ℂ)‖ := hnorm
    _ = ‖(∑ x ∈ X, ∑ y ∈ X, b x * star (b y) * star (charRealSubIcc M N (x - y)) : ℂ)‖ := by
          rw [hchain]
    _ ≤ largeSieveBound N δ * (∑ x ∈ X, ‖b x‖ ^ 2) := hqb
theorem largeSievePrimal_wellSpaced (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (X : Finset ℝ) (hws : wellSpacedReal X δ) (a : ℤ → ℂ) :
    (∑ x ∈ X, ‖∑ n ∈ Finset.Icc (M + 1) (M + N), (charReal ((n : ℝ) * x) : ℂ) * a n‖ ^ 2)
      ≤ largeSieveBound N δ * (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2) := by
  have hdual := largeSieveDual_wellSpaced M N hδ X hws
  exact (largeSieveDuality (s := X) (t := Finset.Icc (M + 1) (M + N))
    (A := fun x n => (charReal ((n : ℝ) * x) : ℂ)) (largeSieveBound_nonneg N hδ)).2 hdual a
end
end AnalyticNumberTheory.LargeSieve
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve
private theorem le_distToInt_of_all_int (z δ : ℝ)
    (h : ∀ k : ℤ, δ ≤ |z-(k:ℝ)|) : δ ≤ distToInt z := by
  unfold distToInt
  apply le_min
  · have he : z-(⌊z⌋:ℝ) = Int.fract z := rfl
    simpa only [he,abs_of_nonneg (Int.fract_nonneg z)] using h ⌊z⌋
  · have he : z-((⌊z⌋+1:ℤ):ℝ) = -(1-Int.fract z) := by
      push_cast
      unfold Int.fract
      ring
    simpa only [he,abs_neg,abs_of_nonneg (sub_nonneg.mpr (Int.fract_lt_one z).le)]
      using h (⌊z⌋+1)
theorem common_fraction_spacing {u V v₁ v₂ a₁ a₂ : ℕ}
    (hu : 0 < u) (hV : 0 < V) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hv₁V : v₁ ≤ V) (hv₂V : v₂ ≤ V)
    (ha₁ : a₁ < u*v₁) (ha₂ : a₂ < u*v₂)
    (hne : (a₁:ℝ)/((u:ℝ)*v₁) ≠ (a₂:ℝ)/((u:ℝ)*v₂)) :
    1/((u:ℝ)*(V:ℝ)^2) ≤
      distToInt ((a₁:ℝ)/((u:ℝ)*v₁)-(a₂:ℝ)/((u:ℝ)*v₂)) := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hv₁R : 0 < (v₁:ℝ) := by exact_mod_cast hv₁
  have hv₂R : 0 < (v₂:ℝ) := by exact_mod_cast hv₂
  let x : ℝ := (a₁:ℝ)/((u:ℝ)*v₁)
  let y : ℝ := (a₂:ℝ)/((u:ℝ)*v₂)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hx1 : x < 1 := by
    apply (div_lt_one (mul_pos huR hv₁R)).2
    exact_mod_cast ha₁
  have hy1 : y < 1 := by
    apply (div_lt_one (mul_pos huR hv₂R)).2
    exact_mod_cast ha₂
  change 1/((u:ℝ)*(V:ℝ)^2) ≤ distToInt (x-y)
  apply le_distToInt_of_all_int
  intro k
  let z : ℤ := (a₁:ℤ)*v₂-(a₂:ℤ)*v₁-k*u*v₁*v₂
  have he : (x-y-(k:ℝ))*((u:ℝ)*v₁*v₂) = (z:ℝ) := by
    dsimp [x,y,z]
    push_cast
    field_simp [huR.ne',hv₁R.ne',hv₂R.ne'] <;> ring
  have hz : z ≠ 0 := by
    intro hz
    have hxyk : x-y = (k:ℝ) := by
      rw [hz,Int.cast_zero] at he
      have hd : (u:ℝ)*v₁*v₂ ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd)
    have hklo : (-1:ℝ) < (k:ℝ) := by linarith
    have hkhi : (k:ℝ) < 1 := by linarith
    have hkloI : (-1:ℤ) < k := by exact_mod_cast hklo
    have hkhiI : k < (1:ℤ) := by exact_mod_cast hkhi
    have hk : k = 0 := by omega
    apply hne
    change x = y
    rw [hk,Int.cast_zero] at hxyk
    exact sub_eq_zero.mp hxyk
  have hzabs : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hd : 0 < (u:ℝ)*v₁*v₂ := by positivity
  have hden : (u:ℝ)*v₁*v₂ ≤ (u:ℝ)*(V:ℝ)^2 := by
    have hh₁ : (v₁:ℝ) ≤ V := by exact_mod_cast hv₁V
    have hh₂ : (v₂:ℝ) ≤ V := by exact_mod_cast hv₂V
    calc
      _ = (u:ℝ)*((v₁:ℝ)*v₂) := by ring
      _ ≤ (u:ℝ)*((V:ℝ)*V) := mul_le_mul_of_nonneg_left
        (mul_le_mul hh₁ hh₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)) huR.le
      _ = _ := by ring
  calc
    _ ≤ 1/((u:ℝ)*v₁*v₂) := one_div_le_one_div_of_le hd hden
    _ ≤ |x-y-(k:ℝ)| := by
      apply (div_le_iff₀ hd).2
      rw [← abs_of_pos hd,← abs_mul,he]
      exact hzabs
noncomputable def commonIndices (u V : ℕ) : Finset (FareyIndex (u*V)) :=
  (fareyIndices (u*V)).filter (fun i => u ∣ i.1.1)
noncomputable def commonPoints (u V : ℕ) : Finset ℝ :=
  (commonIndices u V).image (fun i => (fareyValue i:ℝ))
theorem commonPoints_wellSpaced {u V : ℕ} (hu : 0 < u) (hV : 0 < V) :
    wellSpacedReal (commonPoints u V) (1/((u:ℝ)*(V:ℝ)^2)) := by
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨v₁,hv₁⟩ := (mem_filter.mp hi).2
  obtain ⟨v₂,hv₂⟩ := (mem_filter.mp hj).2
  have hipos : 0 < i.1.1 := (mem_Icc.mp i.1.2).1
  have hjpos : 0 < j.1.1 := (mem_Icc.mp j.1.2).1
  letI : NeZero i.1.1 := ⟨hipos.ne'⟩
  letI : NeZero j.1.1 := ⟨hjpos.ne'⟩
  have hv₁pos : 0 < v₁ := by
    have h := hipos
    rw [hv₁] at h
    by_contra! hn
    have hz : v₁ = 0 := by omega
    simp [hz] at h
  have hv₂pos : 0 < v₂ := by
    have h := hjpos
    rw [hv₂] at h
    by_contra! hn
    have hz : v₂ = 0 := by omega
    simp [hz] at h
  have hv₁V : v₁ ≤ V := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h hu
    have hiV := (mem_Icc.mp i.1.2).2
    rw [hv₁] at hiV
    omega
  have hv₂V : v₂ ≤ V := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h hu
    have hjV := (mem_Icc.mp j.1.2).2
    rw [hv₂] at hjV
    omega
  have hiEq : (fareyValue i:ℝ) = (i.2.val.val:ℝ)/((u:ℝ)*v₁) := by
    unfold fareyValue unitFraction
    push_cast
    congr 1
    exact_mod_cast hv₁
  have hjEq : (fareyValue j:ℝ) = (j.2.val.val:ℝ)/((u:ℝ)*v₂) := by
    unfold fareyValue unitFraction
    push_cast
    congr 1
    exact_mod_cast hv₂
  have hai : i.2.val.val < u*v₁ := by rw [← hv₁]; exact ZMod.val_lt _
  have haj : j.2.val.val < u*v₂ := by rw [← hv₂]; exact ZMod.val_lt _
  rw [hiEq,hjEq] at hxy ⊢
  exact common_fraction_spacing hu hV hv₁pos hv₂pos hv₁V hv₂V hai haj hxy
theorem common_additive_large_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    (∑ x ∈ commonPoints u V,
      ‖∑ n ∈ Icc (M+1) (M+N), charReal ((n:ℝ)*x)*a n‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Icc (M+1) (M+N), ‖a n‖^2 := by
  apply largeSievePrimal_wellSpaced M N (by positivity)
  exact commonPoints_wellSpaced hu hV
end TwinH2.CommonModulusLS
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve
theorem common_charReal_eq_additivePhase (x : ℝ) :
    charReal x = additivePhase x := by
  simp only [charReal,additivePhase,circleMap_zero,one_mul]
    <;> congr 1 <;> push_cast <;> ring
noncomputable def commonDirectSample (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    {Q : ℕ} (i : FareyIndex Q) : ℂ :=
  ∑ n ∈ Ioc M (M+N), charReal ((n:ℝ)*(fareyValue i:ℝ))*a n
theorem interval_residue_eq_common_sample {Q q : ℕ} [NeZero q]
    (hq : q ∈ Icc 1 Q) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (z : (ZMod q)ˣ) :
    intervalAdditiveResidueSum a M N q z =
      commonDirectSample a M N (⟨⟨q,hq⟩,z⟩ : FareyIndex Q) := by
  unfold intervalAdditiveResidueSum commonDirectSample fareyValue
  apply sum_congr rfl
  intro n hn
  rw [← additivePhase_int_unitFraction n z,← common_charReal_eq_additivePhase]
  ring
theorem common_modulus_energy_eq (u V : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q), modulusAdditiveEnergy a M N q) =
      ∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2 := by
  simp only [commonIndices,sum_filter]
  rw [sum_fareyIndices_eq_sum_attach]
  rw [← Finset.sum_attach (Icc 1 (u*V))
    (fun q => if u ∣ q then modulusAdditiveEnergy a M N q else 0)]
  apply sum_congr rfl
  intro q hq
  letI : NeZero q.1 := ⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩
  by_cases hd : u ∣ q.1
  · simp only [hd,if_true]
    rw [modulusAdditiveEnergy_eq]
    apply sum_congr rfl
    intro z hz
    rw [interval_residue_eq_common_sample q.2 a M N z]
  · simp [hd]
theorem common_direct_additive_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  have h := common_additive_large_sieve hu hV M N a
  have hi : Icc (M+1) (M+(N:ℤ)) = Ioc M (M+(N:ℤ)) := by
    ext n
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [hi] at h
  have he :
      (∑ x ∈ commonPoints u V,
        ‖∑ n ∈ Ioc M (M+N), charReal ((n:ℝ)*x)*a n‖^2) =
      ∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2 := by
    unfold commonPoints commonDirectSample
    apply Finset.sum_image
    intro i hi j hj hij
    apply fareyValue_injective (u*V)
    have hij' : (fareyValue i:ℝ) = (fareyValue j:ℝ) := hij
    exact_mod_cast hij'
  rwa [he] at h
theorem common_primitive_large_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q),
      ((q:ℝ)/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  calc
    _ ≤ ∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q),
        modulusAdditiveEnergy a M N q := by
      apply sum_le_sum
      intro q hq
      letI : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hq).1).1⟩
      rw [modulusAdditiveEnergy_eq]
      exact weightedPrimitiveCharacterSum_le_additive a M N
    _ = _ := common_modulus_energy_eq u V a M N
    _ ≤ _ := common_direct_additive_sieve hu hV a M N
theorem common_primitive_dyadic_block {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      (1/((u:ℝ)*V)) * (largeSieveBound N (1/((u:ℝ)*(2*(V:ℝ))^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2) := by
  have huV : 0 < (u:ℝ)*V := by exact_mod_cast Nat.mul_pos hu hV
  have hsub : (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q) ⊆
      (Icc 1 (u*(2*V))).filter (fun q => u ∣ q) := by
    intro q hq
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hu hV).ne').trans (mem_Icc.mp hq).1,
        (mem_Icc.mp hq).2⟩,hdiv⟩
  have hmajor (q : ℕ)
      (hq : q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q)) :
      1/(q.totient:ℝ) ≤ (1/((u:ℝ)*V))*((q:ℝ)/(q.totient:ℝ)) := by
    have hlo : (u:ℝ)*V ≤ (q:ℝ) := by
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).1
    have hone : (1:ℝ) ≤ (q:ℝ)/((u:ℝ)*V) :=
      (le_div_iff₀ huV).2 (by simpa using hlo)
    calc
      _ ≤ ((q:ℝ)/((u:ℝ)*V))/(q.totient:ℝ) :=
        div_le_div_of_nonneg_right hone (Nat.cast_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
        (1/((u:ℝ)*V))*(((q:ℝ)/(q.totient:ℝ)) *
          ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) := by
      apply sum_le_sum
      intro q hq
      exact (mul_le_mul_of_nonneg_right (hmajor q hq) (by positivity)).trans_eq (by ring)
    _ = (1/((u:ℝ)*V)) *
        ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          ((q:ℝ)/(q.totient:ℝ)) *
            ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2 :=
      (mul_sum _ _ _).symm
    _ ≤ (1/((u:ℝ)*V)) *
        ∑ q ∈ (Icc 1 (u*(2*V))).filter (fun q => u ∣ q),
          ((q:ℝ)/(q.totient:ℝ)) *
            ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have h := common_primitive_large_sieve hu (show 0 < 2*V by omega) a M N
      have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/((u:ℝ)*V))
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh
end TwinH2.CommonModulusLS
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve
theorem largeSieveBound_reciprocal_log (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    largeSieveBound N (1/T) ≤
      (N:ℝ)+(2*(Real.log T/Real.log 2)+14)*T := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hlog : 0 ≤ Real.log T/Real.log 2 :=
    div_nonneg (Real.log_nonneg hT) (Real.log_pos (by norm_num)).le
  have hc := (Nat.ceil_lt_add_one hlog).le
  rw [largeSieveBound,one_div_one_div,div_div_eq_mul_div,div_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hT0.le)
theorem common_primitive_dyadic_block_log {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hV1 : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hT : 1 ≤ (u:ℝ)*(2*(V:ℝ))^2 := by nlinarith [sq_nonneg ((V:ℝ)-1)]
  have hbound := largeSieveBound_reciprocal_log N hT
  calc
    _ ≤ (1/((u:ℝ)*V)) *
        (largeSieveBound N (1/((u:ℝ)*(2*(V:ℝ))^2)) *
          ∑ n ∈ Ioc M (M+N), ‖a n‖^2) :=
      common_primitive_dyadic_block hu hV a M N
    _ ≤ (1/((u:ℝ)*V)) *
        (((N:ℝ)+(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)*
          ((u:ℝ)*(2*(V:ℝ))^2)) *
          ∑ n ∈ Ioc M (M+N), ‖a n‖^2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbound (by positivity)) (by positivity)
    _ = _ := by
      field_simp [huR.ne',hVR.ne']
      <;> ring
theorem common_primitive_dyadic_unit_bound {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      (N:ℝ)^2/((u:ℝ)*V) +
        4*(N:ℝ)*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14) := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hV1 : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hT : 1 ≤ (u:ℝ)*(2*(V:ℝ))^2 := by nlinarith [sq_nonneg ((V:ℝ)-1)]
  have hlog : 0 ≤ Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2 :=
    div_nonneg (Real.log_nonneg hT) (Real.log_pos (by norm_num)).le
  have hmass : (∑ n ∈ Ioc M (M+N), ‖a n‖^2) ≤ (N:ℝ) := by
    calc
      _ ≤ ∑ n ∈ Ioc M (M+N), (1:ℝ) := by
        apply sum_le_sum
        intro n hn
        nlinarith [ha n hn,norm_nonneg (a n)]
      _ = _ := by simp
  calc
    _ ≤ ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 :=
      common_primitive_dyadic_block_log hu hV a M N
    _ ≤ ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) * (N:ℝ) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring
end TwinH2.CommonModulusLS
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem totient_real_product (n : ℕ) :
    (n.totient:ℝ) = (n:ℝ) * ∏ p ∈ n.primeFactors, (1-(p:ℝ)⁻¹) := by
  have h := congrArg (algebraMap ℚ ℝ) (Nat.totient_eq_mul_prod_factors n)
  simpa using h
theorem common_totient_mul_le (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    ((u*v).totient:ℝ) ≤ (u:ℝ)*v.totient := by
  have hsub : v.primeFactors ⊆ (u*v).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left v u) (Nat.mul_pos hu hv).ne'
  have hp :
      (∏ p ∈ (u*v).primeFactors, (1-(p:ℝ)⁻¹)) ≤
        ∏ p ∈ v.primeFactors, (1-(p:ℝ)⁻¹) := by
    apply Finset.prod_le_prod_of_subset_of_le_one hsub
    · intro p hp
      have hp1 : (1:ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      have hi : (p:ℝ)⁻¹ ≤ 1 := by
        simpa only [one_div,inv_one] using
          one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp1
      linarith
    · intro p hp hpnot
      have : 0 ≤ (p:ℝ)⁻¹ := by positivity
      linarith
  rw [totient_real_product (u*v),totient_real_product v,Nat.cast_mul]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (u:ℝ)*v)
theorem common_totient_lift_weight {h u v : ℕ}
    (hh : 0 < h) (hu : 0 < u) (hv : 0 < v) :
    1/((h*v).totient:ℝ) ≤
      ((h:ℝ)/h.totient) * ((u:ℝ)/h) / (u*v).totient := by
  have hhR : 0 < (h:ℝ) := by exact_mod_cast hh
  have hhφ : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have huvφ : 0 < ((u*v).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hu hv)
  have hhvφ : 0 < ((h*v).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hh hv)
  have hsuper : (h.totient:ℝ)*v.totient ≤ (h*v).totient := by
    exact_mod_cast Nat.totient_super_multiplicative h v
  have hkey : (h.totient:ℝ)*(u*v).totient ≤ (u:ℝ)*(h*v).totient := by
    calc
      _ ≤ (h.totient:ℝ)*((u:ℝ)*v.totient) :=
        mul_le_mul_of_nonneg_left (common_totient_mul_le u v hu hv) hhφ.le
      _ = (u:ℝ)*((h.totient:ℝ)*v.totient) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsuper (Nat.cast_nonneg u)
  calc
    _ ≤ (u:ℝ)/((h.totient:ℝ)*(u*v).totient) := by
      apply (div_le_div_iff₀ hhvφ (mul_pos hhφ huvφ)).2
      simpa only [one_mul] using hkey
    _ = _ := by field_simp [hhR.ne'] <;> ring
theorem common_conductor_divisibility {u v w q : ℕ}
    (hu : 0 < u) (hcop : v.Coprime w) :
    u*v ∣ (u*w)*q ↔ v ∣ q := by
  constructor
  · rintro ⟨k,hk⟩
    have he : v*k = w*q := Nat.eq_of_mul_eq_mul_left hu (by
      simpa only [mul_assoc] using hk.symm)
    exact hcop.dvd_of_dvd_mul_left ⟨k,he.symm⟩
  · rintro ⟨k,rfl⟩
    exact ⟨w*k,by ring⟩
theorem common_gcd_conductor_divisibility {d h q : ℕ}
    (hd : 0 < d) (hh : 0 < h) :
    d ∣ h*q ↔ d/(d.gcd h) ∣ q := by
  have hu : 0 < d.gcd h := Nat.gcd_pos_of_pos_left h hd
  have hdEq : (d.gcd h)*(d/(d.gcd h)) = d :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d h)
  have hhEq : (d.gcd h)*(h/(d.gcd h)) = h :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d h)
  have hcop : (d/(d.gcd h)).Coprime (h/(d.gcd h)) :=
    Nat.coprime_div_gcd_div_gcd hu
  have hhiff := common_conductor_divisibility (q:=q) hu hcop
  simpa only [hdEq,hhEq] using hhiff
noncomputable def commonConductorWeight (h R d : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 R).filter (fun q => d ∣ h*q), 1/((h*q).totient:ℝ)
theorem commonConductorWeight_eq (h R d : ℕ) (hh : 0 < h) (hd : 0 < d) :
    commonConductorWeight h R d =
      ∑ t ∈ Icc 1 (R/(d/(d.gcd h))),
        1/((h*(d/(d.gcd h))*t).totient:ℝ) := by
  let v := d/(d.gcd h)
  have hu : 0 < d.gcd h := Nat.gcd_pos_of_pos_left h hd
  have hv : 0 < v := Nat.div_pos
    (Nat.le_of_dvd hd (Nat.gcd_dvd_left d h)) hu
  unfold commonConductorWeight
  symm
  refine Finset.sum_bij (fun t _ => v*t) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := mem_Icc.mp ht
    apply mem_filter.mpr
    constructor
    · exact mem_Icc.mpr ⟨Nat.mul_pos hv ht'.1,
        (Nat.mul_le_mul_left v ht'.2).trans (Nat.mul_div_le R v)⟩
    · exact (common_gcd_conductor_divisibility hd hh).2 (dvd_mul_right v t)
  · intro t₁ ht₁ t₂ ht₂ ht
    exact Nat.eq_of_mul_eq_mul_left hv ht
  · intro q hq
    obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    have hvq : v ∣ q := (common_gcd_conductor_divisibility hd hh).1 hdq
    refine ⟨q/v,mem_Icc.mpr ⟨?_,?_⟩,Nat.mul_div_cancel' hvq⟩
    · exact Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hq).1 hvq) hv
    · exact Nat.div_le_div_right (mem_Icc.mp hq).2
  · intro t ht
    simp only [v,mul_assoc]
theorem common_inv_totient_sum_le (R : ℕ) (hR : 1 ≤ R) :
    (∑ t ∈ Icc 1 R, 1/(t.totient:ℝ)) ≤ (1+Real.log R)^2 := by
  have h := sum_fouvryTau_div_totient_le_real 1 (x:=(R:ℝ))
    (by exact_mod_cast hR)
  have hi : Ioc 0 R = Icc 1 R := by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [Nat.floor_natCast,hi] at h
  have he : (∑ t ∈ Icc 1 R, (fouvryTau 1 t:ℝ)/(t.totient:ℝ)) =
      ∑ t ∈ Icc 1 R, 1/(t.totient:ℝ) := by
    apply sum_congr rfl
    intro t ht
    rw [fouvryTau_order_one (Nat.ne_of_gt (mem_Icc.mp ht).1),Nat.cast_one]
  simpa only [he,Nat.mul_one] using h
theorem commonConductorWeight_le {h R d : ℕ}
    (hh : 0 < h) (hR : 1 ≤ R) (hd : 0 < d) :
    commonConductorWeight h R d ≤
      (1+Real.log R)^2 * ((h:ℝ)/h.totient) *
        ((d.gcd h:ℕ):ℝ)/(h:ℝ)/(d.totient:ℝ) := by
  let u := d.gcd h
  let v := d/u
  have hu : 0 < u := Nat.gcd_pos_of_pos_left h hd
  have hv : 0 < v := Nat.div_pos
    (Nat.le_of_dvd hd (Nat.gcd_dvd_left d h)) hu
  have hdEq : u*v = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d h)
  have hphi : 0 < ((h*v).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hh hv)
  have hmean : (∑ t ∈ Icc 1 (R/v), 1/(t.totient:ℝ)) ≤ (1+Real.log R)^2 := by
    calc
      _ ≤ ∑ t ∈ Icc 1 R, 1/(t.totient:ℝ) :=
        sum_le_sum_of_subset_of_nonneg
          (Icc_subset_Icc_right (Nat.div_le_self R v)) (fun _ _ _ => by positivity)
      _ ≤ _ := common_inv_totient_sum_le R hR
  have hweight := common_totient_lift_weight hh hu hv
  rw [hdEq] at hweight
  rw [commonConductorWeight_eq h R d hh hd]
  change (∑ t ∈ Icc 1 (R/v), 1/((h*v*t).totient:ℝ)) ≤ _
  calc
    _ ≤ ∑ t ∈ Icc 1 (R/v), (1/((h*v).totient:ℝ))*(1/(t.totient:ℝ)) := by
      apply sum_le_sum
      intro t ht
      have htφ : 0 < (t.totient:ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp ht).1
      have hm : ((h*v).totient:ℝ)*t.totient ≤ (h*v*t).totient := by
        exact_mod_cast Nat.totient_super_multiplicative (h*v) t
      calc
        _ ≤ 1/(((h*v).totient:ℝ)*t.totient) :=
          one_div_le_one_div_of_le (mul_pos hphi htφ) hm
        _ = _ := by ring
    _ = (1/((h*v).totient:ℝ)) *
        ∑ t ∈ Icc 1 (R/v), 1/(t.totient:ℝ) := (mul_sum _ _ _).symm
    _ ≤ (1/((h*v).totient:ℝ))*(1+Real.log R)^2 :=
      mul_le_mul_of_nonneg_left hmean (by positivity)
    _ ≤ (((h:ℝ)/h.totient)*((u:ℝ)/h)/(d.totient:ℝ))*(1+Real.log R)^2 :=
      mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
    _ = _ := by dsimp [u]; ring
end TwinH2.CommonModulusLS
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable def commonConductorCarrier (h R : ℕ) : Finset ℕ :=
  (Icc 1 (h*R)).filter (fun d => d/(d.gcd h) ≤ R)
theorem common_divisors_carrier {h R q : ℕ} (hh : 0 < h)
    (hq : q ∈ Icc 1 R) :
    (h*q).divisors = (commonConductorCarrier h R).filter (fun d => d ∣ h*q) := by
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  have hhq : 0 < h*q := Nat.mul_pos hh hq0
  ext d
  simp only [mem_filter,commonConductorCarrier,Nat.mem_divisors,mem_Icc]
  constructor
  · rintro ⟨hdvd,hnz⟩
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hdvd hhq
    have hdmax : d ≤ h*R := (Nat.le_of_dvd hhq hdvd).trans
      (Nat.mul_le_mul_left h (mem_Icc.mp hq).2)
    have hvq : d/(d.gcd h) ∣ q :=
      (common_gcd_conductor_divisibility hd hh).1 hdvd
    exact ⟨⟨⟨hd,hdmax⟩,(Nat.le_of_dvd hq0 hvq).trans (mem_Icc.mp hq).2⟩,hdvd⟩
  · rintro ⟨_,hdvd⟩
    exact ⟨hdvd,hhq.ne'⟩
theorem common_conductor_sum_eq (h R : ℕ) (hh : 0 < h) (E : ℕ → ℝ) :
    (∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
      ∑ d ∈ (h*q).divisors, E d) =
    ∑ d ∈ commonConductorCarrier h R, E d * commonConductorWeight h R d := by
  calc
    _ = ∑ q ∈ Icc 1 R, ∑ d ∈ commonConductorCarrier h R,
        if d ∣ h*q then E d*(1/((h*q).totient:ℝ)) else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [common_divisors_carrier hh hq,sum_filter,mul_sum]
      apply sum_congr rfl
      intro d hd
      split_ifs <;> ring
    _ = ∑ d ∈ commonConductorCarrier h R, ∑ q ∈ Icc 1 R,
        if d ∣ h*q then E d*(1/((h*q).totient:ℝ)) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      unfold commonConductorWeight
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro q hq
      split_ifs <;> ring
theorem common_conductor_reindex_le (h R : ℕ) (hh : 0 < h)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d) :
    (∑ d ∈ commonConductorCarrier h R,
      ((d.gcd h:ℕ):ℝ)/(h:ℝ) * (E d/(d.totient:ℝ))) ≤
    ∑ u ∈ h.divisors, ((u:ℝ)/h) *
      ∑ v ∈ Icc 1 R, E (u*v)/((u*v).totient:ℝ) := by
  let f : ℕ → ℕ × ℕ := fun d => (d.gcd h,d/(d.gcd h))
  have hf (d : ℕ) : (f d).1*(f d).2 = d :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d h)
  have hinj : ∀ d₁ ∈ commonConductorCarrier h R,
      ∀ d₂ ∈ commonConductorCarrier h R, f d₁ = f d₂ → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ he
    have hp := congrArg (fun p : ℕ × ℕ => p.1*p.2) he
    simpa only [hf] using hp
  have hsub : (commonConductorCarrier h R).image f ⊆ h.divisors ×ˢ Icc 1 R := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    obtain ⟨hd,hdR⟩ := mem_filter.mp hd
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hu : 0 < d.gcd h := Nat.gcd_pos_of_pos_left h hd0
    apply mem_product.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d h,hh.ne'⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos
        (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d h)) hu,hdR⟩
  calc
    _ = ∑ p ∈ (commonConductorCarrier h R).image f,
        ((p.1:ℝ)/h)*(E (p.1*p.2)/((p.1*p.2).totient:ℝ)) := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro d hd
      simp only [hf]
      rfl
    _ ≤ ∑ p ∈ h.divisors ×ˢ Icc 1 R,
        ((p.1:ℝ)/h)*(E (p.1*p.2)/((p.1*p.2).totient:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
        mul_nonneg (by positivity) (div_nonneg (hE _) (Nat.cast_nonneg _)))
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro u hu
      rw [mul_sum]
theorem common_conductor_sum_le (h R : ℕ) (hh : 0 < h) (hR : 1 ≤ R)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d) :
    (∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
      ∑ d ∈ (h*q).divisors, E d) ≤
    (1+Real.log R)^2 * ((h:ℝ)/h.totient) *
      ∑ u ∈ h.divisors, ((u:ℝ)/h) *
        ∑ v ∈ Icc 1 R, E (u*v)/((u*v).totient:ℝ) := by
  calc
    _ = ∑ d ∈ commonConductorCarrier h R, E d * commonConductorWeight h R d :=
      common_conductor_sum_eq h R hh E
    _ ≤ ∑ d ∈ commonConductorCarrier h R, E d *
        ((1+Real.log R)^2*((h:ℝ)/h.totient)*((d.gcd h:ℕ):ℝ)/(h:ℝ)/(d.totient:ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      exact mul_le_mul_of_nonneg_left (commonConductorWeight_le hh hR hd0) (hE d)
    _ = (1+Real.log R)^2*((h:ℝ)/h.totient) *
        ∑ d ∈ commonConductorCarrier h R, ((d.gcd h:ℕ):ℝ)/(h:ℝ) *
          (E d/(d.totient:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (common_conductor_reindex_le h R hh E hE) (by positivity)
theorem common_outer_weight_le (S : ℕ) (hS : 1 ≤ S) :
    (∑ h ∈ Icc 1 S, (1/(h:ℝ))*((h:ℝ)/h.totient) *
      ∑ u ∈ h.divisors, (u:ℝ)/h) ≤ (1+Real.log S)^4 := by
  have hpoint (h : ℕ) (hh : 0 < h) :
      (1/(h:ℝ))*((h:ℝ)/h.totient)*(∑ u ∈ h.divisors, (u:ℝ)/h) ≤
        (fouvryTau 4 h:ℝ)/h := by
    have hhR : 0 < (h:ℝ) := by exact_mod_cast hh
    have hphi : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
    have hsum : (∑ u ∈ h.divisors, (u:ℝ)/h) ≤ (h.divisors.card:ℝ) := by
      calc
        _ ≤ ∑ _u ∈ h.divisors, (1:ℝ) := by
          apply sum_le_sum
          intro u hu
          apply (div_le_one hhR).2
          exact_mod_cast Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hu)
        _ = _ := by simp
    have hratio : (h:ℝ)/(h.totient:ℝ) ≤ (h.divisors.card:ℝ) := by
      apply (div_le_iff₀ hphi).2
      have hhNat := le_totient_mul_fouvryTau_two h
      rw [fouvryTau_two] at hhNat
      exact_mod_cast (by simpa only [Nat.mul_comm] using hhNat)
    have hsq : (h.divisors.card:ℝ)^2 ≤ (fouvryTau 4 h:ℝ) := by
      have ht := fouvryTau_sq_le 2 h
      norm_num only [fouvryTau_two] at ht
      exact_mod_cast ht
    calc
      _ ≤ (1/(h:ℝ))*(h.divisors.card:ℝ)*(h.divisors.card:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity))
          hsum (by positivity) (by positivity)
      _ = (h.divisors.card:ℝ)^2/h := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hsq (Nat.cast_nonneg h)
  calc
    _ ≤ ∑ h ∈ Icc 1 S, (fouvryTau 4 h:ℝ)/h :=
      sum_le_sum (fun h hh => hpoint h (mem_Icc.mp hh).1)
    _ ≤ _ := by
      have h := sum_fouvryTau_div_le_real 4 (x:=(S:ℝ)) (by exact_mod_cast hS)
      have hi : Ioc 0 S = Icc 1 S := by
        ext n
        simp only [mem_Ioc,mem_Icc]
        omega
      simpa only [Nat.floor_natCast,hi] using h
theorem common_conductor_outer_budget (S R : ℕ) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d) {B : ℝ} (hB : 0 ≤ B)
    (hblock : ∀ h ∈ Icc 1 S, ∀ u ∈ h.divisors,
      (∑ v ∈ Icc 1 R, E (u*v)/((u*v).totient:ℝ)) ≤ B) :
    (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
      ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
        ∑ d ∈ (h*q).divisors, E d) ≤
      (1+Real.log R)^2 * B * (1+Real.log S)^4 := by
  have hpoint (h : ℕ) (hh : h ∈ Icc 1 S) :
      (1/(h:ℝ)) *
        (∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) * ∑ d ∈ (h*q).divisors, E d) ≤
      ((1+Real.log R)^2*B) *
        ((1/(h:ℝ))*((h:ℝ)/h.totient) * ∑ u ∈ h.divisors, (u:ℝ)/h) := by
    have hb : (∑ u ∈ h.divisors, ((u:ℝ)/h) *
        ∑ v ∈ Icc 1 R, E (u*v)/((u*v).totient:ℝ)) ≤
        (∑ u ∈ h.divisors, (u:ℝ)/h)*B := by
      rw [sum_mul]
      exact sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left
        (hblock h hh u hu) (by positivity))
    calc
      _ ≤ (1/(h:ℝ))*((1+Real.log R)^2*((h:ℝ)/h.totient) *
          ∑ u ∈ h.divisors, ((u:ℝ)/h) *
            ∑ v ∈ Icc 1 R, E (u*v)/((u*v).totient:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (common_conductor_sum_le h R (mem_Icc.mp hh).1 hR E hE) (by positivity)
      _ ≤ (1/(h:ℝ))*((1+Real.log R)^2*((h:ℝ)/h.totient) *
          ((∑ u ∈ h.divisors, (u:ℝ)/h)*B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
          (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ h ∈ Icc 1 S, ((1+Real.log R)^2*B) *
        ((1/(h:ℝ))*((h:ℝ)/h.totient) * ∑ u ∈ h.divisors, (u:ℝ)/h) :=
      sum_le_sum hpoint
    _ = ((1+Real.log R)^2*B) *
        ∑ h ∈ Icc 1 S, (1/(h:ℝ))*((h:ℝ)/h.totient) *
          ∑ u ∈ h.divisors, (u:ℝ)/h := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (common_outer_weight_le S hS) (by positivity)
end TwinH2.CommonModulusLS
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
noncomputable def commonDyadicCell (R k : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun v => Nat.log2 v = k)
theorem common_dyadic_index {R v : ℕ} (hv : v ∈ Icc 1 R) :
    Nat.log2 v < Nat.log2 R+1 := by
  have h := Nat.log_mono_right (b:=2) (mem_Icc.mp hv).2
  simp only [← Nat.log2_eq_log_two] at h
  omega
theorem common_dyadic_bounds {R k v : ℕ} (hv : v ∈ commonDyadicCell R k) :
    2^k ≤ v ∧ v ≤ 2*(2^k) ∧ 2^k ≤ R := by
  obtain ⟨hv,hk⟩ := mem_filter.mp hv
  have hv0 : 0 < v := (mem_Icc.mp hv).1
  have hlo : 2^k ≤ v := by rw [← hk]; exact Nat.log2_self_le hv0.ne'
  have hhi : v < 2^(k+1) := by rw [← hk]; exact Nat.lt_log2_self
  have he : 2^(k+1) = 2*(2^k) := by ring
  rw [he] at hhi
  exact ⟨hlo,hhi.le,hlo.trans (mem_Icc.mp hv).2⟩
theorem common_dyadic_sum_eq (R : ℕ) (F : ℕ → ℝ) :
    (∑ k ∈ range (Nat.log2 R+1), ∑ v ∈ commonDyadicCell R k, F v) =
      ∑ v ∈ Icc 1 R, F v := by
  simp_rw [commonDyadicCell,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have hidx := common_dyadic_index hv
  simp only [sum_ite_eq,mem_range,if_pos hidx]
theorem common_dyadic_image_subset {u R k : ℕ} (hu : 0 < u) :
    (commonDyadicCell R k).image (fun v => u*v) ⊆
      (Icc (u*(2^k)) (u*(2*(2^k)))).filter (fun q => u ∣ q) := by
  intro q hq
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  obtain ⟨hlo,hhi,hR⟩ := common_dyadic_bounds hv
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.mul_le_mul_left u hlo,Nat.mul_le_mul_left u hhi⟩,dvd_mul_right u v⟩
theorem common_dyadic_cell_le (u R k : ℕ) (hu : 0 < u)
    (F : ℕ → ℝ) (hF : ∀ q, 0 ≤ F q) :
    (∑ v ∈ commonDyadicCell R k, F (u*v)) ≤
      ∑ q ∈ (Icc (u*(2^k)) (u*(2*(2^k)))).filter (fun q => u ∣ q), F q := by
  have hi : ∀ v ∈ commonDyadicCell R k, ∀ w ∈ commonDyadicCell R k,
      u*v = u*w → v = w :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hu he
  calc
    _ = ∑ q ∈ (commonDyadicCell R k).image (fun v => u*v), F q :=
      (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (common_dyadic_image_subset hu)
      (fun q _ _ => hF q)
noncomputable def commonLogCost (u R : ℕ) : ℝ :=
  2*(Real.log ((u:ℝ)*(2*(R:ℝ))^2)/Real.log 2)+14
theorem commonLogCost_nonneg {u R : ℕ} (hu : 0 < u) (hR : 0 < R) :
    0 ≤ commonLogCost u R := by
  have ht : 1 ≤ (u:ℝ)*(2*(R:ℝ))^2 := by
    exact_mod_cast (Nat.mul_pos hu (pow_pos (by omega : 0 < 2*R) 2))
  have hl : 0 ≤ Real.log ((u:ℝ)*(2*(R:ℝ))^2)/Real.log 2 :=
    div_nonneg (Real.log_nonneg ht) (Real.log_pos (by norm_num)).le
  unfold commonLogCost
  positivity
theorem commonLogCost_mono {u U v V : ℕ}
    (hu : 0 < u) (hv : 0 < v) (huU : u ≤ U) (hvV : v ≤ V) :
    commonLogCost u v ≤ commonLogCost U V := by
  have hmul : (u:ℝ)*(2*(v:ℝ))^2 ≤ (U:ℝ)*(2*(V:ℝ))^2 := by
    exact_mod_cast Nat.mul_le_mul huU
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hvV) 2)
  have hl := Real.log_le_log (by positivity : 0 < (u:ℝ)*(2*(v:ℝ))^2) hmul
  have hd := div_le_div_of_nonneg_right hl (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  unfold commonLogCost
  linarith
end TwinH2.CommonModulusLS
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
noncomputable def commonPrimitiveEnergy (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2
theorem commonPrimitiveEnergy_nonneg (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) :
    0 ≤ commonPrimitiveEnergy a M N q := by
  unfold commonPrimitiveEnergy
  positivity
noncomputable def commonHighPrimitiveEnergy (H : ℝ)
    (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  if H < (q:ℝ) then commonPrimitiveEnergy a M N q else 0
theorem commonHighPrimitiveEnergy_nonneg (H : ℝ)
    (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) :
    0 ≤ commonHighPrimitiveEnergy H a M N q := by
  unfold commonHighPrimitiveEnergy
  split_ifs
  · exact commonPrimitiveEnergy_nonneg a M N q
  · rfl
noncomputable def commonHighCost (u R N : ℕ) (H : ℝ) : ℝ :=
  2*(N:ℝ)^2/H + 4*(N:ℝ)*(R:ℝ)*commonLogCost u R
theorem commonHighCost_nonneg {u R N : ℕ} {H : ℝ}
    (hu : 0 < u) (hR : 0 < R) (hH : 0 < H) :
    0 ≤ commonHighCost u R N H := by
  have hlog := commonLogCost_nonneg hu hR
  unfold commonHighCost
  positivity
theorem commonHighCost_mono_u {u U R N : ℕ} (H : ℝ)
    (hu : 0 < u) (hR : 0 < R) (huU : u ≤ U) :
    commonHighCost u R N H ≤ commonHighCost U R N H := by
  unfold commonHighCost
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (commonLogCost_mono hu hR huU le_rfl) (by positivity))
theorem common_high_dyadic_cell {u R : ℕ} (hu : 0 < u) (hR : 0 < R)
    (H : ℝ) (hH : 0 < H) (a : ℤ → ℂ) (M : ℤ) (N k : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ v ∈ commonDyadicCell R k,
      commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) ≤
      commonHighCost u R N H := by
  let V : ℕ := 2^k
  have hV : 0 < V := pow_pos (by norm_num) _
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  by_cases hhas : ∃ v ∈ commonDyadicCell R k, H < ((u*v:ℕ):ℝ)
  · obtain ⟨v,hv,hHv⟩ := hhas
    have hb := common_dyadic_bounds hv
    have hVleR : V ≤ R := hb.2.2
    have hVleRR : (V:ℝ) ≤ R := by exact_mod_cast hVleR
    have hvupper : (v:ℝ) ≤ 2*(V:ℝ) := by exact_mod_cast hb.2.1
    have hHden : H ≤ 2*((u:ℝ)*V) := by
      have hmul := mul_le_mul_of_nonneg_left hvupper huR.le
      push_cast at hHv
      nlinarith
    have hfirst : (N:ℝ)^2/((u:ℝ)*V) ≤ 2*(N:ℝ)^2/H := by
      apply (div_le_div_iff₀ (mul_pos huR hVR) hH).2
      nlinarith [mul_le_mul_of_nonneg_left hHden (sq_nonneg (N:ℝ))]
    have hlog := commonLogCost_mono hu hV le_rfl hVleR
    have hlog0 := commonLogCost_nonneg hu hV
    have hsecond : 4*(N:ℝ)*(V:ℝ)*commonLogCost u V ≤
        4*(N:ℝ)*(R:ℝ)*commonLogCost u R :=
      mul_le_mul (mul_le_mul_of_nonneg_left hVleRR (by positivity))
        hlog hlog0 (by positivity)
    calc
      _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          commonHighPrimitiveEnergy H a M N q/(q.totient:ℝ) :=
        common_dyadic_cell_le u R k hu
          (fun q => commonHighPrimitiveEnergy H a M N q/(q.totient:ℝ))
          (fun q => div_nonneg (commonHighPrimitiveEnergy_nonneg H a M N q)
            (Nat.cast_nonneg _))
      _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          (1/(q.totient:ℝ))*commonPrimitiveEnergy a M N q := by
        apply sum_le_sum
        intro q hq
        unfold commonHighPrimitiveEnergy
        split_ifs
        · exact le_of_eq (by ring)
        · simp only [zero_div]
          exact mul_nonneg (by positivity) (commonPrimitiveEnergy_nonneg a M N q)
      _ ≤ (N:ℝ)^2/((u:ℝ)*V) + 4*(N:ℝ)*(V:ℝ)*commonLogCost u V := by
        simpa only [commonPrimitiveEnergy,commonLogCost] using
          common_primitive_dyadic_unit_bound hu hV a M N ha
      _ ≤ _ := by
        unfold commonHighCost
        exact add_le_add hfirst hsecond
  · have hzero : (∑ v ∈ commonDyadicCell R k,
        commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) = 0 := by
      apply sum_eq_zero
      intro v hv
      have hn : ¬ H < ((u*v:ℕ):ℝ) := fun h => hhas ⟨v,hv,h⟩
      simp only [commonHighPrimitiveEnergy,if_neg hn,zero_div]
    rw [hzero]
    exact commonHighCost_nonneg hu hR hH
theorem common_primitive_high_conductor_bound {u R : ℕ}
    (hu : 0 < u) (hR : 0 < R) (H : ℝ) (hH : 0 < H)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ v ∈ Icc 1 R,
      commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) ≤
      ((Nat.log2 R+1:ℕ):ℝ)*commonHighCost u R N H := by
  rw [← common_dyadic_sum_eq R
    (fun v => commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ))]
  calc
    _ ≤ ∑ k ∈ range (Nat.log2 R+1), commonHighCost u R N H :=
      sum_le_sum (fun k hk => common_high_dyadic_cell hu hR H hH a M N k ha)
    _ = _ := by simp
theorem common_primitive_high_conductor_uniform {u S R : ℕ}
    (hu : 0 < u) (huS : u ≤ S) (hR : 0 < R) (H : ℝ) (hH : 0 < H)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ v ∈ Icc 1 R,
      commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) ≤
      ((Nat.log2 R+1:ℕ):ℝ)*commonHighCost S R N H :=
  (common_primitive_high_conductor_bound hu hR H hH a M N ha).trans
    (mul_le_mul_of_nonneg_left (commonHighCost_mono_u H hu hR huS) (by positivity))
theorem common_high_primitive_outer (S R : ℕ) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (H : ℝ) (hH : 0 < H) (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
      ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
        ∑ d ∈ (h*q).divisors, commonHighPrimitiveEnergy H a M N d) ≤
      (1+Real.log R)^2 *
        (((Nat.log2 R+1:ℕ):ℝ)*commonHighCost S R N H) *
          (1+Real.log S)^4 := by
  apply common_conductor_outer_budget S R hS hR
    (commonHighPrimitiveEnergy H a M N)
    (commonHighPrimitiveEnergy_nonneg H a M N)
  · exact mul_nonneg (Nat.cast_nonneg _) (commonHighCost_nonneg hS hR hH)
  · intro h hh u hu
    have hu0 : 0 < u := Nat.pos_of_mem_divisors hu
    have huS : u ≤ S := (Nat.le_of_dvd (mem_Icc.mp hh).1
      (Nat.dvd_of_mem_divisors hu)).trans (mem_Icc.mp hh).2
    exact common_primitive_high_conductor_uniform hu0 huS hR H hH a M N ha
end TwinH2.CommonModulusLS
end
section
open Finset Real Filter
open scoped BigOperators Classical Topology
namespace TwinH2.CommonModulusLS
noncomputable def commonHighConstant : ℝ :=
  2048*(1/Real.log 2+1)*(19+6/Real.log 2)
theorem commonHighConstant_pos : 0 < commonHighConstant := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold commonHighConstant
  positivity
noncomputable def commonHighOuterBound (S R N : ℕ) (H : ℝ) : ℝ :=
  (1+Real.log S)^2 *
    ((1+Real.log R)^2*(((Nat.log2 R+1:ℕ):ℝ)*commonHighCost S R N H)*
      (1+Real.log S)^4)
theorem commonLogCost_le_log {S R : ℕ} {Y : ℝ}
    (hS : 1 ≤ S) (hR : 1 ≤ R) (hSY : (S:ℝ) ≤ Y) (hRY : (R:ℝ) ≤ Y)
    (ht : 1 ≤ Real.log Y) :
    commonLogCost S R ≤ (18+6/Real.log 2)*Real.log Y := by
  have hS0 : 0 < (S:ℝ) := by exact_mod_cast hS
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hR
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hls := Real.log_le_log hS0 hSY
  have hlr := Real.log_le_log hR0 hRY
  have harg : Real.log ((S:ℝ)*(2*(R:ℝ))^2) ≤
      2*Real.log 2+3*Real.log Y := by
    rw [Real.log_mul hS0.ne' (by positivity),Real.log_pow,
      Real.log_mul (by norm_num : (2:ℝ)≠0) hR0.ne']
    norm_num only [Nat.cast_ofNat]
    linarith
  have hdiv := div_le_div_of_nonneg_right harg h2.le
  unfold commonLogCost
  calc
    _ ≤ 2*((2*Real.log 2+3*Real.log Y)/Real.log 2)+14 := by linarith
    _ = 18+(6/Real.log 2)*Real.log Y := by field_simp [h2.ne'] <;> ring
    _ ≤ _ := by nlinarith
theorem common_high_scalar_budget {Y X δ : ℝ} {S R N : ℕ}
    (hY : 1 ≤ Y) (ht : 1 ≤ Real.log Y) (hX : 0 ≤ X)
    (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hSY : (S:ℝ) ≤ Y) (hRY : (R:ℝ) ≤ Y)
    (hN : (N:ℝ) ≤ 2*X) (hRX : (R:ℝ) ≤ X/(Y^δ))
    (hgrowth : (Real.log Y)^72 ≤ Y^δ) :
    commonHighOuterBound S R N ((Real.log Y)^100) ≤
      commonHighConstant*X^2/(Real.log Y)^62 := by
  let t := Real.log Y
  let κ : ℝ := 1/Real.log 2+1
  let ell : ℝ := 18+6/Real.log 2
  have ht1 : 1 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have hY0 : 0 < Y := by linarith
  have hyδ : 0 < Y^δ := Real.rpow_pos_of_pos hY0 _
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hl : 0 < ell := by dsimp [ell]; positivity
  have hS0 : 0 < (S:ℝ) := by exact_mod_cast hS
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hR
  have hls : Real.log S ≤ t := Real.log_le_log hS0 hSY
  have hlr : Real.log R ≤ t := Real.log_le_log hR0 hRY
  have hls0 : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast hS)
  have hlr0 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have hlsb : 1+Real.log S ≤ 2*t := by linarith
  have hlrb : 1+Real.log R ≤ 2*t := by linarith
  have hK : ((Nat.log2 R+1:ℕ):ℝ) ≤ κ*t := by
    have hn : (Nat.log2 R:ℝ) ≤ Real.log R/Real.log 2 := Real.log2_le_logb R
    have hd := div_le_div_of_nonneg_right hlr h2.le
    calc
      _ = (Nat.log2 R:ℝ)+1 := by simp only [Nat.cast_add,Nat.cast_one]
      _ ≤ t/Real.log 2+1 := by linarith
      _ ≤ t/Real.log 2+t := by linarith
      _ = _ := by dsimp [κ]; ring
  have hlog : commonLogCost S R ≤ ell*t := commonLogCost_le_log hS hR hSY hRY ht
  have hpref :
      (1+Real.log S)^2*((1+Real.log R)^2*((Nat.log2 R+1:ℕ):ℝ)*
        (1+Real.log S)^4) ≤ 256*κ*t^9 := by
    calc
      _ ≤ (2*t)^2*((2*t)^2*(κ*t)*(2*t)^4) := by gcongr
      _ = _ := by ring
  have hNsq : (N:ℝ)^2 ≤ 4*X^2 := by
    calc
      _ ≤ (2*X)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
      _ = _ := by ring
  have hNR : (N:ℝ)*(R:ℝ) ≤ 2*X^2/(Y^δ) := by
    calc
      _ ≤ (2*X)*(X/(Y^δ)) :=
        mul_le_mul hN hRX (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hcost : commonHighCost S R N (t^100) ≤
      8*X^2/t^100 + 8*ell*X^2*t/(Y^δ) := by
    unfold commonHighCost
    calc
      _ ≤ 2*(4*X^2)/t^100 + 4*(2*X^2/(Y^δ))*(ell*t) := by
        apply add_le_add
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNsq (by norm_num)) (by positivity)
        · have hm := mul_le_mul
            (mul_le_mul_of_nonneg_left hNR (by norm_num : (0:ℝ)≤4))
            hlog (commonLogCost_nonneg hS hR) (by positivity)
          simpa only [mul_assoc] using hm
      _ = _ := by ring
  have hfirst : X^2/t^91 ≤ X^2/t^62 :=
    div_le_div_of_nonneg_left (sq_nonneg X) (by positivity)
      (pow_le_pow_right₀ ht1 (by norm_num : 62 ≤ 91))
  have hsecond0 : t^10/(Y^δ) ≤ 1/t^62 := by
    apply (div_le_div_iff₀ hyδ (pow_pos ht0 _)).2
    change t^10*t^62 ≤ 1*(Y^δ)
    have hg : t^72 ≤ Y^δ := hgrowth
    convert hg using 1 <;> ring
  have hsecond : ell*X^2*t^10/(Y^δ) ≤ ell*X^2/t^62 := by
    calc
      _ = (ell*X^2)*(t^10/(Y^δ)) := by ring
      _ ≤ (ell*X^2)*(1/t^62) := mul_le_mul_of_nonneg_left hsecond0 (by positivity)
      _ = _ := by ring
  change commonHighOuterBound S R N (t^100) ≤ commonHighConstant*X^2/t^62
  calc
    _ = ((1+Real.log S)^2*((1+Real.log R)^2*((Nat.log2 R+1:ℕ):ℝ)*
          (1+Real.log S)^4))*commonHighCost S R N (t^100) := by
      unfold commonHighOuterBound
      ring
    _ ≤ (256*κ*t^9)*(8*X^2/t^100+8*ell*X^2*t/(Y^δ)) :=
      mul_le_mul hpref hcost (commonHighCost_nonneg hS hR (pow_pos ht0 _)) (by positivity)
    _ = 2048*κ*(X^2/t^91+ell*X^2*t^10/(Y^δ)) := by
      field_simp [ht0.ne',hyδ.ne'] <;> ring
    _ ≤ 2048*κ*(X^2/t^62+ell*X^2/t^62) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
    _ = _ := by dsimp [commonHighConstant,κ,ell]; ring
theorem common_high_outer_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X : ℝ) (S R N : ℕ),
      0 ≤ X → 1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (N:ℝ) ≤ 2*X → (R:ℝ) ≤ X/(Y^δ) →
      commonHighOuterBound S R N ((Real.log Y)^100) ≤
        commonHighConstant*X^2/(Real.log Y)^62 := by
  have hg := (isLittleO_log_rpow_rpow_atTop ((72:ℕ):ℝ) hδ).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [hg,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Real.exp 1)]
    with Y hgrowth hY hYe
  have hY0 : 0 < Y := by linarith
  have ht : 1 ≤ Real.log Y := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hYe
  have hp : (Real.log Y)^72 ≤ Y^δ := by
    have hpa : |(Real.log Y)^72| ≤ Y^δ := by
      simpa only [Real.rpow_natCast,Real.norm_eq_abs,one_mul,
        abs_of_nonneg (Real.rpow_nonneg hY0.le δ)] using hgrowth
    exact (le_abs_self _).trans hpa
  intro X S R N hX hS hR hSY hRY hN hRX
  exact common_high_scalar_budget hY ht hX hS hR hSY hRY hN hRX hp
theorem common_high_primitive_outer_log62 (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X : ℝ) (S R N : ℕ) (a : ℤ → ℂ) (M : ℤ),
      0 ≤ X → 1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (N:ℝ) ≤ 2*X → (R:ℝ) ≤ X/(Y^δ) →
      (∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) →
      (1+Real.log S)^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
            ∑ d ∈ (h*q).divisors,
              commonHighPrimitiveEnergy ((Real.log Y)^100) a M N d) ≤
        commonHighConstant*X^2/(Real.log Y)^62 := by
  filter_upwards [common_high_outer_eventually δ hδ,eventually_ge_atTop (Real.exp 1)]
    with Y hbound hYe
  have ht : 1 ≤ Real.log Y := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hYe
  intro X S R N a M hX hS hR hSY hRY hN hRX ha
  calc
    _ ≤ commonHighOuterBound S R N ((Real.log Y)^100) :=
      mul_le_mul_of_nonneg_left
        (common_high_primitive_outer S R hS hR ((Real.log Y)^100)
          (pow_pos (by linarith) _) a M N ha) (sq_nonneg _)
    _ ≤ _ := hbound X S R N hX hS hR hSY hRY hN hRX
end TwinH2.CommonModulusLS
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open TwinH2.Linnik
noncomputable def commonFinitePrimeEnergy (P : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ χ ∈ (primitiveCharacters d).erase 1, ‖finitePrimeCharacterSum P d χ‖^2
theorem commonFinitePrimeEnergy_nonneg (P : Finset ℕ) (d : ℕ) :
    0 ≤ commonFinitePrimeEnergy P d := by
  unfold commonFinitePrimeEnergy
  positivity
theorem common_finite_prime_energy_le (P : Finset ℕ) {d : ℕ} (hd : 0 < d) {T : ℝ}
    (hχ : ∀ χ ∈ (primitiveCharacters d).erase 1, ‖finitePrimeCharacterSum P d χ‖ ≤ T) :
    commonFinitePrimeEnergy P d ≤ (d:ℝ)*T^2 := by
  letI : NeZero d := ⟨hd.ne'⟩
  letI : DecidableEq (DirichletCharacter ℂ d) := Classical.decEq _
  have hErase :
      (primitiveCharacters d).erase 1 =
        @Finset.erase (DirichletCharacter ℂ d) (fun a b => FunLike.toDecidableEq a b)
          (primitiveCharacters d) 1 := by
    apply Finset.ext
    intro chi
    simp only [Finset.mem_erase]
  have hc : (((primitiveCharacters d).erase 1).card:ℝ) ≤ d := by
    rw [hErase]
    exact_mod_cast (BombieriVinogradov.DirichletCharacter.card_primitive_nonprincipal_le_totient
      (N:=d)).trans (Nat.totient_le d)
  unfold commonFinitePrimeEnergy
  calc
    _ ≤ ∑ _χ ∈ (primitiveCharacters d).erase 1, T^2 :=
      sum_le_sum (fun χ hh => pow_le_pow_left₀ (norm_nonneg _) (hχ χ hh) 2)
    _ = (((primitiveCharacters d).erase 1).card:ℝ)*T^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg T)
noncomputable def commonLowEnergy (H : ℝ) (E : ℕ → ℝ) (d : ℕ) : ℝ :=
  if (d:ℝ) ≤ H then E d else 0
theorem common_low_divisor_sum_le (G : ℕ) {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d)
    (hpoint : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ H → E d ≤ (d:ℝ)*K) :
    (∑ d ∈ G.divisors, commonLowEnergy H E d) ≤ H^2*K := by
  have hsub : G.divisors.filter (fun d : ℕ => (d:ℝ) ≤ H) ⊆ Icc 1 ⌊H⌋₊ := by
    intro d hd
    obtain ⟨hd,hHd⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_floor hHd⟩
  calc
    _ = ∑ d ∈ G.divisors.filter (fun d : ℕ => (d:ℝ) ≤ H), E d := by
      rw [sum_filter]
      rfl
    _ ≤ ∑ d ∈ Icc 1 ⌊H⌋₊, E d :=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hE d)
    _ ≤ ∑ _d ∈ Icc 1 ⌊H⌋₊, H*K := by
      apply sum_le_sum
      intro d hd
      have hdH : (d:ℝ) ≤ H :=
        (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le hH)
      exact (hpoint d (mem_Icc.mp hd).1 hdH).trans
        (mul_le_mul_of_nonneg_right hdH hK)
    _ = (⌊H⌋₊:ℝ)*(H*K) := by simp
    _ ≤ H*(H*K) := mul_le_mul_of_nonneg_right (Nat.floor_le hH) (mul_nonneg hH hK)
    _ = _ := by ring
theorem common_inv_totient_mul_le {h q : ℕ} (hh : 0 < h) (hq : 0 < q) :
    1/((h*q).totient:ℝ) ≤ (1/(h.totient:ℝ))*(1/(q.totient:ℝ)) := by
  have hhφ : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hqφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφ : (h.totient:ℝ)*q.totient ≤ (h*q).totient := by
    exact_mod_cast Nat.totient_super_multiplicative h q
  calc
    _ ≤ 1/((h.totient:ℝ)*q.totient) :=
      one_div_le_one_div_of_le (mul_pos hhφ hqφ) hφ
    _ = _ := by ring
theorem common_inv_totient_multiple_sum (h R : ℕ) (hh : 0 < h) (hR : 1 ≤ R) :
    (∑ q ∈ Icc 1 R, 1/((h*q).totient:ℝ)) ≤
      (1+Real.log R)^2/(h.totient:ℝ) := by
  calc
    _ ≤ ∑ q ∈ Icc 1 R, (1/(h.totient:ℝ))*(1/(q.totient:ℝ)) :=
      sum_le_sum (fun q hq => common_inv_totient_mul_le hh (mem_Icc.mp hq).1)
    _ = (1/(h.totient:ℝ))*(∑ q ∈ Icc 1 R, 1/(q.totient:ℝ)) := (mul_sum _ _ _).symm
    _ ≤ (1/(h.totient:ℝ))*(1+Real.log R)^2 :=
      mul_le_mul_of_nonneg_left (common_inv_totient_sum_le R hR) (by positivity)
    _ = _ := by ring
theorem common_harmonic_sum_le (S : ℕ) :
    (∑ h ∈ Icc 1 S, 1/(h:ℝ)) ≤ 1+Real.log S := by
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log S
theorem common_low_conductor_outer (S R : ℕ) (hS : 1 ≤ S) (hR : 1 ≤ R)
    {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d)
    (hpoint : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ H → E d ≤ (d:ℝ)*K) :
    (1+Real.log S)^2 *
      (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
        ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
          ∑ d ∈ (h*q).divisors, commonLowEnergy H E d) ≤
      H^2*K*(1+Real.log R)^2*(1+Real.log S)^3 := by
  have hinner (h : ℕ) (hh : 0 < h) :
      (∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
        ∑ d ∈ (h*q).divisors, commonLowEnergy H E d) ≤ H^2*K*(1+Real.log R)^2 := by
    have hφ : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
    have hφ1 : 1 ≤ (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
    have hmean : (∑ q ∈ Icc 1 R, 1/((h*q).totient:ℝ)) ≤ (1+Real.log R)^2 := by
      apply (common_inv_totient_multiple_sum h R hh hR).trans
      apply (div_le_iff₀ hφ).2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hφ1 (sq_nonneg (1+Real.log R))
    calc
      _ ≤ ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ))*(H^2*K) :=
        sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left
          (common_low_divisor_sum_le (h*q) hH hK E hE hpoint) (by positivity))
      _ = (H^2*K)*(∑ q ∈ Icc 1 R, 1/((h*q).totient:ℝ)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro q hq
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmean (by positivity)
  have hsum :
      (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
        ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
          ∑ d ∈ (h*q).divisors, commonLowEnergy H E d) ≤
      (H^2*K*(1+Real.log R)^2)*(1+Real.log S) := by
    calc
      _ ≤ ∑ h ∈ Icc 1 S, (1/(h:ℝ))*(H^2*K*(1+Real.log R)^2) :=
        sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left
          (hinner h (mem_Icc.mp hh).1) (by positivity))
      _ = (H^2*K*(1+Real.log R)^2)*(∑ h ∈ Icc 1 S, 1/(h:ℝ)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro h hh
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (common_harmonic_sum_le S) (by positivity)
  calc
    _ ≤ (1+Real.log S)^2*((H^2*K*(1+Real.log R)^2)*(1+Real.log S)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring
end TwinH2.CommonModulusLS
end
section
open Filter Finset
open scoped BigOperators Classical
namespace TwinH2.PrimeConditions
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem prime_interval_siegelWalfisz_power_scale {A eta : ℝ}
    (hA : 0 ≤ A) (heta : 0 < eta) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ a : ℝ, eta ≤ a →
      ∀ u v : ℝ, Y^a ≤ u → u ≤ v → v ≤ 2*Y^a →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          (classDefect q r p : ℂ)‖ ≤
        C*Y^a*(d.divisors.card:ℝ)/(Real.log Y)^A := by
  obtain ⟨C,hC,he⟩ := prime_interval_siegelWalfisz_complex A
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp he
  have hpeta : 0 < eta^A := Real.rpow_pos_of_pos heta _
  refine ⟨C/eta^A,div_pos hC hpeta,?_⟩
  have ht := (tendsto_rpow_atTop heta).eventually_ge_atTop T₀
  filter_upwards [ht,eventually_ge_atTop (3:ℝ)] with Y hscale hY3
  intro a ha u v hTu huv hvT q d hq hd r hr
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hL0 : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlarge : T₀ ≤ Y^a :=
    hscale.trans (Real.rpow_le_rpow_of_exponent_le hY1 ha)
  have hlog : Real.log (Y^a) = a*Real.log Y := Real.log_rpow hY0 a
  have hpow : eta^A*(Real.log Y)^A ≤ (Real.log (Y^a))^A := by
    rw [← Real.mul_rpow heta.le hL0.le,hlog]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right ha hL0.le) hA
  have hden : 0 < eta^A*(Real.log Y)^A := by positivity
  calc
    _ ≤ C*Y^a*(d.divisors.card:ℝ)/(Real.log (Y^a))^A :=
      hT₀ (Y^a) hlarge u v hTu huv hvT q d hq hd r hr
    _ ≤ C*Y^a*(d.divisors.card:ℝ)/(eta^A*(Real.log Y)^A) :=
      div_le_div_of_nonneg_left (by positivity) hden hpow
    _ = _ := by ring
end
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem boxPrime_siegelWalfisz_short_scale {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ a : ℝ, (9/100:ℝ) ≤ a →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ (TwinH2.boxPrimes (Y^a)).filter (fun p => p.Coprime d),
          (classDefect q r p : ℂ)‖ ≤
        C*Y^a*(d.divisors.card:ℝ)/(Real.log Y)^A := by
  obtain ⟨C,hC,he⟩ := prime_interval_siegelWalfisz_power_scale
    hA (by norm_num : (0:ℝ)<9/100)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop (3:ℝ)] with Y hY hY3
  intro a ha q d hq hd r hr
  have hY0 : 0 ≤ Y := by linarith
  rw [boxPrimes_eq_shortPrimeInterval (Real.rpow_nonneg hY0 _)]
  exact hY a ha (Y^a) (2*Y^a) le_rfl
    (by nlinarith [Real.rpow_nonneg hY0 a]) le_rfl q d hq hd r hr
end
end TwinH2.PrimeConditions
end
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem boxPrime_character_siegelWalfisz_short_scale {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ a : ℝ, (9/100:ℝ) ≤ a →
      ∀ q d : ℕ, 0 < q → 0 < d → (q : ℝ) ≤ (log Y)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ (TwinH2.boxPrimes (Y^a)).filter (fun p => p.Coprime d),
          χ (p : ZMod q)‖ ≤
        C*Y^a*(d.divisors.card:ℝ)/(log Y)^A := by
  obtain ⟨C,hC,he⟩ := boxPrime_siegelWalfisz_short_scale (add_nonneg hA hB)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop (3:ℝ)] with Y hY hY3
  intro a ha q d hq hd hqB χ hχ
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < log Y := Real.log_pos (by linarith)
  have hAp : 0 < (log Y)^A := Real.rpow_pos_of_pos hlog _
  have hBp : 0 < (log Y)^B := Real.rpow_pos_of_pos hlog _
  have hK : 0 ≤ C*Y^a*(d.divisors.card:ℝ)/(log Y)^(A+B) := by positivity
  calc
    _ ≤ (q:ℝ)*(C*Y^a*(d.divisors.card:ℝ)/(log Y)^(A+B)) :=
      character_norm_le_residue_bound _ hq χ hχ hK
        (fun r hr => hY a ha q d hq hd r hr)
    _ ≤ (log Y)^B*(C*Y^a*(d.divisors.card:ℝ)/(log Y)^(A+B)) :=
      mul_le_mul_of_nonneg_right hqB hK
    _ = _ := by
      rw [Real.rpow_add hlog]
      field_simp
end
end TwinH2.PrimeConditions
end
section
open Finset Real Filter
open scoped BigOperators Classical Topology
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open TwinH2.Linnik TwinH2.PrimeConditions
theorem common_low_scalar_budget {Y C X : ℝ} {S R : ℕ}
    (ht : 1 ≤ Real.log Y) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hSY : (S:ℝ) ≤ Y) (hRY : (R:ℝ) ≤ Y) :
    ((Real.log Y)^100)^2 * (C*X/(Real.log Y)^200)^2 *
      (1+Real.log R)^2 * (1+Real.log S)^3 ≤
        32*C^2*X^2/(Real.log Y)^62 := by
  let t := Real.log Y
  have ht1 : 1 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have hS0 : 0 < (S:ℝ) := by exact_mod_cast hS
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hR
  have hls : Real.log S ≤ t := Real.log_le_log hS0 hSY
  have hlr : Real.log R ≤ t := Real.log_le_log hR0 hRY
  have hls0 : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast hS)
  have hlr0 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have hlsb : 1+Real.log S ≤ 2*t := by linarith
  have hlrb : 1+Real.log R ≤ 2*t := by linarith
  change (t^100)^2*(C*X/t^200)^2*(1+Real.log R)^2*(1+Real.log S)^3 ≤
    32*C^2*X^2/t^62
  calc
    _ ≤ (t^100)^2*(C*X/t^200)^2*(2*t)^2*(2*t)^3 := by gcongr
    _ = 32*C^2*X^2/t^195 := by field_simp [ht0.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ ht1 (by norm_num : 62 ≤ 195))
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem common_low_prime_outer_log62 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (1+Real.log S)^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
            ∑ d ∈ (h*q).divisors,
              commonLowEnergy ((Real.log Y)^100)
                (commonFinitePrimeEnergy (TwinH2.boxPrimes (Y^a))) d) ≤
        C*(Y^a)^2/(Real.log Y)^62 := by
  obtain ⟨C,hC,hSW⟩ :=
    boxPrime_character_siegelWalfisz_short_scale
      (A:=((200:ℕ):ℝ)) (B:=((100:ℕ):ℝ)) (by norm_num) (by norm_num)
  refine ⟨32*C^2,by positivity,?_⟩
  filter_upwards [hSW,eventually_ge_atTop (Real.exp 1)] with Y hSW hYe
  have ht : 1 ≤ Real.log Y := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hYe
  intro a S R ha hS hR hSY hRY
  let P := TwinH2.boxPrimes (Y^a)
  have hp (d : ℕ) (hd : 0 < d) (hdH : (d:ℝ) ≤ (Real.log Y)^100) :
      commonFinitePrimeEnergy P d ≤
        (d:ℝ)*(C*Y^a/(Real.log Y)^200)^2 := by
    apply common_finite_prime_energy_le P hd
    intro χ hχ
    have hh := hSW a ha d 1 hd (by norm_num)
      (by simpa only [Real.rpow_natCast] using hdH) χ (mem_erase.mp hχ).1
    simpa [P,finitePrimeCharacterSum,Real.rpow_natCast] using hh
  calc
    _ ≤ ((Real.log Y)^100)^2*(C*Y^a/(Real.log Y)^200)^2 *
        (1+Real.log R)^2*(1+Real.log S)^3 :=
      common_low_conductor_outer S R hS hR (by positivity) (sq_nonneg _)
        (commonFinitePrimeEnergy P) (commonFinitePrimeEnergy_nonneg P) hp
    _ ≤ _ := common_low_scalar_budget ht hS hR hSY hRY
end
end TwinH2.CommonModulusLS
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open TwinH2.Linnik
noncomputable def commonFiniteCoefficient (P : Finset ℕ) (n : ℤ) : ℂ :=
  if n.toNat ∈ P then 1 else 0
theorem commonFiniteCoefficient_norm (P : Finset ℕ) (n : ℤ) :
    ‖commonFiniteCoefficient P n‖ ≤ 1 := by
  unfold commonFiniteCoefficient
  split_ifs <;> norm_num
theorem common_finite_character_eq_interval (P : Finset ℕ) (N : ℕ)
    (hP : P ⊆ Icc 1 N) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    finitePrimeCharacterSum P q χ =
      intervalCharacterSum (commonFiniteCoefficient P) 0 N q χ := by
  have hs :
      (∑ p ∈ Icc 1 N, if p ∈ P then χ (p : ZMod q) else 0) =
        intervalCharacterSum (commonFiniteCoefficient P) 0 N q χ := by
    unfold intervalCharacterSum
    refine sum_bij (fun p _ => (p:ℤ)) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := mem_Icc.mp hp
      apply mem_Ioc.mpr
      constructor
      · exact_mod_cast hp'.1
      · simpa only [zero_add] using (Int.ofNat_le.mpr hp'.2)
    · intro p hp r hr he
      exact_mod_cast he
    · intro n hn
      have hn' := mem_Ioc.mp hn
      have hn0 : 0 ≤ n := le_of_lt hn'.1
      refine ⟨n.toNat,mem_Icc.mpr ⟨?_,?_⟩,Int.toNat_of_nonneg hn0⟩
      · have hncast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
        omega
      · exact Int.toNat_le.mpr (by simpa only [zero_add] using hn'.2)
    · intro p hp
      simp [commonFiniteCoefficient]
  calc
    _ = ∑ p ∈ (Icc 1 N).filter (fun p => p ∈ P), χ (p : ZMod q) := by
      have he : (Icc 1 N).filter (fun p => p ∈ P) = P := by
        ext p
        simp only [mem_filter]
        exact ⟨fun hp => hp.2,fun hp => ⟨hP hp,hp⟩⟩
      rw [he]
      rfl
    _ = ∑ p ∈ Icc 1 N, if p ∈ P then χ (p : ZMod q) else 0 := sum_filter _ _
    _ = _ := hs
theorem common_finite_energy_le_interval (P : Finset ℕ) (N : ℕ)
    (hP : P ⊆ Icc 1 N) (d : ℕ) :
    commonFinitePrimeEnergy P d ≤
      commonPrimitiveEnergy (commonFiniteCoefficient P) 0 N d := by
  unfold commonFinitePrimeEnergy commonPrimitiveEnergy
  calc
    _ = ∑ χ ∈ (primitiveCharacters d).erase 1,
        ‖intervalCharacterSum (commonFiniteCoefficient P) 0 N d χ‖^2 := by
      apply sum_congr rfl
      intro χ hχ
      rw [common_finite_character_eq_interval P N hP d χ]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun _ _ _ => by positivity)
theorem common_finite_energy_low_high (P : Finset ℕ) (N : ℕ)
    (hP : P ⊆ Icc 1 N) (H : ℝ) (d : ℕ) :
    commonFinitePrimeEnergy P d ≤
      commonLowEnergy H (commonFinitePrimeEnergy P) d +
        commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N d := by
  by_cases hd : (d:ℝ) ≤ H
  · have hh : ¬ H < (d:ℝ) := not_lt.mpr hd
    simp only [commonLowEnergy,if_pos hd,commonHighPrimitiveEnergy,if_neg hh,add_zero]
    exact le_rfl
  · have hh : H < (d:ℝ) := lt_of_not_ge hd
    simp only [commonLowEnergy,if_neg hd,commonHighPrimitiveEnergy,if_pos hh,zero_add]
    exact common_finite_energy_le_interval P N hP d
noncomputable def commonOuterEnergy (S R : ℕ) (E : ℕ → ℝ) : ℝ :=
  (1+Real.log S)^2 *
    (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
      ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
        ∑ d ∈ (h*q).divisors, E d)
theorem commonOuterEnergy_mono (S R : ℕ) {E F : ℕ → ℝ}
    (hEF : ∀ d, E d ≤ F d) :
    commonOuterEnergy S R E ≤ commonOuterEnergy S R F := by
  unfold commonOuterEnergy
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro q hq
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum (fun d hd => hEF d)
theorem commonOuterEnergy_add (S R : ℕ) (E F : ℕ → ℝ) :
    commonOuterEnergy S R (fun d => E d+F d) =
      commonOuterEnergy S R E + commonOuterEnergy S R F := by
  unfold commonOuterEnergy
  simp only [sum_add_distrib,mul_add]
end TwinH2.CommonModulusLS
end
section
open Finset Real Filter
open scoped BigOperators Classical Topology
namespace TwinH2.CommonModulusLS
open TwinH2.Linnik
theorem commonOuterEnergy_eq_primitiveDivisor (P : Finset ℕ) (S R : ℕ) :
    commonOuterEnergy S R (commonFinitePrimeEnergy P) =
      (1+Real.log S)^2 *
        ∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R, primitiveDivisorCharacterEnergy P (h*q) := by
  unfold commonOuterEnergy
  congr 1
  apply sum_congr rfl
  intro h hh
  congr 1
  apply sum_congr rfl
  intro q hq
  unfold primitiveDivisorCharacterEnergy commonFinitePrimeEnergy
  ring
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem common_boxPrime_character_energy_log62 (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (R:ℝ) ≤ Y^(a-δ) →
      (1+Real.log S)^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R,
            primitiveDivisorCharacterEnergy (TwinH2.boxPrimes (Y^a)) (h*q)) ≤
        C*Y^(2*a)/(Real.log Y)^62 := by
  obtain ⟨Cl,hCl,hLow⟩ := common_low_prime_outer_log62
  refine ⟨Cl+commonHighConstant,add_pos hCl commonHighConstant_pos,?_⟩
  filter_upwards [hLow,common_high_primitive_outer_log62 δ hδ,eventually_ge_atTop (2:ℝ)]
    with Y hLow hHigh hY
  intro a S R ha hS hR hSY hRY hRcut
  have hY0 : 0 < Y := by linarith
  let X := Y^a
  let P := TwinH2.boxPrimes X
  let N : ℕ := ⌊2*X⌋₊
  let H := (Real.log Y)^100
  have hX : 0 < X := Real.rpow_pos_of_pos hY0 _
  have hP : P ⊆ Icc 1 N := by
    intro p hp
    exact (mem_filter.mp hp).1
  have hN : (N:ℝ) ≤ 2*X := Nat.floor_le (by positivity)
  have hRX : (R:ℝ) ≤ X/(Y^δ) := by
    simpa only [Real.rpow_sub hY0] using hRcut
  have hlo :
      commonOuterEnergy S R (commonLowEnergy H (commonFinitePrimeEnergy P)) ≤
        Cl*X^2/(Real.log Y)^62 :=
    hLow a S R ha hS hR hSY hRY
  have hhi :
      commonOuterEnergy S R
        (commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N) ≤
        commonHighConstant*X^2/(Real.log Y)^62 :=
    hHigh X S R N (commonFiniteCoefficient P) 0 hX.le hS hR hSY hRY hN hRX
      (fun n hn => commonFiniteCoefficient_norm P n)
  have htotal : commonOuterEnergy S R (commonFinitePrimeEnergy P) ≤
      (Cl+commonHighConstant)*X^2/(Real.log Y)^62 := by
    calc
      _ ≤ commonOuterEnergy S R (fun d =>
          commonLowEnergy H (commonFinitePrimeEnergy P) d +
            commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N d) :=
        commonOuterEnergy_mono S R (fun d => common_finite_energy_low_high P N hP H d)
      _ = commonOuterEnergy S R (commonLowEnergy H (commonFinitePrimeEnergy P)) +
          commonOuterEnergy S R (commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N) :=
        commonOuterEnergy_add S R _ _
      _ ≤ Cl*X^2/(Real.log Y)^62+commonHighConstant*X^2/(Real.log Y)^62 :=
        add_le_add hlo hhi
      _ = _ := by ring
  have hpow : X^2 = Y^(2*a) := by
    dsimp [X]
    rw [pow_two,← Real.rpow_add hY0]
    congr 1
    ring
  rw [commonOuterEnergy_eq_primitiveDivisor P S R,hpow] at htotal
  exact htotal
end
end TwinH2.CommonModulusLS
end
section
open Filter Real
open scoped Topology
namespace TwinH2.Linnik
theorem power_gap_log_saving {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : ℝ,
      K * Y^(1+a-ε) * log Y ≤ Y^(1+a)/(log Y)^k := by
  have hK1 : 0 < K+1 := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop ((k+1:ℕ):ℝ) hε).bound
    (by positivity : (0:ℝ) < 1/(K+1))
  filter_upwards [h,eventually_ge_atTop (Real.exp 1)] with Y hh hY
  have hY1 : 1 < Y :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < log Y := Real.log_pos hY1
  have hh' : (log Y)^(k+1) ≤ (1/(K+1))*Y^ε := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hY0.le ε)] using hh
  have hfrac : K*(1/(K+1)) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one hK1).mpr (by linarith)
  have hp : K*(log Y)^(k+1) ≤ Y^ε := by
    calc
      _ ≤ K*((1/(K+1))*Y^ε) := mul_le_mul_of_nonneg_left hh' hK
      _ = (K*(1/(K+1)))*Y^ε := by ring
      _ ≤ 1*Y^ε := mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hY0.le _)
      _ = _ := one_mul _
  intro a
  apply (le_div_iff₀ (pow_pos hL0 k)).mpr
  calc
    _ = Y^(1+a-ε) * (K*(log Y)^(k+1)) := by rw [pow_succ]; ring
    _ ≤ Y^(1+a-ε)*Y^ε := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hY0.le _)
    _ = Y^(1+a) := by
      rw [← Real.rpow_add hY0]
      congr 1
      ring
end TwinH2.Linnik
end
section
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem zero_constant_harmonic_bound (R S : ℕ) :
    (1+log (S:ℝ))^2 *
      (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R, (216:ℝ)) ≤
      216*(R:ℝ)*(1+log (S:ℝ))^3 := by
  have hc : (∑ q ∈ Icc 1 R, (216:ℝ)) = 216*(R:ℝ) := by simp [mul_comm]
  have hh : commonHarmonic S ≤ 1+log (S:ℝ) :=
    BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log S
  calc
    _ = 216*(R:ℝ)*(1+log (S:ℝ))^2*commonHarmonic S := by
      rw [hc,← sum_mul]
      unfold commonHarmonic
      ring
    _ ≤ 216*(R:ℝ)*(1+log (S:ℝ))^2*(1+log (S:ℝ)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring
theorem zero_constant_log62 :
    ∀ᶠ Y : ℝ in atTop, ∀ (a : ℝ) (S R : ℕ),
      (9/100:ℝ) ≤ a → 1 ≤ S → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y^a →
      (1+log (S:ℝ))^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R, (216:ℝ)) ≤
        Y^(2*a)/(log Y)^62 := by
  have he := power_gap_log_saving (ε := 9/100) (K := 1728)
    (by norm_num) (by norm_num) 64
  filter_upwards [he,eventually_ge_atTop (Real.exp 1)] with Y hpay hY
  intro a S R ha hS hSY hRY
  have hY1 : 1 < Y :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hL : 1 ≤ log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  have hL0 : 0 < log Y := by linarith
  have hS1 : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hLS0 : 0 ≤ 1+log (S:ℝ) := by linarith [Real.log_nonneg hS1]
  have hLS : 1+log (S:ℝ) ≤ 2*log Y := by
    have hh := Real.log_le_log (by linarith : (0:ℝ)<S) hSY
    linarith
  have hLS3 := pow_le_pow_left₀ hLS0 hLS 3
  have hYa : Y^a ≤ Y^(2*a-9/100) :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  have hp := hpay (2*a-1)
  rw [show 1+(2*a-1)=2*a by ring] at hp
  calc
    _ ≤ 216*(R:ℝ)*(1+log (S:ℝ))^3 := zero_constant_harmonic_bound R S
    _ ≤ 216*Y^a*(1+log (S:ℝ))^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRY (by norm_num))
        (pow_nonneg hLS0 _)
    _ ≤ 216*Y^a*(2*log Y)^3 := mul_le_mul_of_nonneg_left hLS3 (by positivity)
    _ = 1728*Y^a*(log Y)^3 := by ring
    _ ≤ 1728*Y^(2*a-9/100)*(log Y)^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYa (by norm_num))
        (pow_nonneg hL0.le _)
    _ = (1728*Y^(2*a-9/100)*log Y)*(log Y)^2 := by ring
    _ ≤ (Y^(2*a)/(log Y)^64)*(log Y)^2 :=
      mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = Y^(2*a)/(log Y)^62 := by
      rw [show (64:ℕ)=62+2 by norm_num,pow_add]
      field_simp [hL0.ne']
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem weightedCenteredZeroMode_box_log62 (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a θ M : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a → θ ≤ 73/128 → 0 < M →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y → (R:ℝ) ≤ Y^(a-δ) →
      ∀ (D : Finset ℕ), (∀ d ∈ D, (d:ℝ) ≤ Y^θ) →
      ∀ (g : ℕ → ℂ), (∀ r ∈ Icc 1 S, ‖g r‖ ≤ 1) →
      ∀ (keep : ℕ → ℕ → ℕ → Prop),
      ‖weightedCenteredZeroMode (TwinH2.boxPrimes (Y^a)) D R S g keep M‖ ≤
        K*M*Y^(2*a)/(log Y)^62 := by
  obtain ⟨C,hC,hEnergy⟩ :=
    TwinH2.CommonModulusLS.common_boxPrime_character_energy_log62 δ hδ
  let K := |dyadicCutoffMass| *(4*C+1)+1
  have hK : 0 < K := by dsimp [K]; nlinarith [abs_nonneg dyadicCutoffMass]
  refine ⟨K,hK,?_⟩
  filter_upwards [hEnergy,zero_constant_log62,eventually_ge_atTop (2:ℝ)]
    with Y hEnergy hConstant hY
  intro a θ M S R ha hθ hM hS hR hSY hRY hRcut D hD g hg keep
  have hY1 : 1 < Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < log Y := Real.log_pos hY1
  let P := TwinH2.boxPrimes (Y^a)
  have hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p:ℝ) := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.2,(mem_filter.mp hp).2.1⟩
  have hE : (1+log (S:ℝ))^2 *
      (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
        primitiveDivisorCharacterEnergy P (q*h)) ≤ C*Y^(2*a)/(log Y)^62 := by
    simpa only [P,Nat.mul_comm] using hEnergy a S R ha hS hR hSY hRY hRcut
  have hRYa : (R:ℝ) ≤ Y^a := hRcut.trans
    (Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith))
  have hConst := hConstant a S R ha hS hSY hRYa
  have hAvg : (1+log (S:ℝ))^2 *
      (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
        (4*primitiveDivisorCharacterEnergy P (q*h)+216)) ≤
        (4*C+1)*Y^(2*a)/(log Y)^62 := by
    have hsplit (h : ℕ) :
        (1/(h:ℝ))*(∑ q ∈ Icc 1 R, (4*primitiveDivisorCharacterEnergy P (q*h)+216)) =
        4*((1/(h:ℝ))*∑ q ∈ Icc 1 R, primitiveDivisorCharacterEnergy P (q*h)) +
        (1/(h:ℝ))*∑ q ∈ Icc 1 R, (216:ℝ) := by
      rw [sum_add_distrib,← mul_sum]
      ring
    calc
      _ = 4*((1+log (S:ℝ))^2 *
          (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
            primitiveDivisorCharacterEnergy P (q*h))) +
          (1+log (S:ℝ))^2 *
          (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R, (216:ℝ)) := by
        simp_rw [hsplit]
        rw [sum_add_distrib,← mul_sum]
        ring
      _ ≤ 4*(C*Y^(2*a)/(log Y)^62)+Y^(2*a)/(log Y)^62 :=
        add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num)) hConst
      _ = _ := by ring
  calc
    _ ≤ M*|dyadicCutoffMass| *(1+log (S:ℝ))^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
          (4*primitiveDivisorCharacterEnergy P (q*h)+216)) :=
      weightedCenteredZeroMode_le hY1 ha hθ hM P D R S hP hD g hg keep
    _ = (M*|dyadicCutoffMass|)*((1+log (S:ℝ))^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
          (4*primitiveDivisorCharacterEnergy P (q*h)+216))) := by ring
    _ ≤ (M*|dyadicCutoffMass|)*((4*C+1)*Y^(2*a)/(log Y)^62) :=
      mul_le_mul_of_nonneg_left hAvg (mul_nonneg hM.le (abs_nonneg _))
    _ = (|dyadicCutoffMass| *(4*C+1))*M*Y^(2*a)/(log Y)^62 := by ring
    _ ≤ K*M*Y^(2*a)/(log Y)^62 := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hL0.le _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY0.le _)
      apply mul_le_mul_of_nonneg_right _ hM.le
      dsimp only [K]
      linarith
end
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
private theorem tau_mul_le (m n : ℕ) :
    ((m*n).divisors.card:ℝ) ≤ (m.divisors.card:ℝ)*(n.divisors.card:ℝ) := by
  exact_mod_cast (show (m*n).divisors.card ≤ m.divisors.card*n.divisors.card by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le)
theorem inv_totient_le_tau_div {n : ℕ} (hn : 0 < n) :
    (1:ℝ)/(n.totient:ℝ) ≤ (n.divisors.card:ℝ)/(n:ℝ) := by
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hφ : (0:ℝ)<n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  apply (div_le_div_iff₀ hφ hnR).mpr
  have h := le_totient_mul_fouvryTau_two n
  rw [fouvryTau_two] at h
  norm_num only [one_mul]
  exact_mod_cast (by simpa only [Nat.mul_comm] using h)
theorem tau_div_totient_le_sq {n : ℕ} (hn : 0 < n) :
    (n.divisors.card:ℝ)/(n.totient:ℝ) ≤ (n.divisors.card:ℝ)^2/(n:ℝ) := by
  have h := mul_le_mul_of_nonneg_left (inv_totient_le_tau_div hn)
    (Nat.cast_nonneg n.divisors.card)
  simpa only [mul_one_div, mul_div_assoc, pow_two] using h
theorem common_mixed_arithmetic_pointwise {q r : ℕ} (hq : 0<q) (hr : 0<r) :
    (q:ℝ)*((q*r).divisors.card:ℝ)/((q*r).totient:ℝ) ≤
      (q.divisors.card:ℝ)^2*((r.divisors.card:ℝ)^2/(r:ℝ)) := by
  have hq0 : (q:ℝ)≠0 := (Nat.cast_pos.mpr hq).ne'
  have hr0 : (r:ℝ)≠0 := (Nat.cast_pos.mpr hr).ne'
  calc
    _ ≤ (q:ℝ)*((q*r).divisors.card:ℝ)^2/(q*r:ℕ) := by
      simpa only [mul_div_assoc] using
        mul_le_mul_of_nonneg_left (tau_div_totient_le_sq (Nat.mul_pos hq hr))
          (Nat.cast_nonneg q)
    _ ≤ (q:ℝ)*((q.divisors.card:ℝ)*(r.divisors.card:ℝ))^2/(q*r:ℕ) := by
      gcongr
      exact tau_mul_le q r
    _ = _ := by push_cast; field_simp
theorem common_coprime_arithmetic_pointwise {q r s : ℕ}
    (hq : 0<q) (hr : 0<r) (hs : 0<s) :
    (q:ℝ)*(((q*r)*(q*s)).divisors.card:ℝ)/
      (((q*r).totient:ℝ)*((q*s).totient:ℝ)) ≤
      ((q.divisors.card:ℝ)^4/(q:ℝ))*
        ((r.divisors.card:ℝ)^2/(r:ℝ))*((s.divisors.card:ℝ)^2/(s:ℝ)) := by
  have hqr := Nat.mul_pos hq hr
  have hqs := Nat.mul_pos hq hs
  have ht := tau_mul_le (q*r) (q*s)
  have hi1 := inv_totient_le_tau_div hqr
  have hi2 := inv_totient_le_tau_div hqs
  have hq0 : (q:ℝ)≠0 := (Nat.cast_pos.mpr hq).ne'
  have hr0 : (r:ℝ)≠0 := (Nat.cast_pos.mpr hr).ne'
  have hs0 : (s:ℝ)≠0 := (Nat.cast_pos.mpr hs).ne'
  calc
    _ = (q:ℝ)*(((q*r)*(q*s)).divisors.card:ℝ)*
        (1/((q*r).totient:ℝ))*(1/((q*s).totient:ℝ)) := by ring
    _ ≤ (q:ℝ)*((q*r).divisors.card:ℝ)*((q*s).divisors.card:ℝ)*
        (((q*r).divisors.card:ℝ)/(q*r:ℕ))*
        (((q*s).divisors.card:ℝ)/(q*s:ℕ)) := by
      calc
        _ ≤ (q:ℝ)*(((q*r).divisors.card:ℝ)*((q*s).divisors.card:ℝ))*
            (((q*r).divisors.card:ℝ)/(q*r:ℕ))*
            (((q*s).divisors.card:ℝ)/(q*s:ℕ)) := by
          gcongr
        _ = _ := by ring
    _ = (q:ℝ)*((q*r).divisors.card:ℝ)^2*((q*s).divisors.card:ℝ)^2/
        ((q*r:ℕ)*(q*s:ℕ)) := by ring
    _ ≤ (q:ℝ)*((q.divisors.card:ℝ)*(r.divisors.card:ℝ))^2*
        ((q.divisors.card:ℝ)*(s.divisors.card:ℝ))^2/((q*r:ℕ)*(q*s:ℕ)) := by
      gcongr
      · exact tau_mul_le q r
      · exact tau_mul_le q s
    _ = _ := by push_cast; field_simp
theorem tau_sq_sum_le {R : ℝ} (hR : 1≤R) :
    (∑ n ∈ Ioc 0 ⌊R⌋₊, (n.divisors.card:ℝ)^2) ≤ R*(1+log R)^3 := by
  convert (sum_fouvryTau_sq_le_real (k:=2) (by norm_num) hR) using 1 <;>
    norm_num [fouvryTau_two]
theorem tau_power_recip_sum_le (j : ℕ) {R : ℝ} (hR : 1≤R) :
    (∑ n ∈ Ioc 0 ⌊R⌋₊, (n.divisors.card:ℝ)^j/(n:ℝ)) ≤ (1+log R)^(2^j) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊R⌋₊, (fouvryTau (2^j) n:ℝ)/(n:ℝ) := by
      apply sum_le_sum
      intro n hn
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      have h := fouvryTau_pow_le 2 j (mem_Ioc.mp hn).1.ne'
      rw [fouvryTau_two] at h
      exact_mod_cast h
    _ ≤ _ := sum_fouvryTau_div_le_real _ hR
theorem common_mixed_arithmetic_sum {R S : ℝ} (hR : 1≤R) (hS : 1≤S) :
    (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
      (q:ℝ)*((q*s).divisors.card:ℝ)/((q*s).totient:ℝ)) ≤
      R*S*(1+log R)^3*(1+log S)^4 := by
  have hLr : 0≤1+log R := by have := log_nonneg hR; linarith
  have hLs : 0≤1+log S := by have := log_nonneg hS; linarith
  have hinner : ∀ q∈Ioc 0 ⌊R⌋₊,
      (∑ s ∈ Ioc 0 ⌊S⌋₊, (q:ℝ)*((q*s).divisors.card:ℝ)/((q*s).totient:ℝ)) ≤
        (q.divisors.card:ℝ)^2*(1+log S)^4 := by
    intro q hq
    calc
      _ ≤ ∑ s ∈ Ioc 0 ⌊S⌋₊,
          (q.divisors.card:ℝ)^2*((s.divisors.card:ℝ)^2/(s:ℝ)) :=
        sum_le_sum (fun s hs => common_mixed_arithmetic_pointwise
          (mem_Ioc.mp hq).1 (mem_Ioc.mp hs).1)
      _ = (q.divisors.card:ℝ)^2*
          (∑ s ∈ Ioc 0 ⌊S⌋₊, (s.divisors.card:ℝ)^2/(s:ℝ)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (tau_power_recip_sum_le 2 hS) (sq_nonneg _)
  calc
    _ ≤ ∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ _r ∈ Ioc 0 ⌊S⌋₊,
        (q.divisors.card:ℝ)^2*(1+log S)^4 :=
      sum_le_sum (fun q hq => sum_le_sum (fun _ _ => hinner q hq))
    _ = (⌊S⌋₊:ℝ)*(∑ q ∈ Ioc 0 ⌊R⌋₊, (q.divisors.card:ℝ)^2)*(1+log S)^4 := by
      simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      simp only [← mul_sum, ← sum_mul]
      ring
    _ ≤ S*(R*(1+log R)^3)*(1+log S)^4 := by
      gcongr
      · exact Nat.floor_le (by linarith)
      · exact tau_sq_sum_le hR
    _ = _ := by ring
theorem common_coprime_arithmetic_sum {R S : ℝ} (hR : 1≤R) (hS : 1≤S) :
    (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
      (q:ℝ)*(((q*r)*(q*s)).divisors.card:ℝ)/
        (((q*r).totient:ℝ)*((q*s).totient:ℝ))) ≤
      (1+log R)^16*(1+log S)^8 := by
  have hLs : 0≤1+log S := by have := log_nonneg hS; linarith
  calc
    _ ≤ ∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
        ((q.divisors.card:ℝ)^4/(q:ℝ))*
          ((r.divisors.card:ℝ)^2/(r:ℝ))*((s.divisors.card:ℝ)^2/(s:ℝ)) :=
      sum_le_sum (fun q hq => sum_le_sum (fun r hr => sum_le_sum (fun s hs =>
        common_coprime_arithmetic_pointwise
          (mem_Ioc.mp hq).1 (mem_Ioc.mp hr).1 (mem_Ioc.mp hs).1)))
    _ = (∑ q ∈ Ioc 0 ⌊R⌋₊, (q.divisors.card:ℝ)^4/(q:ℝ))*
        (∑ r ∈ Ioc 0 ⌊S⌋₊, (r.divisors.card:ℝ)^2/(r:ℝ))*
        (∑ s ∈ Ioc 0 ⌊S⌋₊, (s.divisors.card:ℝ)^2/(s:ℝ)) := by
      simp only [← mul_sum, ← sum_mul]
    _ ≤ (1+log R)^16*(1+log S)^4*(1+log S)^4 := by
      gcongr
      · exact tau_power_recip_sum_le 4 hR
      · exact tau_power_recip_sum_le 2 hS
      · exact tau_power_recip_sum_le 2 hS
    _ = _ := by ring
theorem common_principal_arithmetic_sum {R S : ℝ} (hR : 1≤R) (hS : 1≤S) :
    (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
      (q:ℝ)*(
        ((q*s).divisors.card:ℝ)/((q*s).totient:ℝ)+
        ((q*r).divisors.card:ℝ)/((q*r).totient:ℝ)+
        (((q*r)*(q*s)).divisors.card:ℝ)/
          (((q*r).totient:ℝ)*((q*s).totient:ℝ)))) ≤
      2*R*S*(1+log R)^3*(1+log S)^4+(1+log R)^16*(1+log S)^8 := by
  have h1 := common_mixed_arithmetic_sum hR hS
  have h2 : (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
      (q:ℝ)*((q*r).divisors.card:ℝ)/((q*r).totient:ℝ)) ≤
      R*S*(1+log R)^3*(1+log S)^4 := by
    have he : (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
        (q:ℝ)*((q*r).divisors.card:ℝ)/((q*r).totient:ℝ)) =
        (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊,
          (q:ℝ)*((q*r).divisors.card:ℝ)/((q*r).totient:ℝ)) := by
      apply sum_congr rfl
      intro q _
      exact sum_comm
    rw [he]
    exact h1
  have h3 := common_coprime_arithmetic_sum hR hS
  simp only [mul_add, sum_add_distrib] at ⊢
  simp only [mul_div_assoc] at h1 h2 h3
  linarith
end TwinH2.Linnik
end
end
section
open Filter Real
open scoped Topology
namespace TwinH2.Linnik
theorem power_gap_polynomial_log_saving {ε K : ℝ}
    (hε : 0 < ε) (hK : 0  ≤  K) (j k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : ℝ,
      K*Y^(1+a-ε)*(log Y)^j  ≤  Y^(1+a)/(log Y)^k := by
  have hK1 : 0 < K+1 := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop ((k+j:ℕ):ℝ) hε).bound
    (by positivity : (0:ℝ)<1/(K+1))
  filter_upwards [h,eventually_ge_atTop (Real.exp 1)] with Y hh hY
  have hY1 : 1 < Y :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < log Y := log_pos hY1
  have hh' : (log Y)^(k+j)  ≤  (1/(K+1))*Y^ε := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hY0.le ε)] using hh
  have hfrac : K*(1/(K+1))  ≤  1 := by
    rw [mul_one_div]
    exact (div_le_one hK1).mpr (by linarith)
  have hp : K*(log Y)^(k+j)  ≤  Y^ε := by
    calc
      _  ≤  K*((1/(K+1))*Y^ε) := mul_le_mul_of_nonneg_left hh' hK
      _ = (K*(1/(K+1)))*Y^ε := by ring
      _  ≤  1*Y^ε := mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hY0.le _)
      _ = _ := one_mul _
  intro a
  apply (le_div_iff₀ (pow_pos hL0 k)).mpr
  calc
    _ = Y^(1+a-ε)*(K*(log Y)^(k+j)) := by rw [pow_add]; ring
    _  ≤  Y^(1+a-ε)*Y^ε := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hY0.le _)
    _ = Y^(1+a) := by rw [← Real.rpow_add hY0]; congr 1; ring
end TwinH2.Linnik
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical Topology
namespace TwinH2.Linnik
private theorem nat_Icc_one_eq_Ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext n
  simp only [mem_Icc,mem_Ioc]
  omega
theorem principal_pair_sum_arithmetic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M →
      ∀ P D : Finset ℕ, ∀ R S : ℝ, 1 ≤ R → 1 ≤ S →
      (∀ d ∈ D, 0 < d ∧ d.Coprime 2) →
      ∀ g : ℕ → ℂ, (∀ r ∈ Icc 1 ⌊S⌋₊, ‖g r‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
      ‖commonWeightedPairSum P D ⌊R⌋₊ ⌊S⌋₊ g keep (principalPairRemainder M)‖ ≤
        C*(P.card:ℝ)^2*
          (2*R*S*(1+log R)^3*(1+log S)^4+(1+log R)^16*(1+log S)^8) := by
  obtain ⟨C,hC,hpoint⟩ := principalPairRemainder_uniform
  refine ⟨C,hC,fun M hM P D R S hR hS hD g hg keep => ?_⟩
  let B : ℕ → ℕ → ℝ := fun d1 d2 =>
    C*((d2.divisors.card:ℝ)/(d2.totient:ℝ)+(d1.divisors.card:ℝ)/(d1.totient:ℝ)+
      ((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)))
  have hB : ∀ d1 d2, 0 ≤ B d1 d2 := fun d1 d2 => by dsimp [B]; positivity
  have hF : ∀ d1 ∈ D, ∀ d2 ∈ D, ∀ n1 ∈ P, ∀ n2 ∈ P,
      |principalPairRemainder M d1 d2 n1 n2| ≤ B d1 d2 := by
    intro d1 hd1 d2 hd2 n1 hn1 n2 hn2
    exact hpoint M hM d1 d2 n1 n2 (hD d1 hd1).1 (hD d2 hd2).1
      (hD d1 hd1).2 (hD d2 hd2).2
  calc
    _ ≤ (P.card:ℝ)^2*
        ∑ q ∈ Icc 1 ⌊R⌋₊, ∑ r ∈ Icc 1 ⌊S⌋₊, ∑ s ∈ Icc 1 ⌊S⌋₊,
          (q:ℝ)*B (q*r) (q*s) :=
      commonWeightedPairSum_norm_le P D ⌊R⌋₊ ⌊S⌋₊ g keep
        (principalPairRemainder M) B hg hB hF
    _ = C*(P.card:ℝ)^2*
        (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
          (q:ℝ)*(
            ((q*s).divisors.card:ℝ)/((q*s).totient:ℝ)+
            ((q*r).divisors.card:ℝ)/((q*r).totient:ℝ)+
            (((q*r)*(q*s)).divisors.card:ℝ)/
              (((q*r).totient:ℝ)*((q*s).totient:ℝ)))) := by
      simp only [nat_Icc_one_eq_Ioc,mul_sum]
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro s hs
      dsimp [B]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (common_principal_arithmetic_sum hR hS)
      (mul_nonneg hC.le (sq_nonneg _))
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
theorem pairSmoothBlockEnergy_floor (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℝ) :
    pairSmoothBlockEnergy P D R S g M =
      pairSmoothBlockEnergy P D (⌊R⌋₊:ℝ) (⌊S⌋₊:ℝ) g M := by
  simp only [pairSmoothBlockEnergy,smoothWeightedBlockEnergy,blockKernel,
    factorRange,Nat.floor_natCast]
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
def pairSignedNonzeroContribution (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  (commonWeightedPairSum P D R S g (fun _ _ _ => True)
    (nonzeroPairContribution M)).re +
  (commonWeightedPairSum P D R S g (fun _ _ _ => True)
    (nonzeroPairContribution (2*M))).re
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
theorem principal_rotated_expression_le_power {Y a r s C : ℝ}
    (hY : Real.exp 1  ≤  Y) (ha : a  ≤  455/1000)
    (hr0 : 0  ≤  r) (hs0 : 0  ≤  s) (hrs : r+s  ≤  541/1000) (hC : 0  ≤  C) :
    C*(2*Y^a)^2*
      (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
        (1+log (Y^r))^16*(1+log (Y^s))^8)  ≤
      (67109888*C)*Y^(1+a-4/1000)*(log Y)^24 := by
  have hY1 : 1 < Y :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hL : 1  ≤  log Y := by
    simpa only [log_exp] using log_le_log (exp_pos 1) hY
  have hr1 : r  ≤  1 := by linarith
  have hs1 : s  ≤  1 := by linarith
  have hlogs : ∀ t : ℝ, 0 ≤ t  →  t ≤ 1  →
      0 ≤ 1+log (Y^t) ∧ 1+log (Y^t) ≤ 2*log Y := by
    intro t ht0 ht1
    rw [log_rpow hY0]
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_right ht1 (by linarith : 0 ≤ log Y)]
  obtain ⟨hR0,hR⟩ := hlogs r hr0 hr1
  obtain ⟨hS0,hS⟩ := hlogs s hs0 hs1
  have hp1 : (Y^a)^2*Y^r*Y^s = Y^(2*a+r+s) := by
    rw [pow_two,← Real.rpow_add hY0,← Real.rpow_add hY0,← Real.rpow_add hY0]
    congr 1
    ring
  have hp2 : (Y^a)^2 = Y^(2*a) := by
    rw [pow_two,← Real.rpow_add hY0]
    congr 1
    ring
  have hpow1 : Y^(2*a+r+s)  ≤  Y^(1+a-4/1000) :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  have hpow2 : Y^(2*a)  ≤  Y^(1+a-4/1000) :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  have hLpow : (log Y)^7  ≤  (log Y)^24 :=
    pow_le_pow_right₀ hL (by norm_num)
  calc
    _  ≤  C*(2*Y^a)^2*
      (2*Y^r*Y^s*(2*log Y)^3*(2*log Y)^4+
        (2*log Y)^16*(2*log Y)^8) := by
      gcongr
    _ = 1024*C*((Y^a)^2*Y^r*Y^s)*(log Y)^7+
        67108864*C*(Y^a)^2*(log Y)^24 := by ring
    _ = 1024*C*Y^(2*a+r+s)*(log Y)^7+
        67108864*C*Y^(2*a)*(log Y)^24 := by rw [hp1,hp2]
    _  ≤  1024*C*Y^(1+a-4/1000)*(log Y)^24+
        67108864*C*Y^(1+a-4/1000)*(log Y)^24 := by
      gcongr
    _ = _ := by ring
theorem principal_rotated_expression_log62 {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ a r s : ℝ,
      a ≤ 455/1000  →  0 ≤ r  →  0 ≤ s  →  r+s ≤ 541/1000  →
      C*(2*Y^a)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8)  ≤
        Y^(1+a)/(log Y)^62 := by
  have he := power_gap_polynomial_log_saving (ε:=4/1000) (K:=67109888*C)
    (by norm_num) (by positivity) 24 62
  filter_upwards [he,eventually_ge_atTop (Real.exp 1)] with Y hpay hY
  intro a r s ha hr hs hrs
  exact (principal_rotated_expression_le_power hY ha hr hs hrs hC).trans (hpay a)
theorem principal_rotated_sum_log62 :
    ∀ᶠ Y : ℝ in atTop, ∀ a r s : ℝ,
      a ≤ 455/1000 → 0 ≤ r → 0 ≤ s → r+s ≤ 541/1000 →
      ∀ M : ℝ, 0 < M → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d ∧ d.Coprime 2) →
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
      ‖commonWeightedPairSum (TwinH2.boxPrimes (Y^a)) D
          ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep (principalPairRemainder M)‖ ≤
        Y^(1+a)/(log Y)^62 := by
  obtain ⟨C,hC,hbound⟩ := principal_pair_sum_arithmetic_bound
  have he := principal_rotated_expression_log62 hC.le
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with Y hpay hY
  intro a r s ha hr hs hrs M hM D hD g hg keep
  have hR : 1 ≤ Y^r := Real.one_le_rpow hY hr
  have hS : 1 ≤ Y^s := Real.one_le_rpow hY hs
  have hLr : 0 ≤ 1+log (Y^r) := by have := log_nonneg hR; linarith
  have hLs : 0 ≤ 1+log (Y^s) := by have := log_nonneg hS; linarith
  have hcard := TwinH2.boxPrimes_card_le_twice (Real.rpow_nonneg (by linarith : 0 ≤ Y) a)
  have he0 : 0 ≤ 2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
      (1+log (Y^r))^16*(1+log (Y^s))^8 := by positivity
  calc
    _ ≤ C*((TwinH2.boxPrimes (Y^a)).card:ℝ)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8) :=
      hbound M hM _ D _ _ hR hS hD g hg keep
    _ ≤ C*(2*Y^a)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hC.le) he0
    _ ≤ _ := hpay a r s ha hr hs hrs
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem rotated_zero_and_principal_log62 :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop, ∀ u r s : ℝ,
      39/100 ≤ u → u ≤ 455/1000 → 0 ≤ r → r ≤ u-1/1000 →
      0 ≤ s → s ≤ 542/1000-u → ∀ D ⊆ boxModuli (Y^(541/1000 : ℝ)),
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop, ∀ M : ℝ, 0 < M →
        ‖weightedCenteredZeroMode (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep M‖ ≤
          K*M*Y^(2*u)/(log Y)^62 ∧
        ‖commonWeightedPairSum (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep
          (principalPairRemainder M)‖ ≤ Y^(1+u)/(log Y)^62 := by
  obtain ⟨K,hK,hzero⟩ := weightedCenteredZeroMode_box_log62 (1/1000 : ℝ) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hzero,principal_rotated_sum_log62,eventually_ge_atTop (1 : ℝ)] with Y hz hp hY
  intro u r s hu hU hr hru hs hsu D hD g hg keep M hM
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hf (e : ℝ) (he : e ≤ 1) : (⌊Y^e⌋₊ : ℝ) ≤ Y := by
    apply (Nat.floor_le (Real.rpow_nonneg hY₀.le _)).trans
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY he
  have hfloor (e : ℝ) (he : 0 ≤ e) : 1 ≤ ⌊Y^e⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hY he)
  have hcut : (⌊Y^r⌋₊ : ℝ) ≤ Y^(u-1/1000) :=
    (Nat.floor_le (Real.rpow_nonneg hY₀.le _)).trans (Real.rpow_le_rpow_of_exponent_le hY hru)
  have hmod {d : ℕ} (hd : d ∈ D) : 0 < d ∧ d.Coprime 2 ∧ (d : ℝ) ≤ Y^(541/1000 : ℝ) := by
    obtain ⟨hi,hodd⟩ := mem_filter.mp (hD hd)
    exact ⟨(mem_Icc.mp hi).1,hodd,(Nat.cast_le.mpr (mem_Icc.mp hi).2).trans
      (Nat.floor_le (Real.rpow_nonneg hY₀.le _))⟩
  exact ⟨hz u (541/1000) M ⌊Y^s⌋₊ ⌊Y^r⌋₊ (by linarith) (by norm_num) hM
    (hfloor s hs) (hfloor r hr) (hf s (by linarith)) (hf r (by linarith)) hcut
    D (fun _ hd => (hmod hd).2.2) g hg keep,
    hp u r s hU hr hs (by linarith) M hM D (fun _ hd => ⟨(hmod hd).1,(hmod hd).2.1⟩)
      g hg keep⟩
end
end TwinH2.Linnik
end
end
section
noncomputable section
open Filter Finset Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.CommonModulusLS
namespace TwinH2.Dispersion
theorem fg_dyadic_sum {Z : Type*} [AddCommMonoid Z] (T : ℕ) (f : ℕ → Z) :
    (∑ n ∈ Icc 1 T, f n) = ∑ j ∈ range (Nat.log2 T+1), ∑ n ∈ commonDyadicCell T j, f n := by
  symm
  simp_rw [commonDyadicCell,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  simp only [sum_ite_eq,mem_range,if_pos (common_dyadic_index hv)]
end TwinH2.Dispersion
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.CommonModulusLS
namespace TwinH2.Dispersion
theorem fg_log2_cost {T Y : ℝ} (hT : 1 ≤ T) (hTY : T ≤ Y) (hY : 1 ≤ log Y) :
    ((Nat.log2 ⌊T⌋₊+1:ℕ):ℝ) ≤ (1/log 2+1)*log Y := by
  have hfloor : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using hT)
  have hl := Real.natLog_le_logb ⌊T⌋₊ 2
  rw [Real.logb,← Nat.log2_eq_log_two] at hl
  have hlog := Real.log_le_log (show 0 < (⌊T⌋₊:ℝ) by exact_mod_cast hfloor)
    ((Nat.floor_le (zero_le_one.trans hT)).trans hTY)
  have hh := div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  push_cast
  calc
    _ ≤ log Y/log 2+1 := by linarith
    _ ≤ _ := by rw [add_mul,one_mul,one_div,inv_mul_eq_div]; linarith
end TwinH2.Dispersion
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def dyadicInnerWeight (j : ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if Nat.log2 n=j then g n else 0
def dyadicPositiveEnergy (P D U : Finset ℕ) (S : ℕ) (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  ∑ q ∈ U, (q : ℝ)*∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m*
      ‖blockKernel P D (S : ℝ) g q m‖^2
theorem blockKernel_dyadic_sum (P D : Finset ℕ) (S : ℕ) (g : ℕ → ℂ) (q m : ℕ) :
    blockKernel P D (S : ℝ) g q m =
      ∑ j ∈ range (Nat.log2 S+1), blockKernel P D (S : ℝ) (dyadicInnerWeight j g) q m := by
  unfold blockKernel
  simp only [factorRange,Nat.floor_natCast]
  rw [sum_comm (s:=range (Nat.log2 S+1)) (t:=P)]
  apply sum_congr rfl
  intro n hn
  rw [fg_dyadic_sum S]
  apply sum_congr rfl
  intro j hj
  rw [commonDyadicCell,sum_filter]
  apply sum_congr rfl
  intro t ht
  by_cases h : Nat.log2 t=j <;> by_cases hd : q*t ∈ D <;>
    simp only [dyadicInnerWeight,h,hd,if_true,if_false,zero_mul]
theorem blockKernel_dyadic_cauchy (P D : Finset ℕ) (S : ℕ) (g : ℕ → ℂ) (q m : ℕ) :
    ‖blockKernel P D (S : ℝ) g q m‖^2 ≤ ((Nat.log2 S+1 : ℕ) : ℝ)*
      ∑ j ∈ range (Nat.log2 S+1), ‖blockKernel P D (S : ℝ) (dyadicInnerWeight j g) q m‖^2 := by
  rw [blockKernel_dyadic_sum P D S g q m]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq (range (Nat.log2 S+1)) (fun _ => (1 : ℝ))
    (fun j => ‖blockKernel P D (S : ℝ) (dyadicInnerWeight j g) q m‖)
private theorem positive_on_cauchy (P D U : Finset ℕ) (S : ℕ) (g : ℕ → ℂ) (M : ℝ) :
    dyadicPositiveEnergy P D U S g M ≤ ((Nat.log2 S+1 : ℕ) : ℝ)*
      ∑ j ∈ range (Nat.log2 S+1), dyadicPositiveEnergy P D U S (dyadicInnerWeight j g) M := by
  let b : ℝ := (Nat.log2 S+1 : ℕ)
  let V := range (Nat.log2 S+1)
  let W := dyadicCutoffNatSupport M
  let F (j q m : ℕ) := ‖blockKernel P D (S : ℝ) (dyadicInnerWeight j g) q m‖^2
  have hrow (q : ℕ) : (∑ m ∈ W, scaledDyadicCutoff M m*‖blockKernel P D (S : ℝ) g q m‖^2) ≤
      b*(∑ j ∈ V, ∑ m ∈ W, scaledDyadicCutoff M m*F j q m) := by
    calc
      _ ≤ ∑ m ∈ W, scaledDyadicCutoff M m*(b*∑ j ∈ V, F j q m) := by
        exact sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left
          (blockKernel_dyadic_cauchy P D S g q m) (scaledDyadicCutoff_nonneg _ _))
      _ = b*(∑ m ∈ W, ∑ j ∈ V, scaledDyadicCutoff M m*F j q m) := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro m hm
        apply sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [sum_comm (s:=W) (t:=V)]
  calc
    _ ≤ ∑ q ∈ U, (q : ℝ)*(b*(∑ j ∈ V, ∑ m ∈ W, scaledDyadicCutoff M m*F j q m)) :=
      sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hrow q) (Nat.cast_nonneg _))
    _ = b*(∑ q ∈ U, ∑ j ∈ V, (q : ℝ)*∑ m ∈ W, scaledDyadicCutoff M m*F j q m) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro m hm
      ring
    _ = _ := by rw [sum_comm (s:=U) (t:=V)]; rfl
theorem smooth_energy_le_dyadic_positive (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ) (M : ℝ) :
    smoothWeightedBlockEnergy P D (R : ℝ) (S : ℝ) g M ≤ ((Nat.log2 S+1 : ℕ) : ℝ)*
      ∑ i ∈ range (Nat.log2 R+1), ∑ j ∈ range (Nat.log2 S+1),
        dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) M := by
  have h : smoothWeightedBlockEnergy P D (R : ℝ) (S : ℝ) g M =
      ∑ i ∈ range (Nat.log2 R+1), dyadicPositiveEnergy P D (commonDyadicCell R i) S g M := by
    unfold smoothWeightedBlockEnergy dyadicPositiveEnergy
    simp only [factorRange,Nat.floor_natCast]
    apply fg_dyadic_sum
  rw [h,mul_sum]
  exact sum_le_sum (fun i _ => positive_on_cauchy P D (commonDyadicCell R i) S g M)
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def rotatedCellKeep (R i j q x y : ℕ) : Prop :=
  q ∈ commonDyadicCell R i ∧ Nat.log2 x=j ∧ Nat.log2 y=j
private theorem prefix_implies_term (a b : ℕ → ℝ)
    (h : ∀ N, (∑ q ∈ Icc 1 N, a q) = ∑ q ∈ Icc 1 N, b q) {q : ℕ} (hq : 0 < q) :
    a q=b q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hI : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc,mem_insert]
    omega
  have hN : n+1 ∉ Icc 1 n := by simp
  have hs := h (n+1)
  rw [hI,sum_insert hN,sum_insert hN] at hs
  linarith only [hs,h n]
private def correlationRow (P D : Finset ℕ) (S : ℕ) (g : ℕ → ℂ)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ) (q : ℕ) : ℂ :=
  ∑ x ∈ Icc 1 S, ∑ y ∈ Icc 1 S, if q*x ∈ D ∧ q*y ∈ D then
    (q : ℂ)*(g x*star (g y))*((∑ n ∈ P, ∑ l ∈ P, F (q*x) (q*y) n l) : ℂ) else 0
theorem positive_energy_outer_keep (P D U : Finset ℕ) (R S : ℕ) (hU : U ⊆ Icc 1 R)
    (g : ℕ → ℂ) (M : ℝ) :
    dyadicPositiveEnergy P D U S g M =
      (commonWeightedPairSum P D R S g (fun q _ _ => q ∈ U) (smoothPairCorrelation M)).re := by
  let a (q : ℕ) := (q : ℝ)*∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m*
    ‖blockKernel P D (S : ℝ) g q m‖^2
  let b (q : ℕ) := (correlationRow P D S g (smoothPairCorrelation M) q).re
  have hp (N : ℕ) : (∑ q ∈ Icc 1 N, a q) = ∑ q ∈ Icc 1 N, b q := by
    simpa only [a,b,smoothWeightedBlockEnergy,factorRange,Nat.floor_natCast,commonWeightedPairSum,
      and_true,correlationRow,Complex.re_sum] using
      smoothWeightedBlockEnergy_eq_commonPairSum P D N S g M
  have hu : (Icc 1 R).filter (fun q => q ∈ U) = U := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hU h,h⟩⟩
  calc
    _ = ∑ q ∈ U, b q := sum_congr rfl (fun q hq => prefix_implies_term a b hp (mem_Icc.mp (hU hq)).1)
    _ = ∑ q ∈ Icc 1 R, if q ∈ U then b q else 0 := by rw [← sum_filter,hu]
    _ = _ := by
      unfold commonWeightedPairSum
      rw [Complex.re_sum]
      apply sum_congr rfl
      intro q hq
      by_cases hc : q ∈ U <;> simp [hc,b,correlationRow]
theorem dyadic_cell_energy_eq_correlation (P D : Finset ℕ) (R S i j : ℕ)
    (g : ℕ → ℂ) (M : ℝ) :
    dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) M =
      (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (smoothPairCorrelation M)).re := by
  have hcell : commonDyadicCell R i ⊆ Icc 1 R := filter_subset _ _
  rw [positive_energy_outer_keep P D (commonDyadicCell R i) R S hcell (dyadicInnerWeight j g) M]
  apply congrArg Complex.re
  unfold commonWeightedPairSum
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  by_cases hu : q ∈ commonDyadicCell R i <;> by_cases hx' : Nat.log2 x=j <;>
    by_cases hy' : Nat.log2 y=j <;> simp [rotatedCellKeep,dyadicInnerWeight,hu,hx',hy']
theorem dyadic_cell_energy_three_modes (P D : Finset ℕ) (R S i j : ℕ)
    (g : ℕ → ℂ) (M : ℝ) :
    dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) M =
      (weightedCenteredZeroMode P D R S g (rotatedCellKeep R i j) M).re+
      (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution M)).re+
      (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (principalPairRemainder M)).re := by
  rw [dyadic_cell_energy_eq_correlation,commonWeightedPairSum_three_terms]
  simp only [Complex.add_re,weightedCenteredZeroMode_eq_commonPairSum]
end TwinH2.Linnik
end
end
section
open Finset Real Filter
open scoped BigOperators Classical Topology
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open TwinH2.Linnik TwinH2.PrimeConditions
theorem common_high_scalar_budget70 {Y X δ : ℝ} {S R N : ℕ}
    (hY : 1 ≤ Y) (ht : 1 ≤ Real.log Y) (hX : 0 ≤ X)
    (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hSY : (S:ℝ) ≤ Y) (hRY : (R:ℝ) ≤ Y)
    (hN : (N:ℝ) ≤ 2*X) (hRX : (R:ℝ) ≤ X/(Y^δ))
    (hgrowth : (Real.log Y)^80 ≤ Y^δ) :
    commonHighOuterBound S R N ((Real.log Y)^100) ≤
      commonHighConstant*X^2/(Real.log Y)^70 := by
  let t := Real.log Y
  let κ : ℝ := 1/Real.log 2+1
  let ell : ℝ := 18+6/Real.log 2
  have ht1 : 1 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have hY0 : 0 < Y := by linarith
  have hyδ : 0 < Y^δ := Real.rpow_pos_of_pos hY0 _
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hl : 0 < ell := by dsimp [ell]; positivity
  have hS0 : 0 < (S:ℝ) := by exact_mod_cast hS
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hR
  have hls : Real.log S ≤ t := Real.log_le_log hS0 hSY
  have hlr : Real.log R ≤ t := Real.log_le_log hR0 hRY
  have hls0 : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast hS)
  have hlr0 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have hlsb : 1+Real.log S ≤ 2*t := by linarith
  have hlrb : 1+Real.log R ≤ 2*t := by linarith
  have hK : ((Nat.log2 R+1:ℕ):ℝ) ≤ κ*t := by
    have hn : (Nat.log2 R:ℝ) ≤ Real.log R/Real.log 2 := Real.log2_le_logb R
    have hd := div_le_div_of_nonneg_right hlr h2.le
    calc
      _ = (Nat.log2 R:ℝ)+1 := by simp only [Nat.cast_add,Nat.cast_one]
      _ ≤ t/Real.log 2+1 := by linarith
      _ ≤ t/Real.log 2+t := by linarith
      _ = _ := by dsimp [κ]; ring
  have hlog : commonLogCost S R ≤ ell*t := commonLogCost_le_log hS hR hSY hRY ht
  have hpref :
      (1+Real.log S)^2*((1+Real.log R)^2*((Nat.log2 R+1:ℕ):ℝ)*
        (1+Real.log S)^4) ≤ 256*κ*t^9 := by
    calc
      _ ≤ (2*t)^2*((2*t)^2*(κ*t)*(2*t)^4) := by gcongr
      _ = _ := by ring
  have hNsq : (N:ℝ)^2 ≤ 4*X^2 := by
    calc
      _ ≤ (2*X)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
      _ = _ := by ring
  have hNR : (N:ℝ)*(R:ℝ) ≤ 2*X^2/(Y^δ) := by
    calc
      _ ≤ (2*X)*(X/(Y^δ)) :=
        mul_le_mul hN hRX (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hcost : commonHighCost S R N (t^100) ≤
      8*X^2/t^100 + 8*ell*X^2*t/(Y^δ) := by
    unfold commonHighCost
    calc
      _ ≤ 2*(4*X^2)/t^100 + 4*(2*X^2/(Y^δ))*(ell*t) := by
        apply add_le_add
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNsq (by norm_num)) (by positivity)
        · have hm := mul_le_mul
            (mul_le_mul_of_nonneg_left hNR (by norm_num : (0:ℝ)≤4))
            hlog (commonLogCost_nonneg hS hR) (by positivity)
          simpa only [mul_assoc] using hm
      _ = _ := by ring
  have hfirst : X^2/t^91 ≤ X^2/t^70 :=
    div_le_div_of_nonneg_left (sq_nonneg X) (by positivity)
      (pow_le_pow_right₀ ht1 (by norm_num : 70 ≤ 91))
  have hsecond0 : t^10/(Y^δ) ≤ 1/t^70 := by
    apply (div_le_div_iff₀ hyδ (pow_pos ht0 _)).2
    change t^10*t^70 ≤ 1*(Y^δ)
    have hg : t^80 ≤ Y^δ := hgrowth
    convert hg using 1 <;> ring
  have hsecond : ell*X^2*t^10/(Y^δ) ≤ ell*X^2/t^70 := by
    calc
      _ = (ell*X^2)*(t^10/(Y^δ)) := by ring
      _ ≤ (ell*X^2)*(1/t^70) := mul_le_mul_of_nonneg_left hsecond0 (by positivity)
      _ = _ := by ring
  change commonHighOuterBound S R N (t^100) ≤ commonHighConstant*X^2/t^70
  calc
    _ = ((1+Real.log S)^2*((1+Real.log R)^2*((Nat.log2 R+1:ℕ):ℝ)*
          (1+Real.log S)^4))*commonHighCost S R N (t^100) := by
      unfold commonHighOuterBound
      ring
    _ ≤ (256*κ*t^9)*(8*X^2/t^100+8*ell*X^2*t/(Y^δ)) :=
      mul_le_mul hpref hcost (commonHighCost_nonneg hS hR (pow_pos ht0 _)) (by positivity)
    _ = 2048*κ*(X^2/t^91+ell*X^2*t^10/(Y^δ)) := by
      field_simp [ht0.ne',hyδ.ne']; ring
    _ ≤ 2048*κ*(X^2/t^70+ell*X^2/t^70) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
    _ = _ := by dsimp [commonHighConstant,κ,ell]; ring
theorem common_high_outer_eventually70 (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X : ℝ) (S R N : ℕ),
      0 ≤ X → 1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (N:ℝ) ≤ 2*X → (R:ℝ) ≤ X/(Y^δ) →
      commonHighOuterBound S R N ((Real.log Y)^100) ≤
        commonHighConstant*X^2/(Real.log Y)^70 := by
  have hg := (isLittleO_log_rpow_rpow_atTop ((80:ℕ):ℝ) hδ).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [hg,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Real.exp 1)]
    with Y hgrowth hY hYe
  have hY0 : 0 < Y := by linarith
  have ht : 1 ≤ Real.log Y := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hYe
  have hp : (Real.log Y)^80 ≤ Y^δ := by
    have hpa : |(Real.log Y)^80| ≤ Y^δ := by
      simpa only [Real.rpow_natCast,Real.norm_eq_abs,one_mul,
        abs_of_nonneg (Real.rpow_nonneg hY0.le δ)] using hgrowth
    exact (le_abs_self _).trans hpa
  intro X S R N hX hS hR hSY hRY hN hRX
  exact common_high_scalar_budget70 hY ht hX hS hR hSY hRY hN hRX hp
theorem common_high_primitive_outer_log70 (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X : ℝ) (S R N : ℕ) (a : ℤ → ℂ) (M : ℤ),
      0 ≤ X → 1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (N:ℝ) ≤ 2*X → (R:ℝ) ≤ X/(Y^δ) →
      (∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) →
      (1+Real.log S)^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
            ∑ d ∈ (h*q).divisors,
              commonHighPrimitiveEnergy ((Real.log Y)^100) a M N d) ≤
        commonHighConstant*X^2/(Real.log Y)^70 := by
  filter_upwards [common_high_outer_eventually70 δ hδ,eventually_ge_atTop (Real.exp 1)]
    with Y hbound hYe
  have ht : 1 ≤ Real.log Y := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hYe
  intro X S R N a M hX hS hR hSY hRY hN hRX ha
  calc
    _ ≤ commonHighOuterBound S R N ((Real.log Y)^100) :=
      mul_le_mul_of_nonneg_left
        (common_high_primitive_outer S R hS hR ((Real.log Y)^100)
          (pow_pos (by linarith) _) a M N ha) (sq_nonneg _)
    _ ≤ _ := hbound X S R N hX hS hR hSY hRY hN hRX
theorem common_low_scalar_budget70 {Y C X : ℝ} {S R : ℕ}
    (ht : 1 ≤ Real.log Y) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hSY : (S:ℝ) ≤ Y) (hRY : (R:ℝ) ≤ Y) :
    ((Real.log Y)^100)^2 * (C*X/(Real.log Y)^200)^2 *
      (1+Real.log R)^2 * (1+Real.log S)^3 ≤
        32*C^2*X^2/(Real.log Y)^70 := by
  let t := Real.log Y
  have ht1 : 1 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have hS0 : 0 < (S:ℝ) := by exact_mod_cast hS
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hR
  have hls : Real.log S ≤ t := Real.log_le_log hS0 hSY
  have hlr : Real.log R ≤ t := Real.log_le_log hR0 hRY
  have hls0 : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast hS)
  have hlr0 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have hlsb : 1+Real.log S ≤ 2*t := by linarith
  have hlrb : 1+Real.log R ≤ 2*t := by linarith
  change (t^100)^2*(C*X/t^200)^2*(1+Real.log R)^2*(1+Real.log S)^3 ≤
    32*C^2*X^2/t^70
  calc
    _ ≤ (t^100)^2*(C*X/t^200)^2*(2*t)^2*(2*t)^3 := by gcongr
    _ = 32*C^2*X^2/t^195 := by field_simp [ht0.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ ht1 (by norm_num : 70 ≤ 195))
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem common_low_prime_outer_log70 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (1+Real.log S)^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
            ∑ d ∈ (h*q).divisors,
              commonLowEnergy ((Real.log Y)^100)
                (commonFinitePrimeEnergy (TwinH2.boxPrimes (Y^a))) d) ≤
        C*(Y^a)^2/(Real.log Y)^70 := by
  obtain ⟨C,hC,hSW⟩ :=
    boxPrime_character_siegelWalfisz_short_scale
      (A:=((200:ℕ):ℝ)) (B:=((100:ℕ):ℝ)) (by norm_num) (by norm_num)
  refine ⟨32*C^2,by positivity,?_⟩
  filter_upwards [hSW,eventually_ge_atTop (Real.exp 1)] with Y hSW hYe
  have ht : 1 ≤ Real.log Y := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hYe
  intro a S R ha hS hR hSY hRY
  let P := TwinH2.boxPrimes (Y^a)
  have hp (d : ℕ) (hd : 0 < d) (hdH : (d:ℝ) ≤ (Real.log Y)^100) :
      commonFinitePrimeEnergy P d ≤
        (d:ℝ)*(C*Y^a/(Real.log Y)^200)^2 := by
    apply common_finite_prime_energy_le P hd
    intro χ hχ
    have hh := hSW a ha d 1 hd (by norm_num)
      (by simpa only [Real.rpow_natCast] using hdH) χ (mem_erase.mp hχ).1
    simpa [P,finitePrimeCharacterSum,Real.rpow_natCast] using hh
  calc
    _ ≤ ((Real.log Y)^100)^2*(C*Y^a/(Real.log Y)^200)^2 *
        (1+Real.log R)^2*(1+Real.log S)^3 :=
      common_low_conductor_outer S R hS hR (by positivity) (sq_nonneg _)
        (commonFinitePrimeEnergy P) (commonFinitePrimeEnergy_nonneg P) hp
    _ ≤ _ := common_low_scalar_budget70 ht hS hR hSY hRY
end
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem common_boxPrime_character_energy_log70 (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (R:ℝ) ≤ Y^(a-δ) →
      (1+Real.log S)^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R,
            primitiveDivisorCharacterEnergy (TwinH2.boxPrimes (Y^a)) (h*q)) ≤
        C*Y^(2*a)/(Real.log Y)^70 := by
  obtain ⟨Cl,hCl,hLow⟩ := common_low_prime_outer_log70
  refine ⟨Cl+commonHighConstant,add_pos hCl commonHighConstant_pos,?_⟩
  filter_upwards [hLow,common_high_primitive_outer_log70 δ hδ,eventually_ge_atTop (2:ℝ)]
    with Y hLow hHigh hY
  intro a S R ha hS hR hSY hRY hRcut
  have hY0 : 0 < Y := by linarith
  let X := Y^a
  let P := TwinH2.boxPrimes X
  let N : ℕ := ⌊2*X⌋₊
  let H := (Real.log Y)^100
  have hX : 0 < X := Real.rpow_pos_of_pos hY0 _
  have hP : P ⊆ Icc 1 N := by
    intro p hp
    exact (mem_filter.mp hp).1
  have hN : (N:ℝ) ≤ 2*X := Nat.floor_le (by positivity)
  have hRX : (R:ℝ) ≤ X/(Y^δ) := by
    simpa only [Real.rpow_sub hY0] using hRcut
  have hlo :
      commonOuterEnergy S R (commonLowEnergy H (commonFinitePrimeEnergy P)) ≤
        Cl*X^2/(Real.log Y)^70 :=
    hLow a S R ha hS hR hSY hRY
  have hhi :
      commonOuterEnergy S R
        (commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N) ≤
        commonHighConstant*X^2/(Real.log Y)^70 :=
    hHigh X S R N (commonFiniteCoefficient P) 0 hX.le hS hR hSY hRY hN hRX
      (fun n hn => commonFiniteCoefficient_norm P n)
  have htotal : commonOuterEnergy S R (commonFinitePrimeEnergy P) ≤
      (Cl+commonHighConstant)*X^2/(Real.log Y)^70 := by
    calc
      _ ≤ commonOuterEnergy S R (fun d =>
          commonLowEnergy H (commonFinitePrimeEnergy P) d +
            commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N d) :=
        commonOuterEnergy_mono S R (fun d => common_finite_energy_low_high P N hP H d)
      _ = commonOuterEnergy S R (commonLowEnergy H (commonFinitePrimeEnergy P)) +
          commonOuterEnergy S R (commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N) :=
        commonOuterEnergy_add S R _ _
      _ ≤ Cl*X^2/(Real.log Y)^70+commonHighConstant*X^2/(Real.log Y)^70 :=
        add_le_add hlo hhi
      _ = _ := by ring
  have hpow : X^2 = Y^(2*a) := by
    dsimp [X]
    rw [pow_two,← Real.rpow_add hY0]
    congr 1
    ring
  rw [commonOuterEnergy_eq_primitiveDivisor P S R,hpow] at htotal
  exact htotal
end
end TwinH2.CommonModulusLS
end
section
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem zero_constant_log70 :
    ∀ᶠ Y : ℝ in atTop, ∀ (a : ℝ) (S R : ℕ),
      (9/100:ℝ) ≤ a → 1 ≤ S → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y^a →
      (1+log (S:ℝ))^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ _q ∈ Icc 1 R, (216:ℝ)) ≤
        Y^(2*a)/(log Y)^70 := by
  have he := power_gap_log_saving (ε := 9/100) (K := 1728)
    (by norm_num) (by norm_num) 72
  filter_upwards [he,eventually_ge_atTop (Real.exp 1)] with Y hpay hY
  intro a S R ha hS hSY hRY
  have hY1 : 1 < Y :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hL : 1 ≤ log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  have hL0 : 0 < log Y := by linarith
  have hS1 : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hLS0 : 0 ≤ 1+log (S:ℝ) := by linarith [Real.log_nonneg hS1]
  have hLS : 1+log (S:ℝ) ≤ 2*log Y := by
    have hh := Real.log_le_log (by linarith : (0:ℝ)<S) hSY
    linarith
  have hLS3 := pow_le_pow_left₀ hLS0 hLS 3
  have hYa : Y^a ≤ Y^(2*a-9/100) :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  have hp := hpay (2*a-1)
  rw [show 1+(2*a-1)=2*a by ring] at hp
  calc
    _ ≤ 216*(R:ℝ)*(1+log (S:ℝ))^3 := zero_constant_harmonic_bound R S
    _ ≤ 216*Y^a*(1+log (S:ℝ))^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRY (by norm_num))
        (pow_nonneg hLS0 _)
    _ ≤ 216*Y^a*(2*log Y)^3 := mul_le_mul_of_nonneg_left hLS3 (by positivity)
    _ = 1728*Y^a*(log Y)^3 := by ring
    _ ≤ 1728*Y^(2*a-9/100)*(log Y)^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYa (by norm_num))
        (pow_nonneg hL0.le _)
    _ = (1728*Y^(2*a-9/100)*log Y)*(log Y)^2 := by ring
    _ ≤ (Y^(2*a)/(log Y)^72)*(log Y)^2 :=
      mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = Y^(2*a)/(log Y)^70 := by
      rw [show (72:ℕ)=70+2 by norm_num,pow_add]
      field_simp [hL0.ne']
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem weightedCenteredZeroMode_box_log70 (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a θ M : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a → θ ≤ 73/128 → 0 < M →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y → (R:ℝ) ≤ Y^(a-δ) →
      ∀ (D : Finset ℕ), (∀ d ∈ D, (d:ℝ) ≤ Y^θ) →
      ∀ (g : ℕ → ℂ), (∀ r ∈ Icc 1 S, ‖g r‖ ≤ 1) →
      ∀ (keep : ℕ → ℕ → ℕ → Prop),
      ‖weightedCenteredZeroMode (TwinH2.boxPrimes (Y^a)) D R S g keep M‖ ≤
        K*M*Y^(2*a)/(log Y)^70 := by
  obtain ⟨C,hC,hEnergy⟩ :=
    TwinH2.CommonModulusLS.common_boxPrime_character_energy_log70 δ hδ
  let K := |dyadicCutoffMass| *(4*C+1)+1
  have hK : 0 < K := by dsimp [K]; nlinarith [abs_nonneg dyadicCutoffMass]
  refine ⟨K,hK,?_⟩
  filter_upwards [hEnergy,zero_constant_log70,eventually_ge_atTop (2:ℝ)]
    with Y hEnergy hConstant hY
  intro a θ M S R ha hθ hM hS hR hSY hRY hRcut D hD g hg keep
  have hY1 : 1 < Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < log Y := Real.log_pos hY1
  let P := TwinH2.boxPrimes (Y^a)
  have hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p:ℝ) := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.2,(mem_filter.mp hp).2.1⟩
  have hE : (1+log (S:ℝ))^2 *
      (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
        primitiveDivisorCharacterEnergy P (q*h)) ≤ C*Y^(2*a)/(log Y)^70 := by
    simpa only [P,Nat.mul_comm] using hEnergy a S R ha hS hR hSY hRY hRcut
  have hRYa : (R:ℝ) ≤ Y^a := hRcut.trans
    (Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith))
  have hConst := hConstant a S R ha hS hSY hRYa
  have hAvg : (1+log (S:ℝ))^2 *
      (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
        (4*primitiveDivisorCharacterEnergy P (q*h)+216)) ≤
        (4*C+1)*Y^(2*a)/(log Y)^70 := by
    have hsplit (h : ℕ) :
        (1/(h:ℝ))*(∑ q ∈ Icc 1 R, (4*primitiveDivisorCharacterEnergy P (q*h)+216)) =
        4*((1/(h:ℝ))*∑ q ∈ Icc 1 R, primitiveDivisorCharacterEnergy P (q*h)) +
        (1/(h:ℝ))*∑ _q ∈ Icc 1 R, (216:ℝ) := by
      rw [sum_add_distrib,← mul_sum]
      ring
    calc
      _ = 4*((1+log (S:ℝ))^2 *
          (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
            primitiveDivisorCharacterEnergy P (q*h))) +
          (1+log (S:ℝ))^2 *
          (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ _q ∈ Icc 1 R, (216:ℝ)) := by
        simp_rw [hsplit]
        rw [sum_add_distrib,← mul_sum]
        ring
      _ ≤ 4*(C*Y^(2*a)/(log Y)^70)+Y^(2*a)/(log Y)^70 :=
        add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num)) hConst
      _ = _ := by ring
  calc
    _ ≤ M*|dyadicCutoffMass| *(1+log (S:ℝ))^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
          (4*primitiveDivisorCharacterEnergy P (q*h)+216)) :=
      weightedCenteredZeroMode_le hY1 ha hθ hM P D R S hP hD g hg keep
    _ = (M*|dyadicCutoffMass|)*((1+log (S:ℝ))^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
          (4*primitiveDivisorCharacterEnergy P (q*h)+216))) := by ring
    _ ≤ (M*|dyadicCutoffMass|)*((4*C+1)*Y^(2*a)/(log Y)^70) :=
      mul_le_mul_of_nonneg_left hAvg (mul_nonneg hM.le (abs_nonneg _))
    _ = (|dyadicCutoffMass| *(4*C+1))*M*Y^(2*a)/(log Y)^70 := by ring
    _ ≤ K*M*Y^(2*a)/(log Y)^70 := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hL0.le _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY0.le _)
      apply mul_le_mul_of_nonneg_right _ hM.le
      dsimp only [K]
      linarith
end
theorem principal_rotated_expression_log70 {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ a r s : ℝ,
      a ≤ 455/1000  →  0 ≤ r  →  0 ≤ s  →  r+s ≤ 541/1000  →
      C*(2*Y^a)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8)  ≤
        Y^(1+a)/(log Y)^70 := by
  have he := power_gap_polynomial_log_saving (ε:=4/1000) (K:=67109888*C)
    (by norm_num) (by positivity) 24 70
  filter_upwards [he,eventually_ge_atTop (Real.exp 1)] with Y hpay hY
  intro a r s ha hr hs hrs
  exact (principal_rotated_expression_le_power hY ha hr hs hrs hC).trans (hpay a)
theorem principal_rotated_sum_log70 :
    ∀ᶠ Y : ℝ in atTop, ∀ a r s : ℝ,
      a ≤ 455/1000 → 0 ≤ r → 0 ≤ s → r+s ≤ 541/1000 →
      ∀ M : ℝ, 0 < M → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d ∧ d.Coprime 2) →
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
      ‖commonWeightedPairSum (TwinH2.boxPrimes (Y^a)) D
          ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep (principalPairRemainder M)‖ ≤
        Y^(1+a)/(log Y)^70 := by
  obtain ⟨C,hC,hbound⟩ := principal_pair_sum_arithmetic_bound
  have he := principal_rotated_expression_log70 hC.le
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with Y hpay hY
  intro a r s ha hr hs hrs M hM D hD g hg keep
  have hR : 1 ≤ Y^r := Real.one_le_rpow hY hr
  have hS : 1 ≤ Y^s := Real.one_le_rpow hY hs
  have hLr : 0 ≤ 1+log (Y^r) := by have := log_nonneg hR; linarith
  have hLs : 0 ≤ 1+log (Y^s) := by have := log_nonneg hS; linarith
  have hcard := TwinH2.boxPrimes_card_le_twice (Real.rpow_nonneg (by linarith : 0 ≤ Y) a)
  have he0 : 0 ≤ 2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
      (1+log (Y^r))^16*(1+log (Y^s))^8 := by positivity
  calc
    _ ≤ C*((TwinH2.boxPrimes (Y^a)).card:ℝ)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8) :=
      hbound M hM _ D _ _ hR hS hD g hg keep
    _ ≤ C*(2*Y^a)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hC.le) he0
    _ ≤ _ := hpay a r s ha hr hs hrs
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem rotated_zero_and_principal_log70 :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop, ∀ u r s : ℝ,
      39/100 ≤ u → u ≤ 455/1000 → 0 ≤ r → r ≤ u-1/1000 →
      0 ≤ s → s ≤ 542/1000-u → ∀ D ⊆ boxModuli (Y^(541/1000 : ℝ)),
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop, ∀ M : ℝ, 0 < M →
        ‖weightedCenteredZeroMode (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep M‖ ≤
          K*M*Y^(2*u)/(log Y)^70 ∧
        ‖commonWeightedPairSum (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep
          (principalPairRemainder M)‖ ≤ Y^(1+u)/(log Y)^70 := by
  obtain ⟨K,hK,hzero⟩ := weightedCenteredZeroMode_box_log70 (1/1000 : ℝ) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hzero,principal_rotated_sum_log70,eventually_ge_atTop (1 : ℝ)] with Y hz hp hY
  intro u r s hu hU hr hru hs hsu D hD g hg keep M hM
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hf (e : ℝ) (he : e ≤ 1) : (⌊Y^e⌋₊ : ℝ) ≤ Y := by
    apply (Nat.floor_le (Real.rpow_nonneg hY₀.le _)).trans
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY he
  have hfloor (e : ℝ) (he : 0 ≤ e) : 1 ≤ ⌊Y^e⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hY he)
  have hcut : (⌊Y^r⌋₊ : ℝ) ≤ Y^(u-1/1000) :=
    (Nat.floor_le (Real.rpow_nonneg hY₀.le _)).trans (Real.rpow_le_rpow_of_exponent_le hY hru)
  have hmod {d : ℕ} (hd : d ∈ D) : 0 < d ∧ d.Coprime 2 ∧ (d : ℝ) ≤ Y^(541/1000 : ℝ) := by
    obtain ⟨hi,hodd⟩ := mem_filter.mp (hD hd)
    exact ⟨(mem_Icc.mp hi).1,hodd,(Nat.cast_le.mpr (mem_Icc.mp hi).2).trans
      (Nat.floor_le (Real.rpow_nonneg hY₀.le _))⟩
  exact ⟨hz u (541/1000) M ⌊Y^s⌋₊ ⌊Y^r⌋₊ (by linarith) (by norm_num) hM
    (hfloor s hs) (hfloor r hr) (hf s (by linarith)) (hf r (by linarith)) hcut
    D (fun _ hd => (hmod hd).2.2) g hg keep,
    hp u r s hU hr hs (by linarith) M hM D (fun _ hd => ⟨(hmod hd).1,(hmod hd).2.1⟩)
      g hg keep⟩
end
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def dyadicCellPairEnergy (P D : Finset ℕ) (R S i j : ℕ) (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) M+
  dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) (2*M)
def dyadicCellPairNonzero (P D : Finset ℕ) (R S i j : ℕ) (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution M)).re+
  (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution (2*M))).re
theorem pair_energy_of_cell_bound (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ) (M B : ℝ)
    (h : ∀ i ∈ range (Nat.log2 R+1), ∀ j ∈ range (Nat.log2 S+1),
        dyadicCellPairEnergy P D R S i j g M ≤ B) :
    pairSmoothBlockEnergy P D (R : ℝ) (S : ℝ) g M ≤
      ((Nat.log2 S+1 : ℕ) : ℝ)*(((Nat.log2 R+1 : ℕ) : ℝ)*(((Nat.log2 S+1 : ℕ) : ℝ)*B)) := by
  have hp : pairSmoothBlockEnergy P D (R : ℝ) (S : ℝ) g M ≤ ((Nat.log2 S+1 : ℕ) : ℝ)*
      ∑ i ∈ range (Nat.log2 R+1), ∑ j ∈ range (Nat.log2 S+1), dyadicCellPairEnergy P D R S i j g M := by
    simpa only [pairSmoothBlockEnergy,dyadicCellPairEnergy,sum_add_distrib,mul_add] using
      add_le_add (smooth_energy_le_dyadic_positive P D R S g M)
        (smooth_energy_le_dyadic_positive P D R S g (2*M))
  apply hp.trans (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ _i ∈ range (Nat.log2 R+1), ∑ _j ∈ range (Nat.log2 S+1), B :=
      sum_le_sum (fun i hi => sum_le_sum (fun j hj => h i hi j hj))
    _ = _ := by simp
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem rotated_cell_energy_le_signed70 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ∀ u v w r s : ℝ,
      39/100 ≤ u → u ≤ 455/1000 → u+v+w=1 →
      0 ≤ r → r ≤ u-1/1000 → 0 ≤ s → s ≤ 542/1000-u →
      ∀ D ⊆ boxModuli (Y^(541/1000 : ℝ)), ∀ g : ℕ → ℂ,
      (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) → ∀ i j : ℕ,
        dyadicCellPairEnergy (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ i j g (Y^(v+w)) ≤
        dyadicCellPairNonzero (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ i j g (Y^(v+w))+
          K*Y^(1+u)/(log Y)^70 := by
  obtain ⟨K,hK,hp⟩ := rotated_zero_and_principal_log70
  refine ⟨3*K+2,by positivity,?_⟩
  filter_upwards [hp,eventually_ge_atTop (1 : ℝ)] with Y hpay hY
  intro u v w r s hu hU hsum hr hru hs hsu D hD g hg i j
  let P := boxPrimes (Y^u)
  let R := ⌊Y^r⌋₊
  let S := ⌊Y^s⌋₊
  let M := Y^(v+w)
  let keep := rotatedCellKeep R i j
  let N (μ : ℝ) := (commonWeightedPairSum P D R S g keep (nonzeroPairContribution μ)).re
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hM : 0 < M := Real.rpow_pos_of_pos hY₀ _
  have hrow (μ : ℝ) (hμ : 0 < μ) :
      dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) μ ≤
        N μ+(K*μ*Y^(2*u)+Y^(1+u))/(log Y)^70 := by
    obtain ⟨hz,hp'⟩ := hpay u r s hu hU hr hru hs hsu D hD g hg keep μ hμ
    have hz' := (Complex.re_le_norm _).trans hz
    have hp'' := (Complex.re_le_norm _).trans hp'
    rw [dyadic_cell_energy_three_modes,add_div]
    change _ ≤ (commonWeightedPairSum P D R S g keep (nonzeroPairContribution μ)).re+_
    change (weightedCenteredZeroMode P D R S g keep μ).re ≤ _ at hz'
    change (commonWeightedPairSum P D R S g keep (principalPairRemainder μ)).re ≤ _ at hp''
    dsimp only [keep] at *
    linarith only [hz',hp'']
  have hpow : M*Y^(2*u)=Y^(1+u) := by
    dsimp only [M]
    rw [← Real.rpow_add hY₀]
    congr 1
    linarith
  apply (add_le_add (hrow M hM) (hrow (2*M) (by positivity))).trans_eq
  calc
    _ = N M + N (2*M) + (3*K*(M*Y^(2*u))+2*Y^(1+u))/(log Y)^70 := by ring
    _ = _ := by rw [hpow]; unfold dyadicCellPairNonzero; dsimp only [N,P,R,S,keep,M]; ring
end
theorem dyadic_pair_log67 {R S Y V C M : ℝ} (hY : 1 ≤ log Y) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hRY : R ≤ Y) (hSY : S ≤ Y)
    (P D : Finset ℕ) (g : ℕ → ℂ)
    (h : ∀ i ∈ range (Nat.log2 ⌊R⌋₊+1), ∀ j ∈ range (Nat.log2 ⌊S⌋₊+1),
        dyadicCellPairEnergy P D ⌊R⌋₊ ⌊S⌋₊ i j g M ≤ C*V/(log Y)^70) :
    pairSmoothBlockEnergy P D R S g M ≤ (1/log 2+1)^3*C*V/(log Y)^67 := by
  rw [pairSmoothBlockEnergy_floor]
  apply (pair_energy_of_cell_bound P D _ _ g M _ h).trans
  have hL : 0 < log Y := by linarith
  have hR' := fg_log2_cost hR hRY hY
  have hS' := fg_log2_cost hS hSY hY
  have hκ : 0 ≤ 1/log 2+1 := by positivity
  calc
    _ ≤ ((1/log 2+1)*log Y)*(((1/log 2+1)*log Y)*(((1/log 2+1)*log Y)*(C*V/(log Y)^70))) := by gcongr
    _ = _ := by field_simp [hL.ne']
end TwinH2.Linnik
end
end
section
noncomputable section
open Real Set Finset Filter
open scoped BigOperators Topology Classical
open TwinH2.PrimeConditions
namespace TwinH2.Dispersion
theorem fg_min_long_data {a b c : ℝ} (hang : h2BoxAngles a b c) :
    39/100 ≤ min b c ∧ min b c ≤ 455/1000 ∧ 0 ≤ a+max b c ∧
      (a+max b c)+min b c=1 := by
  obtain ⟨ha,hA,hb,hc,he⟩ := hang
  rcases le_total b c with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨hb,by linarith,by linarith,by linarith⟩
  · rw [min_eq_right h,max_eq_left h]
    exact ⟨hc,by linarith,by linarith,by linarith⟩
end TwinH2.Dispersion
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
def RotatedSignedOn0541 (domain : ℝ → Finset ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    ∀ g : ArithmeticFunction ℂ, OrderOneAt (Y^(542/1000-u)) g →
      pairSignedNonzeroContribution (boxPrimes (Y^u)) (domain Y)
        ⌊Y^(u-1/1000)⌋₊ ⌊Y^(542/1000-u)⌋₊ g (Y^(a+max b c)) ≤
        C*Y^(1+u)/(log Y)^62
def RotatedFullSignedNonzero0541 : Prop :=
  RotatedSignedOn0541 (fun Y => boxModuli (Y^(541/1000 : ℝ)))
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
namespace TwinH2.Linnik
def RotatedCellSigned70 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    ∀ g : ArithmeticFunction ℂ, OrderOneAt (Y^(542/1000-u)) g →
    ∀ i ∈ range (Nat.log2 R+1), ∀ j ∈ range (Nat.log2 S+1),
      dyadicCellPairNonzero (boxPrimes (Y^u)) (boxModuli (Y^(541/1000 : ℝ))) R S i j g
        (Y^(a+max b c)) ≤ C*Y^(1+u)/(log Y)^70
private theorem signed_le_same_energy (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ) (M B : ℝ)
    (h : ∀ μ ∈ ({M,2*M} : Finset ℝ),
      ‖weightedCenteredZeroMode P D R S g (fun _ _ _ => True) μ‖+
      ‖commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder μ)‖ ≤ B) :
    pairSignedNonzeroContribution P D R S g M ≤ pairSmoothBlockEnergy P D (R : ℝ) (S : ℝ) g M+2*B := by
  have hh (μ : ℝ) (hμ : μ ∈ ({M,2*M} : Finset ℝ)) :
      (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution μ)).re ≤
        smoothWeightedBlockEnergy P D (R : ℝ) (S : ℝ) g μ+B := by
    rw [smoothWeightedBlockEnergy_three_terms]
    have hz := Complex.re_le_norm (-weightedCenteredZeroMode P D R S g (fun _ _ _ => True) μ)
    have hp := Complex.re_le_norm (-commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder μ))
    simp only [Complex.neg_re,norm_neg] at hz hp
    linarith only [hz,hp,h μ hμ]
  unfold pairSignedNonzeroContribution pairSmoothBlockEnergy
  exact (add_le_add (hh M (by simp)) (hh (2*M) (by simp))).trans_eq (by ring)
section
variable [h2EndpointInstance : TwinH2.PrimeConditions.EndpointEvidence]
include h2EndpointInstance
theorem full_signed_of_rotated_cell_signed (h : RotatedCellSigned70) : RotatedFullSignedNonzero0541 := by
  obtain ⟨A,hA,hn⟩ := h
  obtain ⟨B,hB,he⟩ := rotated_cell_energy_le_signed70
  obtain ⟨Z,hZ,hz⟩ := rotated_zero_and_principal_log62
  let κ := 1/log 2+1
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  refine ⟨κ^3*(A+B)+2*(2*Z+1),by positivity,?_⟩
  filter_upwards [hn,he,hz,eventually_ge_atTop (exp 1)] with Y hnY heY hzY hY
  intro a b c hang
  dsimp only
  intro g hg
  let u := min b c
  let w := max b c
  let r := u-1/1000
  let s := 542/1000-u
  let R := ⌊Y^r⌋₊
  let S := ⌊Y^s⌋₊
  let M := Y^(a+w)
  let P := boxPrimes (Y^u)
  let D := boxModuli (Y^(541/1000 : ℝ))
  let V := Y^(1+u)
  have hY1 : 1 < Y := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ)<1)).trans_le hY
  have hY₀ := zero_lt_one.trans hY1
  have hL : 1 ≤ log Y := by simpa only [log_exp] using log_le_log (exp_pos 1) hY
  have hLp : 0 < log Y := log_pos hY1
  have hV : 0 ≤ V := Real.rpow_nonneg hY₀.le _
  have hM : 0 < M := Real.rpow_pos_of_pos hY₀ _
  obtain ⟨hu,hU,_,hsum⟩ := fg_min_long_data hang
  change 39/100 ≤ u at hu
  change u ≤ 455/1000 at hU
  change a+w+u=1 at hsum
  have he' : u+a+w=1 := by linarith
  have hr : 0 ≤ r := by dsimp only [r]; linarith
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hgn : ∀ n ∈ Icc 1 S, ‖g n‖ ≤ 1 := fun n _ => hg.2 n
  have hD : D ⊆ boxModuli (Y^(541/1000 : ℝ)) := fun _ hd => hd
  have hpow : M*Y^(2*u)=V := by
    dsimp only [M,V]
    rw [← Real.rpow_add hY₀]
    congr 1
    linarith
  have hlocal (i : ℕ) (hi : i ∈ range (Nat.log2 R+1)) (j : ℕ) (hj : j ∈ range (Nat.log2 S+1)) :
      dyadicCellPairEnergy P D R S i j g M ≤ (A+B)*V/(log Y)^70 :=
    (heY u a w r s hu hU he' hr le_rfl hs le_rfl D hD g hgn i j).trans
      ((add_le_add (hnY a b c hang g hg i hi j hj) le_rfl).trans_eq (by unfold V; ring))
  have upper (e : ℝ) (he : e ≤ 1) : Y^e ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hY1.le he).trans_eq (Real.rpow_one Y)
  have hbudget := dyadic_pair_log67 hL hV (add_nonneg hA hB)
    (Real.one_le_rpow hY1.le hr) (Real.one_le_rpow hY1.le hs)
    (upper r (by dsimp only [r]; linarith)) (upper s (by dsimp only [s]; linarith)) P D g hlocal
  rw [pairSmoothBlockEnergy_floor] at hbudget
  have h67 : pairSmoothBlockEnergy P D (R : ℝ) (S : ℝ) g M ≤ κ^3*(A+B)*V/(log Y)^62 :=
    hbudget.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hLp _)
      (pow_le_pow_right₀ hL (by norm_num : 62 ≤ 67)))
  have hsingle (μ : ℝ) (hμ : μ ∈ ({M,2*M} : Finset ℝ)) :
      ‖weightedCenteredZeroMode P D R S g (fun _ _ _ => True) μ‖+
      ‖commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder μ)‖ ≤
      (2*Z+1)*V/(log Y)^62 := by
    have hm : 0 < μ ∧ μ ≤ 2*M := by
      simp only [mem_insert,mem_singleton] at hμ
      rcases hμ with rfl|rfl <;> constructor <;> linarith
    obtain ⟨h₀,h₁⟩ := hzY u r s hu hU hr le_rfl hs le_rfl D hD g hgn (fun _ _ _ => True) μ hm.1
    apply (add_le_add h₀ h₁).trans
    calc
      _ ≤ Z*(2*M)*Y^(2*u)/(log Y)^62+V/(log Y)^62 := by gcongr; exact hm.2
      _ = _ := by rw [show Z*(2*M)*Y^(2*u) = 2*Z*(M*Y^(2*u)) by ring,hpow]; ring
  exact (signed_le_same_energy P D R S g M _ hsingle).trans
    ((add_le_add h67 le_rfl).trans_eq (by ring))
end
end TwinH2.Linnik
end
end


noncomputable section
open Finset Real Filter MeasureTheory
open scoped BigOperators Classical FourierTransform Topology
open TwinH2.Dispersion TwinH2.CommonModulusLS
namespace TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private noncomputable def filedNonzero (M : ℝ) (q r p n : ℕ) : ℝ :=
  let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let U (q r p n : ℕ) (b : ℤ) := Int.ModEq q (b*p) 2 ∧ Int.ModEq r (b*n) 2
  let T (M : ℝ) (q r p n : ℕ) :=
    if p.Coprime q ∧ n.Coprime r ∧ Nat.ModEq (q.gcd r) p n then
      if h : ∃ b, U q r p n b ∧ ∀ m, U q r p n m ↔ Int.ModEq (q.lcm r) m b then
        let d : ℝ := q.lcm r
        let x : ℝ := (Classical.choose h : ℤ)
        (∑' k : ℤ, if k=0 then 0 else (M/d) • (𝓕 (fun t : ℝ => (B t:ℂ))) (M/d*k) *
          fourier k ((x/d : ℝ) : UnitAddCircle)).re
      else 0
    else 0
  T M q r p n

private theorem filedNonzero_eq (M : ℝ) (q r p n : ℕ) :
    filedNonzero M q r p n = nonzeroPairContribution M q r p n := by
  unfold filedNonzero nonzeroPairContribution
  dsimp only
  by_cases hc : p.Coprime q ∧ n.Coprime r ∧ Nat.ModEq (q.gcd r) p n
  · have hcrt : crtCompatible q r p n := hc
    rw [if_pos hc]
    have hex := exists_product_crt_residue hc.1 hc.2.1 hc.2.2 (2:ℤ)
    split
    · rename_i hLeft
      have sameChoice {P Q : ℤ → Prop} (hP : ∃ b, P b) (hQ : ∃ b, Q b)
          (hPQ : ∀ b, P b ↔ Q b) : Classical.choose hP = Classical.choose hQ := by
        have hEqual : P = Q := funext (fun b => propext (hPQ b))
        subst Q
        rfl
      have hChoice := sameChoice hLeft hex (fun _ => and_assoc)
      have hCutoff : (dyadicCutoffSchwartz : ℝ → ℂ) = (fun t => (dyadicCutoff t : ℂ)) :=
        funext dyadicCutoffSchwartz_apply
      simp only [crtNonzeroFrequency, if_pos hcrt, dyadicCutoffPoissonRemainder,
        SchwartzMap.fourier_coe, productCRTResidue, dif_pos hcrt, hChoice, hCutoff] <;> rfl
    · rename_i hNone
      obtain ⟨b,hq,hr,hb⟩ := hex
      exact (hNone ⟨b,⟨hq,hr⟩,hb⟩).elim
  · have hcrt : ¬crtCompatible q r p n := hc
    rw [if_neg hc]
    simp only [hcrt, if_false, crtNonzeroFrequency, tsum_zero, Complex.zero_re]

private noncomputable def filedPair (Y u M : ℝ) (g : ArithmeticFunction ℂ) (keep : ℕ → ℕ → ℕ → Prop) : ℝ :=
  let P (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let R (Y u : ℝ) := Icc 1 ⌊Y^(u-1/1000)⌋₊
  let S (Y u : ℝ) := Icc 1 ⌊Y^(542/1000-u)⌋₊
  let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
  (∑ q ∈ R Y u, ∑ r ∈ S Y u, ∑ s ∈ S Y u,
    if q*r∈D Y ∧ q*s∈D Y ∧ keep q r s then (q:ℂ)*(g r*star (g s))*
      ((∑ p ∈ P (Y^u), ∑ n ∈ P (Y^u), filedNonzero M (q*r) (q*s) p n):ℂ)
    else 0).re

private theorem filedPair_eq (Y u M : ℝ) (g : ArithmeticFunction ℂ) (keep : ℕ → ℕ → ℕ → Prop) :
    filedPair Y u M g keep =
      (commonWeightedPairSum (boxPrimes (Y^u)) (boxModuli (Y^(541/1000:ℝ)))
        ⌊Y^(u-1/1000)⌋₊ ⌊Y^(542/1000-u)⌋₊ g
        keep (nonzeroPairContribution M)).re := by
  unfold filedPair commonWeightedPairSum boxPrimes boxModuli
  simp only [filedNonzero_eq]

theorem boxEstimate : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro cells endpoint
  letI : TwinH2.PrimeConditions.EndpointEvidence := ⟨fun hA => endpoint _ hA⟩
  have hCells : RotatedCellSigned70 := by
    obtain ⟨C,hC,h⟩ := cells
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with Y hY
    intro a b c hang
    dsimp only
    intro g hg i hi j hj
    let u := min b c
    obtain ⟨hu,hU,_,hsum⟩ := fg_min_long_data hang
    have hscale : a+max b c=1-u := by dsimp only [u]; linarith
    rw [hscale]
    have hc := hY u hu hU g hg.1 hg.2 i hi j hj
    let keep := rotatedCellKeep ⌊Y^(u-1/1000)⌋₊ i j
    change filedPair Y u (Y^(1-u)) g keep + filedPair Y u (2*Y^(1-u)) g keep - _ ≤ 0 at hc
    rw [filedPair_eq,filedPair_eq] at hc
    exact sub_nonpos.mp hc
  have h := full_signed_of_rotated_cell_signed hCells
  obtain ⟨C,hC,hn⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hn] with Y hY
  intro u hu hU
  dsimp only
  intro g hgs hgn
  have hlong : u≤91/100-u := by linarith
  have hang : h2BoxAngles (9/100) u (91/100-u) :=
    ⟨le_rfl,by norm_num,hu,by linarith,by ring⟩
  have hw : OrderOneAt (Y^(542/1000-min u (91/100-u))) g := by
    rw [min_eq_left hlong]
    exact ⟨hgs,hgn⟩
  have hspecial := hY (9/100) u (91/100-u) hang g hw
  simp only [min_eq_left hlong,max_eq_right hlong,
    show (9/100:ℝ)+(91/100-u)=1-u by ring] at hspecial
  change filedPair Y u (Y^(1-u)) g (fun _ _ _ => True) +
    filedPair Y u (2*Y^(1-u)) g (fun _ _ _ => True) - _ ≤ 0
  rw [filedPair_eq,filedPair_eq]
  exact sub_nonpos.mpr hspecial

end TwinH2.Linnik
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H1_R1.H1 := TwinH2.Linnik.boxEstimate

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
