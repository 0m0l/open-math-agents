import OMAReductions.R_Green93_green_93_variants_bskk_small_R1_H1_R1
import Mathlib

/-!
# The large-Mahler-measure branch for small divisors in Green93

The proof combines a confluent Vandermonde coefficient bound with a count for
each divisor based on sparse coefficient restrictions. The exact statement is
the hypothesis `H2` of Left to Solve reduction #31861.
-/

namespace Green93Proof

/-
Root-power separation extracted from MrSeizy's merged Green93 proof (PR #6565).
https://github.com/lefttosolve2/open-math-agents/pull/6565
Source: proofs/Green93.green_93.lean, Git blob 70cda63cc338e7d190a7f6408d7e9d461aaab39c.
The source attributes upstream reuse to Steven Enamakel's Green93 Breuillard-Varju
sibling proof (5c57b0f), adapted there from ckkogler/odlyzko-poonen-lean at
e79540e23d591907eed55268f1ada10340d1de69, (c) 2026 Constantin Kogler, 0BSD.
-/

-- Source lines 2647–2687: Root and primitive-root automorphisms in normal extensions.
namespace OdlyzkoPoonen
open Polynomial
lemma root_ne_zero_of_constant_ne_zero {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (hP : P.coeff 0 ≠ 0) {x : K}
    (hx : x ∈ P.rootSet K) : x ≠ 0 := by
  intro hx0
  have he := aeval_eq_zero_of_mem_rootSet hx
  rw [hx0] at he
  apply hP
  apply (algebraMap F K).injective
  rw [map_zero (algebraMap F K), coeff_zero_eq_aeval_zero']
  exact he
lemma exists_algEquiv_map_root {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Normal F K] {P : F[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) {x y : K} (hx : x ∈ P.rootSet K)
    (hy : y ∈ P.rootSet K) : ∃ σ : K ≃ₐ[F] K, σ x = y := by
  apply minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic y)
  rw [← minpoly.eq_of_irreducible_of_monic hirr
    (aeval_eq_zero_of_mem_rootSet hy) hmonic]
  exact aeval_eq_zero_of_mem_rootSet hx
lemma algEquiv_map_mem_rootSet {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (σ : K ≃ₐ[F] K) {x : K}
    (hx : x ∈ P.rootSet K) : σ x ∈ P.rootSet K :=
  rootSet_mapsTo σ.toAlgHom hx
lemma exists_algEquiv_map_primitiveRoot {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {r : ℕ} (hr : 0 < r) {x y : K}
    (hx : IsPrimitiveRoot x r) (hy : IsPrimitiveRoot y r) :
    ∃ σ : K ≃ₐ[ℚ] K, σ x = y := by
  apply minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic y)
  rw [← cyclotomic_eq_minpoly_rat hy hr, cyclotomic_eq_minpoly_rat hx hr]
  exact minpoly.aeval ℚ x
lemma rootSet_nonempty_of_splits_of_irreducible {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (hmonic : P.Monic) (hirr : Irreducible P)
    (hsplit : (P.map (algebraMap F K)).Splits) : (P.rootSet K).Nonempty := by
  have hdegree : (P.map (algebraMap F K)).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective (algebraMap F K).injective]
    exact hirr.natDegree_pos.ne'
  obtain ⟨x, hx⟩ := hsplit.exists_eval_eq_zero (degree_ne_of_natDegree_ne hdegree)
  refine ⟨x, hmonic.mem_rootSet.mpr ?_⟩
  simpa only [eval_map, aeval_def] using hx
end OdlyzkoPoonen

-- Source lines 3546–3933: Root ratios, Chebyshev bounds, and prime separation.
namespace OdlyzkoPoonen
lemma primitiveRoot_mul_of_coprime {M : Type*} [CommMonoid M]
    {x y : M} {r s : ℕ} (hx : IsPrimitiveRoot x r) (hy : IsPrimitiveRoot y s)
    (hrs : r.Coprime s) : IsPrimitiveRoot (x * y) (r * s) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  have hc : (orderOf x).Coprime (orderOf y) := by
    rwa [← hx.eq_orderOf, ← hy.eq_orderOf]
  rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hc,
    ← hx.eq_orderOf, ← hy.eq_orderOf]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
lemma coprime_odd_or_odd {a b : ℕ} (h : a.Coprime b) : Odd a ∨ Odd b := by
  by_cases ha : Odd a
  · exact Or.inl ha
  · right
    have he : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ha)
    exact (h.of_dvd_left he).odd_of_left
lemma order_le_totient_sq_with_odd (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (Odd n → n ≤ n.totient ^ 2) := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p e hp
    cases e with
    | zero => simp
    | succ e =>
      rw [Nat.totient_prime_pow_succ hp]
      have hx : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
      by_cases hp2 : p = 2
      · subst p
        simp only [Nat.reduceSub, mul_one, pow_succ]
        constructor
        · nlinarith
        · intro ho
          have ht := Nat.odd_mul.mp ho
          norm_num at ht
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hs : p ≤ (p - 1) ^ 2 := by
          have he : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
          nlinarith
        have hx2 : p ^ e ≤ (p ^ e) ^ 2 := by nlinarith
        have hstrong : p ^ (e + 1) ≤ (p ^ e * (p - 1)) ^ 2 := by
          rw [pow_succ, mul_pow]
          exact Nat.mul_le_mul hx2 hs
        exact ⟨by omega, fun _ ↦ hstrong⟩
  · intro a b _ _ hab ha hb
    rw [Nat.totient_mul hab, mul_pow]
    constructor
    · rcases coprime_odd_or_odd hab with hoa | hob
      · have h := Nat.mul_le_mul (ha.2 hoa) hb.1
        nlinarith
      · have h := Nat.mul_le_mul ha.1 (hb.2 hob)
        nlinarith
    · intro ho
      exact Nat.mul_le_mul (ha.2 (Nat.odd_mul.mp ho).1) (hb.2 (Nat.odd_mul.mp ho).2)
lemma order_le_two_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (order_le_totient_sq_with_odd n).1
end OdlyzkoPoonen

noncomputable section
namespace OdlyzkoPoonen
open Polynomial
def polynomialRootRatios {F K : Type*} [Field F] [Field K] [Algebra F K]
    (P : F[X]) : Finset K := by
  classical
  exact ((P.aroots K).toFinset ×ˢ (P.aroots K).toFinset).image (fun ab ↦ ab.1 / ab.2)
lemma mem_polynomialRootRatios {F K : Type*} [Field F] [Field K] [Algebra F K]
    {P : F[X]} {z : K} : z ∈ polynomialRootRatios P ↔
      ∃ a ∈ P.rootSet K, ∃ b ∈ P.rootSet K, a / b = z := by
  classical
  rw [polynomialRootRatios, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    exact ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, he⟩
  · rintro ⟨a, ha, b, hb, he⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, he⟩
lemma card_polynomialRootRatios_le {F K : Type*} [Field F] [Field K] [Algebra F K]
    (P : F[X]) : (polynomialRootRatios (K := K) P).card ≤ P.natDegree ^ 2 := by
  classical
  have hcard : (P.aroots K).toFinset.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le _).trans P.card_roots_map_le_natDegree
  calc
    _ ≤ ((P.aroots K).toFinset ×ˢ (P.aroots K).toFinset).card := Finset.card_image_le
    _ = ((P.aroots K).toFinset.card) ^ 2 := by rw [Finset.card_product]; ring
    _ ≤ _ := Nat.pow_le_pow_left hcard 2
lemma algEquiv_map_mem_polynomialRootRatios {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (σ : K ≃ₐ[F] K) {z : K}
    (hz : z ∈ polynomialRootRatios P) : σ z ∈ polynomialRootRatios P := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_polynomialRootRatios.mp hz
  exact mem_polynomialRootRatios.mpr ⟨σ a, algEquiv_map_mem_rootSet σ ha,
    σ b, algEquiv_map_mem_rootSet σ hb, (map_div₀ σ a b).symm⟩
lemma primitiveRoots_subset_polynomialRootRatios {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {P : ℚ[X]} {r : ℕ} (hr : 0 < r) {z : K}
    (hz : z ∈ polynomialRootRatios P) (hprim : IsPrimitiveRoot z r) :
    primitiveRoots r K ⊆ polynomialRootRatios P := by
  intro y hy
  obtain ⟨σ, hσ⟩ := exists_algEquiv_map_primitiveRoot hr hprim
    ((mem_primitiveRoots hr).mp hy)
  rw [← hσ]
  exact algEquiv_map_mem_polynomialRootRatios σ hz
lemma totient_le_degree_sq_of_primitive_root_ratio {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {P : ℚ[X]} {r : ℕ} (hr : 0 < r) {z : K}
    (hz : z ∈ polynomialRootRatios P) (hprim : IsPrimitiveRoot z r) :
    r.totient ≤ P.natDegree ^ 2 := by
  rw [← hprim.card_primitiveRoots]
  exact (Finset.card_le_card (primitiveRoots_subset_polynomialRootRatios hr hz hprim)).trans
    (card_polynomialRootRatios_le P)
lemma order_le_two_degree_four_of_primitive_root_ratio {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {P : ℚ[X]} {r : ℕ} (hr : 0 < r) {z : K}
    (hz : z ∈ polynomialRootRatios P) (hprim : IsPrimitiveRoot z r) :
    r ≤ 2 * P.natDegree ^ 4 := by
  have ht := totient_le_degree_sq_of_primitive_root_ratio hr hz hprim
  have hsq := Nat.pow_le_pow_left ht 2
  have ho := order_le_two_totient_sq r
  nlinarith
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators
def HasRootRatioOrder {F : Type*} [Field F] (P : F[X]) (K : Type*) [Field K]
    [Algebra F K] (r : ℕ) : Prop :=
  ∃ z ∈ polynomialRootRatios (K := K) P, IsPrimitiveRoot z r
lemma hasRootRatioOrder_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    {P : F[X]} (hconst : P.coeff 0 ≠ 0) (hne : (P.rootSet K).Nonempty) :
    HasRootRatioOrder P K 1 := by
  obtain ⟨a, ha⟩ := hne
  refine ⟨1, mem_polynomialRootRatios.mpr ⟨a, ha, a, ha, ?_⟩, IsPrimitiveRoot.one⟩
  exact div_self (root_ne_zero_of_constant_ne_zero hconst ha)
lemma HasRootRatioOrder.mul_of_coprime {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Normal F K] {P : F[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0) {r s : ℕ}
    (hr : HasRootRatioOrder P K r) (hs : HasRootRatioOrder P K s)
    (hrs : r.Coprime s) : HasRootRatioOrder P K (r * s) := by
  obtain ⟨z, hz, hzr⟩ := hr
  obtain ⟨w, hw, hws⟩ := hs
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_polynomialRootRatios.mp hz
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_polynomialRootRatios.mp hw
  obtain ⟨σ, hσ⟩ := exists_algEquiv_map_root hmonic hirr hc ha
  have hds := algEquiv_map_mem_rootSet σ hd
  have hs' : IsPrimitiveRoot (a / σ d) s := by
    simpa only [map_div₀, hσ] using hws.map_of_injective σ.injective
  have hm := primitiveRoot_mul_of_coprime hzr.inv hs' hrs
  have ha0 := root_ne_zero_of_constant_ne_zero hconst ha
  have hb0 := root_ne_zero_of_constant_ne_zero hconst hb
  have hd0 := root_ne_zero_of_constant_ne_zero hconst hds
  have he : (a / b)⁻¹ * (a / σ d) = b / σ d := by field_simp
  rw [he] at hm
  exact ⟨b / σ d, mem_polynomialRootRatios.mpr ⟨b, hb, σ d, hds, rfl⟩, hm⟩
lemma hasRootRatioOrder_prod_primes {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Normal F K] {P : F[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hne : (P.rootSet K).Nonempty) (t : Finset ℕ)
    (hprime : ∀ p ∈ t, p.Prime) (horder : ∀ p ∈ t, HasRootRatioOrder P K p) :
    HasRootRatioOrder P K (∏ p ∈ t, p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasRootRatioOrder_one hconst hne
  | @insert p t hp ih =>
    rw [Finset.prod_insert hp]
    apply HasRootRatioOrder.mul_of_coprime hmonic hirr hconst
      (horder p (Finset.mem_insert_self _ _))
      (ih (fun q hq ↦ hprime q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ horder q (Finset.mem_insert_of_mem hq)))
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply (Nat.coprime_primes (hprime p (Finset.mem_insert_self _ _))
      (hprime q (Finset.mem_insert_of_mem hq))).mpr
    intro he
    exact hp (he ▸ hq)
lemma prime_bad_power_hasRootRatioOrder {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (hconst : P.coeff 0 ≠ 0) {p : ℕ}
    (hp : p.Prime) (hbad : ¬ Set.InjOn (fun x : K ↦ x ^ p) (P.rootSet K)) :
    HasRootRatioOrder P K p := by
  classical
  simp only [Set.InjOn, not_forall] at hbad
  obtain ⟨a, ha, b, hb, he, hne⟩ := hbad
  have hb0 := root_ne_zero_of_constant_ne_zero hconst hb
  refine ⟨a / b, mem_polynomialRootRatios.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
  apply isPrimitiveRoot_of_mem_nthRootsFinset hp
  · apply (mem_nthRootsFinset hp.pos 1).mpr
    rw [div_pow, he, div_self (pow_ne_zero _ hb0)]
  · intro h
    exact hne (((div_eq_iff hb0).mp h).trans (one_mul b))
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Filter
open scoped Topology
lemma tendsto_log_div_sqrt_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  simpa only [← Real.sqrt_eq_rpow] using h
lemma eventually_theta_ge_half_log_two_mul :
    ∀ᶠ x : ℝ in atTop, (Real.log 2 / 2) * x ≤ Chebyshev.theta x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : Tendsto (fun x : ℝ ↦ (Real.log 2 + Real.log 3) / x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).const_mul
        (Real.log 2 + Real.log 3)
  have hl : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hc.eventually_le_const (by positivity : 0 < Real.log 2 / 6),
    hl.eventually_le_const (by positivity : 0 < Real.log 2 / 6),
    tendsto_log_div_sqrt_atTop.eventually_le_const (by positivity : 0 < Real.log 2 / 12)]
    with x hx hcx hlx hsx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hc' := (div_le_iff₀ hx0).mp hcx
  have hl' := (div_le_iff₀ hx0).mp hlx
  have hs' := (div_le_iff₀ hs0).mp hsx
  have hsbound : 2 * Real.sqrt x * Real.log x ≤ (Real.log 2 / 6) * x := by
    calc
      _ ≤ 2 * Real.sqrt x * ((Real.log 2 / 12) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = (Real.log 2 / 6) * (Real.sqrt x) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hx0.le]
  have hshift : Real.log (x + 2) ≤ Real.log 3 + Real.log x := by
    have h := Real.log_le_log (by linarith : 0 < x + 2)
      (by linarith : x + 2 ≤ 3 * x)
    rwa [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hx0.ne'] at h
  have htheta := Chebyshev.theta_ge' hx
  nlinarith
lemma eventually_theta_eight_mul_sub_ge :
    ∀ᶠ x : ℝ in atTop, x ≤ Chebyshev.theta (8 * x) - Chebyshev.theta x := by
  have ht : Tendsto (fun x : ℝ ↦ 8 * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 8)).mpr tendsto_id
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    ht.eventually eventually_theta_ge_half_log_two_mul] with x hx hlower
  have hupper := Chebyshev.theta_le_log4_mul_x hx
  rw [hlog4] at hupper
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) hx]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
def primesInInterval (a b : ℕ) : Finset ℕ := Nat.primesLE b \ Nat.primesLE a
def primeIntervalProduct (a b : ℕ) : ℕ := ∏ p ∈ primesInInterval a b, p
lemma mem_primesInInterval {a b p : ℕ} :
    p ∈ primesInInterval a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  simp only [primesInInterval, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hb, hp⟩, ha⟩
    exact ⟨hp, lt_of_not_ge (fun hpa ↦ ha ⟨hpa, hp⟩), hb⟩
  · rintro ⟨hp, ha, hb⟩
    exact ⟨⟨hb, hp⟩, by omega⟩
lemma primeIntervalProduct_pos (a b : ℕ) : 0 < primeIntervalProduct a b := by
  apply Finset.prod_pos
  intro p hp
  exact (mem_primesInInterval.mp hp).1.pos
lemma log_primeIntervalProduct {a b : ℕ} (hab : a ≤ b) :
    Real.log (primeIntervalProduct a b : ℝ) =
      Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) := by
  rw [primeIntervalProduct, Nat.cast_prod, Real.log_prod]
  · rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    exact Finset.sum_sdiff_eq_sub (Nat.primesLE_mono hab)
  · intro p hp
    exact_mod_cast (mem_primesInInterval.mp hp).1.ne_zero
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Filter
lemma eventually_exp_le_primeIntervalProduct :
    ∀ᶠ n : ℕ in atTop, Real.exp (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ) := by
  filter_upwards [eventually_theta_eight_mul_sub_ge.natCast_atTop] with n hn
  have hp : (0 : ℝ) < (primeIntervalProduct n (8 * n) : ℝ) :=
    Nat.cast_pos.mpr (primeIntervalProduct_pos _ _)
  apply (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hp)
  rw [log_primeIntervalProduct (by omega : n ≤ 8 * n)]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hn
lemma exists_threshold_exp_le_primeIntervalProduct :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      Real.exp (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp eventually_exp_le_primeIntervalProduct
  exact ⟨max 1 n₀, le_max_left _ _, fun n hn ↦ hn₀ n ((le_max_right _ _).trans hn)⟩
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators
lemma exists_prime_separating_root_powers_of_product_lt {K : Type*}
    [Field K] [CharZero K] [Normal ℚ K] {P : ℚ[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hne : (P.rootSet K).Nonempty) (t : Finset ℕ) (hprime : ∀ p ∈ t, p.Prime)
    (hlarge : 2 * P.natDegree ^ 4 < ∏ p ∈ t, p) :
    ∃ p ∈ t, Set.InjOn (fun x : K ↦ x ^ p) (P.rootSet K) := by
  classical
  by_contra! hbad
  have horder : HasRootRatioOrder P K (∏ p ∈ t, p) :=
    hasRootRatioOrder_prod_primes hmonic hirr hconst hne t hprime
      (fun p hp ↦ prime_bad_power_hasRootRatioOrder hconst (hprime p hp) (hbad p hp))
  obtain ⟨z, hz, hprim⟩ := horder
  have hpos : 0 < ∏ p ∈ t, p := Finset.prod_pos (fun p hp ↦ (hprime p hp).pos)
  exact (not_lt_of_ge (order_le_two_degree_four_of_primitive_root_ratio hpos hz hprim)) hlarge
lemma exists_prime_in_interval_separating_root_powers {K : Type*}
    [Field K] [CharZero K] [Normal ℚ K] {P : ℚ[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hne : (P.rootSet K).Nonempty) {a b : ℕ}
    (hlarge : 2 * P.natDegree ^ 4 < primeIntervalProduct a b) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ b ∧
      Set.InjOn (fun x : K ↦ x ^ p) (P.rootSet K) := by
  obtain ⟨p, hp, hinj⟩ := exists_prime_separating_root_powers_of_product_lt
    hmonic hirr hconst hne (primesInInterval a b)
    (fun p hp ↦ (mem_primesInInterval.mp hp).1) hlarge
  exact ⟨p, (mem_primesInInterval.mp hp).1, (mem_primesInInterval.mp hp).2.1,
    (mem_primesInInterval.mp hp).2.2, hinj⟩
lemma exists_prime_separating_root_powers_of_log_lt {K : Type*}
    [Field K] [CharZero K] [Normal ℚ K] {P : ℚ[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hsplit : (P.map (algebraMap ℚ K)).Splits) {n : ℕ}
    (hgrowth : Real.exp (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ))
    (hlog : Real.log (2 * (P.natDegree : ℝ) ^ 4) < (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 8 * n ∧
      Set.InjOn (fun x : K ↦ x ^ p) (P.rootSet K) := by
  apply exists_prime_in_interval_separating_root_powers hmonic hirr hconst
    (rootSet_nonempty_of_splits_of_irreducible hmonic hirr hsplit)
  have hd : (0 : ℝ) < (P.natDegree : ℝ) := Nat.cast_pos.mpr hirr.natDegree_pos
  have hlt : 2 * (P.natDegree : ℝ) ^ 4 < (primeIntervalProduct n (8 * n) : ℝ) := by
    calc
      _ = Real.exp (Real.log (2 * (P.natDegree : ℝ) ^ 4)) :=
        (Real.exp_log (by positivity)).symm
      _ < Real.exp (n : ℝ) := Real.exp_lt_exp.mpr hlog
      _ ≤ _ := hgrowth
  exact_mod_cast hlt
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma exists_prime_separating_complex_roots_of_log_lt {P : ℚ[X]}
    (hmonic : P.Monic) (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0) {n : ℕ}
    (hgrowth : Real.exp (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ))
    (hlog : Real.log (2 * (P.natDegree : ℝ) ^ 4) < (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 8 * n ∧
      Set.InjOn (fun x : ℂ ↦ x ^ p) (P.rootSet ℂ) := by
  have : Normal ℚ P.SplittingField := by
    convert (Polynomial.SplittingField.instNormal P) using 1
    exact Subsingleton.elim _ _
  obtain ⟨p, hp, hnp, hpn, hinj⟩ := exists_prime_separating_root_powers_of_log_lt
    (K := P.SplittingField) hmonic hirr hconst (SplittingField.splits P) hgrowth hlog
  refine ⟨p, hp, hnp, hpn, ?_⟩
  let j : P.SplittingField →ₐ[ℚ] ℂ := SplittingField.lift P (IsAlgClosed.splits _)
  have himage := (SplittingField.splits P).image_rootSet j
  intro z hz w hw he
  rw [← himage] at hz hw
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, rfl⟩ := hw
  apply congrArg j
  apply hinj ha hb
  apply j.injective
  change j (a ^ p) = j (b ^ p)
  rw [map_pow, map_pow]
  exact he
lemma exists_prime_separating_integer_polynomial_roots_of_log_lt {J : ℤ[X]}
    (hmonic : J.Monic) (hirr : Irreducible (J.map (Int.castRingHom ℚ)))
    (hconst : J.coeff 0 ≠ 0) {n : ℕ}
    (hgrowth : Real.exp (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ))
    (hlog : Real.log (2 * (J.natDegree : ℝ) ^ 4) < (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 8 * n ∧
      ∀ z ∈ (J.map (Int.castRingHom ℂ)).roots,
      ∀ w ∈ (J.map (Int.castRingHom ℂ)).roots, z ^ p = w ^ p → z = w := by
  have hconstQ : (J.map (Int.castRingHom ℚ)).coeff 0 ≠ 0 := by
    simpa only [coeff_map, Int.coe_castRingHom, Int.cast_ne_zero] using hconst
  have hlogQ : Real.log (2 * ((J.map (Int.castRingHom ℚ)).natDegree : ℝ) ^ 4) < n := by
    rwa [natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective
      (Int.castRingHom ℚ))]
  obtain ⟨p, hp, hnp, hpn, hinj⟩ := exists_prime_separating_complex_roots_of_log_lt
    (hmonic.map _) hirr hconstQ hgrowth hlogQ
  have heq : (J.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      J.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  refine ⟨p, hp, hnp, hpn, ?_⟩
  intro z hz w hw he
  apply hinj ?_ ?_ he
  · change z ∈ ((J.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).roots.toFinset
    rw [heq]
    exact Multiset.mem_toFinset.mpr hz
  · change w ∈ ((J.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).roots.toFinset
    rw [heq]
    exact Multiset.mem_toFinset.mpr hw
end OdlyzkoPoonen

-- Source lines 4318–4360: Uniform logarithmic prime separation.
namespace OdlyzkoPoonen
open Polynomial
lemma exists_uniform_logarithmic_root_power_prime :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℤ[X], J.Monic →
      Irreducible (J.map (Int.castRingHom ℚ)) → J.coeff 0 ≠ 0 →
      ∀ s : ℝ, C * (1 + Real.log (J.natDegree : ℝ)) ≤ s →
      ∃ p : ℕ, p.Prime ∧ s < (p : ℝ) ∧ (p : ℝ) ≤ 16 * s ∧
        ∀ z ∈ (J.map (Int.castRingHom ℂ)).roots,
        ∀ w ∈ (J.map (Int.castRingHom ℂ)).roots, z ^ p = w ^ p → z = w := by
  obtain ⟨n₀, hn₀, hgrowth⟩ := exists_threshold_exp_le_primeIntervalProduct
  refine ⟨max 5 (n₀ : ℝ), by positivity, ?_⟩
  intro J hmonic hirr hconst s hs
  have hdegree : 0 < J.natDegree := by
    have h := hirr.natDegree_pos
    rw [natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective
      (Int.castRingHom ℚ))] at h
    exact h
  have hd : (0 : ℝ) < (J.natDegree : ℝ) := Nat.cast_pos.mpr hdegree
  have hlogd : 0 ≤ Real.log (J.natDegree : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hdegree)
  have hC : (5 : ℝ) ≤ max 5 (n₀ : ℝ) := le_max_left _ _
  have hN : (n₀ : ℝ) ≤ max 5 (n₀ : ℝ) := le_max_right _ _
  have hsC : max 5 (n₀ : ℝ) ≤ s := by nlinarith
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hceil : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
  have hn : n₀ ≤ ⌈s⌉₊ := by exact_mod_cast hN.trans (hsC.trans hceil)
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog : Real.log (2 * (J.natDegree : ℝ) ^ 4) < (⌈s⌉₊ : ℝ) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ hd.ne'), Real.log_pow]
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (by linarith : 0 ≤ 1 + Real.log (J.natDegree : ℝ))]
  obtain ⟨p, hp, hnp, hpn, hsep⟩ :=
    exists_prime_separating_integer_polynomial_roots_of_log_lt
      hmonic hirr hconst (hgrowth _ hn) hlog
  refine ⟨p, hp, hceil.trans_lt (by exact_mod_cast hnp), ?_, hsep⟩
  have hceilupper := Nat.ceil_lt_add_one hs0
  have hpn' : (p : ℝ) ≤ 8 * (⌈s⌉₊ : ℝ) := by exact_mod_cast hpn
  nlinarith
end OdlyzkoPoonen

end

end Green93Proof

/-
Code extracted and adapted from the Apache-2.0 Left to Solve repository.

The confluent Vandermonde, root-family, and integral resultant lemmas below
are extracted from @MrSeizy's accepted Green93 proof (PR #6565, blob
70cda63cc338e7d190a7f6408d7e9d461aaab39c).
Source: https://github.com/lefttosolve2/open-math-agents/pull/6565
Its header also credits Steven Enamakel's sibling proof at 5c57b0f and
Constantin Kogler's odlyzko-poonen-lean at e79540e23d591907eed55268f1ada10340d1de69
(copyright 2026 Constantin Kogler, 0BSD).

The coefficient bound specializes the repeated-node method to the height
estimate used in Bary-Soroker, Koukoulopoulos and Kozma, Lemma 3.4.
-/

noncomputable section
namespace Green93Height
open Polynomial
open scoped BigOperators Classical

lemma taylor_X_sub_C_self {R : Type*} [CommRing R] (a : R) :
    taylor a (X - C a) = X := by simp
lemma taylor_coeff_pow_X_sub_C_mul {R : Type*} [CommRing R]
    (a : R) (r k : ℕ) (Q : R[X]) :
    (taylor a ((X - C a) ^ r * Q)).coeff k =
      if r ≤ k then (taylor a Q).coeff (k - r) else 0 := by
  rw [taylor_mul, taylor_pow, taylor_X_sub_C_self, coeff_X_pow_mul']
lemma hasseDeriv_eval_pow_X_sub_C_mul {R : Type*} [CommRing R]
    (a : R) (r : ℕ) (Q : R[X]) :
    (hasseDeriv r ((X - C a) ^ r * Q)).eval a = Q.eval a := by
  rw [← taylor_coeff, taylor_coeff_pow_X_sub_C_mul]
  simp
lemma hasseDeriv_eval_pow_X_sub_C_mul_of_lt {R : Type*} [CommRing R]
    (a : R) {r k : ℕ} (hkr : k < r) (Q : R[X]) :
    (hasseDeriv k ((X - C a) ^ r * Q)).eval a = 0 := by
  rw [← taylor_coeff, taylor_coeff_pow_X_sub_C_mul, if_neg (not_le.mpr hkr)]
lemma prod_X_sub_C_factor_at {ι R : Type*} [CommRing R]
    (s : Finset ι) (x : ι → R) (a : R) :
    (∏ i ∈ s, (X - C (x i))) =
      (X - C a) ^ (s.filter (fun i ↦ x i = a)).card *
        ∏ i ∈ s.filter (fun i ↦ x i ≠ a), (X - C (x i)) := by
  conv_lhs => rw [← Finset.prod_filter_mul_prod_filter_not s (fun i ↦ x i = a)
    (fun i ↦ (X - C (x i) : R[X]))]
  congr 1
  calc
    _ = ∏ _i ∈ s.filter (fun i ↦ x i = a), (X - C a : R[X]) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := by rw [Finset.prod_const]
lemma hasseDeriv_prod_X_sub_C_eval_multiplicity {ι R : Type*} [CommRing R]
    (s : Finset ι) (x : ι → R) (a : R) :
    (hasseDeriv (s.filter (fun i ↦ x i = a)).card
      (∏ i ∈ s, (X - C (x i)))).eval a =
      ∏ i ∈ s.filter (fun i ↦ x i ≠ a), (a - x i) := by
  rw [prod_X_sub_C_factor_at s x a, hasseDeriv_eval_pow_X_sub_C_mul]
  simp only [eval_prod, eval_sub, eval_X, eval_C]
lemma hasseDeriv_prod_X_sub_C_eval_eq_zero_of_lt {ι R : Type*} [CommRing R]
    (s : Finset ι) (x : ι → R) (a : R) {k : ℕ}
    (hk : k < (s.filter (fun i ↦ x i = a)).card) :
    (hasseDeriv k (∏ i ∈ s, (X - C (x i)))).eval a = 0 := by
  rw [prod_X_sub_C_factor_at s x a]
  exact hasseDeriv_eval_pow_X_sub_C_mul_of_lt a hk _

def rootPrefixPolynomial {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (j : Fin n) : R[X] := ∏ i ∈ Finset.Iio j, (X - C (x i))
def rootPrefixMultiplicity {R : Type*} {n : ℕ} (x : Fin n → R) (i : Fin n) : ℕ :=
  ((Finset.Iio i).filter (fun j ↦ x j = x i)).card
def confluentVandermonde {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ (j.val.choose (rootPrefixMultiplicity x i) : R) *
    x i ^ (j.val - rootPrefixMultiplicity x i)
lemma rootPrefixPolynomial_monic {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (j : Fin n) : (rootPrefixPolynomial x j).Monic := by
  exact monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (x i))
lemma rootPrefixPolynomial_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (x : Fin n → R) (j : Fin n) : (rootPrefixPolynomial x j).natDegree = j.val := by
  rw [rootPrefixPolynomial, natDegree_finsetProd_X_sub_C_eq_card, Fin.card_Iio]
lemma rootPrefixMultiplicity_lt_later_count {R : Type*} {n : ℕ}
    (x : Fin n → R) {i j : Fin n} (hij : i < j) :
    rootPrefixMultiplicity x i < ((Finset.Iio j).filter (fun k ↦ x k = x i)).card := by
  have hi : i ∉ (Finset.Iio i).filter (fun k ↦ x k = x i) := by simp
  have hsub : insert i ((Finset.Iio i).filter (fun k ↦ x k = x i)) ⊆
      (Finset.Iio j).filter (fun k ↦ x k = x i) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp [hij]
    · obtain ⟨hk, he⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hk).trans hij), he⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hi] at hc
  exact hc
lemma hasseDeriv_eval_eq_sum_fin {R : Type*} [CommRing R] (a : R) (k : ℕ)
    {n : ℕ} (P : R[X]) (hP : P.natDegree < n) :
    (hasseDeriv k P).eval a =
      ∑ j : Fin n, (j.val.choose k : R) * a ^ (j.val - k) * P.coeff j.val := by
  conv_lhs => rw [P.as_sum_range' n hP]
  rw [map_sum, eval_finsetSum, Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (j.choose k : R) * a ^ (j - k) * P.coeff j)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [hasseDeriv_monomial, eval_monomial]
  ring
lemma confluentVandermonde_mul_coefficients {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (P : Fin n → R[X]) (hP : ∀ j, (P j).natDegree < n) :
    confluentVandermonde x * Matrix.of (fun i j : Fin n ↦ (P j).coeff i.val) =
      Matrix.of (fun i j ↦ (hasseDeriv (rootPrefixMultiplicity x i) (P j)).eval (x i)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [hasseDeriv_eval_eq_sum_fin _ _ _ (hP j)]
  rfl
lemma confluentVandermonde_newton_lowerTriangular {R : Type*} [CommRing R]
    {n : ℕ} (x : Fin n → R) :
    (Matrix.of (fun i j : Fin n ↦ (hasseDeriv (rootPrefixMultiplicity x i)
      (rootPrefixPolynomial x j)).eval (x i))).IsLowerTriangular := by
  intro i j hij
  exact hasseDeriv_prod_X_sub_C_eval_eq_zero_of_lt _ _ _
    (rootPrefixMultiplicity_lt_later_count x hij)
lemma confluentVandermonde_newton_diagonal {R : Type*} [CommRing R]
    {n : ℕ} (x : Fin n → R) (i : Fin n) :
    (hasseDeriv (rootPrefixMultiplicity x i) (rootPrefixPolynomial x i)).eval (x i) =
      ∏ j ∈ (Finset.Iio i).filter (fun j ↦ x j ≠ x i), (x i - x j) := by
  exact hasseDeriv_prod_X_sub_C_eval_multiplicity _ _ _
lemma det_confluentVandermonde {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (x : Fin n → R) :
    (confluentVandermonde x).det =
      ∏ i : Fin n, ∏ j ∈ (Finset.Iio i).filter (fun j ↦ x j ≠ x i), (x i - x j) := by
  have hc : (Matrix.of (fun i j : Fin n ↦ (rootPrefixPolynomial x j).coeff i.val)).det = 1 :=
    Matrix.det_matrixOfPolynomials _ (rootPrefixPolynomial_natDegree x) (rootPrefixPolynomial_monic x)
  have he := congrArg Matrix.det (confluentVandermonde_mul_coefficients x
    (rootPrefixPolynomial x) (fun j ↦ (rootPrefixPolynomial_natDegree x j).trans_lt j.isLt))
  rw [Matrix.det_mul, hc, mul_one,
    Matrix.det_of_isLowerTriangular _ (confluentVandermonde_newton_lowerTriangular x)] at he
  rw [he]
  exact Finset.prod_congr rfl (fun i _ ↦ confluentVandermonde_newton_diagonal x i)

lemma norm_det_le_factorial_mul_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℝ) (hA : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ (n.factorial : ℝ) * ∏ i, b i := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i, b i := by
      apply Finset.sum_le_sum
      intro σ hσ
      have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [norm_mul, hs, one_mul, norm_prod]
      calc
        _ ≤ ∏ i, b (σ i) := Finset.prod_le_prod (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hA _ _)
        _ = _ := Equiv.prod_comp σ b
    _ = _ := by simp [Fintype.card_perm]

lemma norm_confluentVandermonde_entry_le {n : ℕ} (x : Fin n → ℂ) (i j : Fin n) :
    ‖confluentVandermonde x i j‖ ≤
      (n : ℝ) ^ rootPrefixMultiplicity x i * (max 1 ‖x i‖) ^ n := by
  have hc : ((j.val.choose (rootPrefixMultiplicity x i) : ℕ) : ℝ) ≤
      (n : ℝ) ^ rootPrefixMultiplicity x i := by
    exact_mod_cast (Nat.choose_le_pow j.val (rootPrefixMultiplicity x i)).trans
      (Nat.pow_le_pow_left j.isLt.le _)
  have hm : ‖x i‖ ^ (j.val - rootPrefixMultiplicity x i) ≤ (max 1 ‖x i‖) ^ n := by
    calc
      _ ≤ (max 1 ‖x i‖) ^ (j.val - rootPrefixMultiplicity x i) :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) ((Nat.sub_le _ _).trans j.isLt.le)
  simp only [confluentVandermonde, norm_mul, Complex.norm_natCast, norm_pow]
  exact mul_le_mul hc hm (by positivity) (by positivity)
lemma norm_det_confluentVandermonde_le {n : ℕ} (x : Fin n → ℂ) :
    ‖(confluentVandermonde x).det‖ ≤
      (n.factorial : ℝ) * (n : ℝ) ^ (∑ i, rootPrefixMultiplicity x i) *
        (∏ i, max 1 ‖x i‖) ^ n := by
  have h := norm_det_le_factorial_mul_prod (confluentVandermonde x)
    (fun i ↦ (n : ℝ) ^ rootPrefixMultiplicity x i * (max 1 ‖x i‖) ^ n)
    (norm_confluentVandermonde_entry_le x)
  simpa only [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, mul_assoc] using h
lemma norm_det_confluentVandermonde_le_power {n : ℕ} (x : Fin n → ℂ) :
    ‖(confluentVandermonde x).det‖ ≤
      (n : ℝ) ^ (n + ∑ i, rootPrefixMultiplicity x i) * (∏ i, max 1 ‖x i‖) ^ n := by
  have hf : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc
    _ ≤ (n.factorial : ℝ) * (n : ℝ) ^ (∑ i, rootPrefixMultiplicity x i) *
        (∏ i, max 1 ‖x i‖) ^ n := norm_det_confluentVandermonde_le x
    _ ≤ (n : ℝ) ^ n * (n : ℝ) ^ (∑ i, rootPrefixMultiplicity x i) *
        (∏ i, max 1 ‖x i‖) ^ n := by gcongr
    _ = _ := by rw [pow_add]

lemma prod_max_norm_eq_mahler_of_factorization {β : Type*} [Fintype β]
    (α : β → ℂ) {f : ℂ[X]} (hf : f = ∏ a, (X - C (α a))) :
    (∏ a, max 1 ‖α a‖) = f.mahlerMeasure := by
  rw [hf]
  simp only [Finset.prod_eq_multiset_prod]
  rw [prod_mahlerMeasure_eq_mahlerMeasure_prod]
  simp only [Multiset.map_map, Function.comp_def, mahlerMeasure_X_sub_C]

lemma exists_injective_complex_root_family {f : ℂ[X]} (hf : f.Monic)
    (hn : f.roots.Nodup) :
    ∃ x : Fin f.natDegree → ℂ, Function.Injective x ∧
      (∀ i, x i ∈ f.roots) ∧ f = ∏ i, (X - C (x i)) := by
  let S := f.roots.toFinset
  have hc : Fintype.card S = f.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hn,
      ← (IsAlgClosed.splits f).natDegree_eq_card_roots]
  let e : Fin f.natDegree ≃ S := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨(fun i ↦ (e i : ℂ)), Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · intro i
    exact Multiset.mem_toFinset.mp (e i).property
  · calc
      f = (f.roots.map (fun z ↦ X - C z)).prod :=
        (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
      _ = ∏ z ∈ S, (X - C z) := by
        rw [Finset.prod_eq_multiset_prod]
        dsimp [S]
        rw [hn.dedup]
      _ = ∏ z : S, (X - C (z : ℂ)) := (Finset.prod_coe_sort _ _).symm
      _ = ∏ i : Fin f.natDegree, (X - C (e i : ℂ)) :=
        (e.prod_comp (fun z : S ↦ (X - C (z : ℂ)))).symm

lemma complex_roots_nodup_of_rational_irreducible {J : ℤ[X]}
    (hJ : Irreducible (J.map (Int.castRingHom ℚ))) :
    (J.map (Int.castRingHom ℂ)).roots.Nodup := by
  have heq : (J.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      J.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  rw [← heq]
  exact nodup_roots hJ.separable.map

lemma exists_integer_root_family {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (Int.castRingHom ℚ))) :
    ∃ x : Fin J.natDegree → ℂ, Function.Injective x ∧
      (∀ i, x i ∈ (J.map (Int.castRingHom ℂ)).roots) ∧
      J.map (Int.castRingHom ℂ) = ∏ i, (X - C (x i)) := by
  have h := exists_injective_complex_root_family (hJ.map (Int.castRingHom ℂ))
    (complex_roots_nodup_of_rational_irreducible hirr)
  rwa [hJ.natDegree_map] at h

lemma prod_symmetric_eq_lower_sq {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [CommMonoid M] (f : ι → ι → M) (hsym : ∀ i j, f i j = f j i)
    (hdiag : ∀ i, f i i = 1) :
    (∏ i, ∏ j, f i j) = (∏ i, ∏ j ∈ Finset.Iio i, f i j) ^ 2 := by
  classical
  have hf (i j : ι) : f i j =
      (if j < i then f i j else 1) * (if i < j then f i j else 1) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hdiag]
    · simp [h, not_lt_of_gt h]
  have he : (∏ i, ∏ j, if i < j then f i j else 1) =
      ∏ i, ∏ j, if j < i then f i j else 1 := by
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i hi
    apply Finset.prod_congr rfl
    intro j hj
    rw [hsym j i]
  calc
    (∏ i, ∏ j, f i j) = ∏ i, ∏ j,
        ((if j < i then f i j else 1) * (if i < j then f i j else 1)) := by
      exact Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (fun j _ ↦ hf i j))
    _ = (∏ i, ∏ j, if j < i then f i j else 1) *
        (∏ i, ∏ j, if i < j then f i j else 1) := by
      simp only [Finset.prod_mul_distrib]
    _ = (∏ i, ∏ j, if j < i then f i j else 1) ^ 2 := by rw [he, pow_two]
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp only [← Finset.prod_filter]
      congr 1
      ext j
      simp

lemma norm_det_confluentVandermonde_sq {n : ℕ} (x : Fin n → ℂ) :
    ‖(confluentVandermonde x).det‖ ^ 2 =
      ∏ i, ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖ := by
  rw [prod_symmetric_eq_lower_sq _
    (fun i j ↦ by
      by_cases h : x i = x j
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), norm_sub_rev])
    (fun i ↦ by simp), det_confluentVandermonde, norm_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [norm_prod, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j hj
  by_cases h : x j = x i
  · rw [if_neg (not_not_intro h), if_pos h.symm]
  · rw [if_pos h, if_neg (Ne.symm h)]
lemma norm_det_confluentVandermonde_sq_equiv {ι : Type*} [Fintype ι]
    {n : ℕ} (e : Fin n ≃ ι) (x : ι → ℂ) :
    ‖(confluentVandermonde (x ∘ e)).det‖ ^ 2 =
      ∏ i, ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖ := by
  rw [norm_det_confluentVandermonde_sq]
  simp only [Function.comp_apply]
  calc
    _ = ∏ i : Fin n, ∏ j : ι,
        if x (e i) = x j then (1 : ℝ) else ‖x (e i) - x j‖ := by
      apply Finset.prod_congr rfl
      intro i hi
      exact e.prod_comp (fun j : ι ↦ if x (e i) = x j then (1 : ℝ) else ‖x (e i) - x j‖)
    _ = _ := e.prod_comp (fun i : ι ↦ ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖)

lemma nat_le_norm_intCast_of_dvd {a : ℕ} {z : ℤ} (hd : (a : ℤ) ∣ z) (hz : z ≠ 0) :
    (a : ℝ) ≤ ‖(z : ℂ)‖ := by
  have h := Int.natAbs_le_of_dvd_ne_zero hd hz
  have he : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [he]
  exact_mod_cast h

lemma resultant_prod_X_sub_C {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    (x : ι → R) (Q : R[X]) :
    resultant (∏ i, (X - C (x i))) Q = ∏ i, Q.eval (x i) := by
  rw [resultant_prod_left _ _ _ _ (by simp) le_rfl]
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]

lemma eval_derivative_prod_X_sub_C {ι R : Type*} [Fintype ι] [CommRing R]
    (x : ι → R) (hx : Function.Injective x) (i : ι) :
    (derivative (∏ j, (X - C (x j)))).eval (x i) =
      ∏ j, if x i = x j then (1 : R) else x i - x j := by
  have hc : (Finset.univ.filter (fun j ↦ x j = x i)).card = 1 := by
    have he : Finset.univ.filter (fun j ↦ x j = x i) = {i} := by
      ext j
      simp [hx.eq_iff]
    rw [he, Finset.card_singleton]
  have h := hasseDeriv_prod_X_sub_C_eval_multiplicity Finset.univ x (x i)
  rw [hc, hasseDeriv_one, Finset.prod_filter] at h
  rw [h]
  apply Finset.prod_congr rfl
  intro j hj
  by_cases he : x j = x i
  · rw [if_neg (not_not_intro he), if_pos he.symm]
  · rw [if_pos he, if_neg (Ne.symm he)]
lemma norm_resultant_derivative_eq_root_product {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (hx : Function.Injective x) {f : ℂ[X]}
    (hf : f = ∏ i, (X - C (x i))) :
    ‖resultant f f.derivative‖ =
      ∏ i, ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖ := by
  rw [hf, resultant_prod_X_sub_C, norm_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [eval_derivative_prod_X_sub_C x hx, norm_prod]
  apply Finset.prod_congr rfl
  intro j hj
  split_ifs <;> simp

lemma resultant_map_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) (f g : R[X]) :
    resultant (f.map φ) (g.map φ) = φ (resultant f g) := by
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
    resultant_map_map]

lemma one_le_norm_derivative_resultant_of_integer_root_family
    {ι : Type*} [Fintype ι] (J : ℤ[X]) (x : ι → ℂ)
    (hx : Function.Injective x)
    (hJ : J.map (Int.castRingHom ℂ) = ∏ i, (X - C (x i))) :
    1 ≤ ‖resultant (J.map (Int.castRingHom ℂ))
      (J.map (Int.castRingHom ℂ)).derivative‖ := by
  have hpos : 0 < ‖resultant (J.map (Int.castRingHom ℂ))
      (J.map (Int.castRingHom ℂ)).derivative‖ := by
    rw [norm_resultant_derivative_eq_root_product x hx hJ]
    apply Finset.prod_pos
    intro i hi
    apply Finset.prod_pos
    intro j hj
    split_ifs with he
    · exact zero_lt_one
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have he : resultant (J.map (Int.castRingHom ℂ))
      (J.map (Int.castRingHom ℂ)).derivative = ((resultant J J.derivative : ℤ) : ℂ) := by
    rw [derivative_map, resultant_map_injective _ hinj]
    rfl
  rw [he] at hpos ⊢
  have hz : resultant J J.derivative ≠ 0 := by
    intro hz
    simp only [hz, Int.cast_zero, norm_zero, lt_self_iff_false] at hpos
  simpa only [Nat.cast_one] using nat_le_norm_intCast_of_dvd (a := 1) (by simp) hz

/- Specialization to the roots of a polynomial and one repeated test point. -/

private lemma multiplicity_sum_le {d k : ℕ} (x : Fin d → ℂ)
    (hx : Function.Injective x) (z : ℂ) (hz : ∀ i, x i ≠ z)
    (e : Fin (d + k) ≃ Fin d ⊕ Fin k) :
    (∑ i, rootPrefixMultiplicity ((Sum.elim x (fun _ : Fin k ↦ z)) ∘ e) i) ≤ d + k ^ 2 := by
  let v := Sum.elim x (fun _ : Fin k ↦ z)
  let b : Fin d ⊕ Fin k → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ k)
  have hcount (t : Fin d ⊕ Fin k) :
      (Finset.univ.filter (fun j : Fin (d + k) ↦ v (e j) = v t)).card = b t := by
    calc
      _ = ∑ j : Fin (d + k), if v (e j) = v t then 1 else 0 := by simp
      _ = ∑ j : Fin d ⊕ Fin k, if v j = v t then 1 else 0 :=
        e.sum_comp (fun j ↦ if v j = v t then 1 else 0)
      _ = _ := by
        cases t <;> simp [v, b, Fintype.sum_sum_type, hx.eq_iff, hz, fun i ↦ (hz i).symm]
  calc
    _ ≤ ∑ i : Fin (d + k), b (e i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← hcount]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ = ∑ t : Fin d ⊕ Fin k, b t := e.sum_comp b
    _ = _ := by simp [b, Fintype.sum_sum_type, pow_two]

private lemma norm_eval_pow_le_norm_det {d k : ℕ} (q : ℤ[X]) (x : Fin d → ℂ)
    (hx : Function.Injective x) (hQ : q.map (Int.castRingHom ℂ) = ∏ i, (X - C (x i)))
    (z : ℂ) (hz : ∀ i, x i ≠ z) (e : Fin (d + k) ≃ Fin d ⊕ Fin k) :
    ‖(q.map (Int.castRingHom ℂ)).eval z‖ ^ k ≤
      ‖(confluentVandermonde ((Sum.elim x (fun _ : Fin k ↦ z)) ∘ e)).det‖ := by
  let Q := q.map (Int.castRingHom ℂ)
  have he : (∏ i, ‖z - x i‖) = ‖Q.eval z‖ := by
    dsimp [Q]
    simp only [hQ, eval_prod, eval_sub, eval_X, eval_C, norm_prod]
  have her : (∏ i, ‖x i - z‖) = ‖Q.eval z‖ := by
    simpa only [norm_sub_rev z] using he
  have hdisc := one_le_norm_derivative_resultant_of_integer_root_family q x hx hQ
  have hd := norm_resultant_derivative_eq_root_product x hx hQ
  rw [hd] at hdisc
  have hs := norm_det_confluentVandermonde_sq_equiv e (Sum.elim x (fun _ : Fin k ↦ z))
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, hz, fun i ↦ (hz i).symm,
    if_false, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one,
    Finset.prod_mul_distrib, Finset.prod_pow, he, her] at hs
  apply (sq_le_sq₀ (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).mp
  rw [hs]
  change (‖Q.eval z‖ ^ k) ^ 2 ≤ _
  rw [pow_two, mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hdisc

private lemma eval_power_bound {q : ℤ[X]} (hq : q.Monic) (hirr : Irreducible q)
    {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(q.map (Int.castRingHom ℂ)).eval z‖ ^ k ≤
      ((q.natDegree + k : ℕ) : ℝ) ^ (q.natDegree + k + (q.natDegree + k ^ 2)) *
        (q.map (Int.castRingHom ℂ)).mahlerMeasure ^ (q.natDegree + k) := by
  let Q := q.map (Int.castRingHom ℂ)
  change ‖Q.eval z‖ ^ k ≤ _ * Q.mahlerMeasure ^ _
  by_cases hzero : Q.eval z = 0
  · rw [hzero, norm_zero, zero_pow hk.ne']
    exact mul_nonneg (by positivity) (pow_nonneg Q.mahlerMeasure_nonneg _)
  obtain ⟨x, hx, _, hfactor⟩ := exists_integer_root_family hq
    ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq.isPrimitive).mp hirr)
  have hdisj (i) : x i ≠ z := by
    intro hi
    apply hzero
    dsimp [Q]
    rw [← hi, hfactor, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let e : Fin (q.natDegree + k) ≃ Fin q.natDegree ⊕ Fin k := finSumFinEquiv.symm
  let v := Sum.elim x (fun _ : Fin k ↦ z)
  have hprod : (∏ i, max 1 ‖(v ∘ e) i‖) = Q.mahlerMeasure := by
    calc
      _ = ∏ t, max 1 ‖v t‖ := e.prod_comp (fun t ↦ max 1 ‖v t‖)
      _ = _ := by
        simpa [v, Fintype.prod_sum_type, hz] using prod_max_norm_eq_mahler_of_factorization x hfactor
  have hupper := norm_det_confluentVandermonde_le_power (v ∘ e)
  rw [hprod] at hupper
  have hexponent := Nat.add_le_add_left (multiplicity_sum_le x hx z hdisj e) (q.natDegree + k)
  exact (norm_eval_pow_le_norm_det q x hx hfactor z hdisj e).trans
    (hupper.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q.natDegree + k by omega)) hexponent)
      (pow_nonneg Q.mahlerMeasure_nonneg _)))

private lemma coeff_le_of_eval_bound (Q : ℂ[X]) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ B) (j : ℕ) : ‖Q.coeff j‖ ≤ B := by
  by_cases hj : j ∈ Q.support
  · apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    calc
      _ ≤ ∑ i ∈ Q.support, ‖Q.coeff i‖ ^ 2 := Finset.single_le_sum (fun i _ ↦ sq_nonneg _) hj
      _ = _ := Q.sum_sq_norm_coeff_eq_circleAverage
      _ ≤ _ := Real.circleAverage_mono_on_of_le_circle
        ((Q.continuous.norm.pow 2).continuousOn.circleIntegrable') (fun z hz ↦
          pow_le_pow_left₀ (norm_nonneg _) (h z (by simpa [Metric.mem_sphere] using hz)) 2)
  · simpa [notMem_support_iff.mp hj] using hB

private lemma budget {U d : ℕ} (hU : 1 ≤ U) (hd : d ≤ U ^ 4) {M H : ℝ}
    (hM : 0 ≤ M) (hle : M ≤ ((100 * U : ℕ) : ℝ) ^ 8)
    (h : H ^ (U ^ 2) ≤ ((d + U ^ 2 : ℕ) : ℝ) ^ (d + U ^ 2 + (d + (U ^ 2) ^ 2)) *
      M ^ (d + U ^ 2)) : H ≤ ((100 * U : ℕ) : ℝ) ^ (32 * U ^ 2) := by
  let B : ℝ := ((100 * U : ℕ) : ℝ)
  have hB : 1 ≤ B := by dsimp [B]; exact_mod_cast (show 1 ≤ 100 * U by omega)
  have h24 : U ^ 2 ≤ U ^ 4 := Nat.pow_le_pow_right hU (by decide)
  have hn : ((d + U ^ 2 : ℕ) : ℝ) ≤ B ^ 4 := by
    dsimp [B]
    exact_mod_cast (show d + U ^ 2 ≤ (100 * U) ^ 4 by rw [mul_pow]; omega)
  have he : 4 * (d + U ^ 2 + (d + (U ^ 2) ^ 2)) + 8 * (d + U ^ 2) ≤
      (32 * U ^ 2) * U ^ 2 := by nlinarith only [hd, h24]
  apply le_of_pow_le_pow_left₀ (n := U ^ 2) (by positivity) (by positivity)
  change H ^ (U ^ 2) ≤ (B ^ (32 * U ^ 2)) ^ (U ^ 2)
  refine h.trans <| le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hn _)
    (pow_le_pow_left₀ hM hle _) (pow_nonneg hM _) (by positivity)) ?_
  change (B ^ 4) ^ _ * (B ^ 8) ^ _ ≤ _
  rw [← pow_mul B 4, ← pow_mul B 8, ← pow_add, ← pow_mul B (32 * U ^ 2)]
  exact pow_le_pow_right₀ hB he

theorem exists_bound : ∃ C : ℕ, ∀ (U : ℕ) (q : ℤ[X]), 1 ≤ U → q.Monic →
    Irreducible q → q.natDegree ≤ U ^ 4 →
    (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((100 * U : ℕ) : ℝ) ^ 8 →
    ∀ j : ℕ, (q.coeff j).natAbs ≤ (100 * U) ^ (C * U ^ 2) := by
  refine ⟨32, ?_⟩
  intro U q hU hq hirr hd hM j
  let Q := q.map (Int.castRingHom ℂ)
  have he (z : ℂ) (hz : ‖z‖ = 1) : ‖Q.eval z‖ ≤ ((100 * U : ℕ) : ℝ) ^ (32 * U ^ 2) :=
    budget hU hd Q.mahlerMeasure_nonneg hM
      (eval_power_bound hq hirr (k := U ^ 2) (by positivity) hz)
  have hc := coeff_le_of_eval_bound Q (by positivity) he j
  dsimp only [Q] at hc
  rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast, ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast] at hc
  exact_mod_cast hc

end Green93Height

/-
The definition monicPoly is from FormalConjectures/GreensOpenProblems/93.lean,
copyright 2026 The Formal Conjectures Authors, Apache-2.0.
H2 is the exact hypothesis from @treybeathard-jpg's merged reduction #31861.
-/

open Polynomial Filter Asymptotics
open scoped Topology

namespace Green93Proof

/-
Copyright 2026 The Formal Conjectures Authors (definition Green93.monicPoly).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Sparse divisibility argument from Bary-Soroker, Koukoulopoulos and Kozma,
"Irreducibility of random polynomials: general measures", Claim 7.4.
The root-power and contraction lemmas adapt @MrSeizy's Green93 proof,
https://github.com/lefttosolve2/open-math-agents/pull/6565 (Apache-2.0).
The proof reuses Steven Enamakel's sibling proof at 5c57b0f, which credits
Constantin Kogler's odlyzko-poonen-lean
at e79540e23d591907eed55268f1ada10340d1de69 (0BSD).
-/


namespace Green93Sparse

private lemma max_one_norm_pow (z : ℂ) (p : ℕ) :
    max 1 ‖z ^ p‖ = (max 1 ‖z‖) ^ p := by
  rw [norm_pow]
  by_cases h : ‖z‖ ≤ 1
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg z) h), one_pow]
  · have h' : 1 ≤ ‖z‖ := le_of_not_ge h
    rw [max_eq_right h', max_eq_right (one_le_pow₀ h')]

private lemma prod_max_one_norm_mono {s t : Multiset ℂ} (hst : s ≤ t) :
    (s.map (fun z ↦ max 1 ‖z‖)).prod ≤ (t.map (fun z ↦ max 1 ‖z‖)).prod := by
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  rw [Multiset.map_add, Multiset.prod_add]
  exact le_mul_of_one_le_right
    (Multiset.prod_map_nonneg (fun _ _ ↦ by positivity))
    (Multiset.one_le_prod_map (fun z _ ↦ le_max_left 1 ‖z‖))

private lemma roots_pow_le_of_dvd_expand {Q R : ℂ[X]} {p : ℕ}
    (hQ : Q ≠ 0) (hR : R ≠ 0) (hsimple : Q.roots.Nodup)
    (hsep : ∀ z ∈ Q.roots, ∀ w ∈ Q.roots, z ^ p = w ^ p → z = w)
    (hdvd : Q ∣ expand ℂ p R) :
    Q.roots.map (fun z ↦ z ^ p) ≤ R.roots := by
  apply (Multiset.le_iff_subset (Multiset.Nodup.map_on hsep hsimple)).mpr
  intro a ha
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
  apply (mem_roots hR).mpr
  have hzero := ((mem_roots hQ).mp hz).dvd hdvd
  simpa only [IsRoot.def, expand_eval] using hzero

private lemma mahlerMeasure_pow_le_of_dvd_expand {Q R : ℂ[X]} (p : ℕ)
    (hQ : Q.Monic) (hR : 1 ≤ ‖R.leadingCoeff‖) (hsimple : Q.roots.Nodup)
    (hsep : ∀ z ∈ Q.roots, ∀ w ∈ Q.roots, z ^ p = w ^ p → z = w)
    (hdvd : Q ∣ expand ℂ p R) :
    Q.mahlerMeasure ^ p ≤ R.mahlerMeasure := by
  have hR0 : R ≠ 0 := by intro h; norm_num [h] at hR
  have hle := roots_pow_le_of_dvd_expand hQ.ne_zero hR0 hsimple hsep hdvd
  calc
    Q.mahlerMeasure ^ p = (Q.roots.map (fun z ↦ max 1 ‖z ^ p‖)).prod := by
      rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hQ.leadingCoeff, norm_one, one_mul]
      simp_rw [max_one_norm_pow]
      exact Multiset.prod_map_pow.symm
    _ = ((Q.roots.map (fun z ↦ z ^ p)).map (fun z ↦ max 1 ‖z‖)).prod := by
      simp only [Multiset.map_map, Function.comp_def]
    _ ≤ (R.roots.map (fun z ↦ max 1 ‖z‖)).prod := prod_max_one_norm_mono hle
    _ ≤ R.mahlerMeasure :=
      prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hR

private lemma complex_roots_nodup_of_rational_irreducible {Q : ℤ[X]}
    (hQ : Irreducible (Q.map (Int.castRingHom ℚ))) :
    (Q.map (Int.castRingHom ℂ)).roots.Nodup := by
  have heq : (Q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      Q.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  rw [← heq]
  exact nodup_roots hQ.separable.map

private lemma one_le_norm_leadingCoeff_int_map {P : ℤ[X]} (hP : P ≠ 0) :
    1 ≤ ‖(P.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
  rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int, eq_intCast]
  norm_cast
  exact Int.one_le_abs (leadingCoeff_ne_zero.mpr hP)

private lemma expand_contract_of_coeff_eq_zero {R : Type*} [CommSemiring R]
    {p : ℕ} (hp : 0 < p) (P : R[X])
    (hs : ∀ k, ¬ p ∣ k → P.coeff k = 0) :
    expand R p (contract p P) = P := by
  ext k
  rw [coeff_expand hp, coeff_contract (ne_of_gt hp)]
  split_ifs with hk
  · rw [Nat.div_mul_cancel hk]
  · exact (hs k hk).symm

private lemma coeff_monicPoly {n : ℕ} (a : Fin n → ℕ) (k : ℕ) :
    (Green93.monicPoly a).coeff k =
      (X ^ n : ℤ[X]).coeff k + if h : k < n then (a ⟨k, h⟩ : ℤ) else 0 := by
  rw [Green93.monicPoly, coeff_add, finsetSum_coeff]
  congr 1
  split
  next hk =>
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp
    · intro i _ hi
      rw [coeff_C_mul_X_pow, if_neg (fun h => hi (Fin.ext h.symm))]
    · simp
  next hk =>
    exact Finset.sum_eq_zero (fun i _ => by
      rw [coeff_C_mul_X_pow, if_neg (fun (h : k = (i : ℕ)) => hk (h.symm ▸ i.isLt))])

private lemma coeff_monicPoly_sub {M n : ℕ} (a b : Fin n → Fin (M + 1)) (k : ℕ) :
    (Green93.monicPoly (fun i => (a i : ℕ)) -
      Green93.monicPoly (fun i => (b i : ℕ))).coeff k =
    if h : k < n then ((a ⟨k, h⟩ : ℕ) : ℤ) - ((b ⟨k, h⟩ : ℕ) : ℤ) else 0 := by
  rw [coeff_sub, coeff_monicPoly, coeff_monicPoly, add_sub_add_left_eq_sub]
  split <;> simp [*]

private lemma mahlerMeasure_le_of_coeff_norm_le {P : ℂ[X]} {n : ℕ}
    (hcoeff : ∀ k, ‖P.coeff k‖ ≤ 34) (hzero : ∀ k, n ≤ k → P.coeff k = 0) :
    P.mahlerMeasure ≤ (34 : ℝ) * ((n : ℝ) + 1) := by
  have hs : P.support ⊆ Finset.range n := by
    intro k hk
    exact Finset.mem_range.mpr
      (lt_of_not_ge (fun h => (mem_support_iff.mp hk) (hzero k h)))
  have hcard : P.support.card ≤ n := by
    simpa only [Finset.card_range] using Finset.card_le_card hs
  calc
    _ ≤ ∑ k ∈ P.support, ‖P.coeff k‖ := P.mahlerMeasure_le_sum_norm_coeff
    _ ≤ ∑ _k ∈ P.support, (34 : ℝ) := Finset.sum_le_sum fun k _ => hcoeff k
    _ = 34 * (P.support.card : ℝ) := by simp [mul_comm]
    _ ≤ 34 * ((n : ℝ) + 1) := by
      have hcardR : (P.support.card : ℝ) ≤ n := by exact_mod_cast hcard
      linarith

private lemma eq_of_sparse_divisibility {M n p : ℕ} {q : ℤ[X]}
    (hM : M ≤ 33) (hp0 : 0 < p) (hq : q.Monic) (hqi : Irreducible q)
    (hsep : ∀ z ∈ (q.map (Int.castRingHom ℂ)).roots,
      ∀ w ∈ (q.map (Int.castRingHom ℂ)).roots, z ^ p = w ^ p → z = w)
    (hlarge : (34 : ℝ) * ((n : ℝ) + 1) < (q.map (Int.castRingHom ℂ)).mahlerMeasure ^ p)
    (a b : Fin n → Fin (M + 1))
    (ha : q ∣ Green93.monicPoly (fun i => (a i : ℕ)))
    (hb : q ∣ Green93.monicPoly (fun i => (b i : ℕ)))
    (hfixed : ∀ i : Fin n, ¬ p ∣ i.val → a i = b i) : a = b := by
  by_contra hne
  let D := Green93.monicPoly (fun i => (a i : ℕ)) -
    Green93.monicPoly (fun i => (b i : ℕ))
  let R := contract p D
  have hcoeff (k : ℕ) :
      (R.map (Int.castRingHom ℂ)).coeff k = (D.coeff (k * p) : ℂ) := by
    rw [coeff_map, coeff_contract hp0.ne', eq_intCast]
  have hexpand : expand ℤ p R = D := by
    apply expand_contract_of_coeff_eq_zero hp0
    intro k hk
    dsimp only [D]
    rw [coeff_monicPoly_sub]
    split
    next hkn => rw [hfixed ⟨k, hkn⟩ hk, sub_self]
    next => rfl
  have hR : R ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hexpand
    apply hne
    funext i
    apply Fin.ext
    have hi := congrArg (fun P : ℤ[X] => P.coeff (i : ℕ)) hexpand.symm
    simp only [D, coeff_monicPoly_sub, dif_pos i.isLt, coeff_zero] at hi
    exact_mod_cast sub_eq_zero.mp hi
  have hdvd : q ∣ expand ℤ p R := by
    rw [hexpand]
    exact dvd_sub ha hb
  have hmap : q.map (Int.castRingHom ℂ) ∣ expand ℂ p (R.map (Int.castRingHom ℂ)) := by
    simpa only [map_expand] using Polynomial.map_dvd (Int.castRingHom ℂ) hdvd
  have hqiQ : Irreducible (q.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq.isPrimitive).mp hqi
  have hlow := mahlerMeasure_pow_le_of_dvd_expand p (hq.map _)
    (one_le_norm_leadingCoeff_int_map hR)
    (complex_roots_nodup_of_rational_irreducible hqiQ) hsep hmap
  have hupp : (R.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (34 : ℝ) * ((n : ℝ) + 1) := by
    apply mahlerMeasure_le_of_coeff_norm_le
    · intro k
      rw [hcoeff, Complex.norm_intCast]
      dsimp only [D]
      rw [coeff_monicPoly_sub]
      split
      next hk =>
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
        have hbound (v : Fin (M + 1)) : (v : ℕ) ≤ 33 :=
          (Nat.lt_succ_iff.mp v.isLt).trans hM
        have ha33 : ((a ⟨k * p, hk⟩ : ℕ) : ℝ) ≤ 33 := by exact_mod_cast hbound (a _)
        have hb33 : ((b ⟨k * p, hk⟩ : ℕ) : ℝ) ≤ 33 := by exact_mod_cast hbound (b _)
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (a ⟨k * p, hk⟩ : ℕ),
          Nat.cast_nonneg (α := ℝ) (b ⟨k * p, hk⟩ : ℕ)]
      next => norm_num
    · intro k hk
      rw [hcoeff]
      dsimp only [D]
      have hkp : n ≤ k * p := hk.trans (Nat.le_mul_of_pos_right k hp0)
      rw [coeff_monicPoly_sub, dif_neg (not_lt_of_ge hkp), Int.cast_zero]
  exact (not_lt_of_ge (hlow.trans hupp)) hlarge

/-- A factor whose powered roots stay distinct and have sufficiently large Mahler
measure determines the coefficient vector from its coordinates outside the multiples
of the power. -/
theorem card_le {M n u p : ℕ} {q : ℤ[X]} (hM : M ≤ 33) (hu : u ^ 8 ≤ n)
    (hp0 : 0 < p) (hpu : p ≤ u) (hq : q.Monic) (hqi : Irreducible q)
    (hsep : ∀ z ∈ (q.map (Int.castRingHom ℂ)).roots,
      ∀ w ∈ (q.map (Int.castRingHom ℂ)).roots, z ^ p = w ^ p → z = w)
    (hlarge : (34 : ℝ) * ((n : ℝ) + 1) < (q.map (Int.castRingHom ℂ)).mahlerMeasure ^ p) :
    {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun i => (a i : ℕ))}.ncard ≤
      (M + 1) ^ (n - u ^ 7) := by
  classical
  let S := {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun i => (a i : ℕ))}
  let Fixed := {i : Fin n // ¬ p ∣ i.val}
  have hr : Function.Injective (fun (a : S) (i : Fixed) => a.val i.val) := by
    intro a b he
    apply Subtype.ext
    exact eq_of_sparse_divisibility hM hp0 hq hqi hsep hlarge _ _ a.property b.property
      (fun i hi => congrFun he ⟨i, hi⟩)
  have hvary : u ^ 7 ≤ Fintype.card {i : Fin n // p ∣ i.val} := by
    let e : Fin (u ^ 7) → {i : Fin n // p ∣ i.val} := fun i =>
      ⟨⟨p * i.val, calc
        p * i.val < p * u ^ 7 := Nat.mul_lt_mul_of_pos_left i.isLt hp0
        _ ≤ u * u ^ 7 := Nat.mul_le_mul_right _ hpu
        _ = u ^ 8 := (pow_succ' u 7).symm
        _ ≤ n := hu⟩, dvd_mul_right _ _⟩
    have he : Function.Injective e := by
      intro i j hij
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_left hp0 (congrArg (fun x => x.val.val) hij)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e he
  change S.ncard ≤ _
  rw [← Set.fintypeCard_eq_ncard]
  calc
    _ ≤ Fintype.card (Fixed → Fin (M + 1)) := Fintype.card_le_of_injective _ hr
    _ = (M + 1) ^ (n - Fintype.card {i : Fin n // p ∣ i.val}) := by
      dsimp only [Fixed]
      rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin]
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos M) (Nat.sub_le_sub_left hvary _)

end Green93Sparse

noncomputable abbrev measure (q : ℤ[X]) := (q.map (Int.castRingHom ℂ)).mahlerMeasure

private theorem measure_monic {q : ℤ[X]} (hq : q.Monic) :
    measure q = ((q.map (Int.castRingHom ℂ)).roots.map fun z : ℂ => max (1 : ℝ) ‖z‖).prod := by
  unfold measure
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hq.map _).leadingCoeff,
    norm_one, one_mul]

private theorem monicPoly_coeff {n : ℕ} (a : Fin n → ℕ) (k : ℕ) :
    (Green93.monicPoly a).coeff k =
      if k = n then 1 else if h : k < n then (a ⟨k, h⟩ : ℤ) else 0 := by
  unfold Green93.monicPoly
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  by_cases h : k < n
  · rw [if_neg h.ne, if_neg h.ne, dif_pos h, zero_add]
    rw [Finset.sum_eq_single (⟨k, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [coeff_C_mul_X_pow, if_neg]
      intro e
      exact hj (Fin.ext e.symm)
    · simp
  · have hz : (∑ j : Fin n, (C (a j : ℤ) * X ^ (j : ℕ)).coeff k) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [coeff_C_mul_X_pow, if_neg]
      exact fun e => h (e ▸ j.isLt)
    rw [hz, add_zero, dif_neg h]

private theorem monicPoly_monic {n : ℕ} (a : Fin n → ℕ) :
    (Green93.monicPoly a).Monic := by
  have hdeg : (Green93.monicPoly a).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp [monicPoly_coeff, (ne_of_gt hk), (not_lt_of_ge hk.le)]
    · simp [monicPoly_coeff]
  rw [Monic, leadingCoeff, hdeg, monicPoly_coeff, if_pos rfl]

private theorem measure_le_of_dvd {M n : ℕ} {q : ℤ[X]} (hM : M ≤ 33)
    (a : Fin n → Fin (M + 1)) (hq : q.Monic)
    (hdvd : q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))) :
    measure q ≤ 34 * ((n : ℝ) + 1) := by
  let P := Green93.monicPoly (fun j ↦ (a j : ℕ))
  have hP : P.Monic := monicPoly_monic _
  obtain ⟨Q, hPQ : P = q * Q⟩ := hdvd
  have hQ : Q.Monic := hq.of_mul_monic_left (hPQ ▸ hP)
  have hQ₁ : 1 ≤ measure Q := by
    rw [measure_monic hQ]
    exact Polynomial.one_le_prod_max_one_norm_roots _
  have hle : measure q ≤ measure P := by
    unfold measure
    rw [hPQ, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]
    exact le_mul_of_one_le_right (Polynomial.mahlerMeasure_nonneg _) hQ₁
  apply hle.trans
  apply (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans
  let p := P.map (Int.castRingHom ℂ)
  change (∑ k ∈ p.support, ‖p.coeff k‖) ≤ _
  have hcoeff (k : ℕ) : ‖p.coeff k‖ ≤ 34 := by
    simp only [p, coeff_map, P, monicPoly_coeff]
    split_ifs with e h
    · norm_num
    · have hk : (a ⟨k, h⟩ : ℕ) ≤ 33 := (Nat.le_of_lt_succ (a ⟨k, h⟩).isLt).trans hM
      simpa using (show ((a ⟨k, h⟩ : ℕ) : ℝ) ≤ 34 by exact_mod_cast hk.trans (by decide))
    · simp
  have hcard : p.support.card ≤ n + 1 := by
    rw [← Finset.card_range (n + 1)]
    apply Finset.card_le_card
    intro k hk
    rw [Finset.mem_range]
    by_contra! h
    have hz : p.coeff k = 0 := by
      simp [p, P, monicPoly_coeff, (show k ≠ n by omega), (show ¬ k < n by omega)]
    exact (mem_support_iff.mp hk) hz
  calc
    _ ≤ ∑ _k ∈ p.support, (34 : ℝ) := Finset.sum_le_sum fun k _ ↦ hcoeff k
    _ = (p.support.card : ℝ) * 34 := by simp
    _ ≤ 34 * ((n : ℝ) + 1) := by
      rw [mul_comm 34]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)

private def factorGrid (D H : ℕ) : Set ℤ[X] :=
  {q | q.natDegree ≤ D ∧ ∀ j : ℕ, (q.coeff j).natAbs ≤ H}

private theorem factorGrid_card (D H : ℕ) :
    (factorGrid D H).Finite ∧ (factorGrid D H).ncard ≤ (2 * H + 1) ^ (D + 1) := by
  classical
  let enc (q : factorGrid D H) : Fin (D + 1) → (Finset.Icc (-(H : ℤ)) (H : ℤ)) :=
    fun j ↦ ⟨q.val.coeff j, by
      have hj := q.property.2 j
      exact Finset.mem_Icc.mpr (by omega)⟩
  have henc : Function.Injective enc := by
    intro q p h
    apply Subtype.ext
    ext j
    by_cases hj : j < D + 1
    · exact congrArg Subtype.val (congrFun h ⟨j, hj⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (q.property.1.trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt (p.property.1.trans_lt (by omega))]
  have hfinite : Finite (factorGrid D H) := Finite.of_injective _ henc
  let : Fintype (factorGrid D H) := Fintype.ofFinite _
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective _ henc).trans_eq ?_
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Int.card_Icc]
  congr 1
  omega

/-- The logarithm grows more slowly than the natural parameter. -/
private theorem logLinear (A t : ℝ) (hA : 0 < A) (ht : 0 < t) :
    ∀ᶠ u : ℕ in atTop, Real.log (A * (u : ℝ)) ≤ t * u := by
  have h := Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_const_mul_atTop_of_pos hA |>.mpr tendsto_natCast_atTop_atTop)
  have hbound := h.bound (show 0 < t / A by positivity)
  filter_upwards [hbound] with u hu
  calc
    _ ≤ ‖Real.log (A * (u : ℝ))‖ := le_abs_self _
    _ ≤ (t / A) * ‖A * (u : ℝ)‖ := hu
    _ = t * u := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp

private theorem grid_bound_eventually (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u : ℕ in atTop,
      (((2 * (100 * (u + 1)) ^ (C * (u + 1) ^ 2) + 1) ^ ((u + 1) ^ 4 + 1) : ℕ) : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ (u ^ 7) := by
  let A : ℝ := 128 * ((C : ℝ) + 1)
  have hA : 0 < A := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb := logLinear 200 (Real.log 2 / (2 * A)) (by norm_num) (by positivity)
  have hexp : Tendsto (fun u : ℕ ↦ Real.exp (-(Real.log 2 / 2 * (u : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < Real.log 2 / 2)).mpr
        tendsto_natCast_atTop_atTop)
  have hsmall := (tendsto_order.mp hexp).2 _ (show 0 < ε / 2 by linarith)
  filter_upwards [hb, hsmall, eventually_ge_atTop 1] with u hu hsmallu hu1
  let U : ℕ := u + 1
  let B : ℝ := (100 * U : ℕ)
  let T : ℕ := C * U ^ 2
  let D : ℕ := U ^ 4 + 1
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hU : (1 : ℝ) ≤ U := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le u)
  have hU2 : (U : ℝ) ≤ 2 * u := by dsimp [U]; push_cast; linarith
  have hB : 3 ≤ B := by dsimp [B, U]; push_cast; linarith
  have hBpos : 0 < B := by linarith
  have hstab : 2 * B ^ T + 1 ≤ B ^ (T + 1) := by
    rw [pow_succ]
    have hpow : (1 : ℝ) ≤ B ^ T := one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ B - 3 by linarith) (pow_nonneg hBpos.le T)]
  have hT : ((T + 1 : ℕ) : ℝ) ≤ ((C : ℝ) + 1) * (U : ℝ) ^ 2 := by
    dsimp [T]
    push_cast
    nlinarith
  have hD : (D : ℝ) ≤ 2 * (U : ℝ) ^ 4 := by
    dsimp [D]
    push_cast
    have hpow : (1 : ℝ) ≤ (U : ℝ) ^ 4 := one_le_pow₀ hU
    linarith
  have htD : ((T + 1 : ℕ) : ℝ) * D ≤ A * (u : ℝ) ^ 6 := by
    calc
      _ ≤ (((C : ℝ) + 1) * (U : ℝ) ^ 2) * (2 * (U : ℝ) ^ 4) :=
        mul_le_mul hT hD (by positivity) (by positivity)
      _ = (2 * ((C : ℝ) + 1)) * (U : ℝ) ^ 6 := by ring
      _ ≤ (2 * ((C : ℝ) + 1)) * (2 * (u : ℝ)) ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU2 6) (by positivity)
      _ = A * (u : ℝ) ^ 6 := by dsimp [A]; ring
  have hlB : Real.log B ≤ (Real.log 2 / (2 * A)) * u := by
    apply le_trans _ hu
    apply Real.log_le_log hBpos
    dsimp [B]
    push_cast
    linarith
  have hExpo : ((T + 1 : ℕ) : ℝ) * D * Real.log B ≤ (Real.log 2 / 2) * (u : ℝ) ^ 7 := by
    calc
      _ ≤ (A * (u : ℝ) ^ 6) * ((Real.log 2 / (2 * A)) * u) :=
        mul_le_mul htD hlB (Real.log_nonneg (by linarith)) (by positivity)
      _ = (Real.log 2 / 2) * (u : ℝ) ^ 7 := by field_simp
  let E : ℝ := Real.log 2 / 2 * (u : ℝ) ^ 7
  have hexpNeg : Real.exp (-E) ≤ ε / 2 := by
    have hau : (u : ℝ) ≤ (u : ℝ) ^ 7 := by
      simpa using (pow_le_pow_right₀ huR (show 1 ≤ 7 by decide))
    refine le_trans (Real.exp_le_exp.mpr ?_) hsmallu.le
    dsimp [E]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hau (by positivity))
  push_cast
  have hfinal : (2 * B ^ T + 1) ^ D ≤ (ε / 2) * (2 : ℝ) ^ (u ^ 7) := by
    calc
      _ ≤ (B ^ (T + 1)) ^ D := pow_le_pow_left₀ (by positivity) hstab _
      _ = Real.exp (((T + 1 : ℕ) : ℝ) * D * Real.log B) := by
        rw [← pow_mul, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log hBpos]
      _ ≤ Real.exp E := Real.exp_le_exp.mpr hExpo
      _ = Real.exp (-E) * (2 : ℝ) ^ (u ^ 7) := by
        have hpow2 : (2 : ℝ) ^ (u ^ 7) = Real.exp (2 * E) := by
          rw [show 2 * E = (↑(u ^ 7) : ℝ) * Real.log 2 by dsimp [E]; push_cast; ring,
            Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [hpow2, ← Real.exp_add, show -E + 2 * E = E by ring]
      _ ≤ (ε / 2) * (2 : ℝ) ^ (u ^ 7) :=
        mul_le_mul_of_nonneg_right hexpNeg (by positivity)
  simpa only [B, D, T, U, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hfinal

/-- Eighth-root bounds from the accepted reduction #31861. -/
private lemma eighth_root_bounds (n : ℕ) :
    let u := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
    u ^ 8 ≤ n ∧ n < (u + 1) ^ 8 := by
  let a := Nat.sqrt n
  let b := Nat.sqrt a
  let u := Nat.sqrt b
  have hu1 : u * u ≤ b := Nat.sqrt_le b
  have hu2 : b < (u + 1) * (u + 1) := Nat.lt_succ_sqrt b
  have hb1 : b * b ≤ a := Nat.sqrt_le a
  have hb2 : a < (b + 1) * (b + 1) := Nat.lt_succ_sqrt a
  have ha1 : a * a ≤ n := Nat.sqrt_le n
  have ha2 : n < (a + 1) * (a + 1) := Nat.lt_succ_sqrt n
  have h1 : u ^ 4 ≤ a := by
    calc u ^ 4 = (u * u) * (u * u) := by ring
      _ ≤ b * b := Nat.mul_le_mul hu1 hu1
      _ ≤ a := hb1
  have h2 : a < (u + 1) ^ 4 := by
    have hb_le : b + 1 ≤ (u + 1) * (u + 1) := hu2
    calc a < (b + 1) * (b + 1) := hb2
      _ ≤ ((u + 1) * (u + 1)) * ((u + 1) * (u + 1)) := Nat.mul_le_mul hb_le hb_le
      _ = (u + 1) ^ 4 := by ring
  refine ⟨?_, ?_⟩
  · calc u ^ 8 = u ^ 4 * u ^ 4 := by ring
      _ ≤ a * a := Nat.mul_le_mul h1 h1
      _ ≤ n := ha1
  · have ha_le : a + 1 ≤ (u + 1) ^ 4 := h2
    calc n < (a + 1) * (a + 1) := ha2
      _ ≤ (u + 1) ^ 4 * (u + 1) ^ 4 := Nat.mul_le_mul ha_le ha_le
      _ = (u + 1) ^ 8 := by ring

private theorem measure_bound_at_scale {u n : ℕ} (hn : n < (u + 1) ^ 8) :
    34 * ((n : ℝ) + 1) ≤ ((100 * (u + 1) : ℕ) : ℝ) ^ 8 := by
  have hn' : (n : ℝ) + 1 ≤ (↑(u + 1 : ℕ) : ℝ) ^ 8 := by exact_mod_cast Nat.succ_le_of_lt hn
  rw [Nat.cast_mul, mul_pow]
  exact mul_le_mul (by norm_num) hn' (by positivity) (by positivity)

/-- Combining the coefficient count and the count for a fixed factor. -/
private theorem exact_from_counts
    (hHeight : ∃ C : ℕ, ∀ (U : ℕ) (q : ℤ[X]), 1 ≤ U → q.Monic → Irreducible q →
      q.natDegree ≤ U ^ 4 → measure q ≤ ((100 * U : ℕ) : ℝ) ^ 8 →
      ∀ j, (q.coeff j).natAbs ≤ (100 * U) ^ (C * U ^ 2))
    (hSparse : ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u → ∀ n : ℕ, u ^ 8 ≤ n → n < (u + 1) ^ 8 →
      ∀ M : ℕ, M ≤ 33 → ∀ q : ℤ[X], q.Monic → Irreducible q → q.natDegree ≤ (u + 1) ^ 4 →
      q.coeff 0 ≠ 0 → (101 : ℝ) / 100 < measure q →
      {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}.ncard ≤
        (M + 1) ^ (n - u ^ 7)) : OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1.H2 := by
  classical
  intro M hM1 hM33 ε hε
  obtain ⟨C, hC⟩ := hHeight
  obtain ⟨uₛ, hsparse⟩ := hSparse
  obtain ⟨uₑ, he⟩ := eventually_atTop.mp (grid_bound_eventually C ε hε)
  let u₀ := max 1 (max uₛ uₑ)
  refine ⟨u₀ ^ 8, fun n hn ↦ ?_⟩
  let u := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
  obtain ⟨hu8, hn8⟩ : u ^ 8 ≤ n ∧ n < (u + 1) ^ 8 := eighth_root_bounds n
  have hu₀ : u₀ ≤ u := by
    by_contra! hf
    exact (not_le_of_gt hn8) ((Nat.pow_le_pow_left (Nat.succ_le_of_lt hf) 8).trans hn)
  have hu : 1 ≤ u := (le_max_left _ _).trans hu₀
  have hun7 : u ^ 7 ≤ n := (pow_le_pow_right₀ hu (by decide : 7 ≤ 8)).trans hu8
  have hn1 : 1 ≤ n := (one_le_pow₀ (n := 8) hu).trans hu8
  have huₛ : uₛ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu₀)
  have huₑ : uₑ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu₀)
  let D := (u + 1) ^ 4
  let B := (100 * (u + 1)) ^ (C * (u + 1) ^ 2)
  let factors : Set ℤ[X] := {q ∈ factorGrid D B |
    q.Monic ∧ Irreducible q ∧ q.coeff 0 ≠ 0 ∧ (101 : ℝ) / 100 < measure q}
  have hfsub : factors ⊆ factorGrid D B := fun _ h ↦ h.1
  obtain ⟨hgf, hgc⟩ := factorGrid_card D B
  have hf : factors.Finite := hgf.subset hfsub
  let divides (q : ℤ[X]) : Set (Fin n → Fin (M + 1)) :=
    {a | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}
  have hdiv (q : ℤ[X]) (hq : q ∈ hf.toFinset) :
      (divides q).ncard ≤ (M + 1) ^ (n - u ^ 7) := by
    have hqf : q ∈ factors := hf.mem_toFinset.mp hq
    exact hsparse u huₛ n hu8 hn8 M hM33 q hqf.2.1 hqf.2.2.1 hqf.1.1 hqf.2.2.2.1 hqf.2.2.2.2
  have hcount : (⋃ q ∈ hf.toFinset, divides q).ncard ≤
      (2 * B + 1) ^ (D + 1) * (M + 1) ^ (n - u ^ 7) := by
    calc
      _ ≤ ∑ q ∈ hf.toFinset, (divides q).ncard := Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ _q ∈ hf.toFinset, (M + 1) ^ (n - u ^ 7) :=
        Finset.sum_le_sum fun q hq ↦ hdiv q hq
      _ = factors.ncard * (M + 1) ^ (n - u ^ 7) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Set.ncard_eq_toFinset_card factors hf]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Set.ncard_le_ncard hfsub hgf).trans hgc)
  refine le_trans (b := ((⋃ q ∈ hf.toFinset, divides q).ncard : ℝ)) ?_ ?_
  · norm_cast
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro a
    rintro ⟨ha, q, hmq, hiq, -, hd, -, hlarge, hdv⟩
    have hdeg : q.natDegree ≤ D := by
      apply le_of_lt
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      calc
        q.natDegree ^ 2 ≤ n := hd
        _ < (u + 1) ^ 8 := hn8
        _ = D ^ 2 := by dsimp [D]; rw [← pow_mul]
    have hq0 : q.coeff 0 ≠ 0 := by
      obtain ⟨Q, hQ⟩ := hdv
      rw [hQ, mul_coeff_zero] at ha
      exact left_ne_zero_of_mul ha
    have hmq' : measure q ≤ ((100 * (u + 1) : ℕ) : ℝ) ^ 8 :=
      (measure_le_of_dvd hM33 a hmq hdv).trans (measure_bound_at_scale hn8)
    have hlarge' : (101 : ℝ) / 100 < measure q := by rwa [measure_monic hmq]
    have hq : q ∈ factors :=
      ⟨⟨hdeg, hC (u + 1) q (by omega) hmq hiq hdeg hmq'⟩, hmq, hiq, hq0, hlarge'⟩
    exact Set.mem_iUnion₂.mpr ⟨q, hf.mem_toFinset.mpr hq, hdv⟩
  have hbase : (2 : ℝ) ≤ (↑(M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hM1
  let m : ℝ := (M + 1 : ℕ)
  have hcondition_nat : (M + 1) ^ n ≤ 2 * (M * (M + 1) ^ (n - 1)) := by
    calc
      _ = (M + 1) * (M + 1) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn1]
      _ ≤ (2 * M) * (M + 1) ^ (n - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := Nat.mul_assoc _ _ _
  have hcondition : m ^ n ≤ 2 * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    dsimp [m]
    exact_mod_cast hcondition_nat
  have hpow : (2 : ℝ) ^ (u ^ 7) * m ^ (n - u ^ 7) ≤ m ^ n := by
    calc
      _ ≤ m ^ (u ^ 7) * m ^ (n - u ^ 7) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hbase _) (by positivity)
      _ = m ^ n := by rw [← pow_add, Nat.add_sub_of_le hun7]
  calc
    _ ≤ (↑((2 * B + 1) ^ (D + 1)) : ℝ) * m ^ (n - u ^ 7) := by
      dsimp [m]
      exact_mod_cast hcount
    _ ≤ ((ε / 2) * (2 : ℝ) ^ (u ^ 7)) * m ^ (n - u ^ 7) :=
      mul_le_mul_of_nonneg_right (he u huₑ) (by positivity)
    _ ≤ (ε / 2) * m ^ n := by rw [mul_assoc]; gcongr
    _ ≤ (ε / 2) * (2 * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcondition (by positivity)
    _ = _ := by ring

/-- A fixed positive Mahler gap permits a separating prime below the eighth-root scale. -/
private theorem sparse_at_scale :
    ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u → ∀ n : ℕ, u ^ 8 ≤ n → n < (u + 1) ^ 8 →
      ∀ M : ℕ, M ≤ 33 → ∀ q : ℤ[X], q.Monic → Irreducible q → q.natDegree ≤ (u + 1) ^ 4 →
      q.coeff 0 ≠ 0 → (101 : ℝ) / 100 < measure q →
      {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}.ncard ≤
        (M + 1) ^ (n - u ^ 7) := by
  obtain ⟨C, hC, hsep⟩ := OdlyzkoPoonen.exists_uniform_logarithmic_root_power_prime
  let L := Real.log ((101 : ℝ) / 100)
  have hL : 0 < L := Real.log_pos (by norm_num)
  let K := 4 * C + 8 / L
  have hK : 0 < K := by positivity
  have hKC : 4 * C ≤ K := le_add_of_nonneg_right (by positivity)
  have hKL : 8 ≤ K * L := by
    dsimp [K]
    rw [add_mul, div_mul_cancel₀ _ hL.ne']
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (logLinear 200 (1 / (32 * K))
    (by norm_num) (by positivity))
  let u₀ := max 1 (max N ⌈32 * K⌉₊)
  refine ⟨u₀, fun u hu n hun hn M hM q hq hqi hdeg hq0 hm ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have huN : N ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hKu : 32 * K ≤ (u : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right N ⌈32 * K⌉₊).trans ((le_max_right 1 _).trans hu))
  let l := Real.log (200 * (u : ℝ))
  let s := K * (1 + l)
  have hl : 0 ≤ l := Real.log_nonneg (by linarith)
  have hsmall : 16 * s ≤ (u : ℝ) := by
    have hle : (32 * K) * l ≤ u := by
      calc
        _ ≤ (32 * K) * (1 / (32 * K) * u) :=
          mul_le_mul_of_nonneg_left (hN u huN) (by positivity)
        _ = _ := by field_simp
    dsimp [s]
    linarith
  have hU : (↑(u + 1 : ℕ) : ℝ) ≤ 2 * u := by push_cast; linarith
  have hqiQ := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq.isPrimitive).mp hqi
  have hd : 0 < q.natDegree := by
    have h := hqiQ.natDegree_pos
    rwa [natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int] at h
  have hlogd : Real.log (q.natDegree : ℝ) ≤ 4 * l := by
    calc
      _ ≤ Real.log ((200 * (u : ℝ)) ^ 4) := by
        apply Real.log_le_log (by exact_mod_cast hd)
        refine (show (q.natDegree : ℝ) ≤ (↑(u + 1 : ℕ) : ℝ) ^ 4 by exact_mod_cast hdeg).trans ?_
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by dsimp [l]; rw [Real.log_pow]; norm_num
  have hs : C * (1 + Real.log (q.natDegree : ℝ)) ≤ s := by
    calc
      _ ≤ C * (1 + 4 * l) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ ≤ (4 * C) * (1 + l) := by linarith
      _ ≤ s := mul_le_mul_of_nonneg_right hKC (by positivity)
  obtain ⟨p, hp, hsp, hps, hroot⟩ := hsep q hq hqiQ hq0 s hs
  have hp_le : p ≤ u := by exact_mod_cast hps.trans hsmall
  have hlogn : Real.log (34 * ((n : ℝ) + 1)) ≤ 8 * l := by
    calc
      _ ≤ Real.log ((200 * (u : ℝ)) ^ 8) := by
        apply Real.log_le_log (by positivity)
        refine (measure_bound_at_scale hn).trans ?_
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        push_cast at hU
        linarith
      _ = _ := by dsimp [l]; rw [Real.log_pow]; norm_num
  have hlarge : 34 * ((n : ℝ) + 1) < measure q ^ p := by
    have hlarge_log : Real.log (34 * ((n : ℝ) + 1)) < Real.log (measure q ^ p) := by
      calc
        _ ≤ 8 * l := hlogn
        _ ≤ 8 * (1 + l) := by linarith
        _ ≤ (K * L) * (1 + l) := mul_le_mul_of_nonneg_right hKL (by positivity)
        _ = s * L := by dsimp [s]; ring
        _ < (p : ℝ) * L := mul_lt_mul_of_pos_right hsp hL
        _ ≤ (p : ℝ) * Real.log (measure q) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hm.le) (by positivity)
        _ = _ := by rw [Real.log_pow]
    by_contra! h
    have hmpos : 0 < measure q := (by norm_num : (0 : ℝ) < 101 / 100).trans hm
    exact (not_le_of_gt hlarge_log) (Real.log_le_log (pow_pos hmpos _) h)
  exact Green93Sparse.card_le hM hun hp.pos hp_le hq hqi hroot hlarge

/-- The exact high-Mahler-measure leaf of the small-divisor bound. -/
theorem proof : OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1.H2 :=
  exact_from_counts Green93Height.exists_bound sparse_at_scale

end Green93Proof

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1.H2 :=
  Green93Proof.proof
