import OMAStatements.S_mo_145533
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

namespace MO145533Proof

/-! ### Section 1: Derivation and Residue on Formal Laurent Series -/

section LaurentDeriv

variable {K : Type*} [Field K]

lemma laurent_exists_lower_bound (f : LaurentSeries K) :
    ∃ N : ℤ, ∀ k < N, f.coeff k = 0 := by
  by_cases h : f.support.Nonempty
  · refine ⟨f.isPWO_support.isWF.min h, fun k hk => ?_⟩
    by_contra hne
    have hle := f.isPWO_support.isWF.min_le h hne
    omega
  · refine ⟨0, fun k _ => ?_⟩
    by_contra hne
    exact h ⟨k, hne⟩

/-- Clean Finset.Icc formula for multiplication coefficient of LaurentSeries. -/
lemma laurent_coeff_mul_Icc (f g : LaurentSeries K) (n : ℤ)
    {N₁ N₂ : ℤ} (h₁ : ∀ k < N₁, f.coeff k = 0) (h₂ : ∀ k < N₂, g.coeff k = 0) :
    (f * g).coeff n = ∑ i ∈ Finset.Icc N₁ (n - N₂), f.coeff i * g.coeff (n - i) := by
  rw [HahnSeries.coeff_mul]
  set S := Finset.antidiagonal f.isPWO_support g.isPWO_support n
  have hmap : ∑ x ∈ S, f.coeff x.1 * g.coeff x.2 =
      ∑ i ∈ S.image Prod.fst, f.coeff i * g.coeff (n - i) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hsum : x.1 + x.2 = n := (Finset.mem_antidiagonal.mp hx).2.2
      have hx2 : x.2 = n - x.1 := by omega
      rw [hx2]
    · intro x hx y hy hxy
      have hxsum : x.1 + x.2 = n := (Finset.mem_antidiagonal.mp hx).2.2
      have hysum : y.1 + y.2 = n := (Finset.mem_antidiagonal.mp hy).2.2
      ext
      · exact hxy
      · omega
  rw [hmap]
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨⟨a, b⟩, hab, rfl⟩
    have hab' := Finset.mem_antidiagonal.mp hab
    simp only [Finset.mem_Icc]
    have ha : N₁ ≤ a := by by_contra hlt; exact hab'.1 (h₁ a (by omega))
    have hb : N₂ ≤ b := by by_contra hlt; exact hab'.2.1 (h₂ b (by omega))
    omega
  · intro i _ hni
    by_cases hfi : f.coeff i = 0
    · simp [hfi]
    · by_cases hgi : g.coeff (n - i) = 0
      · simp [hgi]
      · exfalso
        apply hni
        refine Finset.mem_image.mpr ⟨(i, n - i), ?_, rfl⟩
        rw [Finset.mem_antidiagonal]
        exact ⟨hfi, hgi, by omega⟩

/-- Formal termwise derivative on LaurentSeries K. -/
noncomputable def laurentDeriv (f : LaurentSeries K) : LaurentSeries K where
  coeff n := ((n + 1 : ℤ) : K) * f.coeff (n + 1)
  isPWO_support' := by
    have hsub : Function.support (fun n : ℤ => ((n + 1 : ℤ) : K) * f.coeff (n + 1)) ⊆
        (fun m : ℤ => m - 1) '' f.support := by
      intro n hn
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hn
      refine ⟨n + 1, hn.2, ?_⟩
      dsimp only
      omega
    exact (f.isPWO_support.image_of_monotone (fun _ _ h => by omega)).mono hsub

@[simp]
lemma laurentDeriv_coeff (f : LaurentSeries K) (n : ℤ) :
    (laurentDeriv f).coeff n = ((n + 1 : ℤ) : K) * f.coeff (n + 1) := rfl

lemma laurentDeriv_add (f g : LaurentSeries K) :
    laurentDeriv (f + g) = laurentDeriv f + laurentDeriv g := by
  ext n; simp [mul_add]

lemma laurentDeriv_neg (f : LaurentSeries K) :
    laurentDeriv (-f) = -laurentDeriv f := by
  ext n; simp

lemma laurentDeriv_sub (f g : LaurentSeries K) :
    laurentDeriv (f - g) = laurentDeriv f - laurentDeriv g := by
  ext n; simp [mul_sub]

lemma laurentDeriv_C (c : K) : laurentDeriv (HahnSeries.C c : LaurentSeries K) = 0 := by
  ext n
  simp only [laurentDeriv_coeff, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_zero]
  by_cases h : n + 1 = 0
  · rw [h]; simp
  · rw [if_neg h, mul_zero]

lemma laurent_C_mul_coeff (c : K) (f : LaurentSeries K) (n : ℤ) :
    (HahnSeries.C c * f).coeff n = c * f.coeff n := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]

lemma laurentDeriv_one : laurentDeriv (1 : LaurentSeries K) = 0 := by
  simpa using laurentDeriv_C (1 : K)

lemma laurentDeriv_smul (c : K) (f : LaurentSeries K) :
    laurentDeriv (HahnSeries.C c * f) = HahnSeries.C c * laurentDeriv f := by
  ext n
  simp only [laurentDeriv_coeff, laurent_C_mul_coeff]
  ring

lemma laurentDeriv_mul (f g : LaurentSeries K) :
    laurentDeriv (f * g) = laurentDeriv f * g + f * laurentDeriv g := by
  obtain ⟨N₁, h₁⟩ := laurent_exists_lower_bound f
  obtain ⟨N₂, h₂⟩ := laurent_exists_lower_bound g
  have h₁' : ∀ k < N₁ - 1, (laurentDeriv f).coeff k = 0 := by
    intro k hk; simp [h₁ (k + 1) (by omega)]
  have h₂' : ∀ k < N₂ - 1, (laurentDeriv g).coeff k = 0 := by
    intro k hk; simp [h₂ (k + 1) (by omega)]
  ext n
  rw [laurentDeriv_coeff, HahnSeries.coeff_add]
  rw [laurent_coeff_mul_Icc f g (n + 1) h₁ h₂]
  rw [laurent_coeff_mul_Icc (laurentDeriv f) g n h₁' h₂]
  rw [laurent_coeff_mul_Icc f (laurentDeriv g) n h₁ h₂']
  rw [Finset.mul_sum]
  have hsplit : (∑ i ∈ Finset.Icc N₁ (n + 1 - N₂),
      ((n + 1 : ℤ) : K) * (f.coeff i * g.coeff (n + 1 - i))) =
      (∑ i ∈ Finset.Icc N₁ (n + 1 - N₂),
        ((i : ℤ) : K) * f.coeff i * g.coeff (n + 1 - i)) +
      (∑ i ∈ Finset.Icc N₁ (n + 1 - N₂),
        f.coeff i * (((n + 1 - i : ℤ) : K) * g.coeff (n + 1 - i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : ((n + 1 : ℤ) : K) = (i : K) + ((n + 1 - i : ℤ) : K) := by
      push_cast; ring
    rw [hcast]; ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_nbij' (fun i => i - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro i _; omega
    · intro j _; omega
    · intro i _
      simp only [laurentDeriv_coeff, sub_add_cancel]
      have : n - (i - 1) = n + 1 - i := by omega
      rw [this]
  · refine Finset.sum_congr (by ext i; simp only [Finset.mem_Icc]; omega) fun i _ => ?_
    simp only [laurentDeriv_coeff]
    have : n - i + 1 = n + 1 - i := by omega
    rw [this]

lemma laurentDeriv_div {f g : LaurentSeries K} (hg : g ≠ 0) :
    laurentDeriv (f / g) = (laurentDeriv f * g - f * laurentDeriv g) / g ^ 2 := by
  have h := laurentDeriv_mul (f / g) g
  rw [div_mul_cancel₀ f hg] at h
  have h1 : laurentDeriv (f / g) * g = laurentDeriv f - f / g * laurentDeriv g :=
    eq_sub_of_add_eq h.symm
  have h2 : laurentDeriv (f / g) * g ^ 2 = laurentDeriv f * g - f * laurentDeriv g := by
    calc laurentDeriv (f / g) * g ^ 2
        = (laurentDeriv (f / g) * g) * g := by ring
      _ = (laurentDeriv f - f / g * laurentDeriv g) * g := by rw [h1]
      _ = laurentDeriv f * g - (f / g * g) * laurentDeriv g := by ring
      _ = laurentDeriv f * g - f * laurentDeriv g := by rw [div_mul_cancel₀ f hg]
  rw [eq_div_iff (pow_ne_zero 2 hg)]
  exact h2

lemma laurentDeriv_inv {g : LaurentSeries K} (hg : g ≠ 0) :
    laurentDeriv g⁻¹ = -laurentDeriv g / g ^ 2 := by
  rw [inv_eq_one_div, laurentDeriv_div hg, laurentDeriv_one]
  ring

lemma laurentDeriv_pow (f : LaurentSeries K) (n : ℕ) :
    laurentDeriv (f ^ n) = HahnSeries.C (n : K) * (f ^ (n - 1) * laurentDeriv f) := by
  induction n with
  | zero => simp [laurentDeriv_one]
  | succ k ih =>
    rw [pow_succ, laurentDeriv_mul, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

lemma laurentDeriv_zpow {f : LaurentSeries K} (hf : f ≠ 0) (n : ℤ) :
    laurentDeriv (f ^ n) / f ^ n = HahnSeries.C (n : K) * (laurentDeriv f / f) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    cases k with
    | zero => simp [laurentDeriv_one]
    | succ m =>
      rw [laurentDeriv_pow]
      simp only [Nat.add_sub_cancel]
      have hne : f ^ (m + 1) ≠ 0 := pow_ne_zero _ hf
      field_simp [hf, hne]
      rw [pow_succ]
      ring
  | negSucc k =>
    simp only [zpow_negSucc, Int.cast_negSucc]
    rw [laurentDeriv_inv (pow_ne_zero _ hf), laurentDeriv_pow]
    simp only [Nat.add_sub_cancel]
    have hne : f ^ (k + 1) ≠ 0 := pow_ne_zero _ hf
    have hCneg : (HahnSeries.C (-((k + 1 : ℕ) : K)) : LaurentSeries K) =
        -HahnSeries.C ((k + 1 : ℕ) : K) := by
      rw [map_neg]
    rw [hCneg]
    field_simp [hf, hne]
    rw [pow_succ]
    ring

lemma laurentDeriv_coeff_neg_one (f : LaurentSeries K) :
    (laurentDeriv f).coeff (-1) = 0 := by
  simp

lemma laurentDeriv_eq_zero_iff [CharZero K] (f : LaurentSeries K) :
    laurentDeriv f = 0 ↔ ∃ c : K, f = HahnSeries.C c := by
  constructor
  · intro hf
    refine ⟨f.coeff 0, ?_⟩
    ext n
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs with hn
    · subst hn; rfl
    · have h := congr_arg (fun s : LaurentSeries K => s.coeff (n - 1)) hf
      simp only [laurentDeriv_coeff, HahnSeries.coeff_zero, sub_add_cancel] at h
      have hne : ((n : ℤ) : K) ≠ 0 := by exact_mod_cast hn
      exact (mul_eq_zero.mp h).resolve_left hne
  · rintro ⟨c, rfl⟩
    exact laurentDeriv_C c

lemma laurent_ofPowerSeries_coeff (p : PowerSeries K) (n : ℤ) :
    (HahnSeries.ofPowerSeries ℤ K p).coeff n =
      if 0 ≤ n then PowerSeries.coeff n.toNat p else 0 := by
  cases n with
  | ofNat k =>
    simp [HahnSeries.ofPowerSeries_apply_coeff]
  | negSucc k =>
    have hlt : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
    rw [if_neg hlt]
    change (HahnSeries.embDomain _ _).coeff (Int.negSucc k) = 0
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨m, hm⟩
    have : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
    exact hlt (hm ▸ this)

lemma laurentDeriv_ofPowerSeries (p : PowerSeries K) :
    laurentDeriv (HahnSeries.ofPowerSeries ℤ K p) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative K p) := by
  ext n
  rw [laurentDeriv_coeff, laurent_ofPowerSeries_coeff, laurent_ofPowerSeries_coeff]
  by_cases h0 : 0 ≤ n
  · have h1 : 0 ≤ n + 1 := by omega
    rw [if_pos h1, if_pos h0]
    have hkn : (n + 1).toNat = n.toNat + 1 := by omega
    rw [hkn, PowerSeries.coeff_derivative]
    have hcast : ((n + 1 : ℤ) : K) = (n.toNat : K) + 1 := by
      rw [show n + 1 = (n.toNat : ℤ) + 1 by omega]
      push_cast; rfl
    rw [hcast]; ring
  · rw [if_neg h0]
    by_cases h1 : 0 ≤ n + 1
    · have hn : n + 1 = 0 := by omega
      rw [if_pos h1, hn]; simp
    · rw [if_neg h1, mul_zero]

/-- Embedding of Polynomial K into LaurentSeries K via PowerSeries K. -/
noncomputable def polyToLaurent : Polynomial K →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp (Polynomial.coeToPowerSeries.ringHom (R := K))

lemma polyToLaurent_coeff_nat (p : Polynomial K) (k : ℕ) :
    (polyToLaurent p).coeff (k : ℤ) = p.coeff k := by
  simp [polyToLaurent, laurent_ofPowerSeries_coeff]

lemma polyToLaurent_coeff_neg (p : Polynomial K) {n : ℤ} (hn : n < 0) :
    (polyToLaurent p).coeff n = 0 := by
  simp [polyToLaurent, laurent_ofPowerSeries_coeff, show ¬ (0 : ℤ) ≤ n by omega]

lemma polyToLaurent_injective : Function.Injective (polyToLaurent (K := K)) := by
  intro p q hpq
  ext k
  have h := congr_arg (fun s : LaurentSeries K => s.coeff (k : ℤ)) hpq
  simpa [polyToLaurent_coeff_nat] using h

lemma polyToLaurent_X :
    polyToLaurent (Polynomial.X : Polynomial K) = HahnSeries.single 1 1 := by
  ext n
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, polyToLaurent_coeff_nat, Polynomial.coeff_X, HahnSeries.coeff_single]
    by_cases hk : k = 1
    · subst hk; simp
    · rw [if_neg (Ne.symm hk), if_neg (by omega)]
  | negSucc k =>
    rw [polyToLaurent_coeff_neg _ (by omega), HahnSeries.coeff_single, if_neg (by omega)]

lemma polyToLaurent_C (c : K) :
    polyToLaurent (Polynomial.C c : Polynomial K) = HahnSeries.C c := by
  ext n
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, polyToLaurent_coeff_nat, Polynomial.coeff_C, HahnSeries.C_apply,
      HahnSeries.coeff_single]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  | negSucc k =>
    rw [polyToLaurent_coeff_neg _ (by omega), HahnSeries.C_apply, HahnSeries.coeff_single,
      if_neg (by omega)]

lemma laurentDeriv_polyToLaurent (p : Polynomial K) :
    laurentDeriv (polyToLaurent p) = polyToLaurent (Polynomial.derivative p) := by
  simp only [polyToLaurent, RingHom.comp_apply, laurentDeriv_ofPowerSeries]
  congr 1
  ext k
  simp [PowerSeries.coeff_derivative, Polynomial.coeff_derivative]

/-- Embedding of RatFunc K into LaurentSeries K. -/
noncomputable def ratFuncToLaurent : RatFunc K →+* LaurentSeries K :=
  IsFractionRing.lift (polyToLaurent_injective (K := K))

lemma ratFuncToLaurent_algebraMap (p : Polynomial K) :
    ratFuncToLaurent (algebraMap (Polynomial K) (RatFunc K) p) = polyToLaurent p :=
  IsFractionRing.lift_algebraMap polyToLaurent_injective p

/-- The residue (coefficient of t^-1) of P'/P in LaurentSeries K equals the vanishing order at 0. -/
lemma poly_logDeriv_coeff_neg_one (p : Polynomial K) (hp : p ≠ 0) :
    (laurentDeriv (polyToLaurent p) / polyToLaurent p).coeff (-1) =
      (p.natTrailingDegree : K) := by
  set m := p.natTrailingDegree
  obtain ⟨q, hq_eq⟩ : Polynomial.X ^ m ∣ p := Polynomial.X_pow_dvd_iff.mpr (fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd)
  have hq0 : q.coeff 0 ≠ 0 := by
    have hm : p.coeff m ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp
    rw [hq_eq] at hm
    simpa [Polynomial.coeff_X_pow_mul'] using hm
  have hq_ne : q ≠ 0 := fun h => hq0 (by simp [h])
  have hX_ne : (polyToLaurent (Polynomial.X : Polynomial K)) ≠ 0 := by
    rw [polyToLaurent_X]; exact HahnSeries.single_ne_zero one_ne_zero
  have hXm_ne : (polyToLaurent (Polynomial.X ^ m : Polynomial K)) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero m hX_ne
  have hqL_ne : polyToLaurent q ≠ 0 := fun h => hq_ne (polyToLaurent_injective (by simpa using h))
  have hsplit : laurentDeriv (polyToLaurent p) / polyToLaurent p =
      laurentDeriv (polyToLaurent (Polynomial.X ^ m)) / polyToLaurent (Polynomial.X ^ m) +
      laurentDeriv (polyToLaurent q) / polyToLaurent q := by
    rw [hq_eq, map_mul, laurentDeriv_mul]
    field_simp [hXm_ne, hqL_ne]
  rw [hsplit, HahnSeries.coeff_add]
  have h1 : (laurentDeriv (polyToLaurent (Polynomial.X ^ m)) /
      polyToLaurent (Polynomial.X ^ m)).coeff (-1) = (m : K) := by
    rw [map_pow, ← zpow_natCast, laurentDeriv_zpow hX_ne (m : ℤ)]
    simp only [Int.cast_natCast, polyToLaurent_X]
    have hX1 : laurentDeriv (HahnSeries.single (1 : ℤ) (1 : K)) = 1 := by
      ext n
      rw [laurentDeriv_coeff, HahnSeries.coeff_single, HahnSeries.coeff_one]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [if_neg (by omega), mul_zero, if_neg hn]
    rw [hX1, one_div]
    have hinv : (HahnSeries.single (1 : ℤ) (1 : K))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : K) := by
      rw [inv_eq_iff_eq_inv]
      symm
      rw [inv_eq_of_mul_eq_one_right]
      rw [HahnSeries.single_mul_single]; simp
    rw [hinv, laurent_C_mul_coeff, HahnSeries.coeff_single_same, mul_one]
  have h2 : (laurentDeriv (polyToLaurent q) / polyToLaurent q).coeff (-1) = 0 := by
    have hunit : IsUnit (Polynomial.coeToPowerSeries.ringHom (R := K) q) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hcc : PowerSeries.constantCoeff (Polynomial.coeToPowerSeries.ringHom (R := K) q) = q.coeff 0 := by
        simp [Polynomial.coeToPowerSeries.ringHom_apply]
      rw [hcc]
      exact isUnit_iff_ne_zero.mpr hq0
    obtain ⟨u, hu⟩ := hunit
    have hq_inv : (polyToLaurent q)⁻¹ = HahnSeries.ofPowerSeries ℤ K ((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) := by
      rw [inv_eq_of_mul_eq_one_right]
      simp only [polyToLaurent, RingHom.comp_apply, ← hu, ← map_mul, Units.mul_inv, map_one]
    rw [div_eq_mul_inv, hq_inv, laurentDeriv_polyToLaurent]
    simp only [polyToLaurent, RingHom.comp_apply, ← map_mul]
    rw [laurent_ofPowerSeries_coeff]
    simp
  rw [h1, h2, add_zero]

/-- Derivative on RatFunc K via num/denom quotient rule. -/
noncomputable def ratFuncDeriv (r : RatFunc K) : RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K) (Polynomial.derivative r.num) *
      algebraMap (Polynomial K) (RatFunc K) r.denom -
    algebraMap (Polynomial K) (RatFunc K) r.num *
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.derivative r.denom)) /
    (algebraMap (Polynomial K) (RatFunc K) r.denom) ^ 2

lemma ratFuncToLaurent_deriv (r : RatFunc K) :
    ratFuncToLaurent (ratFuncDeriv r) = laurentDeriv (ratFuncToLaurent r) := by
  have hden : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hdenL : polyToLaurent r.denom ≠ 0 :=
    fun h => hden (polyToLaurent_injective (by simpa using h))
  have hr : r = algebraMap (Polynomial K) (RatFunc K) r.num /
      algebraMap (Polynomial K) (RatFunc K) r.denom := (RatFunc.num_div_denom r).symm
  conv_rhs => rw [hr]
  simp only [ratFuncDeriv, map_div₀, map_sub, map_mul, map_pow, ratFuncToLaurent_algebraMap]
  rw [laurentDeriv_div hdenL, laurentDeriv_polyToLaurent, laurentDeriv_polyToLaurent]

/-- ratFuncDeriv as a K-derivation on RatFunc K. -/
noncomputable def ratFuncDerivation (K : Type*) [Field K] :
    Derivation K (RatFunc K) (RatFunc K) where
  toFun := ratFuncDeriv
  map_add' a b := by
    apply (ratFuncToLaurent (K := K)).injective
    simp [ratFuncToLaurent_deriv, laurentDeriv_add]
  map_smul' c a := by
    apply (ratFuncToLaurent (K := K)).injective
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, ratFuncToLaurent_deriv]
    have hc : ratFuncToLaurent (algebraMap K (RatFunc K) c) = HahnSeries.C c := by
      have : algebraMap K (RatFunc K) c =
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) := rfl
      rw [this, ratFuncToLaurent_algebraMap, polyToLaurent_C]
    rw [hc, laurentDeriv_smul]
  leibniz' a b := by
    apply (ratFuncToLaurent (K := K)).injective
    change ratFuncToLaurent (ratFuncDeriv (a * b)) =
      ratFuncToLaurent (a • ratFuncDeriv b + b • ratFuncDeriv a)
    simp only [map_add, map_mul, smul_eq_mul, ratFuncToLaurent_deriv, laurentDeriv_mul]
    ring
  map_one_eq_zero' := by
    apply (ratFuncToLaurent (K := K)).injective
    simp [ratFuncToLaurent_deriv, laurentDeriv_one]

/-- Residue of r'/r for any nonzero r in RatFunc K is an integer in K. -/
lemma ratFunc_logDeriv_coeff_neg_one (r : RatFunc K) (hr : r ≠ 0) :
    ∃ m : ℤ, (ratFuncToLaurent (ratFuncDeriv r / r)).coeff (-1) = (m : K) := by
  have hnum : r.num ≠ 0 := by
    intro h
    apply hr
    rw [← RatFunc.num_div_denom r, h, map_zero, zero_div]
  have hden : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hnumL : polyToLaurent r.num ≠ 0 := fun h => hnum (polyToLaurent_injective (by simpa using h))
  have hdenL : polyToLaurent r.denom ≠ 0 := fun h => hden (polyToLaurent_injective (by simpa using h))
  refine ⟨(r.num.natTrailingDegree : ℤ) - (r.denom.natTrailingDegree : ℤ), ?_⟩
  rw [map_div₀, ratFuncToLaurent_deriv]
  have heq : ratFuncToLaurent r = polyToLaurent r.num / polyToLaurent r.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, ratFuncToLaurent_algebraMap, ratFuncToLaurent_algebraMap]
  rw [heq, laurentDeriv_div hdenL]
  have hsplit : (laurentDeriv (polyToLaurent r.num) * polyToLaurent r.denom -
      polyToLaurent r.num * laurentDeriv (polyToLaurent r.denom)) /
      polyToLaurent r.denom ^ 2 / (polyToLaurent r.num / polyToLaurent r.denom) =
      laurentDeriv (polyToLaurent r.num) / polyToLaurent r.num -
      laurentDeriv (polyToLaurent r.denom) / polyToLaurent r.denom := by
    field_simp [hnumL, hdenL]
  rw [hsplit, HahnSeries.coeff_sub, poly_logDeriv_coeff_neg_one r.num hnum,
    poly_logDeriv_coeff_neg_one r.denom hden]
  push_cast; rfl

lemma ratFunc_X_pow_logDeriv_coeff_neg_one (d : ℕ) :
    (ratFuncToLaurent (ratFuncDeriv (RatFunc.X ^ d) / (RatFunc.X ^ d : RatFunc K))).coeff (-1) =
      (d : K) := by
  have hX : (RatFunc.X : RatFunc K) ^ d =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ d) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [map_div₀, ratFuncToLaurent_deriv, hX, ratFuncToLaurent_algebraMap]
  have hne : (Polynomial.X ^ d : Polynomial K) ≠ 0 := pow_ne_zero d Polynomial.X_ne_zero
  rw [poly_logDeriv_coeff_neg_one _ hne, Polynomial.natTrailingDegree_X_pow]

end LaurentDeriv

/-! ### Section 2A: Matrix Jacobi Formula -/

section MatrixJacobi

variable {F : Type*} [Field F] {n : ℕ}

/-- Entrywise derivative of a matrix under a derivation D : Derivation R F F. -/
def matDeriv {R : Type*} [CommRing R] [Algebra R F] (D : Derivation R F F)
    (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  A.map D

/-- Product rule for a Finset product under a derivation. -/
lemma derivation_prod {R ι : Type*} [DecidableEq ι] [CommRing R] [Algebra R F]
    (D : Derivation R F F) (s : Finset ι) (f : ι → F) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha]
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      have hnot : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert hnot]
      ring

/-- Jacobi's formula: D (det A) = trace (adjugate A * D A) for any derivation D. -/
lemma derivation_det {R : Type*} [CommRing R] [Algebra R F] (D : Derivation R F F)
    (A : Matrix (Fin n) (Fin n) F) :
    D (Matrix.det A) = Matrix.trace (Matrix.adjugate A * matDeriv D A) := by
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      D ((Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin n, A (σ i) i) =
      ∑ k : Fin n, D (A (σ k) k) *
        ((Equiv.Perm.sign σ : ℤˣ) • ∏ j ∈ Finset.univ.erase k, A (σ j) j) := by
    intro σ
    rw [Units.smul_def, map_zsmul, derivation_prod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  change ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n),
      D (A (σ k) k) * ((Equiv.Perm.sign σ : ℤˣ) • ∏ j ∈ Finset.univ.erase k, A (σ j) j) =
    ∑ k : Fin n, (Matrix.adjugate A * matDeriv D A) k k
  simp_rw [Matrix.mul_apply, matDeriv, Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => σ k)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  have hupd : ∀ σ : Equiv.Perm (Fin n),
      (∏ j : Fin n, A.updateRow i (Pi.single k (1 : F)) (σ j) j) =
      if σ k = i then ∏ j ∈ Finset.univ.erase k, A (σ j) j else 0 := by
    intro σ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    by_cases hσ : σ k = i
    · rw [if_pos hσ, hσ, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : σ j ≠ i := by
        intro h; exact (Finset.mem_erase.mp hj).1 (σ.injective (h.trans hσ.symm))
      rw [Matrix.updateRow_ne hne]
    · rw [if_neg hσ]
      have hex : ∃ j₀ ∈ Finset.univ.erase k, σ j₀ = i := by
        refine ⟨σ.symm i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, σ.apply_symm_apply i⟩
        intro h; exact hσ (by rw [← h, σ.apply_symm_apply])
      rcases hex with ⟨j₀, hj₀, hσj₀⟩
      have hzero : A.updateRow i (Pi.single k (1 : F)) (σ j₀) j₀ = 0 := by
        rw [hσj₀, Matrix.updateRow_self, Pi.single_eq_of_ne (Finset.mem_erase.mp hj₀).1]
      have hprod0 : ∏ x ∈ Finset.univ.erase k, A.updateRow i (Pi.single k (1 : F)) (σ x) x = 0 :=
        Finset.prod_eq_zero hj₀ hzero
      rw [hprod0, mul_zero]
  simp_rw [hupd]
  rw [Finset.sum_mul]
  have hfilt : ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤˣ) • (if σ k = i then ∏ j ∈ Finset.univ.erase k, A (σ j) j else 0)) *
        D (A i k) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ k = i),
        ((Equiv.Perm.sign σ : ℤˣ) • ∏ j ∈ Finset.univ.erase k, A (σ j) j) * D (A i k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσi : σ k = i := (Finset.mem_filter.mp hσ).2
  rw [hσi, mul_comm]

lemma derivation_det_div_det {R : Type*} [CommRing R] [Algebra R F] (D : Derivation R F F)
    (A : Matrix (Fin n) (Fin n) F) (hdet : Matrix.det A ≠ 0) :
    D (Matrix.det A) / Matrix.det A = Matrix.trace (A⁻¹ * matDeriv D A) := by
  rw [derivation_det D A]
  have hadj : Matrix.adjugate A = Matrix.det A • A⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hdet, one_smul]
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_div_cancel_left₀ _ hdet]

end MatrixJacobi

/-! ### Section 2B: Differential Ax-Schanuel Theorem (1 derivation) -/

section DiffAxSchanuel

/-- Lie bracket of two R-derivations on A. -/
def lieBracket {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D₁ D₂ : Derivation R A A) : Derivation R A A where
  toFun a := D₁ (D₂ a) - D₂ (D₁ a)
  map_add' a b := by simp; ring
  map_smul' c a := by simp only [RingHom.id_apply, Derivation.map_smul, smul_sub]
  leibniz' a b := by
    change D₁ (D₂ (a * b)) - D₂ (D₁ (a * b)) =
      a • (D₁ (D₂ b) - D₂ (D₁ b)) + b • (D₁ (D₂ a) - D₂ (D₁ a))
    simp only [D₁.leibniz, D₂.leibniz, map_add, smul_eq_mul]
    ring
  map_one_eq_zero' := by simp

lemma derivation_div_field {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) {a b : F} (hb : b ≠ 0) :
    D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb] at h
  simp only [smul_eq_mul] at h
  have h1 : D (a / b) * b = D a - (a / b) * D b := by linear_combination h.symm
  rw [eq_div_iff (pow_ne_zero 2 hb)]
  calc D (a / b) * b ^ 2
      = (D (a / b) * b) * b := by ring
    _ = (D a - (a / b) * D b) * b := by rw [h1]
    _ = D a * b - (a / b * b) * D b := by ring
    _ = D a * b - a * D b := by rw [div_mul_cancel₀ a hb]

lemma derivation_inv_field {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) {b : F} (hb : b ≠ 0) :
    D b⁻¹ = -D b / b ^ 2 := by
  rw [inv_eq_one_div, derivation_div_field D hb, D.map_one_eq_zero]
  ring

lemma derivation_pow_field {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) (a : F) (n : ℕ) :
    D (a ^ n) = (n : F) * a ^ (n - 1) * D a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, D.leibniz, ih]
    simp only [smul_eq_mul]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      ring

lemma derivation_zpow_logDeriv {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    D (a ^ n) / a ^ n = (n : F) * (D a / a) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    cases k with
    | zero => simp
    | succ m =>
      rw [derivation_pow_field]
      simp only [Nat.add_sub_cancel]
      have hne : a ^ (m + 1) ≠ 0 := pow_ne_zero _ ha
      field_simp [ha, hne]
      rw [pow_succ]; ring
  | negSucc k =>
    simp only [zpow_negSucc, Int.cast_negSucc]
    rw [derivation_inv_field D (pow_ne_zero _ ha), derivation_pow_field]
    simp only [Nat.add_sub_cancel]
    have hne : a ^ (k + 1) ≠ 0 := pow_ne_zero _ ha
    field_simp [ha, hne]
    rw [pow_succ]; ring

lemma derivation_prod_logDeriv {R F ι : Type*} [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) / f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, D.leibniz, ← ih hfs]
    simp only [smul_eq_mul]
    field_simp [hfa, hprod]
    ring

lemma derivation_aeval_of_vanish {R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (D : Derivation R L L) (hK : ∀ c : K, D (algebraMap K L c) = 0)
    (P : Polynomial K) (a : L) :
    D (Polynomial.aeval a P) = Polynomial.aeval a P.derivative * D a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial]
    rw [D.leibniz, hK c, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, derivation_pow_field]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Polynomial.aeval_monomial, map_mul, map_add, map_one,
        map_natCast, Nat.cast_add, Nat.cast_one]
      ring

lemma poly_derivative_ne_zero_of_natDegree_pos {K : Type*} [Field K] [CharZero K]
    {P : Polynomial K} (hdeg : 0 < P.natDegree) : P.derivative ≠ 0 := by
  intro hz
  have h := congr_arg (fun q : Polynomial K => q.coeff (P.natDegree - 1)) hz
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hdeg] at h
  have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro hP0; simp [hP0] at hdeg)
  have hdeg_ne : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have hcast : ((P.natDegree - 1 : ℕ) : K) + 1 = (P.natDegree : K) := by
    exact_mod_cast (Nat.sub_add_cancel hdeg)
  rw [hcast] at h
  exact (mul_eq_zero.mp h).elim hlead hdeg_ne

lemma derivation_eq_zero_of_isAlgebraic {R K L : Type*} [CommRing R] [Field K] [Field L]
    [CharZero K] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (D : Derivation R L L) (hK : ∀ c : K, D (algebraMap K L c) = 0)
    {a : L} (ha : IsAlgebraic K a) :
    D a = 0 := by
  have hint : IsIntegral K a := ha.isIntegral
  set P := minpoly K a
  have hP0 : Polynomial.aeval a P = 0 := minpoly.aeval K a
  have hD0 := derivation_aeval_of_vanish D hK P a
  rw [hP0, map_zero] at hD0
  have hderiv_ne : Polynomial.aeval a P.derivative ≠ 0 := by
    have hdeg : 0 < P.natDegree := minpoly.natDegree_pos hint
    have hP'_ne : P.derivative ≠ 0 := poly_derivative_ne_zero_of_natDegree_pos hdeg
    have hP'_lt : P.derivative.natDegree < P.natDegree := Polynomial.natDegree_derivative_lt hdeg.ne'
    intro hzero
    have hdvd : P ∣ P.derivative := minpoly.dvd K a hzero
    exact absurd (Polynomial.natDegree_le_of_dvd hdvd hP'_ne) (not_le.mpr hP'_lt)
  exact (mul_eq_zero.mp hD0.symm).resolve_left hderiv_ne

/-- Kernel of a derivation on a field L is an IntermediateField C L. -/
def derivationKerField {C L : Type*} [Field C] [Field L] [Algebra C L]
    (D : Derivation C L L) : IntermediateField C L where
  carrier := {a : L | D a = 0}
  mul_mem' {a b} ha hb := by
    show D (a * b) = 0
    rw [D.leibniz, ha, hb]; simp
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by
    show D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  inv_mem' {a} ha := by
    show D a⁻¹ = 0
    by_cases h0 : a = 0
    · subst h0; simp
    · rw [derivation_inv_field D h0, ha, neg_zero, zero_div]
  algebraMap_mem' c := D.map_algebraMap c

/-- If L is algebraic over C(S₁), then finrank_L (Derivation C L L) ≤ S₁.card. -/
lemma derivation_finrank_le_of_algebraic {C L : Type*} [Field C] [Field L] [CharZero C]
    [Algebra C L] (S₁ : Finset L)
    (halg : ∀ a : L, IsAlgebraic (IntermediateField.adjoin C (S₁ : Set L)) a) :
    FiniteDimensional L (Derivation C L L) ∧
      Module.finrank L (Derivation C L L) ≤ S₁.card := by
  let evalMap : Derivation C L L →ₗ[L] (S₁ → L) :=
    { toFun := fun D s => D s.1
      map_add' := fun D₁ D₂ => by ext s; rfl
      map_smul' := fun f D => by ext s; simp [Derivation.smul_apply] }
  have hinj : Function.Injective evalMap := by
    rw [injective_iff_map_eq_zero]
    intro D hD
    have hS₁ : (S₁ : Set L) ⊆ (derivationKerField D : Set L) := by
      intro s hs
      exact congr_fun hD ⟨s, hs⟩
    have hK_le : IntermediateField.adjoin C (S₁ : Set L) ≤ derivationKerField D :=
      IntermediateField.adjoin_le_iff.mpr hS₁
    ext a
    exact derivation_eq_zero_of_isAlgebraic D (fun c => hK_le c.2) (halg a)
  have hfd : FiniteDimensional L (Derivation C L L) :=
    FiniteDimensional.of_injective evalMap hinj
  have hle : Module.finrank L (Derivation C L L) ≤ Module.finrank L (S₁ → L) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Fintype.card_coe] at hle
  exact ⟨hfd, hle⟩

/-- Coefficient-derivation polynomial: apply a K₀-derivation d₀ to each coefficient of P. -/
noncomputable def polyCoeffDeriv {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (d₀ : Derivation K₀ F F) (P : Polynomial F) : Polynomial F :=
  ∑ i ∈ P.support, Polynomial.monomial i (d₀ (P.coeff i))

lemma polyCoeffDeriv_coeff {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (d₀ : Derivation K₀ F F) (P : Polynomial F) (k : ℕ) :
    (polyCoeffDeriv d₀ P).coeff k = d₀ (P.coeff k) := by
  classical
  simp only [polyCoeffDeriv, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]

lemma polyCoeffDeriv_add {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (d₀ : Derivation K₀ F F) (P Q : Polynomial F) :
    polyCoeffDeriv d₀ (P + Q) = polyCoeffDeriv d₀ P + polyCoeffDeriv d₀ Q := by
  ext k; simp [polyCoeffDeriv_coeff]

lemma polyCoeffDeriv_C {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (d₀ : Derivation K₀ F F) (c : F) :
    polyCoeffDeriv d₀ (Polynomial.C c) = Polynomial.C (d₀ c) := by
  ext k
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma polyCoeffDeriv_mul {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (d₀ : Derivation K₀ F F) (P Q : Polynomial F) :
    polyCoeffDeriv d₀ (P * Q) = polyCoeffDeriv d₀ P * Q + P * polyCoeffDeriv d₀ Q := by
  ext k
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [d₀.leibniz, polyCoeffDeriv_coeff, polyCoeffDeriv_coeff]
  simp only [smul_eq_mul]
  ring

/-- Extend a K₀-derivation d₀ on F to a finite algebraic extension L of F (char 0). -/
lemma extend_derivation_finite {K₀ F L : Type*} [Field K₀] [Field F] [Field L]
    [CharZero F] [Algebra K₀ F] [Algebra K₀ L] [Algebra F L] [IsScalarTower K₀ F L]
    [FiniteDimensional F L] (d₀ : Derivation K₀ F F) :
    ∃ d : Derivation K₀ L L, ∀ c : F, d (algebraMap F L c) = algebraMap F L (d₀ c) := by
  haveI : Algebra.IsSeparable F L := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  set P := minpoly F α
  have hdeg : 0 < P.natDegree := minpoly.natDegree_pos hint
  have hP'_ne : Polynomial.aeval α P.derivative ≠ 0 := by
    have h1 : P.derivative ≠ 0 := poly_derivative_ne_zero_of_natDegree_pos hdeg
    have h2 : P.derivative.natDegree < P.natDegree := Polynomial.natDegree_derivative_lt hdeg.ne'
    intro hz
    exact absurd (Polynomial.natDegree_le_of_dvd (minpoly.dvd F α hz) h1) (not_le.mpr h2)
  set u : L := -(Polynomial.aeval α (polyCoeffDeriv d₀ P)) / (Polynomial.aeval α P.derivative)
  let δ : Polynomial F → L := fun Q =>
    Polynomial.aeval α (polyCoeffDeriv d₀ Q) + Polynomial.aeval α Q.derivative * u
  have hδ_add : ∀ Q₁ Q₂, δ (Q₁ + Q₂) = δ Q₁ + δ Q₂ := by
    intro Q₁ Q₂
    simp only [δ, polyCoeffDeriv_add, Polynomial.derivative_add, map_add]
    ring
  have hδ_mul : ∀ Q₁ Q₂, δ (Q₁ * Q₂) = Polynomial.aeval α Q₁ * δ Q₂ + Polynomial.aeval α Q₂ * δ Q₁ := by
    intro Q₁ Q₂
    simp only [δ, polyCoeffDeriv_mul, Polynomial.derivative_mul, map_add, map_mul]
    ring
  have hδ_C : ∀ c : F, δ (Polynomial.C c) = algebraMap F L (d₀ c) := by
    intro c
    simp only [δ, polyCoeffDeriv_C, Polynomial.derivative_C, Polynomial.aeval_C, map_zero, zero_mul, add_zero]
  have hδ_P : δ P = 0 := by
    simp only [δ, u]
    field_simp [hP'_ne]
    ring
  have hsurj : Function.Surjective (Polynomial.aeval (R := F) α) := by
    intro x
    let pb := IntermediateField.adjoin.powerBasis hint
    let y : IntermediateField.adjoin F ({α} : Set L) := ⟨x, hα.symm ▸ IntermediateField.mem_top⟩
    refine ⟨∑ i : Fin pb.dim, Polynomial.C (pb.basis.repr y i) * Polynomial.X ^ (i : ℕ), ?_⟩
    have hsum := congr_arg Subtype.val (pb.basis.sum_repr y)
    change _ = y.1
    rw [← hsum, AddSubmonoidClass.coe_finsetSum]
    simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    change algebraMap F L (pb.basis.repr y i) * α ^ (i : ℕ) =
      (pb.basis.repr y i • pb.basis i).1
    rw [IntermediateField.coe_smul, Algebra.smul_def, PowerBasis.coe_basis]
    rfl
  have hwd : ∀ Q₁ Q₂, Polynomial.aeval α Q₁ = Polynomial.aeval α Q₂ → δ Q₁ = δ Q₂ := by
    intro Q₁ Q₂ hQ
    have hdiff : Polynomial.aeval α (Q₁ - Q₂) = 0 := by rw [map_sub, hQ, sub_self]
    obtain ⟨R, hR⟩ := minpoly.dvd F α hdiff
    have hsub : δ (Q₁ - Q₂) = δ Q₁ - δ Q₂ := by
      have := hδ_add (Q₁ - Q₂) Q₂
      rw [sub_add_cancel] at this
      linear_combination this.symm
    have hzero : δ (Q₁ - Q₂) = 0 := by
      rw [hR, hδ_mul, minpoly.aeval F α, hδ_P, zero_mul, mul_zero, add_zero]
    exact sub_eq_zero.mp (hsub ▸ hzero)
  let rep : L → Polynomial F := fun x => Classical.choose (hsurj x)
  have hrep : ∀ x : L, Polynomial.aeval α (rep x) = x := fun x => Classical.choose_spec (hsurj x)
  let d : Derivation K₀ L L :=
    { toFun := fun x => δ (rep x)
      map_add' := fun x y => by
        rw [hwd (rep (x + y)) (rep x + rep y) (by rw [hrep, map_add, hrep, hrep]), hδ_add]
      map_smul' := fun c x => by
        have hc : algebraMap K₀ L c = Polynomial.aeval α (Polynomial.C (algebraMap K₀ F c)) := by
          simp [IsScalarTower.algebraMap_apply K₀ F L]
        have heq : Polynomial.aeval α (rep (c • x)) =
            Polynomial.aeval α (Polynomial.C (algebraMap K₀ F c) * rep x) := by
          rw [hrep, map_mul, ← hc, hrep, Algebra.smul_def]
        rw [hwd _ _ heq, hδ_mul, hδ_C, d₀.map_algebraMap, map_zero, mul_zero, add_zero,
          ← hc, Algebra.smul_def, RingHom.id_apply]
      leibniz' := fun x y => by
        change δ (rep (x * y)) = x • δ (rep y) + y • δ (rep x)
        have heq : Polynomial.aeval α (rep (x * y)) = Polynomial.aeval α (rep x * rep y) := by
          rw [hrep, map_mul, hrep, hrep]
        rw [hwd _ _ heq, hδ_mul, hrep, hrep]
        simp only [smul_eq_mul]
      map_one_eq_zero' := by
        change δ (rep 1) = 0
        have heq : Polynomial.aeval α (rep 1) = Polynomial.aeval α (Polynomial.C (1 : F)) := by
          rw [hrep]; simp
        rw [hwd _ _ heq, hδ_C, d₀.map_one_eq_zero, map_zero] }
  refine ⟨d, fun c => ?_⟩
  change δ (rep (algebraMap F L c)) = algebraMap F L (d₀ c)
  rw [hwd _ (Polynomial.C c) (by rw [hrep, Polynomial.aeval_C]), hδ_C]

/-- Connection-matrix identity for multiplication matrices under an extended derivation. -/
lemma trace_and_det_of_extended_derivation {K₀ F L : Type*} [Field K₀] [Field F] [Field L]
    [Algebra K₀ F] [Algebra K₀ L] [Algebra F L] [IsScalarTower K₀ F L]
    {m : ℕ} (b : Module.Basis (Fin m) F L)
    (d₀ : Derivation K₀ F F) (d : Derivation K₀ L L)
    (hext : ∀ c : F, d (algebraMap F L c) = algebraMap F L (d₀ c)) :
    let M : L → Matrix (Fin m) (Fin m) F :=
      fun a => Matrix.of fun i j => b.repr (a * b j) i
    (∀ a : L, Matrix.trace (M (d a)) = d₀ (Matrix.trace (M a))) ∧
    (∀ z : L, z ≠ 0 → Matrix.det (M z) ≠ 0 ∧
      Matrix.trace (M (d z / z)) = d₀ (Matrix.det (M z)) / Matrix.det (M z)) ∧
    (∀ c : F, Matrix.det (M (algebraMap F L c)) = c ^ m) := by
  intro M
  let Cmat : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => b.repr (d (b j)) i
  have hM_apply : ∀ (a : L) (j : Fin m), a * b j = ∑ i : Fin m, M a i j • b i := by
    intro a j
    exact (b.sum_repr (a * b j)).symm
  have hM_mul : ∀ x y : L, M (x * y) = M x * M y := by
    intro x y
    ext i j
    simp only [M, Matrix.of_apply, Matrix.mul_apply]
    have hxy : x * y * b j = ∑ k : Fin m, M y k j • (x * b k) := by
      rw [mul_assoc, hM_apply y j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm]
    rw [hxy, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hM_one : M 1 = 1 := by
    ext i j
    simp only [M, Matrix.of_apply, one_mul, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hcomm : ∀ a : L, M (d a) = matDeriv d₀ (M a) + Cmat * M a - M a * Cmat := by
    intro a
    ext i j
    have h1 : d (a * b j) = d a * b j + a * d (b j) := by
      rw [d.leibniz]; simp only [smul_eq_mul]; ring
    have h2 : d (a * b j) =
        ∑ k : Fin m, d₀ (M a k j) • b k + ∑ k : Fin m, M a k j • d (b k) := by
      rw [hM_apply a j, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, d.leibniz, hext]
      simp only [smul_eq_mul]
      ring
    have h3 : d a * b j =
        ∑ k : Fin m, d₀ (M a k j) • b k + ∑ k : Fin m, M a k j • d (b k) - a * d (b j) := by
      linear_combination h2 - h1
    have hrepr := congr_arg (fun v : L => b.repr v i) h3
    change M (d a) i j = b.repr _ i at hrepr
    rw [map_sub, map_add, map_sum, map_sum, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.finset_sum_apply, Finsupp.finset_sum_apply] at hrepr
    have hsum1 : ∑ k : Fin m, b.repr (d₀ (M a k j) • b k) i = d₀ (M a i j) := by
      have : ∀ k : Fin m, b.repr (d₀ (M a k j) • b k) i = if k = i then d₀ (M a k j) else 0 := by
        intro k
        rw [LinearEquiv.map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp_rw [this]
      rw [Finset.sum_ite_eq']
      simp
    have hsum2 : ∑ k : Fin m, b.repr (M a k j • d (b k)) i = (Cmat * M a) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rfl
    have h4 : b.repr (a * d (b j)) i = (M a * Cmat) i j := by
      have hexp : d (b j) = ∑ k : Fin m, Cmat k j • b k := (b.sum_repr (d (b j))).symm
      rw [hexp, Finset.mul_sum, map_sum, Finsupp.finset_sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rfl
    rw [hsum1, hsum2, h4] at hrepr
    rw [hrepr]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [hcomm a, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm Cmat (M a),
      add_sub_cancel_right]
    simp only [Matrix.trace, Matrix.diag, matDeriv, Matrix.map_apply, map_sum]
  · intro z hz
    have hinv : M z⁻¹ * M z = 1 := by rw [← hM_mul, inv_mul_cancel₀ hz, hM_one]
    have hdet : Matrix.det (M z) ≠ 0 := by
      intro h0
      have := congr_arg Matrix.det hinv
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    have hMinv : (M z)⁻¹ = M z⁻¹ := by
      rw [Matrix.inv_eq_left_inv hinv]
    refine ⟨hdet, ?_⟩
    rw [div_eq_inv_mul, hM_mul, hcomm z, mul_sub, mul_add]
    rw [Matrix.trace_sub, Matrix.trace_add]
    have hcancel : Matrix.trace (M z⁻¹ * (Cmat * M z)) = Matrix.trace (M z⁻¹ * (M z * Cmat)) := by
      rw [← Matrix.mul_assoc (M z⁻¹) (M z) Cmat, hinv, one_mul,
        Matrix.trace_mul_comm (M z⁻¹) (Cmat * M z), Matrix.mul_assoc]
      have hinv2 : M z * M z⁻¹ = 1 := by rw [← hM_mul, mul_inv_cancel₀ hz, hM_one]
      rw [hinv2, Matrix.mul_one]
    rw [hcancel, add_sub_cancel_right, ← hMinv, ← derivation_det_div_det d₀ (M z) hdet]
  · intro c
    have hMc : M (algebraMap F L c) = c • (1 : Matrix (Fin m) (Fin m) F) := by
      ext i j
      simp only [M, Matrix.of_apply, ← Algebra.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hMc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- Monotonicity of IsAlgebraic when enlarging an IntermediateField. -/
lemma isAlgebraic_of_le {C L : Type*} [Field C] [Field L] [Algebra C L]
    {K₁ K₂ : IntermediateField C L} (hle : K₁ ≤ K₂) {x : L} (hx : IsAlgebraic K₁ x) :
    IsAlgebraic K₂ x := by
  rcases hx with ⟨P, hP_ne, hPx⟩
  refine ⟨P.map (IntermediateField.inclusion hle).toRingHom, ?_, ?_⟩
  · exact Polynomial.map_ne_zero hP_ne
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap K₂ L).comp (IntermediateField.inclusion hle).toRingHom =
        algebraMap K₁ L := rfl
    rw [hcomp]
    exact hPx

/-- Inserting a transcendental element preserves AlgebraicIndependent. -/
lemma algIndep_insert_transcendental {C L : Type*} [Field C] [Field L] [Algebra C L]
    [DecidableEq L] {B : Finset L} {a : L}
    (hBind : AlgebraicIndependent C (fun x : B => x.1))
    (htrans : ¬ IsAlgebraic (IntermediateField.adjoin C (B : Set L)) a) :
    AlgebraicIndependent C (fun x : (insert a B : Finset L) => x.1) := by
  have haB : a ∉ B := by
    intro hmem
    exact htrans ⟨Polynomial.X - Polynomial.C ⟨a, IntermediateField.subset_adjoin C (B : Set L) hmem⟩,
      Polynomial.X_sub_C_ne_zero _, by simp⟩
  let e : Option B ≃ (insert a B : Finset L) :=
    { toFun := fun o => match o with
        | none => ⟨a, Finset.mem_insert_self a B⟩
        | some b => ⟨b.1, Finset.mem_insert_of_mem b.2⟩
      invFun := fun x => if h : x.1 = a then none else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some b =>
          have hne : b.1 ≠ a := fun h => haB (h ▸ b.2)
          simp [hne]
      right_inv := fun x => by
        by_cases h : x.1 = a
        · ext; simp [h]
        · ext; simp [h] }
  -- Prove AlgebraicIndependent on Option B and transport along e!
  suffices hopt : AlgebraicIndependent C (fun o : Option B => (e o).1) by
    have hcomp : (fun x : (insert a B : Finset L) => x.1) =
        (fun o : Option B => (e o).1) ∘ e.symm := by
      ext x; simp
    rw [hcomp]
    exact hopt.comp e.symm e.symm.injective
  rw [algebraicIndependent_iff]
  intro p hp
  set q : Polynomial (MvPolynomial B C) := MvPolynomial.optionEquivLeft C B p
  let fB : MvPolynomial B C →+* IntermediateField.adjoin C (B : Set L) :=
    (MvPolynomial.aeval (fun b : B => (⟨b.1, IntermediateField.subset_adjoin C (B : Set L) b.2⟩ :
      IntermediateField.adjoin C (B : Set L)))).toRingHom
  have hfB_inj : Function.Injective fB := by
    intro r₁ r₂ hr
    have h1 : MvPolynomial.aeval (fun b : B => b.1) r₁ = MvPolynomial.aeval (fun b : B => b.1) r₂ := by
      have := congr_arg Subtype.val hr
      simpa [fB, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] using this
    exact (algebraicIndependent_iff_injective_aeval.mp hBind) h1
  have hlink : ∀ r : MvPolynomial (Option B) C,
      Polynomial.aeval a ((MvPolynomial.optionEquivLeft C B r).map fB) =
      MvPolynomial.aeval (fun o : Option B => (e o).1) r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      simp [fB, MvPolynomial.optionEquivLeft_C]
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, Polynomial.map_add, ih₁, ih₂]
    | mul_X p₁ o ih =>
      simp only [map_mul, Polynomial.map_mul, ih]
      congr 1
      cases o with
      | none => simp [e, MvPolynomial.optionEquivLeft_X_none]
      | some b => simp [e, fB, MvPolynomial.optionEquivLeft_X_some]
  have heval : Polynomial.aeval a (q.map fB) = 0 := (hlink p).trans hp
  have hqmap0 : q.map fB = 0 := by
    by_contra hne
    exact htrans ⟨q.map fB, hne, heval⟩
  have hq0 : q = 0 := by
    apply Polynomial.ext
    intro k
    have hk := congr_arg (fun r => r.coeff k) hqmap0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
    exact hfB_inj (hk.trans (map_zero fB).symm)
  exact (MvPolynomial.optionEquivLeft C B).injective (by simpa [q] using hq0)

/-- Greedy extension of an algebraically independent set within a finite generating set S. -/
lemma exists_algIndep_extension {C L : Type*} [Field C] [Field L] [Algebra C L] [DecidableEq L]
    (S : Finset L) (B₀ : Finset L)
    (hind : AlgebraicIndependent C (fun x : B₀ => x.1)) :
    ∃ B : Finset L, B₀ ⊆ B ∧ B ⊆ B₀ ∪ S ∧
      AlgebraicIndependent C (fun x : B => x.1) ∧
      ∀ s ∈ S, IsAlgebraic (IntermediateField.adjoin C (B : Set L)) s := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨B₀, Finset.Subset.rfl, by simp, hind, fun s hs => (Finset.notMem_empty s hs).elim⟩
  | insert a S ha ih =>
    obtain ⟨B, hB₀, hBS, hBind, hSalg⟩ := ih
    by_cases halg : IsAlgebraic (IntermediateField.adjoin C (B : Set L)) a
    · refine ⟨B, hB₀, hBS.trans (Finset.union_subset_union_right (Finset.subset_insert a S)),
        hBind, fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact halg
      · exact hSalg s hs'
    · have hBind' := algIndep_insert_transcendental hBind halg
      refine ⟨insert a B, hB₀.trans (Finset.subset_insert a B), ?_, hBind', fun s hs => ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hx'
        · subst hxa
          exact Finset.mem_union_right _ (Finset.mem_insert_self x S)
        · exact (Finset.union_subset_union_right (Finset.subset_insert a S)) (hBS hx')
      · rcases Finset.mem_insert.mp hs with h | hs'
        · subst h
          exact ⟨Polynomial.X - Polynomial.C ⟨s, IntermediateField.subset_adjoin C
              ((insert s B : Finset L) : Set L) (Finset.mem_insert_self s B)⟩,
            Polynomial.X_sub_C_ne_zero _, by simp⟩
        · have hle : IntermediateField.adjoin C (B : Set L) ≤
              IntermediateField.adjoin C ((insert a B : Finset L) : Set L) :=
            IntermediateField.adjoin.mono C _ _ (Finset.coe_subset.mpr (Finset.subset_insert a B))
          exact isAlgebraic_of_le hle (hSalg s hs')

/-- If `a` is transcendental over `C`, then `{a}` is algebraically independent over `C`. -/
lemma algIndep_singleton_of_not_isAlgebraic {C L : Type*} [Field C] [Field L] [Algebra C L]
    {a : L} (htrans : ¬ IsAlgebraic C a) :
    AlgebraicIndependent C (fun x : ({a} : Finset L) => x.1) := by
  rw [algebraicIndependent_iff]
  intro p hp
  set q : Polynomial C := MvPolynomial.aeval (fun _ : ({a} : Finset L) => (Polynomial.X : Polynomial C)) p
  have hlink : ∀ r : MvPolynomial ({a} : Finset L) C,
      Polynomial.aeval a (MvPolynomial.aeval (fun _ : ({a} : Finset L) => (Polynomial.X : Polynomial C)) r) =
      MvPolynomial.aeval (fun x : ({a} : Finset L) => x.1) r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp
    | add r₁ r₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X r₁ x ih =>
      simp only [map_mul, ih, MvPolynomial.aeval_X, Polynomial.aeval_X]
      rw [Finset.mem_singleton.mp x.2]
  have heval : Polynomial.aeval a q = 0 := (hlink p).trans hp
  have hq0 : q = 0 := by
    by_contra hne
    exact htrans ⟨q, hne, heval⟩
  -- MvPolynomial.aeval (fun _ => X) is injective on 1 variable!
  let invMap : Polynomial C →ₐ[C] MvPolynomial ({a} : Finset L) C :=
    Polynomial.aeval (MvPolynomial.X (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset L)))
  have hleft : ∀ r : MvPolynomial ({a} : Finset L) C,
      invMap (MvPolynomial.aeval (fun _ : ({a} : Finset L) => (Polynomial.X : Polynomial C)) r) = r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp [invMap]
    | add r₁ r₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X r₁ x ih =>
      have hx : x = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext (Finset.mem_singleton.mp x.2)
      simp only [map_mul, ih, MvPolynomial.aeval_X, invMap, Polynomial.aeval_X, hx]
  have hp0 := hleft p
  change invMap q = p at hp0
  rw [hq0, map_zero] at hp0
  exact hp0.symm

/-- If `{a} ∪ B'` is algebraically independent over `C` (with `a ∉ B'`), then `a` is
transcendental over `C(B')`. -/
lemma not_isAlgebraic_of_algIndep_insert {C L : Type*} [Field C] [Field L] [Algebra C L]
    [DecidableEq L] {B' : Finset L} {a : L} (haB : a ∉ B')
    (hind : AlgebraicIndependent C (fun x : (insert a B' : Finset L) => x.1)) :
    ¬ IsAlgebraic (IntermediateField.adjoin C (B' : Set L)) a := by
  intro ⟨P, hP_ne, hPa⟩
  -- Every element of IntermediateField.adjoin C B' is a ratio of two elements in Algebra.adjoin C B'!
  have hfrac : ∀ x ∈ IntermediateField.adjoin C (B' : Set L),
      ∃ p q : MvPolynomial B' C,
        MvPolynomial.aeval (fun b : B' => b.1) q ≠ 0 ∧
        x * MvPolynomial.aeval (fun b : B' => b.1) q = MvPolynomial.aeval (fun b : B' => b.1) p := by
    intro x hx
    -- Show {x | ∃ p q, aeval q ≠ 0 ∧ x * aeval q = aeval p} is an IntermediateField containing B'!
    let Ffrac : IntermediateField C L :=
      { carrier := {x : L | ∃ p q : MvPolynomial B' C,
          MvPolynomial.aeval (fun b : B' => b.1) q ≠ 0 ∧
          x * MvPolynomial.aeval (fun b : B' => b.1) q = MvPolynomial.aeval (fun b : B' => b.1) p}
        mul_mem' := fun {x y} ⟨p₁, q₁, hq₁, hx₁⟩ ⟨p₂, q₂, hq₂, hy₂⟩ =>
          ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, by
            rw [map_mul, map_mul]; linear_combination
              (y * MvPolynomial.aeval (fun b : B' => b.1) q₂) * hx₁ +
              (MvPolynomial.aeval (fun b : B' => b.1) p₁) * hy₂⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := fun {x y} ⟨p₁, q₁, hq₁, hx₁⟩ ⟨p₂, q₂, hq₂, hy₂⟩ =>
          ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, by
            rw [map_add, map_mul, map_mul, map_mul]
            linear_combination
              (MvPolynomial.aeval (fun b : B' => b.1) q₂) * hx₁ +
              (MvPolynomial.aeval (fun b : B' => b.1) q₁) * hy₂⟩
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        inv_mem' := fun {x} ⟨p, q, hq, hxp⟩ => by
          by_cases hx0 : x = 0
          · subst hx0; exact ⟨0, 1, by simp, by simp⟩
          · have hp : MvPolynomial.aeval (fun b : B' => b.1) p ≠ 0 := by
              rw [← hxp]; exact mul_ne_zero hx0 hq
            exact ⟨q, p, hp, by rw [← hxp, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]⟩
        algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp⟩ }
    have hle : IntermediateField.adjoin C (B' : Set L) ≤ Ffrac := by
      rw [IntermediateField.adjoin_le_iff]
      intro b hb
      exact ⟨MvPolynomial.X ⟨b, hb⟩, 1, by simp, by simp⟩
    exact hle hx
  -- Choose numerator/denominator for each coefficient of P
  choose num den hden hnum using fun k => hfrac (P.coeff k).1 (P.coeff k).2
  let D : MvPolynomial B' C := ∏ k ∈ P.support, den k
  have hD_ne : MvPolynomial.aeval (fun b : B' => b.1) D ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun k _ => hden k)
  let Qpoly : Polynomial (MvPolynomial B' C) :=
    ∑ k ∈ P.support, Polynomial.monomial k (num k * ∏ j ∈ P.support.erase k, den j)
  have hQ_ne : Qpoly ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ : P.support.Nonempty := Polynomial.support_nonempty.mpr hP_ne
    intro hQ0
    have hk := congr_arg (fun r => r.coeff k₀) hQ0
    simp only [Qpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hk
    rw [Finset.sum_ite_eq', if_pos hk₀] at hk
    have hmul0 := congr_arg (MvPolynomial.aeval (fun b : B' => b.1)) hk
    rw [map_mul, map_zero, map_prod] at hmul0
    have hprod_ne : ∏ j ∈ P.support.erase k₀, MvPolynomial.aeval (fun b : B' => b.1) (den j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => hden j)
    have hnum0 : MvPolynomial.aeval (fun b : B' => b.1) (num k₀) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_right hprod_ne
    have hP0 : (P.coeff k₀).1 * MvPolynomial.aeval (fun b : B' => b.1) (den k₀) = 0 :=
      (hnum k₀).trans hnum0
    have hPk0 : (P.coeff k₀).1 = 0 := (mul_eq_zero.mp hP0).resolve_right (hden k₀)
    exact (Polynomial.mem_support_iff.mp hk₀) (Subtype.ext hPk0)
  -- Convert Qpoly to MvPolynomial (Option B') C and then to MvPolynomial (insert a B') C!
  let e : Option B' ≃ (insert a B' : Finset L) :=
    { toFun := fun o => match o with
        | none => ⟨a, Finset.mem_insert_self a B'⟩
        | some b => ⟨b.1, Finset.mem_insert_of_mem b.2⟩
      invFun := fun x => if h : x.1 = a then none else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some b =>
          have hne : b.1 ≠ a := fun h => haB (h ▸ b.2)
          simp [hne]
      right_inv := fun x => by
        by_cases h : x.1 = a
        · ext; simp [h]
        · ext; simp [h] }
  set r_opt : MvPolynomial (Option B') C := (MvPolynomial.optionEquivLeft C B').symm Qpoly
  set r : MvPolynomial (insert a B' : Finset L) C := MvPolynomial.rename e r_opt
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hropt0 : r_opt = 0 := (MvPolynomial.rename_injective e e.injective) (by simpa [r] using hr0)
    have hQ0 : Qpoly = 0 := by
      have := congr_arg (MvPolynomial.optionEquivLeft C B') hropt0
      simpa [r_opt] using this
    exact hQ_ne hQ0
  -- Evaluate r at (insert a B')!
  have hr_eval : MvPolynomial.aeval (fun x : (insert a B' : Finset L) => x.1) r = 0 := by
    rw [MvPolynomial.aeval_rename]
    have heq_fn : (fun x : (insert a B' : Finset L) => x.1) ∘ e = fun o => (e o).1 := rfl
    rw [heq_fn]
    -- Show aeval (fun o => (e o).1) ((optionEquivLeft.symm Q)) = eval₂ (aeval B') a Q
    have hlink : ∀ S : Polynomial (MvPolynomial B' C),
        MvPolynomial.aeval (fun o : Option B' => (e o).1) ((MvPolynomial.optionEquivLeft C B').symm S) =
        Polynomial.eval₂ (MvPolynomial.aeval (fun b : B' => b.1)).toRingHom a S := by
      intro S
      induction S using Polynomial.induction_on' with
      | add s₁ s₂ ih₁ ih₂ => simp only [map_add, Polynomial.eval₂_add, ih₁, ih₂]
      | monomial k c =>
        have hmon : (MvPolynomial.optionEquivLeft C B').symm (Polynomial.monomial k c) =
            MvPolynomial.rename Option.some c * (MvPolynomial.X none) ^ k := by
          apply (MvPolynomial.optionEquivLeft C B').injective
          rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, MvPolynomial.optionEquivLeft_X_none,
            ← Polynomial.C_mul_X_pow_eq_monomial]
          congr 1
          induction c using MvPolynomial.induction_on with
          | C r => simp [MvPolynomial.optionEquivLeft_C]
          | add c₁ c₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
          | mul_X c₁ b ih =>
            simp only [map_mul, ih, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some]
        rw [hmon, map_mul, map_pow, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
        have hcomp : ((fun o : Option B' => (e o).1) ∘ Option.some) = fun b : B' => b.1 := rfl
        rw [hcomp]
        simp [e, Polynomial.eval₂_monomial]
    rw [hlink Qpoly]
    simp only [Qpoly, Polynomial.eval₂_finset_sum, Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, map_prod]
    have hterm : ∀ k ∈ P.support,
        MvPolynomial.aeval (fun b : B' => b.1) (num k) *
          (∏ j ∈ P.support.erase k, MvPolynomial.aeval (fun b : B' => b.1) (den j)) * a ^ k =
        MvPolynomial.aeval (fun b : B' => b.1) D * ((P.coeff k).1 * a ^ k) := by
      intro k hk
      rw [← hnum k, map_prod, ← Finset.mul_prod_erase P.support _ hk]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum : ∑ k ∈ P.support, (P.coeff k).1 * a ^ k = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum] at hPa
      exact hPa
    rw [hsum, mul_zero]
  exact hr_ne ((algebraicIndependent_iff.mp hind) r hr_eval)

/-- Every finite algebraic extension generated by a Finset S of algebraic elements is FiniteDimensional. -/
lemma finiteDimensional_of_adjoin_algebraic {F L : Type*} [Field F] [Field L] [Algebra F L]
    (S : Finset L) (hgen : IntermediateField.adjoin F (S : Set L) = ⊤)
    (halg : ∀ s ∈ S, IsAlgebraic F s) :
    FiniteDimensional F L := by
  have htop : FiniteDimensional F (IntermediateField.adjoin F (S : Set L)) := by
    apply IntermediateField.finiteDimensional_adjoin
    intro s hs
    exact (halg s hs).isIntegral
  haveI : FiniteDimensional F (IntermediateField.adjoin F (S : Set L)) := htop
  exact Module.Finite.equiv ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv).toLinearEquiv

lemma laurent_coeff_finset_sum {K ι : Type*} [Field K] (s : Finset ι)
    (f : ι → LaurentSeries K) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

/-- Core Residue Obstruction Lemma (Kolchin / Ax / Rosenlicht):
If `b : Fin t → ℝ` is ℚ-linearly independent and `∑ b_j (d W_j / W_j) = d u` holds for every
ℝ-derivation `d` of a finitely generated field extension `L / ℝ`, then every `W_j` is algebraic over `ℝ`. -/
lemma residue_obstruction {L : Type*} [Field L] [Algebra ℝ L]
    (S : Finset L) (hS : IntermediateField.adjoin ℝ (S : Set L) = ⊤)
    {t : ℕ} (b : Fin t → ℝ) (hb : LinearIndependent ℚ b)
    (W : Fin t → L) (hW : ∀ j, W j ≠ 0) (u : L)
    (hrel : ∀ d : Derivation ℝ L L,
      ∑ j : Fin t, algebraMap ℝ L (b j) * (d (W j) / W j) = d u) :
    ∀ j : Fin t, IsAlgebraic ℝ (W j) := by
  classical
  intro j₀
  by_contra htrans₀
  have hind₀ : AlgebraicIndependent ℝ (fun x : ({W j₀} : Finset L) => x.1) :=
    algIndep_singleton_of_not_isAlgebraic htrans₀
  obtain ⟨B, hB₀, _, hBind, hSalg⟩ := exists_algIndep_extension S {W j₀} hind₀
  have hWj₀_mem : W j₀ ∈ B := hB₀ (Finset.mem_singleton_self (W j₀))
  set B' : Finset L := B.erase (W j₀)
  have hB_eq : insert (W j₀) B' = B := Finset.insert_erase hWj₀_mem
  have hWj₀_not_B' : W j₀ ∉ B' := Finset.notMem_erase (W j₀) B
  set K₀ : IntermediateField ℝ L := IntermediateField.adjoin ℝ (B' : Set L)
  set F : IntermediateField ℝ L := IntermediateField.adjoin ℝ (B : Set L)
  have hK₀_le_F : K₀ ≤ F :=
    IntermediateField.adjoin.mono ℝ _ _ (Finset.coe_subset.mpr (Finset.erase_subset (W j₀) B))
  letI : Algebra K₀ F := (IntermediateField.inclusion hK₀_le_F).toRingHom.toAlgebra
  haveI : IsScalarTower ℝ K₀ F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower K₀ F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower ℝ F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let eB : (insert (W j₀) B' : Finset L) ≃ B :=
    { toFun := fun x => ⟨x.1, hB_eq ▸ x.2⟩
      invFun := fun x => ⟨x.1, hB_eq.symm ▸ x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hBind_ins : AlgebraicIndependent ℝ (fun x : (insert (W j₀) B' : Finset L) => x.1) :=
    hBind.comp eB eB.injective
  have hWj₀_trans_K₀ : ¬ IsAlgebraic K₀ (W j₀) :=
    not_isAlgebraic_of_algIndep_insert hWj₀_not_B' hBind_ins
  let w0F : F := ⟨W j₀, IntermediateField.subset_adjoin ℝ (B : Set L) hWj₀_mem⟩
  have haeval_inj : Function.Injective (Polynomial.aeval (R := K₀) w0F) := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hPne
    apply hWj₀_trans_K₀
    refine ⟨P, hPne, ?_⟩
    have h1 := congr_arg Subtype.val hP
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h1 ⊢
    rw [AddSubmonoidClass.coe_finsetSum] at h1
    have hcoe : ∀ c : K₀, (algebraMap K₀ F c).1 = c.1 := fun _ => rfl
    simpa [w0F, hcoe] using h1
  let φ : Polynomial K₀ →+* F := (Polynomial.aeval (R := K₀) w0F).toRingHom
  let ψ : RatFunc K₀ →+* F := IsFractionRing.lift haeval_inj
  have hψ_C : ∀ c : K₀, ψ (algebraMap K₀ (RatFunc K₀) c) = algebraMap K₀ F c := by
    intro c
    have : algebraMap K₀ (RatFunc K₀) c = algebraMap (Polynomial K₀) (RatFunc K₀) (Polynomial.C c) := rfl
    rw [this, IsFractionRing.lift_algebraMap]
    simp [φ]
  have hψ_X : ψ RatFunc.X = w0F := by
    rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
    simp [φ]
  have hψ_surj : Function.Surjective ψ := by
    let Rimg : IntermediateField ℝ L :=
      { carrier := {x : L | ∃ r : RatFunc K₀, (ψ r).1 = x}
        mul_mem' := fun {x y} ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ =>
          ⟨r₁ * r₂, by rw [map_mul]; exact congrArg₂ (· * ·) h₁ h₂⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := fun {x y} ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ =>
          ⟨r₁ + r₂, by rw [map_add]; exact congrArg₂ (· + ·) h₁ h₂⟩
        zero_mem' := ⟨0, by simp⟩
        inv_mem' := fun {x} ⟨r, hr⟩ =>
          ⟨r⁻¹, by rw [map_inv₀]; exact congrArg Inv.inv hr⟩
        algebraMap_mem' := fun c => ⟨algebraMap K₀ (RatFunc K₀) (algebraMap ℝ K₀ c), by
          rw [hψ_C]; rfl⟩ }
    have hF_le : F ≤ Rimg := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [← hB_eq] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨RatFunc.X, by rw [hψ_X]⟩
      · exact ⟨algebraMap K₀ (RatFunc K₀) ⟨x, IntermediateField.subset_adjoin ℝ (B' : Set L) hx'⟩,
          by rw [hψ_C]; rfl⟩
    intro y
    obtain ⟨r, hr⟩ := hF_le y.2
    exact ⟨r, Subtype.ext hr⟩
  let eF : RatFunc K₀ ≃ₐ[K₀] F :=
    AlgEquiv.ofBijective
      { toRingHom := ψ
        commutes' := hψ_C }
      ⟨ψ.injective, hψ_surj⟩
  let d₀ : Derivation K₀ F F :=
    { toFun := fun x => eF (ratFuncDeriv (eF.symm x))
      map_add' := fun x y => by
        change eF (ratFuncDeriv (eF.symm (x + y))) = eF (ratFuncDeriv (eF.symm x)) + eF (ratFuncDeriv (eF.symm y))
        rw [map_add]
        have hadd := (ratFuncDerivation K₀).map_add (eF.symm x) (eF.symm y)
        change ratFuncDeriv (eF.symm x + eF.symm y) = ratFuncDeriv (eF.symm x) + ratFuncDeriv (eF.symm y) at hadd
        rw [hadd, map_add]
      map_smul' := fun c x => by
        change eF (ratFuncDeriv (eF.symm (c • x))) = c • eF (ratFuncDeriv (eF.symm x))
        have h1 : eF.symm (c • x) = c • eF.symm x := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]
        have h2 : ∀ y : RatFunc K₀, eF (c • y) = c • eF y := fun y => by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]
        rw [h1]
        have hsmul := (ratFuncDerivation K₀).map_smul c (eF.symm x)
        change ratFuncDeriv (c • eF.symm x) = c • ratFuncDeriv (eF.symm x) at hsmul
        rw [hsmul, h2]
      leibniz' := fun x y => by
        change eF (ratFuncDeriv (eF.symm (x * y))) =
          x • eF (ratFuncDeriv (eF.symm y)) + y • eF (ratFuncDeriv (eF.symm x))
        rw [map_mul]
        have hleib := (ratFuncDerivation K₀).leibniz (eF.symm x) (eF.symm y)
        change ratFuncDeriv (eF.symm x * eF.symm y) =
          eF.symm x • ratFuncDeriv (eF.symm y) + eF.symm y • ratFuncDeriv (eF.symm x) at hleib
        rw [hleib, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul]
      map_one_eq_zero' := by
        change eF (ratFuncDeriv (eF.symm 1)) = 0
        rw [map_one]
        exact (congr_arg eF (ratFuncDerivation K₀).map_one_eq_zero).trans (map_zero eF) }
  have hgenF : IntermediateField.adjoin F (S : Set L) = ⊤ := by
    rw [eq_top_iff]
    have hle : IntermediateField.adjoin ℝ (S : Set L) ≤
        (IntermediateField.adjoin F (S : Set L)).restrictScalars ℝ := by
      rw [IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin F (S : Set L)
    rw [hS] at hle
    intro x _
    exact hle IntermediateField.mem_top
  haveI hfd : FiniteDimensional F L := finiteDimensional_of_adjoin_algebraic S hgenF hSalg
  have h : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
  obtain ⟨d, hext⟩ := extend_derivation_finite (L := L) d₀
  let dR : Derivation ℝ L L :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        have h1 : c • x = (algebraMap ℝ K₀ c) • x := by
          rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ K₀ L]
        have h2 : c • d x = (algebraMap ℝ K₀ c) • d x := by
          rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ K₀ L]
        rw [h1, h2, d.map_smul]
      leibniz' := d.leibniz
      map_one_eq_zero' := d.map_one_eq_zero }
  have hrel_d := hrel dR
  set m := Module.finrank F L
  have hm_pos : 0 < m := Module.finrank_pos
  let basis : Module.Basis (Fin m) F L := Module.finBasis F L
  obtain ⟨htr_d, htr_log, hdet_F⟩ := trace_and_det_of_extended_derivation basis d₀ d hext
  let M : L → Matrix (Fin m) (Fin m) F := fun a => Matrix.of fun i j => basis.repr (a * basis j) i
  have htr_lin : ∀ (c : ℝ) (a : L),
      Matrix.trace (M (algebraMap ℝ L c * a)) = algebraMap ℝ F c * Matrix.trace (M a) := by
    intro c a
    have hMc : M (algebraMap ℝ L c * a) = algebraMap ℝ F c • M a := by
      ext i j
      simp only [M, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [IsScalarTower.algebraMap_apply ℝ F L, mul_assoc, ← Algebra.smul_def,
        LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hMc, Matrix.trace_smul, smul_eq_mul]
  have htr_sum : ∀ (s : Finset (Fin t)) (f : Fin t → L),
      Matrix.trace (M (∑ j ∈ s, f j)) = ∑ j ∈ s, Matrix.trace (M (f j)) := by
    intro s f
    have hMsum : M (∑ j ∈ s, f j) = ∑ j ∈ s, M (f j) := by
      ext i j
      simp only [M, Matrix.of_apply, Finset.sum_mul, map_sum, Finsupp.finset_sum_apply,
        Matrix.sum_apply]
    rw [hMsum]
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]
    exact Finset.sum_comm
  have hF_eq : ∑ j : Fin t, algebraMap ℝ F (b j) * (d₀ (Matrix.det (M (W j))) / Matrix.det (M (W j))) =
      d₀ (Matrix.trace (M u)) := by
    have h1 := congr_arg (fun a : L => Matrix.trace (M a)) hrel_d
    rw [htr_sum] at h1
    change ∑ j : Fin t, Matrix.trace (M (algebraMap ℝ L (b j) * (d (W j) / W j))) =
      Matrix.trace (M (d u)) at h1
    rw [htr_d u] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htr_lin, (htr_log (W j) (hW j)).2]
  have heF_d₀ : ∀ x : F, eF.symm (d₀ x) = ratFuncDeriv (eF.symm x) := by
    intro x
    change eF.symm (eF (ratFuncDeriv (eF.symm x))) = ratFuncDeriv (eF.symm x)
    exact AlgEquiv.symm_apply_apply eF _
  have hR_eq : ∑ j : Fin t, algebraMap ℝ (RatFunc K₀) (b j) *
      (ratFuncDeriv (eF.symm (Matrix.det (M (W j)))) / eF.symm (Matrix.det (M (W j)))) =
      ratFuncDeriv (eF.symm (Matrix.trace (M u))) := by
    have h1 := congr_arg eF.symm hF_eq
    rw [map_sum, heF_d₀] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_div₀, heF_d₀]
    congr 1
    have hc : algebraMap ℝ F (b j) = algebraMap K₀ F (algebraMap ℝ K₀ (b j)) := rfl
    rw [hc, AlgEquiv.commutes]
    rfl
  have hL_eq := congr_arg (fun r : RatFunc K₀ => (ratFuncToLaurent r).coeff (-1)) hR_eq
  rw [ratFuncToLaurent_deriv, laurentDeriv_coeff_neg_one, map_sum, laurent_coeff_finset_sum] at hL_eq
  have hex_v : ∀ j : Fin t, ∃ v : ℤ,
      (ratFuncToLaurent (ratFuncDeriv (eF.symm (Matrix.det (M (W j)))) /
        eF.symm (Matrix.det (M (W j))))).coeff (-1) = (v : K₀) := by
    intro j
    have hdet_ne : eF.symm (Matrix.det (M (W j))) ≠ 0 := by
      intro h0
      exact (htr_log (W j) (hW j)).1 (eF.symm.injective (by simpa using h0))
    exact ratFunc_logDeriv_coeff_neg_one _ hdet_ne
  choose v hv using hex_v
  have hv_j0 : (v j₀ : K₀) = (m : K₀) := by
    have hW0_eq : W j₀ = algebraMap F L w0F := rfl
    have hdet0 : Matrix.det (M (W j₀)) = w0F ^ m := by
      rw [hW0_eq]; exact hdet_F w0F
    have hsymm0 : eF.symm (Matrix.det (M (W j₀))) = RatFunc.X ^ m := by
      rw [hdet0, map_pow]
      have : eF.symm w0F = RatFunc.X := by
        apply eF.injective
        rw [AlgEquiv.apply_symm_apply]
        exact hψ_X.symm
      rw [this]
    have h := hv j₀
    rw [hsymm0, ratFunc_X_pow_logDeriv_coeff_neg_one] at h
    exact h.symm
  have hK0_sum : ∑ j : Fin t, algebraMap ℝ K₀ (b j) * (v j : K₀) = 0 := by
    rw [← hL_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    have hc : ratFuncToLaurent (algebraMap ℝ (RatFunc K₀) (b j)) =
        HahnSeries.C (algebraMap ℝ K₀ (b j)) := by
      have h1 : algebraMap ℝ (RatFunc K₀) (b j) =
          algebraMap (Polynomial K₀) (RatFunc K₀) (Polynomial.C (algebraMap ℝ K₀ (b j))) := rfl
      rw [h1, ratFuncToLaurent_algebraMap, polyToLaurent_C]
    rw [hc, laurent_C_mul_coeff, hv j]
  have hR_sum : ∑ j : Fin t, (v j : ℚ) • b j = 0 := by
    apply (algebraMap ℝ K₀).injective
    rw [map_sum, map_zero]
    rw [← hK0_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Rat.smul_def, map_mul, mul_comm]
    congr 1
    simp
  have hlin := (Fintype.linearIndependent_iff.mp hb) (fun j => (v j : ℚ)) hR_sum j₀
  have hv0 : (v j₀ : K₀) = 0 := by
    have : v j₀ = 0 := by exact_mod_cast hlin
    rw [this]; simp
  rw [hv_j0] at hv0
  have : (m : K₀) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  exact this hv0

/-- Differential Ax-Schanuel Theorem (1 derivation on a field extension `L / ℝ` with `ker D = ℝ`):
If `L` is generated over `ℝ` by `S`, algebraic over `ℝ(S₁)`, and `y, z : Fin r → L` satisfy
`z i ≠ 0`, `D (z i) / z i = D (y i)`, and `LinearIndependent ℚ (fun i => D (y i))` with `1 ≤ r`,
then `r + 1 ≤ S₁.card`. -/
theorem ax_schanuel_dim_le
    {L : Type*} [Field L] [CharZero L] [Algebra ℝ L]
    (D : Derivation ℝ L L)
    (hker : ∀ a : L, D a = 0 ↔ ∃ c : ℝ, a = algebraMap ℝ L c)
    (S S₁ : Finset L)
    (hS : IntermediateField.adjoin ℝ (S : Set L) = ⊤)
    (hS₁ : ∀ a : L, IsAlgebraic (IntermediateField.adjoin ℝ (S₁ : Set L)) a)
    {r : ℕ} (hr : 1 ≤ r) (y z : Fin r → L)
    (hz : ∀ i, z i ≠ 0)
    (hDz : ∀ i, D (z i) / z i = D (y i))
    (hind : LinearIndependent ℚ (fun i => D (y i))) :
    r + 1 ≤ S₁.card := by
  classical
  by_contra hlt
  have hle : S₁.card ≤ r := by omega
  obtain ⟨hfd_der, hfin_der⟩ := derivation_finrank_le_of_algebraic (C := ℝ) S₁ hS₁
  haveI : FiniteDimensional L (Derivation ℝ L L) := hfd_der
  let ω : Fin r → Module.Dual L (Derivation ℝ L L) := fun i =>
    { toFun := fun d => d (z i) / z i - d (y i)
      map_add' := fun d₁ d₂ => by simp only [Derivation.add_apply, add_div]; ring
      map_smul' := fun f d => by
        simp only [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc]; ring }
  have hω_D : ∀ i : Fin r, ω i D = 0 := fun i => sub_eq_zero.mpr (hDz i)
  have hD_ne : D ≠ 0 := by
    intro h0
    have hDy0 : D (y ⟨0, hr⟩) = 0 := by rw [h0]; rfl
    exact hind.ne_zero ⟨0, hr⟩ hDy0
  let evalD : Module.Dual L (Derivation ℝ L L) →ₗ[L] L :=
    { toFun := fun φ => φ D
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevalD_surj : Function.Surjective evalD := by
    let bD := Module.finBasis L (Derivation ℝ L L)
    have hex_i : ∃ i, bD.repr D i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hD_ne
      apply bD.repr.injective
      ext i; simp [hall i]
    obtain ⟨i, hi⟩ := hex_i
    let φ : Module.Dual L (Derivation ℝ L L) := bD.coord i
    have hφ : φ D ≠ 0 := hi
    intro a
    refine ⟨(a * (φ D)⁻¹) • φ, ?_⟩
    simp [evalD, mul_assoc, inv_mul_cancel₀ hφ]
  have hrank_null := LinearMap.finrank_range_add_finrank_ker evalD
  have hrange_eq : Module.finrank L (LinearMap.range evalD) = 1 := by
    rw [LinearMap.range_eq_top.mpr hevalD_surj, finrank_top, Module.finrank_self]
  have hdual_fin : Module.finrank L (Module.Dual L (Derivation ℝ L L)) =
      Module.finrank L (Derivation ℝ L L) := Subspace.dual_finrank_eq
  have hker_lt : Module.finrank L (LinearMap.ker evalD) < r := by omega
  have hdep : ¬ LinearIndependent L ω := by
    intro hli
    let ωK : Fin r → LinearMap.ker evalD := fun i => ⟨ω i, hω_D i⟩
    have hliK : LinearIndependent L ωK :=
      LinearIndependent.of_comp (LinearMap.ker evalD).subtype hli
    have hcard_le := hliK.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard_le
    omega
  have hex_dep : ∃ k : ℕ, ∃ T : Finset (Fin r), T.card = k ∧
      ∃ c : Fin r → L, (∃ i ∈ T, c i ≠ 0) ∧ ∑ i ∈ T, c i • ω i = 0 := by
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨c, hc_sum, i₀, hi₀⟩
    exact ⟨Finset.univ.card, Finset.univ, rfl, c, ⟨i₀, Finset.mem_univ i₀, hi₀⟩, hc_sum⟩
  set kmin := Nat.find hex_dep
  obtain ⟨T, hTcard, c, ⟨i₀, hi₀T, hci₀⟩, hsum_c⟩ := Nat.find_spec hex_dep
  have hmin : ∀ T' : Finset (Fin r), T'.card < kmin →
      ∀ f : Fin r → L, ∑ i ∈ T', f i • ω i = 0 → ∀ i ∈ T', f i = 0 := by
    intro T' hlt' f hsum' i hi
    by_contra hne
    exact Nat.find_min hex_dep hlt' ⟨T', rfl, f, ⟨i, hi, hne⟩, hsum'⟩
  let f : Fin r → L := fun i => (c i₀)⁻¹ * c i
  have hf_i0 : f i₀ = 1 := inv_mul_cancel₀ hci₀
  have hsum_f : ∑ i ∈ T, f i • ω i = 0 := by
    have h1 : (c i₀)⁻¹ • ∑ i ∈ T, c i • ω i = 0 := by rw [hsum_c, smul_zero]
    rw [Finset.smul_sum] at h1
    simpa [f, smul_smul] using h1
  have hD_omega : ∀ (i : Fin r) (d : Derivation ℝ L L),
      D (ω i d) = ω i (lieBracket D d) := by
    intro i d
    have hzi : z i ≠ 0 := hz i
    have hDz_eq : D (z i) = D (y i) * z i := (div_eq_iff hzi).mp (hDz i)
    have hdDz : d (D (z i)) = d (D (y i)) * z i + D (y i) * d (z i) := by
      rw [hDz_eq, d.leibniz]; simp only [smul_eq_mul]; ring
    change D (d (z i) / z i - d (y i)) =
      (D (d (z i)) - d (D (z i))) / z i - (D (d (y i)) - d (D (y i)))
    rw [map_sub, derivation_div_field D hzi, hdDz, hDz_eq]
    field_simp [hzi]
    ring
  have hDf_sum : ∑ i ∈ T.erase i₀, D (f i) • ω i = 0 := by
    ext d
    have h0 : D ((∑ i ∈ T, f i • ω i) d) = 0 := by rw [hsum_f]; simp
    have h1 : (∑ i ∈ T, f i • ω i) d = ∑ i ∈ T, f i * ω i d := by
      simp [LinearMap.sum_apply]
    rw [h1, map_sum] at h0
    have h2 : ∑ i ∈ T, D (f i * ω i d) =
        (∑ i ∈ T, D (f i) * ω i d) + (∑ i ∈ T, f i * ω i (lieBracket D d)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D.leibniz, hD_omega i d]
      simp only [smul_eq_mul]; ring
    have h3 : ∑ i ∈ T, f i * ω i (lieBracket D d) = 0 := by
      have := congr_arg (fun φ : Module.Dual L (Derivation ℝ L L) => φ (lieBracket D d)) hsum_f
      simpa [LinearMap.sum_apply] using this
    rw [h2, h3, add_zero] at h0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    rw [← Finset.add_sum_erase T _ hi₀T, hf_i0, D.map_one_eq_zero, zero_mul, zero_add] at h0
    exact h0
  have hDf_zero : ∀ i ∈ T, D (f i) = 0 := by
    intro i hi
    by_cases hi0 : i = i₀
    · subst hi0; rw [hf_i0, D.map_one_eq_zero]
    · have hcard_lt : (T.erase i₀).card < kmin := by
        rw [Finset.card_erase_of_mem hi₀T, hTcard]
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i₀, hi₀T⟩
        omega
      exact hmin (T.erase i₀) hcard_lt (fun j => D (f j)) hDf_sum i (Finset.mem_erase.mpr ⟨hi0, hi⟩)
  have hex_r : ∀ i : T, ∃ r_val : ℝ, f i.1 = algebraMap ℝ L r_val := fun i => (hker (f i.1)).mp (hDf_zero i.1 i.2)
  choose rc hrc using hex_r
  have hrc_i0 : rc ⟨i₀, hi₀T⟩ = 1 := by
    apply (algebraMap ℝ L).injective
    rw [← hrc ⟨i₀, hi₀T⟩, hf_i0, map_one]
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range rc)
  haveI : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range rc)
  set t := Module.finrank ℚ V
  let bV : Module.Basis (Fin t) ℚ V := Module.finBasis ℚ V
  let b₀ : Fin t → ℝ := fun j => (bV j).1
  have hb₀_ind : LinearIndependent ℚ b₀ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgV : ∑ j : Fin t, g j • bV j = 0 := by
      apply Subtype.ext
      simpa [b₀] using hg
    exact (Fintype.linearIndependent_iff.mp bV.linearIndependent) g hgV
  let q : T → Fin t → ℚ := fun i j => bV.repr ⟨rc i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hrc_eq : ∀ i : T, rc i = ∑ j : Fin t, (q i j : ℝ) * b₀ j := by
    intro i
    have h := congr_arg Subtype.val (bV.sum_repr ⟨rc i, Submodule.subset_span ⟨i, rfl⟩⟩).symm
    rw [AddSubmonoidClass.coe_finset_sum] at h
    exact h.trans (Finset.sum_congr rfl fun j _ => by simp [q, b₀, Rat.smul_def])
  let N : ℕ := ∏ i : T, ∏ j : Fin t, (q i j).den
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (q i j).pos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let b : Fin t → ℝ := fun j => (N : ℝ)⁻¹ * b₀ j
  have hb_ind : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : ∑ j : Fin t, g j • b₀ j = 0 := by
      have h1 : (N : ℝ) * ∑ j : Fin t, g j • b j = 0 := by rw [hg, mul_zero]
      rw [Finset.mul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [b, Rat.smul_def]
      field_simp [hN_ne]
    exact (Fintype.linearIndependent_iff.mp hb₀_ind) g hg0
  have hex_m : ∀ (i : T) (j : Fin t), ∃ m : ℤ, (m : ℝ) = (q i j : ℝ) * (N : ℝ) := by
    intro i j
    have hdvd : (q i j).den ∣ N :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j' : Fin t => (q i j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun i' : T => ∏ j' : Fin t, (q i' j').den) (Finset.mem_univ i))
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(q i j).num * (k : ℤ), ?_⟩
    have hq_eq : (q i j : ℝ) = ((q i j).num : ℝ) / ((q i j).den : ℝ) := Rat.cast_def (q i j)
    have hden_ne : ((q i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i j).pos.ne'
    rw [hq_eq, hk, Nat.cast_mul]
    push_cast
    field_simp [hden_ne]
  choose m hm using hex_m
  have hrc_int : ∀ i : T, rc i = ∑ j : Fin t, (m i j : ℝ) * b j := by
    intro i
    rw [hrc_eq i]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [b, hm i j]
    field_simp [hN_ne]
  have hex_j0 : ∃ j₀ : Fin t, m ⟨i₀, hi₀T⟩ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hrc_int ⟨i₀, hi₀T⟩
    simp only [hrc_i0, hall, Int.cast_zero, zero_mul, Finset.sum_const_zero] at h0
    exact one_ne_zero h0
  obtain ⟨j₀, hmj0⟩ := hex_j0
  let W : Fin t → L := fun j => ∏ i : T, (z i.1) ^ (m i j)
  have hW_ne : ∀ j : Fin t, W j ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz i.1)
  let u : L := ∑ i : T, algebraMap ℝ L (rc i) * y i.1
  have hrel : ∀ d : Derivation ℝ L L,
      ∑ j : Fin t, algebraMap ℝ L (b j) * (d (W j) / W j) = d u := by
    intro d
    have hlogW : ∀ j : Fin t, d (W j) / W j = ∑ i : T, (m i j : L) * (d (z i.1) / z i.1) := by
      intro j
      rw [derivation_prod_logDeriv d Finset.univ (fun i : T => (z i.1) ^ (m i j))
        (fun i _ => zpow_ne_zero _ (hz i.1))]
      refine Finset.sum_congr rfl fun i _ => derivation_zpow_logDeriv d (hz i.1) (m i j)
    simp_rw [hlogW, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_inner : ∀ i : T, ∑ j : Fin t, algebraMap ℝ L (b j) * ((m i j : L) * (d (z i.1) / z i.1)) =
        algebraMap ℝ L (rc i) * (d (z i.1) / z i.1) := by
      intro i
      rw [hrc_int i, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmcast : algebraMap ℝ L ((m i j : ℝ) * b j) = (m i j : L) * algebraMap ℝ L (b j) := by
        rw [map_mul, map_intCast]
      rw [hmcast]
      ring
    simp_rw [h_inner]
    have hdu : d u = ∑ i : T, algebraMap ℝ L (rc i) * d (y i.1) := by
      simp only [u, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [d.leibniz, d.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    rw [hdu, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hfrom_f := congr_arg (fun φ : Module.Dual L (Derivation ℝ L L) => φ d) hsum_f
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hfrom_f
    rw [← Finset.sum_attach T (fun i => f i * ω i d)] at hfrom_f
    rw [← hfrom_f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrc i]
    change algebraMap ℝ L (rc i) * (d (z i.1) / z i.1) - algebraMap ℝ L (rc i) * d (y i.1) =
      algebraMap ℝ L (rc i) * (d (z i.1) / z i.1 - d (y i.1))
    ring
  have hWj0_alg : IsAlgebraic ℝ (W j₀) :=
    residue_obstruction S hS b hb_ind W hW_ne u hrel j₀
  have hDWj0 : D (W j₀) = 0 :=
    derivation_eq_zero_of_isAlgebraic D (fun c => D.map_algebraMap c) hWj0_alg
  have hlin_comb : ∑ i : T, (m i j₀ : L) * D (y i.1) = 0 := by
    have hlog := derivation_prod_logDeriv D Finset.univ (fun i : T => (z i.1) ^ (m i j₀))
      (fun i _ => zpow_ne_zero _ (hz i.1))
    change D (W j₀) / W j₀ = _ at hlog
    rw [hDWj0, zero_div] at hlog
    rw [hlog]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivation_zpow_logDeriv D (hz i.1) (m i j₀), hDz i.1]
  let coeffQ : Fin r → ℚ := fun i => if h : i ∈ T then (m ⟨i, h⟩ j₀ : ℚ) else 0
  have hQsum : ∑ i : Fin r, coeffQ i • D (y i) = 0 := by
    have h1 : ∑ i : Fin r, coeffQ i • D (y i) = ∑ i ∈ T, coeffQ i • D (y i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun i _ hi => ?_
      simp [coeffQ, hi, zero_smul]
    rw [h1, ← Finset.sum_attach T (fun i => coeffQ i • D (y i)), ← hlin_comb]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [coeffQ, dif_pos i.2, Rat.smul_def, Rat.cast_intCast]
  have hzero_i0 := (Fintype.linearIndependent_iff.mp hind) coeffQ hQsum i₀
  simp only [coeffQ, dif_pos hi₀T, Int.cast_eq_zero] at hzero_i0
  exact hmj0 hzero_i0

end DiffAxSchanuel




/-! ### Section 3A: 1D Exponential Polynomial Helpers (Vandermonde & Rolle) -/

lemma expSum_deriv_vanish_imp_zero (V : Finset ℝ) (c : ℝ → ℝ) (y₀ : ℝ)
    (h : ∀ r < V.card, ∑ v ∈ V, c v * v ^ r * Real.exp (v * y₀) = 0) :
    ∀ v ∈ V, c v = 0 := by
  classical
  set m := V.card
  let e : Fin m ≃ V := V.equivFin.symm
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.vandermonde (fun i => (e i).1)
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hlt : i < j := Finset.mem_Ioi.mp hj
    exact sub_ne_zero.mpr (fun heq => hlt.ne (e.injective (Subtype.ext heq)).symm)
  let w : Fin m → ℝ := fun i => c (e i).1 * Real.exp ((e i).1 * y₀)
  have hmul : (Matrix.transpose M).mulVec w = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.vandermonde_apply,
      Pi.zero_apply, w]
    have hr := h r.1 r.2
    rw [← hr]
    rw [← Finset.sum_attach V (fun v => c v * v ^ (r : ℕ) * Real.exp (v * y₀))]
    symm
    refine Finset.sum_equiv e.symm (fun _ => by simp) (fun x _ => ?_)
    have hx : e (e.symm x) = x := e.apply_symm_apply x
    rw [hx]
    ring
  have hdetT : (Matrix.transpose M).det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
  have hw0 : w = 0 := by
    have h1 := congr_arg (Matrix.mulVec (Matrix.transpose M)⁻¹) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  intro v hv
  let i : Fin m := e.symm ⟨v, hv⟩
  have hwi : w i = 0 := congr_fun hw0 i
  dsimp only [w] at hwi
  have hei : (e i).1 = v := by simp [i]
  rw [hei] at hwi
  exact (mul_eq_zero.mp hwi).resolve_right (Real.exp_pos _).ne'

/-- A nonzero 1D real exponential sum has finitely many real zeros. -/
lemma expSum_finite_zeros :
    ∀ (k : ℕ) (U : Finset ℝ) (c : ℝ → ℝ),
      U.card = k → (∃ u ∈ U, c u ≠ 0) →
      ({x : ℝ | ∑ u ∈ U, c u * Real.exp (u * x) = 0}).Finite := by
  intro k
  induction k with
  | zero =>
    intro U _ hcard ⟨u, hu, _⟩
    exact absurd (Finset.card_pos.mpr ⟨u, hu⟩) (by omega)
  | succ k ih =>
    intro U c hcard ⟨u₀, hu₀, hcu₀⟩
    set U' := U.erase u₀
    have hcard' : U'.card = k := by rw [Finset.card_erase_of_mem hu₀, hcard]; omega
    let f : ℝ → ℝ := fun x => c u₀ + ∑ u ∈ U', c u * Real.exp ((u - u₀) * x)
    have hf_zero : {x : ℝ | ∑ u ∈ U, c u * Real.exp (u * x) = 0} = {x : ℝ | f x = 0} := by
      ext x
      simp only [Set.mem_setOf_eq, f]
      have hfac : ∑ u ∈ U, c u * Real.exp (u * x) =
          Real.exp (u₀ * x) * (c u₀ + ∑ u ∈ U', c u * Real.exp ((u - u₀) * x)) := by
        rw [← Finset.add_sum_erase U _ hu₀, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← mul_left_comm, ← Real.exp_add]
          congr 2; ring
      rw [hfac, mul_eq_zero]
      exact or_iff_right (Real.exp_pos _).ne'
    rw [hf_zero]
    by_cases hall : ∀ u ∈ U', c u = 0
    · have hconst : ∀ x : ℝ, f x = c u₀ := fun x => by
        dsimp only [f]
        rw [Finset.sum_eq_zero (fun u hu => by rw [hall u hu, zero_mul]), add_zero]
      have hempty : {x : ℝ | f x = 0} = ∅ := by
        ext x; simp [hconst x, hcu₀]
      rw [hempty]; exact Set.finite_empty
    · push Not at hall
      rcases hall with ⟨u₁, hu₁, hcu₁⟩
      have hderiv : ∀ x : ℝ, HasDerivAt f
          (∑ u ∈ U', (c u * (u - u₀)) * Real.exp ((u - u₀) * x)) x := by
        intro x
        have hsum : HasDerivAt (fun y => ∑ u ∈ U', c u * Real.exp ((u - u₀) * y))
            (∑ u ∈ U', c u * (Real.exp ((u - u₀) * x) * ((u - u₀) * 1))) x :=
          HasDerivAt.fun_sum fun u _ =>
            ((hasDerivAt_id x).const_mul (u - u₀)).exp.const_mul (c u)
        have h0 := (hasDerivAt_const x (c u₀)).add hsum
        have heq_d : (0 : ℝ) + ∑ u ∈ U', c u * (Real.exp ((u - u₀) * x) * ((u - u₀) * 1)) =
            ∑ u ∈ U', (c u * (u - u₀)) * Real.exp ((u - u₀) * x) := by
          rw [zero_add]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [heq_d] at h0
        exact h0
      set V := U'.image (fun u => u - u₀)
      have hV_card : V.card = k := by
        rw [Finset.card_image_of_injective _ (fun a b h => by linarith), hcard']
      let c' : ℝ → ℝ := fun v => c (v + u₀) * v
      have hV_ex : ∃ v ∈ V, c' v ≠ 0 := by
        refine ⟨u₁ - u₀, Finset.mem_image_of_mem _ hu₁, ?_⟩
        simp only [c', sub_add_cancel]
        exact mul_ne_zero hcu₁ (sub_ne_zero.mpr (Finset.mem_erase.mp hu₁).1)
      have hfin_deriv : ({x : ℝ | ∑ v ∈ V, c' v * Real.exp (v * x) = 0}).Finite :=
        ih V c' hV_card hV_ex
      have hderiv_eq : ∀ x : ℝ, ∑ u ∈ U', (c u * (u - u₀)) * Real.exp ((u - u₀) * x) =
          ∑ v ∈ V, c' v * Real.exp (v * x) := by
        intro x
        rw [Finset.sum_image (fun a _ b _ h => by linarith)]
        refine Finset.sum_congr rfl fun u _ => by simp [c']
      by_contra hinf
      have hinf' : ({x : ℝ | f x = 0}).Infinite := hinf
      set N := hfin_deriv.toFinset.card + 1
      obtain ⟨T, hTsub, hTcard⟩ := hinf'.exists_subset_card_eq (N + 1)
      let eT : Fin (N + 1) ≃o T := T.orderIsoOfFin hTcard
      let a : Fin (N + 1) → ℝ := fun i => (eT i).1
      have ha_strict : StrictMono a := fun i j hij => eT.strictMono hij
      have ha_zero : ∀ i : Fin (N + 1), f (a i) = 0 := fun i => hTsub (eT i).2
      have hcont_f : Continuous f := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
      have hex_xi : ∀ i : Fin N, ∃ ξ : ℝ, a i.castSucc < ξ ∧ ξ < a i.succ ∧
          ∑ v ∈ V, c' v * Real.exp (v * ξ) = 0 := by
        intro i
        have hlt : a i.castSucc < a i.succ := ha_strict Fin.castSucc_lt_succ
        obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξd⟩ :=
          exists_deriv_eq_zero hlt hcont_f.continuousOn ((ha_zero i.castSucc).trans (ha_zero i.succ).symm)
        refine ⟨ξ, hξ1, hξ2, ?_⟩
        rw [← hderiv_eq ξ, ← (hderiv ξ).deriv]
        exact hξd
      choose ξ hξ1 hξ2 hξ0 using hex_xi
      have hξ_inj : Function.Injective ξ := by
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : i.succ ≤ j.castSucc := by
            change i.1 + 1 ≤ j.1; omega
          have h1 := hξ2 i
          have h2 : a i.succ ≤ a j.castSucc := ha_strict.monotone hstep
          have h3 := hξ1 j
          linarith
        · have hstep : j.succ ≤ i.castSucc := by
            change j.1 + 1 ≤ i.1; omega
          have h1 := hξ2 j
          have h2 : a j.succ ≤ a i.castSucc := ha_strict.monotone hstep
          have h3 := hξ1 i
          linarith
      have hmaps : (Finset.univ.image ξ) ⊆ hfin_deriv.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hfin_deriv.mem_toFinset.mpr (hξ0 i)
      have hcard_le := Finset.card_le_card hmaps
      rw [Finset.card_image_of_injective _ hξ_inj, Finset.card_fin] at hcard_le
      omega

/-! ### Section 3B: Condensation Point in ℝ × ℝ -/

lemma exists_condensation_point (A : Set (ℝ × ℝ)) (hA : ¬ A.Countable) :
    ∃ p ∈ A, ∀ U : Set (ℝ × ℝ), IsOpen U → p ∈ U → ¬ (A ∩ U).Countable := by
  let B : (ℚ × ℚ × ℚ × ℚ) → Set (ℝ × ℝ) :=
    fun q => Set.Ioo (q.1 : ℝ) q.2.1 ×ˢ Set.Ioo (q.2.2.1 : ℝ) q.2.2.2
  let I : Set (ℚ × ℚ × ℚ × ℚ) := {q | (A ∩ B q).Countable}
  let W : Set (ℝ × ℝ) := ⋃ q ∈ I, B q
  have hAW : (A ∩ W).Countable := by
    have heq : A ∩ W = ⋃ q ∈ I, (A ∩ B q) := by
      ext p; simp [W]
    rw [heq]
    exact Set.Countable.biUnion (Set.to_countable I) (fun q hq => hq)
  have hdiff : (A \ W).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hAsub : A = A ∩ W := (Set.inter_eq_left.mpr hempty).symm
    exact hA (hAsub ▸ hAW)
  obtain ⟨p, hpA, hpW⟩ := hdiff
  refine ⟨p, hpA, fun U hU hpU hcnt => ?_⟩
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU p hpU
  obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show p.1 - ε / 2 < p.1 by linarith)
  obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show p.1 < p.1 + ε / 2 by linarith)
  obtain ⟨q₃, hq₃a, hq₃b⟩ := exists_rat_btwn (show p.2 - ε / 2 < p.2 by linarith)
  obtain ⟨q₄, hq₄a, hq₄b⟩ := exists_rat_btwn (show p.2 < p.2 + ε / 2 by linarith)
  let q : ℚ × ℚ × ℚ × ℚ := (q₁, q₂, q₃, q₄)
  have hpB : p ∈ B q := ⟨⟨hq₁b, hq₂a⟩, ⟨hq₃b, hq₄a⟩⟩
  have hBU : B q ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    rw [Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    rcases hx with ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hqI : q ∈ I := hcnt.mono (Set.inter_subset_inter_right A hBU)
  exact hpW (Set.mem_biUnion hqI hpB)

/-! ### Section 3C: Borel Map from C^∞ Germs at x₀ to PowerSeries ℝ / LaurentSeries ℝ -/

noncomputable def borelPS (x₀ : ℝ) (f : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => iteratedDeriv k f x₀ / (k.factorial : ℝ)

noncomputable def borel (x₀ : ℝ) (f : ℝ → ℝ) : LaurentSeries ℝ :=
  HahnSeries.ofPowerSeries ℤ ℝ (borelPS x₀ f)

lemma borelPS_coeff (x₀ : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    PowerSeries.coeff k (borelPS x₀ f) = iteratedDeriv k f x₀ / (k.factorial : ℝ) := by
  simp [borelPS]

lemma borel_coeff_zero (x₀ : ℝ) (f : ℝ → ℝ) :
    (borel x₀ f).coeff 0 = f x₀ := by
  change (HahnSeries.ofPowerSeries ℤ ℝ (borelPS x₀ f)).coeff ((0 : ℕ) : ℤ) = f x₀
  rw [HahnSeries.ofPowerSeries_apply_coeff, borelPS_coeff]
  simp

lemma iteratedDeriv_const_succ (m : ℕ) (c x₀ : ℝ) :
    iteratedDeriv (m + 1) (fun _ : ℝ => c) x₀ = 0 := by
  rw [iteratedDeriv_succ']
  have hd : deriv (fun _ : ℝ => c) = fun _ => (0 : ℝ) := by ext x; exact deriv_const x c
  rw [hd]
  clear hd
  induction m with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ']
    have hd0 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) := by ext x; exact deriv_const x 0
    rw [hd0]
    exact ih

lemma borel_add {x₀ : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x₀) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x₀) :
    borel x₀ (fun x => f x + g x) = borel x₀ f + borel x₀ g := by
  rw [borel, borel, borel, ← map_add]
  congr 1
  ext k
  rw [map_add, borelPS_coeff, borelPS_coeff, borelPS_coeff]
  have h := iteratedDeriv_add (n := k) (x := x₀)
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (hg.of_le (WithTop.coe_le_coe.mpr le_top))
  change iteratedDeriv k (f + g) x₀ / (k.factorial : ℝ) = _
  rw [h, add_div]

lemma borel_sub {x₀ : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x₀) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x₀) :
    borel x₀ (fun x => f x - g x) = borel x₀ f - borel x₀ g := by
  rw [borel, borel, borel, ← map_sub]
  congr 1
  ext k
  rw [map_sub, borelPS_coeff, borelPS_coeff, borelPS_coeff]
  have h := iteratedDeriv_sub (n := k) (x := x₀)
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (hg.of_le (WithTop.coe_le_coe.mpr le_top))
  change iteratedDeriv k (f - g) x₀ / (k.factorial : ℝ) = _
  rw [h, sub_div]

lemma borelPS_const (x₀ c : ℝ) :
    borelPS x₀ (fun _ => c) = PowerSeries.C c := by
  ext k
  rw [borelPS_coeff, PowerSeries.coeff_C]
  cases k with
  | zero => simp
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m), iteratedDeriv_const_succ, zero_div]

lemma borel_const (x₀ c : ℝ) :
    borel x₀ (fun _ => c) = HahnSeries.C c := by
  rw [borel, borelPS_const]
  ext n
  cases n with
  | ofNat k =>
    change (HahnSeries.ofPowerSeries ℤ ℝ (PowerSeries.C c)).coeff (k : ℤ) = (HahnSeries.C c).coeff (k : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C, HahnSeries.C_apply, HahnSeries.coeff_single]
    by_cases hk : k = 0 <;> simp [hk]
  | negSucc k =>
    change (HahnSeries.embDomain _ _).coeff (Int.negSucc k) = (HahnSeries.C c).coeff (Int.negSucc k)
    rw [HahnSeries.embDomain_of_notMem_range]
    · rw [HahnSeries.C_apply, HahnSeries.coeff_single, if_neg (by omega)]
    · rintro ⟨m, hm⟩
      have : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      have : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
      exact this (hm ▸ ‹(0 : ℤ) ≤ (m : ℤ)›)

lemma borel_const_mul {x₀ c : ℝ} {f : ℝ → ℝ} :
    borel x₀ (fun x => c * f x) = HahnSeries.C c * borel x₀ f := by
  rw [← borel_const x₀ c, borel, borel, borel, ← map_mul]
  congr 1
  ext k
  rw [borelPS_const, PowerSeries.coeff_C_mul, borelPS_coeff, borelPS_coeff]
  change iteratedDeriv k (c • f) x₀ / (k.factorial : ℝ) = _
  rw [iteratedDeriv_const_smul_field, smul_eq_mul, mul_div_assoc]

lemma borel_mul {x₀ : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x₀) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x₀) :
    borel x₀ (fun x => f x * g x) = borel x₀ f * borel x₀ g := by
  rw [borel, borel, borel, ← map_mul]
  congr 1
  ext k
  rw [borelPS_coeff, PowerSeries.coeff_mul]
  have h := iteratedDeriv_mul (n := k) (x := x₀)
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (hg.of_le (WithTop.coe_le_coe.mpr le_top))
  change iteratedDeriv k (f * g) x₀ / (k.factorial : ℝ) = _
  rw [h, Finset.sum_div]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (borelPS x₀ f) * PowerSeries.coeff j (borelPS x₀ g))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [borelPS_coeff, borelPS_coeff]
  have hbin : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfki : ((k - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  field_simp [hfk, hfi, hfki]
  rw [← hbin]
  ring

lemma borel_sum {ι : Type*} {x₀ : ℝ} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (f i) x₀) :
    borel x₀ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, borel x₀ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using borel_const x₀ 0
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (f i) x₀ := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have hsum_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => ∑ i ∈ s, f i x) x₀ :=
      ContDiffAt.sum fun i hi => hfs i hi
    simp_rw [Finset.sum_insert ha]
    rw [borel_add hfa hsum_cd, ih hfs]

lemma borel_deriv_ps (x₀ : ℝ) (f : ℝ → ℝ) :
    PowerSeries.derivative ℝ (borelPS x₀ f) = borelPS x₀ (deriv f) := by
  ext k
  rw [PowerSeries.coeff_derivative, borelPS_coeff, borelPS_coeff, iteratedDeriv_succ']
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp [hk1]
  push_cast
  ring

/-- Rolle's theorem induction: if f is C^∞ at x₀ and vanishes arbitrarily close to x₀ (at x ≠ x₀),
then all iterated derivatives vanish at x₀, hence borel x₀ f = 0. -/
lemma borel_eq_zero_of_seq {x₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x₀)
    (hseq : ∀ ε > 0, ∃ x : ℝ, x ≠ x₀ ∧ |x - x₀| < ε ∧ f x = 0) :
    borel x₀ f = 0 := by
  have hmain : ∀ k : ℕ,
      (∀ ε > 0, ∃ x : ℝ, x ≠ x₀ ∧ |x - x₀| < ε ∧ iteratedDeriv k f x = 0) ∧
      iteratedDeriv k f x₀ = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hseq, ?_⟩
      simp only [iteratedDeriv_zero]
      by_contra hne
      have hpos : 0 < |f x₀| := abs_pos.mpr hne
      have hcont : ContinuousAt f x₀ := hf.continuousAt
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨δ, hδ, hball⟩ := hcont (|f x₀|) hpos
      obtain ⟨x, _, hxd, hfx⟩ := hseq δ hδ
      have hdist : |f x - f x₀| < |f x₀| := hball hxd
      rw [hfx, zero_sub, abs_neg] at hdist
      exact lt_irrefl _ hdist
    | succ k ih =>
      have hcd_k1 : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞) f x₀ :=
        hf.of_le (WithTop.coe_le_coe.mpr le_top)
      have hcd_on : ∃ δ₀ > 0, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) f (Metric.ball x₀ δ₀) := by
        obtain ⟨u, hu, hcu⟩ := hcd_k1.contDiffOn (m := ((k + 1 : ℕ) : ℕ∞)) le_rfl (by simp)
        rw [Metric.mem_nhds_iff] at hu
        obtain ⟨δ₀, hδ₀, hsub⟩ := hu
        exact ⟨δ₀, hδ₀, hcu.mono hsub⟩
      obtain ⟨δ₀, hδ₀, hcu⟩ := hcd_on
      have hiter_cd : ∀ (m : ℕ) (x : ℝ) (g : ℝ → ℝ),
          ContDiffAt ℝ ((m : ℕ) : ℕ∞) g x → ContinuousAt (iteratedDeriv m g) x := by
        intro m
        induction m with
        | zero => intro x g hg; simpa using hg.continuousAt
        | succ m ihm =>
          intro x g hg
          rw [iteratedDeriv_succ']
          apply ihm x (deriv g)
          have heq_d : deriv g = fun t => fderiv ℝ g t (1 : ℝ) := by ext t; rfl
          rw [heq_d]
          have h1 : ContDiffAt ℝ ((m : ℕ) : ℕ∞) (fderiv ℝ g) x :=
            hg.fderiv_right (m := ((m : ℕ) : ℕ∞)) (by norm_cast)
          exact h1.clm_apply contDiffAt_const
      have hseq_succ : ∀ ε > 0, ∃ x : ℝ, x ≠ x₀ ∧ |x - x₀| < ε ∧ iteratedDeriv (k + 1) f x = 0 := by
        intro ε hε
        set r := min ε δ₀
        have hr : 0 < r := lt_min hε hδ₀
        obtain ⟨a, ha_ne, ha_lt, ha_zero⟩ := ih.1 r hr
        have hcont_k : ContinuousOn (iteratedDeriv k f) (Metric.ball x₀ δ₀) := by
          intro x hx
          have hcd_x : ContDiffAt ℝ ((k : ℕ) : ℕ∞) f x :=
            (hcu.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le
              (WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.le_succ k))
          exact (hiter_cd k x f hcd_x).continuousWithinAt
        rcases lt_or_gt_of_ne ha_ne with hlt | hgt
        · have hsub : Set.Icc a x₀ ⊆ Metric.ball x₀ δ₀ := fun t ⟨ht1, ht2⟩ => by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have ha' : -r < a - x₀ := (abs_lt.mp ha_lt).1
            have hr_le : r ≤ δ₀ := min_le_right _ _
            exact ⟨by linarith, by linarith⟩
          obtain ⟨c, ⟨hc1, hc2⟩, hcd⟩ :=
            exists_deriv_eq_zero hlt (hcont_k.mono hsub) (ha_zero.trans ih.2.symm)
          refine ⟨c, hc2.ne, ?_, ?_⟩
          · rw [abs_lt]
            have ha' : -r < a - x₀ := (abs_lt.mp ha_lt).1
            have hr_le : r ≤ ε := min_le_left _ _
            exact ⟨by linarith, by linarith⟩
          · rw [iteratedDeriv_succ]; exact hcd
        · have hsub : Set.Icc x₀ a ⊆ Metric.ball x₀ δ₀ := fun t ⟨ht1, ht2⟩ => by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have ha' : a - x₀ < r := (abs_lt.mp ha_lt).2
            have hr_le : r ≤ δ₀ := min_le_right _ _
            exact ⟨by linarith, by linarith⟩
          obtain ⟨c, ⟨hc1, hc2⟩, hcd⟩ :=
            exists_deriv_eq_zero hgt (hcont_k.mono hsub) (ih.2.trans ha_zero.symm)
          refine ⟨c, hc1.ne', ?_, ?_⟩
          · rw [abs_lt]
            have ha' : a - x₀ < r := (abs_lt.mp ha_lt).2
            have hr_le : r ≤ ε := min_le_left _ _
            exact ⟨by linarith, by linarith⟩
          · rw [iteratedDeriv_succ]; exact hcd
      refine ⟨hseq_succ, ?_⟩
      have hcont_k1 : ContinuousAt (iteratedDeriv (k + 1) f) x₀ :=
        hiter_cd (k + 1) x₀ f hcd_k1
      by_contra hne
      have hpos : 0 < |iteratedDeriv (k + 1) f x₀| := abs_pos.mpr hne
      rw [Metric.continuousAt_iff] at hcont_k1
      obtain ⟨δ, hδ, hball⟩ := hcont_k1 _ hpos
      obtain ⟨x, _, hxd, hfx⟩ := hseq_succ δ hδ
      have hdist : |iteratedDeriv (k + 1) f x - iteratedDeriv (k + 1) f x₀| <
          |iteratedDeriv (k + 1) f x₀| := hball hxd
      rw [hfx, zero_sub, abs_neg] at hdist
      exact lt_irrefl _ hdist
  have hps0 : borelPS x₀ f = 0 := by
    ext k
    rw [borelPS_coeff, (hmain k).2, zero_div, map_zero]
  rw [borel, hps0, map_zero]

/-- If a real-analytic function on all of ℝ has all iterated derivatives 0 at x₀, then it is 0 everywhere. -/
lemma eq_zero_of_analytic_of_borel_zero {x₀ : ℝ} {f : ℝ → ℝ}
    (han : AnalyticOnNhd ℝ f Set.univ) (hb : borel x₀ f = 0) :
    ∀ x : ℝ, f x = 0 := by
  have hiter : ∀ k : ℕ, iteratedDeriv k f x₀ = 0 := by
    intro k
    have hk := congr_arg (fun s : LaurentSeries ℝ => s.coeff (k : ℤ)) hb
    rw [borel, HahnSeries.ofPowerSeries_apply_coeff, borelPS_coeff, HahnSeries.coeff_zero] at hk
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact (div_eq_zero_iff.mp hk).resolve_right hfk
  obtain ⟨p, r, hp⟩ := han x₀ (Set.mem_univ x₀)
  have hterm0 : ∀ (k : ℕ) (v : ℝ), p k (fun _ => v) = 0 := by
    intro k v
    have h1 := hp.factorial_smul v k
    have h2 : iteratedFDeriv ℝ k f x₀ (fun _ => v) = 0 := by
      have hv : (fun _ : Fin k => v) = fun _ => v • (1 : ℝ) := by ext; simp
      rw [hv, ContinuousMultilinearMap.map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv, hiter k,
        smul_zero]
    rw [h2] at h1
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h1' : (k.factorial : ℝ) * p k (fun _ => v) = 0 := by simpa [nsmul_eq_mul] using h1
    exact (mul_eq_zero.mp h1').resolve_left hfk
  have hev : f =ᶠ[nhds x₀] 0 := by
    have hmem : Metric.eball x₀ r ∈ nhds x₀ := Metric.eball_mem_nhds x₀ hp.r_pos
    filter_upwards [hmem] with y hy
    have hy' : y - x₀ ∈ Metric.eball (0 : ℝ) r := by
      simpa [Metric.mem_eball, edist_eq_enorm_sub] using hy
    have hsum := hp.hasSum hy'
    rw [add_sub_cancel] at hsum
    have htsum := hsum.tsum_eq
    simp only [hterm0, tsum_zero] at htsum
    exact htsum.symm
  intro x
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x₀) hev (Set.mem_univ x)

/-- Smooth 2D Implicit Function Theorem for h : ℝ × ℝ → ℝ with h(x₀, y₀) = 0 and ∂_y h(x₀, y₀) ≠ 0. -/
lemma smooth_ift_2d {h hx hy : ℝ → ℝ → ℝ} {x₀ y₀ : ℝ}
    (hcd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => h p.1 p.2))
    (hderiv : HasFDerivAt (fun p : ℝ × ℝ => h p.1 p.2)
      ((hx x₀ y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ + (hy x₀ y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x₀, y₀))
    (h0 : h x₀ y₀ = 0) (hynz : hy x₀ y₀ ≠ 0) :
    ∃ (φ : ℝ → ℝ),
      ContDiffAt ℝ (⊤ : ℕ∞) φ x₀ ∧
      φ x₀ = y₀ ∧
      ∀ᶠ p : ℝ × ℝ in nhds (x₀, y₀), h p.1 p.2 = 0 → φ p.1 = p.2 := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, h p.1 p.2)
  have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ (x₀, y₀) :=
    contDiffAt_fst.prodMk (hcd.contDiffAt)
  let a := hx x₀ y₀
  let b := hy x₀ y₀
  have hb_ne : b ≠ 0 := hynz
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun v => (v.1, a * v.1 + b * v.2)
      invFun := fun w => (w.1, (w.2 - a * w.1) / b)
      left_inv := fun ⟨u, v⟩ => by ext <;> dsimp <;> field_simp [hb_ne] <;> ring
      right_inv := fun ⟨u, w⟩ => by ext <;> dsimp <;> field_simp [hb_ne] <;> ring
      map_add' := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ => by ext <;> dsimp <;> ring
      map_smul' := fun r ⟨u, v⟩ => by ext <;> dsimp <;> ring
      continuous_toFun := continuous_fst.prodMk ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd))
      continuous_invFun := continuous_fst.prodMk (((continuous_snd.sub
        (continuous_const.mul continuous_fst)).div_const b)) }
  have hΦ_fderiv : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x₀, y₀) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, y₀) :=
      hasFDerivAt_fst
    have hprod := h1.prodMk hderiv
    have hLeq : (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((hx x₀ y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ + (hy x₀ y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      ext ⟨u, v⟩ <;> simp [L, a, b]
    rw [hLeq]
    exact hprod
  have hΦ_strict : HasStrictFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x₀, y₀) :=
    hΦ_cd.hasStrictFDerivAt' hΦ_fderiv (by simp)
  let Φinv := hΦ_cd.localInverse hΦ_fderiv (by simp)
  have hΦinv_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φinv (Φ (x₀, y₀)) :=
    hΦ_cd.to_localInverse hΦ_fderiv (by simp)
  have hΦ0 : Φ (x₀, y₀) = (x₀, 0) := by simp [Φ, h0]
  rw [hΦ0] at hΦinv_cd
  let φ : ℝ → ℝ := fun x => (Φinv (x, 0)).2
  have hφ_cd : ContDiffAt ℝ (⊤ : ℕ∞) φ x₀ :=
    contDiffAt_snd.comp x₀ (hΦinv_cd.comp x₀ (contDiffAt_id.prodMk contDiffAt_const))
  have hleft : ∀ᶠ p : ℝ × ℝ in nhds (x₀, y₀), Φinv (Φ p) = p :=
    hΦ_strict.eventually_left_inverse
  have hφ0 : φ x₀ = y₀ := by
    have hself := hleft.self_of_nhds
    rw [hΦ0] at hself
    exact congr_arg Prod.snd hself
  refine ⟨φ, hφ_cd, hφ0, ?_⟩
  filter_upwards [hleft] with p hp hhp
  have hΦp : Φ p = (p.1, 0) := by simp [Φ, hhp]
  rw [hΦp] at hp
  exact congr_arg Prod.snd hp


/-! ### Section 3D: Borel ODE Helpers & Minimal-Degree Algebraic Dependence -/

section BorelODE

lemma contDiffAt_deriv_top {x₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (deriv f) x₀ := by
  have heq : deriv f = fun t => fderiv ℝ f t (1 : ℝ) := by ext t; rfl
  rw [heq]
  exact (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const

lemma borel_congr_nhds {x₀ : ℝ} {f g : ℝ → ℝ} (h : f =ᶠ[nhds x₀] g) :
    borel x₀ f = borel x₀ g := by
  rw [borel, borel]
  congr 1
  ext k
  rw [borelPS_coeff, borelPS_coeff, h.iteratedDeriv_eq k]

lemma laurentDeriv_borel (x₀ : ℝ) (f : ℝ → ℝ) :
    laurentDeriv (borel x₀ f) = borel x₀ (deriv f) := by
  rw [borel, laurentDeriv_ofPowerSeries, borel_deriv_ps, borel]

lemma borel_id_deriv (x₀ : ℝ) :
    laurentDeriv (borel x₀ (fun x => x)) = 1 := by
  rw [laurentDeriv_borel, deriv_id'', borel_const]
  exact map_one _

lemma borel_exp_ne_zero (x₀ : ℝ) (u : ℝ → ℝ) :
    borel x₀ (fun x => Real.exp (u x)) ≠ 0 := by
  intro h0
  have hc := congr_arg (fun s : LaurentSeries ℝ => s.coeff 0) h0
  rw [borel_coeff_zero, HahnSeries.coeff_zero] at hc
  exact (Real.exp_pos (u x₀)).ne' hc

lemma borel_exp_ode {x₀ : ℝ} {u : ℝ → ℝ} (hu : ContDiffAt ℝ (⊤ : ℕ∞) u x₀) :
    laurentDeriv (borel x₀ (fun x => Real.exp (u x))) =
      laurentDeriv (borel x₀ u) * borel x₀ (fun x => Real.exp (u x)) := by
  rw [laurentDeriv_borel, laurentDeriv_borel]
  have hu_cd1 : ContDiffAt ℝ (1 : ℕ∞) u x₀ := hu.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiff_ev : ∀ᶠ x in nhds x₀, DifferentiableAt ℝ u x := by
    filter_upwards [hu_cd1.eventually (by simp)] with x hx
    exact hx.differentiableAt (by simp)
  have hderiv_ev : deriv (fun x => Real.exp (u x)) =ᶠ[nhds x₀] fun x => deriv u x * Real.exp (u x) := by
    filter_upwards [hdiff_ev] with x hx
    have h1 := (hx.hasDerivAt.exp).deriv
    simpa [mul_comm] using h1
  rw [borel_congr_nhds hderiv_ev]
  have hdu : ContDiffAt ℝ (⊤ : ℕ∞) (deriv u) x₀ := contDiffAt_deriv_top hu
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Real.exp (u x)) x₀ :=
    Real.contDiff_exp.contDiffAt.comp x₀ hu
  exact borel_mul hdu hexp

lemma borel_exp_eq_of_borel_eq {x₀ : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiffAt ℝ (⊤ : ℕ∞) u x₀) (hv : ContDiffAt ℝ (⊤ : ℕ∞) v x₀)
    (heq : borel x₀ u = borel x₀ v) :
    borel x₀ (fun x => Real.exp (u x)) = borel x₀ (fun x => Real.exp (v x)) := by
  set eu := borel x₀ (fun x => Real.exp (u x))
  set ev := borel x₀ (fun x => Real.exp (v x))
  have hev : ev ≠ 0 := borel_exp_ne_zero x₀ v
  have hd0 : laurentDeriv (eu / ev) = 0 := by
    rw [laurentDeriv_div hev, borel_exp_ode hu, borel_exp_ode hv, heq]
    field_simp [hev]
    ring
  obtain ⟨c, hc⟩ := (laurentDeriv_eq_zero_iff (eu / ev)).mp hd0
  have heu_eq : eu = HahnSeries.C c * ev := by
    rw [← hc, div_mul_cancel₀ eu hev]
  have hc0 := congr_arg (fun s : LaurentSeries ℝ => s.coeff 0) heu_eq
  rw [laurent_C_mul_coeff, borel_coeff_zero, borel_coeff_zero] at hc0
  have huv0 : u x₀ = v x₀ := by
    have := congr_arg (fun s : LaurentSeries ℝ => s.coeff 0) heq
    simpa [borel_coeff_zero] using this
  rw [huv0] at hc0
  have hc1 : c = 1 := by
    have hne : Real.exp (v x₀) ≠ 0 := (Real.exp_pos _).ne'
    have : (c - 1) * Real.exp (v x₀) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
  rw [heu_eq, hc1, map_one, one_mul]

lemma laurentDeriv_prod_logDeriv {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → LaurentSeries ℝ) (hf : ∀ i ∈ s, f i ≠ 0) :
    laurentDeriv (∏ i ∈ s, f i) / (∏ i ∈ s, f i) = ∑ i ∈ s, laurentDeriv (f i) / f i := by
  induction s using Finset.induction_on with
  | empty => simp [laurentDeriv_one]
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, laurentDeriv_mul, ← ih hfs]
    field_simp [hfa, hprod]

lemma laurent_ofPowerSeries_prod_coeff_zero {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ) :
    (∏ i ∈ s, HahnSeries.ofPowerSeries ℤ ℝ (f i)).coeff 0 =
      ∏ i ∈ s, PowerSeries.coeff 0 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← map_prod, ← map_mul]
    change (HahnSeries.ofPowerSeries ℤ ℝ (f a * ∏ i ∈ s, f i)).coeff ((0 : ℕ) : ℤ) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff]
    have hprod : PowerSeries.coeff 0 (∏ i ∈ s, f i) = (∏ i ∈ s, HahnSeries.ofPowerSeries ℤ ℝ (f i)).coeff 0 := by
      rw [← map_prod]
      change _ = (HahnSeries.ofPowerSeries ℤ ℝ (∏ i ∈ s, f i)).coeff ((0 : ℕ) : ℤ)
      rw [HahnSeries.ofPowerSeries_apply_coeff]
    rw [hprod, ih]

lemma laurent_ofPowerSeries_unit_zpow (u : (PowerSeries ℝ)ˣ) (m : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℝ (u : PowerSeries ℝ)) ^ m =
      HahnSeries.ofPowerSeries ℤ ℝ ((u ^ m : (PowerSeries ℝ)ˣ) : PowerSeries ℝ) := by
  cases m with
  | ofNat k => simp [Int.ofNat_eq_natCast, zpow_natCast, map_pow]
  | negSucc k =>
    simp only [zpow_negSucc]
    rw [inv_eq_of_mul_eq_one_right]
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, map_one]

lemma laurent_zpow_borel_coeff_zero {x₀ : ℝ} {f : ℝ → ℝ} (hf0 : f x₀ ≠ 0) (m : ℤ) :
    ((borel x₀ f) ^ m).coeff 0 = (f x₀) ^ m := by
  have hunit : IsUnit (borelPS x₀ f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, borelPS_coeff]
    simpa using isUnit_iff_ne_zero.mpr hf0
  obtain ⟨u, hu⟩ := hunit
  have hps_eq : borel x₀ f = HahnSeries.ofPowerSeries ℤ ℝ (u : PowerSeries ℝ) := by
    rw [borel, hu]
  rw [hps_eq, laurent_ofPowerSeries_unit_zpow]
  change (HahnSeries.ofPowerSeries ℤ ℝ _).coeff ((0 : ℕ) : ℤ) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
  have hcc : PowerSeries.constantCoeff (u : PowerSeries ℝ) = f x₀ := by
    rw [hu, ← PowerSeries.coeff_zero_eq_constantCoeff, borelPS_coeff]; simp
  have hcc_zpow : PowerSeries.constantCoeff ((u ^ m : (PowerSeries ℝ)ˣ) : PowerSeries ℝ) =
      (PowerSeries.constantCoeff (u : PowerSeries ℝ)) ^ m := by
    cases m with
    | ofNat k => simp [Int.ofNat_eq_natCast, zpow_natCast, map_pow]
    | negSucc k =>
      simp only [zpow_negSucc]
      have h1 : PowerSeries.constantCoeff ((u ^ (k + 1) : (PowerSeries ℝ)ˣ) : PowerSeries ℝ) *
          PowerSeries.constantCoeff (((u ^ (k + 1))⁻¹ : (PowerSeries ℝ)ˣ) : PowerSeries ℝ) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      have h2 : PowerSeries.constantCoeff ((u ^ (k + 1) : (PowerSeries ℝ)ˣ) : PowerSeries ℝ) =
          (PowerSeries.constantCoeff (u : PowerSeries ℝ)) ^ (k + 1) := by
        simp [map_pow]
      rw [h2] at h1
      exact eq_inv_of_mul_eq_one_right h1
  rw [hcc_zpow, hcc]

lemma real_exp_int_mul (m : ℤ) (x : ℝ) : (Real.exp x) ^ m = Real.exp ((m : ℝ) * x) := by
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, ← Real.exp_nat_mul]
  | negSucc k =>
    simp only [zpow_negSucc, Int.cast_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; push_cast; ring

lemma borel_exp_lin_comb {x₀ : ℝ} {s : ℕ} {u : ℝ → ℝ} {w : Fin s → ℝ → ℝ}
    (hu : ContDiffAt ℝ (⊤ : ℕ∞) u x₀)
    (hw : ∀ j, ContDiffAt ℝ (⊤ : ℕ∞) (w j) x₀)
    (m : Fin s → ℤ)
    (hderiv : laurentDeriv (borel x₀ u) =
      ∑ j : Fin s, HahnSeries.C (m j : ℝ) * laurentDeriv (borel x₀ (w j))) :
    borel x₀ (fun x => Real.exp (u x)) =
      HahnSeries.C (Real.exp (u x₀ - ∑ j : Fin s, (m j : ℝ) * w j x₀)) *
        ∏ j : Fin s, (borel x₀ (fun x => Real.exp (w j x))) ^ (m j) := by
  set eu := borel x₀ (fun x => Real.exp (u x))
  let Z : Fin s → LaurentSeries ℝ := fun j => borel x₀ (fun x => Real.exp (w j x))
  have hZ_ne : ∀ j, Z j ≠ 0 := fun j => borel_exp_ne_zero x₀ (w j)
  set P : LaurentSeries ℝ := ∏ j : Fin s, (Z j) ^ (m j)
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hZ_ne j)
  have hdP : laurentDeriv P / P = laurentDeriv (borel x₀ u) := by
    rw [laurentDeriv_prod_logDeriv Finset.univ (fun j => (Z j) ^ (m j))
      (fun j _ => zpow_ne_zero _ (hZ_ne j)), hderiv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [laurentDeriv_zpow (hZ_ne j) (m j), borel_exp_ode (hw j), mul_div_cancel_right₀ _ (hZ_ne j)]
  have hd0 : laurentDeriv (eu / P) = 0 := by
    rw [laurentDeriv_div hP_ne, borel_exp_ode hu, (div_eq_iff hP_ne).mp hdP]
    field_simp [hP_ne]
    ring
  obtain ⟨c, hc⟩ := (laurentDeriv_eq_zero_iff (eu / P)).mp hd0
  have heu_eq : eu = HahnSeries.C c * P := by rw [← hc, div_mul_cancel₀ eu hP_ne]
  have hex_ps : ∀ j : Fin s, ∃ p : PowerSeries ℝ,
      (Z j) ^ (m j) = HahnSeries.ofPowerSeries ℤ ℝ p ∧ PowerSeries.coeff 0 p = (Real.exp (w j x₀)) ^ (m j) := by
    intro j
    have hunit : IsUnit (borelPS x₀ (fun x => Real.exp (w j x))) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, borelPS_coeff]
      simpa using isUnit_iff_ne_zero.mpr (Real.exp_pos (w j x₀)).ne'
    obtain ⟨uj, huj⟩ := hunit
    have hZj : Z j = HahnSeries.ofPowerSeries ℤ ℝ (uj : PowerSeries ℝ) := by
      change borel x₀ (fun x => Real.exp (w j x)) = _
      rw [borel, huj]
    have hpow := hZj ▸ laurent_ofPowerSeries_unit_zpow uj (m j)
    refine ⟨((uj ^ (m j) : (PowerSeries ℝ)ˣ) : PowerSeries ℝ), hpow, ?_⟩
    have h2 := laurent_zpow_borel_coeff_zero (f := fun x => Real.exp (w j x))
      (Real.exp_pos (w j x₀)).ne' (m j)
    rw [← h2]
    change PowerSeries.coeff 0 _ = (Z j ^ m j).coeff 0
    rw [hpow]
    change _ = (HahnSeries.ofPowerSeries ℤ ℝ _).coeff ((0 : ℕ) : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff]
  choose ps hps_eq hps_c0 using hex_ps
  have hP0 : P.coeff 0 = Real.exp (∑ j : Fin s, (m j : ℝ) * w j x₀) := by
    have hPeq : P = ∏ j : Fin s, HahnSeries.ofPowerSeries ℤ ℝ (ps j) :=
      Finset.prod_congr rfl fun j _ => hps_eq j
    rw [hPeq, laurent_ofPowerSeries_prod_coeff_zero, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hps_c0 j, real_exp_int_mul]
  have hc0 := congr_arg (fun f : LaurentSeries ℝ => f.coeff 0) heu_eq
  rw [laurent_C_mul_coeff, borel_coeff_zero, hP0] at hc0
  have hc_val : c = Real.exp (u x₀ - ∑ j : Fin s, (m j : ℝ) * w j x₀) := by
    rw [Real.exp_sub, eq_div_iff (Real.exp_pos _).ne']
    exact hc0.symm
  rw [heu_eq, hc_val]

/-- Minimal total-degree algebraic dependence: a nonzero MvPolynomial relation among `Z : Fin s → L`
implies some coordinate `Z j*` is algebraic over the remaining coordinates. -/
lemma exists_alg_dependent_coord {L : Type*} [Field L] [Algebra ℝ L]
    {s : ℕ} (Z : Fin s → L) (P : MvPolynomial (Fin s) ℝ)
    (hP_ne : P ≠ 0) (hP_zero : MvPolynomial.aeval Z P = 0) :
    ∃ j₀ : Fin s, IsAlgebraic
      (IntermediateField.adjoin ℝ ((fun j : {j : Fin s // j ≠ j₀} => Z j.1) '' Set.univ)) (Z j₀) := by
  classical
  have hex : ∃ d : ℕ, ∃ Q : MvPolynomial (Fin s) ℝ, Q ≠ 0 ∧ Q.totalDegree = d ∧ MvPolynomial.aeval Z Q = 0 :=
    ⟨P.totalDegree, P, hP_ne, rfl, hP_zero⟩
  set dmin := Nat.find hex
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_zero⟩ := Nat.find_spec hex
  have hdmin_pos : 0 < dmin := by
    by_contra h0
    have hd0 : Q.totalDegree = 0 := by omega
    have hQ_C : Q = MvPolynomial.C (Q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    have hc_ne : Q.coeff 0 ≠ 0 := fun hc0 => hQ_ne (by rw [hQ_C, hc0, map_zero])
    rw [hQ_C, MvPolynomial.aeval_C] at hQ_zero
    exact hc_ne ((algebraMap ℝ L).injective (hQ_zero.trans (map_zero _).symm))
  -- Pick a monomial m ∈ Q.support achieving totalDegree dmin ≥ 1!
  have hex_m : ∃ m ∈ Q.support, m.sum (fun _ e => e) = dmin := by
    have hsup : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ_ne
    have htd : Q.totalDegree = Q.support.sup (fun m => m.sum fun _ e => e) := rfl
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup Q.support hsup (fun m => m.sum fun _ e => e)
    exact ⟨m, hm, (hmax.symm.trans hQ_deg)⟩
  obtain ⟨m, hm_sup, hm_deg⟩ := hex_m
  -- Pick j₀ : Fin s with 0 < m j₀
  have hex_j0 : ∃ j₀ : Fin s, 0 < m j₀ := by
    by_contra hall
    push Not at hall
    have hsum0 : m.sum (fun _ e => e) = 0 := by
      rw [Finsupp.sum]
      exact Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
    omega
  obtain ⟨j₀, hmj0⟩ := hex_j0
  refine ⟨j₀, ?_⟩
  let Rest := {j : Fin s // j ≠ j₀}
  let e : Option Rest ≃ Fin s :=
    { toFun := fun o => match o with | none => j₀ | some j => j.1
      invFun := fun j => if h : j = j₀ then none else some ⟨j, h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some j => simp [j.2]
      right_inv := fun j => by
        by_cases h : j = j₀ <;> simp [h] }
  let Krest := IntermediateField.adjoin ℝ ((fun j : Rest => Z j.1) '' Set.univ)
  let Q_opt : MvPolynomial (Option Rest) ℝ := MvPolynomial.rename e.symm Q
  let Q_poly : Polynomial (MvPolynomial Rest ℝ) := MvPolynomial.optionEquivLeft ℝ Rest Q_opt
  let evalRest : MvPolynomial Rest ℝ →+* Krest :=
    (MvPolynomial.aeval (fun j : Rest => (⟨Z j.1, IntermediateField.subset_adjoin ℝ _ ⟨j, Set.mem_univ j, rfl⟩⟩ : Krest))).toRingHom
  let Q_K : Polynomial Krest := Q_poly.map evalRest
  -- Show Q_K evaluates to 0 at Z j₀!
  have hQK_eval : Polynomial.aeval (Z j₀) Q_K = 0 := by
    have hlink : ∀ r : MvPolynomial (Option Rest) ℝ,
        Polynomial.aeval (Z j₀) ((MvPolynomial.optionEquivLeft ℝ Rest r).map evalRest) =
        MvPolynomial.aeval (fun o : Option Rest => Z (e o)) r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simp [evalRest, MvPolynomial.optionEquivLeft_C]
      | add r₁ r₂ ih₁ ih₂ => simp only [map_add, Polynomial.map_add, ih₁, ih₂]
      | mul_X r₁ o ih =>
        simp only [map_mul, Polynomial.map_mul, ih]
        congr 1
        cases o with
        | none => simp [e, MvPolynomial.optionEquivLeft_X_none]
        | some j => simp [e, evalRest, MvPolynomial.optionEquivLeft_X_some]
    rw [show Q_K = (MvPolynomial.optionEquivLeft ℝ Rest Q_opt).map evalRest from rfl, hlink Q_opt]
    rw [show Q_opt = MvPolynomial.rename e.symm Q from rfl, MvPolynomial.aeval_rename]
    have hcomp : (fun o => Z (e o)) ∘ e.symm = Z := by ext j; simp
    rw [hcomp, hQ_zero]
  -- Show Q_K ≠ 0 by inspecting coefficient at k = m j₀ ≥ 1!
  set k := m j₀
  set c_k : MvPolynomial Rest ℝ := Q_poly.coeff k
  have hopt_coeff : ∀ (r : MvPolynomial (Option Rest) ℝ) (d : ℕ) (μ : Rest →₀ ℕ),
      ((MvPolynomial.optionEquivLeft ℝ Rest r).coeff d).coeff μ =
      r.coeff (Finsupp.equivFunOnFinite.symm fun o => match o with | none => d | some j => μ j) := by
    intro r
    induction r using MvPolynomial.induction_on' with
    | monomial ν a =>
      intro d μ
      have hmon : MvPolynomial.optionEquivLeft ℝ Rest (MvPolynomial.monomial ν a) =
          Polynomial.monomial (ν none)
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Rest => ν (some j)) a) := by
        -- Prove via optionEquivLeft on monomials!
        have h1 : MvPolynomial.monomial ν a =
            MvPolynomial.C a * (MvPolynomial.X none) ^ (ν none) *
              ∏ j : Rest, (MvPolynomial.X (some j)) ^ (ν (some j)) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fintype.prod_option, mul_assoc]
        rw [h1, map_mul, map_mul, map_pow, map_prod, MvPolynomial.optionEquivLeft_C,
          MvPolynomial.optionEquivLeft_X_none]
        have hprod : ∏ j : Rest, MvPolynomial.optionEquivLeft ℝ Rest ((MvPolynomial.X (some j)) ^ (ν (some j))) =
            Polynomial.C (∏ j : Rest, (MvPolynomial.X j : MvPolynomial Rest ℝ) ^ (ν (some j))) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [map_pow, MvPolynomial.optionEquivLeft_X_some, ← map_pow]
        rw [hprod, ← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Polynomial.C_mul]
        have hfe : ∀ j : Rest, (Finsupp.equivFunOnFinite.symm fun j' : Rest => ν (some j')) j = ν (some j) :=
          fun _ => rfl
        simp_rw [hfe]
        ring
      rw [hmon, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases hd : ν none = d
      · rw [if_pos hd, MvPolynomial.coeff_monomial]
        by_cases hμ : (Finsupp.equivFunOnFinite.symm fun j : Rest => ν (some j)) = μ
        · have hν : ν = Finsupp.equivFunOnFinite.symm (fun o => match o with | none => d | some j => μ j) := by
            ext o
            cases o with
            | none => exact hd
            | some j =>
              have := congr_arg (fun f : Rest →₀ ℕ => f j) hμ
              exact this
          rw [if_pos hμ, if_pos hν]
        · have hν : ν ≠ Finsupp.equivFunOnFinite.symm (fun o => match o with | none => d | some j => μ j) := by
            intro h; apply hμ; ext j
            have := congr_arg (fun f : Option Rest →₀ ℕ => f (some j)) h
            exact this
          rw [if_neg hμ, if_neg hν]
      · rw [if_neg hd, MvPolynomial.coeff_zero]
        have hν : ν ≠ Finsupp.equivFunOnFinite.symm (fun o => match o with | none => d | some j => μ j) := by
          intro h; apply hd
          exact congr_arg (fun f : Option Rest →₀ ℕ => f none) h
        rw [if_neg hν]
    | add r₁ r₂ ih₁ ih₂ =>
      intro d μ
      simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, ih₁, ih₂]
  have hck_coeff : ∀ μ : Rest →₀ ℕ,
      c_k.coeff μ = Q.coeff (Finsupp.equivFunOnFinite.symm fun j =>
        if h : j = j₀ then k else μ ⟨j, h⟩) := by
    intro μ
    let ν : Option Rest →₀ ℕ := Finsupp.equivFunOnFinite.symm fun o =>
      match o with | none => k | some j => μ j
    have h1 : ((MvPolynomial.optionEquivLeft ℝ Rest Q_opt).coeff k).coeff μ = Q_opt.coeff ν :=
      hopt_coeff Q_opt k μ
    rw [show c_k = (MvPolynomial.optionEquivLeft ℝ Rest Q_opt).coeff k from rfl, h1]
    have h2 : Q_opt.coeff ν = Q.coeff (Finsupp.mapDomain e ν) := by
      have hinv : Q = MvPolynomial.rename e Q_opt := by
        rw [show Q_opt = MvPolynomial.rename e.symm Q from rfl, MvPolynomial.rename_rename]
        have : (e ∘ e.symm) = id := by ext x; simp
        rw [this, MvPolynomial.rename_id]; rfl
      conv_rhs => rw [hinv]
      rw [MvPolynomial.coeff_rename_mapDomain e e.injective]
    rw [h2]
    congr 1
    ext j
    rw [Finsupp.mapDomain_equiv_apply]
    change (match e.symm j with | none => k | some i => μ i) = if h : j = j₀ then k else μ ⟨j, h⟩
    by_cases hj : j = j₀
    · subst hj; simp [e]
    · simp [e, hj]
  -- Evaluate c_k at m|_Rest to prove c_k ≠ 0!
  let mRest : Rest →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : Rest => m j.1)
  have hck_ne : c_k ≠ 0 := by
    intro h0
    have hc := congr_arg (fun r => r.coeff mRest) h0
    rw [hck_coeff, MvPolynomial.coeff_zero] at hc
    have hmeq : (Finsupp.equivFunOnFinite.symm fun j : Fin s => if h : j = j₀ then k else mRest ⟨j, h⟩) = m := by
      ext j
      change (if h : j = j₀ then k else mRest ⟨j, h⟩) = m j
      by_cases hj : j = j₀
      · subst hj; simp [k]
      · simp [hj, mRest]
    rw [hmeq] at hc
    exact (MvPolynomial.mem_support_iff.mp hm_sup) hc
  -- Embed c_k into MvPolynomial (Fin s) ℝ via rename Subtype.val; its totalDegree ≤ dmin - k < dmin!
  set c_full : MvPolynomial (Fin s) ℝ := MvPolynomial.rename Subtype.val c_k
  have hcfull_ne : c_full ≠ 0 := fun h0 =>
    hck_ne (MvPolynomial.rename_injective Subtype.val Subtype.val_injective (by simpa [c_full] using h0))
  have hcfull_deg : c_full.totalDegree < dmin := by
    have hle : c_full.totalDegree ≤ dmin - k := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun n hn => ?_
      have hex_μ : ∃ μ ∈ c_k.support, Finsupp.mapDomain Subtype.val μ = n := by
        rw [show c_full = MvPolynomial.rename Subtype.val c_k from rfl,
          MvPolynomial.support_rename_of_injective Subtype.val_injective] at hn
        rcases Finset.mem_image.mp hn with ⟨μ, hμ, rfl⟩
        exact ⟨μ, hμ, rfl⟩
      rcases hex_μ with ⟨μ, hμ, rfl⟩
      have hμ_Q : (Finsupp.equivFunOnFinite.symm fun j : Fin s => if h : j = j₀ then k else μ ⟨j, h⟩) ∈ Q.support := by
        rw [MvPolynomial.mem_support_iff, ← hck_coeff μ]
        exact MvPolynomial.mem_support_iff.mp hμ
      have hdeg_le : (Finsupp.equivFunOnFinite.symm fun j : Fin s => if h : j = j₀ then k else μ ⟨j, h⟩).sum (fun _ e => e) ≤ dmin := by
        rw [show dmin = Q.totalDegree from hQ_deg.symm, MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin s →₀ ℕ => s.sum fun _ e => e) hμ_Q
      have hsum_eq : (Finsupp.mapDomain Subtype.val μ).sum (fun _ e => e) + k =
          (Finsupp.equivFunOnFinite.symm fun j : Fin s => if h : j = j₀ then k else μ ⟨j, h⟩).sum (fun _ e => e) := by
        rw [Finsupp.sum_mapDomain_index (by simp) (by intros; rfl)]
        rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        have hj0_val : (Finsupp.equivFunOnFinite.symm fun j : Fin s => if h : j = j₀ then k else μ ⟨j, h⟩) j₀ = k := by
          change (if h : j₀ = j₀ then k else _) = k; simp
        rw [hj0_val, add_comm]
        congr 1
        refine Finset.sum_bij (fun (j : Rest) _ => j.1)
          (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => by
            change μ j = (if h : j.1 = j₀ then k else μ ⟨j.1, h⟩)
            simp [j.2])
      omega
    omega
  -- By minimality of dmin, aeval Z c_full ≠ 0, so evalRest c_k ≠ 0, so Q_K ≠ 0!
  have hQK_ne : Q_K ≠ 0 := by
    intro h0
    have hk0 := congr_arg (fun r : Polynomial Krest => r.coeff k) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk0
    have hval0 : MvPolynomial.aeval Z c_full = 0 := by
      have h1 := congr_arg Subtype.val hk0
      have hlink : ∀ r : MvPolynomial Rest ℝ, (evalRest r).1 = MvPolynomial.aeval Z (MvPolynomial.rename Subtype.val r) := by
        intro r
        rw [MvPolynomial.aeval_rename]
        induction r using MvPolynomial.induction_on with
        | C c => simp [evalRest]
        | add p₁ p₂ ih₁ ih₂ =>
          rw [map_add, map_add, AddMemClass.coe_add, ih₁, ih₂]
        | mul_X p₁ j ih =>
          rw [map_mul, map_mul, MulMemClass.coe_mul, ih]
          simp [evalRest]
      rw [show c_full = MvPolynomial.rename Subtype.val c_k from rfl, ← hlink c_k, h1]
      rfl
    exact Nat.find_min hex hcfull_deg ⟨c_full, hcfull_ne, rfl, hval0⟩
  exact ⟨Q_K, hQK_ne, hQK_eval⟩

end BorelODE


/-! ### Section 4: 2D Gaussian Superlevel Uniqueness & Final Assembly -/

section MainProof

lemma exp_neg_quad_tendsto_zero (a b : ℝ) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-(t ^ 2) + a * t + b)) Filter.atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  rw [Filter.tendsto_atBot]
  intro M
  filter_upwards [Filter.eventually_ge_atTop (max (|a| + 1) (|M| + |b| + 1))] with t ht
  have ht1 : |a| + 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : |M| + |b| + 1 ≤ t := le_trans (le_max_right _ _) ht
  have ha : a ≤ |a| := le_abs_self a
  have hb : b ≤ |b| := le_abs_self b
  have hM : -|M| ≤ M := neg_abs_le M
  have ht_pos : 0 ≤ t := by linarith [abs_nonneg a]
  have hsq : t ^ 2 ≥ (|a| + 1) * t := by nlinarith
  nlinarith

lemma gaussian_2d_decay_y (P : Finset (ℝ × ℝ)) (A : ℝ × ℝ → ℝ) (x : ℝ) :
    Filter.Tendsto (fun y : ℝ => Real.exp (-(x ^ 2 + y ^ 2)) *
      ∑ p ∈ P, A p * Real.exp (p.1 * x + p.2 * y)) Filter.atTop (nhds 0) := by
  have heq : (fun y : ℝ => Real.exp (-(x ^ 2 + y ^ 2)) *
      ∑ p ∈ P, A p * Real.exp (p.1 * x + p.2 * y)) =
      fun y => ∑ p ∈ P, A p * Real.exp (-(y ^ 2) + p.2 * y + (p.1 * x - x ^ 2)) := by
    ext y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [heq]
  have h0 : (0 : ℝ) = ∑ _p ∈ P, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_finset_sum P fun p _ => ?_
  simpa using (exp_neg_quad_tendsto_zero p.2 (p.1 * x - x ^ 2)).const_mul (A p)

lemma gaussian_2d_decay_line (P : Finset (ℝ × ℝ)) (A : ℝ × ℝ → ℝ) (y₀ α x₀ : ℝ) :
    Filter.Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 + (y₀ + α * (x - x₀)) ^ 2)) *
      ∑ p ∈ P, A p * Real.exp (p.1 * x + p.2 * (y₀ + α * (x - x₀)))) Filter.atTop (nhds 0) := by
  have heq : (fun x : ℝ => Real.exp (-(x ^ 2 + (y₀ + α * (x - x₀)) ^ 2)) *
      ∑ p ∈ P, A p * Real.exp (p.1 * x + p.2 * (y₀ + α * (x - x₀)))) =
      fun x => ∑ p ∈ P, A p * Real.exp (-(x ^ 2 + (y₀ + α * (x - x₀)) ^ 2) +
        (p.1 * x + p.2 * (y₀ + α * (x - x₀)))) := by
    ext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_left_comm, ← Real.exp_add]
  rw [heq]
  have h0 : (0 : ℝ) = ∑ _p ∈ P, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_finset_sum P fun p _ => ?_
  suffices hterm : Filter.Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 + (y₀ + α * (x - x₀)) ^ 2) +
      (p.1 * x + p.2 * (y₀ + α * (x - x₀))))) Filter.atTop (nhds 0) by
    simpa using hterm.const_mul (A p)
  refine squeeze_zero (fun x => (Real.exp_pos _).le) (fun x => ?_)
    (exp_neg_quad_tendsto_zero p.1 (p.2 ^ 2 / 4))
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ ((y₀ + α * (x - x₀)) - p.2 / 2) ^ 2 := sq_nonneg _
  linarith

lemma analyticOnNhd_exp_sum_quad (P : Finset (ℝ × ℝ)) (A : ℝ × ℝ → ℝ) (y₀ α x₀ : ℝ) :
    AnalyticOnNhd ℝ (fun x : ℝ => Real.exp (x ^ 2 + (y₀ + α * (x - x₀)) ^ 2) -
      ∑ p ∈ P, A p * Real.exp (p.1 * x + p.2 * (y₀ + α * (x - x₀)))) Set.univ := by
  have hlin : AnalyticOnNhd ℝ (fun x : ℝ => y₀ + α * (x - x₀)) Set.univ :=
    analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
  have hq : AnalyticOnNhd ℝ (fun x : ℝ => x ^ 2 + (y₀ + α * (x - x₀)) ^ 2) Set.univ :=
    (analyticOnNhd_id.pow 2).add (hlin.pow 2)
  have h1 : AnalyticOnNhd ℝ (fun x : ℝ => Real.exp (x ^ 2 + (y₀ + α * (x - x₀)) ^ 2)) Set.univ :=
    fun x _ => (hq x (Set.mem_univ x)).rexp
  have h2 : AnalyticOnNhd ℝ (fun x : ℝ => ∑ p ∈ P, A p * Real.exp (p.1 * x + p.2 * (y₀ + α * (x - x₀)))) Set.univ := by
    refine Finset.analyticOnNhd_fun_sum P fun p _ => ?_
    have hexp_arg : AnalyticOnNhd ℝ (fun x : ℝ => p.1 * x + p.2 * (y₀ + α * (x - x₀))) Set.univ :=
      (analyticOnNhd_const.mul analyticOnNhd_id).add (analyticOnNhd_const.mul hlin)
    exact analyticOnNhd_const.mul (fun x _ => (hexp_arg x (Set.mem_univ x)).rexp)
  exact h1.sub h2

/-- Extract a ℚ-basis of the span of a finite family in any ℚ-vector space without
exposing `Module.finBasis` / `Submodule.span` `let`-bindings to downstream `isDefEq`. -/
lemma exists_rat_basis_for_family {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [Fintype ι] (v : ι → M) :
    ∃ (s : ℕ) (b : Fin s → M) (q : ι → Fin s → ℚ),
      LinearIndependent ℚ b ∧
      (∀ j, b j ∈ Submodule.span ℚ (Set.range v)) ∧
      (∀ i, v i = ∑ j, q i j • b j) := by
  let V := Submodule.span ℚ (Set.range v)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range v)
  have : Module.Free ℚ V := Module.Free.of_divisionRing ℚ V
  let b := Module.finBasis ℚ V
  refine ⟨Module.finrank ℚ V, fun j => (b j).1,
    fun i j => b.repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ j,
    b.linearIndependent.map' V.subtype V.ker_subtype,
    fun j => (b j).2,
    fun i => ?_⟩
  have h := congr_arg Subtype.val (b.sum_repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩).symm
  simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] using h

lemma laurent_C_eq_algebraMap (c : ℝ) :
    (HahnSeries.C c : LaurentSeries ℝ) = algebraMap ℝ (LaurentSeries ℝ) c := by
  simp [RingHom.algebraMap_toAlgebra]

lemma adjoin_finset_eq_top {F : Type*} [Field F] [Algebra ℝ F] [DecidableEq F] (S : Finset F) :
    IntermediateField.adjoin ℝ
      ((S.attach.image fun x =>
        (⟨x.1, IntermediateField.subset_adjoin ℝ _ x.2⟩ : IntermediateField.adjoin ℝ (S : Set F)) :
        Finset (IntermediateField.adjoin ℝ (S : Set F))) :
        Set (IntermediateField.adjoin ℝ (S : Set F))) = ⊤ := by
  set L := IntermediateField.adjoin ℝ (S : Set F)
  set SL : Finset L := S.attach.image fun x => ⟨x.1, IntermediateField.subset_adjoin ℝ _ x.2⟩
  rw [eq_top_iff]
  intro a _
  let imgField : IntermediateField ℝ F :=
    { carrier := {f : F | ∃ hf : f ∈ L, (⟨f, hf⟩ : L) ∈ IntermediateField.adjoin ℝ (SL : Set L)}
      mul_mem' := fun {_ _} ⟨hf₁, h₁⟩ ⟨hf₂, h₂⟩ => ⟨L.mul_mem hf₁ hf₂, IntermediateField.mul_mem _ h₁ h₂⟩
      one_mem' := ⟨L.one_mem, IntermediateField.one_mem _⟩
      add_mem' := fun {_ _} ⟨hf₁, h₁⟩ ⟨hf₂, h₂⟩ => ⟨L.add_mem hf₁ hf₂, IntermediateField.add_mem _ h₁ h₂⟩
      zero_mem' := ⟨L.zero_mem, IntermediateField.zero_mem _⟩
      inv_mem' := fun {_} ⟨hf, h⟩ => ⟨L.inv_mem hf, IntermediateField.inv_mem _ h⟩
      algebraMap_mem' := fun c => ⟨L.algebraMap_mem c, IntermediateField.algebraMap_mem _ c⟩ }
  have hle : L ≤ imgField := by
    rw [IntermediateField.adjoin_le_iff]
    intro f hf
    refine ⟨IntermediateField.subset_adjoin ℝ _ hf, IntermediateField.subset_adjoin ℝ _ ?_⟩
    refine Finset.mem_coe.mpr ?_
    dsimp only [SL]
    exact Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩
  exact (hle a.2).2

/-- Abstract differential-field Ax-Schanuel contradiction for the 2D Gaussian proof.
Parameterized over an abstract field `L` so Lean never unfolds `LaurentSeries ℝ` / `HahnSeries`
during `IntermediateField` and `ax_schanuel_dim_le` elaboration. -/
lemma ax_schanuel_gaussian_cases {L : Type*} [Field L] [Algebra ℝ L] [CharZero L] [DecidableEq L]
    (D_L : Derivation ℝ L L)
    (hker_L : ∀ a : L, D_L a = 0 ↔ ∃ c : ℝ, a = algebraMap ℝ L c)
    (s : ℕ) (hs_pos : 0 < s)
    (XL YL QL EQL : L) (WL ZL : Fin s → L)
    (hQL : QL = XL ^ 2 + YL ^ 2)
    (hDXL : D_L XL = 1)
    (hEQL_ne : EQL ≠ 0) (hDEQL : D_L EQL / EQL = D_L QL)
    (hZL_ne : ∀ j : Fin s, ZL j ≠ 0) (hDZL : ∀ j : Fin s, D_L (ZL j) / ZL j = D_L (WL j))
    (hDWL_ind : LinearIndependent ℚ (fun j : Fin s => D_L (WL j)))
    (hDWL_span : ∀ j : Fin s, ∃ u v : ℝ, D_L (WL j) = algebraMap ℝ L u + algebraMap ℝ L v * D_L YL)
    (hS_L : IntermediateField.adjoin ℝ
      ((insert XL (insert YL (Finset.univ.image ZL)) : Finset L) : Set L) = ⊤)
    (j_star : Fin s)
    (hj_alg : IsAlgebraic
      (IntermediateField.adjoin ℝ ((fun i : {i : Fin s // i ≠ j_star} => ZL i.1) '' Set.univ))
      (ZL j_star)) :
    False := by
  classical
  let S_L : Finset L := insert XL (insert YL (Finset.univ.image ZL))
  have halg_all_of_gen : ∀ (S₁ : Finset L),
      (∀ g ∈ S_L, IsAlgebraic (IntermediateField.adjoin ℝ (S₁ : Set L)) g) →
      ∀ a : L, IsAlgebraic (IntermediateField.adjoin ℝ (S₁ : Set L)) a := by
    intro S₁ hS₁_gen
    let K₁ := IntermediateField.adjoin ℝ (S₁ : Set L)
    have hgenK : IntermediateField.adjoin K₁ (S_L : Set L) = ⊤ := by
      rw [eq_top_iff]
      have hle : IntermediateField.adjoin ℝ (S_L : Set L) ≤
          (IntermediateField.adjoin K₁ (S_L : Set L)).restrictScalars ℝ := by
        rw [IntermediateField.adjoin_le_iff]
        exact IntermediateField.subset_adjoin K₁ (S_L : Set L)
      rw [hS_L] at hle
      intro x _; exact hle IntermediateField.mem_top
    haveI : FiniteDimensional K₁ L := finiteDimensional_of_adjoin_algebraic S_L hgenK hS₁_gen
    intro a
    exact (Algebra.IsIntegral.isIntegral a).isAlgebraic
  let Zrest : Finset L := (Finset.univ.erase j_star).image ZL
  have hZrest_card : Zrest.card ≤ s - 1 := by
    calc Zrest.card ≤ (Finset.univ.erase j_star).card := Finset.card_image_le
      _ = s - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hZ_alg_rest : ∀ j : Fin s, IsAlgebraic (IntermediateField.adjoin ℝ (Zrest : Set L)) (ZL j) := by
    intro j
    by_cases hj : j = j_star
    · subst hj
      have hle : IntermediateField.adjoin ℝ ((fun i : {i : Fin s // i ≠ j} => ZL i.1) '' Set.univ) ≤
          IntermediateField.adjoin ℝ (Zrest : Set L) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, _, rfl⟩
        exact IntermediateField.subset_adjoin ℝ _ (Finset.mem_image_of_mem ZL (Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩))
      exact isAlgebraic_of_le hle hj_alg
    · exact ⟨Polynomial.X - Polynomial.C ⟨ZL j, IntermediateField.subset_adjoin ℝ _
        (Finset.mem_image_of_mem ZL (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))⟩,
        Polynomial.X_sub_C_ne_zero _, by simp⟩
  by_cases hQ_dep : D_L QL ∈ Submodule.span ℚ (Set.range fun j : Fin s => D_L (WL j))
  · let S₁ : Finset L := insert XL Zrest
    have hS₁_card : S₁.card ≤ s := by
      calc S₁.card ≤ Zrest.card + 1 := Finset.card_insert_le _ _
        _ ≤ (s - 1) + 1 := by omega
        _ = s := by omega
    have hY_alg : IsAlgebraic (IntermediateField.adjoin ℝ (S₁ : Set L)) YL := by
      let W2L : Submodule ℚ L :=
        { carrier := {f | ∃ α β : ℝ, f = algebraMap ℝ L α + algebraMap ℝ L β * D_L YL}
          add_mem' := fun ⟨α₁, β₁, h₁⟩ ⟨α₂, β₂, h₂⟩ =>
            ⟨α₁ + α₂, β₁ + β₂, by rw [h₁, h₂, map_add, map_add]; ring⟩
          zero_mem' := ⟨0, 0, by simp⟩
          smul_mem' := fun q _ ⟨α, β, h⟩ =>
            ⟨(q : ℝ) * α, (q : ℝ) * β, by
              rw [h, map_mul, map_mul, Rat.smul_def, ← map_ratCast (algebraMap ℝ L) q]; ring⟩ }
      have hspan_le : Submodule.span ℚ (Set.range fun j : Fin s => D_L (WL j)) ≤ W2L := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hDWL_span j
      obtain ⟨α, β, hDQ⟩ := hspan_le hQ_dep
      have hD_comb : D_L (XL ^ 2 + YL ^ 2 - algebraMap ℝ L α * XL - algebraMap ℝ L β * YL) = 0 := by
        rw [map_sub, map_sub, ← hQL, hDQ, D_L.leibniz, D_L.leibniz, D_L.map_algebraMap,
          D_L.map_algebraMap, hDXL]
        simp only [smul_eq_mul]
        ring
      obtain ⟨γ, hγ⟩ := (hker_L _).mp hD_comb
      let K₁ := IntermediateField.adjoin ℝ (S₁ : Set L)
      let xK : K₁ := ⟨XL, IntermediateField.subset_adjoin ℝ _ (Finset.mem_insert_self _ _)⟩
      let QY : Polynomial K₁ :=
        Polynomial.X ^ 2 - Polynomial.C (algebraMap ℝ K₁ β) * Polynomial.X +
          Polynomial.C (xK ^ 2 - algebraMap ℝ K₁ α * xK - algebraMap ℝ K₁ γ)
      refine ⟨QY, ?_, ?_⟩
      · intro h0
        have h2 : QY.coeff 2 = 1 := by
          simp only [QY, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            show (2 : ℕ) = 1 + 1 from rfl, Polynomial.coeff_mul_X, Polynomial.coeff_C]
          simp
        rw [h0, Polynomial.coeff_zero] at h2
        exact zero_ne_one h2
      · simp only [QY, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        have hxK : algebraMap K₁ L xK = XL := rfl
        have haK : algebraMap K₁ L (algebraMap ℝ K₁ α) = algebraMap ℝ L α := rfl
        have hbK : algebraMap K₁ L (algebraMap ℝ K₁ β) = algebraMap ℝ L β := rfl
        have hgK : algebraMap K₁ L (algebraMap ℝ K₁ γ) = algebraMap ℝ L γ := rfl
        rw [hxK, haK, hbK, hgK]
        linear_combination hγ
    have hS₁_alg : ∀ a : L, IsAlgebraic (IntermediateField.adjoin ℝ (S₁ : Set L)) a := by
      apply halg_all_of_gen S₁
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg1
      · exact ⟨Polynomial.X - Polynomial.C ⟨g, IntermediateField.subset_adjoin ℝ _ (Finset.mem_insert_self _ _)⟩,
          Polynomial.X_sub_C_ne_zero _, by simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _⟩
      · rcases Finset.mem_insert.mp hg1 with rfl | hg2
        · exact hY_alg
        · rcases Finset.mem_image.mp hg2 with ⟨j, _, rfl⟩
          have hle : IntermediateField.adjoin ℝ (Zrest : Set L) ≤
              IntermediateField.adjoin ℝ (S₁ : Set L) :=
            IntermediateField.adjoin.mono ℝ _ _ (Finset.coe_subset.mpr (Finset.subset_insert _ _))
          exact isAlgebraic_of_le hle (hZ_alg_rest j)
    have hax := ax_schanuel_dim_le D_L hker_L S_L S₁ hS_L hS₁_alg hs_pos WL ZL hZL_ne hDZL hDWL_ind
    omega
  · let S₁ : Finset L := insert XL (insert YL Zrest)
    have hS₁_card : S₁.card ≤ s + 1 := by
      calc S₁.card ≤ (insert YL Zrest).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Zrest.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ (s - 1) + 1 + 1 := by omega
        _ = s + 1 := by omega
    have hS₁_alg : ∀ a : L, IsAlgebraic (IntermediateField.adjoin ℝ (S₁ : Set L)) a := by
      apply halg_all_of_gen S₁
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg1
      · exact ⟨Polynomial.X - Polynomial.C ⟨g, IntermediateField.subset_adjoin ℝ _ (Finset.mem_insert_self _ _)⟩,
          Polynomial.X_sub_C_ne_zero _, by simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _⟩
      · rcases Finset.mem_insert.mp hg1 with rfl | hg2
        · exact ⟨Polynomial.X - Polynomial.C ⟨g, IntermediateField.subset_adjoin ℝ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩,
            Polynomial.X_sub_C_ne_zero _, by simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _⟩
        · rcases Finset.mem_image.mp hg2 with ⟨j, _, rfl⟩
          have hle : IntermediateField.adjoin ℝ (Zrest : Set L) ≤
              IntermediateField.adjoin ℝ (S₁ : Set L) :=
            IntermediateField.adjoin.mono ℝ _ _ (Finset.coe_subset.mpr
              ((Finset.subset_insert YL Zrest).trans (Finset.subset_insert XL _)))
          exact isAlgebraic_of_le hle (hZ_alg_rest j)
    let yA : Fin (s + 1) → L := Fin.snoc WL QL
    let zA : Fin (s + 1) → L := Fin.snoc ZL EQL
    have hzA_ne : ∀ i : Fin (s + 1), zA i ≠ 0 := fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [zA, Fin.snoc_last]; exact hEQL_ne
      · simp only [zA, Fin.snoc_castSucc]; exact hZL_ne j
    have hDzA : ∀ i : Fin (s + 1), D_L (zA i) / zA i = D_L (yA i) := fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [yA, zA, Fin.snoc_last]; exact hDEQL
      · simp only [yA, zA, Fin.snoc_castSucc]; exact hDZL j
    have hDyA_ind : LinearIndependent ℚ (fun i : Fin (s + 1) => D_L (yA i)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      simp only [yA, Fin.snoc_castSucc, Fin.snoc_last] at hg
      have hglast : g (Fin.last s) = 0 := by
        by_contra hne_last
        apply hQ_dep
        have hsol : D_L QL = ∑ j : Fin s, (-(g (Fin.last s))⁻¹ * g j.castSucc) • D_L (WL j) := by
          have h1 : g (Fin.last s) • D_L QL = -(∑ j : Fin s, g j.castSucc • D_L (WL j)) :=
            eq_neg_of_add_eq_zero_right hg
          have h2 := congr_arg (fun v => (g (Fin.last s))⁻¹ • v) h1
          rw [smul_smul, inv_mul_cancel₀ hne_last, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
          rw [h2]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← neg_smul, smul_smul, neg_mul]
        rw [hsol]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [hglast, zero_smul, add_zero] at hg
      have hcast := (Fintype.linearIndependent_iff.mp hDWL_ind) (fun j => g j.castSucc) hg
      intro i
      refine Fin.lastCases hglast (fun j => hcast j) i
    have hax := ax_schanuel_dim_le D_L hker_L S_L S₁ hS_L hS₁_alg (by omega) yA zA hzA_ne hDzA hDyA_ind
    omega

/-- Second half of the 2D Gaussian proof (separated to keep tactic heartbeats tiny):
given the C^∞ germ φ at x₀ satisfying the Borel zero identities and non-affinity,
apply ax_schanuel_dim_le in Cases A and B to derive False. -/
lemma gaussian_2d_ax_contradiction (P : Finset (ℝ × ℝ)) (A B : ℝ × ℝ → ℝ)
    (x₀ : ℝ) (φ : ℝ → ℝ) (hφ_cd : ContDiffAt ℝ (⊤ : ℕ∞) φ x₀)
    (k : ℕ) (p₀ : ℝ × ℝ) (hp₀P : p₀ ∈ P) (hCp₀ : A p₀ ≠ B p₀)
    (hB_H0 : ∑ p ∈ P, HahnSeries.C (A p - B p) * borel x₀ (fun x => Real.exp (p.1 * x + p.2 * φ x)) = 0)
    (hB_EQ : borel x₀ (fun x => Real.exp (x ^ 2 + φ x ^ 2)) =
      ∑ p ∈ P, HahnSeries.C (A p) * borel x₀ (fun x => Real.exp (p.1 * x + p.2 * φ x)))
    (hY_nonaffine : ∀ α : ℝ, laurentDeriv (borel x₀ φ) ≠ HahnSeries.C α)
    (hDY_eq : laurentDeriv (borel x₀ φ) =
      -(∑ p ∈ P, HahnSeries.C ((A p - B p) * p.1 * p.2 ^ (k - 1)) *
          borel x₀ (fun x => Real.exp (p.1 * x + p.2 * φ x))) /
        (∑ p ∈ P, HahnSeries.C ((A p - B p) * p.2 ^ k) *
          borel x₀ (fun x => Real.exp (p.1 * x + p.2 * φ x)))) :
    False := by
  classical
  let C : ℝ × ℝ → ℝ := fun p => A p - B p
  have hcd_id : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x) x₀ := contDiffAt_id
  have hcd_sq : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ 2) x₀ := hcd_id.pow 2
  have hcd_lin : ∀ p : ℝ × ℝ, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => p.1 * x + p.2 * φ x) x₀ := fun p =>
    (contDiffAt_const.mul hcd_id).add (contDiffAt_const.mul hφ_cd)
  have hcd_q : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => x ^ 2 + φ x ^ 2) x₀ :=
    hcd_sq.add (hφ_cd.pow 2)
  let X : LaurentSeries ℝ := borel x₀ (fun x => x)
  let Y : LaurentSeries ℝ := borel x₀ φ
  let Ep : ℝ × ℝ → LaurentSeries ℝ := fun p => borel x₀ (fun x => Real.exp (p.1 * x + p.2 * φ x))
  let Q : LaurentSeries ℝ := X ^ 2 + Y ^ 2
  let EQ : LaurentSeries ℝ := borel x₀ (fun x => Real.exp (x ^ 2 + φ x ^ 2))
  have hQ_eq : Q = borel x₀ (fun x => x ^ 2 + φ x ^ 2) := by
    have hX2 : X ^ 2 = borel x₀ (fun x => x ^ 2) := by
      change borel x₀ (fun x => x) ^ 2 = _
      rw [sq, ← borel_mul hcd_id hcd_id]; congr 1; ext x; ring
    have hY2 : Y ^ 2 = borel x₀ (fun x => φ x ^ 2) := by
      change borel x₀ φ ^ 2 = _
      rw [sq, ← borel_mul hφ_cd hφ_cd]; congr 1; ext x; ring
    change X ^ 2 + Y ^ 2 = _
    rw [hX2, hY2, ← borel_add hcd_sq (hφ_cd.pow 2)]
  -- Step 8: ℚ-basis of span_ℚ {p.1 • 1 + p.2 • DY | p ∈ P} and clear denominators!
  let dL : P → LaurentSeries ℝ := fun p => HahnSeries.C p.1.1 + HahnSeries.C p.1.2 * laurentDeriv Y
  have hdL_inj : Function.Injective dL := by
    intro p₁ p₂ heq
    by_contra hne_p
    have hdiff : HahnSeries.C (p₁.1.2 - p₂.1.2) * laurentDeriv Y = HahnSeries.C (p₂.1.1 - p₁.1.1) := by
      simp only [dL] at heq
      simp only [map_sub]
      linear_combination heq
    by_cases hv : p₁.1.2 = p₂.1.2
    · rw [hv, sub_self, map_zero, zero_mul] at hdiff
      have hu : p₂.1.1 - p₁.1.1 = 0 := by
        have hc := congr_arg (fun s : LaurentSeries ℝ => s.coeff 0) hdiff
        simpa [HahnSeries.C_apply, HahnSeries.coeff_single_same] using hc.symm
      exact hne_p (Subtype.ext (Prod.ext (by linarith) hv))
    · have hv_ne : p₁.1.2 - p₂.1.2 ≠ 0 := sub_ne_zero.mpr hv
      apply hY_nonaffine ((p₂.1.1 - p₁.1.1) / (p₁.1.2 - p₂.1.2))
      have hC_ne : (HahnSeries.C (p₁.1.2 - p₂.1.2) : LaurentSeries ℝ) ≠ 0 := by
        intro h0
        have hc := congr_arg (fun s : LaurentSeries ℝ => s.coeff 0) h0
        simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
        exact hv_ne hc
      apply mul_left_cancel₀ hC_ne
      rw [hdiff, ← map_mul, mul_div_cancel₀ _ hv_ne]
  have : CharZero (LaurentSeries ℝ) :=
    charZero_of_injective_algebraMap (R := ℝ) (algebraMap ℝ (LaurentSeries ℝ)).injective
  obtain ⟨s, bQ, q_mat, hbQ_ind, hbQ_mem, hq_repr⟩ := exists_rat_basis_for_family dL
  have hbQ_span : ∀ j : Fin s, ∃ u v : ℝ, bQ j = HahnSeries.C u + HahnSeries.C v * laurentDeriv Y := by
    intro j
    let W2 : Submodule ℚ (LaurentSeries ℝ) :=
      { carrier := {f | ∃ u v : ℝ, f = HahnSeries.C u + HahnSeries.C v * laurentDeriv Y}
        add_mem' := fun ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩ =>
          ⟨u₁ + u₂, v₁ + v₂, by rw [h₁, h₂, map_add, map_add]; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        smul_mem' := fun q _ ⟨u, v, h⟩ =>
          ⟨(q : ℝ) * u, (q : ℝ) * v, by
            rw [h, map_mul, map_mul, Rat.smul_def]
            have hq : (q : LaurentSeries ℝ) = HahnSeries.C (q : ℝ) := by
              rw [← map_ratCast (HahnSeries.C : ℝ →+* LaurentSeries ℝ) q]
            rw [hq]; ring⟩ }
    have hle : Submodule.span ℚ (Set.range dL) ≤ W2 := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact ⟨p.1.1, p.1.2, rfl⟩
    exact hle (hbQ_mem j)
  choose u₀ v₀ huv₀ using hbQ_span
  let N : ℕ := ∏ p : P, ∏ j : Fin s, (q_mat p j).den
  have hN_pos : 0 < N := Finset.prod_pos fun p _ => Finset.prod_pos fun j _ => (q_mat p j).pos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let u' : Fin s → ℝ := fun j => (N : ℝ)⁻¹ * u₀ j
  let v' : Fin s → ℝ := fun j => (N : ℝ)⁻¹ * v₀ j
  let w_fn : Fin s → ℝ → ℝ := fun j x => u' j * x + v' j * φ x
  have hw_cd : ∀ j : Fin s, ContDiffAt ℝ (⊤ : ℕ∞) (w_fn j) x₀ := fun j =>
    (contDiffAt_const.mul hcd_id).add (contDiffAt_const.mul hφ_cd)
  let W : Fin s → LaurentSeries ℝ := fun j => borel x₀ (w_fn j)
  let Z : Fin s → LaurentSeries ℝ := fun j => borel x₀ (fun x => Real.exp (w_fn j x))
  have hZ_ne : ∀ j : Fin s, Z j ≠ 0 := fun j => borel_exp_ne_zero x₀ (w_fn j)
  have hDW : ∀ j : Fin s, laurentDeriv (W j) = HahnSeries.C (N : ℝ)⁻¹ * bQ j := by
    intro j
    change laurentDeriv (borel x₀ (fun x => u' j * x + v' j * φ x)) = _
    rw [borel_add (contDiffAt_const.mul hcd_id) (contDiffAt_const.mul hφ_cd),
      borel_const_mul, borel_const_mul, laurentDeriv_add, laurentDeriv_smul, laurentDeriv_smul,
      borel_id_deriv, mul_one, huv₀ j]
    simp only [u', v', map_mul]
    ring
  have hDW_ind : LinearIndependent ℚ (fun j : Fin s => laurentDeriv (W j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : ∑ j : Fin s, g j • bQ j = 0 := by
      have h1 : HahnSeries.C (N : ℝ) * ∑ j : Fin s, g j • laurentDeriv (W j) = 0 := by
        rw [hg, mul_zero]
      rw [Finset.mul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hDW j, Rat.smul_def, Rat.smul_def]
      have hCN : HahnSeries.C (N : ℝ) * HahnSeries.C (N : ℝ)⁻¹ = (1 : LaurentSeries ℝ) := by
        rw [← map_mul, mul_inv_cancel₀ hN_ne, map_one]
      calc (g j : LaurentSeries ℝ) * bQ j
          = (g j : LaurentSeries ℝ) * ((HahnSeries.C (N : ℝ) * HahnSeries.C (N : ℝ)⁻¹) * bQ j) := by
            rw [hCN, one_mul]
        _ = HahnSeries.C (N : ℝ) * ((g j : LaurentSeries ℝ) * (HahnSeries.C (N : ℝ)⁻¹ * bQ j)) := by
            ring
    exact (Fintype.linearIndependent_iff.mp hbQ_ind) g hg0
  have hex_m : ∀ (p : P) (j : Fin s), ∃ m : ℤ, (m : ℝ) = (q_mat p j : ℝ) * (N : ℝ) := by
    intro p j
    have hdvd : (q_mat p j).den ∣ N :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j' : Fin s => (q_mat p j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun p' : P => ∏ j' : Fin s, (q_mat p' j').den) (Finset.mem_univ p))
    rcases hdvd with ⟨r, hr⟩
    refine ⟨(q_mat p j).num * (r : ℤ), ?_⟩
    have hq_eq : (q_mat p j : ℝ) = ((q_mat p j).num : ℝ) / ((q_mat p j).den : ℝ) := Rat.cast_def _
    have hden_ne : ((q_mat p j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q_mat p j).pos.ne'
    rw [hq_eq, hr, Nat.cast_mul]; push_cast; field_simp [hden_ne]
  choose m_int hm_int using hex_m
  have hdL_decomp : ∀ p : P, laurentDeriv (borel x₀ (fun x => p.1.1 * x + p.1.2 * φ x)) =
      ∑ j : Fin s, HahnSeries.C (m_int p j : ℝ) * laurentDeriv (W j) := by
    intro p
    have h1 : laurentDeriv (borel x₀ (fun x => p.1.1 * x + p.1.2 * φ x)) = dL p := by
      rw [borel_add (contDiffAt_const.mul hcd_id) (contDiffAt_const.mul hφ_cd),
        borel_const_mul, borel_const_mul, laurentDeriv_add, laurentDeriv_smul, laurentDeriv_smul,
        borel_id_deriv, mul_one]
    rw [h1, hq_repr p]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hDW j, hm_int p j, map_mul, Rat.smul_def]
    have hq : (q_mat p j : LaurentSeries ℝ) = HahnSeries.C (q_mat p j : ℝ) :=
      (map_ratCast (HahnSeries.C : ℝ →+* LaurentSeries ℝ) (q_mat p j)).symm
    have hCN : HahnSeries.C (N : ℝ) * HahnSeries.C (N : ℝ)⁻¹ = (1 : LaurentSeries ℝ) := by
      rw [← map_mul, mul_inv_cancel₀ hN_ne, map_one]
    rw [hq]
    calc HahnSeries.C (q_mat p j : ℝ) * bQ j
        = HahnSeries.C (q_mat p j : ℝ) * ((HahnSeries.C (N : ℝ) * HahnSeries.C (N : ℝ)⁻¹) * bQ j) := by
          rw [hCN, one_mul]
      _ = HahnSeries.C (q_mat p j : ℝ) * HahnSeries.C (N : ℝ) * (HahnSeries.C (N : ℝ)⁻¹ * bQ j) := by
          ring
  have hm_inj : Function.Injective m_int := by
    intro p₁ p₂ hmeq
    apply hdL_inj
    have h1 := hdL_decomp p₁
    have h2 := hdL_decomp p₂
    rw [hmeq] at h1
    have h3 : laurentDeriv (borel x₀ (fun x => p₁.1.1 * x + p₁.1.2 * φ x)) = dL p₁ := by
      rw [borel_add (contDiffAt_const.mul hcd_id) (contDiffAt_const.mul hφ_cd),
        borel_const_mul, borel_const_mul, laurentDeriv_add, laurentDeriv_smul, laurentDeriv_smul,
        borel_id_deriv, mul_one]
    have h4 : laurentDeriv (borel x₀ (fun x => p₂.1.1 * x + p₂.1.2 * φ x)) = dL p₂ := by
      rw [borel_add (contDiffAt_const.mul hcd_id) (contDiffAt_const.mul hφ_cd),
        borel_const_mul, borel_const_mul, laurentDeriv_add, laurentDeriv_smul, laurentDeriv_smul,
        borel_id_deriv, mul_one]
    rw [← h3, ← h4, h1, h2]
  let c_exp : P → ℝ := fun p =>
    Real.exp ((p.1.1 * x₀ + p.1.2 * φ x₀) - ∑ j : Fin s, (m_int p j : ℝ) * w_fn j x₀)
  have hEp_eq : ∀ p : P, Ep p.1 = HahnSeries.C (c_exp p) * ∏ j : Fin s, (Z j) ^ (m_int p j) :=
    fun p => borel_exp_lin_comb (hcd_lin p.1) hw_cd (m_int p) (hdL_decomp p)
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    have hP_eq : P = {p₀} := by
      ext p
      simp only [Finset.mem_singleton]
      constructor
      · intro hp
        haveI : Subsingleton (Fin s → ℤ) := by rw [hs0]; infer_instance
        haveI : Subsingleton P := hm_inj.subsingleton
        exact congr_arg Subtype.val (Subsingleton.elim (⟨p, hp⟩ : P) ⟨p₀, hp₀P⟩)
      · rintro rfl; exact hp₀P
    rw [hP_eq, Finset.sum_singleton] at hB_H0
    have hCne : (HahnSeries.C (A p₀ - B p₀) : LaurentSeries ℝ) ≠ 0 := by
      intro h
      have hc := congr_arg (fun f : LaurentSeries ℝ => f.coeff 0) h
      simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
      exact hCp₀ (sub_eq_zero.mp hc)
    exact (mul_eq_zero.mp hB_H0).elim hCne (borel_exp_ne_zero x₀ _)
  let genSet : Finset (LaurentSeries ℝ) := insert X (insert Y (Finset.univ.image Z))
  let L_sub : IntermediateField ℝ (LaurentSeries ℝ) := IntermediateField.adjoin ℝ (genSet : Set (LaurentSeries ℝ))
  have hX_mem : X ∈ L_sub := IntermediateField.subset_adjoin ℝ _ (Finset.mem_insert_self _ _)
  have hY_mem : Y ∈ L_sub := IntermediateField.subset_adjoin ℝ _
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hZ_mem : ∀ j : Fin s, Z j ∈ L_sub := fun j =>
    IntermediateField.subset_adjoin ℝ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem Z (Finset.mem_univ j))))
  have hC_mem : ∀ c : ℝ, HahnSeries.C c ∈ L_sub := fun c =>
    (laurent_C_eq_algebraMap c).symm ▸ L_sub.algebraMap_mem c
  have hEp_mem : ∀ p : P, Ep p.1 ∈ L_sub := fun p => by
    rw [hEp_eq p]
    exact L_sub.mul_mem (hC_mem _)
      (L_sub.prod_mem fun j _ => by
        cases hmj : m_int p j with
        | ofNat e =>
          rw [Int.ofNat_eq_natCast, zpow_natCast]
          exact L_sub.pow_mem (hZ_mem j) e
        | negSucc e =>
          rw [zpow_negSucc]
          exact L_sub.inv_mem (pow_mem (hZ_mem j) (e + 1)))
  have hW_mem : ∀ j : Fin s, W j ∈ L_sub := fun j => by
    change borel x₀ (fun x => u' j * x + v' j * φ x) ∈ L_sub
    rw [borel_add (contDiffAt_const.mul hcd_id) (contDiffAt_const.mul hφ_cd),
      borel_const_mul, borel_const_mul]
    exact L_sub.add_mem (L_sub.mul_mem (hC_mem _) hX_mem)
      (L_sub.mul_mem (hC_mem _) hY_mem)
  have hQ_mem : Q ∈ L_sub :=
    L_sub.add_mem (L_sub.pow_mem hX_mem 2) (L_sub.pow_mem hY_mem 2)
  have hEQ_mem : EQ ∈ L_sub := by
    change borel x₀ (fun x => Real.exp (x ^ 2 + φ x ^ 2)) ∈ L_sub
    rw [hB_EQ, ← Finset.sum_attach P]
    exact L_sub.sum_mem fun p _ => L_sub.mul_mem (hC_mem _) (hEp_mem p)
  have hDY_mem : laurentDeriv Y ∈ L_sub := by
    change laurentDeriv (borel x₀ φ) ∈ L_sub
    rw [hDY_eq]
    refine L_sub.div_mem (L_sub.neg_mem ?_) ?_
    · rw [← Finset.sum_attach P]
      exact L_sub.sum_mem fun p _ => L_sub.mul_mem (hC_mem _) (hEp_mem p)
    · rw [← Finset.sum_attach P]
      exact L_sub.sum_mem fun p _ => L_sub.mul_mem (hC_mem _) (hEp_mem p)
  have hL_deriv_closed : ∀ f ∈ L_sub, laurentDeriv f ∈ L_sub := by
    let Dclosed : IntermediateField ℝ (LaurentSeries ℝ) :=
      { carrier := {f ∈ L_sub | laurentDeriv f ∈ L_sub}
        mul_mem' := fun {a b} ⟨ha, hda⟩ ⟨hb, hdb⟩ =>
          ⟨L_sub.mul_mem ha hb, by rw [laurentDeriv_mul]; exact L_sub.add_mem (L_sub.mul_mem hda hb) (L_sub.mul_mem ha hdb)⟩
        one_mem' := ⟨L_sub.one_mem, by rw [laurentDeriv_one]; exact L_sub.zero_mem⟩
        add_mem' := fun {a b} ⟨ha, hda⟩ ⟨hb, hdb⟩ =>
          ⟨L_sub.add_mem ha hb, by rw [laurentDeriv_add]; exact L_sub.add_mem hda hdb⟩
        zero_mem' := ⟨L_sub.zero_mem, by rw [show (0 : LaurentSeries ℝ) = HahnSeries.C 0 from (map_zero _).symm, laurentDeriv_C]; exact L_sub.zero_mem⟩
        inv_mem' := fun {a} ⟨ha, hda⟩ => by
          refine ⟨L_sub.inv_mem ha, ?_⟩
          by_cases ha0 : a = 0
          · subst ha0; rw [inv_zero, show (0 : LaurentSeries ℝ) = HahnSeries.C 0 from (map_zero _).symm, laurentDeriv_C]; exact L_sub.zero_mem
          · rw [laurentDeriv_inv ha0]; exact L_sub.div_mem (L_sub.neg_mem hda) (L_sub.pow_mem ha 2)
        algebraMap_mem' := fun c => ⟨L_sub.algebraMap_mem c, by rw [← laurent_C_eq_algebraMap c, laurentDeriv_C]; exact L_sub.zero_mem⟩ }
    have hle : L_sub ≤ Dclosed := by
      rw [IntermediateField.adjoin_le_iff]
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf1
      · exact ⟨hX_mem, by rw [borel_id_deriv]; exact L_sub.one_mem⟩
      · rcases Finset.mem_insert.mp hf1 with rfl | hf2
        · exact ⟨hY_mem, hDY_mem⟩
        · rcases Finset.mem_image.mp hf2 with ⟨j, _, rfl⟩
          refine ⟨hZ_mem j, ?_⟩
          rw [borel_exp_ode (hw_cd j)]
          have hDWj_mem : laurentDeriv (W j) ∈ L_sub := by
            change laurentDeriv (borel x₀ (fun x => u' j * x + v' j * φ x)) ∈ L_sub
            rw [borel_add (contDiffAt_const.mul hcd_id) (contDiffAt_const.mul hφ_cd),
              borel_const_mul, borel_const_mul, laurentDeriv_add, laurentDeriv_smul,
              laurentDeriv_smul, borel_id_deriv, mul_one]
            exact L_sub.add_mem (hC_mem _) (L_sub.mul_mem (hC_mem _) hDY_mem)
          exact L_sub.mul_mem hDWj_mem (hZ_mem j)
    exact fun f hf => (hle hf).2
  let D_L : Derivation ℝ L_sub L_sub :=
    { toFun := fun a => ⟨laurentDeriv a.1, hL_deriv_closed a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (laurentDeriv_add a.1 b.1)
      map_smul' := fun c a => Subtype.ext (by
        simp only [RingHom.id_apply, SetLike.val_smul]
        rw [Algebra.smul_def, Algebra.smul_def, ← laurent_C_eq_algebraMap c, laurentDeriv_smul])
      leibniz' := fun a b => Subtype.ext (by
        change laurentDeriv (a.1 * b.1) = a.1 * laurentDeriv b.1 + b.1 * laurentDeriv a.1
        rw [laurentDeriv_mul]; ring)
      map_one_eq_zero' := Subtype.ext laurentDeriv_one }
  have hker_L : ∀ a : L_sub, D_L a = 0 ↔ ∃ c : ℝ, a = algebraMap ℝ L_sub c := by
    intro a
    constructor
    · intro ha
      have h0 : laurentDeriv a.1 = 0 := congr_arg Subtype.val ha
      obtain ⟨c, hc⟩ := (laurentDeriv_eq_zero_iff a.1).mp h0
      exact ⟨c, Subtype.ext (by rw [hc, laurent_C_eq_algebraMap c]; rfl)⟩
    · rintro ⟨c, rfl⟩
      exact D_L.map_algebraMap c
  let XL : L_sub := ⟨X, hX_mem⟩
  let YL : L_sub := ⟨Y, hY_mem⟩
  let ZL : Fin s → L_sub := fun j => ⟨Z j, hZ_mem j⟩
  let WL : Fin s → L_sub := fun j => ⟨W j, hW_mem j⟩
  let QL : L_sub := ⟨Q, hQ_mem⟩
  let EQL : L_sub := ⟨EQ, hEQ_mem⟩
  let S_gen : Finset (LaurentSeries ℝ) := insert X (insert Y (Finset.univ.image Z))
  have hS_L : IntermediateField.adjoin ℝ
      ((insert XL (insert YL (Finset.univ.image ZL)) : Finset L_sub) : Set L_sub) = ⊤ := by
    have htop := adjoin_finset_eq_top S_gen
    have hsub : ((S_gen.attach.image fun x =>
        (⟨x.1, IntermediateField.subset_adjoin ℝ _ x.2⟩ : L_sub) : Finset L_sub) : Set L_sub) ⊆
        ((insert XL (insert YL (Finset.univ.image ZL)) : Finset L_sub) : Set L_sub) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨⟨f, hf⟩, _, rfl⟩
      rw [Finset.mem_coe]
      rcases Finset.mem_insert.mp hf with rfl | hf1
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp hf1 with rfl | hf2
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rcases Finset.mem_image.mp hf2 with ⟨j, _, rfl⟩
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ZL (Finset.mem_univ j)))
    exact eq_top_iff.mpr (htop ▸ IntermediateField.adjoin.mono ℝ _ _ hsub)
  set M_shift : ℕ := Finset.univ.sup fun p : P => Finset.univ.sup fun j : Fin s => (m_int p j).natAbs
  let expNat : P → (Fin s →₀ ℕ) := fun p =>
    Finsupp.equivFunOnFinite.symm fun j : Fin s => (m_int p j + (M_shift : ℤ)).toNat
  have hexpNat_cast : ∀ (p : P) (j : Fin s), ((expNat p j : ℕ) : ℤ) = m_int p j + (M_shift : ℤ) := by
    intro p j
    have hle : (m_int p j).natAbs ≤ M_shift :=
      le_trans (Finset.le_sup (f := fun j' => (m_int p j').natAbs) (Finset.mem_univ j))
        (Finset.le_sup (f := fun p' : P => Finset.univ.sup fun j' => (m_int p' j').natAbs) (Finset.mem_univ p))
    have hnn : 0 ≤ m_int p j + (M_shift : ℤ) := by omega
    change (((m_int p j + (M_shift : ℤ)).toNat : ℕ) : ℤ) = m_int p j + (M_shift : ℤ)
    exact Int.toNat_of_nonneg hnn
  have hexpNat_inj : Function.Injective expNat := by
    intro p₁ p₂ heq
    apply hm_inj
    ext j
    have h1 := hexpNat_cast p₁ j
    have h2 := hexpNat_cast p₂ j
    have hj : expNat p₁ j = expNat p₂ j := congr_arg (fun f => f j) heq
    omega
  let R_poly : MvPolynomial (Fin s) ℝ := ∑ p : P, MvPolynomial.monomial (expNat p) (C p.1 * c_exp p)
  have hR_ne : R_poly ≠ 0 := by
    intro h0
    have hc := congr_arg (fun r => r.coeff (expNat ⟨p₀, hp₀P⟩)) h0
    simp only [R_poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hc
    have hsum : ∑ p : P, (if expNat p = expNat ⟨p₀, hp₀P⟩ then C p.1 * c_exp p else 0) =
        C p₀ * c_exp ⟨p₀, hp₀P⟩ := by
      rw [Finset.sum_eq_single ⟨p₀, hp₀P⟩]
      · simp
      · intro p _ hne_p
        rw [if_neg (fun h => hne_p (hexpNat_inj h))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum] at hc
    exact (mul_eq_zero.mp hc).elim (sub_ne_zero.mpr hCp₀) (Real.exp_pos _).ne'
  have hR_zero : MvPolynomial.aeval ZL R_poly = 0 := by
    apply Subtype.ext
    change (MvPolynomial.aeval ZL R_poly).1 = 0
    have heval_L : (MvPolynomial.aeval ZL R_poly).1 =
        (∏ j : Fin s, (Z j) ^ M_shift) * (∑ p ∈ P, HahnSeries.C (C p) * Ep p) := by
      rw [← Finset.sum_attach P, Finset.mul_sum]
      simp only [R_poly, map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [MvPolynomial.aeval_monomial, MulMemClass.coe_mul, hEp_eq p]
      have hprod : (Finsupp.prod (expNat p) fun j e => (ZL j) ^ e).1 =
          (∏ j : Fin s, (Z j) ^ M_shift) * (∏ j : Fin s, (Z j) ^ (m_int p j)) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), SubmonoidClass.coe_finset_prod,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        change (Z j) ^ (expNat p j) = (Z j) ^ M_shift * (Z j) ^ (m_int p j)
        rw [← zpow_natCast (Z j) (expNat p j), ← zpow_natCast (Z j) M_shift,
          ← zpow_add₀ (hZ_ne j), hexpNat_cast p j, add_comm]
      rw [hprod]
      have hcL : (algebraMap ℝ L_sub (C p.1 * c_exp p)).1 = HahnSeries.C (C p.1 * c_exp p) :=
        (laurent_C_eq_algebraMap _).symm
      rw [hcL, map_mul]
      ring
    rw [heval_L, hB_H0, mul_zero]
  obtain ⟨j_star, hj_alg⟩ := exists_alg_dependent_coord ZL R_poly hR_ne hR_zero
  have : CharZero L_sub := charZero_of_injective_algebraMap (R := ℝ) (algebraMap ℝ L_sub).injective
  have hDWL_ind : LinearIndependent ℚ (fun j : Fin s => D_L (WL j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply (Fintype.linearIndependent_iff.mp hDW_ind) g
    have h1 := congr_arg Subtype.val hg
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at h1
    simpa [D_L, WL] using h1
  have hDZL : ∀ j : Fin s, D_L (ZL j) / ZL j = D_L (WL j) := fun j => Subtype.ext (by
    change laurentDeriv (Z j) / Z j = laurentDeriv (W j)
    rw [borel_exp_ode (hw_cd j), mul_div_cancel_right₀ _ (hZ_ne j)])
  have hZL_ne : ∀ j : Fin s, ZL j ≠ 0 := fun j h0 => hZ_ne j (congr_arg Subtype.val h0)
  have hDWL_span : ∀ j : Fin s, ∃ u v : ℝ, D_L (WL j) = algebraMap ℝ L_sub u + algebraMap ℝ L_sub v * D_L YL := by
    intro j
    refine ⟨u' j, v' j, Subtype.ext ?_⟩
    change laurentDeriv (borel x₀ (fun x => u' j * x + v' j * φ x)) =
      algebraMap ℝ (LaurentSeries ℝ) (u' j) + algebraMap ℝ (LaurentSeries ℝ) (v' j) * laurentDeriv Y
    rw [← laurent_C_eq_algebraMap, ← laurent_C_eq_algebraMap,
      borel_add (contDiffAt_const.mul hcd_id) (contDiffAt_const.mul hφ_cd),
      borel_const_mul, borel_const_mul, laurentDeriv_add, laurentDeriv_smul, laurentDeriv_smul,
      borel_id_deriv, mul_one]
  exact ax_schanuel_gaussian_cases D_L hker_L s hs_pos XL YL QL EQL WL ZL
    rfl (Subtype.ext (borel_id_deriv x₀))
    (fun h0 => borel_exp_ne_zero x₀ _ (congr_arg Subtype.val h0))
    (Subtype.ext (by
      change laurentDeriv EQ / EQ = laurentDeriv Q
      rw [hQ_eq, borel_exp_ode hcd_q, mul_div_cancel_right₀ _ (borel_exp_ne_zero x₀ _)]))
    hZL_ne hDZL hDWL_ind hDWL_span hS_L j_star hj_alg

/-- Core 2D theorem: two distinct finite Gaussian sums on ℝ² with the same bandwidth cannot
share the same superlevel set `{F ≥ 1} = {G ≥ 1}` whenever `F(0, 0) > 1`. -/
lemma gaussian_2d_false (P : Finset (ℝ × ℝ)) (A B : ℝ × ℝ → ℝ)
    (hF0 : 1 < Real.exp (-(0 ^ 2 + 0 ^ 2)) * ∑ p ∈ P, A p * Real.exp (p.1 * 0 + p.2 * 0))
    (hset : ∀ x y : ℝ,
      (1 ≤ Real.exp (-(x ^ 2 + y ^ 2)) * ∑ p ∈ P, A p * Real.exp (p.1 * x + p.2 * y)) ↔
      (1 ≤ Real.exp (-(x ^ 2 + y ^ 2)) * ∑ p ∈ P, B p * Real.exp (p.1 * x + p.2 * y)))
    (hne : ∃ p ∈ P, A p ≠ B p) :
    False := by
  classical
  let F : ℝ → ℝ → ℝ := fun x y =>
    Real.exp (-(x ^ 2 + y ^ 2)) * ∑ p ∈ P, A p * Real.exp (p.1 * x + p.2 * y)
  let G : ℝ → ℝ → ℝ := fun x y =>
    Real.exp (-(x ^ 2 + y ^ 2)) * ∑ p ∈ P, B p * Real.exp (p.1 * x + p.2 * y)
  let C : ℝ × ℝ → ℝ := fun p => A p - B p
  let H : ℕ → ℝ → ℝ → ℝ := fun j x y =>
    ∑ p ∈ P, C p * p.2 ^ j * Real.exp (p.1 * x + p.2 * y)
  have hF_cont : Continuous (fun q : ℝ × ℝ => F q.1 q.2) := by
    refine (Real.continuous_exp.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)).neg).mul ?_
    exact continuous_finset_sum P fun p _ =>
      continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
  have hG_cont : Continuous (fun q : ℝ × ℝ => G q.1 q.2) := by
    refine (Real.continuous_exp.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)).neg).mul ?_
    exact continuous_finset_sum P fun p _ =>
      continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
  -- Step 1: δ > 0 with F(x, 0) > 1 on (-δ, δ), and boundary graph y(x) > 0 with F(x, y(x)) = G(x, y(x)) = 1
  have hF0_cont : Continuous (fun x => F x 0) := hF_cont.comp (continuous_id.prodMk continuous_const)
  have hopen : IsOpen {x : ℝ | 1 < F x 0} := isOpen_lt continuous_const hF0_cont
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hopen 0 hF0
  have hFx0 : ∀ x ∈ Set.Ioo (-δ) δ, 1 < F x 0 := fun x hx => by
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hx
  have hex_y : ∀ x ∈ Set.Ioo (-δ) δ, ∃ y : ℝ, 0 < y ∧ F x y = 1 ∧ H 0 x y = 0 := by
    intro x hx
    let Sx : Set ℝ := {y : ℝ | 0 < y ∧ F x y < 1}
    have hSx_ne : Sx.Nonempty := by
      have htend := gaussian_2d_decay_y P A x
      rw [Metric.tendsto_atTop] at htend
      obtain ⟨M, hM⟩ := htend (1 / 2) (by norm_num)
      refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
      have h1 := hM (max M 1) (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_lt] at h1
      linarith
    have hSx_bdd : BddBelow Sx := ⟨0, fun y hy => hy.1.le⟩
    set y := sInf Sx
    have hFy_cont : Continuous (fun t => F x t) := hF_cont.comp (continuous_const.prodMk continuous_id)
    have hGy_cont : Continuous (fun t => G x t) := hG_cont.comp (continuous_const.prodMk continuous_id)
    have hy_pos : 0 < y := by
      have hopen0 : IsOpen {t : ℝ | 1 < F x t} := isOpen_lt continuous_const hFy_cont
      rw [Metric.isOpen_iff] at hopen0
      obtain ⟨r, hr_pos, hr_sub⟩ := hopen0 0 (hFx0 x hx)
      have hle : r ≤ y := le_csInf hSx_ne fun t ht => by
        by_contra hlt
        push Not at hlt
        have h1 : 1 < F x t := hr_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact hlt)
        linarith [ht.2]
      linarith
    -- Every t ∈ (0, y) has F x t ≥ 1; arbitrarily close above y there is t with F x t < 1
    have hFy_ge : 1 ≤ F x y := by
      by_contra hlt
      push Not at hlt
      have hopen1 : IsOpen {t : ℝ | F x t < 1} := isOpen_lt hFy_cont continuous_const
      rw [Metric.isOpen_iff] at hopen1
      obtain ⟨r, hr_pos, hr_sub⟩ := hopen1 y hlt
      set t := max (y / 2) (y - r / 2)
      have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ht_lt : t < y := max_lt (by linarith) (by linarith)
      have ht_ball : t ∈ Metric.ball y r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : y - r / 2 ≤ t := le_max_right _ _
        exact ⟨by linarith, by linarith⟩
      have ht_mem : t ∈ Sx := ⟨ht_pos, hr_sub ht_ball⟩
      exact not_lt.mpr (csInf_le hSx_bdd ht_mem) ht_lt
    have hFy_le : F x y ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hopen1 : IsOpen {t : ℝ | 1 < F x t} := isOpen_lt continuous_const hFy_cont
      rw [Metric.isOpen_iff] at hopen1
      obtain ⟨r, hr_pos, hr_sub⟩ := hopen1 y hgt
      obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hSx_ne (show y < y + r by linarith)
      have ht_ge : y ≤ t := csInf_le hSx_bdd ht_mem
      have h1 : 1 < F x t := hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      linarith [ht_mem.2]
    have hFy_eq : F x y = 1 := le_antisymm hFy_le hFy_ge
    have hGy_ge : 1 ≤ G x y := (hset x y).mp hFy_ge
    have hGy_le : G x y ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hopen1 : IsOpen {t : ℝ | 1 < G x t} := isOpen_lt continuous_const hGy_cont
      rw [Metric.isOpen_iff] at hopen1
      obtain ⟨r, hr_pos, hr_sub⟩ := hopen1 y hgt
      obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hSx_ne (show y < y + r by linarith)
      have ht_ge : y ≤ t := csInf_le hSx_bdd ht_mem
      have h1 : 1 < G x t := hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      have h2 : 1 ≤ F x t := (hset x t).mpr h1.le
      linarith [ht_mem.2]
    have hGy_eq : G x y = 1 := le_antisymm hGy_le hGy_ge
    have hH0 : H 0 x y = 0 := by
      have hdiff : F x y - G x y = 0 := by linarith
      have hfac : F x y - G x y = Real.exp (-(x ^ 2 + y ^ 2)) * H 0 x y := by
        simp only [F, G, H, C, pow_zero, mul_one, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hfac, mul_eq_zero] at hdiff
      exact hdiff.resolve_left (Real.exp_pos _).ne'
    exact ⟨y, hy_pos, hFy_eq, hH0⟩
  choose y_fn hy_pos hFy_eq hHy_eq using hex_y
  -- Step 2: Group P by v = p.2; find v₀ with nonzero coefficient sum in x, exclude finite zero set E!
  set V : Finset ℝ := P.image Prod.snd
  rcases hne with ⟨p₀, hp₀P, hCp₀⟩
  set v₀ := p₀.2
  have hv₀V : v₀ ∈ V := Finset.mem_image_of_mem Prod.snd hp₀P
  set Pv₀ : Finset (ℝ × ℝ) := P.filter (fun p => p.2 = v₀)
  set U₀ : Finset ℝ := Pv₀.image Prod.fst
  let cU₀ : ℝ → ℝ := fun u => if (u, v₀) ∈ P then C (u, v₀) else 0
  have hU₀_ex : ∃ u ∈ U₀, cU₀ u ≠ 0 := by
    refine ⟨p₀.1, Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀P, rfl⟩, rfl⟩, ?_⟩
    have hp0_eq : (p₀.1, v₀) = p₀ := Prod.mk.eta
    simp only [cU₀, hp0_eq, if_pos hp₀P, C]
    exact sub_ne_zero.mpr hCp₀
  have hE_fin : ({x : ℝ | ∑ u ∈ U₀, cU₀ u * Real.exp (u * x) = 0}).Finite :=
    expSum_finite_zeros U₀.card U₀ cU₀ rfl hU₀_ex
  set E : Set ℝ := {x : ℝ | ∑ u ∈ U₀, cU₀ u * Real.exp (u * x) = 0}
  have hex_k : ∀ (x : ℝ) (hx : x ∈ Set.Ioo (-δ) δ \ E), ∃ k ∈ Finset.Icc 1 V.card,
      H (k - 1) x (y_fn x hx.1) = 0 ∧
      H k x (y_fn x hx.1) ≠ 0 := by
    intro x hx_diff
    rcases hx_diff with ⟨hx, hxE⟩
    -- Rewrite H j x y as ∑ v ∈ V, coeff(x, v) * v^j * exp(v * y)
    let coeffV : ℝ → ℝ := fun v => ∑ p ∈ P.filter (fun p => p.2 = v), C p * Real.exp (p.1 * x)
    have hH_rewrite : ∀ j : ℕ, H j x (y_fn x hx) =
        ∑ v ∈ V, coeffV v * v ^ j * Real.exp (v * y_fn x hx) := by
      intro j
      simp only [H]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := V) (fun p hp => Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [coeffV, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpv : p.2 = v := (Finset.mem_filter.mp hp).2
      rw [hpv, Real.exp_add]
      ring
    have hcoeff_v0 : coeffV v₀ ≠ 0 := by
      have heq : coeffV v₀ = ∑ u ∈ U₀, cU₀ u * Real.exp (u * x) := by
        simp only [coeffV, U₀, Pv₀]
        rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ hfst => by
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext hfst (h1.trans h2.symm))]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpP := (Finset.mem_filter.mp hp).1
        have hpv := (Finset.mem_filter.mp hp).2
        simp only [cU₀, ← hpv, Prod.mk.eta, if_pos hpP]
      rw [heq]
      exact hxE
    -- Not all H r x (y_fn x hx) = 0 for r < V.card!
    have hex_nz : ∃ r < V.card, H r x (y_fn x hx) ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 := expSum_deriv_vanish_imp_zero V coeffV (y_fn x hx)
        (fun r hr => by rw [← hH_rewrite r]; exact hall r hr) v₀ hv₀V
      exact hcoeff_v0 h0
    set k := Nat.find hex_nz
    have hk_spec : k < V.card ∧ H k x (y_fn x hx) ≠ 0 := Nat.find_spec hex_nz
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hne0 := hk_spec.2
      rw [hk0] at hne0
      exact hne0 (hHy_eq x hx)
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_spec.1.le⟩, ?_, hk_spec.2⟩
    have hlt : k - 1 < k := by omega
    by_contra hne'
    exact Nat.find_min hex_nz hlt ⟨by omega, hne'⟩
  -- Step 3: Pigeonhole on k ∈ Icc 1 V.card -> uncountable S_k -> condensation point (x₀, y₀)
  have hIoo_uncount : ¬ (Set.Ioo (-δ) δ \ E).Countable := by
    intro hcnt
    have hsub : Set.Ioo (-δ) δ ⊆ (Set.Ioo (-δ) δ \ E) ∪ E := fun x hx =>
      if h : x ∈ E then Or.inr h else Or.inl ⟨hx, h⟩
    have hIoo_cnt : (Set.Ioo (-δ) δ).Countable := (hcnt.union hE_fin.countable).mono hsub
    -- Cantor nested-intervals proof that Set.Ioo (-δ) δ is uncountable (0 extra imports)
    obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hIoo_cnt
    let step : ℕ → ℝ × ℝ := Nat.rec (-δ / 2, δ / 2) fun n ab =>
      let u := (2 * ab.1 + ab.2) / 3
      let v := (ab.1 + 2 * ab.2) / 3
      if f n ≤ u then (v, ab.2) else (ab.1, u)
    let a : ℕ → ℝ := fun n => (step n).1
    let b : ℕ → ℝ := fun n => (step n).2
    have hab_lt : ∀ n, a n < b n := by
      intro n; induction n with
      | zero => change -δ / 2 < δ / 2; linarith
      | succ n ih =>
        dsimp only [a, b, step] at ih ⊢
        split_ifs <;> linarith
    have ha_step : ∀ n, a n ≤ a (n + 1) := fun n => by
      have h := hab_lt n; dsimp only [a, b, step] at h ⊢; split_ifs <;> linarith
    have hb_step : ∀ n, b (n + 1) ≤ b n := fun n => by
      have h := hab_lt n; dsimp only [a, b, step] at h ⊢; split_ifs <;> linarith
    have ha_mono : Monotone a := monotone_nat_of_le_succ ha_step
    have hb_anti : Antitone b := antitone_nat_of_succ_le hb_step
    have hab_all : ∀ m n, a m ≤ b n := fun m n => by
      rcases le_total m n with hmn | hnm
      · exact (ha_mono hmn).trans (hab_lt n).le
      · exact (hab_lt m).le.trans (hb_anti hnm)
    let c : ℝ := sSup (Set.range a)
    have hbdd : BddAbove (Set.range a) := ⟨b 0, by rintro _ ⟨m, rfl⟩; exact hab_all m 0⟩
    have hac : ∀ n, a n ≤ c := fun n => le_csSup hbdd ⟨n, rfl⟩
    have hcb : ∀ n, c ≤ b n := fun n => csSup_le ⟨a 0, ⟨0, rfl⟩⟩ (by rintro _ ⟨m, rfl⟩; exact hab_all m n)
    have hc_mem : c ∈ Set.Ioo (-δ) δ := by
      have h0 : a 0 = -δ / 2 := rfl
      have h1 : b 0 = δ / 2 := rfl
      exact ⟨by linarith [hac 0], by linarith [hcb 0]⟩
    obtain ⟨N, hN⟩ := hf hc_mem
    have hltN := hab_lt N
    have hca := hac (N + 1)
    have hcbN := hcb (N + 1)
    dsimp only [a, b, step] at hltN hca hcbN
    split_ifs at hca hcbN with hle
    · linarith
    · linarith
  let Sk : ℕ → Set ℝ := fun k =>
    {x : ℝ | ∃ hx : x ∈ Set.Ioo (-δ) δ, H (k - 1) x (y_fn x hx) = 0 ∧ H k x (y_fn x hx) ≠ 0}
  have hex_k_unc : ∃ k ∈ Finset.Icc 1 V.card, ¬ (Sk k).Countable := by
    by_contra hall
    push Not at hall
    have hsub : Set.Ioo (-δ) δ \ E ⊆ ⋃ k ∈ (Finset.Icc 1 V.card : Set ℕ), Sk k := by
      intro x hx
      obtain ⟨k, hk, h1, h2⟩ := hex_k x hx
      exact Set.mem_biUnion hk ⟨hx.1, h1, h2⟩
    have hcnt : (⋃ k ∈ (Finset.Icc 1 V.card : Set ℕ), Sk k).Countable :=
      Set.Countable.biUnion (Finset.countable_toSet _) fun k hk => hall k hk
    exact hIoo_uncount (hcnt.mono hsub)
  obtain ⟨k, hk_mem, hSk_unc⟩ := hex_k_unc
  have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
  let Aset : Set (ℝ × ℝ) := {q : ℝ × ℝ | ∃ hx : q.1 ∈ Set.Ioo (-δ) δ,
    q.2 = y_fn q.1 hx ∧ H (k - 1) q.1 q.2 = 0 ∧ H k q.1 q.2 ≠ 0}
  have hA_unc : ¬ Aset.Countable := by
    intro hcnt
    apply hSk_unc
    have hsub : Sk k ⊆ Prod.fst '' Aset := by
      rintro x ⟨hx, h1, h2⟩
      exact ⟨(x, y_fn x hx), ⟨hx, rfl, h1, h2⟩, rfl⟩
    exact (hcnt.image Prod.fst).mono hsub
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀_eq, hHk1_0, hHk_0⟩, hcond⟩ := exists_condensation_point Aset hA_unc
  dsimp only at hy₀_eq hHk1_0 hHk_0
  -- Step 4: Apply smooth_ift_2d to h(x, y) = H (k - 1) x y at (x₀, y₀)!
  let hfn : ℝ → ℝ → ℝ := H (k - 1)
  let hxfn : ℝ → ℝ → ℝ := fun x y => ∑ p ∈ P, C p * p.1 * p.2 ^ (k - 1) * Real.exp (p.1 * x + p.2 * y)
  let hyfn : ℝ → ℝ → ℝ := H k
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => hfn q.1 q.2) := by
    refine ContDiff.sum fun p _ => ?_
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)))
  have hh_fderiv : HasFDerivAt (fun q : ℝ × ℝ => hfn q.1 q.2)
      ((hxfn x₀ y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (hyfn x₀ y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀) := by
    have hsum : HasFDerivAt (fun q : ℝ × ℝ => ∑ p ∈ P, (C p * p.2 ^ (k - 1)) * Real.exp (p.1 * q.1 + p.2 * q.2))
        (∑ p ∈ P, (C p * p.2 ^ (k - 1)) • (Real.exp (p.1 * x₀ + p.2 * y₀) •
          (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) (x₀, y₀) :=
      HasFDerivAt.fun_sum fun p _ => by
        have harg : HasFDerivAt (fun q : ℝ × ℝ => p.1 * q.1 + p.2 * q.2)
            (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀) :=
          (hasFDerivAt_fst.const_mul p.1).add (hasFDerivAt_snd.const_mul p.2)
        exact (harg.exp).const_mul (C p * p.2 ^ (k - 1))
    have hLeq : (hxfn x₀ y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (hyfn x₀ y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        ∑ p ∈ P, (C p * p.2 ^ (k - 1)) • (Real.exp (p.1 * x₀ + p.2 * y₀) •
          (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_sum', Finset.sum_apply, smul_eq_mul]
      change hxfn x₀ y₀ * u + hyfn x₀ y₀ * v =
        ∑ p ∈ P, C p * p.2 ^ (k - 1) * (Real.exp (p.1 * x₀ + p.2 * y₀) * (p.1 * u + p.2 * v))
      simp only [hxfn, hyfn, H]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hkpow : p.2 ^ k = p.2 ^ (k - 1) * p.2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
      rw [hkpow]
      ring
    rw [hLeq]
    exact hsum
  obtain ⟨φ, hφ_cd, hφ0, hφ_ev⟩ := smooth_ift_2d hh_cd hh_fderiv hHk1_0 hHk_0
  have hseq_all : ∀ ε > 0, ∃ x : ℝ, x ≠ x₀ ∧ |x - x₀| < ε ∧
      hfn x (φ x) = 0 ∧ H 0 x (φ x) = 0 ∧ F x (φ x) = 1 := by
    intro ε hε
    rw [eventually_nhds_iff] at hφ_ev
    rcases hφ_ev with ⟨U, hU_imp, hU_open, hU_mem⟩
    let W := U ∩ Metric.ball (x₀, y₀) ε
    have hW_open : IsOpen W := hU_open.inter Metric.isOpen_ball
    have hW_mem : (x₀, y₀) ∈ W := ⟨hU_mem, Metric.mem_ball_self hε⟩
    have hAW_unc : ¬ (Aset ∩ W).Countable := hcond W hW_open hW_mem
    have hdiff_ne : ((Aset ∩ W) \ {(x₀, y₀)}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hAW_unc ((Set.countable_singleton (x₀, y₀)).mono hempty)
    obtain ⟨⟨x, y⟩, ⟨⟨hx, hy_eq, hhxy, _⟩, hxU, hxball⟩, hne_pt⟩ := hdiff_ne
    dsimp only at hy_eq hhxy
    have hx_ne : x ≠ x₀ := by
      intro hxeq
      apply hne_pt
      have hy_eq' : y = y₀ := by
        rw [hy_eq, hy₀_eq]
        congr 1
      exact Prod.ext hxeq hy_eq'
    have hφx : φ x = y := hU_imp (x, y) hxU hhxy
    have hdist : |x - x₀| < ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hxball
      exact hxball.1
    refine ⟨x, hx_ne, hdist, ?_, ?_, ?_⟩
    · rw [hφx]; exact hhxy
    · rw [hφx, hy_eq]; exact hHy_eq x hx
    · rw [hφx, hy_eq]; exact hFy_eq x hx
  -- Step 5: Apply borel_eq_zero_of_seq!
  have hcd_id : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x) x₀ := contDiffAt_id
  have hcd_sq : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ 2) x₀ := hcd_id.pow 2
  have hcd_lin : ∀ p : ℝ × ℝ, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => p.1 * x + p.2 * φ x) x₀ := fun p =>
    (contDiffAt_const.mul hcd_id).add (contDiffAt_const.mul hφ_cd)
  have hcd_exp_lin : ∀ p : ℝ × ℝ, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Real.exp (p.1 * x + p.2 * φ x)) x₀ := fun p =>
    Real.contDiff_exp.contDiffAt.comp x₀ (hcd_lin p)
  have hcd_q : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => x ^ 2 + φ x ^ 2) x₀ :=
    hcd_sq.add (hφ_cd.pow 2)
  have hcd_eq : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Real.exp (x ^ 2 + φ x ^ 2)) x₀ :=
    Real.contDiff_exp.contDiffAt.comp x₀ hcd_q
  let X : LaurentSeries ℝ := borel x₀ (fun x => x)
  let Y : LaurentSeries ℝ := borel x₀ φ
  let Ep : ℝ × ℝ → LaurentSeries ℝ := fun p => borel x₀ (fun x => Real.exp (p.1 * x + p.2 * φ x))
  let Q : LaurentSeries ℝ := X ^ 2 + Y ^ 2
  let EQ : LaurentSeries ℝ := borel x₀ (fun x => Real.exp (x ^ 2 + φ x ^ 2))
  have hQ_eq : Q = borel x₀ (fun x => x ^ 2 + φ x ^ 2) := by
    have hX2 : X ^ 2 = borel x₀ (fun x => x ^ 2) := by
      change borel x₀ (fun x => x) ^ 2 = _
      rw [sq, ← borel_mul hcd_id hcd_id]; congr 1; ext x; ring
    have hY2 : Y ^ 2 = borel x₀ (fun x => φ x ^ 2) := by
      change borel x₀ φ ^ 2 = _
      rw [sq, ← borel_mul hφ_cd hφ_cd]; congr 1; ext x; ring
    change X ^ 2 + Y ^ 2 = _
    rw [hX2, hY2, ← borel_add hcd_sq (hφ_cd.pow 2)]
  have hB_Hk1 : ∑ p ∈ P, HahnSeries.C (C p * p.2 ^ (k - 1)) * Ep p = 0 := by
    have h1 : borel x₀ (fun x => hfn x (φ x)) = 0 := by
      refine borel_eq_zero_of_seq (ContDiffAt.sum fun p _ => contDiffAt_const.mul (hcd_exp_lin p)) ?_
      intro ε hε
      obtain ⟨x, hne, hlt, hh, _, _⟩ := hseq_all ε hε
      exact ⟨x, hne, hlt, hh⟩
    rw [← h1]
    rw [borel_sum P (fun p x => C p * p.2 ^ (k - 1) * Real.exp (p.1 * x + p.2 * φ x))
      (fun p _ => contDiffAt_const.mul (hcd_exp_lin p))]
    refine Finset.sum_congr rfl fun p _ => (borel_const_mul).symm
  have hB_H0 : ∑ p ∈ P, HahnSeries.C (C p) * Ep p = 0 := by
    have h1 : borel x₀ (fun x => H 0 x (φ x)) = 0 := by
      refine borel_eq_zero_of_seq (ContDiffAt.sum fun p _ => contDiffAt_const.mul (hcd_exp_lin p)) ?_
      intro ε hε
      obtain ⟨x, hne, hlt, _, hH, _⟩ := hseq_all ε hε
      exact ⟨x, hne, hlt, hH⟩
    rw [← h1]
    have h0eq : (fun x => H 0 x (φ x)) = fun x => ∑ p ∈ P, C p * Real.exp (p.1 * x + p.2 * φ x) := by
      ext x; simp [H]
    rw [h0eq, borel_sum P (fun p x => C p * Real.exp (p.1 * x + p.2 * φ x))
      (fun p _ => contDiffAt_const.mul (hcd_exp_lin p))]
    refine Finset.sum_congr rfl fun p _ => (borel_const_mul).symm
  have hB_EQ : EQ = ∑ p ∈ P, HahnSeries.C (A p) * Ep p := by
    have h1 : borel x₀ (fun x => Real.exp (x ^ 2 + φ x ^ 2) -
        ∑ p ∈ P, A p * Real.exp (p.1 * x + p.2 * φ x)) = 0 := by
      refine borel_eq_zero_of_seq
        (hcd_eq.sub (ContDiffAt.sum fun p _ => contDiffAt_const.mul (hcd_exp_lin p))) ?_
      intro ε hε
      obtain ⟨x, hne, hlt, _, _, hF⟩ := hseq_all ε hε
      refine ⟨x, hne, hlt, ?_⟩
      have h2 : Real.exp (-(x ^ 2 + φ x ^ 2)) * ∑ p ∈ P, A p * Real.exp (p.1 * x + p.2 * φ x) = 1 := hF
      have h3 := congr_arg (fun t => Real.exp (x ^ 2 + φ x ^ 2) * t) h2
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at h3
      linarith
    rw [borel_sub hcd_eq (ContDiffAt.sum fun p _ => contDiffAt_const.mul (hcd_exp_lin p)),
      borel_sum P (fun p x => A p * Real.exp (p.1 * x + p.2 * φ x))
        (fun p _ => contDiffAt_const.mul (hcd_exp_lin p))] at h1
    rw [sub_eq_zero] at h1
    change borel x₀ (fun x => Real.exp (x ^ 2 + φ x ^ 2)) = _
    rw [h1]
    refine Finset.sum_congr rfl fun p _ => borel_const_mul
  -- Step 6: Rule out affine borel x₀ φ!
  have hY_nonaffine : ∀ α : ℝ, laurentDeriv Y ≠ HahnSeries.C α := by
    intro α hDY
    let ℓ : ℝ → ℝ := fun x => y₀ + α * (x - x₀)
    have hℓ_cd : ContDiffAt ℝ (⊤ : ℕ∞) ℓ x₀ :=
      contDiffAt_const.add (contDiffAt_const.mul (hcd_id.sub contDiffAt_const))
    have hDℓ : laurentDeriv (borel x₀ ℓ) = HahnSeries.C α := by
      rw [laurentDeriv_borel]
      have hd : deriv ℓ = fun _ => α := by
        ext x
        have h1 : HasDerivAt ℓ (0 + α * (1 - 0)) x :=
          (hasDerivAt_const x y₀).add (((hasDerivAt_id x).sub (hasDerivAt_const x x₀)).const_mul α)
        simpa using h1.deriv
      rw [hd, borel_const]
    have hY_eq_ℓ : borel x₀ φ = borel x₀ ℓ := by
      have hd0 : laurentDeriv (borel x₀ φ - borel x₀ ℓ) = 0 := by
        rw [laurentDeriv_sub, hDY, hDℓ, sub_self]
      obtain ⟨c, hc⟩ := (laurentDeriv_eq_zero_iff _).mp hd0
      have hc0 := congr_arg (fun s : LaurentSeries ℝ => s.coeff 0) hc
      rw [HahnSeries.coeff_sub, borel_coeff_zero, borel_coeff_zero, HahnSeries.C_apply,
        HahnSeries.coeff_single_same, hφ0] at hc0
      have hℓ0 : ℓ x₀ = y₀ := by simp [ℓ]
      rw [hℓ0, sub_self] at hc0
      rw [← hc0, map_zero] at hc
      exact sub_eq_zero.mp hc
    have hB_line : borel x₀ (fun x => Real.exp (x ^ 2 + ℓ x ^ 2) -
        ∑ p ∈ P, A p * Real.exp (p.1 * x + p.2 * ℓ x)) = 0 := by
      have hq_eq : borel x₀ (fun x => x ^ 2 + φ x ^ 2) = borel x₀ (fun x => x ^ 2 + ℓ x ^ 2) := by
        rw [borel_add hcd_sq (hφ_cd.pow 2), borel_add hcd_sq (hℓ_cd.pow 2)]
        congr 1
        have h1 : borel x₀ (fun x => φ x ^ 2) = borel x₀ φ * borel x₀ φ := by
          rw [← borel_mul hφ_cd hφ_cd]; congr 1; ext x; ring
        have h2 : borel x₀ (fun x => ℓ x ^ 2) = borel x₀ ℓ * borel x₀ ℓ := by
          rw [← borel_mul hℓ_cd hℓ_cd]; congr 1; ext x; ring
        rw [h1, h2, hY_eq_ℓ]
      have hcd_qℓ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => x ^ 2 + ℓ x ^ 2) x₀ :=
        hcd_sq.add (hℓ_cd.pow 2)
      have hcd_eqℓ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Real.exp (x ^ 2 + ℓ x ^ 2)) x₀ :=
        Real.contDiff_exp.contDiffAt.comp x₀ hcd_qℓ
      have hcd_linℓ : ∀ p : ℝ × ℝ, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => p.1 * x + p.2 * ℓ x) x₀ := fun p =>
        (contDiffAt_const.mul hcd_id).add (contDiffAt_const.mul hℓ_cd)
      have hcd_expℓ : ∀ p : ℝ × ℝ, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Real.exp (p.1 * x + p.2 * ℓ x)) x₀ := fun p =>
        Real.contDiff_exp.contDiffAt.comp x₀ (hcd_linℓ p)
      rw [borel_sub hcd_eqℓ (ContDiffAt.sum fun p _ => contDiffAt_const.mul (hcd_expℓ p)),
        ← borel_exp_eq_of_borel_eq hcd_q hcd_qℓ hq_eq,
        borel_sum P (fun p x => A p * Real.exp (p.1 * x + p.2 * ℓ x))
          (fun p _ => contDiffAt_const.mul (hcd_expℓ p)),
        sub_eq_zero]
      rw [show borel x₀ (fun x => Real.exp (x ^ 2 + φ x ^ 2)) = EQ from rfl, hB_EQ]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [borel_const_mul]
      refine congr_arg (HahnSeries.C (A p) * ·) ?_
      apply borel_exp_eq_of_borel_eq (hcd_lin p) (hcd_linℓ p)
      rw [borel_add (contDiffAt_const.mul hcd_id) (contDiffAt_const.mul hφ_cd),
        borel_add (contDiffAt_const.mul hcd_id) (contDiffAt_const.mul hℓ_cd)]
      simp_rw [borel_const_mul]
      rw [hY_eq_ℓ]
    have hline_all := eq_zero_of_analytic_of_borel_zero (analyticOnNhd_exp_sum_quad P A y₀ α x₀) hB_line
    have hF_one : ∀ x : ℝ, F x (ℓ x) = 1 := by
      intro x
      have hx := sub_eq_zero.mp (hline_all x)
      simp only [F]
      rw [← hx, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have htend0 := gaussian_2d_decay_line P A y₀ α x₀
    have htend1 : Filter.Tendsto (fun x => F x (ℓ x)) Filter.atTop (nhds 1) := by
      simp_rw [hF_one]; exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique htend1 htend0)
  -- Step 7: Express laurentDeriv Y ∈ ℝ(Ep) using laurentDeriv of hB_Hk1 = 0!
  have hDY_num_den :
      (∑ p ∈ P, HahnSeries.C (C p * p.2 ^ k) * Ep p) * laurentDeriv Y =
      -(∑ p ∈ P, HahnSeries.C (C p * p.1 * p.2 ^ (k - 1)) * Ep p) := by
    have h0 := congr_arg laurentDeriv hB_Hk1
    rw [show (0 : LaurentSeries ℝ) = HahnSeries.C (0 : ℝ) from (map_zero _).symm, laurentDeriv_C] at h0
    have hDsum : laurentDeriv (∑ p ∈ P, HahnSeries.C (C p * p.2 ^ (k - 1)) * Ep p) =
        ∑ p ∈ P, HahnSeries.C (C p * p.2 ^ (k - 1)) *
          ((HahnSeries.C p.1 + HahnSeries.C p.2 * laurentDeriv Y) * Ep p) := by
      have hld_sum : ∀ (s : Finset (ℝ × ℝ)) (f : ℝ × ℝ → LaurentSeries ℝ),
          laurentDeriv (∑ p ∈ s, f p) = ∑ p ∈ s, laurentDeriv (f p) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simpa using laurentDeriv_C (0 : ℝ)
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, laurentDeriv_add, ih]
      rw [hld_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [laurentDeriv_smul, borel_exp_ode (hcd_lin p)]
      congr 1
      rw [borel_add (contDiffAt_const.mul hcd_id) (contDiffAt_const.mul hφ_cd),
        borel_const_mul, borel_const_mul, laurentDeriv_add, laurentDeriv_smul, laurentDeriv_smul,
        borel_id_deriv, mul_one]
    rw [hDsum] at h0
    have hsplit : ∑ p ∈ P, HahnSeries.C (C p * p.2 ^ (k - 1)) *
          ((HahnSeries.C p.1 + HahnSeries.C p.2 * laurentDeriv Y) * Ep p) =
        (∑ p ∈ P, HahnSeries.C (C p * p.1 * p.2 ^ (k - 1)) * Ep p) +
        (∑ p ∈ P, HahnSeries.C (C p * p.2 ^ k) * Ep p) * laurentDeriv Y := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hkpow : p.2 ^ k = p.2 ^ (k - 1) * p.2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
      rw [hkpow]
      simp only [map_mul]
      ring
    rw [hsplit] at h0
    linear_combination h0
  have hden_ne : ∑ p ∈ P, HahnSeries.C (C p * p.2 ^ k) * Ep p ≠ 0 := by
    intro h0
    have hc0 := congr_arg (fun s : LaurentSeries ℝ => s.coeff 0) h0
    rw [laurent_coeff_finset_sum, HahnSeries.coeff_zero] at hc0
    have heval : ∑ p ∈ P, (HahnSeries.C (C p * p.2 ^ k) * Ep p).coeff 0 = H k x₀ y₀ := by
      simp only [H]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [laurent_C_mul_coeff, borel_coeff_zero, hφ0]
    rw [heval] at hc0
    exact hHk_0 hc0
  have hDY_eq : laurentDeriv Y =
      -(∑ p ∈ P, HahnSeries.C (C p * p.1 * p.2 ^ (k - 1)) * Ep p) /
        (∑ p ∈ P, HahnSeries.C (C p * p.2 ^ k) * Ep p) := by
    rw [eq_div_iff hden_ne]
    linear_combination hDY_num_den
  exact gaussian_2d_ax_contradiction P A B x₀ φ hφ_cd k p₀ hp₀P hCp₀ hB_H0 hB_EQ hY_nonaffine hDY_eq

/-- Orthonormal pair in EuclideanSpace ℝ (Fin d) (d ≥ 2) spanning a given vector w. -/
lemma exists_orthonormal_pair_spanning {d : ℕ} (hd : 1 < d) (w : EuclideanSpace ℝ (Fin d)) :
    ∃ (e₁ e₂ : EuclideanSpace ℝ (Fin d)) (α : ℝ),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧ w = α • e₁ := by
  let b0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let b1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, hd⟩ (1 : ℝ)
  have hb0_norm : ‖b0‖ = 1 := by simp [b0]
  have hb1_norm : ‖b1‖ = 1 := by simp [b1]
  have hb01_inner : inner ℝ b0 b1 = 0 := by
    simp [b0, b1, EuclideanSpace.inner_single_left]
  by_cases hw : w = 0
  · exact ⟨b0, b1, 0, hb0_norm, hb1_norm, hb01_inner, by simp [hw]⟩
  · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    let e₁ : EuclideanSpace ℝ (Fin d) := (‖w‖⁻¹) • w
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw), inv_mul_cancel₀ hwn]
    have hw_eq : w = ‖w‖ • e₁ := by
      simp only [e₁, smul_smul, mul_inv_cancel₀ hwn, one_smul]
    -- One of b0, b1 is not collinear with e₁ (since b0 ⊥ b1 are unit vectors!)
    have hex_v : ∃ v : EuclideanSpace ℝ (Fin d), v - (inner ℝ e₁ v) • e₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : b0 = (inner ℝ e₁ b0) • e₁ := sub_eq_zero.mp (hall b0)
      have h1 : b1 = (inner ℝ e₁ b1) • e₁ := sub_eq_zero.mp (hall b1)
      have hinner_e1 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
      have h0n : (inner ℝ e₁ b0) ^ 2 = 1 := by
        have := congr_arg (fun x => ‖x‖ ^ 2) h0
        rw [hb0_norm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁_norm] at this
        linarith
      have h1n : (inner ℝ e₁ b1) ^ 2 = 1 := by
        have := congr_arg (fun x => ‖x‖ ^ 2) h1
        rw [hb1_norm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁_norm] at this
        linarith
      have hprod : inner ℝ e₁ b0 * inner ℝ e₁ b1 = 0 := by
        have := hb01_inner
        rw [h0, h1, inner_smul_left, inner_smul_right, hinner_e1] at this
        simpa using this
      rcases mul_eq_zero.mp hprod with h | h
      · rw [h] at h0n; norm_num at h0n
      · rw [h] at h1n; norm_num at h1n
    obtain ⟨v, hv_ne⟩ := hex_v
    let u := v - (inner ℝ e₁ v) • e₁
    have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
    let e₂ : EuclideanSpace ℝ (Fin d) := (‖u‖⁻¹) • u
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hv_ne), inv_mul_cancel₀ hu_ne]
    have he12 : inner ℝ e₁ e₂ = 0 := by
      have hinner_e1 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
      simp only [e₂, u, inner_smul_right, inner_sub_right, hinner_e1, mul_one, sub_self, mul_zero]
    exact ⟨e₁, e₂, ‖w‖, he₁_norm, he₂_norm, he12, hw_eq⟩

end MainProof

end MO145533Proof

theorem OMA.solution : type_of% @OMA.S_mo_145533.main := by
  classical
  intro d n hd hn σ hσ c a b f g hint hset
  by_contra hfg
  have hex_q : ∃ q : EuclideanSpace ℝ (Fin d), f q ≠ g q := by
    by_contra hall; push Not at hall; exact hfg (funext hall)
  obtain ⟨q, hfq_ne⟩ := hex_q
  -- Step 1: Find p with 1 < f p inside interior {x | 1 ≤ f x}!
  obtain ⟨x₀, hx₀⟩ := hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
  obtain ⟨r, hr_pos, hr_sub⟩ := hx₀
  have hex_p : ∃ p : EuclideanSpace ℝ (Fin d), 1 < f p := by
    by_contra hall
    push Not at hall
    -- On ball x₀ r, f x = 1 identically!
    have hball_one : ∀ x ∈ Metric.ball x₀ r, f x = 1 := fun x hx =>
      le_antisymm (hall x) (hr_sub hx)
    -- Restrict to the line t ↦ x₀ + t • b0: analytic on all of ℝ, equals 1 on (-r, r), hence everywhere!
    let b0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have hb0 : ‖b0‖ = 1 := by simp [b0]
    let line_f : ℝ → ℝ := fun t => f (x₀ + t • b0) - 1
    have hline_an : AnalyticOnNhd ℝ line_f Set.univ := by
      have h1 : AnalyticOnNhd ℝ (fun t : ℝ => ∑ i : Fin n, a i *
          Real.exp (-(‖(x₀ + t • b0) - c i‖ ^ 2) / σ ^ 2)) Set.univ := by
        refine Finset.analyticOnNhd_fun_sum Finset.univ fun i _ => ?_
        have hnorm_sq : ∀ t : ℝ, ‖(x₀ + t • b0) - c i‖ ^ 2 =
            t ^ 2 + (2 * inner ℝ (x₀ - c i) b0) * t + ‖x₀ - c i‖ ^ 2 := by
          intro t
          have hsub : (x₀ + t • b0) - c i = (x₀ - c i) + t • b0 := by abel
          rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hb0, mul_one, sq_abs,
            inner_smul_right]
          ring
        simp_rw [hnorm_sq]
        have hpoly : AnalyticOnNhd ℝ (fun t : ℝ =>
            -(t ^ 2 + (2 * inner ℝ (x₀ - c i) b0) * t + ‖x₀ - c i‖ ^ 2) / σ ^ 2) Set.univ :=
          (((analyticOnNhd_id.pow 2).add (analyticOnNhd_const.mul analyticOnNhd_id)).add
            analyticOnNhd_const).neg.div analyticOnNhd_const (fun _ _ => pow_ne_zero 2 hσ.ne')
        exact analyticOnNhd_const.mul (fun t _ => (hpoly t (Set.mem_univ t)).rexp)
      exact h1.sub analyticOnNhd_const
    have hline_ev : line_f =ᶠ[nhds (0 : ℝ)] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hx_ball : x₀ + t • b0 ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hb0, mul_one]
        exact ht
      simp [line_f, hball_one _ hx_ball]
    have hline_all : ∀ t : ℝ, f (x₀ + t • b0) = 1 := fun t =>
      sub_eq_zero.mp (hline_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ 0) hline_ev (Set.mem_univ t))
    -- Yet f (x₀ + t • b0) → 0 as t → +∞!
    have htend0 : Filter.Tendsto (fun t : ℝ => f (x₀ + t • b0)) Filter.atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ _i : Fin n, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum Finset.univ fun i _ => ?_
      have hrewrite : (fun t : ℝ => a i * Real.exp (-(‖(x₀ + t • b0) - c i‖ ^ 2) / σ ^ 2)) =
          fun t => a i * Real.exp (-((t / σ) ^ 2) + (-(2 * inner ℝ (x₀ - c i) b0 / σ)) * (t / σ) +
            (-(‖x₀ - c i‖ ^ 2 / σ ^ 2))) := by
        ext t
        congr 2
        have hsub : (x₀ + t • b0) - c i = (x₀ - c i) + t • b0 := by abel
        rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hb0, mul_one, sq_abs,
          inner_smul_right]
        field_simp [hσ.ne']
        ring
      rw [hrewrite]
      have hdiv_top : Filter.Tendsto (fun t : ℝ => t / σ) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const hσ Filter.tendsto_id
      have ht := ((MO145533Proof.exp_neg_quad_tendsto_zero (-(2 * inner ℝ (x₀ - c i) b0 / σ))
        (-(‖x₀ - c i‖ ^ 2 / σ ^ 2))).comp hdiv_top).const_mul (a i)
      simpa [neg_mul] using ht
    have htend1 : Filter.Tendsto (fun t : ℝ => f (x₀ + t • b0)) Filter.atTop (nhds 1) := by
      simp_rw [hline_all]; exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique htend1 htend0)
  obtain ⟨p, hfp⟩ := hex_p
  -- Step 2: Orthonormal pair e₁, e₂ spanning q - p!
  obtain ⟨e₁, e₂, α_q, he₁, he₂, he12, hqp⟩ :=
    MO145533Proof.exists_orthonormal_pair_spanning hd (q - p)
  -- Expand ‖p + (σ * x) • e₁ + (σ * y) • e₂ - c i‖^2 / σ^2 = x^2 + y^2 - u_i x - v_i y + const_i!
  let u_i : Fin n → ℝ := fun i => 2 * inner ℝ (c i - p) e₁ / σ
  let v_i : Fin n → ℝ := fun i => 2 * inner ℝ (c i - p) e₂ / σ
  let w_i : Fin n → ℝ := fun i => Real.exp (-(‖p - c i‖ ^ 2 / σ ^ 2))
  have hexpand : ∀ (i : Fin n) (x y : ℝ),
      -(‖(p + (σ * x) • e₁ + (σ * y) • e₂) - c i‖ ^ 2) / σ ^ 2 =
      -(x ^ 2 + y ^ 2) + (u_i i * x + v_i i * y) + (-(‖p - c i‖ ^ 2 / σ ^ 2)) := by
    intro i x y
    have hvec : (p + (σ * x) • e₁ + (σ * y) • e₂) - c i =
        (p - c i) + ((σ * x) • e₁ + (σ * y) • e₂) := by abel
    rw [hvec, norm_add_sq_real, norm_add_sq_real]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₁, he₂, mul_one, mul_one,
      sq_abs, sq_abs]
    rw [inner_smul_left, inner_smul_right, he12, mul_zero, mul_zero,
      inner_add_right, inner_smul_right, inner_smul_right]
    have hcp1 : inner ℝ (p - c i) e₁ = -inner ℝ (c i - p) e₁ := by
      rw [← neg_sub (c i) p, inner_neg_left]
    have hcp2 : inner ℝ (p - c i) e₂ = -inner ℝ (c i - p) e₂ := by
      rw [← neg_sub (c i) p, inner_neg_left]
    rw [hcp1, hcp2]
    simp only [u_i, v_i]
    field_simp [hσ.ne']
    ring
  -- Deduplicate pairs (u_i i, v_i i) into P : Finset (ℝ × ℝ)!
  let P : Finset (ℝ × ℝ) := Finset.univ.image (fun i : Fin n => (u_i i, v_i i))
  let A : ℝ × ℝ → ℝ := fun pt => ∑ i ∈ Finset.univ.filter (fun i => (u_i i, v_i i) = pt), a i * w_i i
  let B : ℝ × ℝ → ℝ := fun pt => ∑ i ∈ Finset.univ.filter (fun i => (u_i i, v_i i) = pt), b i * w_i i
  have hF_slice : ∀ x y : ℝ,
      f (p + (σ * x) • e₁ + (σ * y) • e₂) =
      Real.exp (-(x ^ 2 + y ^ 2)) * ∑ pt ∈ P, A pt * Real.exp (pt.1 * x + pt.2 * y) := by
    intro x y
    change ∑ i : Fin n, a i * Real.exp (-(‖(p + (σ * x) • e₁ + (σ * y) • e₂) - c i‖ ^ 2) / σ ^ 2) = _
    rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin n => (u_i i, v_i i)) (t := P)
      (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun pt _ => ?_
    simp only [A, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpt : (u_i i, v_i i) = pt := (Finset.mem_filter.mp hi).2
    have hpt1 : pt.1 = u_i i := (congr_arg Prod.fst hpt).symm
    have hpt2 : pt.2 = v_i i := (congr_arg Prod.snd hpt).symm
    rw [hexpand i x y, Real.exp_add, Real.exp_add, hpt1, hpt2]
    simp only [w_i]
    ring
  have hG_slice : ∀ x y : ℝ,
      g (p + (σ * x) • e₁ + (σ * y) • e₂) =
      Real.exp (-(x ^ 2 + y ^ 2)) * ∑ pt ∈ P, B pt * Real.exp (pt.1 * x + pt.2 * y) := by
    intro x y
    change ∑ i : Fin n, b i * Real.exp (-(‖(p + (σ * x) • e₁ + (σ * y) • e₂) - c i‖ ^ 2) / σ ^ 2) = _
    rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin n => (u_i i, v_i i)) (t := P)
      (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun pt _ => ?_
    simp only [B, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpt : (u_i i, v_i i) = pt := (Finset.mem_filter.mp hi).2
    have hpt1 : pt.1 = u_i i := (congr_arg Prod.fst hpt).symm
    have hpt2 : pt.2 = v_i i := (congr_arg Prod.snd hpt).symm
    rw [hexpand i x y, Real.exp_add, Real.exp_add, hpt1, hpt2]
    simp only [w_i]
    ring
  have hF0 : 1 < Real.exp (-(0 ^ 2 + 0 ^ 2)) * ∑ pt ∈ P, A pt * Real.exp (pt.1 * 0 + pt.2 * 0) := by
    rw [← hF_slice 0 0]
    simpa using hfp
  have hset_2d : ∀ x y : ℝ,
      (1 ≤ Real.exp (-(x ^ 2 + y ^ 2)) * ∑ pt ∈ P, A pt * Real.exp (pt.1 * x + pt.2 * y)) ↔
      (1 ≤ Real.exp (-(x ^ 2 + y ^ 2)) * ∑ pt ∈ P, B pt * Real.exp (pt.1 * x + pt.2 * y)) := by
    intro x y
    rw [← hF_slice x y, ← hG_slice x y]
    have h := Set.ext_iff.mp hset (p + (σ * x) • e₁ + (σ * y) • e₂)
    exact h
  have hne_AB : ∃ pt ∈ P, A pt ≠ B pt := by
    by_contra hall
    push Not at hall
    apply hfq_ne
    have hq_eq : q = p + (σ * (α_q / σ)) • e₁ + (σ * 0) • e₂ := by
      rw [mul_div_cancel₀ _ hσ.ne', mul_zero, zero_smul, add_zero, ← hqp]
      abel
    rw [hq_eq, hF_slice, hG_slice]
    congr 1
    refine Finset.sum_congr rfl fun pt hpt => ?_
    rw [hall pt hpt]
  exact MO145533Proof.gaussian_2d_false P A B hF0 hset_2d hne_AB

