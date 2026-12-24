import OMAStatements.S_mo_285462
import Mathlib

/-!
# Proof of mo-285462: Criterion for constancy in Mazur's Eisenstein ideal paper

We answer the question affirmatively: for every positive integer `N`, every odd prime `p` not
dividing `N`, and every etale admissible `p`-group `G` over `Spec(Z[1/N])`, if `phi_l` acts
trivially on `G` for all primes `l` with `l` not congruent to `1` mod `p` and `l` not dividing
`N * p`, then `G` is constant over `Spec(Z[1/N])`.

## Proof outline
1. Using Dirichlet's theorem on primes in arithmetic progression, choose a prime `l > N * p` with
   `l ≡ -1 (mod p)`. Since `p` is odd, `l` is not congruent to `1 (mod p)`, so `phi_l` acts
   trivially on `G(F_l^alg)` and hence on every successive admissible quotient `Q_j(F_l^alg)`.
   Because `l ≠ p` and `l` is not congruent to `1 (mod p)`, `F_l^alg` contains a primitive `p`-th
   root of unity not fixed by `phi_l`, eliminating all `mu_p` factors. Thus every quotient `Q_j`
   is constant `Z/pZ`.
2. Over `Q^alg`, the admissible filtration gives a `Gal(Q^alg / Q)`-equivariant subnormal series
   of `G(Q^alg)` of length `r` whose successive quotients are isomorphic to `Z/pZ` with trivial
   Galois action. By induction on `r`, the image of `Gal(Q^alg / Q)` in `Aut(G(Q^alg))` has
   `p`-power order, so every `Gal(Q^alg / Q)`-orbit on `G(Q^alg)` has `p`-power size.
3. Writing `G = Spec(A)` with `A` finite flat etale over `R = Z[1/N]`, the generic fiber algebra
   `Q ⊗_R A` decomposes as a finite product of finite separable extensions `K_i / Q`. Each
   `[K_i : Q]` equals a `Gal(Q^alg / Q)`-orbit size on `G(Q^alg)`, hence is a power of `p`. For
   every sufficiently large prime `l` not congruent to `1 (mod p)`, triviality of `phi_l` on
   `G(F_l^alg)` forces a primitive minimal polynomial of `K_i` to split into `[K_i : Q]` distinct
   linear factors over `F_l`, yielding `[K_i : Q]` distinct prime ideals of `O_{K_i}` of norm `l`
   via Kummer-Dedekind. Comparing the resulting Euler-product lower bound against Dirichlet's
   theorem on primes in the `p - 2` invertible classes `a ≠ 1 (mod p)` and the simple pole of the
   Dedekind zeta function `zeta_{K_i}(s)` at `s = 1` gives `[K_i : Q] * (p - 2) ≤ p - 1`, which
   contradicts `[K_i : Q] ≥ p` for `p ≥ 3`. Hence `[K_i : Q] = 1` for all `i`.
4. By integral closure of the PID `R = Z[1/N]` in `Q`, the isomorphism `Q ⊗_R A ≃ (I → Q)`
   restricts to an `R`-algebra map `A → (I → R)`. Comparing trace discriminants in `Q` and modulo
   every maximal ideal of `R` (using fiberwise etaleness) shows this map is an `R`-algebra
   isomorphism. Reindexing `I` by the finite commutative group `Gamma = G(S)` and matching
   complete orthogonal systems of idempotents in `Gamma(T, top)` with `LocallyConstant T Gamma`
   proves that `G` is constant over `Spec(Z[1/N])`.
-/

namespace OMA.P_mo_285462

open AlgebraicGeometry CategoryTheory Filter NumberField Polynomial Topology
open scoped CategoryTheory.MonObj TensorProduct

open OMA.S_mo_285462

/-! ### Section 1: Analytic exclusion of number fields of degree `≥ p` -/

/-- Prime-only von Mangoldt weight in a residue class `a (mod p)`. -/
private noncomputable def primeLogClass {p : ℕ} (a : ZMod p) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod p) = a then Real.log n else 0

/-- Prime indicator in a residue class `a (mod p)`. -/
private def primeIndClass {p : ℕ} (a : ZMod p) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod p) = a then 1 else 0

private lemma primeLogClass_nonneg {p : ℕ} (a : ZMod p) (n : ℕ) :
    0 ≤ primeLogClass a n := by
  unfold primeLogClass
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.1.one_le)
  · exact le_rfl

private lemma primeIndClass_nonneg {p : ℕ} (a : ZMod p) (n : ℕ) :
    0 ≤ primeIndClass a n := by
  unfold primeIndClass
  split_ifs <;> positivity

private lemma primeLogClass_series_lower_bound {p : ℕ} (hp : p.Prime) {a : ZMod p}
    (ha : a ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, t ∈ Set.Ioc 1 2 →
      ((p - 1 : ℕ) : ℝ)⁻¹ / (t - 1) - C ≤
        ∑' n : ℕ, primeLogClass a n / (n : ℝ) ^ t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hau : IsUnit a := isUnit_iff_ne_zero.mpr ha
  obtain ⟨C₁, hC₁⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound hau
  have hnp := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  let C₂ : ℝ := ∑' n : ℕ,
    (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / n
  refine ⟨max 0 (C₁ + C₂), le_max_left _ _, fun {t} ht ↦ ?_⟩
  have hsum_all : Summable fun n : ℕ ↦
      ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ t :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt
        (by exact_mod_cast ht.1)
  have hsplit : ∀ n : ℕ,
      ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ t =
        primeLogClass a n / (n : ℝ) ^ t +
          (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) /
            (n : ℝ) ^ t := by
    intro n
    by_cases hpn : n.Prime
    · simp only [hpn, ↓reduceIte, zero_div, add_zero, primeLogClass, true_and,
        ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
        ArithmeticFunction.vonMangoldt_apply_prime hpn]
    · simp only [hpn, ↓reduceIte, primeLogClass, false_and, zero_div, zero_add]
  have hle_np : ∀ n : ℕ,
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ t ≤
        (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / n := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [Real.zero_rpow (by linarith [ht.1] : t ≠ 0)]
    · refine div_le_div_of_nonneg_left ?_ (by exact_mod_cast hn) ?_
      · split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
      · simpa using Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hn : (1 : ℝ) ≤ n) ht.1.le
  have hsum_np : Summable fun n : ℕ ↦
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ t :=
    hnp.of_nonneg_of_le (fun n ↦ by
      refine div_nonneg ?_ (Real.rpow_nonneg n.cast_nonneg t)
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) hle_np
  have hsum_pr : Summable fun n : ℕ ↦ primeLogClass a n / (n : ℝ) ^ t := by
    refine hsum_all.of_nonneg_of_le
      (fun n ↦ div_nonneg (primeLogClass_nonneg a n) (Real.rpow_nonneg n.cast_nonneg t))
      (fun n ↦ ?_)
    rw [hsplit n]
    refine le_add_of_nonneg_right (div_nonneg ?_ (Real.rpow_nonneg n.cast_nonneg t))
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  have htsum_eq : (∑' n : ℕ, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ t) =
      (∑' n : ℕ, primeLogClass a n / (n : ℝ) ^ t) +
        (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) /
          (n : ℝ) ^ t) := by
    rw [← hsum_pr.tsum_add hsum_np]
    exact tsum_congr hsplit
  have hnp_bound :
      (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) /
        (n : ℝ) ^ t) ≤ C₂ :=
    hsum_np.tsum_le_tsum hle_np hnp
  have hmain := hC₁ ht
  rw [Nat.totient_prime hp] at hmain
  have hCmax : C₁ + C₂ ≤ max 0 (C₁ + C₂) := le_max_right _ _
  linarith

private lemma lintegral_primeLogClass_le {p : ℕ} (a : ZMod p) (n : ℕ) {s : ℝ}
    (hs2 : s < 2) :
    ∫⁻ t in Set.Ioc s 2, ENNReal.ofReal (primeLogClass a n / (n : ℝ) ^ t) ≤
      ENNReal.ofReal (primeIndClass a n / (n : ℝ) ^ s) := by
  by_cases h : n.Prime ∧ (n : ZMod p) = a
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast h.1.pos
    have hcont : Continuous fun t : ℝ ↦ Real.log n / (n : ℝ) ^ t := by
      have : (fun t : ℝ ↦ Real.log n / (n : ℝ) ^ t) =
          fun t : ℝ ↦ Real.log n * (n : ℝ) ^ (-t) := by
        ext t
        rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      rw [this]
      exact continuous_const.mul ((Real.continuous_const_rpow hn_pos.ne').comp continuous_neg)
    have hderiv : ∀ t ∈ Set.uIcc s 2,
        HasDerivAt (fun x : ℝ ↦ -((n : ℝ) ^ (-x))) (Real.log n / (n : ℝ) ^ t) t := by
      intro t _
      have hd := ((hasDerivAt_neg t).const_rpow hn_pos).neg
      refine hd.congr_deriv ?_
      rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring
    have hint : ∫ t in s..2, Real.log n / (n : ℝ) ^ t =
        (n : ℝ) ^ (-s) - (n : ℝ) ^ (-(2 : ℝ)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable s 2)]
      ring
    have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc s 2)]
        fun t : ℝ ↦ Real.log n / (n : ℝ) ^ t :=
      Filter.Eventually.of_forall fun t ↦
        div_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_le)) (Real.rpow_nonneg hn_pos.le t)
    have hfi : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.log n / (n : ℝ) ^ t)
        (Set.Ioc s 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs2.le).mp (hcont.intervalIntegrable s 2)
    have heq : (∫⁻ t in Set.Ioc s 2, ENNReal.ofReal (primeLogClass a n / (n : ℝ) ^ t)) =
        ENNReal.ofReal (∫ t in s..2, Real.log n / (n : ℝ) ^ t) := by
      have hfn : (fun t : ℝ ↦ ENNReal.ofReal (primeLogClass a n / (n : ℝ) ^ t)) =
          fun t : ℝ ↦ ENNReal.ofReal (Real.log n / (n : ℝ) ^ t) := by
        ext t; simp [primeLogClass, h]
      rw [hfn, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfi hnn,
        intervalIntegral.integral_of_le hs2.le]
    rw [heq, hint]
    have hpi : primeIndClass a n = 1 := if_pos h
    rw [hpi, one_div]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg hn_pos.le]
    linarith [Real.rpow_nonneg hn_pos.le (-(2 : ℝ))]
  · simp [primeLogClass, primeIndClass, h]

private lemma primeIndClass_series_lower_bound {p : ℕ} (hp : p.Prime) {a : ZMod p}
    (ha : a ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, 1 < s → s < 2 →
      ((p - 1 : ℕ) : ℝ)⁻¹ * (-Real.log (s - 1)) - C ≤
        ∑' n : ℕ, primeIndClass a n / (n : ℝ) ^ s := by
  obtain ⟨C, hC0, hC⟩ := primeLogClass_series_lower_bound hp ha
  refine ⟨C, hC0, fun {s} hs1 hs2 ↦ ?_⟩
  let c : ℝ := ((p - 1 : ℕ) : ℝ)⁻¹
  have hc0 : 0 ≤ c := by positivity
  have hpoint : ∀ t ∈ Set.Ioc s 2,
      ENNReal.ofReal (c / (t - 1)) ≤
        (∑' n : ℕ, ENNReal.ofReal (primeLogClass a n / (n : ℝ) ^ t)) + ENNReal.ofReal C := by
    intro t ht
    have ht' : t ∈ Set.Ioc 1 2 := ⟨hs1.trans ht.1, ht.2⟩
    have h1 := hC ht'
    have hnn_sum : 0 ≤ ∑' n : ℕ, primeLogClass a n / (n : ℝ) ^ t :=
      tsum_nonneg fun n ↦
        div_nonneg (primeLogClass_nonneg a n) (Real.rpow_nonneg n.cast_nonneg t)
    have hsum_t : Summable fun n : ℕ ↦ primeLogClass a n / (n : ℝ) ^ t := by
      refine (LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt
          (by exact_mod_cast ht'.1)).of_nonneg_of_le
        (fun n ↦ div_nonneg (primeLogClass_nonneg a n) (Real.rpow_nonneg n.cast_nonneg t))
        (fun n ↦ ?_)
      by_cases h : n.Prime ∧ (n : ZMod p) = a
      · simp [primeLogClass, h, ArithmeticFunction.vonMangoldt.residueClass,
          ArithmeticFunction.vonMangoldt_apply_prime h.1]
      · simp only [primeLogClass, h, ↓reduceIte, zero_div]
        exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)
          (Real.rpow_nonneg n.cast_nonneg t)
    calc ENNReal.ofReal (c / (t - 1))
        ≤ ENNReal.ofReal ((∑' n : ℕ, primeLogClass a n / (n : ℝ) ^ t) + C) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (∑' n : ℕ, primeLogClass a n / (n : ℝ) ^ t) + ENNReal.ofReal C :=
          ENNReal.ofReal_add hnn_sum hC0
      _ = (∑' n : ℕ, ENNReal.ofReal (primeLogClass a n / (n : ℝ) ^ t)) + ENNReal.ofReal C := by
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ div_nonneg (primeLogClass_nonneg a n) (Real.rpow_nonneg n.cast_nonneg t))
            hsum_t]
  have haemeas : ∀ n : ℕ, AEMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal (primeLogClass a n / (n : ℝ) ^ t))
      (MeasureTheory.volume.restrict (Set.Ioc s 2)) := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · have : (fun t : ℝ ↦ ENNReal.ofReal (primeLogClass a 0 / ((0 : ℕ) : ℝ) ^ t)) = fun _ ↦ 0 := by
        ext t; simp [primeLogClass, Nat.not_prime_zero]
      rw [this]; exact aemeasurable_const
    · have hpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hcont : Continuous fun t : ℝ ↦ ENNReal.ofReal (primeLogClass a n / (n : ℝ) ^ t) := by
        refine ENNReal.continuous_ofReal.comp ?_
        have : (fun t : ℝ ↦ primeLogClass a n / (n : ℝ) ^ t) =
            fun t : ℝ ↦ primeLogClass a n * (n : ℝ) ^ (-t) := by
          ext t; rw [Real.rpow_neg hpos.le, div_eq_mul_inv]
        rw [this]
        exact continuous_const.mul ((Real.continuous_const_rpow hpos.ne').comp continuous_neg)
      exact hcont.aemeasurable
  have hint_lhs :
      ∫⁻ t in Set.Ioc s 2, ENNReal.ofReal (c / (t - 1)) =
        ENNReal.ofReal (c * (-Real.log (s - 1))) := by
    have hcont_on : ContinuousOn (fun t : ℝ ↦ c / (t - 1)) (Set.uIcc s 2) := by
      rw [Set.uIcc_of_le hs2.le]
      intro t ht
      have hst : s ≤ t := ht.1
      have hne0 : t - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hs1 hst))
      exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        hne0).continuousWithinAt
    have hii : IntervalIntegrable (fun t : ℝ ↦ c / (t - 1)) MeasureTheory.volume s 2 :=
      hcont_on.intervalIntegrable
    have hderiv : ∀ t ∈ Set.uIcc s 2,
        HasDerivAt (fun x : ℝ ↦ c * Real.log (x - 1)) (c / (t - 1)) t := by
      rw [Set.uIcc_of_le hs2.le]
      intro t ht
      have hst : s ≤ t := ht.1
      have hpos : 0 < t - 1 := by linarith
      have hd := (((hasDerivAt_id t).sub_const 1).log hpos.ne').const_mul c
      refine hd.congr_deriv ?_
      simp [div_eq_mul_inv]
    have hval : ∫ t in s..2, c / (t - 1) = c * (-Real.log (s - 1)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii]
      norm_num
    have hfi : MeasureTheory.IntegrableOn (fun t : ℝ ↦ c / (t - 1)) (Set.Ioc s 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs2.le).mp hii
    have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc s 2)] fun t : ℝ ↦ c / (t - 1) := by
      refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      exact div_nonneg hc0 (by linarith [ht.1])
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfi hnn,
      ← intervalIntegral.integral_of_le hs2.le, hval]
  have hsum_ind : Summable fun n : ℕ ↦ primeIndClass a n / (n : ℝ) ^ s := by
    refine (Real.summable_one_div_nat_rpow.mpr hs1).of_nonneg_of_le
      (fun n ↦ div_nonneg (primeIndClass_nonneg a n) (Real.rpow_nonneg n.cast_nonneg s))
      (fun n ↦ ?_)
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg n.cast_nonneg s)
    unfold primeIndClass
    split_ifs <;> norm_num
  have hlin : ENNReal.ofReal (c * (-Real.log (s - 1))) ≤
      ENNReal.ofReal ((∑' n : ℕ, primeIndClass a n / (n : ℝ) ^ s) + C) := by
    rw [← hint_lhs]
    calc ∫⁻ t in Set.Ioc s 2, ENNReal.ofReal (c / (t - 1))
        ≤ ∫⁻ t in Set.Ioc s 2,
            ((∑' n : ℕ, ENNReal.ofReal (primeLogClass a n / (n : ℝ) ^ t)) +
              ENNReal.ofReal C) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioc hpoint
      _ = (∫⁻ t in Set.Ioc s 2,
            ∑' n : ℕ, ENNReal.ofReal (primeLogClass a n / (n : ℝ) ^ t)) +
          ENNReal.ofReal C * MeasureTheory.volume (Set.Ioc s 2) := by
          rw [MeasureTheory.lintegral_add_right _ measurable_const,
            MeasureTheory.setLIntegral_const]
      _ = (∑' n : ℕ, ∫⁻ t in Set.Ioc s 2,
            ENNReal.ofReal (primeLogClass a n / (n : ℝ) ^ t)) +
          ENNReal.ofReal C * ENNReal.ofReal (2 - s) := by
          rw [MeasureTheory.lintegral_tsum haemeas, Real.volume_Ioc]
      _ ≤ (∑' n : ℕ, ENNReal.ofReal (primeIndClass a n / (n : ℝ) ^ s)) +
          ENNReal.ofReal (C * 1) := by
          gcongr with n
          · exact lintegral_primeLogClass_le a n hs2
          · rw [← ENNReal.ofReal_mul hC0]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hC0)
      _ = ENNReal.ofReal ((∑' n : ℕ, primeIndClass a n / (n : ℝ) ^ s) + C) := by
          rw [mul_one, ← ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ div_nonneg (primeIndClass_nonneg a n) (Real.rpow_nonneg n.cast_nonneg s))
            hsum_ind, ← ENNReal.ofReal_add (tsum_nonneg fun n ↦
              div_nonneg (primeIndClass_nonneg a n) (Real.rpow_nonneg n.cast_nonneg s)) hC0]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (tsum_nonneg fun n ↦
    div_nonneg (primeIndClass_nonneg a n) (Real.rpow_nonneg n.cast_nonneg s)) hC0)).mp hlin
  linarith

/-- Lower bound on `∑'_{ℓ ∈ P} ℓ^{-s}` over all primes `ℓ ≢ 1 (mod p)` not dividing `M`. -/
private lemma goodPrimes_series_lower_bound {p M : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hM : 0 < M) :
    let P : Set ℕ := {ℓ | ℓ.Prime ∧ ¬ ℓ ≡ 1 [MOD p] ∧ ¬ ℓ ∣ M}
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, 1 < s → s < 2 →
      ((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) * (-Real.log (s - 1)) - C ≤
        ∑' ℓ : ℕ, P.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s) ℓ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro P
  let A : Finset (ZMod p) := (Finset.univ.erase (0 : ZMod p)).erase 1
  have h10 : (1 : ZMod p) ≠ 0 := by
    let _ : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero
  have hcardA : A.card = p - 2 := by
    have h1mem : (1 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
      Finset.mem_erase.mpr ⟨h10, Finset.mem_univ 1⟩
    rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card p]
    omega
  have hCex : ∀ a : ZMod p, ∃ C : ℝ, 0 ≤ C ∧ (a ∈ A → ∀ {s : ℝ}, 1 < s → s < 2 →
      ((p - 1 : ℕ) : ℝ)⁻¹ * (-Real.log (s - 1)) - C ≤
        ∑' n : ℕ, primeIndClass a n / (n : ℝ) ^ s) := by
    intro a
    by_cases ha : a ∈ A
    · have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
      obtain ⟨C, hC0, hC⟩ := primeIndClass_series_lower_bound hp ha0
      exact ⟨C, hC0, fun _ {s} hs1 hs2 ↦ hC hs1 hs2⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h ha⟩
  choose Ca hCa0 hCa using hCex
  refine ⟨(∑ a ∈ A, Ca a) + (M + 1 : ℝ),
    add_nonneg (Finset.sum_nonneg fun a _ ↦ hCa0 a) (by positivity),
    fun {s} hs1 hs2 ↦ ?_⟩
  have hsum_rpow : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s :=
    Real.summable_one_div_nat_rpow.mpr hs1
  have hsum_a : ∀ a ∈ A, Summable fun n : ℕ ↦ primeIndClass a n / (n : ℝ) ^ s := fun a _ ↦
    hsum_rpow.of_nonneg_of_le
      (fun n ↦ div_nonneg (primeIndClass_nonneg a n) (Real.rpow_nonneg n.cast_nonneg s))
      (fun n ↦ by
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg n.cast_nonneg s)
        unfold primeIndClass; split_ifs <;> norm_num)
  have hsum_P : Summable fun n : ℕ ↦ P.indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ s) n :=
    hsum_rpow.indicator P
  let bad : ℕ → ℝ := (↑(Finset.range (M + 1)) : Set ℕ).indicator fun _ ↦ (1 : ℝ)
  have hsum_bad : Summable bad :=
    summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun n hn ↦
      Set.indicator_of_notMem hn _
  have hpt : ∀ n : ℕ, (∑ a ∈ A, primeIndClass a n / (n : ℝ) ^ s) ≤
      P.indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ s) n + bad n := by
    intro n
    by_cases hpn : n.Prime
    · by_cases ha : (n : ZMod p) ∈ A
      · have hsum_one : (∑ a ∈ A, primeIndClass a n / (n : ℝ) ^ s) = 1 / (n : ℝ) ^ s := by
          rw [Finset.sum_eq_single (n : ZMod p)]
          · simp [primeIndClass, hpn]
          · intro b _ hb; simp [primeIndClass, Ne.symm hb]
          · intro hna; exact absurd ha hna
        rw [hsum_one]
        have hn1 : ¬ n ≡ 1 [MOD p] := by
          intro hmod
          have heq : (n : ZMod p) = 1 := by
            simpa using (ZMod.natCast_eq_natCast_iff n 1 p).mpr hmod
          exact (Finset.mem_erase.mp ha).1 heq
        by_cases hdvd : n ∣ M
        · have hnle : n < M + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd hM hdvd)
          have hbad1 : bad n = 1 := Set.indicator_of_mem (Finset.mem_coe.mpr
            (Finset.mem_range.mpr hnle)) _
          have h1le : (1 : ℝ) ≤ (n : ℝ) ^ s :=
            Real.one_le_rpow (by exact_mod_cast hpn.one_le) (by linarith)
          have hfrac : (1 : ℝ) / (n : ℝ) ^ s ≤ 1 := div_le_one_of_le₀ h1le (by positivity)
          have hP0 : 0 ≤ P.indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ s) n :=
            Set.indicator_apply_nonneg fun _ ↦ by positivity
          linarith
        · have hmem : n ∈ P := ⟨hpn, hn1, hdvd⟩
          have hbad0 : 0 ≤ bad n := Set.indicator_apply_nonneg fun _ ↦ zero_le_one
          rw [Set.indicator_of_mem hmem]
          linarith
      · have hzero : (∑ a ∈ A, primeIndClass a n / (n : ℝ) ^ s) = 0 :=
          Finset.sum_eq_zero fun b hb ↦ by
            have hne : (n : ZMod p) ≠ b := fun h ↦ ha (h ▸ hb)
            simp [primeIndClass, hne]
        rw [hzero]
        exact add_nonneg (Set.indicator_apply_nonneg fun _ ↦ by positivity)
          (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
    · have hzero : (∑ a ∈ A, primeIndClass a n / (n : ℝ) ^ s) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by simp [primeIndClass, hpn]
      rw [hzero]
      exact add_nonneg (Set.indicator_apply_nonneg fun _ ↦ by positivity)
        (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
  have hbad_sum : (∑' n : ℕ, bad n) = (M + 1 : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range (M + 1)) fun n hn ↦
      Set.indicator_of_notMem (show n ∉ (↑(Finset.range (M + 1)) : Set ℕ) from
        Finset.mem_coe.not.mpr hn) _]
    have hcongr : ∑ n ∈ Finset.range (M + 1), bad n = ∑ _n ∈ Finset.range (M + 1), (1 : ℝ) :=
      Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hn) _
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one]
  have hsum_le : (∑ a ∈ A, ∑' n : ℕ, primeIndClass a n / (n : ℝ) ^ s) ≤
      (∑' n : ℕ, P.indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ s) n) + (M + 1 : ℝ) := by
    rw [← Summable.tsum_finsetSum hsum_a, ← hbad_sum, ← hsum_P.tsum_add hsum_bad]
    exact (summable_sum hsum_a).tsum_le_tsum hpt (hsum_P.add hsum_bad)
  have hlow : (∑ a ∈ A, (((p - 1 : ℕ) : ℝ)⁻¹ * (-Real.log (s - 1)) - Ca a)) ≤
      ∑ a ∈ A, ∑' n : ℕ, primeIndClass a n / (n : ℝ) ^ s :=
    Finset.sum_le_sum fun a ha ↦ hCa a ha hs1 hs2
  have hlhs : (∑ a ∈ A, (((p - 1 : ℕ) : ℝ)⁻¹ * (-Real.log (s - 1)) - Ca a)) =
      ((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) * (-Real.log (s - 1)) - ∑ a ∈ A, Ca a := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcardA, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]
  linarith

/-- Unique factorization injectivity for products of distinct height-one primes in `𝓞 K`. -/
private lemma prod_heightOneSpectrum_injective {K : Type*} [Field K] [NumberField K]
    (U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {B : ℕ} :
    Function.Injective (fun e : U → Fin (B + 1) ↦
      ∏ q ∈ U.attach, q.1.asIdeal ^ (e q : ℕ)) := by
  intro e₁ e₂ heq
  funext q
  apply Fin.ext
  have hval : ∀ e : U → Fin (B + 1),
      Multiset.count q.1.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors
          (∏ r ∈ U.attach, r.1.asIdeal ^ (e r : ℕ))) = (e q : ℕ) := by
    classical
    intro e
    have hnf_prod : ∀ S : Finset {x // x ∈ U},
        UniqueFactorizationMonoid.normalizedFactors
          (∏ r ∈ S, r.1.asIdeal ^ (e r : ℕ)) =
        S.sum (fun r ↦ (e r : ℕ) • ({r.1.asIdeal} : Multiset (Ideal (𝓞 K)))) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty]
        exact UniqueFactorizationMonoid.normalizedFactors_one
      | @insert a S ha ih =>
        have hS_ne : (∏ r ∈ S, r.1.asIdeal ^ (e r : ℕ)) ≠ 0 := by
          clear ih ha
          induction S using Finset.induction_on with
          | empty => rw [Finset.prod_empty]; exact one_ne_zero
          | @insert b T hb ihT =>
            rw [Finset.prod_insert hb]
            exact mul_ne_zero (pow_ne_zero _ b.1.ne_bot) ihT
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ a.1.ne_bot) hS_ne,
          ih, UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible a.1.irreducible,
          normalize_eq]
    rw [hnf_prod U.attach, Multiset.count_sum', Finset.sum_eq_single q]
    · simp
    · intro r _ hrq
      have hneI : r.1.asIdeal ≠ q.1.asIdeal := fun h ↦
        hrq (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h))
      rw [Multiset.count_nsmul, Multiset.count_singleton, if_neg hneI.symm, mul_zero]
    · intro hq; exact absurd (Finset.mem_attach U q) hq
  have h1 := hval e₁
  have h2 := hval e₂
  have heq' : (∏ r ∈ U.attach, r.1.asIdeal ^ (e₁ r : ℕ)) =
      ∏ r ∈ U.attach, r.1.asIdeal ^ (e₂ r : ℕ) := heq
  rw [heq'] at h1
  exact h1.symm.trans h2

/-- Finite Euler-product lower bound on `(dedekindZeta K s).re`. -/
private lemma euler_log_le_dedekindZeta (K : Type*) [Field K] [NumberField K]
    {d : ℕ} {P : Set ℕ}
    (hsplit : ∀ ℓ ∈ P, ℓ.Prime ∧
      ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
        S.card = d ∧ ∀ 𝔭 ∈ S, Ideal.absNorm 𝔭.asIdeal = ℓ)
    {s : ℝ} (hs : 1 < s)
    (hsum : LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s)
    (F : Finset ℕ) (hFP : (↑F : Set ℕ) ⊆ P) :
    (d : ℝ) * (∑ ℓ ∈ F, (1 : ℝ) / (ℓ : ℝ) ^ s) ≤ Real.log (dedekindZeta K s).re := by
  classical
  let aK : ℕ → ℝ := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)
  have hsum_real : Summable fun n : ℕ ↦ if n = 0 then (0 : ℝ) else aK n / (n : ℝ) ^ s := by
    have hsc : Summable fun n : ℕ ↦ LSeries.term (fun m ↦ (aK m : ℂ)) s n := hsum
    have hre := Complex.reCLM.summable hsc
    refine hre.congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply]
      have hcast : ((aK n : ℂ) / (n : ℂ) ^ (s : ℂ)) = (((aK n / (n : ℝ) ^ s : ℝ)) : ℂ) := by
        simp [aK, Complex.ofReal_cpow n.cast_nonneg]
      rw [hcast, Complex.ofReal_re]
  have hzeta_re : (dedekindZeta K s).re =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else aK n / (n : ℝ) ^ s := by
    unfold dedekindZeta LSeries
    rw [← Complex.reCLM_apply, ContinuousLinearMap.map_tsum Complex.reCLM hsum]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply]
      have hcast : ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) /
          (n : ℂ) ^ (s : ℂ)) = (((aK n / (n : ℝ) ^ s : ℝ)) : ℂ) := by
        simp [aK, Complex.ofReal_cpow n.cast_nonneg]
      rw [hcast, Complex.ofReal_re]
  have hS : ∀ ℓ : ℕ, ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
      ℓ ∈ F → S.card = d ∧ ∀ 𝔭 ∈ S, Ideal.absNorm 𝔭.asIdeal = ℓ := by
    intro ℓ
    by_cases hℓ : ℓ ∈ F
    · obtain ⟨_, S, hcard, hnorm⟩ := hsplit ℓ (hFP hℓ)
      exact ⟨S, fun _ ↦ ⟨hcard, hnorm⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hℓ⟩
  choose S hS using hS
  have hdisj : (↑F : Set ℕ).PairwiseDisjoint S := by
    intro ℓ₁ h₁ ℓ₂ h₂ hne
    refine Finset.disjoint_left.mpr fun 𝔭 hp1 hp2 ↦ hne ?_
    rw [← (hS ℓ₁ h₁).2 𝔭 hp1, (hS ℓ₂ h₂).2 𝔭 hp2]
  let U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := F.biUnion S
  have hprod_B : ∀ B : ℕ,
      ∏ q ∈ U.attach, (∑ k ∈ Finset.range (B + 1),
        ((Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s)) ^ k) ≤ (dedekindZeta K s).re := by
    intro B
    let Φ : (U → Fin (B + 1)) → Ideal (𝓞 K) :=
      fun e ↦ ∏ q ∈ U.attach, q.1.asIdeal ^ (e q : ℕ)
    have hinj : Function.Injective Φ := prod_heightOneSpectrum_injective U
    have hnormΦ : ∀ e : U → Fin (B + 1),
        Ideal.absNorm (Φ e) = ∏ q ∈ U.attach, Ideal.absNorm q.1.asIdeal ^ (e q : ℕ) := by
      intro e; simp [Φ, map_prod, map_pow]
    have hposΦ : ∀ e : U → Fin (B + 1), 0 < Ideal.absNorm (Φ e) := by
      intro e
      rw [hnormΦ e]
      refine Finset.prod_pos fun q _ ↦ Nat.pow_pos ?_
      exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp q.1.ne_bot)
    have hexpand :
        ∏ q ∈ U.attach, (∑ k ∈ Finset.range (B + 1),
          ((Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s)) ^ k) =
        ∑ e : U → Fin (B + 1), (1 : ℝ) / (Ideal.absNorm (Φ e) : ℝ) ^ s := by
      have h1 : ∀ q : {x // x ∈ U},
          (∑ k ∈ Finset.range (B + 1), ((Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s)) ^ k) =
          (∑ k : Fin (B + 1), ((Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s)) ^ (k : ℕ)) :=
        fun _ ↦ (Fin.sum_univ_eq_sum_range _ (B + 1)).symm
      simp_rw [h1]
      change ∏ q : {x // x ∈ U}, ∑ k : Fin (B + 1),
          ((Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s)) ^ (k : ℕ) = _
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hnormΦ e, Nat.cast_prod,
        ← Real.finsetProd_rpow U.attach _ (fun _ _ ↦ Nat.cast_nonneg _) s, one_div,
        ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      have hqp : (0 : ℝ) ≤ Ideal.absNorm q.1.asIdeal := Nat.cast_nonneg _
      rw [← Real.rpow_natCast ((Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s)),
        ← Real.rpow_mul hqp, Nat.cast_pow,
        ← Real.rpow_natCast (Ideal.absNorm q.1.asIdeal : ℝ),
        ← Real.rpow_mul hqp, ← Real.rpow_neg hqp]
      congr 1; ring
    rw [hexpand, hzeta_re]
    let Nset : Finset ℕ := Finset.univ.image (fun e : U → Fin (B + 1) ↦ Ideal.absNorm (Φ e))
    calc ∑ e : U → Fin (B + 1), (1 : ℝ) / (Ideal.absNorm (Φ e) : ℝ) ^ s
        = ∑ n ∈ Nset, ∑ e ∈ Finset.univ.filter (fun e ↦ Ideal.absNorm (Φ e) = n),
            (1 : ℝ) / (Ideal.absNorm (Φ e) : ℝ) ^ s :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            _).symm
      _ ≤ ∑ n ∈ Nset, (if n = 0 then (0 : ℝ) else aK n / (n : ℝ) ^ s) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp hn
          have hn0 : Ideal.absNorm (Φ e₀) ≠ 0 := (hposΦ e₀).ne'
          simp only [hn0, ↓reduceIte]
          have hcongr : ∑ e ∈ Finset.univ.filter (fun e ↦ Ideal.absNorm (Φ e) =
              Ideal.absNorm (Φ e₀)), (1 : ℝ) / (Ideal.absNorm (Φ e) : ℝ) ^ s =
              ((Finset.univ.filter (fun e ↦ Ideal.absNorm (Φ e) =
                Ideal.absNorm (Φ e₀))).card : ℝ) / (Ideal.absNorm (Φ e₀) : ℝ) ^ s := by
            rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]]
            simp [div_eq_mul_inv]
          rw [hcongr]
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) s)
          have hcard_le : (Finset.univ.filter (fun e ↦ Ideal.absNorm (Φ e) =
              Ideal.absNorm (Φ e₀))).card ≤
              Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = Ideal.absNorm (Φ e₀)} := by
            let _ : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = Ideal.absNorm (Φ e₀)} :=
              Ideal.finite_setOfPred_absNorm_eq (Ideal.absNorm (Φ e₀))
            let g : {e : U → Fin (B + 1) // Ideal.absNorm (Φ e) = Ideal.absNorm (Φ e₀)} →
                {I : Ideal (𝓞 K) // Ideal.absNorm I = Ideal.absNorm (Φ e₀)} :=
              fun x ↦ ⟨Φ x.1, x.2⟩
            have hginj : Function.Injective g := fun x y hxy ↦
              Subtype.ext (hinj (congrArg Subtype.val hxy))
            have hle := Nat.card_le_card_of_injective g hginj
            rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hle
          dsimp [aK]
          exact_mod_cast hcard_le
      _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else aK n / (n : ℝ) ^ s :=
          hsum_real.sum_le_tsum Nset fun n _ ↦ by split_ifs <;> positivity
  have hnorm_gt1 : ∀ q : {x // x ∈ U}, 1 < Ideal.absNorm q.1.asIdeal := by
    intro q
    obtain ⟨ℓ, hℓF, hqS⟩ := Finset.mem_biUnion.mp q.2
    rw [(hS ℓ hℓF).2 q.1 hqS]
    exact (hsplit ℓ (hFP hℓF)).1.one_lt
  have hr_bounds : ∀ q : {x // x ∈ U},
      0 ≤ (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s) ∧
      (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s) < 1 := by
    intro q
    refine ⟨by positivity, ?_⟩
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hnorm_gt1 q) (by linarith)
  have htend : Tendsto (fun B : ℕ ↦ ∏ q ∈ U.attach,
      (∑ k ∈ Finset.range (B + 1), ((Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s)) ^ k))
      atTop (𝓝 (∏ q ∈ U.attach, (1 - (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s))⁻¹)) := by
    refine tendsto_finsetProd U.attach fun q _ ↦ ?_
    have hgeom := (hasSum_geometric_of_lt_one (hr_bounds q).1 (hr_bounds q).2).tendsto_sum_nat
    exact hgeom.comp (tendsto_add_atTop_nat 1)
  have hprod_le : ∏ q ∈ U.attach, (1 - (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s))⁻¹ ≤
      (dedekindZeta K s).re :=
    le_of_tendsto htend (Eventually.of_forall hprod_B)
  have hprod_pos : 0 < ∏ q ∈ U.attach, (1 - (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s))⁻¹ :=
    Finset.prod_pos fun q _ ↦ inv_pos.mpr (sub_pos.mpr (hr_bounds q).2)
  have hlog_le : ∑ q ∈ U.attach, (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s) ≤
      Real.log (dedekindZeta K s).re := by
    calc ∑ q ∈ U.attach, (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s)
        ≤ ∑ q ∈ U.attach, Real.log ((1 - (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s))⁻¹) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          set x : ℝ := (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s)
          have hx1 : 0 < 1 - x := sub_pos.mpr (hr_bounds q).2
          rw [Real.log_inv]
          have hexp : 1 - x ≤ Real.exp (-x) := by
            simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
          have := Real.log_le_log hx1 hexp
          rw [Real.log_exp] at this
          linarith
      _ = Real.log (∏ q ∈ U.attach, (1 - (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s))⁻¹) := by
          rw [Real.log_prod fun q _ ↦ (inv_pos.mpr (sub_pos.mpr (hr_bounds q).2)).ne']
      _ ≤ Real.log (dedekindZeta K s).re := Real.log_le_log hprod_pos hprod_le
  have hsum_eq : ∑ q ∈ U.attach, (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s) =
      (d : ℝ) * (∑ ℓ ∈ F, (1 : ℝ) / (ℓ : ℝ) ^ s) := by
    rw [Finset.sum_attach U (fun 𝔭 ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)),
      Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have h1 : ∑ 𝔭 ∈ S ℓ, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) =
        ∑ _𝔭 ∈ S ℓ, (1 : ℝ) / (ℓ : ℝ) ^ s := by
      refine Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ ?_
      rw [(hS ℓ hℓ).2 𝔭 h𝔭, Real.rpow_neg (Nat.cast_nonneg ℓ), one_div]
    rw [h1, Finset.sum_const, (hS ℓ hℓ).1, nsmul_eq_mul]
  rwa [← hsum_eq]

/-- No number field `K / ℚ` of degree `≥ p` (with `p ≥ 3` prime) can admit `[K : ℚ]` distinct
degree-one primes above every prime `ℓ ≢ 1 (mod p)` not dividing `M`. -/
private lemma finrank_lt_of_splits_outside_one_mod (K : Type*) [Field K] [NumberField K]
    {p M : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hM : 0 < M)
    (hsplit : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ≡ 1 [MOD p] → ¬ ℓ ∣ M →
      ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
        S.card = Module.finrank ℚ K ∧ ∀ 𝔭 ∈ S, Ideal.absNorm 𝔭.asIdeal = ℓ) :
    Module.finrank ℚ K < p := by
  by_contra hge
  push Not at hge
  set d : ℕ := Module.finrank ℚ K
  let P : Set ℕ := {ℓ | ℓ.Prime ∧ ¬ ℓ ≡ 1 [MOD p] ∧ ¬ ℓ ∣ M}
  obtain ⟨Clow, hClow0, hlow⟩ := goodPrimes_series_lower_bound hp hp3 hM
  set ρ : ℝ := dedekindZeta_residue K
  have hρ : 0 < ρ := dedekindZeta_residue_pos K
  have htend_re : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K s).re) (𝓝[>] 1) (𝓝 ρ) := by
    have h := (Complex.continuous_re.tendsto (ρ : ℂ)).comp
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    simp only [Complex.ofReal_re] at h
    refine h.congr fun s ↦ ?_
    simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 1,
      ρ / 2 < (s - 1) * (dedekindZeta K s).re ∧
      (s - 1) * (dedekindZeta K s).re < 2 * ρ :=
    htend_re.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set δ : ℝ := min δ₀ (1 / 2)
  have hδpos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hbound : ∀ s : ℝ, 1 < s → s < 1 + δ →
      -Real.log (s - 1) ≤ ((p - 1 : ℕ) : ℝ) * (Real.log (2 * ρ) + (d : ℝ) * Clow) := by
    intro s hs1 hsδ
    have hs2 : s < 2 := by linarith [min_le_right δ₀ (1 / 2 : ℝ)]
    have hdist : dist s 1 < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left δ₀ (1 / 2 : ℝ)]
    obtain ⟨hz1, hz2⟩ := hδ ⟨hdist, hs1⟩
    have hs1pos : 0 < s - 1 := sub_pos.mpr hs1
    have hzpos : 0 < (dedekindZeta K s).re :=
      pos_of_mul_pos_right (by linarith : 0 < (s - 1) * (dedekindZeta K s).re) hs1pos.le
    have hzne : dedekindZeta K s ≠ 0 := fun h ↦ by simp [h] at hzpos
    have hLsum : LSeriesSummable
        (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
      by_contra hns
      exact hzne (LSeries.eq_zero_of_not_LSeriesSummable _ _ hns)
    have hsumP : Summable fun ℓ : ℕ ↦ P.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s) ℓ :=
      (Real.summable_one_div_nat_rpow.mpr hs1).indicator P
    have heuler_all :
        (d : ℝ) * (∑' ℓ : ℕ, P.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s) ℓ) ≤
          Real.log (dedekindZeta K s).re := by
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      rw [← le_div_iff₀' hdpos]
      refine hsumP.tsum_le_of_sum_le (fun F ↦ (le_div_iff₀' hdpos).mpr ?_)
      classical
      let F' : Finset ℕ := F.filter (fun ℓ ↦ ℓ ∈ P)
      have hFeq : ∑ ℓ ∈ F, P.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s) ℓ =
          ∑ ℓ ∈ F', (1 : ℝ) / (ℓ : ℝ) ^ s := by
        rw [← Finset.sum_filter_of_ne fun ℓ _ hne ↦ by
          by_contra hnP; exact hne (Set.indicator_of_notMem hnP _)]
        exact Finset.sum_congr rfl fun ℓ hℓ ↦ Set.indicator_of_mem (Finset.mem_filter.mp hℓ).2 _
      rw [hFeq]
      exact euler_log_le_dedekindZeta K
        (fun ℓ hℓ ↦ ⟨hℓ.1, hsplit ℓ hℓ.1 hℓ.2.1 hℓ.2.2⟩) hs1 hLsum F'
        (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2)
    have hzeta_lt : (dedekindZeta K s).re < 2 * ρ / (s - 1) :=
      (lt_div_iff₀' hs1pos).mpr hz2
    have hlog_upper : Real.log (dedekindZeta K s).re ≤ Real.log (2 * ρ) - Real.log (s - 1) := by
      rw [← Real.log_div (by positivity) hs1pos.ne']
      exact Real.log_le_log hzpos hzeta_lt.le
    have hlow_s := hlow hs1 hs2
    have hcomb : (d : ℝ) * (((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) * (-Real.log (s - 1)) - Clow) ≤
        Real.log (2 * ρ) + (-Real.log (s - 1)) := by
      have h1 : (d : ℝ) * (((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) * (-Real.log (s - 1)) - Clow) ≤
          (d : ℝ) * (∑' ℓ : ℕ, P.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s) ℓ) :=
        mul_le_mul_of_nonneg_left hlow_s (Nat.cast_nonneg d)
      linarith
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    have hcoef_nat : (p - 1) + 1 ≤ d * (p - 2) := by
      have hp_strict : p ≤ p * (p - 2) := by
        obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
        change k + 3 ≤ (k + 3) * (k + 1)
        nlinarith
      have hd_strict : p ≤ d * (p - 2) :=
        hp_strict.trans (Nat.mul_le_mul_right (p - 2) hge)
      omega
    have hcoef : (1 : ℝ) ≤ (d : ℝ) * ((p - 2 : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ) := by
      have : (((p - 1 : ℕ) : ℝ) + 1) ≤ (d : ℝ) * ((p - 2 : ℕ) : ℝ) := by
        exact_mod_cast hcoef_nat
      linarith
    have hL_pos : 0 ≤ -Real.log (s - 1) := by
      have : Real.log (s - 1) ≤ 0 := Real.log_nonpos hs1pos.le (by linarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hp1_pos.le
    have hsimp : ((p - 1 : ℕ) : ℝ) *
        ((d : ℝ) * (((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) * (-Real.log (s - 1)) - Clow)) =
        (d : ℝ) * ((p - 2 : ℕ) : ℝ) * (-Real.log (s - 1)) -
          ((p - 1 : ℕ) : ℝ) * ((d : ℝ) * Clow) := by
      field_simp [hp1_pos.ne']
    rw [hsimp] at hmul
    have h1L : 1 * (-Real.log (s - 1)) ≤
        ((d : ℝ) * ((p - 2 : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ)) * (-Real.log (s - 1)) :=
      mul_le_mul_of_nonneg_right hcoef hL_pos
    linarith
  set B₀ : ℝ := ((p - 1 : ℕ) : ℝ) * (Real.log (2 * ρ) + (d : ℝ) * Clow)
  set ε : ℝ := min (δ / 2) (Real.exp (-(|B₀| + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hδpos) (Real.exp_pos _)
  have hε_lt : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδpos)
  have hB := hbound (1 + ε) (by linarith) (by linarith)
  have hlog_ε : Real.log ε ≤ -(|B₀| + 1) := by
    calc Real.log ε ≤ Real.log (Real.exp (-(|B₀| + 1))) :=
          Real.log_le_log hε_pos (min_le_right _ _)
      _ = -(|B₀| + 1) := Real.log_exp _
  rw [add_sub_cancel_left] at hB
  linarith [le_abs_self B₀]

/-! ### Section 2: Geometric points, exclusion of `μ_p`, and `p`-group Galois action -/

section GeometricPoints

/-- Canonical ring homomorphism `ℤ[1/N] →+* k` when `(N : k) ≠ 0`. -/
private noncomputable def baseToField (N : ℕ) (k : Type) [Field k] (hNk : (N : k) ≠ 0) :
    BaseRing N →+* k :=
  IsLocalization.Away.lift (N : ℤ)
    (show IsUnit (algebraMap ℤ k (N : ℤ)) from IsUnit.mk0 _ (by simpa using hNk))

private lemma baseToField_unique (N : ℕ) {k : Type} [Field k] (hNk : (N : k) ≠ 0)
    (f : BaseRing N →+* k) : f = baseToField N k hNk :=
  IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ)) (RingHom.ext_int _ _)

/-- Canonical `Spec(k)` as an object of `Over (baseScheme N)`. -/
private noncomputable def ptOver (N : ℕ) (k : Type) [Field k] (hNk : (N : k) ≠ 0) :
    Over (baseScheme N) :=
  Over.mk (Spec.map (CommRingCat.ofHom (baseToField N k hNk)) :
    Spec (CommRingCat.of k) ⟶ baseScheme N)

/-- Endomorphism of `ptOver N k` induced by any field endomorphism `τ : k →+* k`. -/
private noncomputable def ptEnd (N : ℕ) {k : Type} [Field k] (hNk : (N : k) ≠ 0)
    (τ : k →+* k) : ptOver N k hNk ⟶ ptOver N k hNk :=
  Over.homMk (Spec.map (CommRingCat.ofHom τ) :
    Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) (by
    dsimp [ptOver]
    have hcomp := (Spec.map_comp (CommRingCat.ofHom (baseToField N k hNk))
      (CommRingCat.ofHom τ)).symm
    rw [← CommRingCat.ofHom_comp,
      baseToField_unique N hNk (τ.comp (baseToField N k hNk))] at hcomp
    exact hcomp)

/-- Surjectivity of `q : H₂(k) → Q(k)` on algebraically closed geometric points when `q` is
surjective and `H₂, Q` are finite over `S`. -/
private lemma fppf_surjective_on_algClosed (N : ℕ)
    (H₂ Q : let _ := Over.cartesianMonoidalCategory (baseScheme N)
            let _ := Over.braidedCategory (baseScheme N)
            CommGrp (Over (baseScheme N)))
    (hH₂ : IsFinite H₂.X.hom) (hQ : IsFinite Q.X.hom)
    (q : let _ := Over.cartesianMonoidalCategory (baseScheme N)
         let _ := Over.braidedCategory (baseScheme N)
         H₂ ⟶ Q)
    (hq_surj : Surjective q.hom.hom.hom.left)
    (k : Type) [Field k] [IsAlgClosed k] (hNk : (N : k) ≠ 0)
    (y : ptOver N k hNk ⟶ Q.X) :
    ∃ x : ptOver N k hNk ⟶ H₂.X, x ≫ q.hom.hom.hom = y := by
  let _ := Over.cartesianMonoidalCategory (baseScheme N)
  let _ := Over.braidedCategory (baseScheme N)
  let qf : H₂.X.left ⟶ Q.X.left := q.hom.hom.hom.left
  have hqw : qf ≫ Q.X.hom = H₂.X.hom := Over.w q.hom.hom.hom
  have _ : IsAffine (baseScheme N) := by unfold baseScheme; infer_instance
  have _ : IsAffineHom H₂.X.hom := hH₂.toIsAffineHom
  have _ : IsAffineHom Q.X.hom := hQ.toIsAffineHom
  have _ : IsAffine H₂.X.left := isAffine_of_isAffineHom H₂.X.hom
  have _ : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have hqf_fin : IsFinite qf := by
    have _ : IsFinite H₂.X.hom := hH₂
    have hS_inv : (baseScheme N).isoSpec.inv =
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).inv := by
      have hk : Spec.map (Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).hom =
          (baseScheme N).isoSpec.hom :=
        AlgebraicGeometry.SpecMap_ΓSpecIso_hom (CommRingCat.of (BaseRing N))
      apply (cancel_mono (baseScheme N).isoSpec.hom).mp
      rw [Iso.inv_hom_id, ← hk]
      symm
      refine (Spec.map_comp _ _).symm.trans ?_
      rw [(Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).hom_inv_id]
      exact Spec.map_id _
    have hH2_map : IsFinite (Spec.map ((Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).inv ≫
        H₂.X.hom.appTop)) := by
      have heq : H₂.X.left.isoSpec.inv ≫ H₂.X.hom =
          Spec.map ((Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).inv ≫ H₂.X.hom.appTop) := by
        rw [← Scheme.isoSpec_inv_naturality H₂.X.hom, hS_inv]
        exact (Spec.map_comp _ _).symm
      rw [← heq]
      exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance hH₂
    have hH2_rf : ((Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).inv ≫
        H₂.X.hom.appTop).hom.Finite := (IsFinite.SpecMap_iff _).mp hH2_map
    have hqf_rf : qf.appTop.hom.Finite := by
      have hcomp : qf.appTop.hom.comp
          ((Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).inv ≫ Q.X.hom.appTop).hom =
          ((Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).inv ≫ H₂.X.hom.appTop).hom := by
        have h1 : Q.X.hom.appTop ≫ qf.appTop = H₂.X.hom.appTop := by
          rw [← Scheme.Hom.comp_appTop, hqw]
        have h2 : ((Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).inv ≫ Q.X.hom.appTop) ≫
            qf.appTop = (Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).inv ≫ H₂.X.hom.appTop :=
          (Category.assoc (Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).inv
            Q.X.hom.appTop qf.appTop).trans
            (congrArg ((Scheme.ΓSpecIso (CommRingCat.of (BaseRing N))).inv ≫ ·) h1)
        exact congrArg CommRingCat.Hom.hom h2
      exact RingHom.Finite.of_comp_finite (hcomp.symm ▸ hH2_rf)
    have _ : IsFinite (Spec.map qf.appTop) := (IsFinite.SpecMap_iff qf.appTop).mpr hqf_rf
    have heq_qf : qf = H₂.X.left.isoSpec.hom ≫ Spec.map qf.appTop ≫ Q.X.left.isoSpec.inv := by
      rw [Scheme.isoSpec_inv_naturality qf, Iso.hom_inv_id_assoc]
    rw [heq_qf]; infer_instance
  have _ : Surjective qf := hq_surj
  have _ : IsFinite qf := hqf_fin
  have hfst_surj : Surjective (Limits.pullback.fst y.left qf) := inferInstance
  have hfst_isfin : IsFinite (Limits.pullback.fst y.left qf) := inferInstance
  let P : Scheme.{0} := Limits.pullback y.left qf
  let fst : P ⟶ Spec (CommRingCat.of k) := Limits.pullback.fst y.left qf
  let snd : P ⟶ H₂.X.left := Limits.pullback.snd y.left qf
  have _ : Surjective fst := hfst_surj
  have _ : IsFinite fst := hfst_isfin
  have _ : IsAffine P := isAffine_of_isAffineHom fst
  have hneP : Nonempty P := by
    obtain ⟨pt⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
    obtain ⟨p₀, _⟩ := fst.surjective pt
    exact ⟨p₀⟩
  have _ : Nontrivial Γ(P, ⊤) := by
    have _ : Nonempty (⊤ : P.Opens) := let ⟨p₀⟩ := hneP; ⟨⟨p₀, trivial⟩⟩
    infer_instance
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal Γ(P, ⊤)
  let _ : Field (Γ(P, ⊤) ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let φk : k →+* Γ(P, ⊤) :=
    (fst.appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let _ : Algebra k Γ(P, ⊤) := φk.toAlgebra
  let _ : Algebra k (Γ(P, ⊤) ⧸ 𝔪) := ((Ideal.Quotient.mk 𝔪).comp φk).toAlgebra
  have _ : IsScalarTower k Γ(P, ⊤) (Γ(P, ⊤) ⧸ 𝔪) := IsScalarTower.of_algebraMap_eq' rfl
  have hk_hom : Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom =
      (Spec (CommRingCat.of k)).isoSpec.hom :=
    AlgebraicGeometry.SpecMap_ΓSpecIso_hom (CommRingCat.of k)
  have hk_iso : (Spec (CommRingCat.of k)).isoSpec.inv =
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
    rw [← cancel_mono (Spec (CommRingCat.of k)).isoSpec.hom, Iso.inv_hom_id, ← hk_hom,
      ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  have hfst_fin : IsFinite (Spec.map (CommRingCat.ofHom φk)) := by
    have heq : P.isoSpec.inv ≫ fst = Spec.map (CommRingCat.ofHom φk) := by
      rw [← Scheme.isoSpec_inv_naturality fst, hk_iso, ← Spec.map_comp]; rfl
    rw [← heq]; infer_instance
  have _ : Module.Finite k Γ(P, ⊤) := by
    have _ : IsIntegralHom (Spec.map (CommRingCat.ofHom φk)) := inferInstance
    have _ : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φk)) := inferInstance
    have hf : φk.Finite := (IsFinite.SpecMap_iff (CommRingCat.ofHom φk)).mp hfst_fin
    exact hf
  have hfinQ : Module.Finite k (Γ(P, ⊤) ⧸ 𝔪) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ k 𝔪).toLinearMap
      Ideal.Quotient.mk_surjective
  have _ : Algebra.IsIntegral k (Γ(P, ⊤) ⧸ 𝔪) :=
    @Algebra.IsIntegral.of_finite k (Γ(P, ⊤) ⧸ 𝔪) _ _ _ hfinQ
  have hbij : Function.Bijective (algebraMap k (Γ(P, ⊤) ⧸ 𝔪)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ret : Γ(P, ⊤) →+* k :=
    ((RingEquiv.ofBijective (algebraMap k (Γ(P, ⊤) ⧸ 𝔪)) hbij).symm.toRingHom).comp
      (Ideal.Quotient.mk 𝔪)
  have hret_comp : ret.comp fst.appTop.hom = (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom := by
    ext c
    set c₀ : k := (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom c
    have hc : c = (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c₀ := by simp [c₀]
    rw [hc]
    change (RingEquiv.ofBijective (algebraMap k (Γ(P, ⊤) ⧸ 𝔪)) hbij).symm
      (algebraMap k (Γ(P, ⊤) ⧸ 𝔪) c₀) = c₀
    exact (RingEquiv.ofBijective _ hbij).symm_apply_apply c₀
  let sec : Spec (CommRingCat.of k) ⟶ P :=
    Spec.map (CommRingCat.ofHom ret) ≫ P.isoSpec.inv
  have hsec_fst : sec ≫ fst = 𝟙 _ := by
    have hnat := (Scheme.isoSpec_inv_naturality fst).symm
    have h2 : Spec.map (CommRingCat.ofHom ret) ≫ Spec.map fst.appTop =
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hret_comp)
    calc sec ≫ fst = Spec.map (CommRingCat.ofHom ret) ≫ P.isoSpec.inv ≫ fst :=
          Category.assoc _ _ _
      _ = (Spec.map (CommRingCat.ofHom ret) ≫ Spec.map fst.appTop) ≫
          (Spec (CommRingCat.of k)).isoSpec.inv := by rw [hnat, Category.assoc]
      _ = 𝟙 _ := by rw [h2, hk_iso, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  have hx_eq : (sec ≫ snd) ≫ qf = y.left := by
    have hcond : fst ≫ y.left = snd ≫ qf := Limits.pullback.condition
    rw [Category.assoc, ← hcond, ← Category.assoc sec fst y.left, hsec_fst]
    exact Category.id_comp y.left
  have hx_over : (sec ≫ snd) ≫ H₂.X.hom = (ptOver N k hNk).hom := by
    rw [← hqw, ← Category.assoc, hx_eq]
    exact Over.w y
  exact ⟨Over.homMk (sec ≫ snd) hx_over, Over.OverMorphism.ext hx_eq⟩

/-- Every admissible factor of `G` is `Z/pZ` (none can be `μ_p`). -/
private lemma all_factors_const_zmod {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hp_odd : Odd p)
    (G : let _ := Over.cartesianMonoidalCategory (baseScheme N)
         let _ := Over.braidedCategory (baseScheme N)
         CommGrp (Over (baseScheme N)))
    (hFrob : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ¬ ℓ ≡ 1 [MOD p] → ¬ ℓ ∣ N * p →
      let _ : Fact ℓ.Prime := ⟨hℓ⟩
      FrobeniusActsTrivially N G ℓ)
    (r : ℕ)
    (F : let _ := Over.cartesianMonoidalCategory (baseScheme N)
         let _ := Over.braidedCategory (baseScheme N)
         Fin (r + 1) → CommGrp (Over (baseScheme N)))
    (hFfin : ∀ j : Fin (r + 1), IsFiniteFlatGroupScheme (F j))
    (hFlast : let _ := Over.cartesianMonoidalCategory (baseScheme N)
              let _ := Over.braidedCategory (baseScheme N)
              Nonempty (F (Fin.last r) ≅ G))
    (Q : let _ := Over.cartesianMonoidalCategory (baseScheme N)
         let _ := Over.braidedCategory (baseScheme N)
         Fin r → CommGrp (Over (baseScheme N)))
    (hQadm : let _ : NeZero p := ⟨hp.ne_zero⟩
             ∀ j : Fin r, IsAdmissibleFactor (baseScheme N) p (Q j))
    (hQex : ∀ j : Fin r, IsFppfShortExact (F j.castSucc) (F j.succ) (Q j)) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    ∀ j : Fin r, IsConstOfGroup (baseScheme N) (Multiplicative (ZMod p)) (Q j) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := Over.cartesianMonoidalCategory (baseScheme N)
  let _ := Over.braidedCategory (baseScheme N)
  have hp3 : 3 ≤ p := by
    obtain ⟨m, rfl⟩ := hp_odd
    have := hp.two_le
    omega
  have hcop : (p - 1).Coprime p := by
    rw [Nat.coprime_self_sub_left hp.one_le]
    exact Nat.coprime_one_left p
  obtain ⟨ℓ, hℓgt, hℓp, hℓmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N * p) hp.ne_zero hcop
  have hℓ_not1 : ¬ ℓ ≡ 1 [MOD p] := by
    intro h1
    have h1pm1 : 1 ≡ p - 1 [MOD p] := h1.symm.trans hℓmod
    rw [Nat.modEq_iff_dvd' (by omega)] at h1pm1
    have := Nat.le_of_dvd (by omega) h1pm1
    omega
  have hNp_pos : 0 < N * p := Nat.mul_pos hN hp.pos
  have hℓ_ndvd : ¬ ℓ ∣ N * p := fun hd ↦ (Nat.le_of_dvd hNp_pos hd).not_gt hℓgt
  have hℓ_ndvdN : ¬ ℓ ∣ N := fun hd ↦ hℓ_ndvd (dvd_mul_of_dvd_left hd p)
  have hℓ_nep : ℓ ≠ p := fun he ↦ hℓ_ndvd (he ▸ dvd_mul_left p N)
  let _ : Fact ℓ.Prime := ⟨hℓp⟩
  let k : Type := AlgebraicClosure (ZMod ℓ)
  have _ : CharP k ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) k).injective ℓ
  have hNk : (N : k) ≠ 0 := fun h0 ↦ hℓ_ndvdN ((CharP.cast_eq_zero_iff k ℓ N).mp h0)
  have hpk : (p : k) ≠ 0 := fun h0 ↦ by
    have hdvd : ℓ ∣ p := (CharP.cast_eq_zero_iff k ℓ p).mp h0
    exact hℓ_nep ((hp.eq_one_or_self_of_dvd ℓ hdvd).resolve_left hℓp.ne_one)
  let T : Over (baseScheme N) := ptOver N k hNk
  let φ : T ⟶ T := ptEnd N hNk (frobenius k ℓ)
  have hFG : ∀ x : T ⟶ G.X, φ ≫ x = x := fun x ↦
    Over.OverMorphism.ext (hFrob ℓ hℓp hℓ_not1 hℓ_ndvd k x.left)
  obtain ⟨isoG⟩ := hFlast
  have hFtriv : ∀ (m : ℕ) (hm : m ≤ r) (x : T ⟶ (F ⟨r - m, by omega⟩).X), φ ≫ x = x := by
    intro m
    induction m with
    | zero =>
      intro _ x
      have h1 : (φ ≫ x) ≫ isoG.hom.hom.hom.hom = x ≫ isoG.hom.hom.hom.hom := by
        rw [Category.assoc, hFG (x ≫ isoG.hom.hom.hom.hom)]
      have _ : IsIso isoG.hom.hom.hom.hom :=
        ⟨isoG.inv.hom.hom.hom,
          congrArg (fun f ↦ f.hom.hom.hom) isoG.hom_inv_id,
          congrArg (fun f ↦ f.hom.hom.hom) isoG.inv_hom_id⟩
      exact (cancel_mono isoG.hom.hom.hom.hom).mp h1
    | succ m ih =>
      intro hm x
      let idx : Fin r := ⟨r - (m + 1), by omega⟩
      obtain ⟨i, _, _, _, _, hT⟩ := hQex idx
      apply (hT T).1
      dsimp only
      rw [Category.assoc]
      have hsucc : idx.succ = ⟨r - m, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
      have hih : ∀ y : T ⟶ (F idx.succ).X, φ ≫ y = y := by
        rw [hsucc]; exact ih (by omega)
      exact hih (x ≫ i.hom.hom.hom)
  have hFall : ∀ (j : Fin (r + 1)) (x : T ⟶ (F j).X), φ ≫ x = x := by
    intro j x
    have hjle : j.1 ≤ r := Nat.le_of_lt_succ j.2
    have hsub : r - (r - j.1) = j.1 := by omega
    have hgen : ∀ (j' : Fin (r + 1)), j' = ⟨r - (r - j.1), by omega⟩ →
        ∀ x' : T ⟶ (F j').X, φ ≫ x' = x' := by
      rintro _ rfl x'; exact hFtriv (r - j.1) (Nat.sub_le _ _) x'
    exact hgen j (Fin.ext hsub.symm) x
  intro _ j
  rcases (hQadm j).2 with hconst | hmu
  · exact hconst
  · exfalso
    obtain ⟨eMu, hnat⟩ := hmu
    obtain ⟨_, q, _, _, hq_surj, _⟩ := hQex j
    have hQtriv : ∀ y : T ⟶ (Q j).X, φ ≫ y = y := by
      intro y
      obtain ⟨x, rfl⟩ := fppf_surjective_on_algClosed N (F j.succ) (Q j)
        (hFfin j.succ).1 (hQadm j).1.1 q hq_surj k hNk y
      rw [← Category.assoc, hFall j.succ x]
    let eR : Γ(T.left, ⊤) ≃+* k := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
    have hroots_fixed : ∀ ζ : k, ζ ^ p = 1 → ζ ^ ℓ = ζ := by
      intro ζ hζ
      let _ : NeZero p := ⟨hp.ne_zero⟩
      let u : rootsOfUnity p Γ(T.left, ⊤) :=
        rootsOfUnity.mkOfPowEq (eR.symm ζ) (by rw [← map_pow, hζ, map_one])
      let y : T ⟶ (Q j).X := (eMu T).symm u
      have h1 := hnat φ y
      rw [hQtriv y, MulEquiv.apply_symm_apply] at h1
      have hu : ((u : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤)) = eR.symm ζ :=
        rootsOfUnity.coe_mkOfPowEq _
      rw [hu] at h1
      have h2 := congrArg eR h1
      rw [RingEquiv.apply_symm_apply] at h2
      have happ : eR (φ.left.appTop.hom (eR.symm ζ)) = ζ ^ ℓ := by
        have hcomp : (Spec.map (CommRingCat.ofHom (frobenius k ℓ))).appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of k)).hom =
            (Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫ CommRingCat.ofHom (frobenius k ℓ) :=
          Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (frobenius k ℓ))
        have hcomp2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
            (Spec.map (CommRingCat.ofHom (frobenius k ℓ))).appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of k)).hom =
            CommRingCat.ofHom (frobenius k ℓ) := by
          rw [hcomp, Iso.inv_hom_id_assoc]
        exact congrArg (fun f ↦ f.hom ζ) hcomp2
      rw [happ] at h2
      exact h2.symm
    classical
    have hsep : Separable (X ^ p - 1 : k[X]) :=
      separable_X_pow_sub_C (1 : k) hpk one_ne_zero
    have hsplits : Splits (X ^ p - 1 : k[X]) := IsAlgClosed.splits _
    have hcard_roots : (X ^ p - 1 : k[X]).roots.toFinset.card = p := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← hsplits.natDegree_eq_card_roots]
      exact natDegree_X_pow_sub_C (n := p) (r := (1 : k))
    have hex_ne1 : ∃ ζ ∈ (X ^ p - 1 : k[X]).roots.toFinset, ζ ≠ (1 : k) := by
      by_contra hall
      push Not at hall
      have hsub : (X ^ p - 1 : k[X]).roots.toFinset ⊆ {1} :=
        fun ζ hζ ↦ Finset.mem_singleton.mpr (hall ζ hζ)
      have hle := Finset.card_le_card hsub
      rw [hcard_roots, Finset.card_singleton] at hle
      omega
    obtain ⟨ζ, hζmem, hζ1⟩ := hex_ne1
    have hζpow : ζ ^ p = 1 := by
      have hroot : IsRoot (X ^ p - 1 : k[X]) ζ :=
        (mem_roots (by simpa using X_pow_sub_C_ne_zero hp.pos (1 : k))).mp
          (Multiset.mem_toFinset.mp hζmem)
      exact sub_eq_zero.mp (by simpa using hroot)
    have hord : orderOf ζ = p :=
      (hp.eq_one_or_self_of_dvd (orderOf ζ) (orderOf_dvd_of_pow_eq_one hζpow)).resolve_left
        fun h1 ↦ hζ1 (orderOf_eq_one_iff.mp h1)
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0, hp.ne_zero] at hζpow
    have hζlm1 : ζ ^ (ℓ - 1) = 1 := by
      have hfix := hroots_fixed ζ hζpow
      have hmul : ζ ^ (ℓ - 1) * ζ = 1 * ζ := by
        rw [← pow_succ, Nat.sub_add_cancel hℓp.one_le, hfix, one_mul]
      exact mul_right_cancel₀ hζ0 hmul
    have hdvd : p ∣ ℓ - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hζlm1
    exact hℓ_not1 ((Nat.modEq_iff_dvd' hℓp.one_le).mpr hdvd).symm

/-- A finite group whose every element has `p`-power order has `p`-power cardinality. -/
private lemma card_eq_prime_pow_of_forall_pow_eq_one {H : Type*} [Group H] [Finite H]
    {p m : ℕ} (hp : p.Prime) (hpow : ∀ g : H, g ^ (p ^ m) = 1) :
    ∃ k : ℕ, Nat.card H = p ^ k := by
  let _ : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  suffices hdvd : Fintype.card H ∣ p ^ Fintype.card H by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact ⟨k, hk⟩
  by_contra hndvd
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  obtain ⟨q, hqp, hqdvd, hqnep⟩ : ∃ q, q.Prime ∧ q ∣ Fintype.card H ∧ q ≠ p := by
    by_contra hall
    push Not at hall
    have hpp : ∀ q, q.Prime → q ∣ Fintype.card H → q = p := hall
    have ⟨k, hk⟩ : ∃ k, Fintype.card H = p ^ k :=
      ⟨(Fintype.card H).factorization p, by
        symm
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hpos.ne']
        rw [Finsupp.prod]
        by_cases hmem : p ∈ (Fintype.card H).factorization.support
        · rw [Finset.prod_eq_single p]
          · intro q hq hqp'
            have := Nat.mem_primeFactors.mp (Nat.support_factorization (Fintype.card H) ▸ hq)
            exact absurd (hpp q this.1 this.2.1) hqp'
          · intro hnp; exact absurd hmem hnp
        · have h1 : (Fintype.card H).factorization.support = ∅ := by
            refine Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ hmem ?_
            have := Nat.mem_primeFactors.mp (Nat.support_factorization (Fintype.card H) ▸ hq)
            rwa [← hpp q this.1 this.2.1]
          have h0 : (Fintype.card H).factorization p = 0 := Finsupp.notMem_support_iff.mp hmem
          rw [h1, h0, pow_zero, Finset.prod_empty]⟩
    apply hndvd
    rw [hk]
    exact Nat.pow_dvd_pow p (Nat.lt_pow_self hp.one_lt).le
  let _ : Fact q.Prime := ⟨hqp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card q hqdvd
  have hqdvdpm : q ∣ p ^ m := hg ▸ orderOf_dvd_of_pow_eq_one (hpow g)
  exact hqnep ((hp.eq_one_or_self_of_dvd q (hqp.dvd_of_dvd_pow hqdvdpm)).resolve_left hqp.ne_one)

/-- Inductive `p`-group control of the Galois image along a `Z/pZ`-filtration. -/
private lemma galois_image_prime_pow {Γ : Type*} [Group Γ] {p : ℕ} (hp : p.Prime) :
    ∀ (r : ℕ) (M : Fin (r + 1) → Type*) [∀ j, Group (M j)] [∀ j, MulDistribMulAction Γ (M j)]
      (iMap : ∀ j : Fin r, M j.castSucc →* M j.succ)
      (π : ∀ j : Fin r, M j.succ →* Multiplicative (ZMod p)),
      Nat.card (M 0) = 1 →
      (∀ j : Fin r, Function.Injective (iMap j)) →
      (∀ j : Fin r, Function.Surjective (π j)) →
      (∀ (j : Fin r) (x : M j.succ), (∃ y, iMap j y = x) ↔ π j x = 1) →
      (∀ (j : Fin r) (σ : Γ) (y : M j.castSucc), σ • iMap j y = iMap j (σ • y)) →
      (∀ (j : Fin r) (σ : Γ) (x : M j.succ), π j (σ • x) = π j x) →
      Finite (M (Fin.last r)) ∧ Nat.card (M (Fin.last r)) = p ^ r ∧
        ∃ k : ℕ, Nat.card (MulAction.toPermHom Γ (M (Fin.last r))).range = p ^ k := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro r
  induction r with
  | zero =>
    intro M _ _ _ _ hM0 _ _ _ _ _
    have hfin : Finite (M 0) := Nat.finite_of_card_ne_zero (by omega)
    have _ : Subsingleton (M 0) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have _ : Subsingleton (Equiv.Perm (M 0)) := inferInstance
    refine ⟨hfin, by rw [pow_zero]; exact hM0, 0, ?_⟩
    simp [Nat.card_unique]
  | succ r ih =>
    intro M _ _ iMap π hM0 hinj hsurj hex hi_eq hπ_eq
    obtain ⟨hfin_r, hcard_r, kr, hkr⟩ := ih (fun j ↦ M j.castSucc)
      (fun j ↦ iMap j.castSucc) (fun j ↦ π j.castSucc) hM0
      (fun j ↦ hinj j.castSucc) (fun j ↦ hsurj j.castSucc) (fun j ↦ hex j.castSucc)
      (fun j ↦ hi_eq j.castSucc) (fun j ↦ hπ_eq j.castSucc)
    let jL : Fin (r + 1) := Fin.last r
    have hcast : jL.castSucc = (Fin.last r).castSucc := rfl
    have hsucc : jL.succ = Fin.last (r + 1) := rfl
    let _ : Finite (M jL.castSucc) := hfin_r
    let Ksub : Subgroup (M jL.succ) := (π jL).ker
    have hrange_eq : (iMap jL).range = Ksub := by
      ext x; exact hex jL x
    have hKcard : Nat.card Ksub = p ^ r := by
      have heK : M jL.castSucc ≃ Ksub :=
        (Equiv.ofInjective (iMap jL) (hinj jL)).trans
          (Equiv.setCongr (congrArg SetLike.coe hrange_eq))
      rw [← Nat.card_congr heK, hcard_r]
    have _ : Finite Ksub := Nat.finite_of_card_ne_zero (hKcard ▸ pow_ne_zero r hp.ne_zero)
    have hQcard : Nat.card (M jL.succ ⧸ Ksub) = p := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (π jL) (hsurj jL)).toEquiv]
      simp
    have _ : Finite (M jL.succ ⧸ Ksub) :=
      Nat.finite_of_card_ne_zero (hQcard ▸ hp.ne_zero)
    have hfin_succ : Finite (M jL.succ) := by
      have hcard_pos : Nat.card (M jL.succ) = p ^ (r + 1) := by
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Ksub, hQcard, hKcard, pow_succ']
      exact Nat.finite_of_card_ne_zero (hcard_pos ▸ pow_ne_zero (r + 1) hp.ne_zero)
    let _ : Finite (M jL.succ) := hfin_succ
    have hcard_succ : Nat.card (M jL.succ) = p ^ (r + 1) := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Ksub, hQcard, hKcard, pow_succ']
    let Hsucc := (MulAction.toPermHom Γ (M jL.succ)).range
    let Hr := (MulAction.toPermHom Γ (M jL.castSucc)).range
    have _ : Finite Hsucc := inferInstance
    have _ : Finite Hr := inferInstance
    have hres_ex : ∀ τ : Hsucc, ∃ τ₀ : Hr, ∀ y : M jL.castSucc,
        (τ : Equiv.Perm (M jL.succ)) (iMap jL y) =
          iMap jL ((τ₀ : Equiv.Perm (M jL.castSucc)) y) := by
      rintro ⟨_, σ, rfl⟩
      exact ⟨⟨MulAction.toPermHom Γ (M jL.castSucc) σ, σ, rfl⟩, fun y ↦ hi_eq jL σ y⟩
    have hres_uniq : ∀ (τ : Hsucc) (τ₁ τ₂ : Hr),
        (∀ y, (τ : Equiv.Perm _) (iMap jL y) = iMap jL ((τ₁ : Equiv.Perm _) y)) →
        (∀ y, (τ : Equiv.Perm _) (iMap jL y) = iMap jL ((τ₂ : Equiv.Perm _) y)) →
        τ₁ = τ₂ := by
      intro τ τ₁ τ₂ h1 h2
      ext y
      exact hinj jL ((h1 y).symm.trans (h2 y))
    choose resFn hresFn using hres_ex
    let res : Hsucc →* Hr :=
      { toFun := resFn
        map_one' := hres_uniq 1 (resFn 1) 1 (hresFn 1) (fun _ ↦ rfl)
        map_mul' := fun a b ↦ hres_uniq (a * b) (resFn (a * b)) (resFn a * resFn b)
          (hresFn (a * b)) (fun y ↦ by
            change a.1 (b.1 (iMap jL y)) = iMap jL ((resFn a).1 ((resFn b).1 y))
            rw [hresFn b y, hresFn a]) }
    have hker_pow : ∀ τ : res.ker, τ ^ (p ^ r) = 1 := by
      rintro ⟨τ, hτker⟩
      apply Subtype.ext; apply Subtype.ext; ext x
      obtain ⟨σ, hστ⟩ := τ.2
      have hfix : ∀ z ∈ Ksub, τ.1 z = z := by
        intro z hz
        obtain ⟨y, rfl⟩ := (hex jL z).mpr hz
        have h1 := hresFn τ y
        change τ.1 (iMap jL y) = iMap jL ((res τ).1 y) at h1
        rw [hτker] at h1
        exact h1
      have hmul : ∀ a b : M jL.succ, τ.1 (a * b) = τ.1 a * τ.1 b := by
        intro a b; rw [← hστ]; exact smul_mul' σ a b
      let c : M jL.succ := τ.1 x * x⁻¹
      have hcK : c ∈ Ksub := by
        change π jL (τ.1 x * x⁻¹) = 1
        rw [map_mul, map_inv, ← hστ]
        change π jL (σ • x) * (π jL x)⁻¹ = 1
        rw [hπ_eq jL σ x, mul_inv_cancel]
      have hiter : ∀ n : ℕ, (τ.1 ^ n) x = c ^ n * x := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ', Equiv.Perm.mul_apply, ihn, hmul,
            show τ.1 (c ^ n) = c ^ n from hfix (c ^ n) (Ksub.pow_mem hcK n),
            show τ.1 x = c * x by simp [c], ← mul_assoc, ← pow_succ]
      have hcpow : (⟨c, hcK⟩ : Ksub) ^ (p ^ r) = 1 := by
        let _ : Fintype Ksub := Fintype.ofFinite Ksub
        rw [← hKcard, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      have hcpow' : c ^ (p ^ r) = 1 := congrArg Subtype.val hcpow
      change (τ.1 ^ (p ^ r)) x = x
      rw [hiter (p ^ r), hcpow', one_mul]
    obtain ⟨k₁, hk₁⟩ := card_eq_prime_pow_of_forall_pow_eq_one hp hker_pow
    have hrange_dvd : Nat.card res.range ∣ p ^ kr := hkr ▸ Subgroup.card_subgroup_dvd_card res.range
    obtain ⟨k₂, _, hk₂⟩ := (Nat.dvd_prime_pow hp).mp hrange_dvd
    refine ⟨hfin_succ, hcard_succ, k₂ + k₁, ?_⟩
    have hcard_H : Nat.card Hsucc = Nat.card res.range * Nat.card res.ker := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange res).toEquiv]
      exact Subgroup.card_eq_card_quotient_mul_card_subgroup res.ker
    change Nat.card Hsucc = p ^ (k₂ + k₁)
    rw [hcard_H, hk₂, hk₁, pow_add]

/-- Every `Gal(Q^alg / Q)`-orbit on `G(Q^alg)` has `p`-power cardinality. -/
private lemma qbar_orbits_prime_pow {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hp_odd : Odd p)
    (G : let _ := Over.cartesianMonoidalCategory (baseScheme N)
         let _ := Over.braidedCategory (baseScheme N)
         CommGrp (Over (baseScheme N)))
    (hAdm : let _ : NeZero p := ⟨hp.ne_zero⟩
            IsAdmissiblePGroup (baseScheme N) p G)
    (hFrob : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ¬ ℓ ≡ 1 [MOD p] → ¬ ℓ ∣ N * p →
      let _ : Fact ℓ.Prime := ⟨hℓ⟩
      FrobeniusActsTrivially N G ℓ) :
    let Qbar : Type := AlgebraicClosure ℚ
    let hNQ : (N : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    let T : Over (baseScheme N) := ptOver N Qbar hNQ
    ∃ k : ℕ, ∀ x : T ⟶ G.X,
      Nat.card (Set.range fun σ : Qbar ≃ₐ[ℚ] Qbar ↦
        ptEnd N hNQ σ.toRingEquiv.toRingHom ≫ x) ∣ p ^ k := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := Over.cartesianMonoidalCategory (baseScheme N)
  let _ := Over.braidedCategory (baseScheme N)
  intro Qbar hNQ T
  obtain ⟨_, r, F, hFfin, ⟨iso0⟩, ⟨isoLast⟩, hstep⟩ := hAdm
  choose Q hQadm hQex using hstep
  have hQconst := all_factors_const_zmod hN hp hp_odd G hFrob r F hFfin ⟨isoLast⟩ Q hQadm hQex
  let Γ : Type := Qbar ≃ₐ[ℚ] Qbar
  let actOn : ∀ H : CommGrp (Over (baseScheme N)), MulDistribMulAction Γ (T ⟶ H.X) := fun H ↦
    { smul := fun σ x ↦ ptEnd N hNQ σ.toRingEquiv.toRingHom ≫ x
      one_smul := fun x ↦ by
        have hid : ptEnd N hNQ (1 : Γ).toRingEquiv.toRingHom = 𝟙 T := by
          apply Over.OverMorphism.ext
          change Spec.map (CommRingCat.ofHom (RingHom.id Qbar)) = 𝟙 (Spec (CommRingCat.of Qbar))
          exact Spec.map_id (CommRingCat.of Qbar)
        change ptEnd N hNQ (1 : Γ).toRingEquiv.toRingHom ≫ x = x
        rw [hid, Category.id_comp]
      mul_smul := fun σ₁ σ₂ x ↦ by
        have hcomp : ptEnd N hNQ (σ₁ * σ₂).toRingEquiv.toRingHom =
            ptEnd N hNQ σ₁.toRingEquiv.toRingHom ≫ ptEnd N hNQ σ₂.toRingEquiv.toRingHom := by
          apply Over.OverMorphism.ext
          have hrc : (σ₁ * σ₂).toRingEquiv.toRingHom =
              σ₁.toRingEquiv.toRingHom.comp σ₂.toRingEquiv.toRingHom := rfl
          change Spec.map (CommRingCat.ofHom (σ₁ * σ₂).toRingEquiv.toRingHom) =
            Spec.map (CommRingCat.ofHom σ₁.toRingEquiv.toRingHom) ≫
              Spec.map (CommRingCat.ofHom σ₂.toRingEquiv.toRingHom)
          rw [hrc, CommRingCat.ofHom_comp]
          exact Spec.map_comp (CommRingCat.ofHom σ₂.toRingEquiv.toRingHom)
            (CommRingCat.ofHom σ₁.toRingEquiv.toRingHom)
        change ptEnd N hNQ (σ₁ * σ₂).toRingEquiv.toRingHom ≫ x = _
        rw [hcomp, Category.assoc]; rfl
      smul_mul := fun _ _ _ ↦ MonObj.comp_mul _ _ _
      smul_one := fun _ ↦ MonObj.comp_one _ }
  let _ : ∀ j : Fin (r + 1), MulDistribMulAction Γ (T ⟶ (F j).X) := fun j ↦ actOn (F j)
  let _ : MulDistribMulAction Γ (T ⟶ G.X) := actOn G
  choose iHom qHom _ _ hqSurj hTex using hQex
  choose eQ heQ using hQconst
  obtain ⟨pt₀⟩ : Nonempty T.left :=
    (inferInstance : Nonempty (Spec (CommRingCat.of Qbar)))
  have hsubT : Subsingleton T.left :=
    (inferInstance : Subsingleton (Spec (CommRingCat.of Qbar)))
  let _ : TopologicalSpace (Multiplicative (ZMod p)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod p)) := ⟨rfl⟩
  let evalPt : LocallyConstant T.left (Multiplicative (ZMod p)) ≃* Multiplicative (ZMod p) :=
    { toFun := fun f ↦ f pt₀
      invFun := fun a ↦ LocallyConstant.const T.left a
      left_inv := fun f ↦ by ext z; rw [@Subsingleton.elim _ hsubT z pt₀]; rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let iMap : ∀ j : Fin r, (T ⟶ (F j.castSucc).X) →* (T ⟶ (F j.succ).X) := fun j ↦
    { toFun := fun f ↦ f ≫ (iHom j).hom.hom.hom
      map_one' := MonObj.one_comp _
      map_mul' := fun a b ↦ MonObj.mul_comp a b _ }
  let π : ∀ j : Fin r, (T ⟶ (F j.succ).X) →* Multiplicative (ZMod p) := fun j ↦
    evalPt.toMonoidHom.comp ((eQ j T).toMonoidHom.comp
      { toFun := fun g ↦ g ≫ (qHom j).hom.hom.hom
        map_one' := MonObj.one_comp _
        map_mul' := fun a b ↦ MonObj.mul_comp a b _ })
  have hM0 : Nat.card (T ⟶ (F 0).X) = 1 := by
    have e0 : (T ⟶ (F 0).X) ≃ (T ⟶ (CommGrp.trivial (Over (baseScheme N))).X) :=
      { toFun := fun f ↦ f ≫ iso0.hom.hom.hom.hom
        invFun := fun g ↦ g ≫ iso0.inv.hom.hom.hom
        left_inv := fun f ↦ by
          dsimp only
          rw [Category.assoc,
            show iso0.hom.hom.hom.hom ≫ iso0.inv.hom.hom.hom = 𝟙 _ from
              congrArg (fun h ↦ h.hom.hom.hom) iso0.hom_inv_id, Category.comp_id]
        right_inv := fun g ↦ by
          dsimp only
          rw [Category.assoc,
            show iso0.inv.hom.hom.hom ≫ iso0.hom.hom.hom.hom = 𝟙 _ from
              congrArg (fun h ↦ h.hom.hom.hom) iso0.inv_hom_id, Category.comp_id] }
    have _ : Unique (T ⟶ (CommGrp.trivial (Over (baseScheme N))).X) :=
      { default := CartesianMonoidalCategory.toUnit T
        uniq := fun _ ↦ CartesianMonoidalCategory.toUnit_unique _ _ }
    rw [Nat.card_congr e0]
    exact Nat.card_unique
  have hπ_surj : ∀ j : Fin r, Function.Surjective (π j) := by
    intro j a
    obtain ⟨x, hx⟩ := fppf_surjective_on_algClosed N (F j.succ) (Q j)
      (hFfin j.succ).1 (hQadm j).1.1 (qHom j) (hqSurj j) Qbar hNQ
      ((eQ j T).symm (evalPt.symm a))
    refine ⟨x, ?_⟩
    simp [π, hx]
  have hex : ∀ (j : Fin r) (x : T ⟶ (F j.succ).X), (∃ y, iMap j y = x) ↔ π j x = 1 := by
    intro j x
    change (∃ y, y ≫ (iHom j).hom.hom.hom = x) ↔ π j x = 1
    rw [(hTex j T).2 x]
    exact ⟨fun h ↦ by simp [π, h], fun h ↦
      (map_eq_one_iff (eQ j T) (eQ j T).injective).mp
        ((map_eq_one_iff evalPt evalPt.injective).mp h)⟩
  have hπ_triv : ∀ (j : Fin r) (σ : Γ) (x : T ⟶ (F j.succ).X), π j (σ • x) = π j x := by
    intro j σ x
    dsimp [π, evalPt]
    change eQ j T (ptEnd N hNQ σ.toRingEquiv.toRingHom ≫
      (x ≫ (qHom j).hom.hom.hom)) pt₀ = _
    rw [heQ j (ptEnd N hNQ σ.toRingEquiv.toRingHom)
      (x ≫ (qHom j).hom.hom.hom) pt₀]
    exact congrArg (eQ j T (x ≫ (qHom j).hom.hom.hom)) (@Subsingleton.elim _ hsubT _ pt₀)
  obtain ⟨hfinL, _, k, hk⟩ := galois_image_prime_pow (Γ := Γ) hp r (fun j ↦ T ⟶ (F j).X) iMap π
    hM0 (fun j ↦ (hTex j T).1) hπ_surj hex (fun _ _ _ ↦ (Category.assoc _ _ _).symm) hπ_triv
  let _ : Finite (T ⟶ (F (Fin.last r)).X) := hfinL
  refine ⟨k, fun x ↦ ?_⟩
  let y : T ⟶ (F (Fin.last r)).X := x ≫ isoLast.inv.hom.hom.hom
  let H := (MulAction.toPermHom Γ (T ⟶ (F (Fin.last r)).X)).range
  have _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (MulAction.orbit H y) := Fintype.ofFinite _
  let _ : Fintype (MulAction.stabilizer H y) := Fintype.ofFinite _
  have horb_dvd : Nat.card (MulAction.orbit H y) ∣ p ^ k := by
    rw [← hk, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact ⟨Fintype.card (MulAction.stabilizer H y),
      (MulAction.card_orbit_mul_card_stabilizer_eq_card_group H y).symm⟩
  have hbij : (Set.range fun σ : Qbar ≃ₐ[ℚ] Qbar ↦ ptEnd N hNQ σ.toRingEquiv.toRingHom ≫ x) ≃
      MulAction.orbit H y := by
    refine Equiv.ofBijective (fun z ↦ ⟨z.1 ≫ isoLast.inv.hom.hom.hom, ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨σ, hσ⟩ := z.2
      refine ⟨⟨MulAction.toPermHom Γ _ σ, σ, rfl⟩, ?_⟩
      change ptEnd N hNQ σ.toRingEquiv.toRingHom ≫ (x ≫ isoLast.inv.hom.hom.hom) = _
      dsimp only at hσ; rw [← Category.assoc, hσ]
    · rintro ⟨z₁, _⟩ ⟨z₂, _⟩ h
      apply Subtype.ext
      have h1 : z₁ ≫ isoLast.inv.hom.hom.hom = z₂ ≫ isoLast.inv.hom.hom.hom :=
        congrArg Subtype.val h
      have h2 := congrArg (fun f ↦ f ≫ isoLast.hom.hom.hom.hom) h1
      simpa [Category.assoc,
        show isoLast.inv.hom.hom.hom ≫ isoLast.hom.hom.hom.hom = 𝟙 _ from
          congrArg (fun g ↦ g.hom.hom.hom) isoLast.inv_hom_id] using h2
    · rintro ⟨w, ⟨_, σ, rfl⟩, rfl⟩
      refine ⟨⟨ptEnd N hNQ σ.toRingEquiv.toRingHom ≫ x,
        σ, rfl⟩, ?_⟩
      apply Subtype.ext
      exact Category.assoc _ _ _
  rwa [Nat.card_congr hbij]

end GeometricPoints

/-! ### Section 3: Generic fiber splitting and descent to `Z[1/N]` -/

/-- Every simple factor of the generic fiber algebra `ℚ ⊗_{ℤ[1/N]} A` has degree `1` over `ℚ`. -/
private noncomputable def liftAlgClosed (F E M : Type) [Field F] [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] [Field M] [Algebra F M] [IsAlgClosed M] : E →ₐ[F] M :=
  IsAlgClosed.lift

private lemma clear_rat_poly_den (Q : ℚ[X]) :
    ∃ (D : ℕ) (P : ℤ[X]), 0 < D ∧
      P.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * Q := by
  let D : ℕ := ∏ n ∈ Q.support, (Q.coeff n).den
  have hD : 0 < D := Finset.prod_pos fun n _ ↦ (Q.coeff n).pos
  have hDi : ∀ n : ℕ, ∃ z : ℤ, (D : ℚ) * Q.coeff n = z := by
    intro n
    by_cases hn : n ∈ Q.support
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun m ↦ (Q.coeff m).den) hn
      refine ⟨(k : ℤ) * (Q.coeff n).num, ?_⟩
      have hDk : D = (Q.coeff n).den * k := hk
      rw [hDk, Nat.cast_mul, mul_comm ((Q.coeff n).den : ℚ), mul_assoc,
        Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hn]⟩
  choose zf hzf using hDi
  refine ⟨D, ∑ n ∈ Q.support, Polynomial.monomial n (zf n), hD, ?_⟩
  ext n
  simp only [Polynomial.map_sum, Polynomial.map_monomial, eq_intCast,
    finsetSum_coeff, coeff_monomial, coeff_C_mul]
  by_cases hn : n ∈ Q.support
  · simp [hn, ← hzf n]
  · simp [hn, Polynomial.notMem_support_iff.mp hn]

private lemma exists_nat_mul_eq_int_aeval {K : Type} [Field K] [CharZero K] {α : K}
    (hα : Algebra.adjoin ℚ {α} = ⊤) (x : K) :
    ∃ (D : ℕ) (P : ℤ[X]), 0 < D ∧ (D : K) * x = aeval α P := by
  have hx : x ∈ (Polynomial.aeval (R := ℚ) α).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval ℚ α, hα]; trivial
  obtain ⟨Q, hQ⟩ := hx
  obtain ⟨D, P, hD, hPQ⟩ := clear_rat_poly_den Q
  refine ⟨D, P, hD, ?_⟩
  have haev : aeval α P = (Polynomial.aeval (R := ℚ) α) (P.map (Int.castRingHom ℚ)) := by
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = algebraMap ℤ K :=
      RingHom.ext_int _ _
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  have hQ' : (Polynomial.aeval (R := ℚ) α) Q = x := hQ
  rw [haev, hPQ, map_mul, Polynomial.aeval_C, map_natCast, hQ']

private lemma natDegree_minpoly_int_of_adjoin {K : Type} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [NumberField K]
    (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
  have hf_monic : (minpoly ℤ θ).Monic := minpoly.monic θ.isIntegral
  have hf_Q : (minpoly ℤ θ).map (Int.castRingHom ℚ) = minpoly ℚ (θ : K) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral).symm
  have h1 : (minpoly ℤ θ).natDegree = (minpoly ℚ (θ : K)).natDegree := by
    rw [← hf_Q, hf_monic.natDegree_map]
  have hint : IsIntegral ℚ (θ : K) := Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K)
  let pb : PowerBasis ℚ K := (Algebra.adjoin.powerBasis' hint).map
    ((Subalgebra.equivOfEq _ _ hθ).trans Subalgebra.topEquiv)
  have hdim : pb.dim = (minpoly ℚ (θ : K)).natDegree := by
    change (Algebra.adjoin.powerBasis' hint).dim = _
    exact Algebra.adjoin.powerBasis'_dim hint
  exact h1.trans (hdim.symm.trans pb.finrank.symm)

private lemma exponent_ne_zero_of_adjoin {K : Type} [Field K] [CharZero K] [NumberField K]
    (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    RingOfIntegers.exponent θ ≠ 0 := by
  obtain ⟨genO, hgenO⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 K)
  have hmulO : ∀ u : 𝓞 K, ∃ m : ℕ, 0 < m ∧ (m : 𝓞 K) * u ∈ Algebra.adjoin ℤ {θ} := by
    intro u
    obtain ⟨D, P, hD, hDP⟩ := exists_nat_mul_eq_int_aeval hθ (u : K)
    refine ⟨D, hD, ?_⟩
    have heq_u : aeval θ P = (D : 𝓞 K) * u := by
      apply NumberField.RingOfIntegers.coe_injective
      have hcast : algebraMap (𝓞 K) K (aeval θ P) = aeval (θ : K) P := by
        have hcomp : (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ K :=
          RingHom.ext_int _ _
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def, hcomp]
      have hrhs : algebraMap (𝓞 K) K ((D : 𝓞 K) * u) = (D : K) * (u : K) := by
        rw [map_mul, map_natCast]
      change algebraMap (𝓞 K) K (aeval θ P) = algebraMap (𝓞 K) K ((D : 𝓞 K) * u)
      rw [hcast, hrhs, hDP]
    exact heq_u ▸ aeval_mem_adjoin_singleton ℤ θ
  choose mO hmO hmO_mem using hmulO
  let M₀ : ℕ := ∏ u ∈ genO, mO u
  have hM₀_pos : 0 < M₀ := Finset.prod_pos fun u _ ↦ hmO u
  have hM₀_cond : (M₀ : 𝓞 K) ∈ conductor ℤ θ := by
    rw [mem_conductor_iff]
    intro x
    have hx : x ∈ Submodule.span ℤ (↑genO : Set (𝓞 K)) := hgenO ▸ Submodule.mem_top
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun y z _ _ hy hz ↦ by rw [mul_add]; exact Subalgebra.add_mem _ hy hz)
      (fun z y _ hy ↦ by
        rw [zsmul_eq_mul, ← mul_assoc, mul_comm (M₀ : 𝓞 K), mul_assoc, ← zsmul_eq_mul]
        exact Subalgebra.smul_mem _ hy z) hx
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem mO hu
    change (M₀ : 𝓞 K) * u ∈ _
    have hMk : M₀ = mO u * k := hk
    rw [hMk, Nat.cast_mul, mul_comm (mO u : 𝓞 K), mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ k) (hmO_mem u)
  have hne_bot : Ideal.under ℤ (conductor ℤ θ) ≠ ⊥ := by
    intro hbot
    have hmem : (M₀ : ℤ) ∈ Ideal.under ℤ (conductor ℤ θ) := by
      simpa [Ideal.mem_comap] using hM₀_cond
    rw [hbot, Ideal.mem_bot] at hmem
    exact hM₀_pos.ne' (Int.ofNat.inj hmem)
  exact mt Ideal.absNorm_eq_zero_iff.mp hne_bot

private lemma int_poly_bezout_of_sep (f : ℤ[X])
    (hsep : IsCoprime (f.map (Int.castRingHom ℚ)) (f.map (Int.castRingHom ℚ)).derivative) :
    ∃ (D₃ : ℕ) (U₀ V₀ : ℤ[X]), 0 < D₃ ∧
      U₀ * f + V₀ * f.derivative = Polynomial.C (D₃ : ℤ) := by
  obtain ⟨uQ, vQ, huv⟩ := hsep
  obtain ⟨Du, Pu, hDu, hPu⟩ := clear_rat_poly_den uQ
  obtain ⟨Dv, Pv, hDv, hPv⟩ := clear_rat_poly_den vQ
  refine ⟨Du * Dv, Polynomial.C (Dv : ℤ) * Pu, Polynomial.C (Du : ℤ) * Pv,
    Nat.mul_pos hDu hDv, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
    hPu, hPv, ← Polynomial.derivative_map]
  simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul]
  have hlhs : C (Dv : ℚ) * (C (Du : ℚ) * uQ) * f.map (Int.castRingHom ℚ) +
      C (Du : ℚ) * (C (Dv : ℚ) * vQ) * (f.map (Int.castRingHom ℚ)).derivative =
      C (Du : ℚ) * C (Dv : ℚ) *
        (uQ * f.map (Int.castRingHom ℚ) +
          vQ * (f.map (Int.castRingHom ℚ)).derivative) := by ring
  rw [hlhs, huv, mul_one, ← C_mul]; push_cast; rfl

private lemma generic_fiber_factor_finrank_one {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hp_odd : Odd p)
    (G : let _ := Over.cartesianMonoidalCategory (baseScheme N)
         let _ := Over.braidedCategory (baseScheme N)
         CommGrp (Over (baseScheme N)))
    (_hFin : IsFinite G.X.hom)
    (hFrob : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ¬ ℓ ≡ 1 [MOD p] → ¬ ℓ ∣ N * p →
      let _ : Fact ℓ.Prime := ⟨hℓ⟩
      FrobeniusActsTrivially N G ℓ)
    (k_orb : ℕ)
    (horb : let Qbar : Type := AlgebraicClosure ℚ
            let hNQ : (N : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
            ∀ x : ptOver N Qbar hNQ ⟶ G.X,
              Nat.card (Set.range fun σ : Qbar ≃ₐ[ℚ] Qbar ↦
                ptEnd N hNQ σ.toRingEquiv.toRingHom ≫ x) ∣ p ^ k_orb)
    (A : Type) [CommRing A] [Algebra (BaseRing N) A] [hAfin : Module.Finite (BaseRing N) A]
    (hAiso : G.X.left ≅ Spec (CommRingCat.of A))
    (hAover : hAiso.inv ≫ G.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap (BaseRing N) A)))
    [Algebra (BaseRing N) ℚ]
    (hRQ_int : ∀ z : ℤ, algebraMap (BaseRing N) ℚ (algebraMap ℤ (BaseRing N) z) = (z : ℚ))
    (K : Type) [Field K] [instAlgQK : Algebra ℚ K] [instFD : FiniteDimensional ℚ K]
    (πK : ℚ ⊗[BaseRing N] A →ₐ[ℚ] K) (hπK_surj : Function.Surjective πK) :
    Module.finrank ℚ K = 1 := by
  have _ := hRQ_int
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hAlgEq : instAlgQK = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst hAlgEq
  have _ : NumberField K := ⟨⟩
  have hp3 : 3 ≤ p := by
    obtain ⟨m, rfl⟩ := hp_odd; have := hp.two_le; omega
  -- Step 1: `[K : ℚ]` divides `p ^ k_orb`.
  let Qbar : Type := AlgebraicClosure ℚ
  have hNQ : (N : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let _ : Algebra (BaseRing N) Qbar := (baseToField N Qbar hNQ).toAlgebra
  let toPt : (K →ₐ[ℚ] Qbar) → (ptOver N Qbar hNQ ⟶ G.X) := fun emb ↦
    let fA : A →+* Qbar :=
      emb.toRingHom.comp (πK.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := BaseRing N) (A := ℚ) (B := A)).toRingHom)
    Over.homMk (Spec.map (CommRingCat.ofHom fA) ≫ hAiso.inv) (by
      dsimp [ptOver]
      rw [Category.assoc, hAover]
      have hc := (Spec.map_comp (CommRingCat.ofHom (algebraMap (BaseRing N) A))
        (CommRingCat.ofHom fA)).symm
      rw [← CommRingCat.ofHom_comp,
        baseToField_unique N hNQ (fA.comp (algebraMap (BaseRing N) A))] at hc
      exact hc)
  have htoPt_inj : Function.Injective toPt := by
    intro e₁ e₂ heq
    have hleft : (toPt e₁).left ≫ hAiso.hom = (toPt e₂).left ≫ hAiso.hom := by rw [heq]
    change (Spec.map _ ≫ hAiso.inv) ≫ hAiso.hom =
      (Spec.map _ ≫ hAiso.inv) ≫ hAiso.hom at hleft
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, Iso.inv_hom_id, Category.comp_id] at hleft
    have hring := Spec.map_injective hleft
    have hAeq : ∀ a : A, e₁ (πK (1 ⊗ₜ[BaseRing N] a)) = e₂ (πK (1 ⊗ₜ[BaseRing N] a)) :=
      fun a ↦ congrArg (fun f ↦ f.hom a) hring
    ext z
    obtain ⟨t, rfl⟩ := hπK_surj z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul q a =>
      have : q ⊗ₜ[BaseRing N] a = q • (1 ⊗ₜ[BaseRing N] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, map_smul, Algebra.smul_def, map_mul, map_mul,
        e₁.commutes, e₂.commutes, hAeq a]
    | add u v hu hv => simp [map_add, hu, hv]
  let emb₀ : K →ₐ[ℚ] Qbar := IsAlgClosed.lift
  have hrange_eq : Set.range toPt =
      Set.range (fun σ : Qbar ≃ₐ[ℚ] Qbar ↦ ptEnd N hNQ σ.toRingEquiv.toRingHom ≫ toPt emb₀) := by
    ext pt
    constructor
    · rintro ⟨emb, rfl⟩
      have hAlgQ : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
      let instK1 : Algebra K Qbar := emb₀.toRingHom.toAlgebra
      have hST1 : @IsScalarTower ℚ K Qbar _ instK1.toSMul _ :=
        @IsScalarTower.of_algebraMap_eq' ℚ K Qbar _ _ _ _ instK1 _
          (RingHom.ext fun q ↦ (emb₀.commutes q).symm)
      have hAlgK : @Algebra.IsAlgebraic K Qbar _ _ instK1 :=
        @Algebra.IsAlgebraic.tower_top ℚ K Qbar _ _ _ _ instK1 _ hST1 hAlgQ
      let instK2 : Algebra K Qbar := emb.toRingHom.toAlgebra
      let φK : @AlgHom K Qbar Qbar _ _ _ instK1 instK2 :=
        @liftAlgClosed K Qbar Qbar _ _ instK1 hAlgK _ instK2 inferInstance
      let φQ : Qbar →ₐ[ℚ] Qbar :=
        { toRingHom := @AlgHom.toRingHom K Qbar Qbar _ _ _ instK1 instK2 φK
          commutes' := fun q ↦ by
            have h1 := @AlgHom.commutes K Qbar Qbar _ _ _ instK1 instK2 φK (algebraMap ℚ K q)
            change φK (emb₀ (algebraMap ℚ K q)) = emb (algebraMap ℚ K q) at h1
            rwa [emb₀.commutes q, emb.commutes q] at h1 }
      let σ : Qbar ≃ₐ[ℚ] Qbar := by
        have _ : Algebra.IsAlgebraic ℚ Qbar := hAlgQ
        exact AlgEquiv.ofBijective φQ (Algebra.IsAlgebraic.algHom_bijective φQ)
      have hσ : ∀ z : K, σ (emb₀ z) = emb z := fun z ↦
        @AlgHom.commutes K Qbar Qbar _ _ _ instK1 instK2 φK z
      refine ⟨σ, Over.OverMorphism.ext ?_⟩
      let f0 : A →+* Qbar := emb₀.toRingHom.comp (πK.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := BaseRing N) (A := ℚ) (B := A)).toRingHom)
      let f1 : A →+* Qbar := emb.toRingHom.comp (πK.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := BaseRing N) (A := ℚ) (B := A)).toRingHom)
      have hcomp_f : σ.toRingEquiv.toRingHom.comp f0 = f1 := by
        ext a; exact hσ (πK (1 ⊗ₜ a))
      change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom f0) ≫ hAiso.inv) =
        Spec.map (CommRingCat.ofHom f1) ≫ hAiso.inv
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_f]
    · rintro ⟨σ, rfl⟩
      refine ⟨σ.toAlgHom.comp emb₀, Over.OverMorphism.ext ?_⟩
      let f0 : A →+* Qbar := emb₀.toRingHom.comp (πK.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := BaseRing N) (A := ℚ) (B := A)).toRingHom)
      change Spec.map (CommRingCat.ofHom (σ.toRingEquiv.toRingHom.comp f0)) ≫ hAiso.inv =
        Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
          (Spec.map (CommRingCat.ofHom f0) ≫ hAiso.inv)
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hd_dvd : Module.finrank ℚ K ∣ p ^ k_orb := by
    have hcard_emb : Nat.card (K →ₐ[ℚ] Qbar) = Module.finrank ℚ K :=
      Nat.card_eq_fintype_card.trans (AlgHom.card ℚ K Qbar)
    rw [← hcard_emb, ← Nat.card_range_of_injective htoPt_inj, hrange_eq]
    exact horb (toPt emb₀)
  obtain ⟨a_exp, _, hda⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd
  rcases a_exp with _ | a_exp
  · simpa using hda
  -- Step 2: Otherwise `[K : ℚ] ≥ p`; contradict `finrank_lt_of_splits_outside_one_mod`.
  exfalso
  have hd_ge : p ≤ Module.finrank ℚ K := by
    rw [hda, pow_succ']
    exact Nat.le_mul_of_pos_right p (Nat.pow_pos hp.pos)
  -- Choose an algebraic integer `θ : 𝓞 K` generating `K / ℚ` of the form `πK (1 ⊗ a₀)`.
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨c₁, hα₁_int⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) α₀
      (Algebra.IsIntegral.isIntegral (R := ℚ) α₀)
  have hc₁0 : (c₁ : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c₁.2
  let α₁ : K := (c₁ : ℤ) • α₀
  obtain ⟨t₀, ht₀⟩ := hπK_surj α₁
  have hex_clear : ∀ t : ℚ ⊗[BaseRing N] A,
      ∃ m : ℕ, 0 < m ∧ ∃ a : A, (m : ℚ) • t = 1 ⊗ₜ[BaseRing N] a := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨1, Nat.one_pos, 0, by simp⟩
    | tmul q a =>
      refine ⟨q.den, q.pos, (q.num : BaseRing N) • a, ?_⟩
      have hq : (q.den : ℚ) * q = (q.num : ℚ) := Rat.den_mul_eq_num q
      have hsm : (q.num : ℚ) ⊗ₜ[BaseRing N] a =
          (1 : ℚ) ⊗ₜ[BaseRing N] ((q.num : BaseRing N) • a) := by
        rw [← TensorProduct.smul_tmul (q.num : BaseRing N) (1 : ℚ) a,
          Algebra.smul_def, mul_one, map_intCast]
      rw [TensorProduct.smul_tmul', smul_eq_mul, hq, hsm]
    | add u v hu hv =>
      obtain ⟨m₁, hm₁, a₁, ha₁⟩ := hu
      obtain ⟨m₂, hm₂, a₂, ha₂⟩ := hv
      refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, (m₂ : BaseRing N) • a₁ + (m₁ : BaseRing N) • a₂, ?_⟩
      rw [smul_add, TensorProduct.tmul_add]
      have h1 : ((m₁ * m₂ : ℕ) : ℚ) • u = 1 ⊗ₜ[BaseRing N] ((m₂ : BaseRing N) • a₁) := by
        rw [Nat.cast_mul, mul_comm, mul_smul, ha₁,
          ← TensorProduct.smul_tmul (m₂ : BaseRing N) (1 : ℚ) a₁,
          TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def, map_natCast]
      have h2 : ((m₁ * m₂ : ℕ) : ℚ) • v = 1 ⊗ₜ[BaseRing N] ((m₁ : BaseRing N) • a₂) := by
        rw [Nat.cast_mul, mul_smul, ha₂,
          ← TensorProduct.smul_tmul (m₁ : BaseRing N) (1 : ℚ) a₂,
          TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def, map_natCast]
      rw [h1, h2]
  obtain ⟨m₀, hm₀, a₀, ha₀⟩ := hex_clear t₀
  have hm₀_int : IsIntegral ℤ (m₀ : K) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := (m₀ : ℤ)))
  let θ : 𝓞 K := ⟨(m₀ : K) * α₁, hm₀_int.mul hα₁_int⟩
  have hθ_eq : πK (1 ⊗ₜ[BaseRing N] a₀) = (θ : K) := by
    change πK (1 ⊗ₜ[BaseRing N] a₀) = (m₀ : K) * α₁
    rw [← ha₀, map_smul, ht₀, Algebra.smul_def, map_natCast]
  have hθ_adjoin : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin ℚ {α₀} := hα₀.symm ▸ IntermediateField.mem_top
    have hα₀_in : α₀ ∈ Algebra.adjoin ℚ {(θ : K)} := by
      have hθ_in : (θ : K) ∈ Algebra.adjoin ℚ {(θ : K)} :=
        Algebra.self_mem_adjoin_singleton ℚ _
      have hc_ne : ((m₀ : ℚ) * (c₁ : ℚ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hm₀.ne') (Int.cast_ne_zero.mpr hc₁0)
      have heq : α₀ = ((m₀ : ℚ) * (c₁ : ℚ))⁻¹ • (θ : K) := by
        change α₀ = ((m₀ : ℚ) * (c₁ : ℚ))⁻¹ • ((m₀ : K) * ((c₁ : ℤ) • α₀))
        rw [zsmul_eq_mul, Algebra.smul_def, map_inv₀, map_mul, map_natCast, map_intCast]
        have hm0K : (m₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr hm₀.ne'
        have hc1K : ((c₁ : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hc₁0
        field_simp [hm0K, hc1K]
      rw [heq]
      exact Subalgebra.smul_mem _ hθ_in _
    have hsub : IntermediateField.adjoin ℚ {α₀} ≤
        IntermediateField.adjoin ℚ {(θ : K)} := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact Algebra.adjoin_le (fun _ hx ↦ IntermediateField.subset_adjoin ℚ _ hx) hα₀_in
    have hz' : z ∈ (IntermediateField.adjoin ℚ {(θ : K)}).toSubalgebra := hsub hz
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (θ : K))] at hz'
  -- Clear denominators of the image of a finite `R`-module generating set of `A` in `ℚ[θ]`.
  obtain ⟨genA, hgenA⟩ := hAfin.fg_top
  have hpoly : ∀ g : A, ∃ (D : ℕ) (P : ℤ[X]), 0 < D ∧
      (D : K) * πK (1 ⊗ₜ[BaseRing N] g) = aeval (θ : K) P :=
    fun g ↦ exists_nat_mul_eq_int_aeval hθ_adjoin (πK (1 ⊗ₜ[BaseRing N] g))
  choose Dg Pg hDg_pos hDg using hpoly
  let D₂ : ℕ := N * ∏ g ∈ genA, Dg g
  have hD₂_pos : 0 < D₂ := Nat.mul_pos hN (Finset.prod_pos fun g _ ↦ hDg_pos g)
  let f : ℤ[X] := minpoly ℤ θ
  have hf_monic : f.Monic := minpoly.monic θ.isIntegral
  have hf_Q : f.map (Int.castRingHom ℚ) = minpoly ℚ (θ : K) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral).symm
  have hf_deg : f.natDegree = Module.finrank ℚ K :=
    natDegree_minpoly_int_of_adjoin θ hθ_adjoin
  have hexp_ne : RingOfIntegers.exponent θ ≠ 0 :=
    exponent_ne_zero_of_adjoin θ hθ_adjoin
  obtain ⟨D₃, U₀, V₀, hD₃_pos, hbez_eq⟩ := int_poly_bezout_of_sep f
    (hf_Q ▸ (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K))).separable)
  let M : ℕ := N * p * D₂ * RingOfIntegers.exponent θ * D₃
  have hM_pos : 0 < M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN hp.pos) hD₂_pos)
      (Nat.pos_of_ne_zero hexp_ne)) hD₃_pos
  -- Verify splitting at every prime `ℓ ≢ 1 (mod p)` with `ℓ ∤ M`.
  have hsplit : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ≡ 1 [MOD p] → ¬ ℓ ∣ M →
      ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
        S.card = Module.finrank ℚ K ∧ ∀ 𝔭 ∈ S, Ideal.absNorm 𝔭.asIdeal = ℓ := by
    intro ℓ hℓp hℓ1 hℓM
    let _ : Fact ℓ.Prime := ⟨hℓp⟩
    have hndvd_of : ∀ x : ℕ, x ∣ M → ¬ ℓ ∣ x := fun _ hx hℓx ↦ hℓM (dvd_trans hℓx hx)
    have hℓNp : ¬ ℓ ∣ N * p := hndvd_of (N * p) (by
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have hℓD₂ : ¬ ℓ ∣ D₂ := hndvd_of D₂ (by
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    have hℓexp : ¬ ℓ ∣ RingOfIntegers.exponent θ := hndvd_of _ (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _)
    have hℓD₃ : ¬ ℓ ∣ D₃ := hndvd_of D₃ (dvd_mul_left _ _)
    let kℓ : Type := AlgebraicClosure (ZMod ℓ)
    have _ : CharP kℓ ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) kℓ).injective ℓ
    -- Use `R₂ = Localization.Away (D₂ : ℤ)` with canonical maps to `K` and `kℓ`.
    let R₂ : Type := Localization.Away (D₂ : ℤ)
    have hD₂K : (D₂ : K) ≠ 0 := Nat.cast_ne_zero.mpr hD₂_pos.ne'
    have hD₂kℓ : (D₂ : kℓ) ≠ 0 :=
      fun h0 ↦ hℓD₂ ((CharP.cast_eq_zero_iff kℓ ℓ D₂).mp h0)
    let toK_R₂ : R₂ →+* K :=
      IsLocalization.Away.lift (D₂ : ℤ)
        (show IsUnit (algebraMap ℤ K (D₂ : ℤ)) from IsUnit.mk0 _ (by simpa using hD₂K))
    have htoK_R₂_inj : Function.Injective toK_R₂ := by
      intro x y hxy
      suffices h0 : x - y = 0 from sub_eq_zero.mp h0
      obtain ⟨⟨z, s⟩, hmk⟩ := IsLocalization.surj (Submonoid.powers (D₂ : ℤ)) (x - y)
      dsimp only at hmk
      have hmul := congrArg toK_R₂ hmk
      rw [map_mul, map_sub, hxy, sub_self, zero_mul, IsLocalization.Away.lift_eq] at hmul
      have hz : z = 0 := by simpa using hmul.symm
      rw [hz, map_zero] at hmk
      have hs_unit : IsUnit (algebraMap ℤ R₂ (s : ℤ)) :=
        IsLocalization.map_units R₂ s
      exact hs_unit.mul_right_cancel (hmk.trans (zero_mul _).symm)
    let toR₂_R : BaseRing N →+* R₂ :=
      IsLocalization.Away.lift (N : ℤ) (by
        obtain ⟨u, hu⟩ := (dvd_mul_right N (∏ g ∈ genA, Dg g) : N ∣ D₂)
        have hunit : IsUnit (algebraMap ℤ R₂ (D₂ : ℤ)) :=
          IsLocalization.Away.algebraMap_isUnit (D₂ : ℤ)
        have hD₂_eq : algebraMap ℤ R₂ (D₂ : ℤ) =
            algebraMap ℤ R₂ (N : ℤ) * algebraMap ℤ R₂ (u : ℤ) := by
          rw [← map_mul]; exact congrArg (algebraMap ℤ R₂) (by exact_mod_cast hu)
        rw [hD₂_eq] at hunit
        exact isUnit_of_mul_isUnit_left hunit)
    have htoK_comp : toK_R₂.comp toR₂_R = (algebraMap ℚ K).comp (algebraMap (BaseRing N) ℚ) :=
      IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ)) (RingHom.ext_int _ _)
    let toKℓ_R₂ : R₂ →+* kℓ :=
      IsLocalization.Away.lift (D₂ : ℤ)
        (show IsUnit (algebraMap ℤ kℓ (D₂ : ℤ)) from IsUnit.mk0 _ (by simpa using hD₂kℓ))
    have hA_in_R₂θ : ∀ a : A, ∃ P : R₂[X],
        πK (1 ⊗ₜ[BaseRing N] a) = eval₂ toK_R₂ (θ : K) P := by
      intro a
      have ha : a ∈ Submodule.span (BaseRing N) (↑genA : Set A) := hgenA ▸ Submodule.mem_top
      refine Submodule.span_induction (fun g hg ↦ ?_) ⟨0, by simp⟩
        (fun x y _ _ ⟨Px, hPx⟩ ⟨Py, hPy⟩ ↦
          ⟨Px + Py, by rw [TensorProduct.tmul_add, map_add, hPx, hPy, eval₂_add]⟩)
        (fun r x _ ⟨Px, hPx⟩ ↦ ⟨Polynomial.C (toR₂_R r) * Px, by
          have hsm : (1 : ℚ) ⊗ₜ[BaseRing N] (r • x) =
              algebraMap (BaseRing N) ℚ r • ((1 : ℚ) ⊗ₜ[BaseRing N] x) := by
            rw [← TensorProduct.smul_tmul r (1 : ℚ) x, TensorProduct.smul_tmul',
              Algebra.smul_def, smul_eq_mul]
          rw [hsm, map_smul, hPx, eval₂_mul, eval₂_C, Algebra.smul_def]
          congr 1
          exact (RingHom.congr_fun htoK_comp r).symm⟩) ha
      obtain ⟨u, hu⟩ := (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Dg hg) N : Dg g ∣ D₂)
      let dInv : R₂ := algebraMap ℤ R₂ (u : ℤ) *
        (IsLocalization.Away.algebraMap_isUnit (S := R₂) (D₂ : ℤ)).unit⁻¹.val
      have hdInv : toK_R₂ dInv * (Dg g : K) = 1 := by
        have hunit : toK_R₂ (algebraMap ℤ R₂ (D₂ : ℤ)) *
            toK_R₂ (IsLocalization.Away.algebraMap_isUnit (S := R₂) (D₂ : ℤ)).unit⁻¹.val = 1 := by
          rw [← map_mul, IsUnit.mul_val_inv, map_one]
        have hDmap : toK_R₂ (algebraMap ℤ R₂ (D₂ : ℤ)) = (Dg g : K) * (u : K) := by
          rw [IsLocalization.Away.lift_eq]
          have hDu : (D₂ : K) = (Dg g : K) * (u : K) := by exact_mod_cast hu
          simpa using hDu
        have huMap : toK_R₂ (algebraMap ℤ R₂ (u : ℤ)) = (u : K) := by
          rw [IsLocalization.Away.lift_eq]; simp
        dsimp [dInv]
        rw [map_mul, huMap]
        rw [hDmap] at hunit
        linear_combination hunit
      refine ⟨Polynomial.C dInv * (Pg g).map (Int.castRingHom R₂), ?_⟩
      rw [eval₂_mul, eval₂_C, eval₂_map,
        show toK_R₂.comp (Int.castRingHom R₂) = Int.castRingHom K from RingHom.ext_int _ _,
        show eval₂ (Int.castRingHom K) (θ : K) (Pg g) = aeval (θ : K) (Pg g) from rfl,
        ← hDg g, ← mul_assoc, hdInv, one_mul]
    -- Every root `α ∈ kℓ` of `f mod ℓ` satisfies `α ^ ℓ = α`, hence lies in `ZMod ℓ`.
    let fbar : (ZMod ℓ)[X] := f.map (Int.castRingHom (ZMod ℓ))
    have hfbar_roots_in_Fp : ∀ α : kℓ, eval₂ (algebraMap (ZMod ℓ) kℓ) α fbar = 0 →
        ∃ c : ZMod ℓ, algebraMap (ZMod ℓ) kℓ c = α := by
      intro α hα
      have heval_f : eval₂ toKℓ_R₂ α (f.map (Int.castRingHom R₂)) = 0 := by
        rw [eval₂_map]
        have h1 : toKℓ_R₂.comp (Int.castRingHom R₂) = Int.castRingHom kℓ := RingHom.ext_int _ _
        have h2 : (algebraMap (ZMod ℓ) kℓ).comp (Int.castRingHom (ZMod ℓ)) = Int.castRingHom kℓ :=
          RingHom.ext_int _ _
        rw [h1, ← h2, ← eval₂_map]
        exact hα
      have hwd : ∀ P₁ P₂ : R₂[X],
          eval₂ toK_R₂ (θ : K) P₁ =
          eval₂ toK_R₂ (θ : K) P₂ →
          eval₂ toKℓ_R₂ α P₁ = eval₂ toKℓ_R₂ α P₂ := by
        intro P₁ P₂ heq
        let fR₂ : R₂[X] := f.map (Int.castRingHom R₂)
        have hfR₂m : fR₂.Monic := hf_monic.map _
        let toQ_R₂ : R₂ →+* ℚ :=
          IsLocalization.Away.lift (D₂ : ℤ)
            (show IsUnit (algebraMap ℤ ℚ (D₂ : ℤ)) from
              IsUnit.mk0 ((D₂ : ℤ) : ℚ) (by exact_mod_cast hD₂_pos.ne'))
        have htoQ_comp : (algebraMap ℚ K).comp toQ_R₂ = toK_R₂ :=
          IsLocalization.ringHom_ext (Submonoid.powers (D₂ : ℤ)) (RingHom.ext_int _ _)
        have htoQ_inj : Function.Injective toQ_R₂ := fun x y h ↦
          htoK_R₂_inj (by
            have h1 := RingHom.congr_fun htoQ_comp x
            have h2 := RingHom.congr_fun htoQ_comp y
            simp only [RingHom.comp_apply] at h1 h2
            rw [← h1, ← h2, h])
        let rem : R₂[X] := (P₁ - P₂) %ₘ fR₂
        have hdiv : rem + fR₂ * ((P₁ - P₂) /ₘ fR₂) = P₁ - P₂ :=
          modByMonic_add_div (P₁ - P₂) fR₂
        have _ : Nontrivial R₂ :=
          ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := K) (by
            have := congrArg toK_R₂ h01
            rwa [map_zero, map_one] at this)⟩⟩
        have hrem_zero : rem = 0 := by
          by_contra hne
          have hfR₂_ne1 : fR₂ ≠ 1 := by
            intro h1
            have hd1 := congrArg Polynomial.natDegree h1
            rw [natDegree_one, hf_monic.natDegree_map, hf_deg] at hd1
            omega
          have hlt : rem.natDegree < fR₂.natDegree :=
            natDegree_modByMonic_lt (P₁ - P₂) hfR₂m hfR₂_ne1
          have hremQ_ne : rem.map toQ_R₂ ≠ 0 :=
            fun h0 ↦ hne (Polynomial.map_injective toQ_R₂ htoQ_inj (by simpa using h0))
          have haev0 : aeval (θ : K) (rem.map toQ_R₂) = 0 := by
            have hfθ : eval₂ toK_R₂ (θ : K) fR₂ = 0 := by
              rw [eval₂_map, show toK_R₂.comp (Int.castRingHom R₂) =
                Int.castRingHom K from RingHom.ext_int _ _]
              have h0 := congrArg (algebraMap (𝓞 K) K) (minpoly.aeval ℤ θ)
              rw [map_zero, aeval_def, Polynomial.hom_eval₂] at h0
              have hrc : (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) = Int.castRingHom K :=
                RingHom.ext_int _ _
              rwa [hrc] at h0
            have hsub0 : eval₂ toK_R₂ (θ : K) (P₁ - P₂) = 0 := by
              rw [eval₂_sub, heq, sub_self]
            rw [← hdiv, eval₂_add, eval₂_mul, hfθ, zero_mul, add_zero] at hsub0
            rwa [aeval_def, eval₂_map, htoQ_comp]
          have hdvdQ : minpoly ℚ (θ : K) ∣ rem.map toQ_R₂ := minpoly.dvd ℚ (θ : K) haev0
          have hdeg_le := Polynomial.natDegree_le_of_dvd hdvdQ hremQ_ne
          have hdeg_rem : (rem.map toQ_R₂).natDegree = rem.natDegree :=
            natDegree_map_eq_of_injective htoQ_inj rem
          have hdeg_min : (minpoly ℚ (θ : K)).natDegree = fR₂.natDegree :=
            (congrArg Polynomial.natDegree hf_Q.symm).trans
              ((hf_monic.natDegree_map (Int.castRingHom ℚ)).trans
                (hf_monic.natDegree_map (Int.castRingHom R₂)).symm)
          omega
        have hsub_eq : P₁ - P₂ = fR₂ * ((P₁ - P₂) /ₘ fR₂) := by
          have hd' := hdiv
          rw [hrem_zero, zero_add] at hd'
          exact hd'.symm
        have : eval₂ toKℓ_R₂ α (P₁ - P₂) = 0 := by
          rw [hsub_eq, eval₂_mul, heval_f, zero_mul]
        rwa [eval₂_sub, sub_eq_zero] at this
      choose PA hPA using hA_in_R₂θ
      let φA : A →+* kℓ :=
        { toFun := fun a ↦ eval₂ toKℓ_R₂ α (PA a)
          map_one' := by
            rw [hwd (PA 1) 1 (by rw [← hPA 1, eval₂_one]; exact map_one πK), eval₂_one]
          map_zero' := by
            rw [hwd (PA 0) 0 (by simp [← hPA 0]), eval₂_zero]
          map_mul' := fun a b ↦ by
            rw [hwd (PA (a * b)) (PA a * PA b) (by
              rw [← hPA (a * b),
                show (1 : ℚ) ⊗ₜ[BaseRing N] (a * b) =
                  ((1 : ℚ) ⊗ₜ[BaseRing N] a) * ((1 : ℚ) ⊗ₜ[BaseRing N] b) by
                  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one],
                map_mul, hPA a, hPA b, eval₂_mul]), eval₂_mul]
          map_add' := fun a b ↦ by
            rw [hwd (PA (a + b)) (PA a + PA b) (by
              rw [← hPA (a + b), TensorProduct.tmul_add, map_add,
                hPA a, hPA b, eval₂_add]), eval₂_add] }
      have hφa₀ : φA a₀ = α := by
        change eval₂ toKℓ_R₂ α (PA a₀) = α
        rw [hwd (PA a₀) Polynomial.X (by rw [← hPA a₀, hθ_eq, eval₂_X]), eval₂_X]
      let xpt : Spec (CommRingCat.of kℓ) ⟶ G.X.left :=
        Spec.map (CommRingCat.ofHom φA) ≫ hAiso.inv
      have hfix := hFrob ℓ hℓp hℓ1 hℓNp kℓ xpt
      have hfix' : (Spec.map (CommRingCat.ofHom (frobenius kℓ ℓ)) ≫ xpt) ≫ hAiso.hom =
          xpt ≫ hAiso.hom := by rw [hfix]
      simp only [xpt, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hfix'
      have hring := Spec.map_injective hfix'
      have ha₀_fix : (frobenius kℓ ℓ) (φA a₀) = φA a₀ := congrArg (fun g ↦ g.hom a₀) hring
      rw [hφa₀, frobenius_def] at ha₀_fix
      have hprod : ∏ c : ZMod ℓ, (α - algebraMap (ZMod ℓ) kℓ c) = 0 := by
        have hpoly_eq : (X ^ ℓ - X : (ZMod ℓ)[X]) = ∏ c : ZMod ℓ, (X - C c) := by
          simpa [ZMod.card ℓ] using (by
              set g : (ZMod ℓ)[X] := (X ^ ℓ - X) - ∏ c : ZMod ℓ, (X - C c)
              by_contra hne
              have hg0 : g ≠ 0 := sub_ne_zero.mpr hne
              have hmon1 : (X ^ ℓ - X : (ZMod ℓ)[X]).Monic :=
                monic_X_pow_sub (show (X : (ZMod ℓ)[X]).degree < ℓ by
                  rw [degree_X]; exact_mod_cast hℓp.one_lt)
              have hmon2 : (∏ c : ZMod ℓ, (X - C c) : (ZMod ℓ)[X]).Monic :=
                monic_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C c
              have hdeg1 : (X ^ ℓ - X : (ZMod ℓ)[X]).natDegree = ℓ :=
                natDegree_eq_of_degree_eq_some (degree_sub_eq_left_of_degree_lt (by
                  rw [degree_X_pow, degree_X]; exact_mod_cast hℓp.one_lt) |>.trans (degree_X_pow ℓ))
              have hdeg2 : (∏ c : ZMod ℓ, (X - C c) : (ZMod ℓ)[X]).natDegree = ℓ := by
                rw [natDegree_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C c]
                simp [ZMod.card ℓ]
              have hlt : g.natDegree < ℓ := by
                have hle : g.natDegree ≤ ℓ := by
                  have hsub := natDegree_sub_le (X ^ ℓ - X : (ZMod ℓ)[X]) (∏ c : ZMod ℓ, (X - C c))
                  rw [hdeg1, hdeg2, max_self] at hsub
                  exact hsub
                refine lt_of_le_of_ne hle fun heq ↦ ?_
                have hc1 : (X ^ ℓ - X : (ZMod ℓ)[X]).coeff ℓ = 1 := by
                  have := hmon1.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg1] at this
                have hc2 : (∏ c : ZMod ℓ, (X - C c) : (ZMod ℓ)[X]).coeff ℓ = 1 := by
                  have := hmon2.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg2] at this
                have hlc0 : g.leadingCoeff = 0 := by
                  rw [Polynomial.leadingCoeff, heq]; simp [g, hc1, hc2]
                exact hg0 (leadingCoeff_eq_zero.mp hlc0)
              have hsub_r : (Finset.univ : Finset (ZMod ℓ)).val ⊆ g.roots := by
                rw [Multiset.subset_iff]
                intro c _
                rw [mem_roots hg0, IsRoot]
                simp [g, eval_prod, ZMod.pow_card, Finset.prod_eq_zero (Finset.mem_univ c)]
              have hcard_le : ℓ ≤ g.roots.card := by
                have hnd : (Finset.univ : Finset (ZMod ℓ)).val.Nodup := Finset.univ.nodup
                have := Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub_r)
                simpa [ZMod.card ℓ] using this
              exact (hcard_le.trans (card_roots' g)).not_gt hlt :
                (X ^ ℓ - X : (ZMod ℓ)[X]) = ∏ c : ZMod ℓ, (X - C c))
        have := congrArg (eval₂ (algebraMap (ZMod ℓ) kℓ) α) hpoly_eq.symm
        simpa [eval₂_finsetProd, ha₀_fix] using this
      obtain ⟨c, _, hc⟩ := Finset.prod_eq_zero_iff.mp hprod
      exact ⟨c, (sub_eq_zero.mp hc).symm⟩
    -- Separability of `fbar` over `ZMod ℓ` from the Bezout identity mod `ℓ`.
    have hfbar_sep : Separable fbar := by
      have hD₃_ne : (D₃ : ZMod ℓ) ≠ 0 :=
        fun h0 ↦ hℓD₃ ((ZMod.natCast_eq_zero_iff D₃ ℓ).mp h0)
      refine ⟨C (D₃ : ZMod ℓ)⁻¹ * U₀.map (Int.castRingHom (ZMod ℓ)),
        C (D₃ : ZMod ℓ)⁻¹ * V₀.map (Int.castRingHom (ZMod ℓ)), ?_⟩
      have hmod := congrArg (Polynomial.map (Int.castRingHom (ZMod ℓ))) hbez_eq
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        ← Polynomial.derivative_map] at hmod
      have hmod' : U₀.map (Int.castRingHom (ZMod ℓ)) * fbar +
          V₀.map (Int.castRingHom (ZMod ℓ)) * fbar.derivative = C (D₃ : ZMod ℓ) := by
        simpa [fbar] using hmod
      calc C (D₃ : ZMod ℓ)⁻¹ * U₀.map (Int.castRingHom (ZMod ℓ)) * fbar +
            C (D₃ : ZMod ℓ)⁻¹ * V₀.map (Int.castRingHom (ZMod ℓ)) * fbar.derivative
          = C (D₃ : ZMod ℓ)⁻¹ * (U₀.map (Int.castRingHom (ZMod ℓ)) * fbar +
              V₀.map (Int.castRingHom (ZMod ℓ)) * fbar.derivative) := by ring
        _ = C (D₃ : ZMod ℓ)⁻¹ * C (D₃ : ZMod ℓ) := by rw [hmod']
        _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hD₃_ne, map_one]
    -- Hence `fbar` has `d = finrank ℚ K` distinct roots in `ZMod ℓ`.
    let rootsFp : Finset (ZMod ℓ) := Finset.univ.filter (fun c : ZMod ℓ ↦ fbar.eval c = 0)
    have hroots_card : rootsFp.card = Module.finrank ℚ K := by
      classical
      let fk : kℓ[X] := fbar.map (algebraMap (ZMod ℓ) kℓ)
      have hfk_sep : Separable fk := hfbar_sep.map
      have hfk_monic : fk.Monic := (hf_monic.map _).map _
      have hfk_card : fk.roots.toFinset.card = Module.finrank ℚ K := by
        rw [Multiset.toFinset_card_of_nodup (nodup_roots hfk_sep),
          ← (IsAlgClosed.splits fk).natDegree_eq_card_roots,
          show fk.natDegree = fbar.natDegree from Polynomial.natDegree_map _,
          hf_monic.natDegree_map, hf_deg]
      have himg : rootsFp.image (algebraMap (ZMod ℓ) kℓ) = fk.roots.toFinset := by
        ext α
        rw [Finset.mem_image, Multiset.mem_toFinset, mem_roots hfk_monic.ne_zero,
          IsRoot, Polynomial.eval_map]
        constructor
        · rintro ⟨c, hc, rfl⟩
          have hc0 : fbar.eval c = 0 := (Finset.mem_filter.mp hc).2
          rw [Polynomial.eval₂_hom, hc0, map_zero]
        · intro hα
          obtain ⟨c, rfl⟩ := hfbar_roots_in_Fp α hα
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c,
            (algebraMap (ZMod ℓ) kℓ).injective ?_⟩, rfl⟩
          rw [map_zero, ← hα, Polynomial.eval₂_hom]
      rw [← hfk_card, ← himg,
        Finset.card_image_of_injective _ (algebraMap (ZMod ℓ) kℓ).injective]
    -- Use `RingOfIntegers.ZModXQuotSpanEquivQuotSpan` to build `d` distinct primes of norm `ℓ`.
    let eKD := (RingOfIntegers.ZModXQuotSpanEquivQuotSpan hℓexp).symm
    let toFp : ∀ c : {x // x ∈ rootsFp}, 𝓞 K →+* ZMod ℓ := fun c ↦
      let ev : (ZMod ℓ)[X] ⧸ Ideal.span {fbar} →+* ZMod ℓ :=
        Ideal.Quotient.lift (Ideal.span {fbar}) (Polynomial.evalRingHom c.1) (fun Q hQ ↦ by
          obtain ⟨R₀, rfl⟩ := Ideal.mem_span_singleton.mp hQ
          simp [(Finset.mem_filter.mp c.2).2])
      (ev.comp eKD.toRingHom).comp (Ideal.Quotient.mk (Ideal.span {(ℓ : 𝓞 K)}))
    have htoFp_surj : ∀ c : {x // x ∈ rootsFp}, Function.Surjective (toFp c) := by
      intro c y
      refine ⟨(y.val : 𝓞 K), ?_⟩
      have : toFp c (y.val : 𝓞 K) = (y.val : ZMod ℓ) := map_natCast (toFp c) y.val
      rw [this, ZMod.natCast_zmod_val]
    have htoFp_θ : ∀ c : {x // x ∈ rootsFp}, toFp c θ = c.1 := by
      intro c
      have hX : RingOfIntegers.ZModXQuotSpanEquivQuotSpan hℓexp
          (Ideal.Quotient.mk (Ideal.span {fbar}) X) =
          Ideal.Quotient.mk (Ideal.span {(ℓ : 𝓞 K)}) θ := by
        simpa using RingOfIntegers.ZModXQuotSpanEquivQuotSpan_mk_apply hℓexp (X : ℤ[X])
      have hX' : eKD (Ideal.Quotient.mk (Ideal.span {(ℓ : 𝓞 K)}) θ) =
          Ideal.Quotient.mk (Ideal.span {fbar}) X :=
        (RingOfIntegers.ZModXQuotSpanEquivQuotSpan hℓexp).symm_apply_eq.mpr hX.symm
      dsimp [toFp]
      rw [hX']
      simp
    let mkPrime : {x // x ∈ rootsFp} → IsDedekindDomain.HeightOneSpectrum (𝓞 K) := fun c ↦
      have hmax : (RingHom.ker (toFp c)).IsMaximal :=
        Ideal.Quotient.maximal_of_isField _
          ((RingHom.quotientKerEquivOfSurjective (htoFp_surj c)).toMulEquiv.isField
            (Field.toIsField (ZMod ℓ)))
      { asIdeal := RingHom.ker (toFp c)
        isPrime := hmax.isPrime
        ne_bot := by
          intro hbot
          have hℓ_in : (ℓ : 𝓞 K) ∈ RingHom.ker (toFp c) := by
            rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
          rw [hbot, Ideal.mem_bot] at hℓ_in
          have : (ℓ : K) = 0 := congrArg Subtype.val hℓ_in
          exact hℓp.ne_zero (Nat.cast_eq_zero.mp this) }
    have hmk_inj : Function.Injective mkPrime := by
      intro c₁ c₂ heq
      apply Subtype.ext
      have hker : RingHom.ker (toFp c₁) = RingHom.ker (toFp c₂) :=
        congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal heq
      have hmem : θ - (c₁.1.val : 𝓞 K) ∈ RingHom.ker (toFp c₁) := by
        rw [RingHom.mem_ker, map_sub, htoFp_θ c₁, map_natCast, ZMod.natCast_zmod_val, sub_self]
      rw [hker, RingHom.mem_ker, map_sub, htoFp_θ c₂, map_natCast, ZMod.natCast_zmod_val] at hmem
      exact (sub_eq_zero.mp hmem).symm
    have hmk_norm : ∀ c : {x // x ∈ rootsFp}, Ideal.absNorm (mkPrime c).asIdeal = ℓ := by
      intro c
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
        Nat.card_congr (RingHom.quotientKerEquivOfSurjective (htoFp_surj c)).toEquiv,
        Nat.card_zmod]
    classical
    refine ⟨Finset.univ.image mkPrime, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_coe,
        hroots_card]
    · intro 𝔭 h𝔭
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h𝔭
      exact hmk_norm c
  exact (finrank_lt_of_splits_outside_one_mod K hp hp3 hM_pos fun ℓ h1 h2 h3 ↦ by
    obtain ⟨S, hSc, hSn⟩ := hsplit ℓ h1 h2 h3
    exact ⟨S, hSc, hSn⟩).not_ge hd_ge

/-- Nondegeneracy of the trace discriminant of a finite free etale algebra over a field. -/
private lemma etale_field_discr_ne_zero (κ B : Type*) [Field κ] [CommRing B] [Algebra κ B]
    [Algebra.Etale κ B] {n : ℕ} (v : Module.Basis (Fin n) κ B) :
    Algebra.discr κ v ≠ 0 := by
  obtain ⟨I, hIfin, Li, hF, hAlg, e, hfin_sep⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod κ B).mp inferInstance
  let _ : Fintype I := Fintype.ofFinite I
  let _ : ∀ i, Field (Li i) := hF
  let _ : ∀ i, Algebra κ (Li i) := hAlg
  have _ : ∀ i, Module.Finite κ (Li i) := fun i ↦ (hfin_sep i).1
  have _ : ∀ i, Algebra.IsSeparable κ (Li i) := fun i ↦ (hfin_sep i).2
  rw [Algebra.discr_def]
  intro hdet0
  obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let x : B := ∑ j : Fin n, c j • v j
  have hx_ne : x ≠ 0 := fun h0 ↦ hc_ne (funext fun j ↦ by
    have := (Fintype.linearIndependent_iff.mp v.linearIndependent) c h0 j
    exact this)
  have htr_zero : ∀ y : B, Algebra.trace κ B (x * y) = 0 := by
    intro y
    rw [← v.sum_repr y, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [mul_smul_comm, map_smul]
    have hk : Algebra.trace κ B (x * v k) = 0 := by
      have := congrFun hMc k
      have h0 : ∑ j : Fin n, Algebra.trace κ B (v k * v j) * c j = 0 := by
        simpa [Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply,
          Algebra.traceForm_apply] using congrFun hMc k
      rw [← h0]
      simp only [x, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (v j) (v k), mul_comm (c j)]
    rw [hk, smul_zero]
  have hex_i : ∃ i : I, e x i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx_ne (e.injective (by rw [map_zero]; exact funext hall))
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hnd := LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mp
    (traceForm_nondegenerate κ (Li i₀))
  have hall_L : ∀ z : Li i₀, Algebra.traceForm κ (Li i₀) (e x i₀) z = 0 := by
    intro z
    classical
    let y : B := e.symm (Pi.single i₀ z)
    have h0 := htr_zero y
    rw [← Algebra.trace_eq_of_algEquiv e, map_mul, e.apply_symm_apply] at h0
    have hpi : Algebra.trace κ (∀ i : I, Li i) (e x * Pi.single i₀ z) =
        Algebra.trace κ (Li i₀) (e x i₀ * z) := by
      have hmul : e x * Pi.single i₀ z = Pi.single i₀ (e x i₀ * z) := by
        ext i; by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      rw [hmul]
      -- Compute trace on product of finite-dimensional spaces via block basis.
      let bL : ∀ i : I, Module.Basis (Fin (Module.finrank κ (Li i))) κ (Li i) :=
        fun i ↦ Module.finBasis κ (Li i)
      let bPi : Module.Basis (Σ i : I, Fin (Module.finrank κ (Li i))) κ (∀ i : I, Li i) :=
        Pi.basis bL
      rw [Algebra.trace_eq_matrix_trace bPi, Algebra.trace_eq_matrix_trace (bL i₀),
        Matrix.trace, Matrix.trace, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i₀]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, bPi, Pi.basis_apply,
          Pi.basis_repr]
        have hsm : Pi.single i₀ (e x i₀ * z) * Pi.single i₀ (bL i₀ m) =
            Pi.single i₀ (e x i₀ * z * bL i₀ m) := by
          ext i; by_cases h : i = i₀
          · subst h; simp
          · simp [h]
        rw [hsm]; simp
      · intro i _ hi
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, bPi, Pi.basis_apply,
          Pi.basis_repr]
        have hsm : Pi.single i₀ (e x i₀ * z) * Pi.single i (bL i m) = 0 := by
          ext j; by_cases h1 : j = i₀
          · subst h1; simp [Ne.symm hi]
          · simp [h1]
        rw [hsm]; simp
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hpi] at h0
    exact h0
  have hker : e x i₀ ∈ LinearMap.ker (Algebra.traceForm κ (Li i₀)) :=
    LinearMap.ext fun z ↦ hall_L z
  rw [hnd] at hker
  exact hi₀ hker

/-- Descent of generic constancy: if `A` is finite flat etale over `R = ℤ[1/N]` and
`ℚ ⊗_R A ≃ₐ[ℚ] (I → ℚ)`, then `A ≃ₐ[R] (I → R)`. -/
private lemma descend_split_etale (N : ℕ) (hN : 0 < N)
    (A : Type) [CommRing A] [Algebra (BaseRing N) A]
    [Module.Finite (BaseRing N) A] [Module.Flat (BaseRing N) A] [Algebra.Etale (BaseRing N) A]
    (I : Type) [Fintype I]
    [Algebra (BaseRing N) ℚ]
    (hAQ_alg : ∀ z : ℤ, algebraMap (BaseRing N) ℚ (algebraMap ℤ (BaseRing N) z) = (z : ℚ))
    (hAQ : Nonempty ((ℚ ⊗[BaseRing N] A) ≃ₐ[ℚ] (I → ℚ))) :
    Nonempty (A ≃ₐ[BaseRing N] (I → BaseRing N)) := by
  classical
  let R := BaseRing N
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hle_nzd : Submonoid.powers (N : ℤ) ≤ nonZeroDivisors ℤ := by
    rintro _ ⟨m, rfl⟩
    exact Submonoid.pow_mem _ (mem_nonZeroDivisors_iff_ne_zero.mpr hN0) m
  have _ : IsDomain R := IsLocalization.isDomain_localization hle_nzd
  have _ : IsPrincipalIdealRing R :=
    ⟨fun J ↦ by
      obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.comap (algebraMap ℤ R) J)
      refine ⟨algebraMap ℤ R g, ?_⟩
      have hmc : Ideal.map (algebraMap ℤ R) (Ideal.comap (algebraMap ℤ R) J) = J :=
        IsLocalization.map_under (Submonoid.powers (N : ℤ)) R J
      rw [← hmc, hg, Ideal.map_span, Set.image_singleton, Ideal.submodule_span_eq]⟩
  have hmk_zero_of_map : ∀ r : R, algebraMap R ℚ r = 0 → r = 0 := by
    intro r h0
    obtain ⟨⟨z, s⟩, hmk⟩ := IsLocalization.surj (Submonoid.powers (N : ℤ)) r
    dsimp only at hmk
    have hmul := congrArg (algebraMap R ℚ) hmk
    rw [map_mul, h0, zero_mul, hAQ_alg] at hmul
    have hz : z = 0 := Int.cast_injective hmul.symm
    rw [hz, map_zero] at hmk
    exact (IsLocalization.map_units R s).mul_right_cancel (hmk.trans (zero_mul _).symm)
  have _ : IsFractionRing R ℚ :=
    ⟨fun ⟨r, hr⟩ ↦ IsUnit.mk0 (algebraMap R ℚ r) fun h0 ↦
        mem_nonZeroDivisors_iff_ne_zero.mp hr (hmk_zero_of_map r h0),
     fun q ↦ ⟨(algebraMap ℤ R q.num,
        ⟨algebraMap ℤ R (q.den : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦ q.pos.ne' <|
          Int.ofNat.inj (IsLocalization.injective R hle_nzd (by simpa using h0))⟩), by
        rw [hAQ_alg, hAQ_alg, Int.cast_natCast, Rat.mul_den_eq_num]⟩,
     fun {r₁ r₂} h ↦ ⟨1, by
        rw [OneMemClass.coe_one, one_mul, one_mul]
        exact sub_eq_zero.mp (hmk_zero_of_map (r₁ - r₂) (by rw [map_sub, h, sub_self]))⟩⟩
  obtain ⟨Ψ⟩ := hAQ
  -- Each projection `A → ℚ` lands in the integrally closed PID `R`.
  have hinR : ∀ (i : I) (a : A), ∃ r : R, algebraMap R ℚ r = Ψ (1 ⊗ₜ[R] a) i := by
    intro i a
    have hintA : IsIntegral R a := Algebra.IsIntegral.isIntegral a
    let evi : A →ₐ[R] ℚ :=
      { toFun := fun x ↦ Ψ (1 ⊗ₜ[R] x) i
        map_one' := by change Ψ 1 i = 1; rw [map_one]; rfl
        map_mul' := fun x y ↦ by
          have hm : (1 : ℚ) ⊗ₜ[R] (x * y) = ((1 : ℚ) ⊗ₜ[R] x) * ((1 : ℚ) ⊗ₜ[R] y) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          rw [hm, map_mul]; rfl
        map_zero' := by rw [TensorProduct.tmul_zero, map_zero]; rfl
        map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add]; rfl
        commutes' := fun r ↦ by
          have hc : (1 : ℚ) ⊗ₜ[R] algebraMap R A r = algebraMap R ℚ r • (1 : ℚ ⊗[R] A) := by
            rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul r (1 : ℚ) (1 : A),
              Algebra.smul_def, mul_one]
            rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hc, map_smul, map_one]; simp }
    exact IsIntegrallyClosed.isIntegral_iff.mp (by
      obtain ⟨P, hPm, hP⟩ := hintA
      refine ⟨P, hPm, ?_⟩
      have h0 := congrArg evi.toRingHom hP
      rw [map_zero, Polynomial.hom_eval₂] at h0
      have hrc : evi.toRingHom.comp (algebraMap R A) = algebraMap R ℚ :=
        RingHom.ext evi.commutes
      rwa [hrc] at h0)
  choose φfn hφfn using hinR
  have hinjRQ : Function.Injective (algebraMap R ℚ) := IsFractionRing.injective R ℚ
  let Φ : A →ₐ[R] (I → R) :=
    { toFun := fun a i ↦ φfn i a
      map_one' := funext fun i ↦ hinjRQ (by rw [hφfn]; change Ψ 1 i = _; rw [map_one]; simp)
      map_mul' := fun a b ↦ funext fun i ↦ hinjRQ (by
        have hm : (1 : ℚ) ⊗ₜ[R] (a * b) = ((1 : ℚ) ⊗ₜ[R] a) * ((1 : ℚ) ⊗ₜ[R] b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [hφfn, hm, map_mul]; simp [hφfn])
      map_zero' := funext fun i ↦ hinjRQ (by rw [hφfn, TensorProduct.tmul_zero, map_zero]; simp)
      map_add' := fun a b ↦ funext fun i ↦ hinjRQ (by
        rw [hφfn, TensorProduct.tmul_add, map_add]; simp [hφfn])
      commutes' := fun r ↦ funext fun i ↦ hinjRQ (by
        have hc : (1 : ℚ) ⊗ₜ[R] algebraMap R A r = algebraMap R ℚ r • (1 : ℚ ⊗[R] A) := by
          rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul r (1 : ℚ) (1 : A),
            Algebra.smul_def, mul_one, Algebra.TensorProduct.one_def,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hφfn, hc, map_smul, map_one]; simp) }
  -- `A` is a finite free `R`-module of rank `n = Fintype.card I`.
  have _ : Module.IsTorsionFree R A := Module.Flat.isTorsionFree
  have _ : Module.Free R A := Module.free_of_finite_type_torsion_free'
  set n : ℕ := Fintype.card I
  have hrank : Module.finrank R A = n := by
    have h1 : Module.finrank ℚ (ℚ ⊗[R] A) = Module.finrank R A := by
      let bA := Module.Free.chooseBasis R A
      rw [Module.finrank_eq_card_basis bA, Module.finrank_eq_card_basis (bA.baseChange ℚ)]
    have h2 : Module.finrank ℚ (ℚ ⊗[R] A) = Module.finrank ℚ (I → ℚ) :=
      Ψ.toLinearEquiv.finrank_eq
    rw [← h1, h2, Module.finrank_pi]
  let v : Module.Basis (Fin n) R A := Module.finBasisOfFinrankEq R A hrank
  let eI : Fin n ≃ I := (Fintype.equivFin I).symm
  let w : Module.Basis (Fin n) R (I → R) :=
    (Pi.basisFun R I).reindex eI.symm
  -- Matrix of `Φ` and discriminant identity `discr R v = (det M)^2`.
  let M : Matrix (Fin n) (Fin n) R := LinearMap.toMatrix v w Φ.toLinearMap
  have hdiscr_eq : Algebra.discr R v = M.det ^ 2 := by
    apply hinjRQ
    have hmap_tr : ∀ j k : Fin n,
        algebraMap R ℚ (Algebra.trace R A (v j * v k)) =
          Algebra.trace ℚ (ℚ ⊗[R] A) ((1 ⊗ₜ[R] v j) * (1 ⊗ₜ[R] v k)) := by
      intro j k
      let vQ : Module.Basis (Fin n) ℚ (ℚ ⊗[R] A) := v.baseChange ℚ
      rw [Algebra.trace_eq_matrix_trace v, Algebra.trace_eq_matrix_trace vQ,
        Matrix.trace, Matrix.trace, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, vQ,
        Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        Module.Basis.baseChange_repr_tmul, Algebra.smul_def]
    have hmap_discr : algebraMap R ℚ (Algebra.discr R v) =
        Algebra.discr ℚ (v.baseChange ℚ) := by
      simp only [Algebra.discr_def, RingHom.map_det]
      congr 1; ext j k
      simpa [Algebra.traceMatrix_apply, Algebra.traceForm_apply] using hmap_tr j k
    have hΨ_tr : Algebra.discr ℚ (v.baseChange ℚ) =
        Algebra.discr ℚ (fun j : Fin n ↦ Ψ (1 ⊗ₜ[R] v j)) := by
      simp [Function.comp_def, Algebra.discr_eq_discr_of_algEquiv (v.baseChange ℚ) Ψ]
    have hwQ_eq : ∀ j : Fin n, Ψ (1 ⊗ₜ[R] v j) =
        ∑ k : Fin n, algebraMap R ℚ (M k j) • (Pi.single (eI k) (1 : ℚ) : I → ℚ) := by
      intro j
      ext i
      rw [← hφfn i (v j)]
      change algebraMap R ℚ (Φ (v j) i) = _
      have hvj : Φ (v j) = ∑ k : Fin n, M k j • w k := by
        simp [M, LinearMap.toMatrix_apply]
      rw [hvj, Finset.sum_apply, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [w, Pi.smul_apply, smul_eq_mul, map_mul, Module.Basis.reindex_apply,
        Equiv.symm_symm, Pi.basisFun_apply]
      by_cases hk : i = eI k
      · subst hk; simp
      · simp [hk]
    have hdiscr_std : Algebra.discr ℚ (fun k : Fin n ↦
        (Pi.single (eI k) (1 : ℚ) : I → ℚ)) = 1 := by
      rw [Algebra.discr_def]
      have hmat : Algebra.traceMatrix ℚ (fun k : Fin n ↦
          (Pi.single (eI k) (1 : ℚ) : I → ℚ)) = 1 := by
        let wQ : Module.Basis (Fin n) ℚ (I → ℚ) := (Pi.basisFun ℚ I).reindex eI.symm
        ext j k
        simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.one_apply]
        rw [Algebra.trace_eq_matrix_trace wQ, Matrix.trace]
        by_cases hjk : j = k
        · subst hjk
          have hidem : (Pi.single (eI j) (1 : ℚ) : I → ℚ) * Pi.single (eI j) 1 =
              Pi.single (eI j) 1 := by
            ext i; by_cases h : i = eI j
            · subst h; simp
            · simp [h]
          have hwQ_app : ∀ m : Fin n, wQ m = Pi.single (eI m) 1 := fun m ↦ by
            simp [wQ, Module.Basis.reindex_apply, Pi.basisFun_apply]
          rw [Finset.sum_eq_single j]
          · rw [if_pos rfl, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hwQ_app j,
              hidem, hidem, ← hwQ_app j, Module.Basis.repr_self, Finsupp.single_eq_same]
          · intro m _ hm
            have h0 : (Pi.single (eI j) (1 : ℚ) : I → ℚ) * wQ m = 0 := by
              rw [hwQ_app m]; ext i; by_cases h : i = eI j
              · subst h; simp [eI.injective.ne hm.symm]
              · simp [h]
            rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hidem, h0, map_zero,
              Finsupp.coe_zero, Pi.zero_apply]
          · intro h; exact absurd (Finset.mem_univ j) h
        · have h0 : (Pi.single (eI j) (1 : ℚ) : I → ℚ) * Pi.single (eI k) 1 = 0 := by
            ext i; by_cases h : i = eI j
            · subst h; simp [eI.injective.ne hjk]
            · simp [h]
          rw [if_neg hjk, h0, map_zero]
          simp
      rw [hmat, Matrix.det_one]
    have hmulv := Algebra.discr_of_matrix_mulVec (fun k : Fin n ↦
      (Pi.single (eI k) (1 : ℚ) : I → ℚ)) (M.transpose.map (algebraMap R ℚ))
    rw [hmap_discr, hΨ_tr, show Algebra.discr ℚ (fun j : Fin n ↦ Ψ (1 ⊗ₜ[R] v j)) =
      (M.transpose.map (algebraMap R ℚ)).det ^ 2 * Algebra.discr ℚ (fun k : Fin n ↦
        (Pi.single (eI k) (1 : ℚ) : I → ℚ)) by
      rw [← hmulv]; congr 1; ext j i; rw [hwQ_eq j]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl,
      hdiscr_std, mul_one, map_pow, ← Matrix.det_transpose M]
    congr 1
    exact (RingHom.map_det (algebraMap R ℚ) M.transpose).symm
  -- `det M` is a unit in `R` because `discr R v` is nonzero modulo every maximal ideal of `R`.
  have hdet_unit : IsUnit M.det := by
    by_contra hnu
    obtain ⟨𝔪, h𝔪, hmem⟩ := Ideal.exists_le_maximal (Ideal.span {M.det})
      (Ideal.span_singleton_ne_top hnu)
    have hdet_in : M.det ∈ 𝔪 := hmem (Ideal.subset_span rfl)
    let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have hmap0 : Ideal.Quotient.mk 𝔪 (Algebra.discr R v) = 0 := by
      rw [hdiscr_eq, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hdet_in, zero_pow two_ne_zero]
    let vκ : Module.Basis (Fin n) (R ⧸ 𝔪) ((R ⧸ 𝔪) ⊗[R] A) := v.baseChange (R ⧸ 𝔪)
    have hmap_discr : Ideal.Quotient.mk 𝔪 (Algebra.discr R v) = Algebra.discr (R ⧸ 𝔪) vκ := by
      simp only [Algebra.discr_def, RingHom.map_det]
      congr 1; ext j k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
        Algebra.traceForm_apply, vκ, Module.Basis.baseChange_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [Algebra.trace_eq_matrix_trace v, Algebra.trace_eq_matrix_trace vκ,
        Matrix.trace, Matrix.trace, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, vκ,
        Module.Basis.baseChange_repr_tmul, Algebra.smul_def]
    rw [hmap_discr] at hmap0
    exact etale_field_discr_ne_zero (R ⧸ 𝔪) ((R ⧸ 𝔪) ⊗[R] A) vκ hmap0
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet_unit
  let invL : (I → R) →ₗ[R] A := (LinearMap.toMatrix w v).symm (↑hM_unit.unit⁻¹)
  let eLin : A ≃ₗ[R] (I → R) :=
    LinearEquiv.ofLinearMap Φ.toLinearMap invL
      (by
        apply (LinearMap.toMatrix w w).injective
        rw [LinearMap.toMatrix_comp w v w, LinearMap.toMatrix_id]
        dsimp only [invL]
        rw [LinearEquiv.apply_symm_apply]
        exact hM_unit.mul_val_inv)
      (by
        apply (LinearMap.toMatrix v v).injective
        rw [LinearMap.toMatrix_comp v w v, LinearMap.toMatrix_id]
        dsimp only [invL]
        rw [LinearEquiv.apply_symm_apply]
        exact hM_unit.val_inv_mul)
  exact ⟨AlgEquiv.ofBijective Φ eLin.bijective⟩

/-! ### Section 4: Functor of points of `Spec(I → R)` and `IsConstantGroupScheme` -/

/-- Bijection between `R`-algebra homomorphisms `(Γ → R) →ₐ[R] Γ(X, ⊤)` and locally constant
functions `X → Γ` for any finite type `Γ` and any `Spec(R)`-scheme `X`. -/
private noncomputable def algHomPiEquivLocallyConstant {R : Type} [CommRing R]
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] (X : Scheme.{0})
    (φR : R →+* Γ(X, ⊤)) :
    let _ : Algebra R Γ(X, ⊤) := φR.toAlgebra
    let _ : TopologicalSpace Γ := ⊥
    ((Γ → R) →ₐ[R] Γ(X, ⊤)) ≃ LocallyConstant X Γ := by
  let _ : Algebra R Γ(X, ⊤) := φR.toAlgebra
  let _ : TopologicalSpace Γ := ⊥
  have _ : DiscreteTopology Γ := ⟨rfl⟩
  have hex_uniq : ∀ (ψ : (Γ → R) →ₐ[R] Γ(X, ⊤)) (x : X),
      ∃! u : Γ, x ∈ X.basicOpen (ψ (Pi.single u 1)) := by
    intro ψ x
    have hsum1 : ∑ u : Γ, ψ (Pi.single u 1) = 1 := by
      rw [← map_sum]
      have : (∑ u : Γ, (Pi.single u (1 : R) : Γ → R)) = 1 := by
        ext u'; simp [Pi.single_apply]
      rw [this, map_one]
    have hex : ∃ u : Γ, x ∈ X.basicOpen (ψ (Pi.single u 1)) := by
      by_contra hall; push Not at hall
      have hnu : ∀ u : Γ, ¬ IsUnit (X.presheaf.germ ⊤ x (Set.mem_univ x) (ψ (Pi.single u 1))) :=
        fun u hu ↦ hall u (X.mem_basicOpen _ x (Set.mem_univ x) |>.mpr hu)
      have hmem : ∀ u : Γ, X.presheaf.germ ⊤ x (Set.mem_univ x) (ψ (Pi.single u 1)) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
        fun u ↦ Classical.not_not.mp fun hnm ↦ hnu u (IsLocalRing.notMem_maximalIdeal.mp hnm)
      have h1mem : ∑ u ∈ (Finset.univ : Finset Γ),
          X.presheaf.germ ⊤ x (Set.mem_univ x) (ψ (Pi.single u 1)) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
        Submodule.sum_mem _ fun u _ ↦ hmem u
      rw [← map_sum, hsum1, map_one] at h1mem
      exact IsLocalRing.maximalIdeal.isMaximal (X.presheaf.stalk x) |>.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
    obtain ⟨u₀, hu₀⟩ := hex
    refine ⟨u₀, hu₀, fun u₁ hu₁ ↦ ?_⟩
    by_contra hne
    have hmul0 : ψ (Pi.single u₁ 1) * ψ (Pi.single u₀ 1) = 0 := by
      rw [← map_mul]
      have : (Pi.single u₁ (1 : R) : Γ → R) * Pi.single u₀ 1 = 0 := by
        ext u'; by_cases h : u' = u₁ <;> simp [h, hne, Pi.single_apply]
      rw [this, map_zero]
    have hmem : x ∈ X.basicOpen (ψ (Pi.single u₁ 1) * ψ (Pi.single u₀ 1)) := by
      rw [Scheme.basicOpen_mul]; exact ⟨hu₁, hu₀⟩
    rw [hmul0, Scheme.basicOpen_zero] at hmem
    exact hmem
  let fwd : ((Γ → R) →ₐ[R] Γ(X, ⊤)) → LocallyConstant X Γ := fun ψ ↦
    { toFun := fun x ↦ (hex_uniq ψ x).choose
      isLocallyConstant := IsLocallyConstant.iff_isOpen_fiber.mpr fun u ↦ by
        have hfib : (fun x : X ↦ (hex_uniq ψ x).choose) ⁻¹' {u} =
            (X.basicOpen (ψ (Pi.single u 1)) : Set X) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
          exact ⟨fun h ↦ h ▸ (hex_uniq ψ x).choose_spec.1,
            fun h ↦ ((hex_uniq ψ x).choose_spec.2 u h).symm⟩
        rw [hfib]
        exact (X.basicOpen _).isOpen }
  have mkSec : ∀ (V : Γ → TopologicalSpace.Opens X),
      (∀ {u₁ u₂ : Γ}, u₁ ≠ u₂ → V u₁ ⊓ V u₂ = ⊥) →
      (⊤ : TopologicalSpace.Opens X) ≤ ⨆ c, V c →
      ∀ u : Γ, ∃! s : Γ(X, ⊤), ∀ c : Γ,
        X.presheaf.map (homOfLE (le_top : V c ≤ ⊤)).op s = if c = u then 1 else 0 := by
    intro V hdisj hcov u
    refine X.sheaf.existsUnique_gluing' V ⊤ (fun c ↦ homOfLE le_top) hcov
      (fun c ↦ if c = u then 1 else 0) ?_
    intro c₁ c₂
    by_cases hc : c₁ = c₂
    · subst hc; rfl
    · have hT := X.sheaf.isTerminalOfEqEmpty (hdisj hc)
      have h01 : (1 : Γ(X, V c₁ ⊓ V c₂)) = 0 := by
                  have hP := hT.hom_ext
                    (CommRingCat.ofHom (Polynomial.eval₂RingHom
                      (Int.castRingHom Γ(X, V c₁ ⊓ V c₂)) (1 : Γ(X, V c₁ ⊓ V c₂))))
                    (CommRingCat.ofHom (Polynomial.eval₂RingHom
                      (Int.castRingHom Γ(X, V c₁ ⊓ V c₂)) (0 : Γ(X, V c₁ ⊓ V c₂))))
                  have hx : (Polynomial.eval₂RingHom (Int.castRingHom Γ(X, V c₁ ⊓ V c₂)) 1)
                      Polynomial.X =
                      (Polynomial.eval₂RingHom (Int.castRingHom Γ(X, V c₁ ⊓ V c₂)) 0)
                      Polynomial.X := congrArg (fun f ↦ f.hom Polynomial.X) hP
                  rwa [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom,
                    Polynomial.eval₂_X, Polynomial.eval₂_X] at hx
      have hss : Subsingleton Γ(X, V c₁ ⊓ V c₂) := subsingleton_of_zero_eq_one h01.symm
      exact @Subsingleton.elim _ hss _ _
  let bwd : LocallyConstant X Γ → ((Γ → R) →ₐ[R] Γ(X, ⊤)) := fun lc ↦
    let V : Γ → TopologicalSpace.Opens X := fun u ↦
      ⟨lc ⁻¹' {u}, lc.isLocallyConstant.isOpen_fiber u⟩
    have hdisj : ∀ {u₁ u₂ : Γ}, u₁ ≠ u₂ → V u₁ ⊓ V u₂ = ⊥ := fun {u₁ u₂} hne ↦ by
      ext x
      simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff,
        TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      exact hne (h1.symm.trans h2)
    have hcov : (⊤ : TopologicalSpace.Opens X) ≤ ⨆ c, V c := fun x _ ↦
      TopologicalSpace.Opens.mem_iSup.mpr ⟨lc x, rfl⟩
    let sec : Γ → Γ(X, ⊤) := fun u ↦ (mkSec V hdisj hcov u).choose
    have hsec_res : ∀ u c : Γ,
        (X.presheaf.map (homOfLE (le_top : V c ≤ ⊤)).op).hom (sec u) =
          if c = u then 1 else 0 := fun u c ↦ (mkSec V hdisj hcov u).choose_spec.1 c
    have hgl_ext : ∀ s₁ s₂ : Γ(X, ⊤),
        (∀ c : Γ, (X.presheaf.map (homOfLE (le_top : V c ≤ ⊤)).op).hom s₁ =
          (X.presheaf.map (homOfLE (le_top : V c ≤ ⊤)).op).hom s₂) → s₁ = s₂ :=
      fun s₁ s₂ hall ↦ X.sheaf.eq_of_locally_eq' V ⊤ (fun _ ↦ homOfLE le_top) hcov s₁ s₂ hall
    have hsec_mul : ∀ u₁ u₂ : Γ, sec u₁ * sec u₂ = if u₁ = u₂ then sec u₁ else 0 := by
      intro u₁ u₂
      refine hgl_ext _ _ fun c ↦ ?_
      rw [map_mul, hsec_res u₁ c, hsec_res u₂ c]
      by_cases h12 : u₁ = u₂
      · subst h12; rw [if_pos rfl, hsec_res u₁ c]; split_ifs <;> simp
      · rw [if_neg h12, map_zero]
        by_cases hc1 : c = u₁
        · subst hc1; simp [h12]
        · simp [hc1]
    have hsec_sum : ∑ u : Γ, sec u = 1 := by
      refine hgl_ext _ _ fun c ↦ ?_
      rw [map_sum, map_one, Finset.sum_eq_single c]
      · simp [hsec_res]
      · intro u _ huc; simp [hsec_res, Ne.symm huc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    { toFun := fun f ↦ ∑ u : Γ, algebraMap R Γ(X, ⊤) (f u) * sec u
      map_one' := by simp [hsec_sum]
      map_zero' := by simp
      map_add' := fun f g ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_mul' := fun f g ↦ by
        simp only [Pi.mul_apply, map_mul, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [Finset.sum_eq_single u₁]
        · have hidem : sec u₁ * sec u₁ = sec u₁ := by simp [hsec_mul]
          rw [mul_mul_mul_comm, hidem]
        · intro u₂ _ h21
          have horth : sec u₂ * sec u₁ = 0 := by simp [hsec_mul, h21]
          rw [mul_mul_mul_comm, horth, mul_zero]
        · intro h; exact absurd (Finset.mem_univ u₁) h
      commutes' := fun r ↦ by
        change (∑ u : Γ, algebraMap R Γ(X, ⊤) r * sec u) = algebraMap R Γ(X, ⊤) r
        rw [← Finset.mul_sum, hsec_sum, mul_one] }
  refine
    { toFun := fwd
      invFun := bwd
      left_inv := fun ψ ↦ ?_
      right_inv := fun lc ↦ ?_ }
  · ext f
    have hf : f = ∑ u : Γ, f u • (Pi.single u (1 : R) : Γ → R) := by
      ext u'; simp [Pi.single_apply]
    conv_rhs => rw [hf]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    congr 1
    let W : Γ → TopologicalSpace.Opens X := fun c ↦
      ⟨fwd ψ ⁻¹' {c}, (fwd ψ).isLocallyConstant.isOpen_fiber c⟩
    have hWdisj : ∀ {u₁ u₂ : Γ}, u₁ ≠ u₂ → W u₁ ⊓ W u₂ = ⊥ := fun hne ↦ by
      ext x
      simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff,
        TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 ↦ hne (h1.symm.trans h2)
    have hWcov : (⊤ : TopologicalSpace.Opens X) ≤ ⨆ c, W c := fun x _ ↦
      TopologicalSpace.Opens.mem_iSup.mpr ⟨fwd ψ x, rfl⟩
    have hWeq : ∀ c : Γ, W c = X.basicOpen (ψ (Pi.single c 1)) := fun c ↦ by
      ext x
      exact ⟨fun h ↦ h ▸ (hex_uniq ψ x).choose_spec.1,
        fun h ↦ ((hex_uniq ψ x).choose_spec.2 c h).symm⟩
    refine X.sheaf.eq_of_locally_eq' W ⊤ (fun _ ↦ homOfLE le_top) hWcov _ _ fun c ↦ ?_
    refine ((mkSec W hWdisj hWcov u).choose_spec.1 c).trans ?_
    have hres_eq : ∀ s : Γ(X, ⊤),
        (X.presheaf.map (homOfLE (le_top : W c ≤ ⊤)).op).hom s =
        (X.presheaf.map (eqToHom (hWeq c)).op).hom
          ((X.presheaf.map (homOfLE (le_top : X.basicOpen (ψ (Pi.single c 1)) ≤ ⊤)).op).hom s) := by
      intro s
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    have hres_c : (X.presheaf.map (homOfLE (le_top : W c ≤ ⊤)).op).hom (ψ (Pi.single c 1)) = 1 := by
      set v := (X.presheaf.map
        (homOfLE (le_top : X.basicOpen (ψ (Pi.single c 1)) ≤ ⊤)).op).hom (ψ (Pi.single c 1))
      have hv_unit : IsUnit v := RingedSpace.isUnit_res_basicOpen X.toRingedSpace _
      have hv_idem : v * v = v := by
        dsimp [v]; rw [← map_mul, ← map_mul]
        congr 2; ext u'; by_cases h : u' = c <;> simp [h]
      have hv1 : v = 1 := hv_unit.mul_left_cancel (by rw [hv_idem, mul_one])
      refine (hres_eq _).trans ?_
      change (X.presheaf.map (eqToHom (hWeq c)).op).hom v = 1
      rw [hv1, map_one]
    symm
    by_cases hc : c = u
    · subst hc; rw [if_pos rfl]; exact hres_c
    · rw [if_neg hc]
      have hmul : (X.presheaf.map (homOfLE (le_top : W c ≤ ⊤)).op).hom (ψ (Pi.single u 1)) *
          (X.presheaf.map (homOfLE (le_top : W c ≤ ⊤)).op).hom (ψ (Pi.single c 1)) = 0 := by
        rw [← map_mul, ← map_mul]
        have horth : (Pi.single u (1 : R) : Γ → R) * Pi.single c 1 = 0 := by
          ext u'; by_cases h : u' = u <;> simp [h, Ne.symm hc, Pi.single_apply]
        rw [horth, map_zero, map_zero]
      exact (mul_one _).symm.trans (hres_c ▸ hmul)
  · ext x
    set u := lc x
    let W : Γ → TopologicalSpace.Opens X := fun c ↦
      ⟨lc ⁻¹' {c}, lc.isLocallyConstant.isOpen_fiber c⟩
    have hxW : x ∈ W u := rfl
    have hWdisj : ∀ {u₁ u₂ : Γ}, u₁ ≠ u₂ → W u₁ ⊓ W u₂ = ⊥ := fun hne ↦ by
      ext y
      simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff,
        TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 ↦ hne (h1.symm.trans h2)
    have hWcov : (⊤ : TopologicalSpace.Opens X) ≤ ⨆ c, W c := fun y _ ↦
      TopologicalSpace.Opens.mem_iSup.mpr ⟨lc y, rfl⟩
    have hres1 : (X.presheaf.map (homOfLE (le_top : W u ≤ ⊤)).op).hom
        (bwd lc (Pi.single u 1)) = 1 := by
      have hsingle : bwd lc (Pi.single u 1) = (mkSec W hWdisj hWcov u).choose := by
        dsimp [bwd]
        rw [Finset.sum_eq_single u]
        · simp
        · intro u' _ h; rw [Pi.single_eq_of_ne h, map_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ u) h
      rw [hsingle, (mkSec W hWdisj hWcov u).choose_spec.1 u, if_pos rfl]
    have hx_mem : x ∈ X.basicOpen (bwd lc (Pi.single u 1)) := by
      rw [X.mem_basicOpen _ x (Set.mem_univ x)]
      have hgerm : X.presheaf.germ ⊤ x (Set.mem_univ x) (bwd lc (Pi.single u 1)) =
          X.presheaf.germ (W u) x hxW
            ((X.presheaf.map (homOfLE (le_top : W u ≤ ⊤)).op).hom (bwd lc (Pi.single u 1))) :=
        (X.presheaf.germ_res_apply (homOfLE (le_top : W u ≤ ⊤)) x hxW _).symm
      rw [hgerm, hres1, map_one]
      exact isUnit_one
    exact ((hex_uniq (bwd lc) x).choose_spec.2 u hx_mem).symm

private lemma algHomPiEquivLocallyConstant_apply_eq {R : Type} [CommRing R]
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] (X : Scheme.{0}) (φR : R →+* Γ(X, ⊤))
    (ψ : let _ : Algebra R Γ(X, ⊤) := φR.toAlgebra
         (Γ → R) →ₐ[R] Γ(X, ⊤))
    (x : X) (u : Γ) :
    algHomPiEquivLocallyConstant X φR ψ x = u ↔ x ∈ X.basicOpen (ψ (Pi.single u 1)) := by
  let _ : Algebra R Γ(X, ⊤) := φR.toAlgebra
  constructor
  · rintro rfl
    have hspec : ∀ y : X, y ∈ X.basicOpen (ψ (Pi.single
        (algHomPiEquivLocallyConstant X φR ψ y) 1)) := by
      intro y
      have hP : ∀ h : ∃ u : Γ, y ∈ X.basicOpen (ψ (Pi.single u 1)) ∧
          ∀ u₁ : Γ, y ∈ X.basicOpen (ψ (Pi.single u₁ 1)) → u₁ = u,
          y ∈ X.basicOpen (ψ (Pi.single h.choose 1)) := fun h ↦ h.choose_spec.1
      exact hP _
    exact hspec x
  · intro hx
    set u₀ := algHomPiEquivLocallyConstant X φR ψ x
    have hx₀ : x ∈ X.basicOpen (ψ (Pi.single u₀ 1)) := by
      have hP : ∀ h : ∃ u : Γ, x ∈ X.basicOpen (ψ (Pi.single u 1)) ∧
          ∀ u₁ : Γ, x ∈ X.basicOpen (ψ (Pi.single u₁ 1)) → u₁ = u,
          x ∈ X.basicOpen (ψ (Pi.single h.choose 1)) := fun h ↦ h.choose_spec.1
      exact hP _
    by_contra hne
    have hmul0 : ψ (Pi.single u₀ 1) * ψ (Pi.single u 1) = 0 := by
      rw [← map_mul]
      have : (Pi.single u₀ (1 : R) : Γ → R) * Pi.single u 1 = 0 := by
        ext u'; by_cases h : u' = u₀ <;> simp [h, hne, Pi.single_apply]
      rw [this, map_zero]
    have hmem : x ∈ X.basicOpen (ψ (Pi.single u₀ 1) * ψ (Pi.single u 1)) := by
      rw [Scheme.basicOpen_mul]; exact ⟨hx₀, hx⟩
    rw [hmul0, Scheme.basicOpen_zero] at hmem
    exact hmem

/-- Natural equivalence `(T ⟶ G.X) ≃ ((I → R) →ₐ[R] Γ(T.left, ⊤))` when `G.X ≅_S Spec(I → R)`. -/
private noncomputable def overHomEquivAlgHom {R : Type} [CommRing R]
    (G : let _ := Over.cartesianMonoidalCategory (Spec (CommRingCat.of R))
         let _ := Over.braidedCategory (Spec (CommRingCat.of R))
         CommGrp (Over (Spec (CommRingCat.of R))))
    {B : Type} [CommRing B] [Algebra R B]
    (hBiso : G.X.left ≅ Spec (CommRingCat.of B))
    (hBover : hBiso.inv ≫ G.X.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (T : Over (Spec (CommRingCat.of R))) :
    let _ : Algebra R Γ(T.left, ⊤) :=
      (T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
    (T ⟶ G.X) ≃ (B →ₐ[R] Γ(T.left, ⊤)) := by
  let S := Spec (CommRingCat.of R)
  let _ := Over.cartesianMonoidalCategory S
  let _ := Over.braidedCategory S
  let φT : R →+* Γ(T.left, ⊤) :=
    T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  let _ : Algebra R Γ(T.left, ⊤) := φT.toAlgebra
  let shEq : ∀ C : Type, [CommRing C] →
      (T.left ⟶ Spec (CommRingCat.of C)) ≃ (CommRingCat.of C ⟶ Γ(T.left, ⊤)) :=
    fun C _ ↦ Scheme.toSpecΓ T.left |> fun _ ↦
      { toFun := fun f ↦ (Scheme.ΓSpecIso (CommRingCat.of C)).inv ≫ f.appTop
        invFun := fun φ ↦ T.left.toSpecΓ ≫ Spec.map φ
        left_inv := fun f ↦ by
          dsimp only
          rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality f,
            Category.assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
        right_inv := fun φ ↦ by
          dsimp only
          rw [Scheme.Hom.comp_appTop, ← Category.assoc]
          have hnat := Scheme.ΓSpecIso_naturality φ
          have h1 : (Scheme.ΓSpecIso (CommRingCat.of C)).inv ≫ (Spec.map φ).appTop =
              φ ≫ (Scheme.ΓSpecIso Γ(T.left, ⊤)).inv := by
            rw [← cancel_mono (Scheme.ΓSpecIso Γ(T.left, ⊤)).hom, Category.assoc,
              Category.assoc, Iso.inv_hom_id, Category.comp_id, hnat, Iso.inv_hom_id_assoc]
          rw [h1, Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id] }
  have hsh_nat : ∀ {C₁ C₂ : Type} [CommRing C₁] [CommRing C₂]
      (f : T.left ⟶ Spec (CommRingCat.of C₁)) (α : C₂ →+* C₁),
      shEq C₂ (f ≫ Spec.map (CommRingCat.ofHom α)) =
        CommRingCat.ofHom α ≫ shEq C₁ f := by
    intro C₁ C₂ _ _ f α
    change (Scheme.ΓSpecIso (CommRingCat.of C₂)).inv ≫
      (f ≫ Spec.map (CommRingCat.ofHom α)).appTop = _
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of C₂)).inv ≫
        (Spec.map (CommRingCat.ofHom α)).appTop =
        CommRingCat.ofHom α ≫ (Scheme.ΓSpecIso (CommRingCat.of C₁)).inv := by
      apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of C₂)).hom).mp
      rw [Iso.hom_inv_id_assoc]
      apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of C₁)).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom α)
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, h1, Category.assoc]; rfl
  exact
    { toFun := fun g ↦
        { toRingHom := (shEq B (g.left ≫ hBiso.hom)).hom
          commutes' := fun r ↦ by
            have hover_g : (g.left ≫ hBiso.hom) ≫
                Spec.map (CommRingCat.ofHom (algebraMap R B)) = T.hom := by
              rw [Category.assoc, ← hBover, Iso.hom_inv_id_assoc, Over.w g]
            have h1 := congrArg (shEq R) hover_g
            rw [hsh_nat] at h1
            exact congrArg (fun h ↦ h.hom r) h1 }
      invFun := fun ψ ↦
        let f : T.left ⟶ Spec (CommRingCat.of B) := (shEq B).symm (CommRingCat.ofHom ψ.toRingHom)
        Over.homMk (f ≫ hBiso.inv) (by
          rw [Category.assoc, hBover]
          apply (shEq R).injective
          rw [hsh_nat, Equiv.apply_symm_apply]
          exact CommRingCat.hom_ext (RingHom.ext fun r ↦ ψ.commutes r))
      left_inv := fun g ↦ Over.OverMorphism.ext (by
        change ((shEq B).symm (shEq B (g.left ≫ hBiso.hom))) ≫ hBiso.inv = g.left
        rw [Equiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      right_inv := fun ψ ↦ AlgHom.ext fun b ↦ by
        change (shEq B (((shEq B).symm (CommRingCat.ofHom ψ.toRingHom) ≫ hBiso.inv) ≫
          hBiso.hom)).hom b = ψ b
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Equiv.apply_symm_apply]
        rfl }

/-- Construct `IsConstantGroupScheme` from `G.X ≅_S Spec(I → R)` over a domain `R`. -/
private lemma isConstantGroupScheme_of_split {R : Type} [CommRing R] [IsDomain R]
    (G : let _ := Over.cartesianMonoidalCategory (Spec (CommRingCat.of R))
         let _ := Over.braidedCategory (Spec (CommRingCat.of R))
         CommGrp (Over (Spec (CommRingCat.of R))))
    (I : Type) [Fintype I]
    (hiso : G.X.left ≅ Spec (CommRingCat.of (I → R)))
    (hover : hiso.inv ≫ G.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R (I → R)))) :
    IsConstantGroupScheme (Spec (CommRingCat.of R)) G := by
  classical
  let S : Scheme.{0} := Spec (CommRingCat.of R)
  let _ := Over.cartesianMonoidalCategory S
  let _ := Over.braidedCategory S
  let U₀ : Over S := MonoidalCategory.tensorUnit (Over S)
  let Γ : Type := U₀ ⟶ G.X
  let instCG : CommGroup Γ :=
    { (inferInstance : Group Γ) with
      mul_comm := fun a b ↦ by
        change CartesianMonoidalCategory.lift a b ≫ MonObj.mul =
          CartesianMonoidalCategory.lift b a ≫ MonObj.mul
        have hbr : (β_ G.X G.X).hom ≫ MonObj.mul = MonObj.mul := IsCommMonObj.mul_comm G.X
        have hsw : CartesianMonoidalCategory.lift a b ≫ (β_ G.X G.X).hom =
            CartesianMonoidalCategory.lift b a := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← hsw, Category.assoc, hbr] }
  let _ : TopologicalSpace Γ := ⊥
  have _ : DiscreteTopology Γ := ⟨rfl⟩
  -- Identify `Γ ≃ ((I → R) →ₐ[R] R) ≃ I` since `R` is a domain.
  have hU₀_iso : U₀.left ≅ S := Iso.refl S
  let eΓR : Γ(U₀.left, ⊤) ≃+* R :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  let _ : Algebra R Γ(U₀.left, ⊤) :=
    (U₀.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
  let eHom₀ : Γ ≃ ((I → R) →ₐ[R] Γ(U₀.left, ⊤)) := overHomEquivAlgHom G hiso hover U₀
  let hpi_dom : ((I → R) →ₐ[R] R) ≃ I :=
    { toFun := fun ψ ↦
        have hex : ∃ i : I, ψ (Pi.single i 1) = 1 := by
          by_contra hall; push Not at hall
          have h0 : ∀ i : I, ψ (Pi.single i 1) = 0 := by
            intro i
            have hidem : ψ (Pi.single i 1) * (ψ (Pi.single i 1) - 1) = 0 := by
              rw [mul_sub, mul_one, ← map_mul,
                show (Pi.single i (1 : R) : I → R) * Pi.single i 1 = Pi.single i 1 by
                  ext j; by_cases h : j = i <;> simp [h], sub_self]
            exact (mul_eq_zero.mp hidem).resolve_right (sub_ne_zero.mpr (hall i))
          have h1 : (1 : R) = 0 := by
            have : (∑ i : I, (Pi.single i (1 : R) : I → R)) = 1 := by
              ext j; simp
            rw [← map_one ψ, ← this, map_sum, Finset.sum_eq_zero fun i _ ↦ h0 i]
          exact one_ne_zero h1
        hex.choose
      invFun := fun i ↦ Pi.evalAlgHom R (fun _ ↦ R) i
      left_inv := fun ψ ↦ by
        have hspec : ∀ h : ∃ i : I, ψ (Pi.single i 1) = 1,
            Pi.evalAlgHom R (fun _ ↦ R) h.choose = ψ := by
          intro h
          set i₀ : I := h.choose
          have hi₀ : ψ (Pi.single i₀ 1) = 1 := h.choose_spec
          ext f
          have hf : f = ∑ i : I, f i • (Pi.single i (1 : R) : I → R) := by
            ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          conv_rhs => rw [hf]
          rw [map_sum, Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro i _ hi
            have h0 : ψ (Pi.single i 1) * ψ (Pi.single i₀ 1) = 0 := by
              rw [← map_mul,
                show (Pi.single i (1 : R) : I → R) * Pi.single i₀ 1 = 0 by
                  ext j; by_cases hj : j = i <;> simp [hj, hi, Pi.single_apply], map_zero]
            rw [hi₀, mul_one] at h0
            simp [h0, Algebra.smul_def]
          · intro hm; exact absurd (Finset.mem_univ i₀) hm
        exact hspec _
      right_inv := fun i ↦ by
        have hspec : ∀ h : ∃ j : I, (Pi.single j (1 : R) : I → R) i = 1, h.choose = i := by
          intro h
          have hi₀ : (Pi.single h.choose (1 : R) : I → R) i = 1 := h.choose_spec
          by_contra hne
          rw [Pi.single_eq_of_ne (Ne.symm hne)] at hi₀
          exact zero_ne_one hi₀
        exact hspec _ }
  let eΓI : Γ ≃ I :=
    (eHom₀.trans
      { toFun := fun ψ ↦
          { toRingHom := eΓR.toRingHom.comp ψ.toRingHom
            commutes' := fun r ↦ by
              change eΓR (ψ (algebraMap R (I → R) r)) = r
              rw [ψ.commutes]
              change (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
                ((Scheme.Hom.appTop (𝟙 S)).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) = r
              simp }
        invFun := fun ψ ↦
          { toRingHom := eΓR.symm.toRingHom.comp ψ.toRingHom
            commutes' := fun r ↦ by
              change eΓR.symm (ψ (algebraMap R (I → R) r)) =
                (Scheme.Hom.appTop (𝟙 S)).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
              rw [ψ.commutes, Scheme.Hom.id_appTop]; rfl }
        left_inv := fun ψ ↦ AlgHom.ext fun f ↦ eΓR.symm_apply_apply (ψ f)
        right_inv := fun ψ ↦ AlgHom.ext fun f ↦ eΓR.apply_symm_apply (ψ f) }).trans hpi_dom
  let _ : Fintype Γ := Fintype.ofEquiv I eΓI.symm
  -- Reindex `I → R` to `Γ → R` so `u : Γ` corresponds to `eval u`.
  let reind : (I → R) ≃ₐ[R] (Γ → R) := AlgEquiv.piCongrLeft' R (fun _ ↦ R) eΓI.symm
  let hisoΓ' : G.X.left ≅ Spec (CommRingCat.of (Γ → R)) :=
    hiso ≪≫ Scheme.Spec.mapIso reind.toRingEquiv.toCommRingCatIso.symm.op
  have hoverΓ : hisoΓ'.inv ≫ G.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R (Γ → R))) := by
    have hinv : hisoΓ'.inv = Spec.map reind.toRingEquiv.toCommRingCatIso.hom ≫ hiso.inv := rfl
    rw [hinv, Category.assoc, hover, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ reind.commutes r))
  -- Build the natural equivalence `e₀ T : (T ⟶ G.X) ≃ LocallyConstant T.left Γ`.
  let e₀ : ∀ T : Over S, (T ⟶ G.X) ≃ LocallyConstant T.left Γ := fun T ↦
    (overHomEquivAlgHom G hisoΓ' hoverΓ T).trans
      (algHomPiEquivLocallyConstant T.left
        (T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom))
  have hnat : ∀ ⦃T' T : Over S⦄ (α : T' ⟶ T) (g : T ⟶ G.X) (x : T'.left),
      e₀ T' (α ≫ g) x = e₀ T g (α.left.base x) := by
    intro T' T α g x
    set u := e₀ T g (α.left.base x)
    change algHomPiEquivLocallyConstant T'.left _
      (overHomEquivAlgHom G hisoΓ' hoverΓ T' (α ≫ g)) x = u
    rw [algHomPiEquivLocallyConstant_apply_eq]
    have hx : α.left.base x ∈ T.left.basicOpen
        (overHomEquivAlgHom G hisoΓ' hoverΓ T g (Pi.single u 1)) :=
      (algHomPiEquivLocallyConstant_apply_eq _ _ _ _ u).mp rfl
    have happ : overHomEquivAlgHom G hisoΓ' hoverΓ T' (α ≫ g) (Pi.single u 1) =
        α.left.appTop.hom (overHomEquivAlgHom G hisoΓ' hoverΓ T g (Pi.single u 1)) := by
      change ((Scheme.ΓSpecIso (CommRingCat.of (Γ → R))).inv ≫
        ((α.left ≫ g.left) ≫ hisoΓ'.hom).appTop).hom (Pi.single u 1) =
        α.left.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of (Γ → R))).inv ≫
          (g.left ≫ hisoΓ'.hom).appTop).hom (Pi.single u 1))
      rw [Category.assoc, Scheme.Hom.comp_appTop, ← Category.assoc]
      rfl
    rw [happ]
    have hpre := Scheme.preimage_basicOpen α.left
      (overHomEquivAlgHom G hisoΓ' hoverΓ T g (Pi.single u 1))
    have hset : x ∈ (α.left ⁻¹ᵁ T.left.basicOpen
        (overHomEquivAlgHom G hisoΓ' hoverΓ T g (Pi.single u 1)) : Set T'.left) := hx
    rw [hpre] at hset
    exact hset
  have hU₀_eval : ∀ (u : Γ) (s : U₀.left), e₀ U₀ u s = u := by
    intro u s
    change algHomPiEquivLocallyConstant U₀.left _ (overHomEquivAlgHom G hisoΓ' hoverΓ U₀ u) s = u
    rw [algHomPiEquivLocallyConstant_apply_eq]
    have h1 : overHomEquivAlgHom G hisoΓ' hoverΓ U₀ u (Pi.single u 1) = 1 := by
      have hreind : overHomEquivAlgHom G hisoΓ' hoverΓ U₀ u (Pi.single u 1) =
          eHom₀ u (reind.symm (Pi.single u 1)) := by
        have hmap : (Scheme.ΓSpecIso (CommRingCat.of (Γ → R))).inv ≫
            (Spec.map reind.toRingEquiv.toCommRingCatIso.inv).appTop =
            reind.toRingEquiv.toCommRingCatIso.inv ≫
              (Scheme.ΓSpecIso (CommRingCat.of (I → R))).inv := by
          apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (Γ → R))).hom).mp
          rw [Iso.hom_inv_id_assoc]
          apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of (I → R))).hom).mp
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          exact Scheme.ΓSpecIso_naturality reind.toRingEquiv.toCommRingCatIso.inv
        have hhom : ((u.left ≫ hisoΓ'.hom).appTop) =
            (Spec.map reind.toRingEquiv.toCommRingCatIso.inv).appTop ≫
              (u.left ≫ hiso.hom).appTop := by
          have h1 : u.left ≫ hisoΓ'.hom = (u.left ≫ hiso.hom) ≫
              Spec.map reind.toRingEquiv.toCommRingCatIso.inv := (Category.assoc _ _ _).symm
          rw [h1, Scheme.Hom.comp_appTop]
        change ((Scheme.ΓSpecIso (CommRingCat.of (Γ → R))).inv ≫
          (u.left ≫ hisoΓ'.hom).appTop).hom (Pi.single u 1) =
          ((Scheme.ΓSpecIso (CommRingCat.of (I → R))).inv ≫
            (u.left ≫ hiso.hom).appTop).hom (reind.symm (Pi.single u 1))
        rw [hhom, ← Category.assoc, hmap, Category.assoc]
        rfl
      have hsingle : reind.symm (Pi.single u 1) = Pi.single (eΓI u) 1 := by
        apply reind.injective
        rw [AlgEquiv.apply_symm_apply]
        ext v
        symm
        change (Pi.single (eΓI u) (1 : R) : I → R) (eΓI v) =
          (Pi.single u (1 : R) : Γ → R) v
        by_cases hvu : v = u
        · subst hvu; simp
        · simp [hvu, eΓI.injective.ne hvu]
      rw [hreind, hsingle]
      apply eΓR.injective
      rw [map_one]
      let singleU : I → R := Pi.single (eΓI u) (1 : R)
      have heval : (hpi_dom.symm (eΓI u)) singleU = 1 := by
        change singleU (eΓI u) = 1
        simp [singleU]
      have hsymm : (hpi_dom.symm (eΓI u) : (I → R) →ₐ[R] R) =
          { toRingHom := eΓR.toRingHom.comp (eHom₀ u).toRingHom
            commutes' := fun r ↦ by
              change eΓR (eHom₀ u (algebraMap R (I → R) r)) = r
              rw [(eHom₀ u).commutes]; change eΓR ((Scheme.Hom.appTop (𝟙 S)).hom (eΓR.symm r)) = r
              rw [Scheme.Hom.id_appTop]; exact eΓR.apply_symm_apply r } := by
        exact hpi_dom.symm_apply_apply _
      rw [hsymm] at heval
      exact heval
    rw [h1, Scheme.basicOpen_of_isUnit _ isUnit_one]
    trivial
  -- Deduce multiplicativity of `e₀ T` locally on `T.left`.
  have hmul : ∀ (T : Over S) (g₁ g₂ : T ⟶ G.X), e₀ T (g₁ * g₂) = e₀ T g₁ * e₀ T g₂ := by
    intro T g₁ g₂
    apply LocallyConstant.ext; intro x
    set u₁ := e₀ T g₁ x
    set u₂ := e₀ T g₂ x
    let W : TopologicalSpace.Opens T.left :=
      ⟨(e₀ T g₁ ⁻¹' {u₁}) ∩ (e₀ T g₂ ⁻¹' {u₂}),
        ((e₀ T g₁).isLocallyConstant.isOpen_fiber u₁).inter
          ((e₀ T g₂).isLocallyConstant.isOpen_fiber u₂)⟩
    let TW : Over S := Over.mk (Scheme.Opens.ι W ≫ T.hom)
    let iW : TW ⟶ T := Over.homMk (Scheme.Opens.ι W) rfl
    let pW : TW ⟶ U₀ := CartesianMonoidalCategory.toUnit TW
    have h1 : iW ≫ g₁ = pW ≫ u₁ := by
      apply (e₀ TW).injective; apply LocallyConstant.ext; intro z
      have hz1 : e₀ T g₁ z.1 = u₁ := z.2.1
      rw [hnat iW g₁ z, hnat pW u₁ z, hU₀_eval u₁]
      exact hz1
    have h2 : iW ≫ g₂ = pW ≫ u₂ := by
      apply (e₀ TW).injective; apply LocallyConstant.ext; intro z
      have hz2 : e₀ T g₂ z.1 = u₂ := z.2.2
      rw [hnat iW g₂ z, hnat pW u₂ z, hU₀_eval u₂]
      exact hz2
    have h12 : iW ≫ (g₁ * g₂) = pW ≫ (u₁ * u₂) := by
      rw [MonObj.comp_mul, h1, h2, ← MonObj.comp_mul]
    let xW : TW.left := ⟨x, rfl, rfl⟩
    have hx_base : iW.left.base xW = x := rfl
    calc e₀ T (g₁ * g₂) x = e₀ TW (iW ≫ (g₁ * g₂)) xW := (hnat iW (g₁ * g₂) xW).symm
      _ = e₀ TW (pW ≫ (u₁ * u₂)) xW := by rw [h12]
      _ = e₀ U₀ (u₁ * u₂) (pW.left.base xW) := hnat pW (u₁ * u₂) xW
      _ = u₁ * u₂ := hU₀_eval (u₁ * u₂) _
  exact ⟨Γ, instCG, inferInstance,
    fun T ↦ MulEquiv.mk (e₀ T) (hmul T),
    fun T' T α g x ↦ hnat α g x⟩

/-- Extract the finite flat etale `BaseRing N`-algebra of global sections of `G`. -/
private lemma extract_coord_ring (N : ℕ)
    (G : let _ := Over.cartesianMonoidalCategory (baseScheme N)
         let _ := Over.braidedCategory (baseScheme N)
         CommGrp (Over (baseScheme N)))
    (hFin : IsFinite G.X.hom) (hFlat : Flat G.X.hom) (hEt : Etale G.X.hom) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (BaseRing N) A)
      (_ : Module.Finite (BaseRing N) A) (_ : Module.Flat (BaseRing N) A)
      (_ : Algebra.Etale (BaseRing N) A) (hiso : G.X.left ≅ Spec (CommRingCat.of A)),
      hiso.inv ≫ G.X.hom = Spec.map (CommRingCat.ofHom (algebraMap (BaseRing N) A)) := by
  let _ := Over.cartesianMonoidalCategory (baseScheme N)
  let _ := Over.braidedCategory (baseScheme N)
  have _ : IsFinite G.X.hom := hFin
  have _ : Flat G.X.hom := hFlat
  have _ : Etale G.X.hom := hEt
  have _ : IsAffine (baseScheme N) := by unfold baseScheme; infer_instance
  have _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let R : Type := BaseRing N
  let A : Type := Γ(G.X.left, ⊤)
  let φRA : R →+* A :=
    G.X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  let _ : Algebra R A := φRA.toAlgebra
  have hS_inv : (baseScheme N).isoSpec.inv =
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
    have hk : Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom =
        (baseScheme N).isoSpec.hom :=
      AlgebraicGeometry.SpecMap_ΓSpecIso_hom (CommRingCat.of R)
    apply (cancel_mono (baseScheme N).isoSpec.hom).mp
    rw [Iso.inv_hom_id, ← hk]
    symm
    refine (Spec.map_comp _ _).symm.trans ?_
    rw [(Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id]
    exact Spec.map_id _
  have hAover : G.X.left.isoSpec.inv ≫ G.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [← Scheme.isoSpec_inv_naturality G.X.hom, hS_inv]
    exact (Spec.map_comp _ _).symm
  have hmap_fin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    rw [← hAover]; have hi : IsFinite G.X.left.isoSpec.inv := inferInstance
    exact MorphismProperty.comp_mem @IsFinite _ _ hi hFin
  have hmap_flat : Flat (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    rw [← hAover]; exact Flat.comp G.X.left.isoSpec.inv G.X.hom
  have hmap_et : Etale (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    rw [← hAover]; exact Etale.etale_comp G.X.left.isoSpec.inv G.X.hom
  have hMfin : Module.Finite R A :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hmap_fin)
  have hMflat : Module.Flat R A :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mp hmap_flat
  have hAet : Algebra.Etale R A :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hmap_et)
  exact ⟨A, inferInstance, inferInstance, hMfin, hMflat, hAet, G.X.left.isoSpec, hAover⟩

end OMA.P_mo_285462

/-! ### Main theorem -/

open AlgebraicGeometry CategoryTheory in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_285462.main := by
  intro N p hN hp hp_odd _hpN _ _ _ G hEt hAdm hFrob
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := Over.cartesianMonoidalCategory (OMA.S_mo_285462.baseScheme N)
  let _ := Over.braidedCategory (OMA.S_mo_285462.baseScheme N)
  let R : Type := OMA.S_mo_285462.BaseRing N
  obtain ⟨A, _, _, _, _, _, hAiso, hAover⟩ :=
    OMA.P_mo_285462.extract_coord_ring N G hAdm.1.1 hAdm.1.2 hEt
  -- Generic fiber decomposition of `ℚ ⊗_R A`.
  let _ : Algebra R ℚ :=
    (IsLocalization.Away.lift (N : ℤ)
      (show IsUnit (algebraMap ℤ ℚ (N : ℤ)) from
        IsUnit.mk0 ((N : ℤ) : ℚ) (by exact_mod_cast hN.ne'))).toAlgebra
  have hRQ_int : ∀ z : ℤ, algebraMap R ℚ (algebraMap ℤ R z) = (z : ℚ) := fun z ↦
    IsLocalization.Away.lift_eq (N : ℤ) _ z
  have _ : Algebra.Etale ℚ (ℚ ⊗[R] A) := inferInstance
  obtain ⟨I, hIfin, Ki, hKfield, hKalg, Ψ, hKfs⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod ℚ (ℚ ⊗[R] A)).mp inferInstance
  let _ : Fintype I := Fintype.ofFinite I
  let _ : ∀ i, Field (Ki i) := hKfield
  let _ : ∀ i, Algebra ℚ (Ki i) := hKalg
  have _ : ∀ i, FiniteDimensional ℚ (Ki i) := fun i ↦ (hKfs i).1
  obtain ⟨k_orb, horb⟩ := OMA.P_mo_285462.qbar_orbits_prime_pow hN hp hp_odd G hAdm hFrob
  have hdeg1 : ∀ i : I, Module.finrank ℚ (Ki i) = 1 := fun i ↦
    @OMA.P_mo_285462.generic_fiber_factor_finrank_one N p hN hp hp_odd G hAdm.1.1 hFrob k_orb horb
      A _ ‹_› ‹_› hAiso hAover ‹_› hRQ_int (Ki i) _ _ (hKfs i).1
      ((Pi.evalAlgHom ℚ Ki i).comp Ψ.toAlgHom)
      ((Function.surjective_eval i).comp Ψ.surjective)
  have hKeq : ∀ i : I, Nonempty (Ki i ≃ₐ[ℚ] ℚ) := by
    intro i
    have hbij : Function.Bijective (Algebra.ofId ℚ (Ki i)) := by
      refine ⟨(algebraMap ℚ (Ki i)).injective, ?_⟩
      have hsurj : LinearMap.range (Algebra.linearMap ℚ (Ki i)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [LinearMap.finrank_range_of_inj (algebraMap ℚ (Ki i)).injective,
            Module.finrank_self, hdeg1 i])
      intro x
      exact LinearMap.mem_range.mp (hsurj ▸ Submodule.mem_top)
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId ℚ (Ki i)) hbij).symm⟩
  let eKi : ∀ i : I, Ki i ≃ₐ[ℚ] ℚ := fun i ↦ Classical.choice (hKeq i)
  let Ψ' : (ℚ ⊗[R] A) ≃ₐ[ℚ] (I → ℚ) :=
    Ψ.trans
      { toFun := fun f i ↦ eKi i (f i)
        invFun := fun g i ↦ (eKi i).symm (g i)
        left_inv := fun f ↦ funext fun i ↦ (eKi i).symm_apply_apply (f i)
        right_inv := fun g ↦ funext fun i ↦ (eKi i).apply_symm_apply (g i)
        map_mul' := fun f g ↦ funext fun i ↦ map_mul (eKi i) (f i) (g i)
        map_add' := fun f g ↦ funext fun i ↦ map_add (eKi i) (f i) (g i)
        commutes' := fun q ↦ funext fun i ↦ (eKi i).commutes q }
  obtain ⟨Φ⟩ := OMA.P_mo_285462.descend_split_etale N hN A I hRQ_int ⟨Ψ'⟩
  have hle_nzd : Submonoid.powers (N : ℤ) ≤ nonZeroDivisors ℤ := by
    rintro _ ⟨m, rfl⟩
    exact Submonoid.pow_mem _ (mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hN.ne')) m
  have _ : IsDomain R := IsLocalization.isDomain_localization hle_nzd
  let hiso : G.X.left ≅ AlgebraicGeometry.Spec (CommRingCat.of (I → R)) :=
    hAiso ≪≫
      AlgebraicGeometry.Scheme.Spec.mapIso Φ.toRingEquiv.toCommRingCatIso.symm.op
  have hover : hiso.inv ≫ G.X.hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R (I → R))) := by
    have hinv : hiso.inv =
        AlgebraicGeometry.Spec.map Φ.toRingEquiv.toCommRingCatIso.hom ≫
          hAiso.inv := rfl
    rw [hinv, CategoryTheory.Category.assoc, hAover]
    refine (Spec.map_comp _ _).symm.trans ?_
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ Φ.commutes r))
  exact OMA.P_mo_285462.isConstantGroupScheme_of_split G I hiso hover
