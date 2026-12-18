import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R3
import Mathlib

-- Credit: @Oceanswave (with Stepanov prime-field helper adapted from @yhay81)
/-!
# Absolute convergence of the Hasse–Weil L-series on `Re s > 3/2` over any number field

We prove `LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s` for every elliptic curve `E` over
any number field `K` and every `s : ℂ` with `3 / 2 < s.re`:
1. Each residue field `IsLocalRing.ResidueField (v.adicCompletionIntegers K)` is ring-isomorphic
   to `𝓞 K ⧸ v.asIdeal`, hence has cardinality `Ideal.absNorm v.asIdeal = p ^ f ≥ 2`.
2. For split primes (`f = 1`) with `p ≥ 900`, Stepanov's polynomial method bounds
   `|a_v| ≤ 35 √p`, giving `|u_k| ≤ (36 √p)^k`. For primes with `f ≥ 2`, the trivial affine
   point-count bound `|a_v| ≤ q_v` already yields `q_v^(1 - σ) ≤ p^(2(1 - σ)) ≤ p^(-(1 + δ))`.
3. Finite Dirichlet convolutions submultiplicatively bound all partial sums of
   `‖LSeries.term ((↑) ∘ E.LFunction) s n‖`, establishing absolute convergence on `Re s > 3/2`.
-/

namespace OMA.P_HasseWeil_R3H1

open Polynomial Finset BigOperators
open scoped Classical

/- ### Part 1: Coefficient bounds for `PowerSeries.invOfUnit` -/

private lemma coeff_invOfUnit_one (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul]
  cases k with
  | zero => simp
  | succ m => simp

private lemma coeff_invOfUnit_one_sub_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) = 1 := by
  set g := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 - PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    omega

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) = (-1 : ℤ) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    rw [ih] at hc
    rw [pow_succ]
    linarith

private lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let φ : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
    let g := PowerSeries.invOfUnit φ 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro φ g
  have hφ : φ = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp only [φ]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have hconst : PowerSeries.constantCoeff φ = 1 := by
    rw [hφ]; simp
  have hmul : φ * g = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit φ 1
  have hX2 : ∀ n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * g) = PowerSeries.coeff n g := by
    intro n
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * g) = 0 := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  have hg1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2_1,
      PowerSeries.coeff_one] at hc
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero, hg0, mul_one] at hc
    omega
  refine ⟨hg0, hg1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2 k,
    PowerSeries.coeff_one] at hc
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hc
  linarith

private lemma quad_seq_eq_sum_roots {u : ℕ → ℤ} {a q : ℤ} {α β : ℂ}
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - q * u k)
    (hsum : α + β = (a : ℂ)) (hprod : α * β = (q : ℂ)) :
    ∀ k : ℕ, (u k : ℂ) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hu0]
    | 1 =>
      rw [hu1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [← hsum, add_comm]
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hcast : (u (m + 2) : ℂ) = (a : ℂ) * (u (m + 1) : ℂ) - (q : ℂ) * (u m : ℂ) := by
        exact_mod_cast hrec m
      rw [hcast, hm1, hm0, ← hsum, ← hprod]
      have h1 : α * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]; ring
      have h2 : β * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
          β ^ (m + 2) + α * β * ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        · rw [pow_succ]; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - (j + 1) = m - j := by omega
          rw [hsub, pow_succ]; ring
      have h3 : ∑ j ∈ Finset.range (m + 3), α ^ j * β ^ (m + 2 - j) =
          β ^ (m + 2) + ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
        rw [hsub]
      rw [add_mul, h1, h2, h3]
      ring

private lemma quad_seq_bound_trivial {u : ℕ → ℤ} {a : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (ha : |a| ≤ (q : ℤ))
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - (q : ℤ) * u k)
    (k : ℕ) :
    |(u k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ k := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have haR : |(a : ℝ)| ≤ (q : ℝ) := by exact_mod_cast ha
  have hex : ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = ((q : ℤ) : ℂ) ∧
      ‖α‖ ≤ (q : ℝ) ∧ ‖β‖ ≤ (q : ℝ) := by
    by_cases hdisc : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ)
    · let d : ℝ := Real.sqrt (4 * (q : ℝ) - (a : ℝ) ^ 2)
      have hd_sq : d ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
      let α : ℂ := ((a : ℝ) / 2 : ℝ) + Complex.I * ((d / 2 : ℝ) : ℂ)
      let β : ℂ := ((a : ℝ) / 2 : ℝ) - Complex.I * ((d / 2 : ℝ) : ℂ)
      have hα_re : α.re = (a : ℝ) / 2 := by simp [α]
      have hα_im : α.im = d / 2 := by simp [α]
      have hβ_re : β.re = (a : ℝ) / 2 := by simp [β]
      have hβ_im : β.im = -(d / 2) := by simp [β]
      have hnorm_sq : ‖α‖ ^ 2 = (q : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hα_re, hα_im]
        nlinarith [hd_sq]
      have hnorm_sqβ : ‖β‖ ^ 2 = (q : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hβ_re, hβ_im]
        nlinarith [hd_sq]
      have hα_le : ‖α‖ ≤ (q : ℝ) := by nlinarith [norm_nonneg α, hnorm_sq, hqR]
      have hβ_le : ‖β‖ ≤ (q : ℝ) := by nlinarith [norm_nonneg β, hnorm_sqβ, hqR]
      refine ⟨α, β, ?_, ?_, hα_le, hβ_le⟩
      · apply Complex.ext <;> simp [hα_re, hβ_re, hα_im, hβ_im]
      · apply Complex.ext
        · simp only [Complex.mul_re, hα_re, hβ_re, hα_im, hβ_im, Int.cast_natCast,
            Complex.natCast_re]
          nlinarith [hd_sq]
        · simp only [Complex.mul_im, hα_re, hβ_re, hα_im, hβ_im, Complex.intCast_im]
          ring
    · have hdisc' : 4 * (q : ℝ) < (a : ℝ) ^ 2 := lt_of_not_ge hdisc
      let d : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4 * (q : ℝ))
      have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
      have hd_sq : d ^ 2 = (a : ℝ) ^ 2 - 4 * (q : ℝ) := Real.sq_sqrt (by linarith)
      have hd_le : d ≤ |(a : ℝ)| := by
        have hsq : d ^ 2 ≤ |(a : ℝ)| ^ 2 := by rw [sq_abs, hd_sq]; linarith
        nlinarith [abs_nonneg (a : ℝ)]
      let αR : ℝ := ((a : ℝ) + d) / 2
      let βR : ℝ := ((a : ℝ) - d) / 2
      have hαR : |αR| ≤ (q : ℝ) := by
        have h1 : |αR| ≤ (|(a : ℝ)| + |d|) / 2 := by
          dsimp [αR]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        rw [abs_of_nonneg hd_nn] at h1
        linarith
      have hβR : |βR| ≤ (q : ℝ) := by
        have h1 : |βR| ≤ (|(a : ℝ)| + |d|) / 2 := by
          dsimp [βR]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
        rw [abs_of_nonneg hd_nn] at h1
        linarith
      refine ⟨(αR : ℂ), (βR : ℂ), ?_, ?_, ?_, ?_⟩
      · apply Complex.ext
        · simp [αR, βR]; ring
        · simp
      · apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Int.cast_natCast,
            Complex.natCast_re, mul_zero, sub_zero]
          dsimp [αR, βR]; nlinarith [hd_sq]
        · simp
      · simpa [Complex.norm_real] using hαR
      · simpa [Complex.norm_real] using hβR
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := hex
  have hformula := quad_seq_eq_sum_roots hu0 hu1 hrec hsum hprod k
  have hnorm_eq : |(u k : ℝ)| = ‖(u k : ℂ)‖ := by rw [Complex.norm_intCast]
  rw [hnorm_eq, hformula]
  calc
    ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), (q : ℝ) ^ k := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow]
          calc
            ‖α‖ ^ j * ‖β‖ ^ (k - j)
                ≤ (q : ℝ) ^ j * (q : ℝ) ^ (k - j) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα j)
                    (pow_le_pow_left₀ (norm_nonneg _) hβ (k - j))
                    (pow_nonneg (norm_nonneg _) _) (pow_nonneg (by linarith) _)
            _ = (q : ℝ) ^ (j + (k - j)) := (pow_add _ _ _).symm
            _ = (q : ℝ) ^ k := by rw [Nat.add_sub_cancel' hjk]
    _ = ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ k := by simp

/- ### Part 2: Trivial point-count bound over any finite field -/

private lemma card_equation_fiber_le_two {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) (x : κ) :
    (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card ≤ 2 := by
  let S : Finset κ := Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have heq₀ : y₀ ^ 2 + W.a₁ * x * y₀ + W.a₃ * y₀ =
        x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (W.toAffine.equation_iff x y₀).mp (Finset.mem_filter.mp hy₀).2
    have hsub : S ⊆ {y₀, -y₀ - W.a₁ * x - W.a₃} := by
      intro y hy
      have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
          x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
        (W.toAffine.equation_iff x y).mp (Finset.mem_filter.mp hy).2
      have hprod : (y - y₀) * (y + y₀ + W.a₁ * x + W.a₃) = 0 := by
        linear_combination heq - heq₀
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by linear_combination h2)))
    calc S.card ≤ ({y₀, -y₀ - W.a₁ * x - W.a₃} : Finset κ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma card_point_eq_one_add {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card := by
  have heq : Nat.card W.toAffine.Point =
      Nat.card (Option {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2}) :=
    Nat.card_congr W.toAffine.nonsingularPointEquiv
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  omega

private lemma trivial_trace_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) :
    |(Fintype.card κ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)| ≤ (Fintype.card κ : ℤ) := by
  rw [card_point_eq_one_add W]
  have hsub : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)) ⊆
      (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)) := by
    intro xy hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2.1⟩
  have hle_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card ≤
      2 * Fintype.card κ := by
    have hcard_eq : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)).card =
        ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩⟩
      · intro a _ b _ h
        cases a; cases b; simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩
    rw [hcard_eq]
    calc ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card
        ≤ ∑ _x : κ, 2 := Finset.sum_le_sum fun x _ => card_equation_fiber_le_two W x
      _ = 2 * Fintype.card κ := by simp [mul_comm]
  have hns_le : (Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)).card ≤
      2 * Fintype.card κ := (Finset.card_le_card hsub).trans hle_eq
  rw [abs_le]
  omega

private lemma quad_seq_bound_hasse {u : ℕ → ℤ} {a : ℤ} {p : ℕ} {M : ℝ}
    (hM : 1 ≤ M) (ha : |(a : ℝ)| ≤ M * Real.sqrt (p : ℝ))
    (hu0 : u 0 = 1) (hu1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - (p : ℤ) * u k)
    (k : ℕ) :
    |(u k : ℝ)| ≤ ((M + 1) * Real.sqrt (p : ℝ)) ^ k := by
  have hs_nn : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hs_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hbase_nn : 0 ≤ (M + 1) * Real.sqrt (p : ℝ) := by positivity
  induction k using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hu0]
    | 1 =>
      rw [hu1, pow_one]
      nlinarith [ha, hs_nn]
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hcast : (u (m + 2) : ℝ) = (a : ℝ) * (u (m + 1) : ℝ) - (p : ℝ) * (u m : ℝ) := by
        exact_mod_cast hrec m
      rw [hcast]
      have htri : |(a : ℝ) * (u (m + 1) : ℝ) - (p : ℝ) * (u m : ℝ)| ≤
          |(a : ℝ)| * |(u (m + 1) : ℝ)| + (p : ℝ) * |(u m : ℝ)| := by
        calc
          |(a : ℝ) * (u (m + 1) : ℝ) - (p : ℝ) * (u m : ℝ)|
              ≤ |(a : ℝ) * (u (m + 1) : ℝ)| + |(p : ℝ) * (u m : ℝ)| := abs_sub _ _
          _ = |(a : ℝ)| * |(u (m + 1) : ℝ)| + (p : ℝ) * |(u m : ℝ)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (a := (p : ℝ)) (Nat.cast_nonneg p)]
      have h1 : |(a : ℝ)| * |(u (m + 1) : ℝ)| ≤
          (M * Real.sqrt (p : ℝ)) * ((M + 1) * Real.sqrt (p : ℝ)) ^ (m + 1) :=
        mul_le_mul ha hm1 (abs_nonneg _) (by positivity)
      have h2 : (p : ℝ) * |(u m : ℝ)| ≤ (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_left hm0 (Nat.cast_nonneg p)
      have hcomb :
          (M * Real.sqrt (p : ℝ)) * ((M + 1) * Real.sqrt (p : ℝ)) ^ (m + 1) +
            (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m =
          (M * (M + 1) + 1) * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by
        rw [pow_succ]
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := by
          rw [← sq, hs_sq]
        calc
          M * Real.sqrt (p : ℝ) * (((M + 1) * Real.sqrt (p : ℝ)) ^ m * ((M + 1) * Real.sqrt (p : ℝ))) +
              (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m
              = (M * (M + 1) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) + (p : ℝ)) *
                  ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by ring
          _ = (M * (M + 1) + 1) * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by
                rw [hsq]; ring
      have hgoal_eq : ((M + 1) * Real.sqrt (p : ℝ)) ^ (m + 2) =
          (M + 1) ^ 2 * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by
        rw [pow_add, pow_two]
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := by
          rw [← sq, hs_sq]
        calc
          ((M + 1) * Real.sqrt (p : ℝ)) ^ m * (((M + 1) * Real.sqrt (p : ℝ)) * ((M + 1) * Real.sqrt (p : ℝ)))
              = (M + 1) ^ 2 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) *
                  ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by ring
          _ = (M + 1) ^ 2 * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by rw [hsq]
      rw [hgoal_eq]
      have hcoeff : M * (M + 1) + 1 ≤ (M + 1) ^ 2 := by nlinarith
      have htail : (M * (M + 1) + 1) * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m ≤
          (M + 1) ^ 2 * (p : ℝ) * ((M + 1) * Real.sqrt (p : ℝ)) ^ m := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hbase_nn m)
        exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg p)
      linarith


/- ### Part 3: Stepanov's polynomial method (weak Hasse bound for `p ≥ 900`) -/

private lemma charP_of_card_prime {κ : Type*} [Field κ] [Fintype κ] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card κ = p) : CharP κ p := by
  have hdvd : addOrderOf (1 : κ) ∣ p := by
    rw [← hcard]
    exact addOrderOf_dvd_card
  have hne1 : addOrderOf (1 : κ) ≠ 1 := by
    intro h1
    have h0 := addOrderOf_nsmul_eq_zero (1 : κ)
    rw [h1, one_nsmul] at h0
    exact one_ne_zero h0
  have hord : addOrderOf (1 : κ) = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  refine ⟨fun n => ?_⟩
  rw [← nsmul_one, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord]

private lemma euler_criterion_field {κ : Type*} [Field κ] [Fintype κ] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Fintype.card κ = p) {a : κ} (ha : a ≠ 0) :
    (a ^ ((p - 1) / 2) = 1 ∨ a ^ ((p - 1) / 2) = -1) ∧
    ((∃ y : κ, y ^ 2 = a) ↔ a ^ ((p - 1) / 2) = 1) := by
  have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have h2h : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hpow1 : a ^ (p - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one a ha
  have hsq1 : (a ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, h2h, hpow1]
  refine ⟨sq_eq_one_iff.mp hsq1, ?_, ?_⟩
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := by intro h; subst h; simp at ha
    rw [← pow_mul, h2h, ← hcard]
    exact FiniteField.pow_card_sub_one_eq_one y hy
  · intro h1
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := κˣ)
    have hcard_u : Fintype.card κˣ = p - 1 := by rw [Fintype.card_units, hcard]
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
    obtain ⟨z, hz⟩ := hg (Units.mk0 a ha)
    have hp1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by have := hp.two_le; omega
    let m : ℕ := (z % ((p - 1 : ℕ) : ℤ)).toNat
    have hm_cast : (m : ℤ) = z % ((p - 1 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z hp1_pos.ne')
    have hgp1 : g ^ (p - 1) = 1 := hord_g ▸ pow_orderOf_eq_one g
    have hm : g ^ m = Units.mk0 a ha := by
      have hz_split : z = ((p - 1 : ℕ) : ℤ) * (z / ((p - 1 : ℕ) : ℤ)) + (m : ℤ) := by
        rw [hm_cast]; exact (Int.mul_ediv_add_emod z _).symm
      dsimp only at hz
      rw [← hz, hz_split, zpow_add, zpow_mul, zpow_natCast, hgp1, one_zpow, one_mul, zpow_natCast]
    have hgm : (g ^ (m * ((p - 1) / 2)) : κˣ) = 1 := by
      apply Units.ext
      rw [pow_mul, Units.val_pow_eq_pow_val, hm]
      simpa using h1
    have hdvd0 : orderOf g ∣ m * ((p - 1) / 2) := orderOf_dvd_of_pow_eq_one hgm
    rw [hord_g] at hdvd0
    have hdvd : 2 * ((p - 1) / 2) ∣ m * ((p - 1) / 2) := h2h.symm ▸ hdvd0
    have hh_pos : 0 < (p - 1) / 2 := by have := hp.two_le; omega
    have h2dvd : 2 ∣ m := (Nat.mul_dvd_mul_iff_right hh_pos).mp hdvd
    obtain ⟨t, ht⟩ := h2dvd
    refine ⟨((g ^ t : κˣ) : κ), ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← ht, hm]
    rfl

private lemma mul_derivative_pow {κ : Type*} [CommRing κ] (g : κ[X]) (r : ℕ) :
    g * derivative (g ^ r) = C (r : κ) * derivative g * g ^ r := by
  cases r with
  | zero => simp
  | succ m =>
    rw [derivative_pow_succ, pow_succ]
    push_cast
    ring

private noncomputable def stepU {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (u : κ[X]) : κ[X] :=
  C 2 * f * derivative u - C ((2 * r : ℕ) : κ) * derivative f * u

private noncomputable def stepV {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (v : κ[X]) : κ[X] :=
  C 2 * f * derivative v - C ((2 * r + 1 : ℕ) : κ) * derivative f * v

private noncomputable def iterU {κ : Type*} [CommRing κ] (f : κ[X]) : ℕ → κ[X] → κ[X]
  | 0, u => u
  | r + 1, u => stepU f r (iterU f r u)

private noncomputable def iterV {κ : Type*} [CommRing κ] (f : κ[X]) : ℕ → κ[X] → κ[X]
  | 0, v => v
  | r + 1, v => stepV f r (iterV f r v)

private lemma iterU_add {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (u₁ u₂ : κ[X]) :
    iterU f r (u₁ + u₂) = iterU f r u₁ + iterU f r u₂ := by
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterU, ih, stepU, map_add]
    ring

private lemma iterV_add {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (v₁ v₂ : κ[X]) :
    iterV f r (v₁ + v₂) = iterV f r v₁ + iterV f r v₂ := by
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterV, ih, stepV, map_add]
    ring

private lemma iterU_smul {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (c : κ) (u : κ[X]) :
    iterU f r (c • u) = c • iterU f r u := by
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterU, ih, stepU, derivative_smul, smul_sub, mul_smul_comm]

private lemma iterV_smul {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) (c : κ) (v : κ[X]) :
    iterV f r (c • v) = c • iterV f r v := by
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterV, ih, stepV, derivative_smul, smul_sub, mul_smul_comm]

private lemma iterU_zero {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) :
    iterU f r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ m ih => simp [iterU, ih, stepU]

private lemma iterV_zero {κ : Type*} [CommRing κ] (f : κ[X]) (r : ℕ) :
    iterV f r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ m ih => simp [iterV, ih, stepV]

private lemma iterU_sum {κ : Type*} [CommRing κ] {ι : Type*} (f : κ[X]) (r : ℕ)
    (s : Finset ι) (u : ι → κ[X]) :
    iterU f r (∑ i ∈ s, u i) = ∑ i ∈ s, iterU f r (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterU_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, iterU_add, ih, Finset.sum_insert ha]

private lemma iterV_sum {κ : Type*} [CommRing κ] {ι : Type*} (f : κ[X]) (r : ℕ)
    (s : Finset ι) (v : ι → κ[X]) :
    iterV f r (∑ i ∈ s, v i) = ∑ i ∈ s, iterV f r (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterV_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, iterV_add, ih, Finset.sum_insert ha]

private lemma iterU_mul_X_pow_char {κ : Type*} [CommRing κ] {p : ℕ} [CharP κ p]
    (f : κ[X]) (r k : ℕ) (u : κ[X]) :
    iterU f r (u * X ^ (k * p)) = iterU f r u * X ^ (k * p) := by
  have hd : derivative (X ^ (k * p) : κ[X]) = 0 := by
    rw [derivative_X_pow, Nat.cast_mul, CharP.cast_eq_zero κ p, mul_zero, C_0, zero_mul]
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterU, ih, stepU, derivative_mul, hd, mul_zero, add_zero]
    ring

private lemma iterV_mul_X_pow_char {κ : Type*} [CommRing κ] {p : ℕ} [CharP κ p]
    (f : κ[X]) (r k : ℕ) (v : κ[X]) :
    iterV f r (v * X ^ (k * p)) = iterV f r v * X ^ (k * p) := by
  have hd : derivative (X ^ (k * p) : κ[X]) = 0 := by
    rw [derivative_X_pow, Nat.cast_mul, CharP.cast_eq_zero κ p, mul_zero, C_0, zero_mul]
  induction r with
  | zero => rfl
  | succ m ih =>
    simp only [iterV, ih, stepV, derivative_mul, hd, mul_zero, add_zero]
    ring

private lemma natDegree_stepU_le {κ : Type*} [CommRing κ] {f u : κ[X]} {d : ℕ}
    (hf : f.natDegree ≤ 3) (hu : u.natDegree ≤ d) (r : ℕ) :
    (stepU f r u).natDegree ≤ d + 2 := by
  unfold stepU
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · by_cases hdu : derivative u = 0
    · simp [hdu]
    · have h1 : (C 2 * f * derivative u).natDegree ≤ (C 2 * f).natDegree + (derivative u).natDegree :=
        natDegree_mul_le
      have h2 : (C 2 * f).natDegree ≤ 3 := (natDegree_C_mul_le 2 f).trans hf
      have h3 : (derivative u).natDegree ≤ u.natDegree - 1 := natDegree_derivative_le u
      have hu_pos : 1 ≤ u.natDegree := by
        by_contra h0
        have hu0 : u.natDegree = 0 := by omega
        have : derivative u = 0 := by
          rw [eq_C_of_natDegree_eq_zero hu0, derivative_C]
        exact hdu this
      omega
  · have h1 : (C ((2 * r : ℕ) : κ) * derivative f * u).natDegree ≤
        (C ((2 * r : ℕ) : κ) * derivative f).natDegree + u.natDegree := natDegree_mul_le
    have h2 : (C ((2 * r : ℕ) : κ) * derivative f).natDegree ≤ (derivative f).natDegree :=
      natDegree_C_mul_le _ _
    have h3 : (derivative f).natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
    omega

private lemma natDegree_stepV_le {κ : Type*} [CommRing κ] {f v : κ[X]} {d : ℕ}
    (hf : f.natDegree ≤ 3) (hv : v.natDegree ≤ d) (r : ℕ) :
    (stepV f r v).natDegree ≤ d + 2 := by
  unfold stepV
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · by_cases hdv : derivative v = 0
    · simp [hdv]
    · have h1 : (C 2 * f * derivative v).natDegree ≤ (C 2 * f).natDegree + (derivative v).natDegree :=
        natDegree_mul_le
      have h2 : (C 2 * f).natDegree ≤ 3 := (natDegree_C_mul_le 2 f).trans hf
      have h3 : (derivative v).natDegree ≤ v.natDegree - 1 := natDegree_derivative_le v
      have hv_pos : 1 ≤ v.natDegree := by
        by_contra h0
        have hv0 : v.natDegree = 0 := by omega
        have : derivative v = 0 := by
          rw [eq_C_of_natDegree_eq_zero hv0, derivative_C]
        exact hdv this
      omega
  · have h1 : (C ((2 * r + 1 : ℕ) : κ) * derivative f * v).natDegree ≤
        (C ((2 * r + 1 : ℕ) : κ) * derivative f).natDegree + v.natDegree := natDegree_mul_le
    have h2 : (C ((2 * r + 1 : ℕ) : κ) * derivative f).natDegree ≤ (derivative f).natDegree :=
      natDegree_C_mul_le _ _
    have h3 : (derivative f).natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
    omega

private lemma natDegree_iterU_le {κ : Type*} [CommRing κ] {f u : κ[X]} {d : ℕ}
    (hf : f.natDegree ≤ 3) (hu : u.natDegree ≤ d) (r : ℕ) :
    (iterU f r u).natDegree ≤ d + 2 * r := by
  induction r with
  | zero => simpa [iterU] using hu
  | succ m ih =>
    have h := natDegree_stepU_le hf ih m
    change (stepU f m (iterU f m u)).natDegree ≤ d + 2 * (m + 1)
    omega

private lemma natDegree_iterV_le {κ : Type*} [CommRing κ] {f v : κ[X]} {d : ℕ}
    (hf : f.natDegree ≤ 3) (hv : v.natDegree ≤ d) (r : ℕ) :
    (iterV f r v).natDegree ≤ d + 2 * r := by
  induction r with
  | zero => simpa [iterV] using hv
  | succ m ih =>
    have h := natDegree_stepV_le hf ih m
    change (stepV f m (iterV f m v)).natDegree ≤ d + 2 * (m + 1)
    omega

private lemma stepanov_master_deriv {κ : Type*} [CommRing κ] {p : ℕ} [CharP κ p]
    (hp_odd : p % 2 = 1) (f A B : κ[X]) (r : ℕ) :
    (C 2 * f) ^ r * derivative^[r] (A + B * f ^ ((p - 1) / 2)) =
      iterU f r A + iterV f r B * f ^ ((p - 1) / 2) := by
  set h := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by omega
  have h2h_cast : ((2 * h : ℕ) : κ) = -1 := by
    have hp0 : (p : κ) = 0 := CharP.cast_eq_zero κ p
    have h1 : ((2 * h : ℕ) : κ) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, h2h, hp0]
    linear_combination h1
  have hfh : (C 2 * f) * derivative (f ^ h) = -(derivative f) * f ^ h := by
    calc (C 2 * f) * derivative (f ^ h)
        = C 2 * (f * derivative (f ^ h)) := by ring
      _ = C 2 * (C (h : κ) * derivative f * f ^ h) := by rw [mul_derivative_pow]
      _ = C ((2 * h : ℕ) : κ) * derivative f * f ^ h := by
            rw [Nat.cast_mul, map_mul, Nat.cast_ofNat]; ring
      _ = -(derivative f) * f ^ h := by rw [h2h_cast, map_neg, map_one]; ring
  induction r with
  | zero => simp [iterU, iterV]
  | succ m ih =>
    have hd_both := congrArg derivative ih
    rw [derivative_mul, derivative_add, derivative_mul] at hd_both
    have hmul := congrArg (fun z => (C 2 * f) * z) hd_both
    have hderiv_C2f : derivative (C 2 * f) = C 2 * derivative f := by
      rw [derivative_mul, derivative_C, zero_mul, zero_add]
    have hlhs : (C 2 * f) * (derivative ((C 2 * f) ^ m) * derivative^[m] (A + B * f ^ h) +
          (C 2 * f) ^ m * derivative (derivative^[m] (A + B * f ^ h))) =
        C ((2 * m : ℕ) : κ) * derivative f * (iterU f m A + iterV f m B * f ^ h) +
          (C 2 * f) ^ (m + 1) * derivative^[m + 1] (A + B * f ^ h) := by
      rw [mul_add, ← mul_assoc, mul_derivative_pow (C 2 * f) m, hderiv_C2f]
      have h1 : C (m : κ) * (C 2 * derivative f) * (C 2 * f) ^ m *
            derivative^[m] (A + B * f ^ h) =
          C ((2 * m : ℕ) : κ) * derivative f * ((C 2 * f) ^ m * derivative^[m] (A + B * f ^ h)) := by
        rw [Nat.cast_mul, map_mul, Nat.cast_ofNat]; ring
      rw [h1, ih, ← mul_assoc, ← pow_succ', Function.iterate_succ_apply']
    have hrhs : (C 2 * f) * (derivative (iterU f m A) +
          (derivative (iterV f m B) * f ^ h + iterV f m B * derivative (f ^ h))) =
        C 2 * f * derivative (iterU f m A) +
          (C 2 * f * derivative (iterV f m B) - derivative f * iterV f m B) * f ^ h := by
      have hpart : (C 2 * f) * (iterV f m B * derivative (f ^ h)) =
          iterV f m B * ((C 2 * f) * derivative (f ^ h)) := by ring
      rw [mul_add, mul_add, hpart, hfh]
      ring
    rw [hlhs, hrhs] at hmul
    have hcast_succ : C ((2 * m + 1 : ℕ) : κ) = C ((2 * m : ℕ) : κ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
    simp only [iterU, iterV, stepU, stepV, hcast_succ]
    linear_combination hmul

private lemma iterate_derivative_mul_X_sub_C {κ : Type*} [CommRing κ] (x : κ) (P : κ[X]) :
    ∀ r : ℕ, derivative^[r + 1] ((X - C x) * P) =
      (X - C x) * derivative^[r + 1] P + C ((r + 1 : ℕ) : κ) * derivative^[r] P := by
  intro r
  induction r with
  | zero =>
    simp [derivative_mul]
    ring
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_add, derivative_mul, derivative_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, derivative_C, zero_mul,
      zero_add]
    have h1 : derivative (derivative^[m + 1] P) = derivative^[m + 2] P :=
      (Function.iterate_succ_apply' derivative (m + 1) P).symm
    have h2 : derivative (derivative^[m] P) = derivative^[m + 1] P :=
      (Function.iterate_succ_apply' derivative m P).symm
    rw [h1, h2]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private lemma roots_count_ge_of_iterate_derivative {κ : Type*} [Field κ] [DecidableEq κ]
    {p : ℕ} [CharP κ p] (x : κ) :
    ∀ m : ℕ, m ≤ p → ∀ P : κ[X], P ≠ 0 →
      (∀ r < m, (derivative^[r] P).eval x = 0) → m ≤ P.roots.count x := by
  intro m
  induction m with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ n ih =>
    intro hnp P hP hderiv
    have hP0 : P.eval x = 0 := hderiv 0 (Nat.zero_lt_succ n)
    have hdvd : (X - C x) ∣ P := Polynomial.dvd_iff_isRoot.mpr hP0
    obtain ⟨Q, rfl⟩ := hdvd
    have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
    have hQderiv : ∀ r < n, (derivative^[r] Q).eval x = 0 := by
      intro r hr
      have h1 := hderiv (r + 1) (Nat.succ_lt_succ hr)
      rw [iterate_derivative_mul_X_sub_C] at h1
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_add] at h1
      have hr_ne : ((r + 1 : ℕ) : κ) ≠ 0 := by
        intro hz
        have hd : p ∣ r + 1 := (CharP.cast_eq_zero_iff κ p (r + 1)).mp hz
        have hle := Nat.le_of_dvd (Nat.succ_pos r) hd
        omega
      exact (mul_eq_zero.mp h1).resolve_left hr_ne
    have hih := ih (by omega) Q hQ hQderiv
    rw [Polynomial.roots_mul hP, Multiset.count_add, Polynomial.roots_X_sub_C,
      Multiset.count_singleton_self]
    omega

private lemma sum_multiset_count_le_card {α : Type*} [DecidableEq α]
    (s : Multiset α) (S : Finset α) :
    ∑ x ∈ S, s.count x ≤ s.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : ∑ x ∈ insert a t, s.count x = (s.filter (· ∈ insert a t)).card := by
      clear ih
      induction s using Multiset.induction_on with
      | empty => simp
      | cons b m ihm =>
        rw [Multiset.filter_cons]
        by_cases hb : b ∈ insert a t
        · rw [if_pos hb, Multiset.card_add, Multiset.card_singleton, ← ihm]
          simp_rw [Multiset.count_cons]
          rw [Finset.sum_add_distrib]
          have hsum_ite : ∑ x ∈ insert a t, (if x = b then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro x _ hxb; simp [hxb]
            · intro h; exact (h hb).elim
          rw [hsum_ite]
          omega
        · rw [if_neg hb, zero_add, ← ihm]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxb : x ≠ b := fun h => hb (h ▸ hx)
          simp [hxb]
    rw [h1]
    exact Multiset.card_le_card (Multiset.filter_le _ _)

private lemma polyBlock_coeff {κ : Type*} [CommRing κ] {K L p : ℕ} (hLp : L < p)
    (c : Fin K → Fin L → κ) :
    let P : κ[X] := ∑ k : Fin K, (∑ j : Fin L, C (c k j) * X ^ j.1) * X ^ (k.1 * p)
    (∀ (k : Fin K) (j : Fin L), P.coeff (k.1 * p + j.1) = c k j) ∧
    (∀ n : ℕ, P.coeff n ≠ 0 → n % p < L) ∧
    (P.natDegree ≤ (K - 1) * p + (L - 1)) := by
  intro P
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by omega)
  have hP_eq : P = ∑ k : Fin K, ∑ j : Fin L, C (c k j) * X ^ (k.1 * p + j.1) := by
    dsimp [P]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, add_comm]
  have hcoeff_n : ∀ n : ℕ, P.coeff n =
      ∑ k : Fin K, ∑ j : Fin L, if n = k.1 * p + j.1 then c k j else 0 := by
    intro n
    rw [hP_eq, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
  refine ⟨?_, ?_, ?_⟩
  · intro k j
    rw [hcoeff_n, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hjj'
        have hne : k.1 * p + j.1 ≠ k.1 * p + j'.1 := by
          intro h; exact hjj' (Fin.ext (by omega))
        rw [if_neg hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · intro k' _ hkk'
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hne : k.1 * p + j.1 ≠ k'.1 * p + j'.1 := by
        intro h
        have hkj : j.1 < p := lt_trans j.2 hLp
        have hkj' : j'.1 < p := lt_trans j'.2 hLp
        have h1 : (k.1 * p + j.1) / p = k.1 := by
          rw [mul_comm k.1 p, Nat.mul_add_div hp0, Nat.div_eq_of_lt hkj, add_zero]
        have h2 : (k'.1 * p + j'.1) / p = k'.1 := by
          rw [mul_comm k'.1 p, Nat.mul_add_div hp0, Nat.div_eq_of_lt hkj', add_zero]
        have hdiv : k.1 = k'.1 := by rw [← h1, ← h2, h]
        exact hkk' (Fin.ext hdiv.symm)
      rw [if_neg hne]
    · intro h; exact (h (Finset.mem_univ k)).elim
  · intro n hn
    rw [hcoeff_n] at hn
    by_contra hge
    apply hn
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
    have hne : n ≠ k.1 * p + j.1 := by
      intro heq
      have hmod : n % p = j.1 := by
        rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have := j.2
      omega
    simp [hne]
  · rw [hP_eq]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have hk : k.1 ≤ K - 1 := by have := k.2; omega
    have hj : j.1 ≤ L - 1 := by have := j.2; omega
    have hmul : k.1 * p ≤ (K - 1) * p := Nat.mul_le_mul_right p hk
    omega

private lemma stepanov_cubic_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    {p : ℕ} (hp : p.Prime) (hp900 : 900 ≤ p) (hcard : Fintype.card κ = p)
    {f : κ[X]} (hf_deg : f.natDegree = 3) {ε : κ} (hε : ε = 1 ∨ ε = -1) :
    let K := Nat.sqrt p
    let M := 2 * K - 26
    2 * M * (Finset.univ.filter (fun x : κ => (f.eval x) ^ ((p - 1) / 2) = ε)).card ≤
      M * p + 28 * p := by
  classical
  have : CharP κ p := charP_of_card_prime hp hcard
  have hp_odd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have h2_ne : (2 : κ) ≠ 0 := by
    intro h2
    have hd := (CharP.cast_eq_zero_iff κ p 2).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hε_ne : ε ≠ 0 := by
    rcases hε with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  intro K M
  let L := p / 4
  have hK30 : 30 ≤ K := by
    change 30 ≤ Nat.sqrt p
    exact Nat.le_sqrt.mpr (by omega)
  have hK_sq : K * K ≤ p := Nat.sqrt_le p
  have hL_lo : p - 3 ≤ 4 * L := by dsimp [L]; omega
  have hL_hi : 4 * L ≤ p := by dsimp [L]; omega
  have hL_pos : 1 ≤ L := by dsimp [L]; omega
  have hK_pos : 1 ≤ K := by omega
  have hM_pos : 1 ≤ M := by omega
  have hM_lt_p : M < p := by
    have : 2 * K ≤ K * K := by nlinarith
    omega
  have hLp : L < p := by dsimp [L]; omega
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by omega
  -- Linear map from coefficient space Dom to equation space Cod
  let Dom := (Fin K → Fin L → κ) × (Fin K → Fin L → κ)
  let Cod := (Σ r : Fin M, Fin (L + K + 2 * r.1)) → κ
  let mkPoly (c : Fin K → Fin L → κ) (k : Fin K) : κ[X] :=
    ∑ j : Fin L, C (c k j) * X ^ j.1
  let Wpoly (r : ℕ) (v : Dom) : κ[X] :=
    ∑ k : Fin K, (iterU f r (mkPoly v.1 k) + C ε * iterV f r (mkPoly v.2 k)) * X ^ k.1
  have hmk_add : ∀ c₁ c₂ k, mkPoly (c₁ + c₂) k = mkPoly c₁ k + mkPoly c₂ k := by
    intro c₁ c₂ k
    simp only [mkPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hmk_smul : ∀ (a : κ) c k, mkPoly (a • c) k = a • mkPoly c k := by
    intro a c k
    simp only [mkPoly, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, Polynomial.smul_eq_C_mul,
      map_mul, mul_assoc]
  have hW_add : ∀ r v₁ v₂, Wpoly r (v₁ + v₂) = Wpoly r v₁ + Wpoly r v₂ := by
    intro r v₁ v₂
    dsimp [Wpoly]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (iterU f r (mkPoly (v₁.1 + v₂.1) k) + C ε * iterV f r (mkPoly (v₁.2 + v₂.2) k)) * X ^ k.1 = _
    rw [hmk_add, hmk_add, iterU_add, iterV_add]
    ring
  have hW_smul : ∀ r (a : κ) v, Wpoly r (a • v) = a • Wpoly r v := by
    intro r a v
    dsimp [Wpoly]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (iterU f r (mkPoly (a • v.1) k) + C ε * iterV f r (mkPoly (a • v.2) k)) * X ^ k.1 = _
    rw [hmk_smul, hmk_smul, iterU_smul, iterV_smul, Polynomial.smul_eq_C_mul,
      Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    ring
  let T : Dom →ₗ[κ] Cod :=
    { toFun := fun v ⟨r, i⟩ => (Wpoly r.1 v).coeff i.1
      map_add' := fun v₁ v₂ => by
        funext ⟨r, i⟩
        change (Wpoly r.1 (v₁ + v₂)).coeff i.1 =
          (Wpoly r.1 v₁).coeff i.1 + (Wpoly r.1 v₂).coeff i.1
        rw [hW_add, Polynomial.coeff_add]
      map_smul' := fun a v => by
        funext ⟨r, i⟩
        change (Wpoly r.1 (a • v)).coeff i.1 = a * (Wpoly r.1 v).coeff i.1
        rw [hW_smul, Polynomial.coeff_smul, smul_eq_mul] }
  have hrank_lt : Module.finrank κ Cod < Module.finrank κ Dom := by
    have hdom : Module.finrank κ Dom = 2 * K * L := by
      dsimp [Dom]
      rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
      simp [Fintype.card_fin]
      ring
    have hcod : Module.finrank κ Cod = ∑ r : Fin M, (L + K + 2 * r.1) := by
      dsimp [Cod]
      rw [Module.finrank_pi, Fintype.card_sigma]
      simp [Fintype.card_fin]
    have hsum_cod : ∑ r : Fin M, (L + K + 2 * r.1) = M * (L + K) + M * (M - 1) := by
      have hsplit : ∑ r : Fin M, (L + K + 2 * r.1) =
          (∑ _r : Fin M, (L + K)) + 2 * ∑ r : Fin M, r.1 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have htri : 2 * ∑ r : Fin M, r.1 = M * (M - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => i) M]
        have := Finset.sum_range_id_mul_two M
        omega
      rw [htri]
    rw [hdom, hcod, hsum_cod]
    have hMK : M * (K + M - 1) < 6 * p := by
      have h1 : M * (K + M - 1) = (2 * K - 26) * (3 * K - 27) := by
        have : K + M - 1 = 3 * K - 27 := by dsimp [M]; omega
        rw [this]
      rw [h1]
      have h2 : (2 * K - 26) * (3 * K - 27) < 6 * (K * K) := by
        zify [show 26 ≤ 2 * K by omega, show 27 ≤ 3 * K by omega]
        nlinarith
      nlinarith [hK_sq]
    have h26L : 6 * p < 26 * L := by omega
    have h2KM : 2 * K = M + 26 := by dsimp [M]; omega
    have h2KL : 2 * K * L = M * L + 26 * L := by rw [h2KM, add_mul]
    have hRHS : M * (L + K) + M * (M - 1) = M * L + M * (K + M - 1) := by
      zify [hM_pos, show 1 ≤ K + M by omega]
      ring
    omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank κ Dom ≤ Module.finrank κ Cod :=
      LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hW_deg : ∀ r : ℕ, (Wpoly r v).natDegree < L + K + 2 * r := by
    intro r
    have hterm_lt : ∀ k : Fin K,
        ((iterU f r (mkPoly v.1 k) + C ε * iterV f r (mkPoly v.2 k)) * X ^ k.1).natDegree <
          L + K + 2 * r := by
      intro k
      have hmk1 : (mkPoly v.1 k).natDegree ≤ L - 1 := by
        dsimp [mkPoly]
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
        have := j.2; omega
      have hmk2 : (mkPoly v.2 k).natDegree ≤ L - 1 := by
        dsimp [mkPoly]
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
        have := j.2; omega
      have hu_deg : (iterU f r (mkPoly v.1 k)).natDegree ≤ L - 1 + 2 * r :=
        natDegree_iterU_le hf_deg.le hmk1 r
      have hv_deg : (C ε * iterV f r (mkPoly v.2 k)).natDegree ≤ L - 1 + 2 * r :=
        (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_iterV_le hf_deg.le hmk2 r)
      have hsum_deg : (iterU f r (mkPoly v.1 k) + C ε * iterV f r (mkPoly v.2 k)).natDegree ≤
          L - 1 + 2 * r := (Polynomial.natDegree_add_le _ _).trans (max_le hu_deg hv_deg)
      have hmul_deg := Polynomial.natDegree_mul_le (p := iterU f r (mkPoly v.1 k) + C ε * iterV f r (mkPoly v.2 k))
        (q := X ^ k.1)
      rw [Polynomial.natDegree_X_pow] at hmul_deg
      have := k.2
      omega
    have haux : ∀ s : Finset (Fin K),
        (∑ k ∈ s, (iterU f r (mkPoly v.1 k) + C ε * iterV f r (mkPoly v.2 k)) * X ^ k.1).natDegree <
          L + K + 2 * r := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp; omega
      | insert a t hat ih =>
        rw [Finset.sum_insert hat]
        exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt (hterm_lt a) ih)
    exact haux Finset.univ
  have hW_zero : ∀ r : Fin M, Wpoly r.1 v = 0 := by
    intro r
    ext i
    rw [Polynomial.coeff_zero]
    by_cases hi : i < L + K + 2 * r.1
    · have h0 := congrFun (LinearMap.mem_ker.mp hv_ker) ⟨r, ⟨i, hi⟩⟩
      exact h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hW_deg r.1) (not_lt.mp hi))
  -- Build A, B, Q
  let A : κ[X] := ∑ k : Fin K, mkPoly v.1 k * X ^ (k.1 * p)
  let B : κ[X] := ∑ k : Fin K, mkPoly v.2 k * X ^ (k.1 * p)
  let Q : κ[X] := A + B * f ^ h
  have hA_spec := polyBlock_coeff hLp v.1
  have hB_spec := polyBlock_coeff hLp v.2
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv_ne
    apply Prod.ext <;> funext k j
    · have hc : A.coeff (k.1 * p + j.1) = v.1 k j := hA_spec.1 k j
      rw [hboth.1, Polynomial.coeff_zero] at hc
      exact hc.symm
    · have hc : B.coeff (k.1 * p + j.1) = v.2 k j := hB_spec.1 k j
      rw [hboth.2, Polynomial.coeff_zero] at hc
      exact hc.symm
  have hf_ne : f ≠ 0 := by intro h0; rw [h0] at hf_deg; simp at hf_deg
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hA_eq : A = -(B * f ^ h) := eq_neg_of_add_eq_zero_left hQ0
    have hB_ne : B ≠ 0 := by
      intro hB0
      rw [hB0, zero_mul, neg_zero] at hA_eq
      rcases hAB_ne with h | h <;> exact h (by assumption)
    have hfh_ne : f ^ h ≠ 0 := pow_ne_zero h hf_ne
    have hA_ne : A ≠ 0 := by
      rw [hA_eq, neg_ne_zero]
      exact mul_ne_zero hB_ne hfh_ne
    have hdeg_eq : A.natDegree = B.natDegree + 3 * h := by
      rw [hA_eq, Polynomial.natDegree_neg, Polynomial.natDegree_mul hB_ne hfh_ne,
        Polynomial.natDegree_pow, hf_deg]
      ring
    have hA_mod : A.natDegree % p < L :=
      hA_spec.2.1 A.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hA_ne)
    have hB_mod : B.natDegree % p < L :=
      hB_spec.2.1 B.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hB_ne)
    have hA_div := Nat.div_add_mod A.natDegree p
    have hB_div := Nat.div_add_mod B.natDegree p
    set qA := A.natDegree / p
    set rA := A.natDegree % p
    set qB := B.natDegree / p
    set rB := B.natDegree % p
    have h3h : 3 * h = p + (p - 3) / 2 := by omega
    have heq : qA * p + rA = (qB + 1) * p + rB + (p - 3) / 2 := by
      have : p * qA + rA = p * qB + rB + (p + (p - 3) / 2) := by omega
      linarith
    have hqb2 : (qB + 2) * p = (qB + 1) * p + p := by ring
    by_cases hq : qA ≤ qB + 1
    · have h1 : qA * p ≤ (qB + 1) * p := Nat.mul_le_mul_right p hq
      omega
    · have h1 : (qB + 2) * p ≤ qA * p := Nat.mul_le_mul_right p (by omega)
      omega
  have hQ_deg : Q.natDegree ≤ K * p + p := by
    have hA_deg : A.natDegree ≤ (K - 1) * p + (L - 1) := hA_spec.2.2
    have hB_deg : B.natDegree ≤ (K - 1) * p + (L - 1) := hB_spec.2.2
    have hfh_deg : (f ^ h).natDegree ≤ 3 * h := by
      rw [Polynomial.natDegree_pow, hf_deg]; ring_nf; rfl
    have hBf_deg : (B * f ^ h).natDegree ≤ (K - 1) * p + (L - 1) + 3 * h :=
      (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hB_deg hfh_deg)
    refine (Polynomial.natDegree_add_le A (B * f ^ h)).trans (max_le ?_ ?_)
    · have : (K - 1) * p ≤ K * p := Nat.mul_le_mul_right p (by omega)
      omega
    · have h1 : (K - 1) * p + p = K * p := by
        zify [hK_pos]; ring
      have h2 : L - 1 + 3 * h ≤ 2 * p := by omega
      omega
  -- Every x ∈ S_ε is a root of Q of multiplicity ≥ M
  let Sε := Finset.univ.filter (fun x : κ => (f.eval x) ^ h = ε)
  have hmult : ∀ x ∈ Sε, M ≤ Q.roots.count x := by
    intro x hx
    have hfx_pow : (f.eval x) ^ h = ε := (Finset.mem_filter.mp hx).2
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : h ≠ 0)] at hfx_pow
      exact hε_ne hfx_pow.symm
    have hxp : x ^ p = x := by
      rw [← hcard]
      exact FiniteField.pow_card x
    refine roots_count_ge_of_iterate_derivative x M hM_lt_p.le Q hQ_ne fun r hr => ?_
    have hmaster := stepanov_master_deriv hp_odd f A B r
    have hev := congrArg (Polynomial.eval x) hmaster
    have hU_eval : (iterU f r A).eval x = ∑ k : Fin K, (iterU f r (mkPoly v.1 k)).eval x * x ^ k.1 := by
      dsimp [A]
      rw [iterU_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iterU_mul_X_pow_char, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        mul_comm k.1 p, pow_mul, hxp]
    have hV_eval : (iterV f r B).eval x = ∑ k : Fin K, (iterV f r (mkPoly v.2 k)).eval x * x ^ k.1 := by
      dsimp [B]
      rw [iterV_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iterV_mul_X_pow_char, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        mul_comm k.1 p, pow_mul, hxp]
    have hW_eval : (iterU f r A + iterV f r B * f ^ h).eval x = (Wpoly r v).eval x := by
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, hU_eval, hV_eval, hfx_pow]
      dsimp [Wpoly]
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring
    rw [hW_eval, hW_zero ⟨r, hr⟩, Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C] at hev
    have h2f_ne : (2 * f.eval x) ^ r ≠ 0 := pow_ne_zero r (mul_ne_zero h2_ne hfx_ne)
    exact (mul_eq_zero.mp hev).resolve_left h2f_ne
  have hMcard : M * Sε.card ≤ Q.natDegree := by
    calc M * Sε.card = ∑ _x ∈ Sε, M := by simp [mul_comm]
      _ ≤ ∑ x ∈ Sε, Q.roots.count x := Finset.sum_le_sum hmult
      _ ≤ Q.roots.card := sum_multiset_count_le_card Q.roots Sε
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
  have hKM : 2 * K = M + 26 := by dsimp [M]; omega
  calc 2 * M * Sε.card = 2 * (M * Sε.card) := by ring
    _ ≤ 2 * (K * p + p) := Nat.mul_le_mul_left 2 (hMcard.trans hQ_deg)
    _ = (2 * K) * p + 2 * p := by ring
    _ = M * p + 28 * p := by rw [hKM]; ring

private lemma weak_hasse_bound {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    {p : ℕ} (hp : p.Prime) (hp900 : 900 ≤ p) (hcard : Fintype.card κ = p)
    (W : WeierstrassCurve κ) :
    |((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) : ℝ)| ≤ 35 * Real.sqrt (p : ℝ) := by
  classical
  have : CharP κ p := charP_of_card_prime hp hcard
  have h2_ne : (2 : κ) ≠ 0 := by
    intro h2
    have hd := (CharP.cast_eq_zero_iff κ p 2).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h4_ne : (4 : κ) ≠ 0 := by
    have : (4 : κ) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2_ne h2_ne
  -- Completed-square cubic f(X) = 4 X^3 + (a₁^2 + 4 a₂) X^2 + (2 a₁ a₃ + 4 a₄) X + (a₃^2 + 4 a₆)
  let f : κ[X] :=
    C 4 * X ^ 3 + C (W.a₁ ^ 2 + 4 * W.a₂) * X ^ 2 +
    C (2 * W.a₁ * W.a₃ + 4 * W.a₄) * X + C (W.a₃ ^ 2 + 4 * W.a₆)
  have hf_deg : f.natDegree = 3 := by
    have hle : f.natDegree ≤ 3 := by
      dsimp [f]
      refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      refine (natDegree_add_le _ _).trans (max_le ?_
        ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)))
      refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _)
        ((natDegree_C_mul_X_pow_le _ _).trans (by omega)))
    have hc3 : f.coeff 3 = 4 := by
      dsimp [f]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (hc3 ▸ h4_ne)
  have hf_ne : f ≠ 0 := by intro h0; rw [h0] at hf_deg; simp at hf_deg
  have hcomp_sq : ∀ x y : κ, W.toAffine.Equation x y ↔
      (2 * y + W.a₁ * x + W.a₃) ^ 2 = f.eval x := by
    intro x y
    rw [W.toAffine.equation_iff]
    have hfev : f.eval x = 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) + (W.a₁ * x + W.a₃) ^ 2 := by
      dsimp [f]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      ring
    have hid : (2 * y + W.a₁ * x + W.a₃) ^ 2 - f.eval x =
        4 * ((y ^ 2 + W.a₁ * x * y + W.a₃ * y) - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
      rw [hfev]; ring
    rw [← sub_eq_zero, ← sub_eq_zero (a := (2 * y + W.a₁ * x + W.a₃) ^ 2), hid]
    exact (mul_eq_zero_iff_left h4_ne).symm
  let h := (p - 1) / 2
  let S0 : Finset κ := Finset.univ.filter (fun x : κ => f.eval x = 0)
  let Spos : Finset κ := Finset.univ.filter (fun x : κ => (f.eval x) ^ h = 1)
  let Sneg : Finset κ := Finset.univ.filter (fun x : κ => (f.eval x) ^ h = -1)
  have hS0_le : S0.card ≤ 3 := by
    have hsub : ∀ x ∈ S0, x ∈ f.roots := fun x hx =>
      (Polynomial.mem_roots hf_ne).mpr (Finset.mem_filter.mp hx).2
    calc S0.card = S0.val.card := rfl
      _ ≤ f.roots.card := Multiset.card_le_card
          ((Multiset.le_iff_subset S0.nodup).mpr fun x hx => hsub x hx)
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = 3 := hf_deg
  have hpart_disj01 : Disjoint S0 Spos := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have h0' := (Finset.mem_filter.mp h0).2
    have h1' := (Finset.mem_filter.mp h1).2
    rw [h0', zero_pow (by omega : h ≠ 0)] at h1'
    exact zero_ne_one h1'
  have hpart_disj02 : Disjoint S0 Sneg := by
    rw [Finset.disjoint_left]
    intro x h0 h2
    have h0' := (Finset.mem_filter.mp h0).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h0', zero_pow (by omega : h ≠ 0)] at h2'
    exact one_ne_zero (neg_eq_zero.mp h2'.symm)
  have hpart_disj12 : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h1'] at h2'
    exact h2_ne (by linear_combination h2')
  have hpart_union : S0 ∪ Spos ∪ Sneg = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S0, Spos, Sneg, Finset.mem_filter, true_and]
    by_cases hx : f.eval x = 0
    · exact Or.inl (Or.inl hx)
    · rcases (euler_criterion_field hp (by omega) hcard hx).1 with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  have hpart_sum : S0.card + Spos.card + Sneg.card = p := by
    have h1 : (S0 ∪ Spos ∪ Sneg).card = S0.card + Spos.card + Sneg.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hpart_disj02, hpart_disj12⟩),
        Finset.card_union_of_disjoint hpart_disj01]
    rw [← h1, hpart_union, Finset.card_univ, hcard]
  -- Count EqSet = {(x, y) | W.Equation x y}
  let EqSet := Finset.univ.filter (fun xy : κ × κ => W.toAffine.Equation xy.1 xy.2)
  let NsSet := Finset.univ.filter (fun xy : κ × κ => W.toAffine.Nonsingular xy.1 xy.2)
  have hEq_card : EqSet.card = S0.card + 2 * Spos.card := by
    have hfiber : ∀ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card =
        if x ∈ S0 then 1 else if x ∈ Spos then 2 else 0 := by
      intro x
      have hbij : (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card =
          (Finset.univ.filter (fun u : κ => u ^ 2 = f.eval x)).card := by
        refine Finset.card_bij (fun y _ => 2 * y + W.a₁ * x + W.a₃) ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hcomp_sq x y).mp (Finset.mem_filter.mp hy).2⟩
        · intro y₁ _ y₂ _ heq
          have hsub : 2 * (y₁ - y₂) = 0 := by linear_combination heq
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2_ne)
        · intro u hu
          refine ⟨(u - W.a₁ * x - W.a₃) / 2, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp_sq x _).mpr ?_⟩
            have hlin : 2 * ((u - W.a₁ * x - W.a₃) / 2) + W.a₁ * x + W.a₃ = u := by
              rw [mul_div_cancel₀ _ h2_ne]; ring
            rw [hlin]
            exact (Finset.mem_filter.mp hu).2
          · rw [mul_div_cancel₀ _ h2_ne]; ring
      rw [hbij]
      by_cases hx0 : x ∈ S0
      · rw [if_pos hx0]
        have hfx0 : f.eval x = 0 := (Finset.mem_filter.mp hx0).2
        have hset : Finset.univ.filter (fun u : κ => u ^ 2 = f.eval x) = {0} := by
          ext u; simp [hfx0]
        rw [hset, Finset.card_singleton]
      · rw [if_neg hx0]
        have hfx_ne : f.eval x ≠ 0 := by simpa [S0] using hx0
        by_cases hx1 : x ∈ Spos
        · rw [if_pos hx1]
          have hfx1 : (f.eval x) ^ h = 1 := (Finset.mem_filter.mp hx1).2
          obtain ⟨u₀, hu₀⟩ := (euler_criterion_field hp (by omega) hcard hfx_ne).2.mpr hfx1
          have hu₀_ne : u₀ ≠ 0 := by intro h; subst h; simp at hu₀; exact hfx_ne hu₀.symm
          have hne_neg : u₀ ≠ -u₀ := by
            intro h; exact h2_ne (by
              have : 2 * u₀ = 0 := by linear_combination h
              exact (mul_eq_zero.mp this).resolve_right hu₀_ne)
          have hset : Finset.univ.filter (fun u : κ => u ^ 2 = f.eval x) = {u₀, -u₀} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, ← hu₀, sq_eq_sq_iff_eq_or_eq_neg]
          rw [hset, Finset.card_pair hne_neg]
        · rw [if_neg hx1]
          have hno : ¬ ∃ u : κ, u ^ 2 = f.eval x := by
            intro hex
            have h1 := (euler_criterion_field hp (by omega) hcard hfx_ne).2.mp hex
            exact hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          have hset : Finset.univ.filter (fun u : κ => u ^ 2 = f.eval x) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hu; exact hno ⟨u, hu⟩
          rw [hset, Finset.card_empty]
    have hEq_sum : EqSet.card =
        ∑ x : κ, (Finset.univ.filter (fun y : κ => W.toAffine.Equation x y)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro xy hxy
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩⟩
      · intro a _ b _ h
        cases a; cases b; simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩
    rw [hEq_sum]
    simp_rw [hfiber]
    have hsum1 : ∑ x : κ, (if x ∈ S0 then 1 else if x ∈ Spos then 2 else 0) =
        ∑ x : κ, ((if x ∈ S0 then 1 else 0) + (if x ∈ Spos then 2 else 0)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : x ∈ S0
      · have h1 : x ∉ Spos := Finset.disjoint_left.mp hpart_disj01 h0
        simp [h0, h1]
      · simp [h0]
    rw [hsum1, Finset.sum_add_distrib]
    simp [Finset.sum_ite_mem, mul_comm]
  -- Bound singular points |EqSet \ NsSet| ≤ S0.card ≤ 3
  have hNs_sub : NsSet ⊆ EqSet := fun xy hxy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2.1⟩
  have hsing_le : (EqSet \ NsSet).card ≤ S0.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro xy hxy
      rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hxy) with ⟨heq, hns⟩
      have heq' : W.toAffine.Equation xy.1 xy.2 := (Finset.mem_filter.mp heq).2
      have hns' : ¬ W.toAffine.Nonsingular xy.1 xy.2 := by simpa [NsSet] using hns
      rw [W.toAffine.nonsingular_iff'] at hns'
      have hy0 : 2 * xy.2 + W.a₁ * xy.1 + W.a₃ = 0 := by
        by_contra hne
        exact hns' ⟨heq', Or.inr hne⟩
      have hfx0 : f.eval xy.1 = 0 := by
        have hsq := (hcomp_sq xy.1 xy.2).mp heq'
        rw [hy0, zero_pow (by decide : 2 ≠ 0)] at hsq
        exact hsq.symm
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx0⟩)
    · intro a ha b hb hfst
      rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp ha) with ⟨heqa, hnsa⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hb) with ⟨heqb, hnsb⟩
      have hya : 2 * a.2 + W.a₁ * a.1 + W.a₃ = 0 := by
        by_contra hne
        have hns' : ¬ W.toAffine.Nonsingular a.1 a.2 := by simpa [NsSet] using hnsa
        exact hns' ((W.toAffine.nonsingular_iff' a.1 a.2).mpr ⟨(Finset.mem_filter.mp heqa).2, Or.inr hne⟩)
      have hyb : 2 * b.2 + W.a₁ * b.1 + W.a₃ = 0 := by
        by_contra hne
        have hns' : ¬ W.toAffine.Nonsingular b.1 b.2 := by simpa [NsSet] using hnsb
        exact hns' ((W.toAffine.nonsingular_iff' b.1 b.2).mpr ⟨(Finset.mem_filter.mp heqb).2, Or.inr hne⟩)
      have h2y : 2 * (a.2 - b.2) = 0 := by
        have hab1 : a.1 = b.1 := hfst
        rw [hab1] at hya
        linear_combination hya - hyb
      exact Prod.ext hfst (sub_eq_zero.mp ((mul_eq_zero.mp h2y).resolve_left h2_ne))
  have hNs_Eq : NsSet.card + (EqSet \ NsSet).card = EqSet.card :=
    add_comm (EqSet \ NsSet).card NsSet.card ▸ Finset.card_sdiff_add_card_eq_card hNs_sub
  -- Apply Stepanov to Spos and Sneg
  let K := Nat.sqrt p
  let M := 2 * K - 26
  have hK30 : 30 ≤ K := Nat.le_sqrt.mpr (by omega)
  have hM_gt_sqrt : Real.sqrt (p : ℝ) < (M : ℝ) := by
    have hlt_nat : p < (K + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt p
      rw [sq]; exact this
    have hlt_R : (p : ℝ) < ((K + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt_nat
    have hsq_lt : Real.sqrt (p : ℝ) < ((K + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hlt_R
    have hKM_R : ((K + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (show K + 1 ≤ M by dsimp [M]; omega)
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) hM_gt_sqrt
  have hSpos_bd := stepanov_cubic_bound hp hp900 hcard hf_deg (Or.inl rfl)
  have hSneg_bd := stepanov_cubic_bound hp hp900 hcard hf_deg (Or.inr rfl)
  have h28 : ∀ n : ℕ, 2 * M * n ≤ M * p + 28 * p →
      2 * (n : ℝ) - (p : ℝ) ≤ 28 * Real.sqrt (p : ℝ) := by
    intro n hn
    have hnR : 2 * (M : ℝ) * (n : ℝ) ≤ (M : ℝ) * (p : ℝ) + 28 * (p : ℝ) := by
      exact_mod_cast hn
    have hmul : (M : ℝ) * (2 * (n : ℝ) - (p : ℝ)) ≤ 28 * (p : ℝ) := by linarith
    have hp_eq : (p : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
    have hle2 : 28 * (p : ℝ) ≤ (M : ℝ) * (28 * Real.sqrt (p : ℝ)) := by
      conv_lhs => rw [hp_eq]
      have : 0 ≤ 28 * Real.sqrt (p : ℝ) := by positivity
      nlinarith [hM_gt_sqrt]
    have : (M : ℝ) * (2 * (n : ℝ) - (p : ℝ)) ≤ (M : ℝ) * (28 * Real.sqrt (p : ℝ)) :=
      hmul.trans hle2
    exact le_of_mul_le_mul_left this hM_pos
  have hpos_R := h28 Spos.card hSpos_bd
  have hneg_R := h28 Sneg.card hSneg_bd
  have hsqrt_ge : (30 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg p)]
    exact_mod_cast (show 30 ^ 2 ≤ p by omega)
  rw [card_point_eq_one_add W]
  have hpart_R : (S0.card : ℝ) + (Spos.card : ℝ) + (Sneg.card : ℝ) = (p : ℝ) := by
    exact_mod_cast hpart_sum
  have hEq_R : (EqSet.card : ℝ) = (S0.card : ℝ) + 2 * (Spos.card : ℝ) := by
    exact_mod_cast hEq_card
  have hS0_R : (S0.card : ℝ) ≤ 3 := by exact_mod_cast hS0_le
  have hdiff_R : (EqSet.card : ℝ) - (NsSet.card : ℝ) ≤ 3 := by
    have : EqSet.card - NsSet.card ≤ 3 := by omega
    have hle : NsSet.card ≤ EqSet.card := by omega
    have hcast : ((EqSet.card - NsSet.card : ℕ) : ℝ) = (EqSet.card : ℝ) - (NsSet.card : ℝ) :=
      Nat.cast_sub hle
    have : ((EqSet.card - NsSet.card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast this
    linarith
  have hNs_le_Eq : (NsSet.card : ℝ) ≤ (EqSet.card : ℝ) := by exact_mod_cast (show NsSet.card ≤ EqSet.card by omega)
  push_cast
  rw [abs_le]
  constructor <;> linarith


open NumberField IsDedekindDomain
open scoped Topology

/- ### Part 3: Residue field cardinality and prime fibers in a number field -/

private lemma residueField_card_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hmem_max : ∀ a : v.adicCompletionIntegers K,
      a ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔ Valued.v a.1 < 1 := by
    intro a
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one, lt_iff_le_and_ne]
    exact (and_iff_right ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp a.2)).symm
  have hval_K : ∀ k : K, Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
    fun k => v.valuedAdicCompletion_eq_valuation' k
  have hker : RingHom.ker φ = v.asIdeal := by
    ext r
    rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, hmem_max]
    change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r)) < 1 ↔ r ∈ v.asIdeal
    rw [hval_K, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    have hnhds : {w : v.adicCompletion K | Valued.v (w - x.1) < 1} ∈ 𝓝 x.1 := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun w hw => ?_⟩
      change Valued.v (w - x.1) < 1
      simpa using hw
    have hcl : x.1 ∈ closure (Set.range (algebraMap K (v.adicCompletion K))) :=
      v.denseRange_algebraMap K x.1
    obtain ⟨_, hlt, y, rfl⟩ := mem_closure_iff_nhds.mp hcl _ hnhds
    have hy_le : v.valuation K y ≤ 1 := by
      rw [← hval_K y]
      have hadd : algebraMap K (v.adicCompletion K) y =
          (algebraMap K (v.adicCompletion K) y - x.1) + x.1 := by ring
      rw [hadd]
      exact (Valued.v.map_add _ _).trans
        (max_le hlt.le ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp x.2))
    obtain ⟨r, hr⟩ := v.exists_valuation_sub_lt_of_integer hy_le 1
    refine ⟨r, ?_⟩
    rw [← sub_eq_zero]
    change IsLocalRing.residue (v.adicCompletionIntegers K)
        (algebraMap (𝓞 K) (v.adicCompletionIntegers K) r) -
      IsLocalRing.residue (v.adicCompletionIntegers K) x = 0
    rw [← map_sub, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hsub : ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) r - x :
        v.adicCompletionIntegers K) : v.adicCompletion K) =
        algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r - y) +
          (algebraMap K (v.adicCompletion K) y - x.1) := by
      change algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r) - x.1 = _
      rw [map_sub]
      ring
    rw [hsub]
    have hr' : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r - y)) < 1 := by
      rw [hval_K]
      simpa using hr
    exact (Valued.v.map_add _ _).trans_lt (max_lt hr' hlt)
  let e : (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [← Nat.card_congr e.toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

private lemma card_fiber_over_prime_le {K : Type*} [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hmem : ∀ v ∈ S, (p : 𝓞 K) ∈ v.asIdeal)
    (hle_norm : ∀ v ∈ S, p ≤ Ideal.absNorm v.asIdeal) :
    S.card ≤ Module.finrank ℤ (𝓞 K) := by
  have hle : Ideal.span {(p : 𝓞 K)} ≤ ∏ v ∈ S, v.asIdeal := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · refine le_iInf₂ fun v hv => ?_
      rw [Ideal.span_singleton_le_iff_mem]
      exact hmem v hv
    · intro u _ w _ huw
      exact Ideal.isCoprime_of_isMaximal (fun h => huw (HeightOneSpectrum.ext h))
  have hdvd : (∏ v ∈ S, Ideal.absNorm v.asIdeal) ∣ p ^ Module.finrank ℤ (𝓞 K) := by
    rw [← map_prod Ideal.absNorm _ S, ← Ideal.absNorm_span_natCast p]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  have hpow_le : p ^ S.card ≤ ∏ v ∈ S, Ideal.absNorm v.asIdeal := by
    calc p ^ S.card = ∏ _v ∈ S, p := by simp
      _ ≤ ∏ v ∈ S, Ideal.absNorm v.asIdeal :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hle_norm
  have hle_pow : p ^ S.card ≤ p ^ Module.finrank ℤ (𝓞 K) :=
    hpow_le.trans (Nat.le_of_dvd (pow_pos hp.pos _) hdvd)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pow

private lemma localPowerSeries_coeff_bound_trivial {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    let q : ℕ := Ideal.absNorm v.asIdeal
    let g : PowerSeries ℤ :=
      (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
    |((PowerSeries.coeff k g : ℤ) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ k := by
  intro q g
  have hq_gt1 : 1 < q := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq1 : 1 ≤ q := hq_gt1.le
  have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  let R := v.adicCompletionIntegers K
  let Kv := v.adicCompletion K
  let κ := IsLocalRing.ResidueField R
  have hcard_nat : Nat.card κ = q := residueField_card_eq_absNorm v
  have hfin : Finite κ := Nat.finite_of_card_ne_zero (hcard_nat.symm ▸ (by omega))
  let : Fintype κ := Fintype.ofFinite κ
  have hcard_fin : Fintype.card κ = q := by rw [← Nat.card_eq_fintype_card, hcard_nat]
  have htriv_one : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ k := by
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ k := one_le_pow₀ hqR1
    nlinarith
  have hg_eq : g = PowerSeries.invOfUnit
      (((E.baseChange Kv).localPolynomial R : ℤ[X]) : PowerSeries ℤ) 1 := rfl
  rw [hg_eq]
  unfold WeierstrassCurve.localPolynomial
  split_ifs with hgood hsplit hmult
  · let W' := (E.baseChange Kv).minimal R
    let a : ℤ := (q : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have hq_eq : (Nat.card (IsLocalRing.ResidueField R) : ℤ) = (q : ℤ) := by
      exact_mod_cast hcard_nat
    have hpoly_eq : (1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        (Nat.card (W'.reduction R).toAffine.Point : ℤ)) * X +
        C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 : ℤ[X]) =
        1 - C a * X + C (q : ℤ) * X ^ 2 := by
      dsimp only [a]; rw [hq_eq]
    have ha_triv : |a| ≤ (q : ℤ) := by
      have ht := trivial_trace_bound (W'.reduction R)
      rw [hcard_fin] at ht
      exact ht
    have hrec := coeff_invOfUnit_quad_rec a (q : ℤ)
    rw [hpoly_eq]
    exact quad_seq_bound_trivial (u := fun n => PowerSeries.coeff n _)
      hq1 ha_triv hrec.1 hrec.2.1 hrec.2.2 k
  · have hc : ((PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 - X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ) = 1 := by
      have hcast : ((1 - X : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_sub_X]; simp
    rw [hc, abs_one]
    exact htriv_one
  · have hc : |((PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 + X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ)| = 1 := by
      have hcast : ((1 + X : ℤ[X]) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_add_X]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hc]
    exact htriv_one
  · have hcast : ((1 : ℤ[X]) : PowerSeries ℤ) = 1 := by simp
    rw [hcast]
    exact (coeff_invOfUnit_one k).trans htriv_one

/- ### Part 4: Submultiplicativity of Dirichlet convolution and convergence at `s = 3` -/

private lemma sum_abs_mul_div_rpow_le (N : ℕ) (σ : ℝ) (f g : ArithmeticFunction ℤ) :
    ∑ n ∈ Finset.Icc 1 N, |((f * g) n : ℝ)| / (n : ℝ) ^ σ ≤
      (∑ a ∈ Finset.Icc 1 N, |(f a : ℝ)| / (a : ℝ) ^ σ) *
      (∑ b ∈ Finset.Icc 1 N, |(g b : ℝ)| / (b : ℝ) ^ σ) := by
  let F : ℕ × ℕ → ℝ := fun d =>
    (|(f d.1 : ℝ)| / (d.1 : ℝ) ^ σ) * (|(g d.2 : ℝ)| / (d.2 : ℝ) ^ σ)
  have hF_nn : ∀ d, 0 ≤ F d := fun d => by dsimp [F]; positivity
  have h1 : ∑ n ∈ Finset.Icc 1 N, |((f * g) n : ℝ)| / (n : ℝ) ^ σ ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisorsAntidiagonal, F d := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hden_pos : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hn_pos σ
    have habs : |((f * g) n : ℝ)| ≤ ∑ d ∈ n.divisorsAntidiagonal, |(f d.1 : ℝ)| * |(g d.2 : ℝ)| := by
      rw [ArithmeticFunction.mul_apply, Int.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun d _ => by rw [Int.cast_mul, abs_mul]
    calc |((f * g) n : ℝ)| / (n : ℝ) ^ σ
        ≤ (∑ d ∈ n.divisorsAntidiagonal, |(f d.1 : ℝ)| * |(g d.2 : ℝ)|) / (n : ℝ) ^ σ :=
          div_le_div_of_nonneg_right habs hden_pos.le
      _ = ∑ d ∈ n.divisorsAntidiagonal, (|(f d.1 : ℝ)| * |(g d.2 : ℝ)|) / (n : ℝ) ^ σ :=
          Finset.sum_div _ _ _
      _ = ∑ d ∈ n.divisorsAntidiagonal, F d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hmul : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
          have hrpow : (n : ℝ) ^ σ = (d.1 : ℝ) ^ σ * (d.2 : ℝ) ^ σ := by
            rw [← hmul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg d.1) (Nat.cast_nonneg d.2)]
          rw [hrpow, mul_div_mul_comm]
  have hdisj : Set.PairwiseDisjoint ((Finset.Icc 1 N : Finset ℕ) : Set ℕ) Nat.divisorsAntidiagonal := by
    intro n₁ _ n₂ _ hne
    refine Finset.disjoint_left.mpr fun d hd₁ hd₂ => hne ?_
    rw [← (Nat.mem_divisorsAntidiagonal.mp hd₁).1, (Nat.mem_divisorsAntidiagonal.mp hd₂).1]
  have hsub : (Finset.Icc 1 N).biUnion Nat.divisorsAntidiagonal ⊆
      Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro d hd
    obtain ⟨n, hn, hd_mem⟩ := Finset.mem_biUnion.mp hd
    have hn_icc := Finset.mem_Icc.mp hn
    have ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hd_mem
    have hd1_pos : 0 < d.1 := Nat.pos_of_ne_zero fun h => hn0 (by rw [← hmul, h, zero_mul])
    have hd2_pos : 0 < d.2 := Nat.pos_of_ne_zero fun h => hn0 (by rw [← hmul, h, mul_zero])
    have hd1_le : d.1 ≤ N := (Nat.le_mul_of_pos_right d.1 hd2_pos).trans (hmul.le.trans hn_icc.2)
    have hd2_le : d.2 ≤ N := (Nat.le_mul_of_pos_left d.2 hd1_pos).trans (hmul.le.trans hn_icc.2)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1_pos, hd1_le⟩,
      Finset.mem_Icc.mpr ⟨hd2_pos, hd2_le⟩⟩
  calc ∑ n ∈ Finset.Icc 1 N, |((f * g) n : ℝ)| / (n : ℝ) ^ σ
      ≤ ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisorsAntidiagonal, F d := h1
    _ = ∑ d ∈ (Finset.Icc 1 N).biUnion Nat.divisorsAntidiagonal, F d :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ d ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, F d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hF_nn d)
    _ = (∑ a ∈ Finset.Icc 1 N, |(f a : ℝ)| / (a : ℝ) ^ σ) *
        (∑ b ∈ Finset.Icc 1 N, |(g b : ℝ)| / (b : ℝ) ^ σ) := by
        rw [Finset.sum_product]
        dsimp only [F]
        rw [← Finset.sum_mul_sum]

private lemma sum_abs_finsetProd_div_rpow_le {ι : Type*} (V : Finset ι) (N : ℕ) (hN : 1 ≤ N)
    (σ : ℝ) (loc : ι → ArithmeticFunction ℤ) :
    ∑ n ∈ Finset.Icc 1 N, |((∏ v ∈ V, loc v) n : ℝ)| / (n : ℝ) ^ σ ≤
      ∏ v ∈ V, ∑ n ∈ Finset.Icc 1 N, |(loc v n : ℝ)| / (n : ℝ) ^ σ := by
  induction V using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn1
      rw [ArithmeticFunction.one_apply_ne hn1]
      simp
    · intro h1
      exact (h1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).elim
  | insert v V' hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    exact (sum_abs_mul_div_rpow_le N σ (loc v) (∏ w ∈ V', loc w)).trans
      (mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity))

private lemma sum_abs_ofPowerSeries_div_rpow_le (N q : ℕ) (hq : 1 < q) (σ : ℝ) (g : PowerSeries ℤ) :
    ∑ n ∈ Finset.Icc 1 N, |(ArithmeticFunction.ofPowerSeries q g n : ℝ)| / (n : ℝ) ^ σ ≤
      ∑ k ∈ Finset.range (N + 1), |((PowerSeries.coeff k g : ℤ) : ℝ)| / ((q : ℝ) ^ σ) ^ k := by
  let sPow := (Finset.Icc 1 N).filter (fun n => ∃ k, q ^ k = n)
  have hsplit : ∑ n ∈ Finset.Icc 1 N, |(ArithmeticFunction.ofPowerSeries q g n : ℝ)| / (n : ℝ) ^ σ =
      ∑ n ∈ sPow, |(ArithmeticFunction.ofPowerSeries q g n : ℝ)| / (n : ℝ) ^ σ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => ∃ k, q ^ k = n)]
    have hzero : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ ∃ k, q ^ k = n),
        |(ArithmeticFunction.ofPowerSeries q g n : ℝ)| / (n : ℝ) ^ σ = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnot : ¬ ∃ k, q ^ k = n := (Finset.mem_filter.mp hn).2
      rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hnot]
      simp
    rw [hzero, add_zero]
  have hsub : sPow ⊆ (Finset.range (N + 1)).image (fun k => q ^ k) := by
    intro n hn
    obtain ⟨hn_icc, k, rfl⟩ := Finset.mem_filter.mp hn
    have hk_lt : k < q ^ k := Nat.lt_pow_self hq
    have hqn : q ^ k ≤ N := (Finset.mem_Icc.mp hn_icc).2
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  rw [hsplit]
  calc ∑ n ∈ sPow, |(ArithmeticFunction.ofPowerSeries q g n : ℝ)| / (n : ℝ) ^ σ
      ≤ ∑ n ∈ (Finset.range (N + 1)).image (fun k => q ^ k),
          |(ArithmeticFunction.ofPowerSeries q g n : ℝ)| / (n : ℝ) ^ σ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.range (N + 1),
          |(ArithmeticFunction.ofPowerSeries q g (q ^ k) : ℝ)| / ((q ^ k : ℕ) : ℝ) ^ σ :=
        Finset.sum_image (fun a _ b _ hab => Nat.pow_right_injective hq hab)
    _ = ∑ k ∈ Finset.range (N + 1), |((PowerSeries.coeff k g : ℤ) : ℝ)| / ((q : ℝ) ^ σ) ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ArithmeticFunction.ofPowerSeries_apply_pow hq]
        congr 1
        rw [Nat.cast_pow, ← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul (Nat.cast_nonneg q),
          mul_comm (k : ℝ) σ, Real.rpow_mul (Nat.cast_nonneg q), Real.rpow_natCast]

private lemma weighted_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have htele : (1 - r) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * r ^ k =
      (∑ k ∈ Finset.range (N + 1), r ^ k) - ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ (fun k => r ^ k) (m + 1)]
      push_cast
      rw [pow_succ, pow_succ]
      ring
  have hgeom : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k = 1 - r ^ (N + 1) := by
    have := geom_sum_mul r (N + 1)
    linarith
  have hgeom_le : ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ h1r, mul_comm, hgeom]
    linarith [pow_nonneg hr0 (N + 1)]
  have htail_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) := by positivity
  have hstep : (1 - r) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * r ^ k ≤ 1 / (1 - r) := by
    linarith
  rw [le_div_iff₀ (pow_pos h1r 2)]
  have h1 : (1 - r) ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * r ^ k ≤ 1 := by
    have hcancel : (1 - r) * (1 / (1 - r)) = 1 := mul_one_div_cancel h1r.ne'
    calc (1 - r) ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * r ^ k
        = (1 - r) * ((1 - r) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * r ^ k) := by ring
      _ ≤ (1 - r) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hstep h1r.le
      _ = 1 := hcancel
  linarith

private lemma inv_one_sub_sq_le_exp {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) :
    1 / (1 - r) ^ 2 ≤ Real.exp (4 * r) := by
  have h1r : 0 < 1 - r := by linarith
  have h1 : 1 / (1 - r) ^ 2 ≤ 1 + 4 * r := by
    rw [div_le_iff₀ (pow_pos h1r 2)]
    nlinarith [sq_nonneg r]
  exact h1.trans (by linarith [Real.add_one_le_exp (4 * r)])

private lemma localPowerSeries_coeff_bound_hasse {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) {p : ℕ}
    (hp : p.Prime) (hp900 : 900 ≤ p) (hq : Ideal.absNorm v.asIdeal = p) (k : ℕ) :
    let g : PowerSeries ℤ :=
      (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
    |((PowerSeries.coeff k g : ℤ) : ℝ)| ≤ (36 * Real.sqrt (p : ℝ)) ^ k := by
  intro g
  let R := v.adicCompletionIntegers K
  let Kv := v.adicCompletion K
  let κ := IsLocalRing.ResidueField R
  have hcard_nat : Nat.card κ = p := (residueField_card_eq_absNorm v).trans hq
  have hfin : Finite κ := Nat.finite_of_card_ne_zero (hcard_nat.symm ▸ hp.ne_zero)
  let : Fintype κ := Fintype.ofFinite κ
  have hcard_fin : Fintype.card κ = p := by rw [← Nat.card_eq_fintype_card, hcard_nat]
  have hhasse_one : (1 : ℝ) ≤ (36 * Real.sqrt (p : ℝ)) ^ k := by
    have hs : (1 : ℝ) ≤ 36 * Real.sqrt (p : ℝ) := by
      have : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg p)]
        exact_mod_cast (show 1 ≤ p by omega)
      linarith
    exact one_le_pow₀ hs
  have hg_eq : g = PowerSeries.invOfUnit
      (((E.baseChange Kv).localPolynomial R : ℤ[X]) : PowerSeries ℤ) 1 := rfl
  rw [hg_eq]
  unfold WeierstrassCurve.localPolynomial
  split_ifs with hgood hsplit hmult
  · let W' := (E.baseChange Kv).minimal R
    let a : ℤ := (p : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have hq_eq : (Nat.card (IsLocalRing.ResidueField R) : ℤ) = (p : ℤ) := by
      exact_mod_cast hcard_nat
    have hpoly_eq : (1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        (Nat.card (W'.reduction R).toAffine.Point : ℤ)) * X +
        C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 : ℤ[X]) =
        1 - C a * X + C (p : ℤ) * X ^ 2 := by
      dsimp only [a]; rw [hq_eq]
    have hrec := coeff_invOfUnit_quad_rec a (p : ℤ)
    have ha_hasse : |(a : ℝ)| ≤ 35 * Real.sqrt (p : ℝ) := by
      dsimp only [a]
      rw [Int.cast_sub, Int.cast_add, Int.cast_one]
      exact weak_hasse_bound hp hp900 hcard_fin (W'.reduction R)
    rw [hpoly_eq]
    have h := quad_seq_bound_hasse (u := fun n => PowerSeries.coeff n _) (M := 35)
      (by norm_num) ha_hasse hrec.1 hrec.2.1 hrec.2.2 k
    exact h.trans_eq (by rw [show (35 : ℝ) + 1 = 36 by norm_num])
  · have hc : ((PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 - X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ) = 1 := by
      have hcast : ((1 - X : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_sub_X]; simp
    rw [hc, abs_one]
    exact hhasse_one
  · have hc : |((PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 + X : ℤ[X]) : PowerSeries ℤ)) 1) : ℤ) : ℝ)| = 1 := by
      have hcast : ((1 + X : ℤ[X]) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
      rw [hcast, coeff_invOfUnit_one_add_X]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hc]
    exact hhasse_one
  · have hcast : ((1 : ℤ[X]) : PowerSeries ℤ) = 1 := by simp
    rw [hcast]
    exact (coeff_invOfUnit_one k).trans hhasse_one

private lemma geom_sum_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 + 2 * r := by
  have h1 : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k = 1 - r ^ (N + 1) := by
    have := geom_sum_mul r (N + 1)
    linarith
  have hpow_nn : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
  have hbound : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 := by linarith
  have hmul : (1 - r) * (1 + 2 * r) = 1 + r - 2 * r ^ 2 := by ring
  have hquad : 1 ≤ 1 + r - 2 * r ^ 2 := by nlinarith
  have hle : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k ≤ (1 - r) * (1 + 2 * r) := by linarith
  exact le_of_mul_le_mul_left hle (by linarith)

private noncomputable def charOf {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal).choose

private lemma charOf_spec {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ f : ℕ, 0 < f ∧ (charOf v : 𝓞 K) ∈ v.asIdeal ∧ (charOf v).Prime ∧
      Ideal.absNorm v.asIdeal = (charOf v) ^ f :=
  (Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal).choose_spec

private lemma sum_inv_charOf_rpow_le {K : Type*} [Field K] [NumberField K]
    (V : Finset (HeightOneSpectrum (𝓞 K))) {α : ℝ} (hα : 1 < α) :
    ∑ v ∈ V, ((charOf v : ℝ) ^ α)⁻¹ ≤
      (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ α)⁻¹ := by
  have hpsumm : Summable (fun n : ℕ => ((n : ℝ) ^ α)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hα
  let P : Finset ℕ := V.image charOf
  have hfib : ∑ v ∈ V, ((charOf v : ℝ) ^ α)⁻¹ ≤
      (Module.finrank ℤ (𝓞 K) : ℝ) * ∑ p ∈ P, ((p : ℝ) ^ α)⁻¹ := by
    rw [(Finset.sum_fiberwise_of_maps_to (s := V) (t := P) (g := charOf)
      (fun v hv => Finset.mem_image_of_mem charOf hv)
      (fun v => ((charOf v : ℝ) ^ α)⁻¹)).symm, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hpP => ?_
    obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hpP
    obtain ⟨_, _, _, hp_prime, _⟩ := charOf_spec v₀
    let Fp := V.filter (fun v => charOf v = charOf v₀)
    have hcard : Fp.card ≤ Module.finrank ℤ (𝓞 K) := by
      refine card_fiber_over_prime_le (charOf v₀) hp_prime Fp ?_ ?_
      · intro v hv
        have heq : charOf v = charOf v₀ := (Finset.mem_filter.mp hv).2
        obtain ⟨_, _, hmem, _, _⟩ := charOf_spec v
        rwa [heq] at hmem
      · intro v hv
        have heq : charOf v = charOf v₀ := (Finset.mem_filter.mp hv).2
        obtain ⟨f, hf, _, _, hqf⟩ := charOf_spec v
        rw [heq] at hqf
        rw [hqf]
        exact Nat.le_self_pow hf.ne' (charOf v₀)
    calc ∑ v ∈ Fp, ((charOf v : ℝ) ^ α)⁻¹
        = ∑ _v ∈ Fp, ((charOf v₀ : ℝ) ^ α)⁻¹ := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [(Finset.mem_filter.mp hv).2]
      _ = (Fp.card : ℝ) * ((charOf v₀ : ℝ) ^ α)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * ((charOf v₀ : ℝ) ^ α)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  exact hfib.trans (mul_le_mul_of_nonneg_left
    (hpsumm.sum_le_tsum P fun _ _ => by positivity) (Nat.cast_nonneg _))

private lemma local_factor_triv_le {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (N : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    let q := Ideal.absNorm v.asIdeal
    let g := (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
    ∑ n ∈ Finset.Icc 1 N, |(ArithmeticFunction.ofPowerSeries q g n : ℝ)| / (n : ℝ) ^ σ ≤
      1 / (1 - (q : ℝ) ^ (1 - σ)) ^ 2 := by
  intro q g
  have hqv_gt1 : 1 < q := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hqvR_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqv_gt1
  have hqv_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let r : ℝ := (q : ℝ) ^ (1 - σ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hqv_pos.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hqvR_gt1 (by linarith)
  have hbase : (q : ℝ) / (q : ℝ) ^ σ = r := by
    dsimp [r]
    rw [Real.rpow_sub hqv_pos, Real.rpow_one]
  calc ∑ n ∈ Finset.Icc 1 N, |(ArithmeticFunction.ofPowerSeries q g n : ℝ)| / (n : ℝ) ^ σ
      ≤ ∑ k ∈ Finset.range (N + 1),
          |((PowerSeries.coeff k g : ℤ) : ℝ)| / ((q : ℝ) ^ σ) ^ k :=
        sum_abs_ofPowerSeries_div_rpow_le N q hqv_gt1 σ g
    _ ≤ ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * r ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hcoeff := localPowerSeries_coeff_bound_trivial E v k
        have hden_pos : 0 < ((q : ℝ) ^ σ) ^ k := pow_pos (Real.rpow_pos_of_pos hqv_pos σ) k
        calc |((PowerSeries.coeff k g : ℤ) : ℝ)| / ((q : ℝ) ^ σ) ^ k
            ≤ (((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ k) / ((q : ℝ) ^ σ) ^ k :=
              div_le_div_of_nonneg_right hcoeff hden_pos.le
          _ = ((k + 1 : ℕ) : ℝ) * ((q : ℝ) ^ k / ((q : ℝ) ^ σ) ^ k) := by ring
          _ = ((k + 1 : ℕ) : ℝ) * r ^ k := by rw [← div_pow, hbase]
    _ ≤ 1 / (1 - r) ^ 2 := weighted_geom_sum_le hr0 hr1 N

private lemma local_factor_large_le {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (N P₁ : ℕ) {σ : ℝ}
    (hσ : (3 / 2 : ℝ) < σ) (hP₁_900 : 900 ≤ P₁)
    (hP₁_hasse : ∀ p : ℕ, P₁ ≤ p → 36 * (p : ℝ) ^ (-(1 + (σ - 3 / 2))) ≤ 1 / 2)
    (hP₁_triv : ∀ m : ℕ, P₁ ≤ m → (m : ℝ) ^ (1 - σ) ≤ 1 / 4)
    (hq_ge : P₁ ≤ Ideal.absNorm v.asIdeal) :
    let q := Ideal.absNorm v.asIdeal
    let g := (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
    ∑ n ∈ Finset.Icc 1 N, |(ArithmeticFunction.ofPowerSeries q g n : ℝ)| / (n : ℝ) ^ σ ≤
      Real.exp (72 * ((charOf v : ℝ) ^ (1 + (σ - 3 / 2)))⁻¹) := by
  intro q g
  set δ : ℝ := σ - 3 / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hqv_gt1 : 1 < q := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hqv_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨f, hf_pos, _, hp_prime, hqf⟩ := charOf_spec v
  set p : ℕ := charOf v
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  by_cases hf1 : f = 1
  · have hqp : q = p := by change Ideal.absNorm v.asIdeal = p; rw [hqf, hf1, pow_one]
    have hp_ge : P₁ ≤ p := hqp ▸ hq_ge
    have hp900 : 900 ≤ p := hP₁_900.trans hp_ge
    let r : ℝ := 36 * (p : ℝ) ^ (-(1 + δ))
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr_half : r ≤ 1 / 2 := hP₁_hasse p hp_ge
    have h2r : 2 * r = 72 * ((p : ℝ) ^ (1 + δ))⁻¹ := by
      dsimp [r]; rw [Real.rpow_neg hp_pos.le]; ring
    calc ∑ n ∈ Finset.Icc 1 N, |(ArithmeticFunction.ofPowerSeries q g n : ℝ)| / (n : ℝ) ^ σ
        ≤ ∑ k ∈ Finset.range (N + 1),
            |((PowerSeries.coeff k g : ℤ) : ℝ)| / ((q : ℝ) ^ σ) ^ k :=
          sum_abs_ofPowerSeries_div_rpow_le N q hqv_gt1 σ g
      _ ≤ ∑ k ∈ Finset.range (N + 1), r ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hcoeff := localPowerSeries_coeff_bound_hasse E v hp_prime hp900 hqp k
          have hden_pos : 0 < ((p : ℝ) ^ σ) ^ k := pow_pos (Real.rpow_pos_of_pos hp_pos σ) k
          have hpow_eq : (36 * Real.sqrt (p : ℝ)) ^ k / ((p : ℝ) ^ σ) ^ k = r ^ k := by
            rw [← div_pow]
            congr 1
            dsimp [r]
            rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hp_pos,
              show (1 / 2 : ℝ) - σ = -(1 + δ) by dsimp [δ]; ring]
          rw [hqp]
          exact (div_le_div_of_nonneg_right hcoeff hden_pos.le).trans_eq hpow_eq
      _ ≤ 1 + 2 * r := geom_sum_le_two_mul hr0 hr_half N
      _ ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
      _ = Real.exp (72 * ((p : ℝ) ^ (1 + δ))⁻¹) := by rw [h2r]
  · have hf2 : 2 ≤ f := by omega
    let r : ℝ := (q : ℝ) ^ (1 - σ)
    have hr0 : 0 ≤ r := Real.rpow_nonneg hqv_pos.le _
    have hr4 : r ≤ 1 / 4 := hP₁_triv q hq_ge
    have hp2_le_q : (p : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) := by
      have : p ^ 2 ≤ q := by change p ^ 2 ≤ Ideal.absNorm v.asIdeal; rw [hqf]; exact Nat.pow_le_pow_right hp_prime.pos hf2
      exact_mod_cast this
    have hr_le_p : r ≤ ((p : ℝ) ^ (1 + δ))⁻¹ := by
      have h1 : (q : ℝ) ^ (1 - σ) ≤ ((p : ℝ) ^ (2 : ℕ)) ^ (1 - σ) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hp_pos 2) hp2_le_q (by linarith)
      have h2 : ((p : ℝ) ^ (2 : ℕ)) ^ (1 - σ) = (p : ℝ) ^ (-(1 + 2 * δ)) := by
        rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le,
          show ((2 : ℕ) : ℝ) * (1 - σ) = -(1 + 2 * δ) by push_cast; dsimp [δ]; ring]
      have h3 : (p : ℝ) ^ (-(1 + 2 * δ)) ≤ (p : ℝ) ^ (-(1 + δ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_le) (by linarith)
      rw [← Real.rpow_neg hp_pos.le]
      exact h1.trans (h2.le.trans h3)
    refine (local_factor_triv_le E v N (by linarith : (1 : ℝ) < σ)).trans ?_
    refine (inv_one_sub_sq_le_exp hr0 hr4).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hp_nn : 0 ≤ ((p : ℝ) ^ (1 + δ))⁻¹ := by positivity
    linarith

theorem LSeriesSummable_of_re_gt_three_halves {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s := by
  set σ : ℝ := s.re
  set δ : ℝ := σ - 3 / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let q : HeightOneSpectrum (𝓞 K) → ℕ := fun v => Ideal.absNorm v.asIdeal
  let g : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let loc : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v =>
    ArithmeticFunction.ofPowerSeries (q v) (g v)
  have hL_eq : E.LFunction = ArithmeticFunction.eulerProduct loc := by
    unfold WeierstrassCurve.LFunction
    congr 1; funext v
    unfold WeierstrassCurve.localEulerFactor
    rw [residueField_card_eq_absNorm v]
  have hg_const : ∀ v, (g v).constantCoeff = 1 := fun v => by
    dsimp [g, WeierstrassCurve.localPowerSeries]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  have hNorth : Northcott q := by
    refine ⟨fun B => ?_⟩
    exact Set.Finite.preimage (fun a _ b _ hab => HeightOneSpectrum.ext hab)
      (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) B)
  have htend1 : Filter.Tendsto (fun n : ℕ => 36 * (n : ℝ) ^ (-(1 + δ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 + δ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (show 0 < 1 + δ by linarith)).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul 36
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp
    (htend1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have htend2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - σ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(σ - 1))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (show 0 < σ - 1 by linarith)).comp tendsto_natCast_atTop_atTop
    simpa only [show -(σ - 1) = 1 - σ by ring] using h1
  obtain ⟨P₂, hP₂⟩ := Filter.eventually_atTop.mp
    (htend2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let P₁ : ℕ := max 900 (max P₀ P₂)
  have hP₁_900 : 900 ≤ P₁ := le_max_left 900 _
  have hP₁_hasse : ∀ p : ℕ, P₁ ≤ p → 36 * (p : ℝ) ^ (-(1 + δ)) ≤ 1 / 2 := fun p hp =>
    (hP₀ p (((le_max_left P₀ P₂).trans (le_max_right 900 _)).trans hp)).le
  have hP₁_triv : ∀ m : ℕ, P₁ ≤ m → (m : ℝ) ^ (1 - σ) ≤ 1 / 4 := fun m hm =>
    (hP₂ m (((le_max_right P₀ P₂).trans (le_max_right 900 _)).trans hm)).le
  let SmallV : Finset (HeightOneSpectrum (𝓞 K)) := (hNorth.finite_le P₁).toFinset
  let Csmall : ℝ := ∏ v ∈ SmallV, (1 / (1 - (q v : ℝ) ^ (1 - σ)) ^ 2)
  have hCsmall_nn : 0 ≤ Csmall := Finset.prod_nonneg fun _ _ => by positivity
  let B : ℝ := Csmall * Real.exp (72 * (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹)
  have hnorm_summ : Summable (fun n : ℕ => ‖LSeries.term (fun n => (E.LFunction n : ℂ)) s n‖) := by
    refine summable_of_sum_le (c := B) (fun n => norm_nonneg _) fun tset => ?_
    let s' : Finset ℕ := tset.filter (fun n => n ≠ 0)
    have hs_eq : ∑ n ∈ tset, ‖LSeries.term (fun n => (E.LFunction n : ℂ)) s n‖ =
        ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ := by
      rw [← Finset.sum_filter_add_sum_filter_not tset (fun n => n ≠ 0)]
      have hzero : ∑ n ∈ tset.filter (fun n => ¬ n ≠ 0),
          ‖LSeries.term (fun n => (E.LFunction n : ℂ)) s n‖ = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn0 : n = 0 := not_not.mp (Finset.mem_filter.mp hn).2
        subst hn0; simp [LSeries.term_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_intCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
    rw [hs_eq]
    let N : ℕ := s'.sup id + 1
    have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    have hs'_sub : s' ⊆ Finset.Icc 1 N := by
      intro n hn
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hle : n ≤ N := (Finset.le_sup (f := id) hn).trans (Nat.le_succ _)
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩
    have htend : ∀ n : ℕ, ∃ t : Finset (HeightOneSpectrum (𝓞 K)),
        ∀ V : Finset (HeightOneSpectrum (𝓞 K)), t ⊆ V → (∏ v ∈ V, loc v) n = E.LFunction n := by
      intro n
      rw [hL_eq]
      exact Filter.eventually_atTop.mp
        (ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries (hq := hNorth) q g hg_const n)
    choose t ht using htend
    let V : Finset (HeightOneSpectrum (𝓞 K)) := (Finset.Icc 1 N).biUnion t
    have hV_eq : ∀ n ∈ Finset.Icc 1 N, E.LFunction n = (∏ v ∈ V, loc v) n := fun n hn =>
      (ht n V (Finset.subset_biUnion_of_mem t hn)).symm
    let Vsmall := V.filter (fun v => q v < P₁)
    let Vlarge := V.filter (fun v => ¬ q v < P₁)
    have hsmall_le : ∏ v ∈ Vsmall, ∑ n ∈ Finset.Icc 1 N, |(loc v n : ℝ)| / (n : ℝ) ^ σ ≤ Csmall := by
      have hsub : Vsmall ⊆ SmallV := fun v hv =>
        (Set.Finite.mem_toFinset _).mpr (le_of_lt (Finset.mem_filter.mp hv).2)
      have hge1 : ∀ v ∈ SmallV, (1 : ℝ) ≤ 1 / (1 - (q v : ℝ) ^ (1 - σ)) ^ 2 := by
        intro v _
        have hqvR_gt1 : (1 : ℝ) < (q v : ℝ) := by
          exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
        have hr0 : 0 ≤ (q v : ℝ) ^ (1 - σ) := Real.rpow_nonneg (by linarith) _
        have hr1 : (q v : ℝ) ^ (1 - σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hqvR_gt1 (by linarith)
        exact (one_le_div (pow_pos (by linarith : 0 < 1 - (q v : ℝ) ^ (1 - σ)) 2)).mpr (by nlinarith)
      calc ∏ v ∈ Vsmall, ∑ n ∈ Finset.Icc 1 N, |(loc v n : ℝ)| / (n : ℝ) ^ σ
          ≤ ∏ v ∈ Vsmall, (1 / (1 - (q v : ℝ) ^ (1 - σ)) ^ 2) :=
            Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (fun v _ => local_factor_triv_le E v N (by linarith))
        _ ≤ ∏ v ∈ SmallV, (1 / (1 - (q v : ℝ) ^ (1 - σ)) ^ 2) := by
            rw [← Finset.prod_sdiff hsub]
            refine le_mul_of_one_le_left
              (Finset.prod_nonneg fun v hv => le_trans zero_le_one (hge1 v (hsub hv))) ?_
            exact Finset.one_le_prod fun v hv => hge1 v (Finset.mem_sdiff.mp hv).1
    have hlarge_le : ∏ v ∈ Vlarge, ∑ n ∈ Finset.Icc 1 N, |(loc v n : ℝ)| / (n : ℝ) ^ σ ≤
        Real.exp (72 * (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹) := by
      calc ∏ v ∈ Vlarge, ∑ n ∈ Finset.Icc 1 N, |(loc v n : ℝ)| / (n : ℝ) ^ σ
          ≤ ∏ v ∈ Vlarge, Real.exp (72 * ((charOf v : ℝ) ^ (1 + δ))⁻¹) :=
            Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (fun v hv => local_factor_large_le E v N P₁ hs hP₁_900 hP₁_hasse hP₁_triv
                (not_lt.mp (Finset.mem_filter.mp hv).2))
        _ = Real.exp (72 * ∑ v ∈ Vlarge, ((charOf v : ℝ) ^ (1 + δ))⁻¹) := by
            rw [← Real.exp_sum, Finset.mul_sum]
        _ ≤ Real.exp (72 * (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹) := by
            refine Real.exp_le_exp.mpr ?_
            calc 72 * ∑ v ∈ Vlarge, ((charOf v : ℝ) ^ (1 + δ))⁻¹
                ≤ 72 * ((Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹) :=
                  mul_le_mul_of_nonneg_left (sum_inv_charOf_rpow_le Vlarge (by linarith)) (by norm_num)
              _ = 72 * (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹ := by ring
    calc ∑ n ∈ s', |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ
        ≤ ∑ n ∈ Finset.Icc 1 N, |(E.LFunction n : ℝ)| / (n : ℝ) ^ σ :=
          Finset.sum_le_sum_of_subset_of_nonneg hs'_sub (fun _ _ _ => by positivity)
      _ = ∑ n ∈ Finset.Icc 1 N, |((∏ v ∈ V, loc v) n : ℝ)| / (n : ℝ) ^ σ := by
          refine Finset.sum_congr rfl fun n hn => by rw [hV_eq n hn]
      _ ≤ ∏ v ∈ V, ∑ n ∈ Finset.Icc 1 N, |(loc v n : ℝ)| / (n : ℝ) ^ σ :=
          sum_abs_finsetProd_div_rpow_le V N hN1 σ loc
      _ = (∏ v ∈ Vsmall, ∑ n ∈ Finset.Icc 1 N, |(loc v n : ℝ)| / (n : ℝ) ^ σ) *
          (∏ v ∈ Vlarge, ∑ n ∈ Finset.Icc 1 N, |(loc v n : ℝ)| / (n : ℝ) ^ σ) :=
          (Finset.prod_filter_mul_prod_filter_not V (fun v => q v < P₁)
            (fun v => ∑ n ∈ Finset.Icc 1 N, |(loc v n : ℝ)| / (n : ℝ) ^ σ)).symm
      _ ≤ B := mul_le_mul hsmall_le hlarge_le
          (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hCsmall_nn
  exact hnorm_summ.of_norm

end OMA.P_HasseWeil_R3H1

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_R3.H1 := by
  intro K _ _ E _ s hs
  exact OMA.P_HasseWeil_R3H1.LSeriesSummable_of_re_gt_three_halves E hs
