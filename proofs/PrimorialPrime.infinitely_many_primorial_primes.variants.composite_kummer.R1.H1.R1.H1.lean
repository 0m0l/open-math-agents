import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1_H1_R1

/-!
# Proof of H1 for Composite Kummer Primorial Primes

We establish the quadratic mean-square estimate for Legendre symbols between
disjoint blocks of primes `[N, 2N)` and `[2N, 3N)` using:
1. Chebyshev's upper bound on the `k`-th prime via `Chebyshev.psi_ge` and
   `Chebyshev.psi_le_primeCounting_mul_log`.
2. Pólya–Vinogradov for products of two distinct odd primes via CRT Gauss sum
   factorization and trigonometric geometric-series bounds.
3. Squaring, distinctness of unordered prime products, and double Cauchy–Schwarz.
-/

namespace OMA.P_PrimorialPrime_R1_H1_R1_H1

open scoped BigOperators Classical
open Finset

/- ### Part 1: Basic properties of the nth prime and Chebyshev upper bound -/

private noncomputable def pNth (k : ℕ) : ℕ := Nat.nth Nat.Prime k

private lemma pNth_prime (k : ℕ) : (pNth k).Prime :=
  Nat.prime_nth_prime k

private lemma pNth_strictMono : StrictMono pNth :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma pNth_ne_two {k : ℕ} (hk : 1 ≤ k) : pNth k ≠ 2 := by
  have h0 : pNth 0 = 2 := Nat.nth_prime_zero_eq_two
  have hlt : pNth 0 < pNth k := pNth_strictMono (by omega)
  omega

private lemma primeCounting_pNth (k : ℕ) : Nat.primeCounting (pNth k) = k + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ,
    if_pos (pNth_prime k)]
  change Nat.primeCounting' (pNth k) + 1 = k + 1
  rw [pNth, Nat.primeCounting'_nth_eq]

private lemma pNth_quarter_bound (k : ℕ) :
    (Real.sqrt (Real.sqrt (pNth k : ℝ))) ^ 3 ≤ 8 * ((k : ℝ) + 3) := by
  set p : ℕ := pNth k
  have hp2 : 2 ≤ p := (pNth_prime k).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (pNth_prime k).pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  set y : ℝ := Real.sqrt (Real.sqrt (p : ℝ))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp_pos)
  have hy4 : y ^ 4 = (p : ℝ) := by
    have h1 : y ^ 2 = Real.sqrt (p : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (p : ℝ)) ^ 2 := by rw [h1]
      _ = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have hlogp : Real.log (p : ℝ) ≤ 4 * y := by
    rw [← hy4, Real.log_pow]
    have hle : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    push_cast
    linarith
  have hlogp1 : Real.log ((p : ℝ) + 1) ≤ 2 * Real.log (p : ℝ) := by
    have hsq : (p : ℝ) + 1 ≤ (p : ℝ) ^ 2 := by nlinarith
    calc Real.log ((p : ℝ) + 1) ≤ Real.log ((p : ℝ) ^ 2) :=
          Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hpsi_lo : (p : ℝ) * Real.log 2 - Real.log ((p : ℝ) + 1) ≤ Chebyshev.psi (p : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Chebyshev.psi_ge p
  have hpsi_hi : Chebyshev.psi (p : ℝ) ≤ ((k : ℝ) + 1) * Real.log (p : ℝ) := by
    have h := Chebyshev.psi_le_primeCounting_mul_log p
    rw [primeCounting_pNth k] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmain : (1 / 2 : ℝ) * y ^ 4 ≤ 4 * ((k : ℝ) + 3) * y := by
    have h1 : (p : ℝ) * Real.log 2 ≤ ((k : ℝ) + 3) * Real.log (p : ℝ) := by linarith
    have h2 : (1 / 2 : ℝ) * (p : ℝ) ≤ (p : ℝ) * Real.log 2 := by nlinarith
    have h3 : ((k : ℝ) + 3) * Real.log (p : ℝ) ≤ ((k : ℝ) + 3) * (4 * y) := by
      have hk3 : (0 : ℝ) ≤ (k : ℝ) + 3 := by positivity
      exact mul_le_mul_of_nonneg_left hlogp hk3
    rw [← hy4] at h1 h2 h3
    linarith
  have hy3 : y * y ^ 3 = y ^ 4 := by ring
  nlinarith

/- ### Part 2: Quadratic character, CRT Gauss sum, and Pólya–Vinogradov -/

private noncomputable def qChar (j m : ℕ) : ℝ :=
  letI : Fact (pNth j).Prime := ⟨pNth_prime j⟩
  (quadraticChar (ZMod (pNth j)) (m : ZMod (pNth j)) : ℝ)

private lemma qChar_mul (j a b : ℕ) : qChar j (a * b) = qChar j a * qChar j b := by
  unfold qChar
  let : Fact (pNth j).Prime := ⟨pNth_prime j⟩
  rw [Nat.cast_mul, map_mul, Int.cast_mul]

private lemma qChar_sq_le_one (j m : ℕ) : qChar j m ^ 2 ≤ 1 := by
  unfold qChar
  let : Fact (pNth j).Prime := ⟨pNth_prime j⟩
  rcases quadraticChar_isQuadratic (ZMod (pNth j)) (m : ZMod (pNth j)) with h | h | h <;>
    simp [h]

private lemma pNth_cast_ne_zero {n j : ℕ} (hnj : n < j) :
    ((pNth n : ℕ) : ZMod (pNth j)) ≠ 0 := by
  intro h
  have hdvd : pNth j ∣ pNth n := (ZMod.natCast_eq_zero_iff (pNth n) (pNth j)).mp h
  have hle : pNth j ≤ pNth n := Nat.le_of_dvd (pNth_prime n).pos hdvd
  have hlt : pNth n < pNth j := pNth_strictMono hnj
  omega

private lemma ite_not_isSquare_eq_qChar {n j : ℕ} (hnj : n < j)
    [Decidable (¬ IsSquare ((pNth n : ℕ) : ZMod (pNth j)))] :
    (if ¬ IsSquare ((pNth n : ℕ) : ZMod (pNth j)) then (-1 : ℝ) else 1) = qChar j (pNth n) := by
  unfold qChar
  let : Fact (pNth j).Prime := ⟨pNth_prime j⟩
  have hne : ((pNth n : ℕ) : ZMod (pNth j)) ≠ 0 := pNth_cast_ne_zero hnj
  by_cases hs : IsSquare ((pNth n : ℕ) : ZMod (pNth j))
  · rw [if_neg (not_not.mpr hs), (quadraticChar_one_iff_isSquare hne).mpr hs]
    norm_num
  · rw [if_pos hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
    norm_num

private lemma qChar_pNth_sq {n j : ℕ} (hnj : n < j) : qChar j (pNth n) ^ 2 = 1 := by
  unfold qChar
  let : Fact (pNth j).Prime := ⟨pNth_prime j⟩
  have hne : ((pNth n : ℕ) : ZMod (pNth j)) ≠ 0 := pNth_cast_ne_zero hnj
  have h := quadraticChar_sq_one hne
  exact_mod_cast h

private lemma stdAddChar_natCast {q : ℕ} [NeZero q] (a : ℕ) :
    ZMod.stdAddChar (a : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * a / q) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]

private lemma prime_gaussSum_shift (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (r : ZMod p) :
    let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    gaussSum χ (ZMod.stdAddChar.mulShift r) = χ r * gaussSum χ ZMod.stdAddChar := by
  intro χ
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hχ_ne : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hchar
    intro h1
    have hval := congrArg (fun f : MulChar (ZMod p) ℂ => f a) h1
    simp only [χ, MulChar.ringHomComp_apply, ha, map_neg, map_one, MulChar.one_apply a.isUnit] at hval
    norm_num at hval
  have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  by_cases hr : r = 0
  · subst hr
    rw [AddChar.mulShift_zero, gaussSum_one_right hχ_ne, MulChar.map_zero, zero_mul]
  · have hu : IsUnit r := Ne.isUnit hr
    have h := gaussSum_mulShift_eq χ ZMod.stdAddChar hu.unit
    rw [hχ_quad.inv, hu.unit_spec] at h
    exact h

private lemma prime_gaussSum_norm (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt p := by
  intro χ
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hχ_ne : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hchar
    intro h1
    have hval := congrArg (fun f : MulChar (ZMod p) ℂ => f a) h1
    simp only [χ, MulChar.ringHomComp_apply, ha, map_neg, map_one, MulChar.one_apply a.isUnit] at hval
    norm_num at hval
  have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hsq := gaussSum_sq hχ_ne hχ_quad (ZMod.isPrimitive_stdAddChar p)
  have hnorm_sq : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (p : ℝ) := by
    rw [← norm_pow, hsq, norm_mul, ZMod.card p, Complex.norm_natCast]
    have hneg1 : ‖χ (-1)‖ = 1 := by
      have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      rcases quadraticChar_dichotomy hne with h | h <;>
        simp [χ, h]
    rw [hneg1, one_mul]
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]

private lemma crt_sum_bijective (p₁ p₂ : ℕ) [Fact p₁.Prime] [Fact p₂.Prime] (hneq : p₁ ≠ p₂) :
    Function.Bijective (fun x : ZMod p₁ × ZMod p₂ =>
      ((p₂ * x.1.val + p₁ * x.2.val : ℕ) : ZMod (p₁ * p₂))) := by
  have hp₁ : p₁.Prime := Fact.out
  have hp₂ : p₂.Prime := Fact.out
  have : NeZero (p₁ * p₂) := ⟨mul_ne_zero hp₁.ne_zero hp₂.ne_zero⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg (ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁)) hxy
    have h2 := congrArg (ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂)) hxy
    rw [map_natCast, map_natCast] at h1 h2
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      zero_add, ZMod.natCast_zmod_val] at h1 h2
    have hp2_ne : (p₂ : ZMod p₁) ≠ 0 := by
      intro h0
      have hd : p₁ ∣ p₂ := (ZMod.natCast_eq_zero_iff p₂ p₁).mp h0
      exact hneq ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hd)
    have hp1_ne : (p₁ : ZMod p₂) ≠ 0 := by
      intro h0
      have hd : p₂ ∣ p₁ := (ZMod.natCast_eq_zero_iff p₁ p₂).mp h0
      exact hneq ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hd).symm
    exact Prod.ext (mul_left_cancel₀ hp2_ne h1) (mul_left_cancel₀ hp1_ne h2)
  · simp [ZMod.card]

private lemma gaussSum_prod_formula (p₁ p₂ : ℕ) [Fact p₁.Prime] [Fact p₂.Prime]
    (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hneq : p₁ ≠ p₂) :
    letI : NeZero (p₁ * p₂) := ⟨mul_ne_zero (Fact.out : p₁.Prime).ne_zero (Fact.out : p₂.Prime).ne_zero⟩
    let ψ : ZMod (p₁ * p₂) → ℂ := fun a =>
      (quadraticChar (ZMod p₁) (ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁) a) : ℂ) *
      (quadraticChar (ZMod p₂) (ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂) a) : ℂ)
    ∃ τ : ℂ, ‖τ‖ = Real.sqrt ((p₁ * p₂ : ℕ) : ℝ) ∧
      ∀ r : ℕ, τ * ψ (r : ZMod (p₁ * p₂)) =
        ∑ a : ZMod (p₁ * p₂), ψ a * ZMod.stdAddChar (a * (r : ZMod (p₁ * p₂))) := by
  have hp₁ : p₁.Prime := Fact.out
  have hp₂ : p₂.Prime := Fact.out
  have : NeZero (p₁ * p₂) := ⟨mul_ne_zero hp₁.ne_zero hp₂.ne_zero⟩
  intro ψ
  let χ₁ : MulChar (ZMod p₁) ℂ := (quadraticChar (ZMod p₁)).ringHomComp (Int.castRingHom ℂ)
  let χ₂ : MulChar (ZMod p₂) ℂ := (quadraticChar (ZMod p₂)).ringHomComp (Int.castRingHom ℂ)
  let τ : ℂ := χ₁ p₂ * χ₂ p₁ * gaussSum χ₁ ZMod.stdAddChar * gaussSum χ₂ ZMod.stdAddChar
  refine ⟨τ, ?_, ?_⟩
  · have hp2_ne : (p₂ : ZMod p₁) ≠ 0 := by
      intro h0
      exact hneq ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp ((ZMod.natCast_eq_zero_iff p₂ p₁).mp h0))
    have hp1_ne : (p₁ : ZMod p₂) ≠ 0 := by
      intro h0
      exact hneq ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp ((ZMod.natCast_eq_zero_iff p₁ p₂).mp h0)).symm
    have hnorm1 : ‖χ₁ p₂‖ = 1 := by
      rcases quadraticChar_dichotomy hp2_ne with h | h <;> simp [χ₁, h]
    have hnorm2 : ‖χ₂ p₁‖ = 1 := by
      rcases quadraticChar_dichotomy hp1_ne with h | h <;> simp [χ₂, h]
    have hg1 : ‖gaussSum χ₁ ZMod.stdAddChar‖ = Real.sqrt p₁ := prime_gaussSum_norm p₁ hp₁2
    have hg2 : ‖gaussSum χ₂ ZMod.stdAddChar‖ = Real.sqrt p₂ := prime_gaussSum_norm p₂ hp₂2
    simp only [τ, norm_mul, hnorm1, hnorm2, one_mul, hg1, hg2, Nat.cast_mul]
    exact (Real.sqrt_mul (Nat.cast_nonneg p₁) (p₂ : ℝ)).symm
  · intro r
    let Φ : ZMod p₁ × ZMod p₂ → ZMod (p₁ * p₂) :=
      fun x => ((p₂ * x.1.val + p₁ * x.2.val : ℕ) : ZMod (p₁ * p₂))
    have hbij := crt_sum_bijective p₁ p₂ hneq
    rw [← Fintype.sum_bijective Φ hbij _ _ (fun _ => rfl)]
    have hterm : ∀ x : ZMod p₁ × ZMod p₂,
        ψ (Φ x) * ZMod.stdAddChar (Φ x * (r : ZMod (p₁ * p₂))) =
        (χ₁ p₂ * χ₂ p₁) *
          ((χ₁ x.1 * ZMod.stdAddChar (x.1 * (r : ZMod p₁))) *
           (χ₂ x.2 * ZMod.stdAddChar (x.2 * (r : ZMod p₂)))) := by
      intro ⟨u, v⟩
      have hψΦ : ψ (Φ (u, v)) = χ₁ p₂ * χ₂ p₁ * χ₁ u * χ₂ v := by
        have hc1 : ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁) (Φ (u, v)) = (p₂ : ZMod p₁) * u := by
          dsimp only [Φ]
          rw [map_natCast]
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
            ZMod.natCast_zmod_val]
        have hc2 : ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂) (Φ (u, v)) = (p₁ : ZMod p₂) * v := by
          dsimp only [Φ]
          rw [map_natCast]
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
            ZMod.natCast_zmod_val]
        dsimp only [ψ, χ₁, χ₂]
        rw [hc1, hc2]
        simp only [MulChar.ringHomComp_apply, eq_intCast, map_mul, Int.cast_mul]
        ring
      have hadd : ZMod.stdAddChar (Φ (u, v) * (r : ZMod (p₁ * p₂))) =
          ZMod.stdAddChar (u * (r : ZMod p₁)) * ZMod.stdAddChar (v * (r : ZMod p₂)) := by
        have hL : Φ (u, v) * (r : ZMod (p₁ * p₂)) =
            (((p₂ * u.val + p₁ * v.val) * r : ℕ) : ZMod (p₁ * p₂)) := by
          simp [Φ]
        have hR1 : u * (r : ZMod p₁) = ((u.val * r : ℕ) : ZMod p₁) := by
          simp
        have hR2 : v * (r : ZMod p₂) = ((v.val * r : ℕ) : ZMod p₂) := by
          simp
        rw [hL, hR1, hR2, stdAddChar_natCast, stdAddChar_natCast, stdAddChar_natCast,
          ← Complex.exp_add]
        congr 1
        have hp1c : (p₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp₁.ne_zero
        have hp2c : (p₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂.ne_zero
        push_cast
        field_simp [hp1c, hp2c]
      rw [hψΦ, hadd]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    have hs1 : (∑ u : ZMod p₁, χ₁ u * ZMod.stdAddChar (u * (r : ZMod p₁))) =
        χ₁ (r : ZMod p₁) * gaussSum χ₁ ZMod.stdAddChar := by
      have h := prime_gaussSum_shift p₁ hp₁2 (r : ZMod p₁)
      simpa only [gaussSum, AddChar.mulShift_apply, mul_comm (r : ZMod p₁)] using h
    have hs2 : (∑ v : ZMod p₂, χ₂ v * ZMod.stdAddChar (v * (r : ZMod p₂))) =
        χ₂ (r : ZMod p₂) * gaussSum χ₂ ZMod.stdAddChar := by
      have h := prime_gaussSum_shift p₂ hp₂2 (r : ZMod p₂)
      simpa only [gaussSum, AddChar.mulShift_apply, mul_comm (r : ZMod p₂)] using h
    rw [hs1, hs2]
    have hψr : ψ (r : ZMod (p₁ * p₂)) = χ₁ (r : ZMod p₁) * χ₂ (r : ZMod p₂) := by
      simp [ψ, χ₁, χ₂]
    rw [hψr]
    simp only [τ]
    ring

private lemma geom_sum_Icc_bound {q a : ℕ} [NeZero q] (ha1 : 1 ≤ a) (haq : a < q) (M : ℕ) :
    ‖∑ r ∈ Icc 1 M, ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q))‖ ≤
      (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := by
  set ζ : ℂ := ZMod.stdAddChar (a : ZMod q)
  have hterm : ∀ r : ℕ, ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q)) = ζ ^ r := by
    intro r
    have h1 : (a : ZMod q) * (r : ZMod q) = r • (a : ZMod q) := by
      rw [nsmul_eq_mul, mul_comm]
    rw [h1, AddChar.map_nsmul_eq_pow]
  simp_rw [hterm]
  have hsum : (∑ r ∈ Icc 1 M, ζ ^ r) = ζ * ∑ k ∈ range M, ζ ^ k := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
        Finset.sum_range_succ, mul_add, ih, pow_succ']
  set θ : ℝ := Real.pi * (a : ℝ) / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ hq_pos]
    have haq' : (a : ℝ) < (q : ℝ) := by exact_mod_cast haq
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hζ_exp : ζ = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    simp only [ζ, stdAddChar_natCast, θ]
    congr 1
    push_cast
    ring
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [hζ_exp]
    exact Complex.norm_exp_ofReal_mul_I (2 * θ)
  have hsub_norm : ‖ζ - 1‖ = 2 * Real.sin θ := by
    have hfactor : ζ - 1 =
        Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
      rw [hζ_exp, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [h1, h2, Complex.exp_zero]
    have hdiff : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
        ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_sin]
      push_cast
      ring
    rw [hfactor, hdiff, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), one_mul, mul_one]
  have hζ_ne : ζ ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hsub_norm
    linarith
  rw [hsum, geom_sum_eq hζ_ne, norm_mul, norm_div, hζ_norm, one_mul, hsub_norm]
  have hnum : ‖ζ ^ M - 1‖ ≤ 2 := by
    calc ‖ζ ^ M - 1‖ ≤ ‖ζ ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖ζ‖ ^ M + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hζ_norm, one_pow]; norm_num
  calc ‖ζ ^ M - 1‖ / (2 * Real.sin θ)
      ≤ 2 / (2 * Real.sin θ) := by exact div_le_div_of_nonneg_right hnum (by linarith)
    _ = (Real.sin θ)⁻¹ := by field_simp [hsin_pos.ne']

private lemma sum_inv_sin_bound {q : ℕ} (hq_odd : Odd q) (hq_ge : 3 ≤ q) :
    (∑ a ∈ Ico 1 q, (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) ≤
      (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  obtain ⟨K, hq_eq⟩ := hq_odd
  have hK_ge : 1 ≤ K := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsplit :
      (∑ a ∈ Ico 1 q, (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) =
      (∑ a ∈ Ico 1 (K + 1), (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) +
      (∑ a ∈ Ico (K + 1) q, (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) := by
    rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have hsymm :
      (∑ a ∈ Ico (K + 1) q, (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) =
      (∑ b ∈ Ico 1 (K + 1), (Real.sin (Real.pi * (b : ℝ) / (q : ℝ)))⁻¹) := by
    symm
    refine Finset.sum_bij (fun b _ => q - b) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [mem_Ico] at hb ⊢
      omega
    · intro b₁ hb₁ b₂ hb₂ heq
      simp only [mem_Ico] at hb₁ hb₂
      omega
    · intro a ha
      simp only [mem_Ico] at ha
      exact ⟨q - a, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro b hb
      simp only [mem_Ico] at hb
      have harg : Real.pi * ((q - b : ℕ) : ℝ) / (q : ℝ) =
          Real.pi - Real.pi * (b : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub (by omega : b ≤ q)]
        field_simp [hq_pos.ne']
      rw [harg, Real.sin_pi_sub]
  have hhalf :
      (∑ b ∈ Ico 1 (K + 1), (Real.sin (Real.pi * (b : ℝ) / (q : ℝ)))⁻¹) ≤
        ((q : ℝ) / 2) * ∑ b ∈ Icc 1 K, ((b : ℝ))⁻¹ := by
    rw [Finset.Ico_add_one_right_eq_Icc, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    simp only [mem_Icc] at hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have h2b_le : 2 * (b : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ q)
    have hθ_nonneg : 0 ≤ Real.pi * (b : ℝ) / (q : ℝ) := by positivity
    have hθ_le : Real.pi * (b : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hq_pos two_pos]
      nlinarith [Real.pi_pos]
    have hjordan : 2 * (b : ℝ) / (q : ℝ) ≤ Real.sin (Real.pi * (b : ℝ) / (q : ℝ)) := by
      have h := Real.mul_le_sin hθ_nonneg hθ_le
      have hlhs : 2 / Real.pi * (Real.pi * (b : ℝ) / (q : ℝ)) = 2 * (b : ℝ) / (q : ℝ) := by
        field_simp [Real.pi_pos.ne']
      rwa [hlhs] at h
    have hfrac_pos : 0 < 2 * (b : ℝ) / (q : ℝ) := by positivity
    have hinv : (Real.sin (Real.pi * (b : ℝ) / (q : ℝ)))⁻¹ ≤ (2 * (b : ℝ) / (q : ℝ))⁻¹ :=
      inv_anti₀ hfrac_pos hjordan
    calc (Real.sin (Real.pi * (b : ℝ) / (q : ℝ)))⁻¹
        ≤ (2 * (b : ℝ) / (q : ℝ))⁻¹ := hinv
      _ = (q : ℝ) / 2 * (b : ℝ)⁻¹ := by field_simp [hb_pos.ne', hq_pos.ne']
  have hharm : (∑ b ∈ Icc 1 K, ((b : ℝ))⁻¹) ≤ 1 + Real.log (q : ℝ) := by
    have h1 : (∑ b ∈ Icc 1 K, ((b : ℝ))⁻¹) = (harmonic K : ℝ) := by
      simp [harmonic_eq_sum_Icc]
    have h2 : (harmonic K : ℝ) ≤ 1 + Real.log (K : ℝ) := harmonic_le_one_add_log K
    have h3 : Real.log (K : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < K))
        (by exact_mod_cast (by omega : K ≤ q))
    linarith
  rw [hsplit, hsymm]
  have h2 : 2 * ((q : ℝ) / 2 * ∑ b ∈ Icc 1 K, ((b : ℝ))⁻¹) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    nlinarith
  linarith

private lemma polya_vinogradov_two_primes (p₁ p₂ : ℕ) [Fact p₁.Prime] [Fact p₂.Prime]
    (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hneq : p₁ ≠ p₂) (M : ℕ) :
    |∑ r ∈ Icc 1 M,
      (quadraticChar (ZMod p₁) (r : ZMod p₁) : ℝ) *
      (quadraticChar (ZMod p₂) (r : ZMod p₂) : ℝ)| ≤
      Real.sqrt ((p₁ * p₂ : ℕ) : ℝ) * (1 + Real.log ((p₁ * p₂ : ℕ) : ℝ)) := by
  have hp₁ : p₁.Prime := Fact.out
  have hp₂ : p₂.Prime := Fact.out
  set q : ℕ := p₁ * p₂
  have : NeZero q := ⟨mul_ne_zero hp₁.ne_zero hp₂.ne_zero⟩
  have hq_odd : Odd q := (hp₁.odd_of_ne_two hp₁2).mul (hp₂.odd_of_ne_two hp₂2)
  have hq_ge : 3 ≤ q := by
    have h1 : 3 ≤ p₁ := by have := hp₁.two_le; omega
    have h2 : 3 ≤ p₂ := by have := hp₂.two_le; omega
    dsimp only [q]
    nlinarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let ψ : ZMod q → ℂ := fun a =>
    (quadraticChar (ZMod p₁) (ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁) a) : ℂ) *
    (quadraticChar (ZMod p₂) (ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂) a) : ℂ)
  obtain ⟨τ, hτ_norm, hτ_eq⟩ := gaussSum_prod_formula p₁ p₂ hp₁2 hp₂2 hneq
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_norm : ∀ a : ZMod q, ‖ψ a‖ ≤ 1 := by
    intro a
    simp only [ψ, norm_mul, Complex.norm_intCast]
    have h1 : |(quadraticChar (ZMod p₁) (ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁) a) : ℝ)| ≤ 1 := by
      rcases quadraticChar_isQuadratic (ZMod p₁) (ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁) a) with
        h | h | h <;> rw [h] <;> norm_num
    have h2 : |(quadraticChar (ZMod p₂) (ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂) a) : ℝ)| ≤ 1 := by
      rcases quadraticChar_isQuadratic (ZMod p₂) (ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂) a) with
        h | h | h <;> rw [h] <;> norm_num
    have h1_nonneg : 0 ≤ |(quadraticChar (ZMod p₁) (ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁) a) : ℝ)| :=
      abs_nonneg _
    nlinarith
  have hsum_zmod : ∀ f : ZMod q → ℂ, f 0 = 0 →
      (∑ a : ZMod q, f a) = ∑ a ∈ Ico 1 q, f (a : ZMod q) := by
    intro f hf0
    have hrange : (∑ a : ZMod q, f a) = ∑ a ∈ range q, f (a : ZMod q) := by
      symm
      refine Finset.sum_bij (fun a _ => (a : ZMod q)) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro a₁ ha₁ a₂ ha₂ heq
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (mem_range.mp ha₁),
          ZMod.val_natCast_of_lt (mem_range.mp ha₂)] at hv
      · intro b _
        exact ⟨b.val, mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
      · intro _ _; rfl
    rw [hrange, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < q)]
    simp [hf0]
  have hmul_sum :
      τ * (∑ r ∈ Icc 1 M, ψ (r : ZMod q)) =
      ∑ a ∈ Ico 1 q, ψ (a : ZMod q) *
        (∑ r ∈ Icc 1 M, ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q))) := by
    rw [Finset.mul_sum]
    calc (∑ r ∈ Icc 1 M, τ * ψ (r : ZMod q))
        = ∑ r ∈ Icc 1 M, ∑ a : ZMod q, ψ a * ZMod.stdAddChar (a * (r : ZMod q)) :=
          Finset.sum_congr rfl fun r _ => hτ_eq r
      _ = ∑ a : ZMod q, ∑ r ∈ Icc 1 M, ψ a * ZMod.stdAddChar (a * (r : ZMod q)) :=
          Finset.sum_comm
      _ = ∑ a : ZMod q, ψ a * ∑ r ∈ Icc 1 M, ZMod.stdAddChar (a * (r : ZMod q)) :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      _ = ∑ a ∈ Ico 1 q, ψ (a : ZMod q) *
            ∑ r ∈ Icc 1 M, ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q)) :=
          hsum_zmod _ (by rw [hψ0, zero_mul])
  have hnorm_bound :
      Real.sqrt (q : ℝ) * ‖∑ r ∈ Icc 1 M, ψ (r : ZMod q)‖ ≤
        (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    calc Real.sqrt (q : ℝ) * ‖∑ r ∈ Icc 1 M, ψ (r : ZMod q)‖
        = ‖τ * ∑ r ∈ Icc 1 M, ψ (r : ZMod q)‖ := by rw [norm_mul, hτ_norm]
      _ = ‖∑ a ∈ Ico 1 q, ψ (a : ZMod q) *
            ∑ r ∈ Icc 1 M, ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q))‖ := by rw [hmul_sum]
      _ ≤ ∑ a ∈ Ico 1 q, ‖ψ (a : ZMod q) *
            ∑ r ∈ Icc 1 M, ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q))‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Ico 1 q, (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [norm_mul]
          calc ‖ψ (a : ZMod q)‖ *
                ‖∑ r ∈ Icc 1 M, ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q))‖
              ≤ 1 * ‖∑ r ∈ Icc 1 M, ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q))‖ :=
                mul_le_mul_of_nonneg_right (hψ_norm _) (norm_nonneg _)
            _ = ‖∑ r ∈ Icc 1 M, ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q))‖ := one_mul _
            _ ≤ (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ :=
                geom_sum_Icc_bound (mem_Ico.mp ha).1 (mem_Ico.mp ha).2 M
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := sum_inv_sin_bound hq_odd hq_ge
  have hreal :
      ‖∑ r ∈ Icc 1 M, ψ (r : ZMod q)‖ =
      |∑ r ∈ Icc 1 M,
        (quadraticChar (ZMod p₁) (r : ZMod p₁) : ℝ) *
        (quadraticChar (ZMod p₂) (r : ZMod p₂) : ℝ)| := by
    have hcast :
        (∑ r ∈ Icc 1 M, ψ (r : ZMod q)) =
        (((∑ r ∈ Icc 1 M,
          (quadraticChar (ZMod p₁) (r : ZMod p₁) : ℝ) *
          (quadraticChar (ZMod p₂) (r : ZMod p₂) : ℝ)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [ψ]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal] at hnorm_bound
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hq_mul : (q : ℝ) * (1 + Real.log (q : ℝ)) =
      Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    rw [← mul_assoc, Real.mul_self_sqrt hq_pos.le]
  rw [hq_mul] at hnorm_bound
  exact le_of_mul_le_mul_left hnorm_bound hsqrt_pos

private lemma qChar_cross_bound {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (hneq : j₁ ≠ j₂) (M : ℕ) :
    |∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r| ≤
      Real.sqrt ((pNth j₁ * pNth j₂ : ℕ) : ℝ) *
        (1 + Real.log ((pNth j₁ * pNth j₂ : ℕ) : ℝ)) := by
  let : Fact (pNth j₁).Prime := ⟨pNth_prime j₁⟩
  let : Fact (pNth j₂).Prime := ⟨pNth_prime j₂⟩
  have hne_p : pNth j₁ ≠ pNth j₂ := fun h => hneq (pNth_strictMono.injective h)
  simpa only [qChar] using
    polya_vinogradov_two_primes (pNth j₁) (pNth j₂) (pNth_ne_two hj₁) (pNth_ne_two hj₂) hne_p M

/- ### Part 3: Squaring, distinct products, and double Cauchy–Schwarz -/

private lemma sum_sq_eq_diag_add_two_mul_lt (I : Finset ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ I, g n) ^ 2 =
      (∑ n ∈ I, (g n) ^ 2) +
      2 * ∑ x ∈ (I ×ˢ I).filter (fun x => x.1 < x.2), g x.1 * g x.2 := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hpart1 :=
    (Finset.sum_filter_add_sum_filter_not (I ×ˢ I) (fun x : ℕ × ℕ => x.1 = x.2)
      (fun x => g x.1 * g x.2)).symm
  have hpart2 :=
    (Finset.sum_filter_add_sum_filter_not ((I ×ˢ I).filter (fun x : ℕ × ℕ => ¬ x.1 = x.2))
      (fun x : ℕ × ℕ => x.1 < x.2) (fun x => g x.1 * g x.2)).symm
  have hdiag :
      (∑ x ∈ (I ×ˢ I).filter (fun x : ℕ × ℕ => x.1 = x.2), g x.1 * g x.2) =
      ∑ n ∈ I, (g n) ^ 2 := by
    symm
    refine Finset.sum_bij (fun n _ => (n, n)) ?_ ?_ ?_ ?_
    · intro n hn; simp [hn]
    · intro a _ b _ h; exact (Prod.mk.inj h).1
    · intro x hx
      simp only [mem_filter, mem_product] at hx
      exact ⟨x.1, hx.1.1, Prod.ext rfl hx.2⟩
    · intro n _; rw [sq]
  have hlt_eq :
      ((I ×ˢ I).filter (fun x : ℕ × ℕ => ¬ x.1 = x.2)).filter (fun x => x.1 < x.2) =
      (I ×ˢ I).filter (fun x => x.1 < x.2) := by
    ext x
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨hx, _⟩, hlt⟩; exact ⟨hx, hlt⟩
    · rintro ⟨hx, hlt⟩; exact ⟨⟨hx, ne_of_lt hlt⟩, hlt⟩
  have hgt_eq :
      (∑ x ∈ ((I ×ˢ I).filter (fun x : ℕ × ℕ => ¬ x.1 = x.2)).filter (fun x => ¬ x.1 < x.2),
        g x.1 * g x.2) =
      ∑ x ∈ (I ×ˢ I).filter (fun x => x.1 < x.2), g x.1 * g x.2 := by
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_product] at hx ⊢
      exact ⟨⟨hx.1.1.2, hx.1.1.1⟩, by omega⟩
    · intro a _ b _ h
      have ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h2 h1
    · intro y hy
      simp only [mem_filter, mem_product] at hy
      exact ⟨(y.2, y.1), by simp only [mem_filter, mem_product]; exact ⟨⟨⟨hy.1.2, hy.1.1⟩, by omega⟩, by omega⟩, rfl⟩
    · intro x _; exact mul_comm _ _
  rw [hpart1, hdiag, hpart2, hlt_eq, hgt_eq]
  ring

private lemma pNth_mul_injOn (I : Finset ℕ) :
    Set.InjOn (fun x : ℕ × ℕ => pNth x.1 * pNth x.2)
      (((I ×ˢ I).filter (fun x => x.1 < x.2)) : Set (ℕ × ℕ)) := by
  intro a ha b hb hab
  dsimp only at hab
  simp only [Finset.mem_coe, mem_filter, mem_product] at ha hb
  have hdvd : pNth a.1 ∣ pNth b.1 * pNth b.2 := hab ▸ dvd_mul_right _ _
  rcases (pNth_prime a.1).dvd_mul.mp hdvd with h1 | h2
  · have heq1 : a.1 = b.1 :=
      pNth_strictMono.injective ((Nat.prime_dvd_prime_iff_eq (pNth_prime a.1) (pNth_prime b.1)).mp h1)
    rw [heq1] at hab
    have heq2 : a.2 = b.2 :=
      pNth_strictMono.injective (Nat.eq_of_mul_eq_mul_left (pNth_prime b.1).pos hab)
    exact Prod.ext heq1 heq2
  · have heq1 : a.1 = b.2 :=
      pNth_strictMono.injective ((Nat.prime_dvd_prime_iff_eq (pNth_prime a.1) (pNth_prime b.2)).mp h2)
    rw [heq1, mul_comm (pNth b.1)] at hab
    have heq2 : a.2 = b.1 :=
      pNth_strictMono.injective (Nat.eq_of_mul_eq_mul_left (pNth_prime b.2).pos hab)
    omega

private lemma duality_bound {N : ℕ} (hN : 2 ≤ N) :
    let J := Ico (2 * N) (3 * N)
    let I := Ico N (2 * N)
    let P := (I ×ˢ I).filter (fun x => x.1 < x.2)
    let R := P.image (fun x => pNth x.1 * pNth x.2)
    let T : ℕ → ℝ := fun j => ∑ r ∈ R, qChar j r
    let M : ℕ := pNth (2 * N) ^ 2
    let B : ℝ := (pNth (3 * N) : ℝ) * (1 + 2 * Real.log (pNth (3 * N) : ℝ))
    (∑ j ∈ J, (T j) ^ 2) ≤ (N : ℝ) ^ 2 * ((M : ℝ) + (N : ℝ) * B) := by
  intro J I P R T M B
  set A : ℝ := ∑ j ∈ J, (T j) ^ 2
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nonneg : 0 ≤ B := by
    have hp : (1 : ℝ) ≤ (pNth (3 * N) : ℝ) := by exact_mod_cast (pNth_prime (3 * N)).one_le
    have hlog : 0 ≤ Real.log (pNth (3 * N) : ℝ) := Real.log_nonneg hp
    positivity
  have hJ_card : J.card = N := by simp only [J, Nat.card_Ico]; omega
  have hI_card : I.card = N := by simp only [I, Nat.card_Ico]; omega
  have hR_card : (R.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : R.card ≤ P.card := Finset.card_image_le
    have h2 : P.card ≤ (I ×ˢ I).card := Finset.card_filter_le _ _
    have h3 : (I ×ˢ I).card = N * N := by rw [Finset.card_product, hI_card]
    have h4 : R.card ≤ N * N := h1.trans (h2.trans h3.le)
    have h4' : (R.card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast h4
    simpa [sq] using h4'
  have hR_sub : R ⊆ Icc 1 M := by
    intro r hr
    rcases mem_image.mp hr with ⟨x, hx, rfl⟩
    simp only [P, I, mem_filter, mem_product, mem_Ico] at hx
    rw [mem_Icc]
    refine ⟨?_, ?_⟩
    · have h1 := (pNth_prime x.1).one_le
      have h2 := (pNth_prime x.2).one_le
      nlinarith
    · have h1 : pNth x.1 ≤ pNth (2 * N) := (pNth_strictMono hx.1.1.2).le
      have h2 : pNth x.2 ≤ pNth (2 * N) := (pNth_strictMono hx.1.2.2).le
      dsimp only [M]
      rw [sq]
      exact Nat.mul_le_mul h1 h2
  have hA_rewrite : A = ∑ r ∈ R, (∑ j ∈ J, T j * qChar j r) := by
    calc A = ∑ j ∈ J, T j * ∑ r ∈ R, qChar j r := by
            refine Finset.sum_congr rfl fun j _ => by rw [sq]
      _ = ∑ j ∈ J, ∑ r ∈ R, T j * qChar j r :=
            Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ r ∈ R, ∑ j ∈ J, T j * qChar j r := Finset.sum_comm
  have hcs1 : A ^ 2 ≤ (R.card : ℝ) * ∑ r ∈ R, (∑ j ∈ J, T j * qChar j r) ^ 2 := by
    rw [hA_rewrite]
    have h := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun r => ∑ j ∈ J, T j * qChar j r)
    simpa using h
  have hsub_sum :
      (∑ r ∈ R, (∑ j ∈ J, T j * qChar j r) ^ 2) ≤
      (∑ r ∈ Icc 1 M, (∑ j ∈ J, T j * qChar j r) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hR_sub (fun _ _ _ => sq_nonneg _)
  have hexpand :
      (∑ r ∈ Icc 1 M, (∑ j ∈ J, T j * qChar j r) ^ 2) =
      ∑ j₁ ∈ J, ∑ j₂ ∈ J, T j₁ * T j₂ * (∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r) := by
    calc (∑ r ∈ Icc 1 M, (∑ j ∈ J, T j * qChar j r) ^ 2)
        = ∑ r ∈ Icc 1 M, ∑ j₁ ∈ J, ∑ j₂ ∈ J, (T j₁ * qChar j₁ r) * (T j₂ * qChar j₂ r) := by
            refine Finset.sum_congr rfl fun r _ => by rw [sq, Finset.sum_mul_sum]
      _ = ∑ j₁ ∈ J, ∑ r ∈ Icc 1 M, ∑ j₂ ∈ J, (T j₁ * qChar j₁ r) * (T j₂ * qChar j₂ r) :=
            Finset.sum_comm
      _ = ∑ j₁ ∈ J, ∑ j₂ ∈ J, ∑ r ∈ Icc 1 M, (T j₁ * qChar j₁ r) * (T j₂ * qChar j₂ r) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j₁ ∈ J, ∑ j₂ ∈ J, T j₁ * T j₂ * (∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r) := by
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
  have hpair : ∀ j₁ ∈ J, ∀ j₂ ∈ J,
      T j₁ * T j₂ * (∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r) ≤
      (if j₁ = j₂ then (M : ℝ) * (T j₁) ^ 2 else 0) + B * |T j₁| * |T j₂| := by
    intro j₁ hj₁ j₂ hj₂
    by_cases hjeq : j₁ = j₂
    · subst hjeq
      rw [if_pos rfl]
      have hdiag : (∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₁ r) ≤ (M : ℝ) := by
        calc (∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₁ r)
            ≤ ∑ _r ∈ Icc 1 M, (1 : ℝ) :=
              Finset.sum_le_sum fun r _ => by rw [← sq]; exact qChar_sq_le_one j₁ r
          _ = (M : ℝ) := by simp
      have h1 : T j₁ * T j₁ * (∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₁ r) ≤ (M : ℝ) * (T j₁) ^ 2 := by
        rw [← sq]
        nlinarith [sq_nonneg (T j₁)]
      have h2 : 0 ≤ B * |T j₁| * |T j₁| := by positivity
      linarith
    · rw [if_neg hjeq, zero_add]
      have hj₁_ge : 1 ≤ j₁ := by have := (mem_Ico.mp hj₁).1; omega
      have hj₂_ge : 1 ≤ j₂ := by have := (mem_Ico.mp hj₂).1; omega
      have hcross := qChar_cross_bound hj₁_ge hj₂_ge hjeq M
      have hprod_le : ((pNth j₁ * pNth j₂ : ℕ) : ℝ) ≤ ((pNth (3 * N) : ℝ)) ^ 2 := by
        have h1 : pNth j₁ ≤ pNth (3 * N) := (pNth_strictMono (mem_Ico.mp hj₁).2).le
        have h2 : pNth j₂ ≤ pNth (3 * N) := (pNth_strictMono (mem_Ico.mp hj₂).2).le
        have h3 : pNth j₁ * pNth j₂ ≤ pNth (3 * N) * pNth (3 * N) := Nat.mul_le_mul h1 h2
        have h3' : ((pNth j₁ * pNth j₂ : ℕ) : ℝ) ≤ ((pNth (3 * N) * pNth (3 * N) : ℕ) : ℝ) := by
          exact_mod_cast h3
        simpa [sq, Nat.cast_mul] using h3'
      have hprod_pos : (0 : ℝ) < ((pNth j₁ * pNth j₂ : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (pNth_prime j₁).pos (pNth_prime j₂).pos
      have hsqrt_le : Real.sqrt ((pNth j₁ * pNth j₂ : ℕ) : ℝ) ≤ (pNth (3 * N) : ℝ) := by
        calc Real.sqrt ((pNth j₁ * pNth j₂ : ℕ) : ℝ)
            ≤ Real.sqrt ((pNth (3 * N) : ℝ) ^ 2) := Real.sqrt_le_sqrt hprod_le
          _ = (pNth (3 * N) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
      have hlog_le : Real.log ((pNth j₁ * pNth j₂ : ℕ) : ℝ) ≤ 2 * Real.log (pNth (3 * N) : ℝ) := by
        calc Real.log ((pNth j₁ * pNth j₂ : ℕ) : ℝ)
            ≤ Real.log ((pNth (3 * N) : ℝ) ^ 2) := Real.log_le_log hprod_pos hprod_le
          _ = 2 * Real.log (pNth (3 * N) : ℝ) := by rw [Real.log_pow]; push_cast; ring
      have hlog_nonneg : 0 ≤ Real.log ((pNth j₁ * pNth j₂ : ℕ) : ℝ) := by
        apply Real.log_nonneg
        exact_mod_cast Nat.mul_pos (pNth_prime j₁).pos (pNth_prime j₂).pos
      have hC_le_B : |∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r| ≤ B := by
        calc |∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r|
            ≤ Real.sqrt ((pNth j₁ * pNth j₂ : ℕ) : ℝ) *
                (1 + Real.log ((pNth j₁ * pNth j₂ : ℕ) : ℝ)) := hcross
          _ ≤ (pNth (3 * N) : ℝ) * (1 + 2 * Real.log (pNth (3 * N) : ℝ)) :=
              mul_le_mul hsqrt_le (by linarith) (by linarith) (Nat.cast_nonneg _)
      calc T j₁ * T j₂ * (∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r)
          ≤ |T j₁ * T j₂ * (∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r)| := le_abs_self _
        _ = |T j₁| * |T j₂| * |∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r| := by rw [abs_mul, abs_mul]
        _ ≤ |T j₁| * |T j₂| * B :=
            mul_le_mul_of_nonneg_left hC_le_B (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = B * |T j₁| * |T j₂| := by ring
  have hdouble_bound :
      (∑ j₁ ∈ J, ∑ j₂ ∈ J, T j₁ * T j₂ * (∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r)) ≤
        (M : ℝ) * A + B * (∑ j ∈ J, |T j|) ^ 2 := by
    calc (∑ j₁ ∈ J, ∑ j₂ ∈ J, T j₁ * T j₂ * (∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r))
        ≤ ∑ j₁ ∈ J, ∑ j₂ ∈ J,
            ((if j₁ = j₂ then (M : ℝ) * (T j₁) ^ 2 else 0) + B * |T j₁| * |T j₂|) :=
          Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hpair j₁ hj₁ j₂ hj₂
      _ = (∑ j₁ ∈ J, ∑ j₂ ∈ J, if j₁ = j₂ then (M : ℝ) * (T j₁) ^ 2 else 0) +
          (∑ j₁ ∈ J, ∑ j₂ ∈ J, B * |T j₁| * |T j₂|) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (M : ℝ) * A + B * (∑ j ∈ J, |T j|) ^ 2 := by
          congr 1
          · calc (∑ j₁ ∈ J, ∑ j₂ ∈ J, if j₁ = j₂ then (M : ℝ) * (T j₁) ^ 2 else 0)
                = ∑ j₁ ∈ J, (M : ℝ) * (T j₁) ^ 2 :=
                  Finset.sum_congr rfl fun j₁ hj₁ => by rw [Finset.sum_ite_eq J j₁, if_pos hj₁]
              _ = (M : ℝ) * A := (Finset.mul_sum J _ _).symm
          · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by ring
  have hcs2 : (∑ j ∈ J, |T j|) ^ 2 ≤ (N : ℝ) * A := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun j => |T j|)
    have hsq : ∀ j, |T j| ^ 2 = (T j) ^ 2 := fun j => sq_abs (T j)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hJ_card, hsq] at h
    exact h
  have hA2 : A ^ 2 ≤ (N : ℝ) ^ 2 * ((M : ℝ) + (N : ℝ) * B) * A := by
    have hinner : (∑ r ∈ Icc 1 M, (∑ j ∈ J, T j * qChar j r) ^ 2) ≤ ((M : ℝ) + (N : ℝ) * B) * A := by
      rw [hexpand]
      calc (∑ j₁ ∈ J, ∑ j₂ ∈ J, T j₁ * T j₂ * (∑ r ∈ Icc 1 M, qChar j₁ r * qChar j₂ r))
          ≤ (M : ℝ) * A + B * (∑ j ∈ J, |T j|) ^ 2 := hdouble_bound
        _ ≤ (M : ℝ) * A + B * ((N : ℝ) * A) := by gcongr
        _ = ((M : ℝ) + (N : ℝ) * B) * A := by ring
    have hinner_nonneg : 0 ≤ ∑ r ∈ Icc 1 M, (∑ j ∈ J, T j * qChar j r) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc A ^ 2 ≤ (R.card : ℝ) * ∑ r ∈ R, (∑ j ∈ J, T j * qChar j r) ^ 2 := hcs1
      _ ≤ (R.card : ℝ) * ∑ r ∈ Icc 1 M, (∑ j ∈ J, T j * qChar j r) ^ 2 :=
          mul_le_mul_of_nonneg_left hsub_sum (Nat.cast_nonneg _)
      _ ≤ (N : ℝ) ^ 2 * ∑ r ∈ Icc 1 M, (∑ j ∈ J, T j * qChar j r) ^ 2 :=
          mul_le_mul_of_nonneg_right hR_card hinner_nonneg
      _ ≤ (N : ℝ) ^ 2 * (((M : ℝ) + (N : ℝ) * B) * A) :=
          mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
      _ = (N : ℝ) ^ 2 * ((M : ℝ) + (N : ℝ) * B) * A := by ring
  rcases hA_nonneg.eq_or_lt with hA0 | hA_pos
  · rw [← hA0]
    positivity
  · rw [sq] at hA2
    exact le_of_mul_le_mul_right hA2 hA_pos

/- ### Part 4: Combining everything for `N ≥ 2 ^ 67` -/

private lemma tail_bounds {N : ℕ} (hN : 2 ^ 67 ≤ N) :
    ((pNth (2 * N) ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 / 512 ∧
    (pNth (3 * N) : ℝ) * (1 + 2 * Real.log (pNth (3 * N) : ℝ)) ≤ (N : ℝ) ^ 2 / 512 := by
  have hN3 : 3 ≤ N := le_trans (by norm_num) hN
  have hNR : (2 : ℝ) ^ 67 ≤ (N : ℝ) := by exact_mod_cast hN
  set y : ℝ := Real.sqrt (Real.sqrt (pNth (3 * N) : ℝ))
  have hp3_pos : (0 : ℝ) < (pNth (3 * N) : ℝ) := by exact_mod_cast (pNth_prime (3 * N)).pos
  have hp3_ge1 : (1 : ℝ) ≤ (pNth (3 * N) : ℝ) := by exact_mod_cast (pNth_prime (3 * N)).one_le
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp3_pos)
  have hy_ge1 : 1 ≤ y := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hp3_ge1)
  have hy4 : y ^ 4 = (pNth (3 * N) : ℝ) := by
    have h1 : y ^ 2 = Real.sqrt (pNth (3 * N) : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (pNth (3 * N) : ℝ)) ^ 2 := by rw [h1]
      _ = (pNth (3 * N) : ℝ) := Real.sq_sqrt hp3_pos.le
  have hy3_le : y ^ 3 ≤ 32 * (N : ℝ) := by
    have h := pNth_quarter_bound (3 * N)
    have hN3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    push_cast at h
    linarith
  constructor
  · have hM_y8 : ((pNth (2 * N) ^ 2 : ℕ) : ℝ) ≤ y ^ 8 := by
      have hp23 : pNth (2 * N) ≤ pNth (3 * N) := (pNth_strictMono (by omega)).le
      have hp23' : (pNth (2 * N) : ℝ) ≤ (pNth (3 * N) : ℝ) := by exact_mod_cast hp23
      calc ((pNth (2 * N) ^ 2 : ℕ) : ℝ) = (pNth (2 * N) : ℝ) ^ 2 := by push_cast; rfl
        _ ≤ (pNth (3 * N) : ℝ) ^ 2 := by nlinarith
        _ = (y ^ 4) ^ 2 := by rw [hy4]
        _ = y ^ 8 := by ring
    have hpow : (y ^ 8) ^ 3 ≤ ((N : ℝ) ^ 3 / 512) ^ 3 := by
      have h1 : (y ^ 8) ^ 3 = (y ^ 3) ^ 8 := by ring
      have h2 : (y ^ 3) ^ 8 ≤ (32 * (N : ℝ)) ^ 8 :=
        pow_le_pow_left₀ (by positivity) hy3_le 8
      have h3 : (32 * (N : ℝ)) ^ 8 ≤ ((N : ℝ) ^ 3 / 512) ^ 3 := by
        have hc : (32 : ℝ) ^ 8 * (512 : ℝ) ^ 3 = (2 : ℝ) ^ 67 := by norm_num
        have hN8_pos : (0 : ℝ) < (N : ℝ) ^ 8 := by positivity
        have hmul : (32 : ℝ) ^ 8 * (512 : ℝ) ^ 3 * (N : ℝ) ^ 8 ≤ (N : ℝ) * (N : ℝ) ^ 8 := by
          rw [hc]
          exact mul_le_mul_of_nonneg_right hNR hN8_pos.le
        have hdiv : ((32 : ℝ) ^ 8 * (512 : ℝ) ^ 3 * (N : ℝ) ^ 8) / (512 : ℝ) ^ 3 ≤
            ((N : ℝ) * (N : ℝ) ^ 8) / (512 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hmul (by positivity)
        calc (32 * (N : ℝ)) ^ 8
            = ((32 : ℝ) ^ 8 * (512 : ℝ) ^ 3 * (N : ℝ) ^ 8) / (512 : ℝ) ^ 3 := by ring
          _ ≤ ((N : ℝ) * (N : ℝ) ^ 8) / (512 : ℝ) ^ 3 := hdiv
          _ = ((N : ℝ) ^ 3 / 512) ^ 3 := by ring
      linarith
    have hy8_le : y ^ 8 ≤ (N : ℝ) ^ 3 / 512 :=
      le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow
    linarith
  · have hlog_le : Real.log (pNth (3 * N) : ℝ) ≤ 4 * y := by
      rw [← hy4, Real.log_pow]
      have hle : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
      push_cast
      linarith
    have hB_y5 : (pNth (3 * N) : ℝ) * (1 + 2 * Real.log (pNth (3 * N) : ℝ)) ≤ 9 * y ^ 5 := by
      have h1 : 1 + 2 * Real.log (pNth (3 * N) : ℝ) ≤ 9 * y := by linarith
      calc (pNth (3 * N) : ℝ) * (1 + 2 * Real.log (pNth (3 * N) : ℝ))
          = y ^ 4 * (1 + 2 * Real.log (pNth (3 * N) : ℝ)) := by rw [hy4]
        _ ≤ y ^ 4 * (9 * y) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 9 * y ^ 5 := by ring
    have hpow : (9 * y ^ 5) ^ 3 ≤ ((N : ℝ) ^ 2 / 512) ^ 3 := by
      have h1 : (9 * y ^ 5) ^ 3 = 729 * (y ^ 3) ^ 5 := by ring
      have h2 : 729 * (y ^ 3) ^ 5 ≤ 729 * (32 * (N : ℝ)) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy3_le 5) (by norm_num)
      have h3 : 729 * (32 * (N : ℝ)) ^ 5 ≤ ((N : ℝ) ^ 2 / 512) ^ 3 := by
        have hc : (729 : ℝ) * (32 : ℝ) ^ 5 * (512 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 67 := by norm_num
        have hN5_pos : (0 : ℝ) < (N : ℝ) ^ 5 := by positivity
        have hmul : (729 : ℝ) * (32 : ℝ) ^ 5 * (512 : ℝ) ^ 3 * (N : ℝ) ^ 5 ≤
            (N : ℝ) * (N : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (hc.trans hNR) hN5_pos.le
        have hdiv : ((729 : ℝ) * (32 : ℝ) ^ 5 * (512 : ℝ) ^ 3 * (N : ℝ) ^ 5) / (512 : ℝ) ^ 3 ≤
            ((N : ℝ) * (N : ℝ) ^ 5) / (512 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hmul (by positivity)
        calc 729 * (32 * (N : ℝ)) ^ 5
            = ((729 : ℝ) * (32 : ℝ) ^ 5 * (512 : ℝ) ^ 3 * (N : ℝ) ^ 5) / (512 : ℝ) ^ 3 := by ring
          _ ≤ ((N : ℝ) * (N : ℝ) ^ 5) / (512 : ℝ) ^ 3 := hdiv
          _ = ((N : ℝ) ^ 2 / 512) ^ 3 := by ring
      linarith
    have hy5_le : 9 * y ^ 5 ≤ (N : ℝ) ^ 2 / 512 :=
      le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow
    linarith

lemma main_bound_of_large {N : ℕ} (hN : 2 ^ 67 ≤ N) :
    let V := fun n j : ℕ => ¬ IsSquare ((Nat.nth Nat.Prime n : ℕ) : ZMod (Nat.nth Nat.Prime j))
    4 * (∑ j ∈ Ico (2 * N) (3 * N),
      (∑ n ∈ Ico N (2 * N), if V n j then (-1 : ℝ) else 1) ^ 2) ≤ (N : ℝ) ^ 3 := by
  intro V
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have hN8 : 8 ≤ N := le_trans (by norm_num) hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let J := Ico (2 * N) (3 * N)
  let I := Ico N (2 * N)
  let P := (I ×ˢ I).filter (fun x => x.1 < x.2)
  let R := P.image (fun x => pNth x.1 * pNth x.2)
  let T : ℕ → ℝ := fun j => ∑ r ∈ R, qChar j r
  let M : ℕ := pNth (2 * N) ^ 2
  let B : ℝ := (pNth (3 * N) : ℝ) * (1 + 2 * Real.log (pNth (3 * N) : ℝ))
  have hI_card : I.card = N := by simp only [I, Nat.card_Ico]; omega
  have hJ_card : J.card = N := by simp only [J, Nat.card_Ico]; omega
  have hrow : ∀ j ∈ J,
      (∑ n ∈ I, if V n j then (-1 : ℝ) else 1) ^ 2 = (N : ℝ) + 2 * T j := by
    intro j hj
    have hcongr : (∑ n ∈ I, if V n j then (-1 : ℝ) else 1) = ∑ n ∈ I, qChar j (pNth n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnj : n < j := by
        have h1 := (mem_Ico.mp hn).2
        have h2 := (mem_Ico.mp hj).1
        omega
      exact ite_not_isSquare_eq_qChar hnj
    rw [hcongr, sum_sq_eq_diag_add_two_mul_lt I (fun n => qChar j (pNth n))]
    congr 1
    · calc (∑ n ∈ I, qChar j (pNth n) ^ 2)
          = ∑ _n ∈ I, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun n hn => qChar_pNth_sq ?_
              have h1 := (mem_Ico.mp hn).2
              have h2 := (mem_Ico.mp hj).1
              omega
        _ = (N : ℝ) := by simp [hI_card]
    · congr 1
      calc (∑ x ∈ P, qChar j (pNth x.1) * qChar j (pNth x.2))
          = ∑ x ∈ P, qChar j (pNth x.1 * pNth x.2) :=
            Finset.sum_congr rfl fun x _ => (qChar_mul j _ _).symm
        _ = ∑ r ∈ R, qChar j r := (Finset.sum_image (pNth_mul_injOn I)).symm
  have hsum_S :
      (∑ j ∈ J, (∑ n ∈ I, if V n j then (-1 : ℝ) else 1) ^ 2) =
        (N : ℝ) ^ 2 + 2 * ∑ j ∈ J, T j := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [hJ_card, sq]
  set A : ℝ := ∑ j ∈ J, (T j) ^ 2
  have hT_cs : ∑ j ∈ J, T j ≤ Real.sqrt ((N : ℝ) * A) := by
    apply Real.le_sqrt_of_sq_le
    have h := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) T
    simpa [hJ_card] using h
  have hA_dual : A ≤ (N : ℝ) ^ 2 * ((M : ℝ) + (N : ℝ) * B) := duality_bound hN2
  obtain ⟨hM_le, hB_le⟩ := tail_bounds hN
  have hA_small : A ≤ (N : ℝ) ^ 5 / 256 := by
    have hMB : (M : ℝ) + (N : ℝ) * B ≤ (N : ℝ) ^ 3 / 256 := by
      have hNB : (N : ℝ) * B ≤ (N : ℝ) * ((N : ℝ) ^ 2 / 512) :=
        mul_le_mul_of_nonneg_left hB_le hNR_pos.le
      linarith
    calc A ≤ (N : ℝ) ^ 2 * ((M : ℝ) + (N : ℝ) * B) := hA_dual
      _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 3 / 256) := mul_le_mul_of_nonneg_left hMB (sq_nonneg _)
      _ = (N : ℝ) ^ 5 / 256 := by ring
  have hsqrt_le : Real.sqrt ((N : ℝ) * A) ≤ (N : ℝ) ^ 3 / 16 := by
    calc Real.sqrt ((N : ℝ) * A)
        ≤ Real.sqrt ((N : ℝ) * ((N : ℝ) ^ 5 / 256)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA_small hNR_pos.le)
      _ = Real.sqrt (((N : ℝ) ^ 3 / 16) ^ 2) := by congr 1; ring
      _ = (N : ℝ) ^ 3 / 16 := Real.sqrt_sq (by positivity)
  have h4N2 : 4 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 / 2 := by
    have hN8' : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    nlinarith [sq_nonneg (N : ℝ)]
  rw [hsum_S]
  linarith

end OMA.P_PrimorialPrime_R1_H1_R1_H1

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1_H1_R1.H1 :=
  ⟨2 ^ 67, fun _ hN => OMA.P_PrimorialPrime_R1_H1_R1_H1.main_bound_of_large hN⟩
