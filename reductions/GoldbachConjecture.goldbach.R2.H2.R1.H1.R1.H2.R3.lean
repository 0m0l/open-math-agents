import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1

/-!
# Finite logarithmic convolution and dyadic certificates

The two analytic inputs are clauses of O. Ramaré, Mathematics of Computation
84 (2015), Theorems 1.2 and 1.5. The bounded integer certificate and the
absolute prime-product estimate are separate outstanding obligations.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Multiplying Dirichlet coefficients by the real logarithm is a derivation. -/
theorem log_product_rule (u v : ArithmeticFunction ℝ) :
    (u * v).pmul ArithmeticFunction.log =
      u.pmul ArithmeticFunction.log * v + u * v.pmul ArithmeticFunction.log := by
  ext n
  simp only [pmul_apply, log_apply, ArithmeticFunction.add_apply, mul_apply, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun ⟨a,b⟩ h => ?_
  obtain ⟨hab, hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change a * b = n at hab
  have ha : a ≠ 0 := fun e => hn (by simpa [e] using hab.symm)
  have hb : b ≠ 0 := fun e => hn (by simpa [e] using hab.symm)
  simp only [← hab, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

/-- The finite logarithmic convolution identity, with the floor in the inner cutoff. -/
theorem log_hyperbola (u v : ArithmeticFunction ℝ) (D : ℕ) :
    -(∑ d ∈ Ioc 0 D, (u*v) d * Real.log (d : ℝ)) =
      ∑ r ∈ Ioc 0 D, u r *
        (-(∑ j ∈ Ioc 0 (D/r), v j * Real.log (j : ℝ)) -
          Real.log (r : ℝ) * ∑ j ∈ Ioc 0 (D/r), v j) := by
  change -(∑ d ∈ Ioc 0 D, ((u*v).pmul ArithmeticFunction.log) d) = _
  rw [log_product_rule]
  simp only [ArithmeticFunction.add_apply, sum_add_distrib, sum_Ioc_mul_eq_sum_sum, pmul_apply, log_apply]
  rw [← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Dividing each coefficient by its index respects Dirichlet convolution. -/
theorem divide_convolution (u v U V : ArithmeticFunction ℝ)
    (hu : ∀ a, U a = u a / (a : ℝ)) (hv : ∀ b, V b = v b / (b : ℝ)) (n : ℕ) :
    (U * V) n = (u * v) n / (n : ℝ) := by
  simp only [mul_apply, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun ⟨a,b⟩ hp => ?_
  have hh : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  simp only [hu, hv, ← hh, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Removing the unrestricted Möbius kernel is ordinary divisor summation. -/
theorem mobius_factorization (f h g : ArithmeticFunction ℝ)
    (hh : ∀ r, h r = (∑ j ∈ r.divisors, f j * (j : ℝ)) / (r : ℝ))
    (hg : ∀ j, g j = (μ j : ℝ) / (j : ℝ)) : h * g = f := by
  let F : ArithmeticFunction ℝ := ⟨fun d => f d * (d : ℝ), by simp⟩
  have hh' : ∀ r, h r = (F * (ζ : ArithmeticFunction ℝ)) r / (r : ℝ) := by
    intro r
    rw [hh, coe_mul_zeta_apply]
    rfl
  have hconv : (F * (ζ : ArithmeticFunction ℝ)) * (μ : ArithmeticFunction ℝ) = F := by
    rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
  ext n
  rw [divide_convolution (F * (ζ : ArithmeticFunction ℝ)) (μ : ArithmeticFunction ℝ) h g
    hh' hg, hconv]
  change f n * (n : ℝ) / (n : ℝ) = f n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn)

/-- The kernel bracket uses the real quotient, not the logarithm of its integer floor. -/
theorem ramare_hyperbola (u v : ArithmeticFunction ℝ) (D : ℕ) :
    -(∑ d ∈ Ioc 0 D, (u*v) d * Real.log (d : ℝ)) =
      ∑ r ∈ Ioc 0 D, u r *
       ((∑ j ∈ Ioc 0 (D/r), v j * Real.log ((D : ℝ) / r / j)) -
        Real.log (D : ℝ) * ∑ j ∈ Ioc 0 (D/r), v j) := by
  rw [log_hyperbola]
  refine sum_congr rfl fun r hr => congrArg (u r * ·) ?_
  have hr' := mem_Ioc.mp hr
  have hd : D ≠ 0 := by omega
  rw [mul_sum, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_Ioc.mp hj
  rw [Real.log_div (div_ne_zero (Nat.cast_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr hr'.1.ne'))
       (Nat.cast_ne_zero.mpr hj'.1.ne'),
      Real.log_div (Nat.cast_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr hr'.1.ne')]
  ring

/-- The parent compares positive sums; their difference is the signed sum with no term at one. -/
theorem parity_difference (n D : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ d, f d = if d.Coprime n then (μ d : ℝ) / (d.totient : ℝ) else 0) :
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d ∧ cardFactors d % 2 = 1),
        Real.log (d : ℝ) / d.totient) -
      (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d ∧ cardFactors d % 2 = 0),
        Real.log (d : ℝ) / d.totient) =
      -(∑ d ∈ Ioc 0 D, f d * Real.log (d : ℝ)) := by
  rw [sum_filter, sum_filter, ← sum_sub_distrib, ← sum_neg_distrib]
  trans ∑ d ∈ Icc 2 D, -(f d * Real.log (d : ℝ))
  · apply sum_congr rfl
    intro d _
    rw [hf]
    by_cases hc : d.Coprime n <;> by_cases hs : Squarefree d
    · by_cases hp : cardFactors d % 2 = 0
      · have he : Even (cardFactors d) := Nat.even_iff.mpr hp
        have ho : cardFactors d % 2 ≠ 1 := by omega
        rw [if_neg (show ¬(d.Coprime n ∧ Squarefree d ∧ cardFactors d % 2 = 1) from
          fun h => ho h.2.2), if_pos ⟨hc, hs, hp⟩, if_pos hc, moebius_apply_of_squarefree hs,
          he.neg_one_pow, Int.cast_one]
        ring
      · have ho : cardFactors d % 2 = 1 := by omega
        have he : Odd (cardFactors d) := Nat.odd_iff.mpr ho
        rw [if_pos ⟨hc, hs, ho⟩, if_neg (show ¬(d.Coprime n ∧ Squarefree d ∧ cardFactors d % 2 = 0)
          from fun h => hp h.2.2), if_pos hc, moebius_apply_of_squarefree hs, he.neg_one_pow,
          Int.cast_neg, Int.cast_one]
        ring
    all_goals simp [hc, hs]
  · apply sum_subset
    · intro i hi
      have hh := mem_Icc.mp hi
      exact mem_Ioc.mpr ⟨by omega, hh.2⟩
    · intro i hi h
      have hi' := mem_Ioc.mp hi
      have hi1 : i = 1 := by
        simp only [mem_Icc, not_and] at h
        omega
      simp [hi1]

/-- The divisor sum in the inverse convolution is exactly a product over the
distinct primes. A prime dividing the modulus contributes one; all others
contribute a negative reciprocal, independently of their exponents. -/
theorem local_factor (n : ℕ) (F : ArithmeticFunction ℝ)
    (hF : ∀ d : ℕ, F d = if d.Coprime n then
      (μ d : ℝ) / (d.totient : ℝ) * (d : ℝ) else 0) :
    F * (ζ : ArithmeticFunction ℝ) =
      prodPrimeFactors (fun p : ℕ => if p ∣ n then (1:ℝ) else -1 / ((p:ℝ)-1)) := by
  have F1 : F 1 = 1 := by simp [hF]
  have hmul : F.IsMultiplicative := by
    apply IsMultiplicative.iff_ne_zero.mpr
    refine ⟨F1, ?_⟩
    intro a b _ _ hab
    by_cases h : a.Coprime n
    · by_cases j : b.Coprime n
      · rw [hF (a*b), if_pos (Nat.coprime_mul_iff_left.2 ⟨h,j⟩), hF a, if_pos h, hF b, if_pos j,
          Nat.totient_mul hab, Nat.cast_mul, Nat.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hab,
          Int.cast_mul]
        ring
      · have h' : ¬ (a*b).Coprime n := fun z => j (Nat.coprime_mul_iff_left.1 z).2
        rw [hF (a*b), if_neg h', hF b, if_neg j, mul_zero]
    · have h' : ¬ (a*b).Coprime n := fun z => h (Nat.coprime_mul_iff_left.1 z).1
      rw [hF (a*b), if_neg h', hF a, if_neg h, zero_mul]
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (hmul.mul isMultiplicative_zeta.natCast) _ (IsMultiplicative.prodPrimeFactors _)).2
  intro p k hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  cases k with
  | zero => simp [F1, prodPrimeFactors_apply]
  | succ k =>
    rw [prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp, prod_singleton]
    have hzero (i : ℕ) : F (p ^ (i+2)) = 0 := by
      rw [hF, moebius_apply_prime_pow hp (by omega), if_neg (by omega : i+2 ≠ 1)]
      simp
    have hsum : ∑ j ∈ range (k+1+1), F (p^j) = 1 + F p := by
      induction k with
      | zero => simp [sum_range_succ, F1]
      | succ k ih => rw [sum_range_succ, hzero, add_zero, ih]
    rw [hsum, hF, moebius_apply_prime hp, Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    simp only [hp.coprime_iff_not_dvd, Int.cast_neg, Int.cast_one]
    by_cases h : p ∣ n
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, if_false]
      have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      field_simp [ne_of_gt (sub_pos.mpr hp')]; ring

theorem masked_mul (n : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ d : ℕ, f d = if d.Coprime n then (μ d : ℝ)/d.totient else 0) :
    f.IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [hf], ?_⟩
  intro a b _ _ hab
  by_cases x : a.Coprime n
  · by_cases y : b.Coprime n
    · rw [hf (a*b), if_pos (Nat.coprime_mul_iff_left.2 ⟨x,y⟩), hf a, if_pos x, hf b, if_pos y,
        Nat.totient_mul hab, Nat.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hab,
        Int.cast_mul, div_mul_div_comm]
    · have z : ¬ (a*b).Coprime n := fun w => y (Nat.coprime_mul_iff_left.1 w).2
      rw [hf (a*b), if_neg z, hf b, if_neg y, mul_zero]
  · have z : ¬ (a*b).Coprime n := fun w => x (Nat.coprime_mul_iff_left.1 w).1
    rw [hf (a*b), if_neg z, hf a, if_neg x, zero_mul]

/-- Removing any set of prime factors of a modulus gives a nonnegative
geometric kernel. In combination with log_hyperbola this is the finite
intermediate-band convolution identity. -/
theorem remove_factors (q n : ℕ) (hd : q ∣ n) (base target : ArithmeticFunction ℝ)
    (hb : ∀ d : ℕ, base d = if d.Coprime q then (μ d : ℝ)/d.totient else 0)
    (ht : ∀ d : ℕ, target d = if d.Coprime n then (μ d : ℝ)/d.totient else 0) :
    ∃ c : ArithmeticFunction ℝ,
      (∀ r, r ≠ 0 → c r = (r.primeFactorsList.map (fun p : ℕ =>
        if p ∣ n ∧ ¬p ∣ q then 1/((p:ℝ)-1) else 0)).prod) ∧
      (∀ r, 0 ≤ c r) ∧ c*base = target := by
  let a := fun p : ℕ => if p ∣ n ∧ ¬p ∣ q then (1:ℝ)/((p:ℝ)-1) else 0
  let c : ArithmeticFunction ℝ := ⟨fun r => if r = 0 then 0 else (r.primeFactorsList.map a).prod, by simp⟩
  have hc (r : ℕ) (hr : r ≠ 0) : c r = (r.primeFactorsList.map a).prod := if_neg hr
  refine ⟨c, hc, ?_, ?_⟩
  · intro r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rw [hc r hr]
    apply List.prod_nonneg
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hp).one_lt.le
    dsimp [a]; split_ifs <;> positivity
  · have cm : c.IsMultiplicative := by
      apply IsMultiplicative.iff_ne_zero.mpr
      refine ⟨by simp [hc], ?_⟩
      intro x y hx hy _
      rw [hc _ (mul_ne_zero hx hy), hc _ hx, hc _ hy, ← List.prod_append, ← List.map_append]
      exact ((Nat.perm_primeFactorsList_mul hx hy).map a).prod_eq
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (cm.mul (masked_mul q base hb)) _
      (masked_mul n target ht)).2
    intro p k hp
    have cp (i : ℕ) : c (p^i) = a p ^ i := by
      rw [hc _ (pow_ne_zero _ hp.ne_zero), hp.primeFactorsList_pow]
      simp
    have bz (i : ℕ) : base (p^(i+2)) = 0 := by
      rw [hb, moebius_apply_prime_pow hp (by omega), if_neg (by omega : i+2 ≠ 1)]
      simp
    have tz (i : ℕ) : target (p^(i+2)) = 0 := by
      rw [ht, moebius_apply_prime_pow hp (by omega), if_neg (by omega : i+2 ≠ 1)]
      simp
    have bp : base p = if p ∣ q then 0 else -1/((p:ℝ)-1) := by
      simp only [hb, hp.coprime_iff_not_dvd, moebius_apply_prime hp, Nat.totient_prime hp,
        Nat.cast_sub hp.one_lt.le, Nat.cast_one, Int.cast_neg, Int.cast_one, ite_not]
    have tp : target p = if p ∣ n then 0 else -1/((p:ℝ)-1) := by
      simp only [ht, hp.coprime_iff_not_dvd, moebius_apply_prime hp, Nat.totient_prime hp,
        Nat.cast_sub hp.one_lt.le, Nat.cast_one, Int.cast_neg, Int.cast_one, ite_not]
    cases k with
    | zero => simp [cm, (masked_mul q base hb), (masked_mul n target ht)]
    | succ k =>
      have lin : (c*base) (p^(k+1)) = a p^(k+1) + a p^k * base p := by
        rw [mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j => c i * base j),
          Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
        simp only [show ∀ i, c (p^(k+1)/p^(i+1+1)) * base (p^(i+1+1)) = 0
          from fun i => by rw [bz, mul_zero], sum_const_zero, pow_zero, pow_one, Nat.div_one,
          show p^(k+1)/p = p^k by rw [pow_succ, Nat.mul_div_cancel _ hp.pos],
          cp, show base 1 = 1 from (masked_mul q base hb).map_one, mul_one, zero_add]
        ring
      rw [lin, bp]
      cases k with
      | zero =>
        simp only [zero_add, pow_one, pow_zero, one_mul, tp]
        by_cases x : p ∣ q
        · simp [a,x,x.trans hd]
        · by_cases y : p ∣ n <;> simp [a,x,y]; ring
      | succ k =>
        rw [tz]
        by_cases x : p ∣ q
        · simp [a,x]
        · by_cases y : p ∣ n <;> simp [a,x,y,pow_succ]; ring

private theorem fourth_le (n : ℕ) : (Nat.sqrt (Nat.sqrt n))^4 ≤ n := by
  calc _ = ((Nat.sqrt (Nat.sqrt n))^2)^2 := by rw [← Nat.pow_mul]
       _ ≤ (Nat.sqrt n)^2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) _
       _ ≤ n := Nat.sqrt_le' _

theorem lower {m : ℕ} (hm : 25000 < m) : 58 ≤ (Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) := by
  let k := Nat.sqrt (Nat.sqrt (2*m))
  have hk : 0 < k := by
    change 1 ≤ Nat.sqrt (Nat.sqrt (2*m))
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    omega
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le hk).mpr
  by_cases h : k ≤ 14
  · omega
  · have hc : 15^3 ≤ k^3 := Nat.pow_le_pow_left (by omega) _
    calc 58*58*k ≤ k^3*k := Nat.mul_le_mul_right _ (by omega)
         _ = k^4 := (Nat.pow_succ k 3).symm
         _ ≤ 2*m := fourth_le _

theorem sharp : (Nat.sqrt ((2*25313) / Nat.sqrt (Nat.sqrt (2*25313)))) = 58 := by
  change Nat.sqrt (50626 / Nat.sqrt (Nat.sqrt 50626)) = 58
  rw [(Nat.eq_sqrt.mpr (by decide : 225*225 ≤ 50626 ∧ 50626 < (225+1)*(225+1))).symm]
  rw [(Nat.eq_sqrt.mpr (by decide : 15*15 ≤ 225 ∧ 225 < (15+1)*(15+1))).symm]
  exact (Nat.eq_sqrt.mpr (by decide)).symm

theorem size_relation (m : ℕ) (hm : 0 < m) : (2*m)^3 < ((Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) + 1)^8 := by
  let n := 2*m
  let k := Nat.sqrt (Nat.sqrt n)
  have hn : 0 < n := by dsimp [n]; omega
  have hk : 0 < k := by
    change 1 ≤ Nat.sqrt (Nat.sqrt n)
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    omega
  have hdiv : n / k < ((Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) + 1)^2 := Nat.lt_succ_sqrt' _
  have hprod : n < ((Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) + 1)^2*k := (Nat.div_lt_iff_lt_mul hk).mp hdiv
  have hfour : n^4 < ((Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) + 1)^8 * k^4 := by
    simpa only [Nat.mul_pow, ← Nat.pow_mul] using
      (Nat.pow_lt_pow_left hprod (by decide : 4 ≠ 0))
  have hmul : n^3 * n < ((Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) + 1)^8 * n := by
    calc _ = n^4 := rfl
         _ < _ := hfour
         _ ≤ _ := Nat.mul_le_mul_left _ (fourth_le n)
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem minimizer_cutoff : (Nat.sqrt ((2*92537) / Nat.sqrt (Nat.sqrt (2*92537)))) = 96 := by
  change Nat.sqrt (185074 / Nat.sqrt (Nat.sqrt 185074)) = 96
  rw [(Nat.eq_sqrt.mpr (by decide : 430*430 ≤ 185074 ∧ 185074 < (430+1)*(430+1))).symm]
  rw [(Nat.eq_sqrt.mpr (by decide : 20*20 ≤ 430 ∧ 430 < (20+1)*(20+1))).symm]
  exact (Nat.eq_sqrt.mpr (by decide)).symm

theorem coverage (m : ℕ) :
    m ≤ 1000000000 ∨ (3000 ≤ (Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) ∧ (Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) < 1000000000) ∨ 1000000000 ≤ (Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))) := by
  by_cases hs : m ≤ 1000000000
  · exact Or.inl hs
  right
  by_cases hu : 1000000000 ≤ (Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m))))
  · exact Or.inr hu
  left
  refine ⟨?_, by omega⟩
  by_cases hl : 3000 ≤ (Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m))))
  · exact hl
  have hpow : 2000000000^3 ≤ (2*m)^3 := Nat.pow_le_pow_left (by omega) _
  have hupper : ((Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m))))+1)^8 ≤ 3000^8 := Nat.pow_le_pow_left (by omega) _
  have hc := size_relation m (by omega)
  omega


/-- Compile the two fixed parity tables once. Only coprimality with the
varying half-modulus is tested on each row. -/
theorem row_table (m X j : ℕ) (w : ℕ → ℕ) :
    ∑ d ∈ (Icc 2 X).filter (fun d : ℕ => d.Coprime (2*m) ∧ Squarefree d ∧ cardFactors d % 2 = j), w d =
    ∑ e ∈ ((Icc 2 X).filter (fun d : ℕ => d.Coprime 2 ∧ Squarefree d ∧ cardFactors d % 2 = j)).image
       (fun d => (d,w d)), if e.1.Coprime m then e.2 else 0 := by
  rw [sum_image (fun x _ y _ h => congrArg Prod.fst h)]
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [Nat.coprime_mul_iff_right]
  split_ifs <;> tauto

/-- A closed Boolean check on a consecutive list suffices for any index in it. -/
theorem from_checks (P : ℕ → Prop) [DecidablePred P] (l n i : ℕ)
    (h : ((List.range' l n).all (fun j => decide (P j))) = true) (hi : l ≤ i) (hi' : i < l+n) :
    P i :=
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hi,hi'⟩))

/-- Two dyadic comparisons enclose the real logarithmic weight. Integer division
is rounded down on the lower side and up on the upper side. -/
theorem weight_box {k C a b d : ℕ} (hd : 2 ≤ d)
    (hl : (a:ℝ) ≤ C*Real.log 2) (hu : (C:ℝ)*Real.log 2 ≤ b) :
    let bits := (d^k).log2
    ((a*bits / d.totient : ℕ) : ℝ) ≤ (k*C:ℕ)*(Real.log (d:ℝ)/d.totient) ∧
      (k*C:ℕ)*(Real.log (d:ℝ)/d.totient) ≤ ((b*(bits+1) / d.totient + 1 : ℕ) : ℝ) := by
  intro bits
  have hd0 : d ≠ 0 := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hn := pow_ne_zero k hd0
  have ht : 0 < d.totient := Nat.totient_pos.mpr (by omega)
  have htR : (0:ℝ) < d.totient := by exact_mod_cast ht
  have e1 : (2:ℕ)^bits ≤ d^k := (Nat.le_log2 hn).mp le_rfl
  have e2 : d^k < (2:ℕ)^(bits+1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  have l1 := Real.log_le_log (by positivity : (0:ℝ) < 2^bits)
    (show (2:ℝ)^bits ≤ (d:ℝ)^k by exact_mod_cast e1)
  have l2 := Real.log_le_log (pow_pos hdR k)
    (show (d:ℝ)^k ≤ (2:ℝ)^(bits+1) by exact_mod_cast e2.le)
  rw [Real.log_pow, Real.log_pow] at l1 l2
  push_cast at l2
  have i1 : (a*bits/d.totient)*d.totient ≤ a*bits := Nat.div_mul_le_self _ _
  have i2 : b*(bits+1) ≤ (b*(bits+1)/d.totient+1)*d.totient := by
    have h := (Nat.lt_mul_div_succ (b*(bits+1)) ht).le
    simpa only [Nat.mul_comm] using h
  have rt1 : ((a*bits / d.totient : ℕ):ℝ)*d.totient ≤ (a:ℝ)*bits := by exact_mod_cast i1
  have rt2 : (b:ℝ)*((bits:ℝ)+1) ≤ ((b*(bits+1)/d.totient+1 : ℕ):ℝ)*d.totient := by
    exact_mod_cast i2
  have c0 : (0:ℝ) ≤ C := Nat.cast_nonneg _
  rw [Nat.cast_mul, ← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ htR).2
    nlinarith only [rt1, mul_le_mul_of_nonneg_left l1 c0,
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) bits)]
  · apply (div_le_iff₀ htR).2
    nlinarith only [rt2, mul_le_mul_of_nonneg_left l2 c0,
      mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ (bits:ℝ)+1 by positivity)]

/-- A certificate can use the odd sum at the left endpoint and the even sum
at the right endpoint; both original sums have nonnegative weights. -/
theorem finite_box (m D L U k C a b : ℕ) (hL : L ≤ D) (hU : D ≤ U)
    (hscale : 0 < k*C) (hl : (a:ℝ) ≤ C*Real.log 2) (hu : (C:ℝ)*Real.log 2 ≤ b) :
    let row := fun X j => (Icc 2 X).filter (fun d : ℕ =>
      d.Coprime (2*m) ∧ Squarefree d ∧ cardFactors d % 2 = j)
    k*C + ∑ d ∈ row U 0, (b*((d^k).log2+1)/d.totient+1) <
        ∑ d ∈ row L 1, a*(d^k).log2/d.totient →
    1 + ∑ d ∈ row D 0, Real.log (d:ℝ)/d.totient <
        ∑ d ∈ row D 1, Real.log (d:ℝ)/d.totient := by
  intro row hn
  have incl {x y j : ℕ} (h : x ≤ y) : row x j ⊆ row y j := by
    intro d hd
    obtain ⟨hd, hp⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans h⟩, hp⟩
  have low : ∑ d ∈ row L 1, ((a*(d^k).log2/d.totient : ℕ):ℝ) ≤
      ∑ d ∈ row D 1, (k*C:ℕ)*(Real.log (d:ℝ)/d.totient) := by
    refine le_trans (sum_le_sum fun d hd => (weight_box (k:=k)
      (mem_Icc.mp (mem_filter.mp hd).1).1 hl hu).1) ?_
    apply sum_le_sum_of_subset_of_nonneg (incl hL)
    intro i hi _
    have hi' := (mem_Icc.mp (mem_filter.mp hi).1).1
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ i by omega))) (Nat.cast_nonneg _))
  have high : ∑ d ∈ row D 0, (k*C:ℕ)*(Real.log (d:ℝ)/d.totient) ≤
      ∑ d ∈ row U 0, ((b*((d^k).log2+1)/d.totient+1 : ℕ):ℝ) := by
    refine le_trans (sum_le_sum fun d hd => (weight_box (k:=k)
      (mem_Icc.mp (mem_filter.mp hd).1).1 hl hu).2) ?_
    exact sum_le_sum_of_subset_of_nonneg (incl hU) (fun _ _ _ => Nat.cast_nonneg _)
  have h' : ((k*C:ℕ):ℝ) + ∑ d ∈ row U 0, ((b*((d^k).log2+1)/d.totient+1 : ℕ):ℝ) <
      ∑ d ∈ row L 1, ((a*(d^k).log2/d.totient : ℕ):ℝ) := by exact_mod_cast hn
  rw [← mul_sum] at low high
  apply (mul_lt_mul_iff_right₀ (show (0:ℝ) < (k*C:ℕ) by exact_mod_cast hscale)).mp
  rw [mul_add, mul_one]
  linarith only [low, high, h']

/- This entire starting block is proved in the kernel, including the downward
jump to cutoff 58 at the fourth-power boundary. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem initial_block (m : ℕ) (hm : 25000 < m) (hm' : m ≤ 26000) :
    let D := Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))
    let row := fun X j => (Icc 2 X).filter (fun d : ℕ =>
      d.Coprime (2*m) ∧ Squarefree d ∧ cardFactors d % 2 = j)
    1 + ∑ d ∈ row D 0, Real.log (d:ℝ)/d.totient <
        ∑ d ∈ row D 1, Real.log (d:ℝ)/d.totient := by
  intro D row
  have hk : 14 ≤ Nat.sqrt (Nat.sqrt (2*m)) := by
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    omega
  have hD : D ≤ 60 := by
    change Nat.sqrt _ ≤ 60
    have hdiv : (2*m) / Nat.sqrt (Nat.sqrt (2*m)) < 61*61 := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      omega
    have hlt := Nat.sqrt_lt.mpr hdiv
    omega
  apply finite_box m D 58 60 64 1000 693 694 (lower hm) hD (by decide)
    (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_gt_d9]) (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_lt_d9])
  rw [row_table, row_table]
  let ev : Finset (ℕ × ℕ) := {(15,21775), (21,16310), (33,11209), (35,9514), (39,9803), (51,7895), (55,6437), (57,7210)}
  let od : Finset (ℕ × ℕ) := {(3,34996), (5,25641), (7,20674), (11,15315), (13,13629), (17,11304), (19,10433), (23,9103), (29,7672), (31,7322), (37,6410), (41,5925), (43,5725), (47,5348), (53,4877)}
  have e0 : ((Icc 2 60).filter (fun d : ℕ => d.Coprime 2 ∧ Squarefree d ∧ cardFactors d % 2 = 0)).image
       (fun d => (d,694*((d^64).log2+1)/d.totient+1)) = ev := by decide +kernel
  have e1 : ((Icc 2 58).filter (fun d : ℕ => d.Coprime 2 ∧ Squarefree d ∧ cardFactors d % 2 = 1)).image
       (fun d => (d,693*(d^64).log2/d.totient)) = od := by decide +kernel
  rw [e0, e1]
  let P := fun j : ℕ => 64000 + (∑ e ∈ ev, if e.1.Coprime j then e.2 else 0) <
      ∑ e ∈ od, if e.1.Coprime j then e.2 else 0
  change P m
  by_cases hc25501 : m < 25501
  · by_cases hc25251 : m < 25251
    · by_cases hc25126 : m < 25126
      · exact from_checks P 25001 125 _ (by decide +kernel) (by omega) (by omega)
      · exact from_checks P 25126 125 _ (by decide +kernel) (by omega) (by omega)
    · by_cases hc25376 : m < 25376
      · exact from_checks P 25251 125 _ (by decide +kernel) (by omega) (by omega)
      · exact from_checks P 25376 125 _ (by decide +kernel) (by omega) (by omega)
  · by_cases hc25751 : m < 25751
    · by_cases hc25626 : m < 25626
      · exact from_checks P 25501 125 _ (by decide +kernel) (by omega) (by omega)
      · exact from_checks P 25626 125 _ (by decide +kernel) (by omega) (by omega)
    · by_cases hc25876 : m < 25876
      · exact from_checks P 25751 125 _ (by decide +kernel) (by omega) (by omega)
      · exact from_checks P 25876 125 _ (by decide +kernel) (by omega) (by omega)

set_option maxRecDepth 20000 in
theorem at_scan_minimum :
    let m := 92537
    let D := Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))
    let row := fun X j => (Icc 2 X).filter (fun d : ℕ =>
      d.Coprime (2*m) ∧ Squarefree d ∧ cardFactors d % 2 = j)
    1 + ∑ d ∈ row D 0, Real.log (d:ℝ)/d.totient <
        ∑ d ∈ row D 1, Real.log (d:ℝ)/d.totient := by
  dsimp only
  rw [minimizer_cutoff]
  apply finite_box 92537 96 96 96 64 1000 693 694 le_rfl le_rfl (by decide)
    (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_gt_d9]) (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_lt_d9])
  decide +kernel


/-- Verify outward-rounded prefix bounds by induction. Only the local
increment is tested at each index, never a rounded real logarithm. -/
theorem prefix_by_steps (lo hi : ℕ → ℤ) (h0 : lo 0 = 0 ∧ hi 0 = 0)
    (hsteps : ∀ i : Fin 687,
      (lo (i.val+1) - lo i.val) * (i.val+1 : ℕ) ≤ 1000000 * μ (i.val+1) ∧
      1000000 * μ (i.val+1) ≤ (hi (i.val+1) - hi i.val) * (i.val+1 : ℕ) ∧
      4 * ((i.val:ℤ)+1) * (lo i.val)^2 ≤ 9000000000000 ∧
      4 * ((i.val:ℤ)+1) * (hi i.val)^2 ≤ 9000000000000) (k : ℕ) (hk : k < 687) :
    4*((k:ℚ)+1)*(∑ d ∈ Ioc 0 k, (μ d : ℚ)/(d:ℚ))^2 ≤ 9 := by
  let A := fun j : ℕ => ∑ d ∈ Ioc 0 j, (μ d : ℚ)/(d:ℚ)
  have enclosure (j : ℕ) (hj : j ≤ 687) :
      (lo j : ℚ) ≤ 1000000*A j ∧ 1000000*A j ≤ (hi j : ℚ) := by
    induction j with
    | zero => simp [A, h0.1, h0.2]
    | succ j ih =>
      obtain ⟨l,u⟩ := ih (by omega)
      obtain ⟨sl,su,_⟩ := hsteps ⟨j,by omega⟩
      have P : (0:ℚ) < (j+1:ℕ) := by positivity
      have l' : (lo (j+1):ℚ) - lo j ≤ 1000000 * (μ (j+1):ℚ) / (j+1:ℕ) :=
        (le_div_iff₀ P).2 (by exact_mod_cast sl)
      have u' : 1000000 * (μ (j+1):ℚ) / (j+1:ℕ) ≤ (hi (j+1):ℚ) - hi j :=
        (div_le_iff₀ P).2 (by exact_mod_cast su)
      have hrec : A (j+1) = A j + (μ (j+1):ℚ)/(j+1:ℕ) := by
        apply Finset.sum_Ioc_succ_top
        exact Nat.zero_le _
      rw [hrec, mul_add, ← mul_div_assoc]
      exact ⟨by linarith only [l,l'], by linarith only [u,u']⟩
  obtain ⟨l,u⟩ := enclosure k hk.le
  obtain ⟨_,_,bl,bu⟩ := hsteps ⟨k,hk⟩
  have p : 0 ≤ (4:ℚ)*((k:ℚ)+1) := by positivity
  change 4*((k:ℚ)+1)*(A k)^2 ≤ 9
  by_cases hz : 0 ≤ 1000000*A k
  · have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz u 2) p
    have hb : (4:ℚ)*((k:ℚ)+1)*(hi k:ℚ)^2 ≤ 9000000000000 := by exact_mod_cast bu
    nlinarith only [hsq,hb]
  · have hz' : 0 ≤ -(1000000*A k) := by linarith
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz' (neg_le_neg l) 2) p
    have hb : (4:ℚ)*((k:ℚ)+1)*(lo k:ℚ)^2 ≤ 9000000000000 := by exact_mod_cast bl
    nlinarith only [hsq,hb]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem prefix_short (k : ℕ) (hk : k < 687) :
    4*((k:ℚ)+1)*(∑ d ∈ Ioc 0 k, (μ d : ℚ)/(d:ℚ))^2 ≤ 9 := by
  let tab : Array (ℤ × ℤ) := ([(0,0),(1000000,1000000),(500000,500000),(166666,166667),(166666,166667),(-33334,-33333),
    (133332,133334),(-9526,-9523),(-9526,-9523),(-9526,-9523),(90474,90477),(-436,-432),
    (-436,-432),(-77360,-77355),(-5932,-5926),(60734,60741),(60734,60741),(1910,1918),
    (1910,1918),(-50722,-50713),(-50722,-50713),(-3103,-3093),(42351,42362),(-1128,-1116),
    (-1128,-1116),(-1128,-1116),(37333,37346),(37333,37346),(37333,37346),(2850,2864),
    (-30484,-30469),(-62743,-62727),(-62743,-62727),(-32440,-32423),(-3029,-3011),(25542,25561),
    (25542,25561),(-1486,-1466),(24829,24850),(50470,50492),(50470,50492),(26079,26102),
    (2269,2293),(-20987,-20962),(-20987,-20962),(-20987,-20962),(752,778),(-20525,-20498),
    (-20525,-20498),(-20525,-20498),(-20525,-20498),(-918,-890),(-918,-890),(-19786,-19757),
    (-19786,-19757),(-1605,-1575),(-1605,-1575),(15938,15969),(33179,33211),(16229,16262),
    (16229,16262),(-165,-131),(15964,15999),(15964,15999),(15964,15999),(31348,31384),
    (16196,16233),(1270,1308),(1270,1308),(15762,15801),(1476,1516),(-12609,-12568),
    (-12609,-12568),(-26308,-26266),(-12795,-12752),(-12795,-12752),(-12795,-12752),(192,236),
    (-12629,-12584),(-25288,-25242),(-25288,-25242),(-25288,-25242),(-13093,-13046),(-25142,-25094),
    (-25142,-25094),(-13378,-13329),(-1751,-1701),(9743,9794),(9743,9794),(-1493,-1441),
    (-1493,-1441),(9496,9549),(9496,9549),(20248,20302),(30886,30941),(41412,41468),
    (41412,41468),(31102,31159),(31102,31159),(31102,31159),(31102,31159),(21201,21259),
    (11397,11456),(1688,1748),(1688,1748),(-7836,-7775),(1597,1659),(-7749,-7686),
    (-7749,-7686),(-16924,-16860),(-26015,-25950),(-17006,-16940),(-17006,-16940),(-25856,-25789),
    (-34628,-34560),(-25933,-25864),(-25933,-25864),(-25933,-25864),(-17459,-17389),(-9056,-8985),
    (-9056,-8985),(-9056,-8985),(-860,-788),(7270,7343),(7270,7343),(7270,7343),
    (7270,7343),(-605,-531),(-605,-531),(7146,7221),(-547,-471),(-8181,-8104),
    (-8181,-8104),(-663,-585),(6799,6878),(6799,6878),(6799,6878),(-501,-421),
    (-7748,-7667),(-14943,-14861),(-14943,-14861),(-7851,-7768),(-809,-725),(6184,6269),
    (6184,6269),(13080,13166),(19929,20016),(19929,20016),(19929,20016),(13217,13305),
    (13217,13305),(6594,6683),(6594,6683),(6594,6683),(100,190),(6551,6642),
    (6551,6642),(181,273),(6510,6603),(12799,12893),(12799,12893),(19010,19105),
    (19010,19105),(12875,12971),(12875,12971),(6814,6911),(12838,12936),(6849,6948),
    (6849,6948),(6849,6948),(966,1066),(966,1066),(966,1066),(-4815,-4714),
    (-10563,-10461),(-10563,-10461),(-10563,-10461),(-4914,-4811),(703,807),(-4884,-4779),
    (-4884,-4779),(-10409,-10303),(-15904,-15797),(-10440,-10332),(-10440,-10332),(-5035,-4926),
    (-10412,-10302),(-5065,-4954),(-5065,-4954),(-5065,-4954),(-10329,-10217),(-15565,-15452),
    (-15565,-15452),(-20747,-20633),(-15593,-15478),(-20722,-20606),(-20722,-20606),(-25799,-25682),
    (-25799,-25682),(-30825,-30707),(-30825,-30707),(-25850,-25731),(-20900,-20780),(-15974,-15853),
    (-15974,-15853),(-11096,-10974),(-6242,-6119),(-6242,-6119),(-6242,-6119),(-1458,-1334),
    (3303,3428),(-1437,-1311),(-1437,-1311),(3257,3384),(7929,8057),(12580,12709),
    (12580,12709),(17188,17318),(21775,21906),(26341,26473),(26341,26473),(30865,30998),
    (26360,26494),(21875,22010),(21875,22010),(21875,22010),(26299,26435),(21893,22030),
    (21893,22030),(17526,17664),(13178,13317),(8848,8988),(8848,8988),(4556,4697),
    (4556,4697),(8811,8953),(8811,8953),(13030,13173),(8828,8972),(4643,4788),
    (4643,4788),(493,639),(493,639),(493,639),(493,639),(493,639),
    (-3573,-3426),(475,623),(475,623),(4491,4640),(4491,4640),(506,656),
    (506,656),(4458,4609),(8395,8547),(4473,4626),(4473,4626),(581,735),
    (-3295,-3140),(566,722),(566,722),(566,722),(4382,4539),(579,737),
    (579,737),(4352,4511),(592,752),(4337,4498),(4337,4498),(619,781),
    (619,781),(-3072,-2909),(-3072,-2909),(-6736,-6572),(-3087,-2922),(-3087,-2922),
    (-3087,-2922),(-6698,-6532),(-3101,-2934),(-3101,-2934),(-3101,-2934),(-6660,-6492),
    (-10207,-10038),(-13741,-13571),(-13741,-13571),(-17250,-17079),(-20747,-20575),(-17263,-17090),
    (-17263,-17090),(-17263,-17090),(-20712,-20538),(-17276,-17101),(-17276,-17101),(-20689,-20513),
    (-20689,-20513),(-17300,-17123),(-17300,-17123),(-17300,-17123),(-13945,-13767),(-10601,-10422),
    (-10601,-10422),(-7279,-7099),(-3968,-3787),(-668,-486),(-668,-486),(2610,2793),
    (2610,2793),(-648,-464),(-648,-464),(2588,2773),(-638,-452),(-3854,-3667),
    (-3854,-3667),(-7049,-6861),(-3865,-3676),(-3865,-3676),(-3865,-3676),(-7020,-6830),
    (-10165,-9974),(-7031,-6839),(-7031,-6839),(-3916,-3723),(-7022,-6828),(-3927,-3732),
    (-3927,-3732),(-3927,-3732),(-860,-664),(2198,2395),(2198,2395),(5237,5435),
    (8267,8466),(5245,5445),(5245,5445),(5245,5445),(8239,8440),(11224,11426),
    (11224,11426),(8256,8459),(8256,8459),(11205,11409),(11205,11409),(14137,14342),
    (14137,14342),(14137,14342),(14137,14342),(11238,11444),(14128,14335),(11246,11454),
    (11246,11454),(8380,8589),(8380,8589),(8380,8589),(8380,8589),(5547,5757),
    (2722,2933),(5538,5750),(5538,5750),(2736,2949),(5529,5743),(2743,2958),
    (2743,2958),(2743,2958),(5505,5721),(5505,5721),(5505,5721),(8244,8461),
    (5511,5729),(2786,3005),(2786,3005),(2786,3005),(83,303),(2778,2999),
    (2778,2999),(97,319),(-2577,-2354),(-2577,-2354),(-2577,-2354),(75,299),
    (75,299),(-2564,-2339),(-2564,-2339),(60,286),(2677,2904),(66,294),
    (66,294),(-2532,-2303),(58,288),(58,288),(58,288),(-2513,-2282),
    (51,283),(2608,2841),(2608,2841),(5152,5386),(7690,7925),(10221,10457),
    (10221,10457),(7702,7939),(10214,10452),(7707,7946),(7707,7946),(5213,5453),
    (2725,2966),(5206,5448),(5206,5448),(5206,5448),(2742,2985),(5199,5443),
    (5199,5443),(2754,2999),(314,560),(2747,2994),(2747,2994),(5168,5416),
    (5168,5416),(7577,7826),(7577,7826),(9975,10225),(7582,7833),(5195,5447),
    (5195,5447),(2819,3072),(5188,5442),(5188,5442),(5188,5442),(5188,5442),
    (2840,3095),(5181,5437),(5181,5437),(2849,3106),(523,781),(-1798,-1539),
    (-1798,-1539),(-4108,-3848),(-6413,-6152),(-8712,-8450),(-8712,-8450),(-6424,-6161),
    (-8708,-8444),(-10986,-10721),(-10986,-10721),(-10986,-10721),(-13249,-12983),(-15507,-15240),
    (-15507,-15240),(-13260,-12992),(-11018,-10749),(-8781,-8511),(-8781,-8511),(-11009,-10738),
    (-11009,-10738),(-8792,-8520),(-8792,-8520),(-6585,-6312),(-4383,-4109),(-6581,-6306),
    (-6581,-6306),(-8770,-8494),(-6587,-6310),(-6587,-6310),(-6587,-6310),(-8757,-8479),
    (-6593,-6314),(-8753,-8473),(-8753,-8473),(-10904,-10623),(-8759,-8477),(-10901,-10618),
    (-10901,-10618),(-8769,-8485),(-10897,-10612),(-8774,-8488),(-8774,-8488),(-6660,-6373),
    (-8770,-8482),(-8770,-8482),(-8770,-8482),(-8770,-8482),(-6678,-6389),(-8766,-8476),
    (-8766,-8476),(-6687,-6396),(-4613,-4321),(-6684,-6391),(-6684,-6391),(-4623,-4329),
    (-4623,-4329),(-6677,-6382),(-6677,-6382),(-4633,-4337),(-4633,-4337),(-6670,-6373),
    (-6670,-6373),(-4642,-4344),(-6667,-6368),(-6667,-6368),(-6667,-6368),(-4655,-4355),
    (-6664,-6363),(-8669,-8367),(-8669,-8367),(-6673,-6370),(-4681,-4377),(-6670,-6365),
    (-6670,-6365),(-4690,-4384),(-6667,-6360),(-6667,-6360),(-6667,-6360),(-8632,-8324),
    (-6672,-6363),(-4716,-4406),(-4716,-4406),(-4716,-4406),(-2771,-2460),(-830,-518),
    (-830,-518),(1104,1417),(-827,-513),(1099,1414),(1099,1414),(-821,-505),
    (-821,-505),(-2734,-2417),(-2734,-2417),(-2734,-2417),(-833,-515),(1064,1383),
    (1064,1383),(1064,1383),(-823,-503),(-823,-503),(-823,-503),(1053,1374),
    (-820,-498),(1049,1372),(1049,1372),(2911,3235),(4769,5094),(4769,5094),
    (4769,5094),(2920,3246),(4765,5092),(6606,6934),(6606,6934),(8440,8769),
    (10271,10601),(8442,8773),(8442,8773),(8442,8773),(8442,8773),(10256,10588),
    (10256,10588),(12064,12397),(13869,14203),(12067,12402),(12067,12402),(10271,10607),
    (10271,10607),(12059,12396),(12059,12396),(10276,10614),(12055,12394),(10278,10618),
    (10278,10618),(12047,12388),(13813,14155),(13813,14155),(13813,14155),(12055,12398),
    (13809,14153),(12057,12402),(12057,12402),(13802,14148),(12059,12406),(12059,12406),
    (12059,12406),(10325,10673),(10325,10673),(12052,12401),(12052,12401),(13773,14123),
    (12054,12405),(13769,14121),(13769,14121),(13769,14121),(15475,15828),(13771,14125),
    (13771,14125),(15468,15823),(13773,14129),(15465,15822),(15465,15822),(13778,14136),
    (13778,14136),(12097,12456),(12097,12456),(13772,14132),(12099,12460),(10429,10791),
    (10429,10791),(8765,9128),(7103,7467),(7103,7467),(7103,7467),(7103,7467),
    (5452,5817),(3804,4170),(3804,4170),(2161,2528),(521,889),(2157,2526),
    (2157,2526),(525,895),(2153,2524),(526,898),(526,898),(-1095,-722),
    (-2714,-2340),(-4330,-3955),(-4330,-3955),(-4330,-3955),(-2723,-2347),(-1118,-741),
    (-1118,-741),(-1118,-741),(479,857),(-1116,-737),(-1116,-737),(473,853),
    (473,853),(-1112,-731),(-1112,-731),(467,849),(2044,2427),(3618,4002),
    (3618,4002),(3618,4002),(2050,2435),(2050,2435),(2050,2435),(489,875),
    (-1069,-682),(-2625,-2237),(-2625,-2237),(-4176,-3787),(-5724,-5334),(-7270,-6879),
    (-7270,-6879),(-5730,-5338),(-5730,-5338),(-7267,-6874),(-7267,-6874),(-8799,-8405),
    (-10329,-9934),(-8803,-8407),(-8803,-8407),(-8803,-8407),(-10323,-9926),(-11841,-11443),
    (-11841,-11443),(-13354,-12955),(-11844,-11444),(-13353,-12952),(-13353,-12952),(-14857,-14455),
    (-14857,-14455),(-13358,-12955),(-13358,-12955),(-11864,-11460),(-13357,-12952),(-11867,-11461),
    (-11867,-11461),(-13353,-12946),(-11870,-11462),(-11870,-11462),(-11870,-11462),(-13348,-12939),
    (-14823,-14413),(-13351,-12940),(-13351,-12940),(-11883,-11471),(-13350,-12937),(-14815,-14401),
    (-14815,-14401),(-13356,-12941),(-13356,-12941),(-11901,-11485)] : List (ℤ×ℤ)).toArray
  let lo := fun (j : ℕ) => (tab.getD j (0,0)).1
  let hi := fun (j : ℕ) => (tab.getD j (0,0)).2
  apply prefix_by_steps lo hi _ _ k hk
  · decide +kernel
  · intro i
    let P := fun j : ℕ =>
      (lo (j+1) - lo j) * (j+1 : ℕ) ≤ 1000000 * μ (j+1) ∧
      1000000 * μ (j+1) ≤ (hi (j+1) - hi j) * (j+1 : ℕ) ∧
      4 * ((j:ℤ)+1) * (lo j)^2 ≤ 9000000000000 ∧
      4 * ((j:ℤ)+1) * (hi j)^2 ≤ 9000000000000
    change P i.val
    by_cases hc343 : i.val < 343
    · by_cases hc171 : i.val < 171
      · by_cases hc85 : i.val < 85
        · by_cases hc42 : i.val < 42
          · by_cases hc21 : i.val < 21
            · exact from_checks P 0 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 21 21 _ (by decide +kernel) (by omega) (by omega)
          · by_cases hc63 : i.val < 63
            · exact from_checks P 42 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 63 22 _ (by decide +kernel) (by omega) (by omega)
        · by_cases hc128 : i.val < 128
          · by_cases hc106 : i.val < 106
            · exact from_checks P 85 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 106 22 _ (by decide +kernel) (by omega) (by omega)
          · by_cases hc149 : i.val < 149
            · exact from_checks P 128 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 149 22 _ (by decide +kernel) (by omega) (by omega)
      · by_cases hc257 : i.val < 257
        · by_cases hc214 : i.val < 214
          · by_cases hc192 : i.val < 192
            · exact from_checks P 171 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 192 22 _ (by decide +kernel) (by omega) (by omega)
          · by_cases hc235 : i.val < 235
            · exact from_checks P 214 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 235 22 _ (by decide +kernel) (by omega) (by omega)
        · by_cases hc300 : i.val < 300
          · by_cases hc278 : i.val < 278
            · exact from_checks P 257 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 278 22 _ (by decide +kernel) (by omega) (by omega)
          · by_cases hc321 : i.val < 321
            · exact from_checks P 300 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 321 22 _ (by decide +kernel) (by omega) (by omega)
    · by_cases hc515 : i.val < 515
      · by_cases hc429 : i.val < 429
        · by_cases hc386 : i.val < 386
          · by_cases hc364 : i.val < 364
            · exact from_checks P 343 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 364 22 _ (by decide +kernel) (by omega) (by omega)
          · by_cases hc407 : i.val < 407
            · exact from_checks P 386 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 407 22 _ (by decide +kernel) (by omega) (by omega)
        · by_cases hc472 : i.val < 472
          · by_cases hc450 : i.val < 450
            · exact from_checks P 429 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 450 22 _ (by decide +kernel) (by omega) (by omega)
          · by_cases hc493 : i.val < 493
            · exact from_checks P 472 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 493 22 _ (by decide +kernel) (by omega) (by omega)
      · by_cases hc601 : i.val < 601
        · by_cases hc558 : i.val < 558
          · by_cases hc536 : i.val < 536
            · exact from_checks P 515 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 536 22 _ (by decide +kernel) (by omega) (by omega)
          · by_cases hc579 : i.val < 579
            · exact from_checks P 558 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 579 22 _ (by decide +kernel) (by omega) (by omega)
        · by_cases hc644 : i.val < 644
          · by_cases hc622 : i.val < 622
            · exact from_checks P 601 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 622 22 _ (by decide +kernel) (by omega) (by omega)
          · by_cases hc665 : i.val < 665
            · exact from_checks P 644 21 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 665 22 _ (by decide +kernel) (by omega) (by omega)


theorem short_A (y : ℝ) (hy : 1 ≤ y) (hy' : y < 687) :
    |∑ d ∈ Ioc 0 ⌊y⌋₊, (μ d : ℝ) / (d : ℝ)| ≤ 3 / (2 * Real.sqrt y) := by
  have hy0 : 0 ≤ y := by linarith
  have hy1 : 0 < Real.sqrt y := Real.sqrt_pos.2 (by linarith)
  have hk : ⌊y⌋₊ < 687 := Nat.floor_lt hy0 |>.2 (by exact_mod_cast hy')
  have hh : (4:ℝ) * ((⌊y⌋₊:ℝ) + 1) *
       (∑ d ∈ Ioc 0 ⌊y⌋₊, (μ d : ℝ) / (d : ℝ))^2 ≤ 9 := by
    exact_mod_cast prefix_short ⌊y⌋₊ hk
  have hb := Nat.lt_floor_add_one y
  have ht : 4*y*(∑ d ∈ Ioc 0 ⌊y⌋₊, (μ d : ℝ) / (d : ℝ))^2 ≤ 9 :=
    (mul_le_mul_of_nonneg_right (by linarith : 4*y ≤ 4*((⌊y⌋₊:ℝ)+1)) (sq_nonneg _)).trans hh
  apply (le_div_iff₀ (by positivity)).2
  have hs : (|∑ d ∈ Ioc 0 ⌊y⌋₊, (μ d : ℝ)/(d:ℝ)| *(2*Real.sqrt y))^2 ≤ 3^2 := by
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hy0]
    nlinarith only [ht]
  nlinarith only [hs, abs_nonneg (∑ d ∈ Ioc 0 ⌊y⌋₊, (μ d : ℝ)/(d:ℝ))]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem block_26001 (m : ℕ) (hm : 26001 ≤ m) (hm' : m ≤ 30000) :
    let D := Nat.sqrt ((2*m)/Nat.sqrt (Nat.sqrt (2*m)))
    let row := fun X j => (Icc 2 X).filter (fun d : ℕ =>
      d.Coprime (2*m) ∧ Squarefree d ∧ cardFactors d % 2 = j)
    1 + ∑ d ∈ row D 0, Real.log (d:ℝ)/d.totient <
        ∑ d ∈ row D 1, Real.log (d:ℝ)/d.totient := by
  intro D row
  have klo : 15 ≤ Nat.sqrt (Nat.sqrt (2*m)) := by
    apply Nat.le_sqrt.mpr; apply Nat.le_sqrt.mpr; omega
  have khi : Nat.sqrt (Nat.sqrt (2*m)) < 16 := by
    apply Nat.sqrt_lt.mpr; apply Nat.sqrt_lt.mpr; omega
  have lo : 58 ≤ D := by
    apply Nat.le_sqrt.mpr; apply (Nat.le_div_iff_mul_le (by omega : 0 < Nat.sqrt (Nat.sqrt (2*m)))).2
    omega
  have hi : D ≤ 63 := by
    have hdiv : (2*m) / Nat.sqrt (Nat.sqrt (2*m)) < 64*64 := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2; omega
    have hlt := Nat.sqrt_lt.mpr hdiv; omega
  apply finite_box m D 58 63 64 1000 693 694 lo hi (by decide)
    (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_gt_d9])
    (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_lt_d9])
  rw [row_table, row_table]
  let ev : Finset (ℕ × ℕ) := {(15,21775), (21,16310), (33,11209), (35,9514), (39,9803), (51,7895), (55,6437), (57,7210)}
  let od : Finset (ℕ × ℕ) := {(3,34996), (5,25641), (7,20674), (11,15315), (13,13629), (17,11304), (19,10433), (23,9103), (29,7672), (31,7322), (37,6410), (41,5925), (43,5725), (47,5348), (53,4877)}
  have e0 : ((Icc 2 63).filter (fun d : ℕ => d.Coprime 2 ∧ Squarefree d ∧ cardFactors d % 2 = 0)).image
       (fun d => (d,694*((d^64).log2+1)/d.totient+1)) = ev := by decide +kernel
  have e1 : ((Icc 2 58).filter (fun d : ℕ => d.Coprime 2 ∧ Squarefree d ∧ cardFactors d % 2 = 1)).image
       (fun d => (d,693*(d^64).log2/d.totient)) = od := by decide +kernel
  rw [e0, e1]
  let P := fun j : ℕ => 64000 + (∑ e ∈ ev, if e.1.Coprime j then e.2 else 0) <
      ∑ e ∈ od, if e.1.Coprime j then e.2 else 0
  change P m
  by_cases cut28001 : m < 28001
  · by_cases cut27001 : m < 27001
    · by_cases cut26501 : m < 26501
      · by_cases cut26251 : m < 26251
        · by_cases cut26126 : m < 26126
          · exact from_checks P 26001 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 26126 125 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut26376 : m < 26376
          · exact from_checks P 26251 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 26376 125 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut26751 : m < 26751
        · by_cases cut26626 : m < 26626
          · exact from_checks P 26501 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 26626 125 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut26876 : m < 26876
          · exact from_checks P 26751 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 26876 125 _ (by decide +kernel) (by omega) (by omega)
    · by_cases cut27501 : m < 27501
      · by_cases cut27251 : m < 27251
        · by_cases cut27126 : m < 27126
          · exact from_checks P 27001 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 27126 125 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut27376 : m < 27376
          · exact from_checks P 27251 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 27376 125 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut27751 : m < 27751
        · by_cases cut27626 : m < 27626
          · exact from_checks P 27501 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 27626 125 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut27876 : m < 27876
          · exact from_checks P 27751 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 27876 125 _ (by decide +kernel) (by omega) (by omega)
  · by_cases cut29001 : m < 29001
    · by_cases cut28501 : m < 28501
      · by_cases cut28251 : m < 28251
        · by_cases cut28126 : m < 28126
          · exact from_checks P 28001 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 28126 125 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut28376 : m < 28376
          · exact from_checks P 28251 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 28376 125 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut28751 : m < 28751
        · by_cases cut28626 : m < 28626
          · exact from_checks P 28501 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 28626 125 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut28876 : m < 28876
          · exact from_checks P 28751 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 28876 125 _ (by decide +kernel) (by omega) (by omega)
    · by_cases cut29501 : m < 29501
      · by_cases cut29251 : m < 29251
        · by_cases cut29126 : m < 29126
          · exact from_checks P 29001 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 29126 125 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut29376 : m < 29376
          · exact from_checks P 29251 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 29376 125 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut29751 : m < 29751
        · by_cases cut29626 : m < 29626
          · exact from_checks P 29501 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 29626 125 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut29876 : m < 29876
          · exact from_checks P 29751 125 _ (by decide +kernel) (by omega) (by omega)
          · exact from_checks P 29876 125 _ (by decide +kernel) (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem block_30001 (m : ℕ) (hm : 30001 ≤ m) (hm' : m ≤ 35000) :
    let D := Nat.sqrt ((2*m)/Nat.sqrt (Nat.sqrt (2*m)))
    let row := fun X j => (Icc 2 X).filter (fun d : ℕ =>
      d.Coprime (2*m) ∧ Squarefree d ∧ cardFactors d % 2 = j)
    1 + ∑ d ∈ row D 0, Real.log (d:ℝ)/d.totient <
        ∑ d ∈ row D 1, Real.log (d:ℝ)/d.totient := by
  intro D row
  have klo : 15 ≤ Nat.sqrt (Nat.sqrt (2*m)) := by
    apply Nat.le_sqrt.mpr; apply Nat.le_sqrt.mpr; omega
  have khi : Nat.sqrt (Nat.sqrt (2*m)) < 17 := by
    apply Nat.sqrt_lt.mpr; apply Nat.sqrt_lt.mpr; omega
  have lo : 61 ≤ D := by
    apply Nat.le_sqrt.mpr; apply (Nat.le_div_iff_mul_le (by omega : 0 < Nat.sqrt (Nat.sqrt (2*m)))).2
    omega
  have hi : D ≤ 68 := by
    have hdiv : (2*m) / Nat.sqrt (Nat.sqrt (2*m)) < 69*69 := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2; omega
    have hlt := Nat.sqrt_lt.mpr hdiv; omega
  apply finite_box m D 61 68 64 1000 693 694 lo hi (by decide)
    (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_gt_d9])
    (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_lt_d9])
  rw [row_table, row_table]
  let ev : Finset (ℕ × ℕ) := {(15,21775), (21,16310), (33,11209), (35,9514), (39,9803), (51,7895), (55,6437), (57,7210), (65,5581)}
  let od : Finset (ℕ × ℕ) := {(3,34996), (5,25641), (7,20674), (11,15315), (13,13629), (17,11304), (19,10433), (23,9103), (29,7672), (31,7322), (37,6410), (41,5925), (43,5725), (47,5348), (53,4877), (59,4492), (61,4377)}
  have e0 : ((Icc 2 68).filter (fun d : ℕ => d.Coprime 2 ∧ Squarefree d ∧ cardFactors d % 2 = 0)).image
       (fun d => (d,694*((d^64).log2+1)/d.totient+1)) = ev := by decide +kernel
  have e1 : ((Icc 2 61).filter (fun d : ℕ => d.Coprime 2 ∧ Squarefree d ∧ cardFactors d % 2 = 1)).image
       (fun d => (d,693*(d^64).log2/d.totient)) = od := by decide +kernel
  rw [e0, e1]
  let P := fun j : ℕ => 64000 + (∑ e ∈ ev, if e.1.Coprime j then e.2 else 0) <
      ∑ e ∈ od, if e.1.Coprime j then e.2 else 0
  change P m
  by_cases cut32501 : m < 32501
  · by_cases cut31251 : m < 31251
    · by_cases cut30626 : m < 30626
      · by_cases cut30313 : m < 30313
        · by_cases cut30157 : m < 30157
          · by_cases cut30079 : m < 30079
            · exact from_checks P 30001 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 30079 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut30235 : m < 30235
            · exact from_checks P 30157 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 30235 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut30469 : m < 30469
          · by_cases cut30391 : m < 30391
            · exact from_checks P 30313 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 30391 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut30547 : m < 30547
            · exact from_checks P 30469 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 30547 79 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut30938 : m < 30938
        · by_cases cut30782 : m < 30782
          · by_cases cut30704 : m < 30704
            · exact from_checks P 30626 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 30704 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut30860 : m < 30860
            · exact from_checks P 30782 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 30860 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut31094 : m < 31094
          · by_cases cut31016 : m < 31016
            · exact from_checks P 30938 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 31016 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut31172 : m < 31172
            · exact from_checks P 31094 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 31172 79 _ (by decide +kernel) (by omega) (by omega)
    · by_cases cut31876 : m < 31876
      · by_cases cut31563 : m < 31563
        · by_cases cut31407 : m < 31407
          · by_cases cut31329 : m < 31329
            · exact from_checks P 31251 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 31329 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut31485 : m < 31485
            · exact from_checks P 31407 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 31485 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut31719 : m < 31719
          · by_cases cut31641 : m < 31641
            · exact from_checks P 31563 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 31641 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut31797 : m < 31797
            · exact from_checks P 31719 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 31797 79 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut32188 : m < 32188
        · by_cases cut32032 : m < 32032
          · by_cases cut31954 : m < 31954
            · exact from_checks P 31876 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 31954 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut32110 : m < 32110
            · exact from_checks P 32032 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 32110 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut32344 : m < 32344
          · by_cases cut32266 : m < 32266
            · exact from_checks P 32188 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 32266 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut32422 : m < 32422
            · exact from_checks P 32344 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 32422 79 _ (by decide +kernel) (by omega) (by omega)
  · by_cases cut33751 : m < 33751
    · by_cases cut33126 : m < 33126
      · by_cases cut32813 : m < 32813
        · by_cases cut32657 : m < 32657
          · by_cases cut32579 : m < 32579
            · exact from_checks P 32501 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 32579 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut32735 : m < 32735
            · exact from_checks P 32657 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 32735 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut32969 : m < 32969
          · by_cases cut32891 : m < 32891
            · exact from_checks P 32813 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 32891 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut33047 : m < 33047
            · exact from_checks P 32969 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 33047 79 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut33438 : m < 33438
        · by_cases cut33282 : m < 33282
          · by_cases cut33204 : m < 33204
            · exact from_checks P 33126 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 33204 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut33360 : m < 33360
            · exact from_checks P 33282 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 33360 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut33594 : m < 33594
          · by_cases cut33516 : m < 33516
            · exact from_checks P 33438 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 33516 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut33672 : m < 33672
            · exact from_checks P 33594 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 33672 79 _ (by decide +kernel) (by omega) (by omega)
    · by_cases cut34376 : m < 34376
      · by_cases cut34063 : m < 34063
        · by_cases cut33907 : m < 33907
          · by_cases cut33829 : m < 33829
            · exact from_checks P 33751 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 33829 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut33985 : m < 33985
            · exact from_checks P 33907 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 33985 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut34219 : m < 34219
          · by_cases cut34141 : m < 34141
            · exact from_checks P 34063 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 34141 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut34297 : m < 34297
            · exact from_checks P 34219 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 34297 79 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut34688 : m < 34688
        · by_cases cut34532 : m < 34532
          · by_cases cut34454 : m < 34454
            · exact from_checks P 34376 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 34454 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut34610 : m < 34610
            · exact from_checks P 34532 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 34610 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut34844 : m < 34844
          · by_cases cut34766 : m < 34766
            · exact from_checks P 34688 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 34766 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut34922 : m < 34922
            · exact from_checks P 34844 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 34922 79 _ (by decide +kernel) (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem block_35001 (m : ℕ) (hm : 35001 ≤ m) (hm' : m ≤ 40000) :
    let D := Nat.sqrt ((2*m)/Nat.sqrt (Nat.sqrt (2*m)))
    let row := fun X j => (Icc 2 X).filter (fun d : ℕ =>
      d.Coprime (2*m) ∧ Squarefree d ∧ cardFactors d % 2 = j)
    1 + ∑ d ∈ row D 0, Real.log (d:ℝ)/d.totient <
        ∑ d ∈ row D 1, Real.log (d:ℝ)/d.totient := by
  intro D row
  have klo : 16 ≤ Nat.sqrt (Nat.sqrt (2*m)) := by
    apply Nat.le_sqrt.mpr; apply Nat.le_sqrt.mpr; omega
  have khi : Nat.sqrt (Nat.sqrt (2*m)) < 17 := by
    apply Nat.sqrt_lt.mpr; apply Nat.sqrt_lt.mpr; omega
  have lo : 64 ≤ D := by
    apply Nat.le_sqrt.mpr; apply (Nat.le_div_iff_mul_le (by omega : 0 < Nat.sqrt (Nat.sqrt (2*m)))).2
    omega
  have hi : D ≤ 74 := by
    have hdiv : (2*m) / Nat.sqrt (Nat.sqrt (2*m)) < 75*75 := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2; omega
    have hlt := Nat.sqrt_lt.mpr hdiv; omega
  apply finite_box m D 64 74 64 1000 693 694 lo hi (by decide)
    (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_gt_d9])
    (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_lt_d9])
  rw [row_table, row_table]
  let ev : Finset (ℕ × ℕ) := {(15,21775), (21,16310), (33,11209), (35,9514), (39,9803), (51,7895), (55,6437), (57,7210), (65,5581), (69,6168)}
  let od : Finset (ℕ × ℕ) := {(3,34996), (5,25641), (7,20674), (11,15315), (13,13629), (17,11304), (19,10433), (23,9103), (29,7672), (31,7322), (37,6410), (41,5925), (43,5725), (47,5348), (53,4877), (59,4492), (61,4377)}
  have e0 : ((Icc 2 74).filter (fun d : ℕ => d.Coprime 2 ∧ Squarefree d ∧ cardFactors d % 2 = 0)).image
       (fun d => (d,694*((d^64).log2+1)/d.totient+1)) = ev := by decide +kernel
  have e1 : ((Icc 2 64).filter (fun d : ℕ => d.Coprime 2 ∧ Squarefree d ∧ cardFactors d % 2 = 1)).image
       (fun d => (d,693*(d^64).log2/d.totient)) = od := by decide +kernel
  rw [e0, e1]
  let P := fun j : ℕ => 64000 + (∑ e ∈ ev, if e.1.Coprime j then e.2 else 0) <
      ∑ e ∈ od, if e.1.Coprime j then e.2 else 0
  change P m
  by_cases cut37501 : m < 37501
  · by_cases cut36251 : m < 36251
    · by_cases cut35626 : m < 35626
      · by_cases cut35313 : m < 35313
        · by_cases cut35157 : m < 35157
          · by_cases cut35079 : m < 35079
            · exact from_checks P 35001 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 35079 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut35235 : m < 35235
            · exact from_checks P 35157 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 35235 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut35469 : m < 35469
          · by_cases cut35391 : m < 35391
            · exact from_checks P 35313 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 35391 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut35547 : m < 35547
            · exact from_checks P 35469 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 35547 79 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut35938 : m < 35938
        · by_cases cut35782 : m < 35782
          · by_cases cut35704 : m < 35704
            · exact from_checks P 35626 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 35704 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut35860 : m < 35860
            · exact from_checks P 35782 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 35860 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut36094 : m < 36094
          · by_cases cut36016 : m < 36016
            · exact from_checks P 35938 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 36016 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut36172 : m < 36172
            · exact from_checks P 36094 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 36172 79 _ (by decide +kernel) (by omega) (by omega)
    · by_cases cut36876 : m < 36876
      · by_cases cut36563 : m < 36563
        · by_cases cut36407 : m < 36407
          · by_cases cut36329 : m < 36329
            · exact from_checks P 36251 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 36329 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut36485 : m < 36485
            · exact from_checks P 36407 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 36485 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut36719 : m < 36719
          · by_cases cut36641 : m < 36641
            · exact from_checks P 36563 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 36641 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut36797 : m < 36797
            · exact from_checks P 36719 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 36797 79 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut37188 : m < 37188
        · by_cases cut37032 : m < 37032
          · by_cases cut36954 : m < 36954
            · exact from_checks P 36876 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 36954 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut37110 : m < 37110
            · exact from_checks P 37032 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 37110 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut37344 : m < 37344
          · by_cases cut37266 : m < 37266
            · exact from_checks P 37188 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 37266 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut37422 : m < 37422
            · exact from_checks P 37344 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 37422 79 _ (by decide +kernel) (by omega) (by omega)
  · by_cases cut38751 : m < 38751
    · by_cases cut38126 : m < 38126
      · by_cases cut37813 : m < 37813
        · by_cases cut37657 : m < 37657
          · by_cases cut37579 : m < 37579
            · exact from_checks P 37501 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 37579 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut37735 : m < 37735
            · exact from_checks P 37657 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 37735 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut37969 : m < 37969
          · by_cases cut37891 : m < 37891
            · exact from_checks P 37813 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 37891 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut38047 : m < 38047
            · exact from_checks P 37969 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 38047 79 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut38438 : m < 38438
        · by_cases cut38282 : m < 38282
          · by_cases cut38204 : m < 38204
            · exact from_checks P 38126 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 38204 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut38360 : m < 38360
            · exact from_checks P 38282 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 38360 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut38594 : m < 38594
          · by_cases cut38516 : m < 38516
            · exact from_checks P 38438 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 38516 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut38672 : m < 38672
            · exact from_checks P 38594 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 38672 79 _ (by decide +kernel) (by omega) (by omega)
    · by_cases cut39376 : m < 39376
      · by_cases cut39063 : m < 39063
        · by_cases cut38907 : m < 38907
          · by_cases cut38829 : m < 38829
            · exact from_checks P 38751 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 38829 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut38985 : m < 38985
            · exact from_checks P 38907 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 38985 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut39219 : m < 39219
          · by_cases cut39141 : m < 39141
            · exact from_checks P 39063 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 39141 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut39297 : m < 39297
            · exact from_checks P 39219 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 39297 79 _ (by decide +kernel) (by omega) (by omega)
      · by_cases cut39688 : m < 39688
        · by_cases cut39532 : m < 39532
          · by_cases cut39454 : m < 39454
            · exact from_checks P 39376 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 39454 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut39610 : m < 39610
            · exact from_checks P 39532 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 39610 78 _ (by decide +kernel) (by omega) (by omega)
        · by_cases cut39844 : m < 39844
          · by_cases cut39766 : m < 39766
            · exact from_checks P 39688 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 39766 78 _ (by decide +kernel) (by omega) (by omega)
          · by_cases cut39922 : m < 39922
            · exact from_checks P 39844 78 _ (by decide +kernel) (by omega) (by omega)
            · exact from_checks P 39922 79 _ (by decide +kernel) (by omega) (by omega)

/-- The unrestricted ordinary-sum clauses of Ramaré (2015), Theorem 1.2. -/
def H1 : Prop := ∀ y : ℝ, 687 ≤ y →
  |∑ d ∈ Ioc 0 ⌊y⌋₊, (μ d : ℝ)/(d:ℝ)| * Real.log y ≤
    (if 96955 ≤ y then (1:ℝ)/69 else if 24270 ≤ y then 1/40 else if 3470 ≤ y then 1/25 else 1/12)

/-- The unrestricted logarithmically smoothed clauses of Theorem 1.5. -/
def H2 : Prop := ∀ y : ℝ, 1 ≤ y →
  |(∑ d ∈ Ioc 0 ⌊y⌋₊, ((μ d : ℝ)/(d:ℝ))*Real.log (y/d)) - 1| * Real.log y ≤
    (if 3155 ≤ y then (1:ℝ)/389 else if 16 ≤ y then 203/10000 else 213/1000)

/-- Remaining bounded, integer-only certificate. The cutoff bounds put a
finite upper limit on both indices. There are no real logarithms here. -/
def H3 : Prop := ∀ m : ℕ, 40000 < m → 2*m < 10^24 →
  let D := Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))
  let row := fun X j => (Icc 2 X).filter (fun d : ℕ =>
      d.Coprime (2*m) ∧ Squarefree d ∧ cardFactors d % 2 = j)
  58 ≤ D → D < 1000000000 →
    262144*10000000000 + ∑ d ∈ row D 0, (6931471808*((d^262144).log2+1)/d.totient+1) <
      ∑ d ∈ row D 1, 6931471803*(d^262144).log2/d.totient

/-- Three finite Euler-product bounds. Only individual prime powers occur
in the local factors; neither parity sum nor logarithmic convolution occurs. -/
def H4 : Prop := ∀ m D : ℕ, 0 < m → 1000000000 ≤ D → (2*m)^3 < (D+1)^8 →
  let M := D.factorial
  let w := fun (p i : ℕ) => if i = 0 then (1:ℝ) else
    (if p ∣ 2*m then (1:ℝ) else -1/((p:ℝ)-1))/(p:ℝ)^i
  let E := fun (v : ℕ → ℕ → ℝ) => ∏ p ∈ M.primeFactors, ∑ i ∈ range (M.factorization p+1), v p i
  131/100 < E w ∧ E (fun p i => |w p i|) ≤ (217/100)*E w ∧
    E (fun p i => |w p i| * Real.sqrt ((p:ℝ)^i)) ≤ (98/5*Real.exp (Real.log D/12))*E w

/-- One majorant for all three regions of the logarithmic convolution. -/
theorem scalar_majorant {t z e : ℝ} (ht : 0 < t)
    (he : (11 ≤ z ∧ e ≤ (1/389+t/69)/z) ∨
      e ≤ (2+3*t/2)*Real.exp (-z/2)) :
    e ≤ 3*((1/389)/t+1/69) + Real.exp ((t-z)/2) *
      (((1/389+t/69)/11)*Real.exp (-t/3) + (2+3*t/2)*Real.exp (-t/2)) := by
  let b : ℝ := 1/389+t/69
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hcore : (0:ℝ) ≤ 3*((1/389)/t+1/69) := by positivity
  have hlarge : 0 ≤ Real.exp ((t-z)/2) * ((1/389+t/69)/11*Real.exp (-t/3)) := by positivity
  have hsmall : 0 ≤ Real.exp ((t-z)/2) * ((2+3*t/2)*Real.exp (-t/2)) := by positivity
  rw [mul_add (Real.exp ((t-z)/2))]
  rcases he with ⟨hz,he⟩ | he
  · by_cases h : t ≤ 3*z
    · have f := div_le_div_of_nonneg_left hb (show 0 < t/3 by positivity)
        (show t/3 ≤ z by linarith)
      have eqn : b/(t/3) = 3*((1/389)/t+1/69) := by dsimp [b]; field_simp [ht.ne']
      rw [eqn] at f
      exact (he.trans f).trans (le_add_of_nonneg_right (add_nonneg hlarge hsmall))
    · have f := div_le_div_of_nonneg_left hb (show (0:ℝ) < 11 by norm_num) hz
      have hpos : 0 ≤ (t-z)/2 + (-t/3) := by linarith
      have fac : 1 ≤ Real.exp ((t-z)/2)*Real.exp (-t/3) := by
        rw [← Real.exp_add]; exact Real.one_le_exp hpos
      have hmul := mul_le_mul_of_nonneg_left fac (div_nonneg hb (by norm_num : (0:ℝ) ≤ 11))
      dsimp [b] at f hmul
      nlinarith only [he, f, hmul, hcore, hsmall]
  · have ex : Real.exp ((t-z)/2)*Real.exp (-t/2) = Real.exp (-z/2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← ex] at he
    nlinarith only [he,hcore,hlarge]

/-- An affine function times a decaying exponential decreases from the stated
endpoint. The tangent-line bound for the exponential suffices. -/
theorem decay_endpoint {x y c t b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    (hb : 0 ≤ b) (ht : b ≤ t) (hcb : 1 ≤ c*b) :
    (x+y*t)*Real.exp (-(c*t)) ≤ (x+y*b)*Real.exp (-(c*b)) := by
  have hz : 0 ≤ t-b := by linarith
  have hp : 0 ≤ x+y*b := by positivity
  have hlin : x+y*t ≤ (x+y*b)*(1+c*(t-b)) := by
    nlinarith only [mul_nonneg (mul_nonneg hc.le hx) hz, mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hcb)) hz]
  have hexp := Real.add_one_le_exp (c*(t-b))
  have hle : x+y*t ≤ (x+y*b)*Real.exp (c*(t-b)) :=
    hlin.trans (mul_le_mul_of_nonneg_left (by linarith only [hexp] : 1+c*(t-b) ≤ _) hp)
  have prod := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(c*t))).le
  rw [mul_assoc, ← Real.exp_add, show c*(t-b)+-(c*t) = -(c*b) by ring] at prod
  exact prod

theorem combined_constant {D : ℕ} (hD : 1000000000 ≤ D) :
    let t := Real.log (D:ℝ)
    (11/5)*(3*((1/389)/t+1/69)) + 20*Real.exp (t/12) *
      (((1/389+t/69)/11)*Real.exp (-t/3) + (2+3*t/2)*Real.exp (-t/2)) < 2/9 := by
  intro t
  let b := Real.log 1000000000
  have be : b = 9*Real.log 10 := by
    change Real.log (1000000000:ℝ) = _
    rw [show (1000000000:ℝ) = 10^9 by norm_num, Real.log_pow]
    norm_num
  have b0 : 20 ≤ b := by rw [be, Real.log_ten_eq]; linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]
  have b1 : b ≤ 21 := by rw [be, Real.log_ten_eq]; linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have tb : b ≤ t := Real.log_le_log (by norm_num) (by exact_mod_cast hD)
  have b4 : (170:ℝ) ≤ Real.exp (b/4) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : 4 ≠ 0)).mp
    rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ)*(b/4)=b by push_cast; ring, Real.exp_log (by norm_num : (0:ℝ)<1000000000)]
    norm_num
  have b12 : (5500:ℝ) ≤ Real.exp (5*b/12) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : 12 ≠ 0)).mp
    rw [← Real.exp_nat_mul, show ((12:ℕ):ℝ)*(5*b/12) = ((5:ℕ):ℝ)*b by push_cast; ring, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<1000000000)]
    norm_num
  have m1 := decay_endpoint (x:=(1:ℝ)/389) (y:=(1:ℝ)/69) (c:=(1:ℝ)/4) (by norm_num)
    (by norm_num) (by norm_num) (by linarith : 0 ≤ b) tb (by linarith)
  have m2 := decay_endpoint (x:=(2:ℝ)) (y:=(3:ℝ)/2) (c:=(5:ℝ)/12) (by norm_num)
    (by norm_num) (by norm_num) (by linarith : 0 ≤ b) tb (by linarith)
  have inv4 : Real.exp (-(1/4*b)) ≤ (1:ℝ)/170 := by
    rw [Real.exp_neg, show (1:ℝ)/4*b = b/4 by ring, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) b4
  have inv12 : Real.exp (-(5/12*b)) ≤ (1:ℝ)/5500 := by
    rw [Real.exp_neg, show (5:ℝ)/12*b = 5*b/12 by ring, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) b12
  have u1 := mul_le_mul inv4 (by linarith only [b1] :
    1/389+(1:ℝ)/69*b ≤ 1/389+21/69)
    (by linarith : 0 ≤ 1/389+(1:ℝ)/69*b) (by norm_num)
  have u2 := mul_le_mul inv12 (by linarith only [b1] : 2+(3:ℝ)/2*b ≤ 2+3*21/2)
    (by linarith : 0 ≤ 2+(3:ℝ)/2*b) (by norm_num)
  have core := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/389)
    (by norm_num : (0:ℝ) < 20) (b0.trans tb)
  have e1 : Real.exp (t/12)*Real.exp (-t/3) = Real.exp (-(1/4*t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (t/12)*Real.exp (-t/2) = Real.exp (-(5/12*t)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ = 11/5*(3*((1/389)/t+1/69)) +
        (20/11)*((1/389+(1/69)*t)*Real.exp (-(1/4*t))) +
        20*((2+(3/2)*t)*Real.exp (-(5/12*t))) := by rw [← e1,← e2]; ring
    _ < _ := by nlinarith only [core,m1,m2,u1,u2]


theorem log_floor_two {y : ℝ} (k : ℕ) (hy : (2:ℝ)^k ≤ y) :
    (k:ℝ)*Real.log 2 ≤ Real.log y := by
  simpa only [Real.log_pow] using Real.log_le_log (by positivity : (0:ℝ) < 2^k) hy

theorem small_weight_div {c C B L y : ℝ} (hy : 0 < y) (hlog : 0 < Real.log y)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hB : Real.sqrt y ≤ B) (hL : L ≤ Real.log y)
    (hw : c*B ≤ C*L) : c/Real.log y ≤ C/Real.sqrt y := by
  apply (div_le_div_iff₀ hlog (Real.sqrt_pos.2 hy)).2
  exact (mul_le_mul_of_nonneg_left hB hc).trans (hw.trans (mul_le_mul_of_nonneg_left hL hC))

theorem coefficient_regions (t y : ℝ) (ht : 0 ≤ t) (hy : 1 ≤ y) :
    let A := if y < 687 then 3/(2*Real.sqrt y) else
      (if 96955 ≤ y then (1:ℝ)/69 else if 24270 ≤ y then 1/40 else if 3470 ≤ y then 1/25 else 1/12) / Real.log y
    let V := if y < 2 then 1 else
      (if 3155 ≤ y then (1:ℝ)/389 else if 16 ≤ y then 203/10000 else 213/1000) / Real.log y
    (11 ≤ Real.log y ∧ V+t*A ≤ (1/389+t/69)/Real.log y) ∨
      V+t*A ≤ (2+3*t/2)*Real.exp (-(Real.log y)/2) := by
  intro A V
  have pos : 0 < y := by linarith
  have sy := Real.sqrt_pos.mpr pos
  by_cases top : 96955 ≤ y
  · left
    have q := log_floor_two 16 (by norm_num; linarith : (2:ℝ)^16 ≤ y)
    constructor
    · norm_num only [Nat.cast_ofNat] at q
      linarith [Real.log_two_gt_d9]
    · dsimp [A,V]
      rw [if_neg (show ¬y < 2 by linarith), if_neg (show ¬y < 687 by linarith),
          if_pos (show 3155 ≤ y by linarith), if_pos top]
      apply le_of_eq; ring
  · right
    have logBound (k : ℕ) (c : ℝ) (h : (2:ℝ)^k ≤ y) (hc : c ≤ (k:ℝ)*Real.log 2) :
        c ≤ Real.log y := hc.trans (log_floor_two k h)
    have rootBound (b : ℝ) (hb : 0 ≤ b) (h : y ≤ b^2) : Real.sqrt y ≤ b :=
      (Real.sqrt_le_left hb).2 h
    have a : A ≤ (3/2)/Real.sqrt y := by
      dsimp [A]
      by_cases h : y < 687
      · rw [if_pos h]; apply le_of_eq; ring
      rw [if_neg h,if_neg top]
      have ly : 0 < Real.log y := Real.log_pos (by linarith)
      by_cases high : 24270 ≤ y
      · rw [if_pos high]
        apply small_weight_div pos ly (by norm_num) (by norm_num) (rootBound 312 (by norm_num) (by linarith)) (L:=9)
        · apply logBound 14 9 (by norm_num; linarith); norm_num; linarith [Real.log_two_gt_d9]
        · norm_num
      rw [if_neg high]
      by_cases mid : 3470 ≤ y
      · rw [if_pos mid]
        apply small_weight_div pos ly (by norm_num) (by norm_num) (rootBound 156 (by norm_num) (by linarith)) (L:=7)
        · apply logBound 11 7 (by norm_num; linarith); norm_num; linarith [Real.log_two_gt_d9]
        · norm_num
      · rw [if_neg mid]
        apply small_weight_div pos ly (by norm_num) (by norm_num) (rootBound 59 (by norm_num) (by linarith)) (L:=6)
        · apply logBound 9 6 (by norm_num; linarith); norm_num; linarith [Real.log_two_gt_d9]
        · norm_num
    have v : V ≤ 2/Real.sqrt y := by
      dsimp [V]
      by_cases h : y < 2
      · rw [if_pos h, one_le_div sy]; exact rootBound 2 (by norm_num) (by linarith)
      rw [if_neg h]
      have ly := Real.log_pos (by linarith : 1 < y)
      by_cases high : 3155 ≤ y
      · rw [if_pos high]
        apply small_weight_div pos ly (by norm_num) (by norm_num) (rootBound 312 (by norm_num) (by linarith)) (L:=2)
        · apply logBound 4 2 (by norm_num; linarith); norm_num; linarith [Real.log_two_gt_d9]
        · norm_num
      rw [if_neg high]
      by_cases mid : 16 ≤ y
      · rw [if_pos mid]
        apply small_weight_div pos ly (by norm_num) (by norm_num) (rootBound 57 (by norm_num) (by linarith)) (L:=2)
        · apply logBound 4 2 (by norm_num; linarith); norm_num; linarith [Real.log_two_gt_d9]
        · norm_num
      · rw [if_neg mid]
        apply small_weight_div pos ly (by norm_num) (by norm_num) (rootBound 4 (by norm_num) (by linarith)) (L:=1/2)
        · apply logBound 1 (1/2) (by norm_num; linarith); norm_num; linarith [Real.log_two_gt_d9]
        · norm_num
    calc V+t*A ≤ 2/Real.sqrt y + t*((3/2)/Real.sqrt y) := add_le_add v (mul_le_mul_of_nonneg_left a ht)
         _ = (2+3*t/2)*Real.exp (-(Real.log y)/2) := by
           rw [neg_div, Real.exp_neg, ← Real.log_sqrt pos.le, Real.exp_log sy]
           ring

theorem moment_envelope (h : ℕ → ℝ) (D : ℕ) (hD : 1000000000 ≤ D) :
    let t := Real.log (D:ℝ)
    let H := ∑ r ∈ Ioc 0 D, h r
    let A := fun y : ℝ => if y < 687 then 3/(2*Real.sqrt y) else
      (if 96955 ≤ y then (1:ℝ)/69 else if 24270 ≤ y then 1/40 else if 3470 ≤ y then 1/25 else 1/12) / Real.log y
    let V := fun y : ℝ => if y < 2 then 1 else
      (if 3155 ≤ y then (1:ℝ)/389 else if 16 ≤ y then 203/10000 else 213/1000) / Real.log y
    13/10 < H → (∑ r ∈ Ioc 0 D, |h r|) ≤ (11/5)*H →
    (∑ r ∈ Ioc 0 D, |h r| *Real.sqrt r) ≤ (20*Real.exp (t/12))*H →
    1 + ∑ r ∈ Ioc 0 D, |h r| *(V ((D:ℝ)/r) + t*A ((D:ℝ)/r)) < H := by
  intro t H A V h0 h1 h2
  let u : ℝ := 3*((1/389)/t+1/69)
  let w : ℝ := ((1/389+t/69)/11)*Real.exp (-t/3) + (2+3*t/2)*Real.exp (-t/2)
  have dt : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have ht : 0 < t := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have scal (r : ℕ) (hr : r ∈ Ioc 0 D) : V ((D:ℝ)/r) + t*A ((D:ℝ)/r) ≤ u+Real.sqrt r*w := by
    have hr' := mem_Ioc.mp hr
    have rp : (0:ℝ) < r := by exact_mod_cast hr'.1
    have hy := (one_le_div rp).mpr (show (r:ℝ) ≤ D by exact_mod_cast hr'.2)
    have ee : Real.exp ((t-Real.log ((D:ℝ)/r))/2) = Real.sqrt r := by
      rw [Real.log_div dt.ne' rp.ne',show t-(Real.log D-Real.log r) = Real.log r by dsimp [t]; ring,
        ← Real.log_sqrt rp.le,Real.exp_log (Real.sqrt_pos.2 rp)]
    have e := scalar_majorant ht (coefficient_regions t ((D:ℝ)/r) ht.le hy)
    simpa only [ee] using e
  have aggregate : (∑ r ∈ Ioc 0 D, |h r| *(V ((D:ℝ)/r)+t*A ((D:ℝ)/r))) ≤
      H*((11/5)*u+20*Real.exp (t/12)*w) := by
    calc _ ≤ ∑ r ∈ Ioc 0 D, |h r| *(u+Real.sqrt r*w) :=
               sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (scal r hr) (abs_nonneg _)
         _ = (∑ r ∈ Ioc 0 D, |h r|)*u + (∑ r ∈ Ioc 0 D, |h r| *Real.sqrt r)*w := by
               simp only [mul_add, ← mul_assoc, sum_add_distrib, sum_mul]
         _ ≤ ((11/5)*H)*u + ((20*Real.exp (t/12))*H)*w :=
               add_le_add (mul_le_mul_of_nonneg_right h1 hu) (mul_le_mul_of_nonneg_right h2 hw)
         _ = _ := by ring
  have c := mul_lt_mul_of_pos_left (combined_constant hD) (by linarith : 0 < H)
  change H*((11/5)*u+20*Real.exp (t/12)*w) < H*(2/9) at c
  linarith only [aggregate,c,h0]

/-- Every positive index up to the cutoff occurs among the divisors of its
factorial. Controlling the omitted divisors needs just the square-root moment. -/
theorem box_moments (h : ℕ → ℝ) (D : ℕ) (hD : 1000000000 ≤ D) :
    let W := D.factorial.divisors
    let K := ∑ r ∈ W, h r
    let I := Ioc 0 D
    let H := ∑ r ∈ I, h r
    let t := Real.log (D:ℝ)
    131/100 < K → (∑ r ∈ W, |h r|) ≤ (217/100)*K →
    (∑ r ∈ W, |h r| * Real.sqrt r) ≤ (98/5*Real.exp (t/12))*K →
    13/10 < H ∧ (∑ r ∈ I, |h r|) ≤ (11/5)*H ∧
      (∑ r ∈ I, |h r| * Real.sqrt r) ≤ (20*Real.exp (t/12))*H := by
  intro W K I H t h0 h1 h2
  have dt : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have sd := Real.sqrt_pos.mpr dt
  have e := Real.exp_pos (t/12)
  have ek : 0 < K := by linarith
  have incl : I ⊆ W := by
    intro i hi
    obtain ⟨hi0,hiD⟩ := mem_Ioc.mp hi
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hi0 hiD, Nat.factorial_ne_zero _⟩
  have cutoff : 5000 ≤ Real.exp (5*t/12) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : 12 ≠ 0)).mp
    rw [← Real.exp_nat_mul, show ((12:ℕ):ℝ)*(5*t/12) = ((5:ℕ):ℝ)*t by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log dt]
    calc (5000:ℝ)^12 ≤ 1000000000^5 := by norm_num
         _ ≤ (D:ℝ)^5 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hD) _
  have expSum : Real.exp (5*t/12)*Real.exp (t/12) = Real.sqrt D := by
    rw [← Real.exp_add,show 5*t/12+t/12 = t/2 by ring, ← Real.log_sqrt dt.le,Real.exp_log sd]
  have bound := mul_le_mul_of_nonneg_right cutoff e.le
  rw [expSum] at bound
  have delta : (∑ r ∈ W \ I, h r) = K-H := by
    have both : (∑ r ∈ W \ I, h r) + H = K := sum_sdiff incl
    linarith only [both]
  have tail : (K-H)*Real.sqrt D ≤ (98/5*Real.exp (t/12))*K := by
    rw [← delta, sum_mul]
    calc _ ≤ ∑ r ∈ W \ I, |h r| * Real.sqrt r := by
               refine sum_le_sum fun r hr => ?_
               have q := mem_sdiff.mp hr
               have rp : 0 < r := Nat.pos_of_mem_divisors q.1
               have rd : D ≤ r := by
                 by_contra! contra
                 exact q.2 (mem_Ioc.mpr ⟨rp,contra.le⟩)
               exact mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt (by exact_mod_cast rd))
                 sd.le (abs_nonneg _)
         _ ≤ ∑ r ∈ W, |h r| * Real.sqrt r :=
               sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
         _ ≤ _ := h2
  have lower : K-H ≤ K/250 := by
    apply le_of_mul_le_mul_right _ sd
    calc (K-H)*Real.sqrt D ≤ (98/5*Real.exp (t/12))*K := tail
         _ ≤ (K/250)*Real.sqrt D := by
               nlinarith only [mul_le_mul_of_nonneg_right bound ek.le, mul_nonneg e.le ek.le]
  refine ⟨by linarith only [lower,h0], ?_, ?_⟩
  · refine (sum_le_sum_of_subset_of_nonneg incl (fun r _ _ => abs_nonneg (h r))).trans ?_
    linarith only [lower,h1,h0]
  · refine (sum_le_sum_of_subset_of_nonneg incl (fun r _ _ => mul_nonneg (abs_nonneg (h r)) (Real.sqrt_nonneg (r:ℝ)))).trans (h2.trans ?_)
    have v : 98/5*K ≤ 20*H := by linarith only [lower,h0]
    nlinarith only [mul_le_mul_of_nonneg_left v e.le]

/-- On a divisor box, signed and absolute moments are finite Euler products. -/
theorem divisor_euler (u : ArithmeticFunction ℝ) (hu : u.IsMultiplicative) (M : ℕ) (hM : M ≠ 0) :
    (∑ r ∈ M.divisors, u r) =
      ∏ p ∈ M.primeFactors, ∑ i ∈ range (M.factorization p+1), u (p^i) := by
  rw [← coe_mul_zeta_apply, (hu.mul isMultiplicative_zeta.natCast).multiplicative_factorization _ hM]
  refine prod_congr M.support_factorization fun p hp => ?_
  change (u * (ζ : ArithmeticFunction ℝ)) (p ^ M.factorization p) = _
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]

theorem special_multiplicative (n : ℕ) (h : ArithmeticFunction ℝ)
    (hh : ∀ r, h r = (∏ p ∈ r.primeFactors, (if p ∣ n then (1:ℝ) else -1/((p:ℝ)-1))) / (r:ℝ)) :
    h.IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [hh], ?_⟩
  intro a b ha hb hab
  rw [hh,hh,hh,Nat.primeFactors_mul ha hb,prod_union hab.disjoint_primeFactors,Nat.cast_mul]
  ring

theorem special_powers (n : ℕ) (h : ArithmeticFunction ℝ)
    (hh : ∀ r, h r = (∏ p ∈ r.primeFactors, (if p ∣ n then (1:ℝ) else -1/((p:ℝ)-1))) / (r:ℝ))
    (p i : ℕ) (hp : p.Prime) :
    h (p^i) = if i = 0 then (1:ℝ) else (if p ∣ n then 1 else -1/((p:ℝ)-1))/(p:ℝ)^i := by
  cases i with
  | zero => simp [hh]
  | succ i =>
    rw [hh,Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,prod_singleton,Nat.cast_pow,if_neg (Nat.succ_ne_zero i)]

theorem boxed_coefficients (hh : H4) (m D : ℕ) (hm : 0 < m) (hD : 1000000000 ≤ D)
    (hs : (2*m)^3 < (D+1)^8) (h : ArithmeticFunction ℝ)
    (hh0 : ∀ r, h r = (∏ p ∈ r.primeFactors, (if p ∣ 2*m then (1:ℝ) else -1/((p:ℝ)-1))) / (r:ℝ)) :
    let H := ∑ r ∈ Ioc 0 D, h r
    13/10 < H ∧ (∑ r ∈ Ioc 0 D, |h r|) ≤ (11/5)*H ∧
      (∑ r ∈ Ioc 0 D, |h r| * Real.sqrt r) ≤ (20*Real.exp (Real.log D/12))*H := by
  let M := D.factorial
  let w := fun (p i : ℕ) => if i = 0 then (1:ℝ) else
    (if p ∣ 2*m then (1:ℝ) else -1/((p:ℝ)-1))/(p:ℝ)^i
  let E := fun (v : ℕ → ℕ → ℝ) => ∏ p ∈ M.primeFactors, ∑ i ∈ range (M.factorization p+1), v p i
  have convertE (u : ArithmeticFunction ℝ) (hu : u.IsMultiplicative) (v : ℕ → ℕ → ℝ)
      (hv : ∀ p i, p.Prime → u (p^i) = v p i) : ∑ r ∈ M.divisors, u r = E v := by
    rw [divisor_euler u hu M (Nat.factorial_ne_zero _)]
    exact prod_congr rfl fun p hp => sum_congr rfl fun i _ => hv p i (Nat.prime_of_mem_primeFactors hp)
  have hm0 := special_multiplicative (2*m) h hh0
  have pw (p i : ℕ) (hp : p.Prime) : h (p^i) = w p i := special_powers _ h hh0 p i hp
  have signed := convertE h hm0 w pw
  let a : ArithmeticFunction ℝ := ⟨fun r => |h r|, by simp⟩
  let z : ArithmeticFunction ℝ := ⟨fun r => |h r| * Real.sqrt r, by simp⟩
  have hA : a.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · change |h 1| = 1; rw [hm0.map_one,abs_one]
    · intro b c bc; change |h (b*c)| = |h b| * |h c|
      rw [hm0.map_mul_of_coprime bc, abs_mul]
  have hZ : z.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · change |h 1| * Real.sqrt (1:ℕ) = 1; simp [hm0.map_one]
    · intro b c bc
      change |h (b*c)| *Real.sqrt ((b*c:ℕ):ℝ) = (|h b| *Real.sqrt b)*(|h c| *Real.sqrt c)
      rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),hm0.map_mul_of_coprime bc,abs_mul]; ring
  have av := convertE a hA (fun p i => |w p i|) fun p i hp => congrArg abs (pw p i hp)
  have zv := convertE z hZ (fun p i => |w p i| *Real.sqrt ((p:ℝ)^i)) (by
    intro p i hp; change |h (p^i)| *Real.sqrt ((p^i:ℕ):ℝ) = _; rw [pw p i hp,Nat.cast_pow])
  obtain ⟨hb,ha,hz⟩ := hh m D hm hD hs
  apply box_moments (fun r => h r) D hD
  · exact signed.symm ▸ hb
  · change (∑ r ∈ M.divisors, a r) ≤ (217/100)*∑ r ∈ M.divisors, h r
    rw [signed,av]; exact ha
  · change (∑ r ∈ M.divisors, z r) ≤ (98/5*Real.exp (Real.log D/12))*∑ r ∈ M.divisors, h r
    rw [signed,zv]; exact hz

/-- The moving modulus contributes at most the stated cutoff power. -/
theorem modulus_power {m D : ℕ} (hm : 0 < m) (hD : 4 ≤ D) (hs : (2*m)^3 < (D+1)^8) :
    Real.exp (Real.log m/32) ≤ Real.exp (Real.log D/12) := by
  have h := Nat.pow_le_pow_left (show 4*(D+1) ≤ 5*D by omega) 8
  rw [Nat.mul_pow,Nat.mul_pow] at h
  rw [Nat.mul_pow] at hs
  have h' : m^3 ≤ D^8 := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have p : (m:ℝ)^3 ≤ (D:ℝ)^8 := by exact_mod_cast h'
  have l := Real.log_le_log (pow_pos hm' _) p
  rw [Real.log_pow,Real.log_pow] at l
  push_cast at l
  exact Real.exp_le_exp.mpr (by linarith only [l])

/-- A finite product loses at most the sum of its individual deficits. -/
theorem deficit_product {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, a i ≤ 1) :
    1 - (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1-a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have sub : s ⊆ insert i s := subset_insert _ _
    have ai := ha i (mem_insert_self ..)
    have bi := hb i (mem_insert_self ..)
    have step := ih (fun j hj => ha j (sub hj)) (fun j hj => hb j (sub hj))
    have sn := sum_nonneg (fun j hj => ha j (sub hj))
    rw [sum_insert hi,prod_insert hi]
    exact (show 1 - (a i + ∑ j ∈ s, a j) ≤ (1-a i)*(1-∑ j ∈ s, a j) by
      nlinarith only [mul_nonneg ai sn]).trans (mul_le_mul_of_nonneg_left step (by linarith))

/-- A rational geometric bound for a finite product with small total excess. -/
theorem excess_product {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hs : (∑ i ∈ s, a i) < 1) :
    (∏ i ∈ s, (1+a i)) ≤ 1/(1-∑ i ∈ s, a i) := by
  have hb (i : ι) (hi : i ∈ s) : a i ≤ 1 :=
    (single_le_sum ha hi).trans hs.le
  apply (le_div_iff₀ (by linarith)).2
  calc _ ≤ (∏ i ∈ s, (1+a i))*(∏ i ∈ s, (1-a i)) :=
             mul_le_mul_of_nonneg_left (deficit_product s a ha hb)
               (prod_nonneg (fun i hi => by linarith [ha i hi]))
       _ ≤ _ := by
         rw [← prod_mul_distrib]
         apply prod_le_one
         · intro i hi; exact mul_nonneg (by linarith [ha i hi]) (by linarith [hb i hi])
         · intro i _; nlinarith [sq_nonneg (a i)]

/-- Pairing the even and odd exponents controls the square-root moment
at an excluded prime without taking an infinite geometric sum. -/
theorem paired_powers (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (∑ i ∈ range (k+1), x^i) ≤ (1+x)*(∑ i ∈ range (k+1), (x^2)^i) := by
  have double (n : ℕ) : (∑ i ∈ range (2*n), x^i) = (1+x)*(∑ i ∈ range n, (x^2)^i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = (2*n+1)+1 by omega, sum_range_succ, sum_range_succ, ih,
          sum_range_succ, pow_succ x (2*n), ← pow_mul x 2 n]
      ring
  rw [← double]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => pow_nonneg hx i)

theorem upper_A (ha : H1) (y : ℝ) (hy : 1 ≤ y) :
    |∑ d ∈ Ioc 0 ⌊y⌋₊, (μ d : ℝ)/(d:ℝ)| ≤
    if y < 687 then 3 / (2*Real.sqrt y) else
      (if 96955 ≤ y then (1:ℝ)/69 else if 24270 ≤ y then 1/40 else if 3470 ≤ y then 1/25 else 1/12) / Real.log y := by
  by_cases h : y < 687
  · rw [if_pos h]
    exact short_A y hy h
  · rw [if_neg h]
    apply (le_div_iff₀ (Real.log_pos (by linarith))).2
    exact ha y (le_of_not_gt h)

theorem upper_V (hv : H2) (y : ℝ) (hy : 1 ≤ y) :
    |(∑ d ∈ Ioc 0 ⌊y⌋₊, ((μ d : ℝ)/(d:ℝ))*Real.log (y/d)) - 1| ≤
    if y < 2 then 1 else
      (if 3155 ≤ y then (1:ℝ)/389 else if 16 ≤ y then 203/10000 else 213/1000) / Real.log y := by
  by_cases h : y < 2
  · rw [if_pos h]
    have hfl : ⌊y⌋₊ = 1 := Nat.floor_eq_iff (by linarith) |>.2 (by push_cast; constructor <;> linarith)
    rw [hfl, show Ioc 0 1 = ({1} : Finset ℕ) by decide, sum_singleton]
    simp only [moebius_apply_one, Int.cast_one, Nat.cast_one, div_one, one_mul]
    apply abs_le.mpr
    have hl := Real.log_nonneg hy
    have hu := Real.log_le_log (by linarith : 0 < y) h.le
    constructor <;> linarith [Real.log_two_lt_d9]
  · rw [if_neg h]
    exact (le_div_iff₀ (Real.log_pos (by linarith))).2 (hv y hy)

/-- Transfer the two unweighted estimates using the finite absolute-mass
error. No interchange of infinite sums occurs. -/
theorem transfer_large (ha : H1) (hv : H2) (hh : H4) (m D : ℕ)
    (hm : 0 < m) (hD : 1000000000 ≤ D) (hsize : (2*m)^3 < (D+1)^8) :
    let row := fun j => (Icc 2 D).filter (fun d : ℕ => d.Coprime (2*m) ∧ Squarefree d ∧
      cardFactors d % 2 = j)
    1 + ∑ d ∈ row 0, Real.log (d:ℝ)/d.totient < ∑ d ∈ row 1, Real.log (d:ℝ)/d.totient := by
  intro row
  let f : ArithmeticFunction ℝ := ⟨fun d => if d.Coprime (2*m) then (μ d : ℝ)/d.totient else 0,
    by simp⟩
  let F : ArithmeticFunction ℝ := ⟨fun d => f d * (d:ℝ), by simp⟩
  let ph : ℕ → ℝ := fun p => if p ∣ 2*m then 1 else -1/((p:ℝ)-1)
  let h : ArithmeticFunction ℝ := ⟨fun r => (∏ p ∈ r.primeFactors, ph p)/(r:ℝ), by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun j => (μ j : ℝ)/(j:ℝ), by simp⟩
  have hf (d : ℕ) : f d = if d.Coprime (2*m) then (μ d : ℝ) / (d.totient : ℝ) else 0 := rfl
  have eul : F * (ζ : ArithmeticFunction ℝ) = prodPrimeFactors ph := by
    apply local_factor (2*m)
    intro d
    change f d * (d:ℝ) = _
    rw [hf]; split_ifs <;> simp
  have fac : h*g = f := by
    apply mobius_factorization
    · intro r
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      have l := congrArg (fun z : ArithmeticFunction ℝ => z r) eul
      simp only [coe_mul_zeta_apply, prodPrimeFactors_apply hr] at l
      exact congrArg (· / (r:ℝ)) l.symm
    · intro d; rfl
  let A := fun y : ℝ => ∑ j ∈ Ioc 0 ⌊y⌋₊, g j
  let V := fun y : ℝ => ∑ j ∈ Ioc 0 ⌊y⌋₊, g j * Real.log (y/j)
  let T := Real.log (D:ℝ)
  let Aupper := fun y : ℝ => if y < 687 then 3/(2*Real.sqrt y) else
    (if 96955 ≤ y then (1:ℝ)/69 else if 24270 ≤ y then 1/40 else if 3470 ≤ y then 1/25 else 1/12) / Real.log y
  let Vupper := fun y : ℝ => if y < 2 then 1 else
    (if 3155 ≤ y then (1:ℝ)/389 else if 16 ≤ y then 203/10000 else 213/1000) / Real.log y
  let E := fun r : ℕ => Vupper ((D:ℝ)/r) + T*Aupper ((D:ℝ)/r)
  have T0 : 0 ≤ T := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  have mass : 1 + ∑ r ∈ Ioc 0 D, |h r| *E r < ∑ r ∈ Ioc 0 D, h r := by
    obtain ⟨h0,h1,h2⟩ := boxed_coefficients hh m D hm hD hsize h (fun _ => rfl)
    exact moment_envelope (fun r => h r) D hD h0 h1 h2
  have err : ∑ r ∈ Ioc 0 D, (h r - h r*(V ((D:ℝ)/r) - T*A ((D:ℝ)/r))) ≤
      ∑ r ∈ Ioc 0 D, |h r| *E r := by
    refine sum_le_sum fun r hr => ?_
    have hr' := mem_Ioc.mp hr
    let y : ℝ := (D:ℝ)/r
    have hy : 1 ≤ y := (one_le_div (by exact_mod_cast hr'.1)).mpr (by exact_mod_cast hr'.2)
    have he : |(1-V y) + T*A y| ≤ E r := by
      apply (abs_add_le ..).trans
      rw [abs_sub_comm, abs_mul, abs_of_nonneg T0]
      exact add_le_add (upper_V hv y hy) (mul_le_mul_of_nonneg_left (upper_A ha y hy) T0)
    calc h r - h r*(V y-T*A y) = h r*((1-V y)+T*A y) := by ring
         _ ≤ |h r*((1-V y)+T*A y)| := le_abs_self _
         _ = |h r| *|(1-V y)+T*A y| := abs_mul _ _
         _ ≤ |h r| *E r := mul_le_mul_of_nonneg_left he (abs_nonneg _)
  rw [sum_sub_distrib] at err
  have hcore : 1 < ∑ r ∈ Ioc 0 D, h r*(V ((D:ℝ)/r)-T*A ((D:ℝ)/r)) := by
    linarith only [err,mass]
  have eqB := parity_difference (2*m) D f hf
  rw [← fac, ramare_hyperbola] at eqB
  have same : (∑ r ∈ Ioc 0 D, h r*(V ((D:ℝ)/r)-T*A ((D:ℝ)/r))) =
      (∑ d ∈ row 1, Real.log (d:ℝ)/d.totient) - ∑ d ∈ row 0, Real.log (d:ℝ)/d.totient := by
    rw [eqB]
    simp only [A, V, T, Nat.floor_div_natCast, Nat.floor_natCast]
  linarith only [hcore, same]

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H2 := by
  intro ha hv hf hh m hm
  let D := Nat.sqrt ((2*m)/Nat.sqrt (Nat.sqrt (2*m)))
  have hs := size_relation m (by omega)
  change (2*m)^3 < (D+1)^8 at hs
  by_cases hl : m ≤ 26000
  · exact initial_block m hm hl
  by_cases x0 : m ≤ 30000
  · exact block_26001 m (by omega) x0
  by_cases x1 : m ≤ 35000
  · exact block_30001 m (by omega) x1
  by_cases x2 : m ≤ 40000
  · exact block_35001 m (by omega) x2
  by_cases hd : D < 1000000000
  · have hlim : 2*m < 10^24 := by
      by_contra! hc
      have hi := Nat.pow_le_pow_left hc 3
      have hu := Nat.pow_le_pow_left (show D+1 ≤ 1000000000 by omega) 8
      omega
    apply finite_box m D D D 262144 10000000000 6931471803 6931471808 le_rfl le_rfl (by decide)
      (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_gt_d9]) (by norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_lt_d9])
    exact hf m (by omega) hlim (lower hm) hd
  · exact transfer_large ha hv hh m D (by omega) (by omega) hs

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3
