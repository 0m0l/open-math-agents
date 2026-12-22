import OMAStatements.S_oeis_a159082

/-!
# Chebyshev / von Mangoldt prime-power reduction of OEIS A159082

Reduction `oeis-a159082.R3` of `OMA.S_oeis_a159082.main`:
`a159082Set.Infinite ∧ {k | k ∈ a159082Set ∧ k.Prime}.Infinite ∧ {k | k ∈ a159082Set ∧ IsSquare k}.Infinite`.

Unlike `R1` (universal Bunyakovsky/Schinzel over all `c > 0`) and `R2` (sifted dyadic Ω/Liouville
estimates), this reduction follows the standard analytic-number-theory passage from prime-counting
to Chebyshev / von Mangoldt weighted sums `∑ Λ(f(n))`, unconditionally eliminating all proper
prime-power contributions via elementary Diophantine brackets and fiberwise logarithmic bounds:

* `H1`: A sub-Bateman–Horn von Mangoldt lower bound `c · X^(3/4) ≤ ∑_{p ≤ X prime} Λ(p^2 + 5040)`
  for arbitrarily large `X` (strictly weaker than the Bateman–Horn asymptotic `C₁ · X / log X`).
  For `p ≥ 2520`, `p^2 < p^2 + 5040 < (p + 1)^2` rules out all even prime powers, and all prime
  powers of exponent `e ≥ 3` contribute at most `(2 X^2)^(1/3) log(2 X^2) = o(X^(3/4))`, forcing
  infinitely many primes `p` with `p^2 + 5040` prime (and hence `a159082Set.Infinite`).
* `H2`: A sub-Bateman–Horn von Mangoldt lower bound `c · X^(9/10) ≤ ∑_{m ≤ X} Λ(m^4 + 5040)`
  for arbitrarily large `X` (strictly weaker than the Bateman–Horn asymptotic `C₂ · X`).
  For `m ≥ 51`, `(m^2)^2 < m^4 + 5040 < (m^2 + 1)^2` rules out all even prime powers (`e = 2, 4, ...`),
  and prime powers of exponent `e ≥ 5` contribute at most `(2 X^4)^(1/5) log(2 X^4) = o(X^(9/10))`.
* `H3`: Finiteness of prime-cube points on the superelliptic curve `y^3 = x^4 + 5040`
  (a known theorem of Siegel/Baker), which eliminates the remaining `e = 3` prime-power terms
  for `m^4 + 5040`, forcing infinitely many positive `m` with `m^4 + 5040` prime and hence
  infinitely many square terms `k = m^2 ∈ a159082Set`.
-/

namespace OMA.R_oeis_a159082_R3

open scoped BigOperators

/-- Sub-Bateman–Horn von Mangoldt lower bound for `p^2 + 5040` at primes `p`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧
    c * (X : ℝ) ^ ((3 : ℝ) / 4) ≤
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt (p ^ 2 + 5040)

/-- Sub-Bateman–Horn von Mangoldt lower bound for `m^4 + 5040`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧
    c * (X : ℝ) ^ ((9 : ℝ) / 10) ≤
      ∑ m ∈ Finset.Icc 1 X,
        ArithmeticFunction.vonMangoldt (m ^ 4 + 5040)

/-- Finiteness of prime-cube points on the superelliptic curve `y^3 = x^4 + 5040`. -/
def H3 : Prop :=
  {m : ℕ | ∃ q : ℕ, q.Prime ∧ m ^ 4 + 5040 = q ^ 3}.Finite

lemma factorial_seven : Nat.factorial 7 = 5040 := by decide

lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have : 2 ≤ p ^ k := le_trans hp2 (Nat.le_self_pow (by omega) p)
    omega
  have hm_pr : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
  have hm_dvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
  have hm_dvd_p : (p ^ k).minFac ∣ p := hm_pr.dvd_of_dvd_pow hm_dvd
  exact ((Nat.dvd_prime hp).mp hm_dvd_p).resolve_left hm_pr.ne_one

lemma sq_add_5040_not_square {n : ℕ} (hn : 2520 ≤ n) : ¬ IsSquare (n ^ 2 + 5040) := by
  rintro ⟨r, hr⟩
  have h1 : n ^ 2 < r * r := by nlinarith
  have h2 : r * r < (n + 1) ^ 2 := by nlinarith
  have hlt1 : n < r := by nlinarith
  have hlt2 : r < n + 1 := by nlinarith
  omega

lemma pow4_add_5040_not_square {m : ℕ} (hm : 51 ≤ m) : ¬ IsSquare (m ^ 4 + 5040) := by
  rintro ⟨r, hr⟩
  have hm2 : 2601 ≤ m ^ 2 := by nlinarith
  have h1 : (m ^ 2) ^ 2 < r * r := by nlinarith
  have h2 : r * r < (m ^ 2 + 1) ^ 2 := by nlinarith
  have hlt1 : m ^ 2 < r := by nlinarith
  have hlt2 : r < m ^ 2 + 1 := by nlinarith
  omega

lemma prime_pow_not_prime_not_square_ge_three {N : ℕ}
    (hpp : IsPrimePow N) (hnp : ¬ N.Prime) (hnsq : ¬ IsSquare N) :
    ∃ q e : ℕ, q.Prime ∧ 3 ≤ e ∧ q ^ e = N := by
  obtain ⟨q, e, hq, he_pos, hqe⟩ := (isPrimePow_nat_iff N).mp hpp
  have he_ne1 : e ≠ 1 := by
    intro h1
    subst h1
    rw [pow_one] at hqe
    exact hnp (hqe ▸ hq)
  have he_ne2 : e ≠ 2 := by
    intro h2
    subst h2
    exact hnsq ⟨q, by rw [← hqe, sq]⟩
  exact ⟨q, e, hq, by omega, hqe⟩

lemma prime_pow_not_prime_not_square_not_cube_ge_five {N : ℕ}
    (hpp : IsPrimePow N) (hnp : ¬ N.Prime) (hnsq : ¬ IsSquare N)
    (hncube : ∀ q : ℕ, q.Prime → N ≠ q ^ 3) :
    ∃ q e : ℕ, q.Prime ∧ 5 ≤ e ∧ q ^ e = N := by
  obtain ⟨q, e, hq, he3, hqe⟩ := prime_pow_not_prime_not_square_ge_three hpp hnp hnsq
  have he_ne3 : e ≠ 3 := by
    intro h3
    subst h3
    exact hncube q hq hqe.symm
  have he_ne4 : e ≠ 4 := by
    intro h4
    subst h4
    exact hnsq ⟨q ^ 2, by rw [← hqe]; ring⟩
  exact ⟨q, e, hq, by omega, hqe⟩

lemma vonMangoldt_higher_pow_sum_le {T : Finset ℕ} {f : ℕ → ℕ} {d Y : ℕ}
    (hd : 1 ≤ d) (hY : 2 ≤ Y)
    (hinj : Set.InjOn f (T : Set ℕ))
    (hle : ∀ n ∈ T, f n ≤ Y)
    (hpow : ∀ n ∈ T, IsPrimePow (f n) → ∃ q e : ℕ, q.Prime ∧ d ≤ e ∧ q ^ e = f n) :
    ∑ n ∈ T, ArithmeticFunction.vonMangoldt (f n) ≤
      (Y : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * Real.log (Y : ℝ) := by
  classical
  set T' := T.filter (fun n => IsPrimePow (f n))
  have hsum_eq :
      ∑ n ∈ T, ArithmeticFunction.vonMangoldt (f n) =
        ∑ n ∈ T', ArithmeticFunction.vonMangoldt (f n) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hpp : IsPrimePow (f n)
    · simp [hpp]
    · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  rw [hsum_eq]
  set M := Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hlogY_nonneg : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY_ge1
  have hmaps : ∀ n ∈ T', (f n).minFac ∈ Finset.Icc 2 M := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨q, e, hq, hde, hqe⟩ := hpow n hn.1 hn.2
    have hmin : (f n).minFac = q := by
      rw [← hqe]
      exact minFac_prime_pow hq (by omega)
    rw [hmin, Finset.mem_Icc]
    refine ⟨hq.two_le, ?_⟩
    have hqd_le : q ^ d ≤ Y := by
      calc q ^ d ≤ q ^ e := Nat.pow_le_pow_right hq.pos hde
        _ = f n := hqe
        _ ≤ Y := hle n hn.1
    have hqd_real : ((q : ℝ) ^ d) ≤ (Y : ℝ) := by exact_mod_cast hqd_le
    have hq_le_rpow : (q : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have h1 : ((q : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) ≤ (Y : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        simpa [Real.rpow_natCast] using hqd_real
      rwa [← Real.rpow_mul (Nat.cast_nonneg q), mul_one_div_cancel (ne_of_gt hd_pos),
        Real.rpow_one] at h1
    exact Nat.le_floor hq_le_rpow
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ q ∈ Finset.Icc 2 M,
      ∑ n ∈ T'.filter (fun n => (f n).minFac = q), ArithmeticFunction.vonMangoldt (f n) ≤
        Real.log (Y : ℝ) := by
    intro q hq_mem
    rw [Finset.mem_Icc] at hq_mem
    set Fq := T'.filter (fun n => (f n).minFac = q)
    have hterm : ∀ n ∈ Fq, ArithmeticFunction.vonMangoldt (f n) = Real.log (q : ℝ) := by
      intro n hn
      have hnT' : n ∈ T' := (Finset.mem_filter.mp hn).1
      have hmin : (f n).minFac = q := (Finset.mem_filter.mp hn).2
      have hpp : IsPrimePow (f n) := (Finset.mem_filter.mp hnT').2
      rw [ArithmeticFunction.vonMangoldt_apply, if_pos hpp, hmin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hq_gt1 : 1 < q := by omega
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hcard_le : Fq.card ≤ Nat.log q Y := by
      have hcard_icc : (Finset.Icc 1 (Nat.log q Y)).card = Nat.log q Y := by
        simp
      rw [← hcard_icc]
      refine Finset.card_le_card_of_injOn (fun n => Nat.log q (f n)) ?_ ?_
      · intro n hn
        have hnT' : n ∈ T' := (Finset.mem_filter.mp hn).1
        have hmin : (f n).minFac = q := (Finset.mem_filter.mp hn).2
        have hnT : n ∈ T := (Finset.mem_filter.mp hnT').1
        have hpp : IsPrimePow (f n) := (Finset.mem_filter.mp hnT').2
        obtain ⟨r, e, hr, hde, hre⟩ := hpow n hnT hpp
        have hrq : r = q := by
          rw [← hmin, ← hre]
          exact (minFac_prime_pow hr (by omega)).symm
        subst hrq
        have hlog_eq : Nat.log r (f n) = e := by
          rw [← hre]
          exact Nat.log_pow hq_gt1 e
        simp only [Finset.mem_coe, Finset.mem_Icc]
        refine ⟨by omega, ?_⟩
        exact Nat.log_mono_right (hle n hnT)
      · intro a ha b hb hab
        have haT' : a ∈ T' := (Finset.mem_filter.mp ha).1
        have hbT' : b ∈ T' := (Finset.mem_filter.mp hb).1
        have hmina : (f a).minFac = q := (Finset.mem_filter.mp ha).2
        have hminb : (f b).minFac = q := (Finset.mem_filter.mp hb).2
        have haT : a ∈ T := (Finset.mem_filter.mp haT').1
        have hbT : b ∈ T := (Finset.mem_filter.mp hbT').1
        obtain ⟨ra, ea, hra, hdea, hrea⟩ := hpow a haT (Finset.mem_filter.mp haT').2
        obtain ⟨rb, eb, hrb, hdeb, hreb⟩ := hpow b hbT (Finset.mem_filter.mp hbT').2
        have hraq : ra = q := by rw [← hmina, ← hrea]; exact (minFac_prime_pow hra (by omega)).symm
        have hrbq : rb = q := by rw [← hminb, ← hreb]; exact (minFac_prime_pow hrb (by omega)).symm
        rw [hraq] at hrea
        rw [hrbq] at hreb
        have hea : Nat.log q (f a) = ea := by rw [← hrea]; exact Nat.log_pow hq_gt1 ea
        have heb : Nat.log q (f b) = eb := by rw [← hreb]; exact Nat.log_pow hq_gt1 eb
        have hfab : f a = f b := by
          rw [← hrea, ← hreb]
          have : ea = eb := by rw [← hea, ← heb]; exact hab
          rw [this]
        exact hinj haT hbT hfab
    have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
    have hpow_le : q ^ Nat.log q Y ≤ Y := Nat.pow_log_le_self q (by omega)
    have hpow_pos : (0 : ℝ) < ((q ^ Nat.log q Y : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (by omega : 0 < q)
    calc (Fq.card : ℝ) * Real.log (q : ℝ)
        ≤ (Nat.log q Y : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlogq_nonneg
      _ = Real.log ((q : ℝ) ^ Nat.log q Y) := (Real.log_pow (q : ℝ) (Nat.log q Y)).symm
      _ = Real.log ((q ^ Nat.log q Y : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ Real.log (Y : ℝ) := Real.log_le_log hpow_pos (by exact_mod_cast hpow_le)
  have hsum_le :
      ∑ q ∈ Finset.Icc 2 M,
        ∑ n ∈ T'.filter (fun n => (f n).minFac = q), ArithmeticFunction.vonMangoldt (f n) ≤
        ∑ _q ∈ Finset.Icc 2 M, Real.log (Y : ℝ) :=
    Finset.sum_le_sum hfiber
  have hcardM : (Finset.Icc 2 M).card ≤ M := by
    simp only [Nat.card_Icc]
    omega
  have hM_le : (M : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Nat.floor_le (by positivity)
  calc ∑ q ∈ Finset.Icc 2 M,
        ∑ n ∈ T'.filter (fun n => (f n).minFac = q), ArithmeticFunction.vonMangoldt (f n)
      ≤ ∑ _q ∈ Finset.Icc 2 M, Real.log (Y : ℝ) := hsum_le
    _ = ((Finset.Icc 2 M).card : ℝ) * Real.log (Y : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * Real.log (Y : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardM) hlogY_nonneg
    _ ≤ (Y : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * Real.log (Y : ℝ) :=
        mul_le_mul_of_nonneg_right hM_le hlogY_nonneg

lemma exists_bound_rpow_log_lt {α β A K c : ℝ} {r : ℕ}
    (hα : 0 < α) (hαβ : α < β) (hA : 0 < A) (hc : 0 < c) :
    ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
      K + A * (X : ℝ) ^ α * Real.log (2 * (X : ℝ) ^ r) < c * (X : ℝ) ^ β := by
  set ε : ℝ := (β - α) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hβ : 0 < β := lt_trans hα hαβ
  set C₀ : ℝ := A * ((r : ℝ) + 1) / ε
  have hC₀ : 0 < C₀ := by positivity
  set R1 : ℝ := (2 * C₀ / c) ^ (1 / ε)
  set R2 : ℝ := ((2 * |K| + 1) / c) ^ (1 / β)
  refine ⟨max 2 (Nat.ceil (max R1 R2) + 1), fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX_gt_ceil : (Nat.ceil (max R1 R2) : ℝ) < (X : ℝ) := by
    have h1 : Nat.ceil (max R1 R2) + 1 ≤ X := le_trans (le_max_right _ _) hX
    exact_mod_cast (by omega : Nat.ceil (max R1 R2) < X)
  have hR1_lt : R1 < (X : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (Nat.le_ceil _)) hX_gt_ceil
  have hR2_lt : R2 < (X : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (Nat.le_ceil _)) hX_gt_ceil
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have h2_le_X : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hlog_bound : Real.log (2 * (X : ℝ) ^ r) ≤ ((r : ℝ) + 1) * Real.log (X : ℝ) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos hX_pos r)), Real.log_pow]
    have hlog2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) h2_le_X
    linarith
  have hlogX_le : Real.log (X : ℝ) ≤ (X : ℝ) ^ ε / ε := by
    have hxε_pos : (0 : ℝ) < (X : ℝ) ^ ε := Real.rpow_pos_of_pos hX_pos ε
    have h1 : Real.log ((X : ℝ) ^ ε) ≤ (X : ℝ) ^ ε - 1 := Real.log_le_sub_one_of_pos hxε_pos
    rw [Real.log_rpow hX_pos] at h1
    rw [le_div_iff₀ hε]
    linarith
  have hterm_le :
      A * (X : ℝ) ^ α * Real.log (2 * (X : ℝ) ^ r) ≤ C₀ * (X : ℝ) ^ (α + ε) := by
    have hXα_pos : 0 < (X : ℝ) ^ α := Real.rpow_pos_of_pos hX_pos α
    have h1 : Real.log (2 * (X : ℝ) ^ r) ≤ ((r : ℝ) + 1) * ((X : ℝ) ^ ε / ε) :=
      le_trans hlog_bound (mul_le_mul_of_nonneg_left hlogX_le (by positivity))
    calc A * (X : ℝ) ^ α * Real.log (2 * (X : ℝ) ^ r)
        ≤ A * (X : ℝ) ^ α * (((r : ℝ) + 1) * ((X : ℝ) ^ ε / ε)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C₀ * ((X : ℝ) ^ α * (X : ℝ) ^ ε) := by
          dsimp only [C₀]; ring
      _ = C₀ * (X : ℝ) ^ (α + ε) := by
          rw [← Real.rpow_add hX_pos]
  have hXε_gt : 2 * C₀ / c < (X : ℝ) ^ ε := by
    have h1 : R1 ^ ε < (X : ℝ) ^ ε := Real.rpow_lt_rpow (by positivity) hR1_lt hε
    have hR1_pow : R1 ^ ε = 2 * C₀ / c := by
      dsimp only [R1]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
    rwa [hR1_pow] at h1
  have hC₀_lt : C₀ * (X : ℝ) ^ (α + ε) < (c / 2) * (X : ℝ) ^ β := by
    have h1 : C₀ < (c / 2) * (X : ℝ) ^ ε := by
      rw [div_lt_iff₀ hc] at hXε_gt
      linarith
    have hpos : 0 < (X : ℝ) ^ (α + ε) := Real.rpow_pos_of_pos hX_pos (α + ε)
    calc C₀ * (X : ℝ) ^ (α + ε)
        < ((c / 2) * (X : ℝ) ^ ε) * (X : ℝ) ^ (α + ε) :=
          mul_lt_mul_of_pos_right h1 hpos
      _ = (c / 2) * ((X : ℝ) ^ (α + ε) * (X : ℝ) ^ ε) := by ring
      _ = (c / 2) * (X : ℝ) ^ (α + ε + ε) := by rw [← Real.rpow_add hX_pos]
      _ = (c / 2) * (X : ℝ) ^ β := by
          have : α + ε + ε = β := by dsimp only [ε]; ring
          rw [this]
  have hXβ_gt : (2 * |K| + 1) / c < (X : ℝ) ^ β := by
    have h1 : R2 ^ β < (X : ℝ) ^ β := Real.rpow_lt_rpow (by positivity) hR2_lt hβ
    have hR2_pow : R2 ^ β = (2 * |K| + 1) / c := by
      dsimp only [R2]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hβ), Real.rpow_one]
    rwa [hR2_pow] at h1
  have hK_lt : K < (c / 2) * (X : ℝ) ^ β := by
    rw [div_lt_iff₀ hc] at hXβ_gt
    have hle : K ≤ |K| := le_abs_self K
    linarith
  linarith

lemma infinite_prime_terms_of_H1 (hH1 : H1) :
    {k : ℕ | k ∈ OMA.S_oeis_a159082.a159082Set ∧ k.Prime}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B₀, hB₀⟩ := hfin.bddAbove
  obtain ⟨c, hc, hX_ex⟩ := hH1
  set B₁ := max B₀ 2520
  set K₁ : ℝ := ∑ p ∈ Finset.Icc 1 B₁, ArithmeticFunction.vonMangoldt (p ^ 2 + 5040)
  obtain ⟨B₂, hB₂⟩ := exists_bound_rpow_log_lt (α := (2 : ℝ) / 3) (β := (3 : ℝ) / 4)
    (A := (2 : ℝ) ^ ((1 : ℝ) / 3)) (K := K₁) (c := c) (r := 2)
    (by norm_num) (by norm_num) (by positivity) hc
  obtain ⟨X, hX_ge, hX_lb⟩ := hX_ex (max B₁ B₂)
  have hX_B₁ : B₁ ≤ X := le_trans (le_max_left _ _) hX_ge
  have hX_B₂ : B₂ ≤ X := le_trans (le_max_right _ _) hX_ge
  have hX_2520 : 2520 ≤ X := le_trans (le_max_right _ _) hX_B₁
  set I := (Finset.Icc 1 X).filter Nat.Prime
  set I_lo := I.filter (fun p => p ≤ B₁)
  set I_hi := I.filter (fun p => ¬ p ≤ B₁)
  have hsplit :
      ∑ p ∈ I, ArithmeticFunction.vonMangoldt (p ^ 2 + 5040) =
        ∑ p ∈ I_lo, ArithmeticFunction.vonMangoldt (p ^ 2 + 5040) +
        ∑ p ∈ I_hi, ArithmeticFunction.vonMangoldt (p ^ 2 + 5040) :=
    (Finset.sum_filter_add_sum_filter_not I (fun p => p ≤ B₁) _).symm
  have hlo_le : ∑ p ∈ I_lo, ArithmeticFunction.vonMangoldt (p ^ 2 + 5040) ≤ K₁ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro p hp
    simp only [I_lo, I, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.1.1.1, hp.2⟩
  have hhi_le :
      ∑ p ∈ I_hi, ArithmeticFunction.vonMangoldt (p ^ 2 + 5040) ≤
        ((2 * X ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / (3 : ℕ)) * Real.log ((2 * X ^ 2 : ℕ) : ℝ) := by
    refine vonMangoldt_higher_pow_sum_le (f := fun p => p ^ 2 + 5040) (d := 3) (Y := 2 * X ^ 2)
      (by norm_num) (by nlinarith) ?_ ?_ ?_
    · intro a _ b _ hab
      dsimp only at hab
      have hsq : a ^ 2 = b ^ 2 := by omega
      exact Nat.pow_left_injective (by norm_num) hsq
    · intro p hp
      simp only [I_hi, I, Finset.mem_filter, Finset.mem_Icc] at hp
      have hpX : p ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hp.1.1.2 2
      nlinarith
    · intro p hp hpp
      simp only [I_hi, I, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_gt : B₁ < p := by omega
      have hp_2520 : 2520 ≤ p := le_trans (le_max_right _ _) (le_of_lt hp_gt)
      have hnp : ¬ (p ^ 2 + 5040).Prime := by
        intro hpr
        have hmem : p ∈ {k : ℕ | k ∈ OMA.S_oeis_a159082.a159082Set ∧ k.Prime} := by
          refine ⟨⟨by omega, ?_⟩, hp.1.2⟩
          rwa [factorial_seven]
        have hle0 : p ≤ B₀ := hB₀ hmem
        have hle1 : p ≤ B₁ := le_trans hle0 (le_max_left _ _)
        omega
      exact prime_pow_not_prime_not_square_ge_three hpp hnp (sq_add_5040_not_square hp_2520)
  have hrewrite :
      ((2 * X ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / (3 : ℕ)) * Real.log ((2 * X ^ 2 : ℕ) : ℝ) =
        (2 : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) * Real.log (2 * (X : ℝ) ^ 2) := by
    have hcast : ((2 * X ^ 2 : ℕ) : ℝ) = 2 * (X : ℝ) ^ 2 := by push_cast; rfl
    rw [hcast, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
    have hXpow : ((X : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) = (X : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
      norm_num
    rw [hXpow]
  have hub :
      ∑ p ∈ I, ArithmeticFunction.vonMangoldt (p ^ 2 + 5040) < c * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    calc ∑ p ∈ I, ArithmeticFunction.vonMangoldt (p ^ 2 + 5040)
        = ∑ p ∈ I_lo, ArithmeticFunction.vonMangoldt (p ^ 2 + 5040) +
          ∑ p ∈ I_hi, ArithmeticFunction.vonMangoldt (p ^ 2 + 5040) := hsplit
      _ ≤ K₁ + ((2 * X ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / (3 : ℕ)) * Real.log ((2 * X ^ 2 : ℕ) : ℝ) :=
          add_le_add hlo_le hhi_le
      _ = K₁ + (2 : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) * Real.log (2 * (X : ℝ) ^ 2) := by
          rw [hrewrite]
      _ < c * (X : ℝ) ^ ((3 : ℝ) / 4) := hB₂ X hX_B₂
  linarith

lemma infinite_quartic_of_H2_H3 (hH2 : H2) (hH3 : H3) :
    {m : ℕ | 0 < m ∧ (m ^ 4 + 5040).Prime}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hunion : ({m : ℕ | 0 < m ∧ (m ^ 4 + 5040).Prime} ∪
      {m : ℕ | ∃ q : ℕ, q.Prime ∧ m ^ 4 + 5040 = q ^ 3}).Finite :=
    hfin.union hH3
  obtain ⟨B₀, hB₀⟩ := hunion.bddAbove
  obtain ⟨c, hc, hX_ex⟩ := hH2
  set B₁ := max B₀ 51
  set K₂ : ℝ := ∑ m ∈ Finset.Icc 1 B₁, ArithmeticFunction.vonMangoldt (m ^ 4 + 5040)
  obtain ⟨B₂, hB₂⟩ := exists_bound_rpow_log_lt (α := (4 : ℝ) / 5) (β := (9 : ℝ) / 10)
    (A := (2 : ℝ) ^ ((1 : ℝ) / 5)) (K := K₂) (c := c) (r := 4)
    (by norm_num) (by norm_num) (by positivity) hc
  obtain ⟨X, hX_ge, hX_lb⟩ := hX_ex (max B₁ B₂)
  have hX_B₁ : B₁ ≤ X := le_trans (le_max_left _ _) hX_ge
  have hX_B₂ : B₂ ≤ X := le_trans (le_max_right _ _) hX_ge
  have hX_51 : 51 ≤ X := le_trans (le_max_right _ _) hX_B₁
  set I := Finset.Icc 1 X
  set I_lo := I.filter (fun m => m ≤ B₁)
  set I_hi := I.filter (fun m => ¬ m ≤ B₁)
  have hsplit :
      ∑ m ∈ I, ArithmeticFunction.vonMangoldt (m ^ 4 + 5040) =
        ∑ m ∈ I_lo, ArithmeticFunction.vonMangoldt (m ^ 4 + 5040) +
        ∑ m ∈ I_hi, ArithmeticFunction.vonMangoldt (m ^ 4 + 5040) :=
    (Finset.sum_filter_add_sum_filter_not I (fun m => m ≤ B₁) _).symm
  have hlo_le : ∑ m ∈ I_lo, ArithmeticFunction.vonMangoldt (m ^ 4 + 5040) ≤ K₂ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro m hm
    simp only [I_lo, I, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨hm.1.1, hm.2⟩
  have hhi_le :
      ∑ m ∈ I_hi, ArithmeticFunction.vonMangoldt (m ^ 4 + 5040) ≤
        ((2 * X ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / (5 : ℕ)) * Real.log ((2 * X ^ 4 : ℕ) : ℝ) := by
    refine vonMangoldt_higher_pow_sum_le (f := fun m => m ^ 4 + 5040) (d := 5) (Y := 2 * X ^ 4)
      (by norm_num) (by have : 51 ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hX_51 4; omega) ?_ ?_ ?_
    · intro a _ b _ hab
      dsimp only at hab
      have h4 : a ^ 4 = b ^ 4 := by omega
      exact Nat.pow_left_injective (by norm_num) h4
    · intro m hm
      simp only [I_hi, I, Finset.mem_filter, Finset.mem_Icc] at hm
      have hmX : m ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hm.1.2 4
      have h5040 : 5040 ≤ X ^ 4 := le_trans (by norm_num : 5040 ≤ 51 ^ 4) (Nat.pow_le_pow_left hX_51 4)
      omega
    · intro m hm hpp
      simp only [I_hi, I, Finset.mem_filter, Finset.mem_Icc] at hm
      have hm_gt : B₁ < m := by omega
      have hm_51 : 51 ≤ m := le_trans (le_max_right _ _) (le_of_lt hm_gt)
      have hnp : ¬ (m ^ 4 + 5040).Prime := by
        intro hpr
        have hle0 : m ≤ B₀ := hB₀ (Or.inl ⟨by omega, hpr⟩)
        have hle1 : m ≤ B₁ := le_trans hle0 (le_max_left _ _)
        omega
      have hncube : ∀ q : ℕ, q.Prime → m ^ 4 + 5040 ≠ q ^ 3 := by
        intro q hq heq
        have hle0 : m ≤ B₀ := hB₀ (Or.inr ⟨q, hq, heq⟩)
        have hle1 : m ≤ B₁ := le_trans hle0 (le_max_left _ _)
        omega
      exact prime_pow_not_prime_not_square_not_cube_ge_five hpp hnp
        (pow4_add_5040_not_square hm_51) hncube
  have hrewrite :
      ((2 * X ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / (5 : ℕ)) * Real.log ((2 * X ^ 4 : ℕ) : ℝ) =
        (2 : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) * Real.log (2 * (X : ℝ) ^ 4) := by
    have hcast : ((2 * X ^ 4 : ℕ) : ℝ) = 2 * (X : ℝ) ^ 4 := by push_cast; rfl
    rw [hcast, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
    have hXpow : ((X : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 5) = (X : ℝ) ^ ((4 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
      norm_num
    rw [hXpow]
  have hub :
      ∑ m ∈ I, ArithmeticFunction.vonMangoldt (m ^ 4 + 5040) < c * (X : ℝ) ^ ((9 : ℝ) / 10) := by
    calc ∑ m ∈ I, ArithmeticFunction.vonMangoldt (m ^ 4 + 5040)
        = ∑ m ∈ I_lo, ArithmeticFunction.vonMangoldt (m ^ 4 + 5040) +
          ∑ m ∈ I_hi, ArithmeticFunction.vonMangoldt (m ^ 4 + 5040) := hsplit
      _ ≤ K₂ + ((2 * X ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / (5 : ℕ)) * Real.log ((2 * X ^ 4 : ℕ) : ℝ) :=
          add_le_add hlo_le hhi_le
      _ = K₂ + (2 : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) * Real.log (2 * (X : ℝ) ^ 4) := by
          rw [hrewrite]
      _ < c * (X : ℝ) ^ ((9 : ℝ) / 10) := hB₂ X hX_B₂
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a159082.main := by
  intro hH1 hH2 hH3
  have hprime : {k : ℕ | k ∈ OMA.S_oeis_a159082.a159082Set ∧ k.Prime}.Infinite :=
    infinite_prime_terms_of_H1 hH1
  have hall : OMA.S_oeis_a159082.a159082Set.Infinite :=
    hprime.mono (fun _ hk => hk.1)
  have hquart : {m : ℕ | 0 < m ∧ (m ^ 4 + 5040).Prime}.Infinite :=
    infinite_quartic_of_H2_H3 hH2 hH3
  have hsq : {k : ℕ | k ∈ OMA.S_oeis_a159082.a159082Set ∧ IsSquare k}.Infinite := by
    refine Set.infinite_of_injOn_mapsTo (f := fun m : ℕ => m ^ 2) ?_ ?_ hquart
    · intro a _ b _ hab
      exact Nat.pow_left_injective (by norm_num) hab
    · intro m hm
      obtain ⟨hm0, hmp⟩ := hm
      refine ⟨?_, ⟨m, by ring⟩⟩
      simp only [OMA.S_oeis_a159082.a159082Set, Set.mem_ofPred_eq, factorial_seven]
      exact ⟨pow_pos hm0 2, by rwa [show (m ^ 2) ^ 2 = m ^ 4 by ring]⟩
  exact ⟨hall, hprime, hsq⟩

end OMA.R_oeis_a159082_R3
