import OMAStatements.S_mo_264605

/-!
# mo-264605 — elementary proof and checked reduction

Let N = floor(x), Y = floor(sqrt(N)), and d(n) = card(divisors n).
Write H(T) = sum_{1 ≤ k ≤ T} 1/k for real T ≥ 1, and define

  C(U,V) = sum_{a ≤ U, b ≤ V, gcd(a,b)=1} 1/(ab).
  P(N) = sum_{2 ≤ n ≤ N} d(n) d(n-1).
  Q(N) = sum_{q ≤ N} [sum_{n ≤ N, gcd(n,q)=1} d(n)] / phi(q).

All sums start at 1 unless stated otherwise. A finite sum rearrangement
gives x * average(x) = N + P(N) - Q(N). The term N comes from n = 1.
For n ≥ 2, the congruence n = 1 mod q is equivalent to q dividing n-1.

## Divisor-product term

Pair each divisor with its complementary divisor, so
d(n) = 2 sum_{a ≤ sqrt(n), a | n} 1 - 1_{n is a square}.
In the product for P(N), the total error from dropping the square
corrections is O(N). There are at most 2Y affected indices, and
d(n), d(n-1) ≤ 2Y.

Swap the remaining sums. For a,b ≤ Y the inner count is over
max(2,a²,b²+1) ≤ n ≤ N, with a | n and b | n-1. When gcd(a,b) > 1
the count is zero. Otherwise the Chinese remainder theorem gives one
residue class modulo ab. The count then differs from N/(ab) by
O(1 + (a²+b²)/(ab)), including the case of an empty interval.

The total error is O(Y² + (sum_{a≤Y} a) H(Y)) = O(N log N). Thus

  P(N) = 4N C(Y,Y) + O(N log N).

## Principal term

Let A_q(t) count the integers 1 ≤ b ≤ t coprime to q. Inclusion-exclusion
over the distinct primes of q gives A_q(t) = t phi(q)/q + O(d(q)).
The bound is uniform in q and t, since the error is at most one per
squarefree divisor of q.

The divisor-pair hyperbola identity is exact:

  sum_{n≤N, gcd(n,q)=1} d(n)
    = 2 sum_{a≤Y, gcd(a,q)=1} A_q(N/a) - A_q(Y)^2.

Every divisor pair of product at most N has a coordinate at most Y.
Pairs with both coordinates at most Y contribute A_q(Y)^2 to the overlap.
Since A_q(Y) ≤ Y and A_q(Y) ≤ Y phi(q)/q + d(q),

  A_q(Y)^2 / phi(q) ≤ Y²/q + Y d(q)/phi(q).

The error after summing over q is O(N H(N) + Y sum_{q≤N} d(q)/phi(q)).
To bound the second sum, use q/phi(q) ≤ 2^omega(q) ≤ d(q) and
d(q)^2 ≤ d_4(q), where d_4 counts ordered factorizations into four factors.
For the latter inequality, an ordered divisor pair (u,v) injects into
(gcd(u,v), u/gcd(u,v), v/gcd(u,v), q/lcm(u,v)).
Hence sum_{q≤N} d(q)/phi(q) ≤ H(N)^4 and Y H(N)^4 = O(N log N).
The main term retains 1/q after the totient cancels, giving

  Q(N) = 2N C(Y,N) + O(N log N).

## Cancellation

Möbius inversion on gcd(a,b) gives

  C(U,V) = sum_{d≤min(U,V)} mu(d)/d² * H(U/d) * H(V/d).

Use this identity twice with U = Y. Then 2 C(Y,Y) - C(Y,N) equals

  sum_{d≤Y} mu(d)/d² * H(Y/d) * (2 H(Y/d) - H(N/d)).

Integral comparison gives 0 ≤ H(T) - log T ≤ 1 for T ≥ 1.
Also Y² ≤ N < (Y+1)² ≤ 4Y², so |2 log Y - log N| ≤ log 4.
Consequently the bracket has absolute value at most
log d + log 4 + 3. The factor H(Y/d) is at most 1 + log Y.
The sum of (1 + log d)/d² converges by integral comparison. Therefore
2 C(Y,Y) - C(Y,N) = O(log N). This cancels the main terms of P and Q.
No evaluation of the series sum mu(d)/d² is needed.

Since N ≤ x and log N ≤ log x for x ≥ 2, dividing by x gives
average(x) = O(log x). -/

namespace OMA.S_mo_264605

open scoped BigOperators
open Filter

private noncomputable def divisorProductSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, (n.divisors.card : ℝ) * ((n - 1).divisors.card : ℝ)

private noncomputable def principalSum (N : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 N,
    (∑ n ∈ Finset.Icc 1 N, if n.Coprime q then (n.divisors.card : ℝ) else 0) /
      (q.totient : ℝ)

private theorem split_character_term {q n : ℕ} (hq : 0 < q) :
    characterTotal q n * (n.divisors.card : ℝ) / (q.totient : ℝ) =
      (if n % q = 1 % q then (n.divisors.card : ℝ) else 0) -
        (if n.Coprime q then (n.divisors.card : ℝ) else 0) / (q.totient : ℝ) := by
  have hphi : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hq))
  unfold characterTotal
  split_ifs <;> field_simp <;> ring

private theorem divisor_filter_eq {n N : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    (Finset.Icc 1 N).filter (fun q => n % q = 1 % q) = (n - 1).divisors := by
  classical
  have hsub : 0 < n - 1 := by omega
  ext q
  have hm : (n % q = 1 % q) ↔ q ∣ n - 1 :=
    (show n % q = 1 % q ↔ 1 % q = n % q from eq_comm).trans
      (Nat.modEq_iff_dvd' (n := q) (a := 1) (b := n) (by omega))
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, hm]
  constructor
  · rintro ⟨_, hd⟩
    exact ⟨hd, Nat.ne_of_gt hsub⟩
  · rintro ⟨hd, _⟩
    refine ⟨?_, hd⟩
    have hq := Nat.le_of_dvd hsub hd
    have hq0 : q ≠ 0 := by
      intro hz
      simp [hz, Nat.ne_of_gt hsub] at hd
    omega

private theorem average_eq {x : ℝ} (hN : 1 ≤ ⌊x⌋₊) :
    average x = ((⌊x⌋₊ : ℝ) + divisorProductSum ⌊x⌋₊ - principalSum ⌊x⌋₊) / x := by
  classical
  unfold average
  congr 1
  calc
    _ = (∑ q ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          if n % q = 1 % q then (n.divisors.card : ℝ) else 0) -
        principalSum ⌊x⌋₊ := by
      unfold principalSum
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      exact split_character_term (Finset.mem_Icc.mp hq).1
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      have hIcc : Finset.Icc 1 ⌊x⌋₊ = insert 1 (Finset.Icc 2 ⌊x⌋₊) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      nth_rw 1 [hIcc]
      rw [Finset.sum_insert (by simp)]
      have hone : (∑ q ∈ Finset.Icc 1 ⌊x⌋₊,
          if (1 : ℕ) % q = 1 % q then ((1 : ℕ).divisors.card : ℝ) else 0) =
          (⌊x⌋₊ : ℝ) := by simp
      rw [hone]
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.sum_filter, divisor_filter_eq (Finset.mem_Icc.mp hn).1
        (Finset.mem_Icc.mp hn).2]
      simp [mul_comm]

private theorem average_isBigO_of_integer_bound
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ N : ℕ, 2 ≤ N →
      |divisorProductSum N - principalSum N| ≤ C * (N : ℝ) * Real.log N) :
    Asymptotics.IsBigO atTop average Real.log := by
  refine Asymptotics.isBigO_iff.mpr ⟨1 + C, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1))] with x hx
  have hx2 : (2 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
  let N := ⌊x⌋₊
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx2)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN := Real.log_le_log hNpos hNx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log x)]
  rw [average_eq (show 1 ≤ N by omega), abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
  change |(N : ℝ) + divisorProductSum N - principalSum N| ≤ _
  rw [add_sub_assoc]
  calc
    _ ≤ |(N : ℝ)| + |divisorProductSum N - principalSum N| := abs_add_le _ _
    _ ≤ (N : ℝ) + C * (N : ℝ) * Real.log N := by
      rw [abs_of_pos hNpos]
      exact add_le_add_right (h N hN) _
    _ ≤ x * Real.log x + C * x * Real.log x := by
      apply add_le_add
      · exact hNx.trans (le_mul_of_one_le_right hxpos.le hlog)
      · exact (mul_le_mul_of_nonneg_left hlogN (mul_nonneg hC hNpos.le)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNx hC) (by linarith))
    _ = (1 + C) * Real.log x * x := by ring

end OMA.S_mo_264605

namespace OMA.S_mo_264605

open scoped BigOperators ArithmeticFunction.Moebius

private noncomputable def floorHarmonic (t : ℝ) : ℝ := harmonic ⌊t⌋₊

private theorem weighted_harmonic_cancellation :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U V : ℝ, 1 ≤ U → U ^ 2 ≤ V → V ≤ 4 * U ^ 2 →
      |∑ d ∈ Finset.Icc 1 ⌊U⌋₊,
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2 * floorHarmonic (U / d) *
          (2 * floorHarmonic (U / d) - floorHarmonic (V / d))| ≤ K * (1 + Real.log U) := by
  let w : ℕ → ℝ := fun d => (d : ℝ) ^ (-3 / 2 : ℝ)
  have hw : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  have hwpos (d : ℕ) : 0 ≤ w d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let B := Real.log 4 + 5
  have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; linarith
  refine ⟨B * ∑' d, w d, mul_nonneg hB (tsum_nonneg hwpos), ?_⟩
  intro U V hU hUV hVU
  have hUpos : 0 < U := by linarith
  have hUsq : U ≤ U ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hU) hUpos.le]
  have hVpos : 0 < V := hUpos.trans_le (hUsq.trans hUV)
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  have hlogVlower := Real.log_le_log (by positivity : 0 < U ^ 2) hUV
  have hlogVupper := Real.log_le_log hVpos hVU
  rw [Real.log_pow] at hlogVlower
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlogVupper
  norm_num at hlogVlower hlogVupper
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊U⌋₊,
        |(ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2 * floorHarmonic (U / d) *
          (2 * floorHarmonic (U / d) - floorHarmonic (V / d))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, (B * (1 + Real.log U)) * w d := by
      apply Finset.sum_le_sum
      intro d hd
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      have hdpos : 0 < (d : ℝ) := by linarith
      have hdU : (d : ℝ) ≤ U :=
        (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ ⌊U⌋₊).trans
          (Nat.floor_le hUpos.le)
      have hUd : 1 ≤ U / d := (one_le_div hdpos).mpr hdU
      have hVd : 1 ≤ V / d := (one_le_div hdpos).mpr (hdU.trans (hUsq.trans hUV))
      have hUdl := log_le_harmonic_floor (U / d) (by positivity)
      have hVdl := log_le_harmonic_floor (V / d) (by positivity)
      have hUdu := harmonic_floor_le_one_add_log (U / d) hUd
      have hVdu := harmonic_floor_le_one_add_log (V / d) hVd
      change Real.log (U / d) ≤ floorHarmonic (U / d) at hUdl
      change Real.log (V / d) ≤ floorHarmonic (V / d) at hVdl
      change floorHarmonic (U / d) ≤ 1 + Real.log (U / d) at hUdu
      change floorHarmonic (V / d) ≤ 1 + Real.log (V / d) at hVdu
      rw [Real.log_div hUpos.ne' hdpos.ne'] at hUdl hUdu
      rw [Real.log_div hVpos.ne' hdpos.ne'] at hVdl hVdu
      have hlogd := Real.log_nonneg hd1
      have hHu : floorHarmonic (U / d) ≤ 1 + Real.log U := by linarith
      have hHpos : 0 ≤ floorHarmonic (U / d) := by
        have := (Real.log_nonneg hUd).trans
          (show Real.log (U / d) ≤ floorHarmonic (U / d) from
            log_le_harmonic_floor _ (by positivity))
        exact this
      have hr : 1 ≤ (d : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow hd1 (by norm_num)
      have hrlog := Real.log_le_rpow_div (x := (d : ℝ)) (ε := (1 / 2 : ℝ))
        hdpos.le (by norm_num)
      have hdiff : |2 * floorHarmonic (U / d) - floorHarmonic (V / d)| ≤
          B * (d : ℝ) ^ (1 / 2 : ℝ) := by
        apply (abs_le.mpr ?_ : _ ≤ Real.log d + Real.log 4 + 3).trans
        · dsimp [B]
          have := mul_le_mul_of_nonneg_left hr (show 0 ≤ Real.log 4 + 3 by linarith)
          linarith
        · constructor <;> linarith
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have hpow : (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ)^2 = w d := by
        dsimp [w]
        rw [← Real.rpow_natCast, ← Real.rpow_sub hdpos]
        norm_num
      rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ)), abs_of_nonneg hHpos]
      calc
        _ ≤ (1 / (d : ℝ)^2) * (1 + Real.log U) * (B * (d : ℝ) ^ (1 / 2 : ℝ)) := by
          gcongr
        _ = _ := by rw [← hpow]; ring
    _ ≤ (B * (1 + Real.log U)) * ∑' d, w d := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ fun d _ => hwpos d) (by positivity)
    _ = _ := by ring

end OMA.S_mo_264605

namespace OMA.S_mo_264605

open scoped BigOperators

private noncomputable def coprimeHarmonic (U V : ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, ∑ b ∈ Finset.Icc 1 ⌊V⌋₊,
    if a.Coprime b then (a : ℝ)⁻¹ * (b : ℝ)⁻¹ else 0

private theorem sum_reciprocals_of_multiples {d : ℕ} (hd : d ≠ 0) (U : ℝ) :
    (∑ a ∈ (Finset.Icc 1 ⌊U⌋₊).filter (d ∣ ·), (a : ℝ)⁻¹) =
      (d : ℝ)⁻¹ * floorHarmonic (U / d) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hdpos := Nat.pos_of_ne_zero hd
  have hfloor : ⌊U / (d : ℝ)⌋₊ = ⌊U⌋₊ / d := by
    rw [← Nat.mul_cast_floor_div_cancel hd (U / (d : ℝ)), div_mul_cancel₀ _ hdR]
  unfold floorHarmonic
  rw [hfloor, harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · exact Nat.mul_pos hdpos hk'.1
    · exact Nat.mul_comm k d ▸ (Nat.le_div_iff_mul_le hdpos).mp hk'.2
  · intro k _ l _ hkl
    exact Nat.eq_of_mul_eq_mul_left hdpos hkl
  · intro a ha
    obtain ⟨haI, k, rfl⟩ := Finset.mem_filter.mp ha
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra! hz
      simp [show k = 0 by omega] at haI
    · exact (Nat.le_div_iff_mul_le hdpos).mpr (Nat.mul_comm d k ▸ (Finset.mem_Icc.mp haI).2)
  · intro k _
    push_cast
    rw [mul_inv_rev, mul_comm]

private theorem coprime_indicator_eq_sum {a b A : ℕ} (ha : 0 < a) (_hb : 0 < b)
    (haA : a ≤ A) :
    (if a.Coprime b then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Icc 1 A,
        if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hG : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
  have h := congrArg (fun f : ArithmeticFunction ℝ => f (a.gcd b))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  change (∑ d ∈ (a.gcd b).divisors, (ArithmeticFunction.moebius d : ℝ)) =
    (if a.Coprime b then (1 : ℝ) else 0) at h
  rw [← h, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hdiv, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hdiv.1 ha, (Nat.le_of_dvd ha hdiv.1).trans haA⟩, hdiv⟩
  · rintro ⟨_, hdiv⟩
    exact ⟨hdiv, hG.ne'⟩

private theorem coprimeHarmonic_eq {U V : ℝ} :
    coprimeHarmonic U V = ∑ d ∈ Finset.Icc 1 ⌊U⌋₊,
      (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2 *
        floorHarmonic (U / d) * floorHarmonic (V / d) := by
  classical
  unfold coprimeHarmonic
  calc
    _ = ∑ a ∈ Finset.Icc 1 ⌊U⌋₊, ∑ b ∈ Finset.Icc 1 ⌊V⌋₊,
        ∑ d ∈ Finset.Icc 1 ⌊U⌋₊,
          (if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℝ) else 0) *
            ((a : ℝ)⁻¹ * (b : ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [← Finset.sum_mul, ← coprime_indicator_eq_sum (Finset.mem_Icc.mp ha).1
        (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp ha).2]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [Finset.sum_comm (s := Finset.Icc 1 ⌊V⌋₊) (t := Finset.Icc 1 ⌊U⌋₊)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
      calc
        _ = (ArithmeticFunction.moebius d : ℝ) *
            ((∑ a ∈ Finset.Icc 1 ⌊U⌋₊, if d ∣ a then (a : ℝ)⁻¹ else 0) *
             (∑ b ∈ Finset.Icc 1 ⌊V⌋₊, if d ∣ b then (b : ℝ)⁻¹ else 0)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          by_cases hda : d ∣ a <;> by_cases hdb : d ∣ b <;> simp [hda, hdb]
        _ = _ := by
          rw [← Finset.sum_filter, ← Finset.sum_filter,
            sum_reciprocals_of_multiples hd0, sum_reciprocals_of_multiples hd0]
          rw [pow_two, div_eq_mul_inv (ArithmeticFunction.moebius d : ℝ), mul_inv_rev]
          ring

private theorem coprimeHarmonic_cancellation :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U V : ℝ, 1 ≤ U → U ^ 2 ≤ V → V ≤ 4 * U ^ 2 →
      |2 * coprimeHarmonic U U - coprimeHarmonic U V| ≤ K * (1 + Real.log U) := by
  obtain ⟨K, hK, h⟩ := weighted_harmonic_cancellation
  refine ⟨K, hK, fun U V hU hUV hVU => ?_⟩
  simp only [coprimeHarmonic_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  convert h U V hU hUV hVU using 2
  apply Finset.sum_congr rfl
  intro d _
  ring

end OMA.S_mo_264605

namespace OMA.S_mo_264605

private theorem card_of_symmetric_pairs (S : Finset (ℕ × ℕ)) (Y : ℕ)
    (hsym : ∀ p : ℕ × ℕ, p.swap ∈ S ↔ p ∈ S)
    (hcover : ∀ p ∈ S, p.1 ≤ Y ∨ p.2 ≤ Y) :
    S.card + (S.filter (fun p => p.1 ≤ Y ∧ p.2 ≤ Y)).card =
      2 * (S.filter (fun p => p.1 ≤ Y)).card := by
  classical
  let L := S.filter (fun p => p.1 ≤ Y)
  let R := S.filter (fun p => p.2 ≤ Y)
  have hmap : L.map (Equiv.prodComm ℕ ℕ).toEmbedding = R := by
    ext ⟨a, b⟩
    simp only [L, R, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_prodComm,
      Finset.mem_filter, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨c, e, ⟨hc, hY⟩, rfl, rfl⟩
      exact ⟨(hsym (c, e)).mpr hc, hY⟩
    · rintro ⟨hab, hY⟩
      exact ⟨b, a, ⟨(hsym (a, b)).mpr hab, hY⟩, rfl, rfl⟩
  have hcard : R.card = L.card := by rw [← hmap, Finset.card_map]
  have hu : L ∪ R = S := by
    ext p
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hp => (hcover p hp).imp
      (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)⟩
  have hi : L ∩ R = S.filter (fun p => p.1 ≤ Y ∧ p.2 ≤ Y) := by
    ext p
    simp only [L, R, Finset.mem_inter, Finset.mem_filter]
    tauto
  have h := Finset.card_union_add_card_inter L R
  rw [hu, hi, hcard, ← two_mul] at h
  exact h

private def smallDivisors (n : ℕ) : Finset ℕ := n.divisors.filter (· ≤ n.sqrt)

private theorem divisor_hyperbola (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card + (if n.sqrt ^ 2 = n then 1 else 0) =
      2 * (smallDivisors n).card := by
  classical
  have h := card_of_symmetric_pairs n.divisorsAntidiagonal n.sqrt
    (fun _ => Nat.swap_mem_divisorsAntidiagonal)
    (fun p hp => Nat.le_sqrt_of_eq_mul (Nat.mem_divisorsAntidiagonal.mp hp).1.symm)
  let e : ℕ ↪ ℕ × ℕ := ⟨fun d => (d, n / d), fun _ _ => congrArg Prod.fst⟩
  have he : n.divisors.map e = n.divisorsAntidiagonal := Nat.map_div_right_divisors
  have hl : (smallDivisors n).map e =
      n.divisorsAntidiagonal.filter (fun p => p.1 ≤ n.sqrt) := by
    rw [← he, Finset.filter_map]
    rfl
  rw [← hl, Finset.card_map, ← he, Finset.card_map, he] at h
  have hcount : (n.divisorsAntidiagonal.filter
      (fun p => p.1 ≤ n.sqrt ∧ p.2 ≤ n.sqrt)).card =
        if n.sqrt ^ 2 = n then 1 else 0 := by
    have hpair (p : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal.filter
        (fun p => p.1 ≤ n.sqrt ∧ p.2 ≤ n.sqrt)) : p = (n.sqrt, n.sqrt) := by
      obtain ⟨hpM, h1, h2⟩ := Finset.mem_filter.mp hp
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hpM).1
      have hsq := Nat.sqrt_le n
      have hp1 : 0 < p.1 := by
        by_contra! hz
        simp [Nat.eq_zero_of_le_zero hz] at hprod
        exact hn hprod.symm
      have hp2 : 0 < p.2 := by
        by_contra! hz
        simp [Nat.eq_zero_of_le_zero hz] at hprod
        exact hn hprod.symm
      apply Prod.ext
      · by_contra! hne
        have hlt := (Nat.mul_lt_mul_of_pos_right (show p.1 < n.sqrt by omega) hp2).trans_le
          (Nat.mul_le_mul_left n.sqrt h2)
        exact (not_lt_of_ge hsq) (hprod ▸ hlt)
      · by_contra! hne
        have hlt := (Nat.mul_lt_mul_of_pos_left (show p.2 < n.sqrt by omega) hp1).trans_le
          (Nat.mul_le_mul_right n.sqrt h1)
        exact (not_lt_of_ge hsq) (hprod ▸ hlt)
    by_cases hs : n.sqrt ^ 2 = n
    · rw [if_pos hs]
      suffices hset : n.divisorsAntidiagonal.filter
          (fun p => p.1 ≤ n.sqrt ∧ p.2 ≤ n.sqrt) = {(n.sqrt, n.sqrt)} by
        simp [hset]
      ext p
      constructor
      · intro hp
        exact Finset.mem_singleton.mpr (hpair p hp)
      · intro hp
        rw [Finset.mem_singleton.mp hp]
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by simpa [pow_two] using hs, hn⟩, le_rfl, le_rfl⟩
    · rw [if_neg hs, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hpM := (Finset.mem_filter.mp hp).1
      rw [hpair p hp] at hpM
      exact hs (by simpa [pow_two] using (Nat.mem_divisorsAntidiagonal.mp hpM).1)
  rw [hcount] at h
  exact h

end OMA.S_mo_264605

namespace OMA.S_mo_264605

open scoped BigOperators

private noncomputable def coprimeCount (q : ℕ) (t : ℝ) : ℝ :=
  ((Finset.Icc 1 ⌊t⌋₊).filter (q.Coprime ·)).card

private theorem card_multiples {d N : ℕ} (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
  have hc : (Finset.Icc 1 (N / d)).card = N / d := by simp
  rw [← hc]
  refine Finset.card_nbij (fun a => a / d) ?_ ?_ ?_
  · intro a ha
    obtain ⟨haI, k, rfl⟩ := Finset.mem_filter.mp ha
    change d * k / d ∈ Finset.Icc 1 (N / d)
    rw [Nat.mul_div_cancel_left _ hd]
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra! hz
      simp [show k = 0 by omega] at haI
    · have ht := (Finset.mem_Icc.mp haI).2
      exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  · intro a ha b hb hab
    have ha' := Nat.div_mul_cancel (Finset.mem_filter.mp ha).2
    have hb' := Nat.div_mul_cancel (Finset.mem_filter.mp hb).2
    change a / d = b / d at hab
    rw [hab, hb'] at ha'
    exact ha'.symm
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ hd⟩
    · exact Nat.mul_pos hd hk'.1
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hk'.2

private theorem coprimeCount_eq {q : ℕ} (hq : 0 < q) (t : ℝ) :
    coprimeCount q t = ∑ d ∈ q.divisors,
      (ArithmeticFunction.moebius d : ℝ) * (⌊t / (d : ℝ)⌋₊ : ℝ) := by
  classical
  unfold coprimeCount
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  push_cast
  rw [Finset.sum_filter]
  calc
    _ = ∑ b ∈ Finset.Icc 1 ⌊t⌋₊, ∑ d ∈ Finset.Icc 1 q,
        if d ∣ q ∧ d ∣ b then (ArithmeticFunction.moebius d : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      exact coprime_indicator_eq_sum hq (Finset.mem_Icc.mp hb).1 le_rfl
    _ = _ := by
      rw [Finset.sum_comm]
      have hqfilter : (Finset.Icc 1 q).filter (· ∣ q) = q.divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2, hq.ne'⟩, fun h =>
          ⟨⟨Nat.pos_of_dvd_of_pos h.1 hq, Nat.le_of_dvd hq h.1⟩, h.1⟩⟩
      rw [← hqfilter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hdq : d ∣ q
      · simp only [hdq, true_and, if_true]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
        rw [card_multiples hdpos]
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
        rw [← Nat.mul_cast_floor_div_cancel hdpos.ne' (t / (d : ℝ)), div_mul_cancel₀ _ hdR]
      · simp [hdq]

private theorem coprimeCount_at_self (q : ℕ) :
    coprimeCount q q = (q.totient : ℝ) := by
  change (((Finset.Icc 1 ⌊(q : ℝ)⌋₊).filter (q.Coprime ·)).card : ℝ) = _
  rw [Nat.floor_natCast]
  exact_mod_cast (show ((Finset.Icc 1 q).filter (q.Coprime ·)).card = q.totient from by
    rw [← Nat.filter_coprime_Ico_eq_totient q 1]
    congr 2
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega)

private theorem coprimeCount_error {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    |coprimeCount q t - t * q.totient / q| ≤ (q.divisors.card : ℝ) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hphi : (q.totient : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((q : ℝ) / d) := by
    rw [← coprimeCount_at_self q, coprimeCount_eq hq]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
    have hdR : (d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    have heq : (q : ℝ) / d = (k : ℝ) := by rw [hk, Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ hdR]
    rw [heq, Nat.floor_natCast]
  rw [coprimeCount_eq hq, div_eq_mul_inv (t * _), mul_assoc,
    mul_comm _ ((q : ℝ)⁻¹), ← mul_assoc, hphi, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ q.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdpos : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have heq : t * (q : ℝ)⁻¹ * ((ArithmeticFunction.moebius d : ℝ) * ((q : ℝ) / d)) =
          (ArithmeticFunction.moebius d : ℝ) * (t / d) := by
        field_simp
      rw [heq, ← mul_sub, abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have ht0 : 0 ≤ t / (d : ℝ) := div_nonneg ht hdpos.le
      have hfloor : |(⌊t / (d : ℝ)⌋₊ : ℝ) - t / d| ≤ 1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
        linarith [Nat.lt_floor_add_one (a := t / (d : ℝ))]
      exact mul_le_one₀ hmu (abs_nonneg _) hfloor
    _ = _ := by simp

end OMA.S_mo_264605

namespace OMA.S_mo_264605

open scoped BigOperators

private theorem coprime_divisor_hyperbola (q N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, if n.Coprime q then (n.divisors.card : ℝ) else 0) +
        coprimeCount q (N.sqrt : ℝ)^2 =
      2 * (∑ a ∈ Finset.Icc 1 N.sqrt,
        if q.Coprime a then coprimeCount q ((N : ℝ) / a) else 0) := by
  classical
  let S := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun p : ℕ × ℕ => p.1 * p.2 ≤ N ∧ q.Coprime p.1 ∧ q.Coprime p.2)
  have hS {a b : ℕ} : (a,b) ∈ S ↔ 0 < a ∧ 0 < b ∧ a * b ≤ N ∧ q.Coprime a ∧ q.Coprime b := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · tauto
    · rintro ⟨ha, hb, hab, hqa, hqb⟩
      refine ⟨⟨⟨ha, ?_⟩, hb, ?_⟩, hab, hqa, hqb⟩
      · exact (Nat.le_mul_of_pos_right _ hb).trans hab
      · exact (Nat.le_mul_of_pos_left _ ha).trans hab
  have hsym (p : ℕ × ℕ) : p.swap ∈ S ↔ p ∈ S := by
    obtain ⟨a,b⟩ := p
    simp only [Prod.swap_prod_mk, hS, Nat.mul_comm b a]
    tauto
  have hcover (p : ℕ × ℕ) (hp : p ∈ S) : p.1 ≤ N.sqrt ∨ p.2 ≤ N.sqrt := by
    obtain ⟨a,b⟩ := p
    exact (Nat.le_sqrt_of_eq_mul (a := a*b) rfl).imp
      (fun h => h.trans (Nat.sqrt_le_sqrt (hS.mp hp).2.2.1))
      (fun h => h.trans (Nat.sqrt_le_sqrt (hS.mp hp).2.2.1))
  have hpair := card_of_symmetric_pairs S N.sqrt hsym hcover
  have hfull : (S.card : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, if n.Coprime q then (n.divisors.card : ℝ) else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.1 * p.2)
      (t := Finset.Icc 1 N) (by
        rintro ⟨a,b⟩ hp
        obtain ⟨ha, hb, hab, _⟩ := hS.mp hp
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha hb, hab⟩), Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    by_cases hc : n.Coprime q
    · rw [if_pos hc]
      suffices he : S.filter (fun p => p.1 * p.2 = n) = n.divisorsAntidiagonal by
        rw [he, ← Nat.map_div_right_divisors, Finset.card_map]
      ext ⟨a,b⟩
      simp only [Finset.mem_filter, hS, Nat.mem_divisorsAntidiagonal]
      constructor
      · rintro ⟨_, he⟩
        exact ⟨he, Nat.ne_of_gt hn'.1⟩
      · rintro ⟨rfl, hprod⟩
        have hco := Nat.coprime_mul_iff_right.mp hc.symm
        have ha : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul hprod)
        have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul hprod)
        exact ⟨⟨ha, hb, hn'.2, hco⟩, rfl⟩
    · rw [if_neg hc]
      have he : S.filter (fun p => p.1 * p.2 = n) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨a,b⟩ hp
        obtain ⟨hmem, rfl⟩ := Finset.mem_filter.mp hp
        exact hc (Nat.coprime_mul_iff_right.mpr (hS.mp hmem).2.2.2).symm
      simp [he]
  have hboth : ((S.filter (fun p => p.1 ≤ N.sqrt ∧ p.2 ≤ N.sqrt)).card : ℝ) =
      coprimeCount q (N.sqrt : ℝ)^2 := by
    unfold coprimeCount
    rw [Nat.floor_natCast, ← Nat.cast_pow, pow_two, ← Finset.card_product]
    congr 2
    ext ⟨a,b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, hS]
    constructor
    · tauto
    · rintro ⟨⟨⟨ha, hA⟩, hqa⟩, ⟨⟨hb, hB⟩, hqb⟩⟩
      exact ⟨⟨ha, hb, (Nat.mul_le_mul hA hB).trans (Nat.sqrt_le N), hqa, hqb⟩, hA, hB⟩
  have hleft : ((S.filter (fun p => p.1 ≤ N.sqrt)).card : ℝ) =
      ∑ a ∈ Finset.Icc 1 N.sqrt,
        if q.Coprime a then coprimeCount q ((N : ℝ) / a) else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.Icc 1 N.sqrt) (by
      rintro ⟨a,b⟩ hp
      exact Finset.mem_Icc.mpr ⟨(hS.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩), Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    by_cases hqa : q.Coprime a
    · rw [if_pos hqa]
      unfold coprimeCount
      rw [Nat.floor_div_eq_div]
      congr 1
      refine Finset.card_nbij Prod.snd ?_ ?_ ?_
      · rintro ⟨u,v⟩ hp
        obtain ⟨hmem, rfl⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hv, hav, _, hqv⟩ := hS.mp (Finset.mem_filter.mp hmem).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨hv, (Nat.le_div_iff_mul_le ha'.1).mpr (by rwa [Nat.mul_comm])⟩, hqv⟩
      · rintro ⟨u,v⟩ hu ⟨u',v'⟩ hu' h
        exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hu').2.symm) h
      · intro b hb
        obtain ⟨hbI, hqb⟩ := Finset.mem_filter.mp hb
        have hb' := Finset.mem_Icc.mp hbI
        have hmul : a * b ≤ N := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le ha'.1).mp hb'.2
        exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨hS.mpr ⟨ha'.1, hb'.1, hmul, hqa, hqb⟩, ha'.2⟩, rfl⟩, rfl⟩
    · rw [if_neg hqa]
      have he : (S.filter (fun p => p.1 ≤ N.sqrt)).filter (fun p => p.1 = a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨u,v⟩ hp
        obtain ⟨hp, rfl⟩ := Finset.mem_filter.mp hp
        exact hqa (hS.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.2.2.1
      simp [he]
  have hr : (S.card : ℝ) +
      ((S.filter (fun p => p.1 ≤ N.sqrt ∧ p.2 ≤ N.sqrt)).card : ℝ) =
      2 * ((S.filter (fun p => p.1 ≤ N.sqrt)).card : ℝ) := by exact_mod_cast hpair
  simpa only [hfull, hboth, hleft] using hr

end OMA.S_mo_264605

namespace OMA.S_mo_264605

open scoped BigOperators

private theorem residue_interval_error {lo hi r m : ℕ} (hm : 0 < m) (h : lo ≤ hi) :
    |(((Finset.Ico lo hi).filter (fun n => n ≡ r [MOD m])).card : ℝ) -
      ((hi : ℝ) - lo) / m| ≤ 1 := by
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  let a : ℚ := ((lo : ℚ) - r) / m
  let b : ℚ := ((hi : ℚ) - r) / m
  have hab : a ≤ b := by
    apply div_le_div_of_nonneg_right _ hmQ.le
    exact sub_le_sub_right (by exact_mod_cast h) _
  have hcInt : (((Finset.Ico lo hi).filter (fun n => n ≡ r [MOD m])).card : ℤ) =
      ⌈b⌉ - ⌈a⌉ := by
    rw [Nat.Ico_filter_modEq_card _ _ hm]
    change max (⌈b⌉ - ⌈a⌉) 0 = _
    exact max_eq_left (sub_nonneg.mpr (Int.ceil_mono hab))
  have hc : (((Finset.Ico lo hi).filter (fun n => n ≡ r [MOD m])).card : ℚ) =
      (⌈b⌉ : ℚ) - (⌈a⌉ : ℚ) := by exact_mod_cast hcInt
  have hrat : |(((Finset.Ico lo hi).filter (fun n => n ≡ r [MOD m])).card : ℚ) -
      ((hi : ℚ) - lo) / m| ≤ 1 := by
    have hdiff : b - a = ((hi : ℚ) - lo) / m := by dsimp [b, a]; rw [← sub_div]; ring_nf
    rw [hc, ← hdiff]
    apply abs_le.mpr
    constructor <;> linarith [Int.le_ceil a, Int.le_ceil b, Int.ceil_lt_add_one a, Int.ceil_lt_add_one b]
  have hr := (Rat.cast_le (K := ℝ)).mpr hrat
  push_cast at hr
  exact hr

private theorem congruence_pair_class {a b : ℕ}
    (hc : a.Coprime b) :
    ∃ r : ℕ, ∀ n : ℕ, 1 ≤ n →
      ((a ∣ n ∧ b ∣ n - 1) ↔ n ≡ r [MOD (a*b)]) := by
  let r := Nat.chineseRemainder hc 0 1
  refine ⟨r, fun n hn => ?_⟩
  have h1 : b ∣ n - 1 ↔ n ≡ 1 [MOD b] :=
    (Nat.modEq_iff_dvd' hn).symm.trans Nat.ModEq.comm
  rw [← Nat.modEq_zero_iff_dvd, h1]
  constructor
  · rintro ⟨h0,h1⟩
    exact Nat.chineseRemainder_modEq_unique hc h0 h1
  · intro h
    exact ⟨(h.of_dvd (dvd_mul_right _ _)).trans r.prop.1,
      (h.of_dvd (dvd_mul_left _ _)).trans r.prop.2⟩

private theorem congruence_pair_coprime {a b n : ℕ} (hn : 1 ≤ n)
    (ha : a ∣ n) (hb : b ∣ n - 1) : a.Coprime b := by
  have ha' := (Nat.gcd_dvd_left a b).trans ha
  have hb' := (Nat.gcd_dvd_right a b).trans hb
  have h1 : a.gcd b ∣ 1 := by
    convert Nat.dvd_sub ha' hb' using 1
    omega
  exact Nat.dvd_one.mp h1

end OMA.S_mo_264605

namespace OMA.S_mo_264605

open scoped BigOperators

private def shiftedPairCount (N a b : ℕ) : ℕ :=
  ((Finset.Ico (max 2 (max (a^2) (b^2 + 1))) (N+1)).filter
    (fun n => a ∣ n ∧ b ∣ n-1)).card

private theorem shiftedPairCount_error {N a b : ℕ} (hN : 2 ≤ N)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (haY : a ≤ N.sqrt) (hbY : b ≤ N.sqrt) :
    |(shiftedPairCount N a b : ℝ) -
        (if a.Coprime b then (N : ℝ) / (a * b) else 0)| ≤
      2 + (a : ℝ) / b + (b : ℝ) / a := by
  let L := max 2 (max (a^2) (b^2 + 1))
  have hL : L ≤ N+1 := by
    have hA := Nat.le_sqrt'.mp haY
    have hB := Nat.le_sqrt'.mp hbY
    dsimp [L]
    omega
  have hL2 : 2 ≤ L := le_max_left _ _
  have hLabs : ((L : ℝ) - 1) ≤ (a : ℝ)^2 + (b : ℝ)^2 + 1 := by
    dsimp [L]
    push_cast
    rw [sub_le_iff_le_add, max_le_iff, max_le_iff]
    exact ⟨by linarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)], by constructor <;> linarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]⟩
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  by_cases hc : a.Coprime b
  · obtain ⟨r, hr⟩ := congruence_pair_class hc
    have hf : (Finset.Ico L (N+1)).filter (fun n => a ∣ n ∧ b ∣ n-1) =
        (Finset.Ico L (N+1)).filter (fun n => n ≡ r [MOD (a*b)]) := by
      ext n
      simp only [Finset.mem_filter]
      exact and_congr_right fun hn => hr n (by have := (Finset.mem_Ico.mp hn).1; omega)
    unfold shiftedPairCount
    change |(((Finset.Ico L (N+1)).filter (fun n => a ∣ n ∧ b ∣ n-1)).card : ℝ) -
        (if a.Coprime b then (N : ℝ) / (a * b) else 0)| ≤ _
    rw [hf, if_pos hc]
    have hres := residue_interval_error (r := r) (Nat.mul_pos ha hb) hL
    push_cast at hres
    have hdiff : ((N : ℝ) + 1 - (L : ℝ)) / ((a : ℝ) * b) - (N : ℝ) / (a * b) =
        -(((L : ℝ) - 1) / ((a : ℝ) * b)) := by
      rw [← sub_div, ← neg_div]
      congr 1
      ring
    have hLnonneg : 0 ≤ (L : ℝ) - 1 := by
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
      linarith
    have hden : 1 ≤ (a : ℝ) * b := by
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
      simpa using mul_le_mul ha' hb' zero_le_one haR.le
    calc
      _ ≤ |(((Finset.Ico L (N+1)).filter (fun n => n ≡ r [MOD (a*b)])).card : ℝ) -
            ((N : ℝ) + 1 - L) / ((a : ℝ) * b)| +
          |((N : ℝ) + 1 - L) / ((a : ℝ) * b) - (N : ℝ) / ((a : ℝ) * b)| := abs_sub_le _ _ _
      _ ≤ 1 + ((L : ℝ) - 1) / ((a : ℝ) * b) := by
        rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hLnonneg (by positivity))]
        gcongr
      _ ≤ 1 + ((a : ℝ)^2 + (b : ℝ)^2 + 1) / ((a : ℝ) * b) := by gcongr
      _ ≤ _ := by
        rw [add_div, add_div]
        have haDiv : (a : ℝ)^2 / ((a : ℝ) * b) = a / b := by field_simp
        have hbDiv : (b : ℝ)^2 / ((a : ℝ) * b) = b / a := by field_simp
        rw [haDiv, hbDiv]
        have hone := (div_le_one (show 0 < (a : ℝ) * b by positivity)).mpr hden
        linarith
  · rw [if_neg hc]
    have hz : shiftedPairCount N a b = 0 := by
      unfold shiftedPairCount
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hnI, ha', hb'⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hnI).1; omega
      exact hc (congruence_pair_coprime hn1 ha' hb')
    simp [hz]
    positivity

private theorem smallDivisors_filter {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    smallDivisors n = (Finset.Icc 1 N.sqrt).filter (fun a => a^2 ≤ n ∧ a ∣ n) := by
  ext a
  simp only [smallDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd, _⟩, hsmall⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, hsmall.trans (Nat.sqrt_le_sqrt hnN)⟩,
      Nat.le_sqrt'.mp hsmall, hd⟩
  · rintro ⟨_, hs, hd⟩
    exact ⟨⟨hd, hn.ne'⟩, Nat.le_sqrt'.mpr hs⟩

private theorem shiftedPairCount_eq (N a b : ℕ) :
    shiftedPairCount N a b =
      ((Finset.Icc 2 N).filter
        (fun n => (a^2 ≤ n ∧ a ∣ n) ∧ (b^2 ≤ n-1 ∧ b ∣ n-1))).card := by
  unfold shiftedPairCount
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, max_le_iff]
  omega

private theorem sum_small_divisor_products (N : ℕ) :
    (∑ n ∈ Finset.Icc 2 N, ((smallDivisors n).card : ℝ) * ((smallDivisors (n-1)).card : ℝ)) =
      ∑ a ∈ Finset.Icc 1 N.sqrt, ∑ b ∈ Finset.Icc 1 N.sqrt, (shiftedPairCount N a b : ℝ) := by
  classical
  calc
    _ = ∑ n ∈ Finset.Icc 2 N, ∑ a ∈ Finset.Icc 1 N.sqrt, ∑ b ∈ Finset.Icc 1 N.sqrt,
        if (a^2 ≤ n ∧ a ∣ n) ∧ (b^2 ≤ n-1 ∧ b ∣ n-1) then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      rw [smallDivisors_filter (by omega) hn'.2,
        smallDivisors_filter (by omega) (show n-1 ≤ N by omega)]
      rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum]
      push_cast
      simp_rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases ha : a^2 ≤ n ∧ a ∣ n <;> by_cases hb : b^2 ≤ n-1 ∧ b ∣ n-1 <;>
        simp [ha, hb]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [shiftedPairCount_eq, Finset.card_eq_sum_ones, Nat.cast_sum]
      push_cast
      rw [Finset.sum_filter]

end OMA.S_mo_264605

namespace OMA.S_mo_264605

open scoped BigOperators

private def squareIndicator (n : ℕ) : ℝ := if n.sqrt^2 = n then 1 else 0

private theorem sum_square_indicators (N k : ℕ) (hk : k ≤ 1) :
    (∑ n ∈ Finset.Icc 2 N, squareIndicator (n-k)) ≤ (N.sqrt : ℝ) := by
  rw [show (∑ n ∈ Finset.Icc 2 N, squareIndicator (n-k)) =
      (((Finset.Icc 2 N).filter (fun n => (n-k).sqrt^2 = n-k)).card : ℝ) from by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    push_cast
    rw [Finset.sum_filter]
    rfl]
  have hc : ((Finset.Icc 2 N).filter (fun n => (n-k).sqrt^2 = n-k)).card ≤
      (Finset.Icc 1 N.sqrt).card := by
    refine Finset.card_le_card_of_injOn (fun n => (n-k).sqrt) ?_ ?_
    · intro n hn
      have hn' := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Icc.mpr ⟨Nat.sqrt_pos.mpr (by omega), Nat.sqrt_le_sqrt (by omega)⟩
    · intro n hn m hm heq
      obtain ⟨hnI, hnS⟩ := Finset.mem_filter.mp hn
      obtain ⟨hmI, hmS⟩ := Finset.mem_filter.mp hm
      change (n-k).sqrt = (m-k).sqrt at heq
      have h := congrArg (· ^ 2) heq
      rw [hnS, hmS] at h
      have hn' := (Finset.mem_Icc.mp hnI).1
      have hm' := (Finset.mem_Icc.mp hmI).1
      omega
  exact_mod_cast (show _ ≤ N.sqrt from hc.trans_eq (by simp))

private theorem smallDivisors_card_le {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (smallDivisors n).card ≤ N.sqrt := by
  rw [smallDivisors_filter hn hnN]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

private theorem divisorSquare_correction {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) + squareIndicator n = 2 * ((smallDivisors n).card : ℝ) := by
  have h := divisor_hyperbola n hn.ne'
  unfold squareIndicator
  split_ifs at h ⊢ <;> exact_mod_cast h

private theorem divisorProductSum_square_error (N : ℕ) :
    |divisorProductSum N -
      4 * (∑ a ∈ Finset.Icc 1 N.sqrt, ∑ b ∈ Finset.Icc 1 N.sqrt, (shiftedPairCount N a b : ℝ))|
        ≤ 4 * N := by
  rw [← sum_small_divisor_products, divisorProductSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hy2 : (N.sqrt : ℝ)^2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.Icc 2 N, 2 * (N.sqrt : ℝ) *
         (squareIndicator n + squareIndicator (n-1)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnI := Finset.mem_Icc.mp hn
      have hd := divisorSquare_correction (n := n) (by omega)
      have he := divisorSquare_correction (n := n-1) (by omega)
      have hs : ((smallDivisors n).card : ℝ) ≤ (N.sqrt : ℝ) := by
        exact_mod_cast smallDivisors_card_le (by omega : 0 < n) hnI.2
      have ht : ((smallDivisors (n-1)).card : ℝ) ≤ (N.sqrt : ℝ) := by
        exact_mod_cast smallDivisors_card_le (by omega : 0 < n-1) (by omega : n-1 ≤ N)
      let d : ℝ := n.divisors.card
      let e : ℝ := (n-1).divisors.card
      let s : ℝ := (smallDivisors n).card
      let t : ℝ := (smallDivisors (n-1)).card
      change d + squareIndicator n = 2 * s at hd
      change e + squareIndicator (n-1) = 2 * t at he
      change s ≤ _ at hs
      change t ≤ _ at ht
      change |d * e - 4 * (s*t)| ≤ _
      have hIn : 0 ≤ squareIndicator n := by unfold squareIndicator; split_ifs <;> norm_num
      have hIe : 0 ≤ squareIndicator (n-1) := by unfold squareIndicator; split_ifs <;> norm_num
      have hEq : d * e - 4 * (s * t) =
          -(squareIndicator n * (2*t) + d * squareIndicator (n-1)) := by
        rw [show squareIndicator n = 2*s-d by linarith, show squareIndicator (n-1) = 2*t-e by linarith]
        ring
      rw [hEq, abs_neg, abs_of_nonneg (by positivity)]
      calc
        _ ≤ squareIndicator n * (2 * (N.sqrt : ℝ)) +
            (2 * (N.sqrt : ℝ)) * squareIndicator (n-1) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (by linarith) hIn
          · exact mul_le_mul_of_nonneg_right (by linarith) hIe
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h0 : (∑ n ∈ Finset.Icc 2 N, squareIndicator n) ≤ (N.sqrt : ℝ) := by
        simpa using sum_square_indicators N 0 (by omega)
      have h1 := sum_square_indicators N 1 (by omega)
      calc
        _ ≤ 2 * (N.sqrt : ℝ) * ((N.sqrt : ℝ) + (N.sqrt : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity)
        _ = 4 * (N.sqrt : ℝ)^2 := by ring
        _ ≤ _ := by gcongr

private theorem sum_coprime_main (N : ℕ) :
    (∑ a ∈ Finset.Icc 1 N.sqrt, ∑ b ∈ Finset.Icc 1 N.sqrt,
      if a.Coprime b then (N : ℝ) / (a * b) else 0) =
      (N : ℝ) * coprimeHarmonic N.sqrt N.sqrt := by
  unfold coprimeHarmonic
  simp only [Nat.floor_natCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

private theorem shiftedProduct_error {N : ℕ} (hN : 2 ≤ N) :
    |divisorProductSum N - 4 * (N : ℝ) * coprimeHarmonic N.sqrt N.sqrt| ≤
      20 * (N : ℝ) * (1 + Real.log N) := by
  let Y := N.sqrt
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hYpos : 0 < (Y : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr (show 0 < N by omega)
  have hYsq : (Y : ℝ)^2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  have hRec : (∑ a ∈ Finset.Icc 1 Y, (a : ℝ)⁻¹) ≤ 1 + Real.log N := by
    have hYH := harmonic_le_one_add_log Y
    have hsum : (harmonic Y : ℝ) = ∑ a ∈ Finset.Icc 1 Y, (a : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      push_cast
      rfl
    rw [← hsum]
    exact hYH.trans (add_le_add_right (Real.log_le_log hYpos
      (show (Y : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.sqrt_le_self N)) _ )
  have hSum : (∑ a ∈ Finset.Icc 1 Y, (a : ℝ)) ≤ (Y : ℝ)^2 := by
    calc
      _ ≤ ∑ _a ∈ Finset.Icc 1 Y, (Y : ℝ) := by
        exact Finset.sum_le_sum fun a ha => by exact_mod_cast (Finset.mem_Icc.mp ha).2
      _ = _ := by simp [pow_two]
  have hErr : |(∑ a ∈ Finset.Icc 1 Y, ∑ b ∈ Finset.Icc 1 Y, (shiftedPairCount N a b : ℝ)) -
      (N : ℝ) * coprimeHarmonic Y Y| ≤ 2 * (N : ℝ) + 2 * (N : ℝ) * (1 + Real.log N) := by
    rw [← sum_coprime_main, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ a ∈ Finset.Icc 1 Y, ∑ b ∈ Finset.Icc 1 Y,
           (2 + (a : ℝ) / b + (b : ℝ) / a) := by
        apply Finset.sum_le_sum
        intro a ha
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
        exact shiftedPairCount_error hN (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
          (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hb).2
      _ = 2 * (Y : ℝ)^2 + 2 * ((∑ a ∈ Finset.Icc 1 Y, (a : ℝ)) *
          (∑ b ∈ Finset.Icc 1 Y, (b : ℝ)⁻¹)) := by
        simp_rw [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
        simp [pow_two]
        rw [← Finset.mul_sum]
        ring
      _ ≤ _ := by
        have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
        have hrec0 : 0 ≤ ∑ b ∈ Finset.Icc 1 Y, (b : ℝ)⁻¹ :=
          Finset.sum_nonneg fun _ _ => by positivity
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hYsq (by norm_num)
        · rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (hSum.trans hYsq) hRec hrec0 (by positivity)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  let S : ℝ := ∑ a ∈ Finset.Icc 1 Y, ∑ b ∈ Finset.Icc 1 Y, (shiftedPairCount N a b : ℝ)
  have hmid := abs_sub_le (divisorProductSum N) (4 * S) (4 * ((N : ℝ) * coprimeHarmonic Y Y))
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))] at hmid
  rw [mul_assoc]
  exact hmid.trans (by
    have hs := divisorProductSum_square_error N
    change |divisorProductSum N - 4*S| ≤ _ at hs
    change |S - (N : ℝ) * coprimeHarmonic Y Y| ≤ _ at hErr
    nlinarith)

end OMA.S_mo_264605

namespace OMA.S_mo_264605

open scoped BigOperators

private def divisorPairFactors (q a b : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (a.gcd b, a / a.gcd b, b / a.gcd b, q / a.lcm b)

private def productFour (p : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  p.1 * p.2.1 * p.2.2.1 * p.2.2.2

private theorem divisorPairFactors_prod {a b q : ℕ}
    (ha : a ∈ q.divisors) (hb : b ∈ q.divisors) :
    productFour (divisorPairFactors q a b) = q := by
  have hg := Nat.gcd_pos_of_pos_left b (Nat.pos_of_mem_divisors ha)
  have hga := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hgb := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hl := Nat.div_mul_cancel (Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb))
  have h : a.gcd b * (a / a.gcd b) * (b / a.gcd b) = a.lcm b := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      _ = ((a / a.gcd b) * a.gcd b) * ((b / a.gcd b) * a.gcd b) := by ring
      _ = _ := by rw [hga, hgb, Nat.gcd_mul_lcm]
  unfold productFour divisorPairFactors
  change a.gcd b * (a / a.gcd b) * (b / a.gcd b) * (q / a.lcm b) = q
  rw [h, Nat.mul_comm, hl]

private theorem divisor_weight_sum (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, (q.divisors.card : ℝ) / q.totient) ≤
      ((harmonic N : ℚ) : ℝ)^4 := by
  classical
  let I := Finset.Icc 1 N
  let T := I.sigma (fun q => q.divisors ×ˢ q.divisors)
  let F : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ :=
    fun x => divisorPairFactors x.1 x.2.1 x.2.2
  let J := I ×ˢ (I ×ˢ (I ×ˢ I))
  let w : (ℕ × ℕ × ℕ × ℕ) → ℝ := fun p => (productFour p : ℝ)⁻¹
  have hp {x : Σ _ : ℕ, ℕ × ℕ} (hx : x ∈ T) :
      productFour (F x) = x.1 :=
    divisorPairFactors_prod (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).1
      (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).2
  have hInj : (T : Set (Σ _ : ℕ, ℕ × ℕ)).InjOn F := by
    rintro ⟨q,a,b⟩ hx ⟨r,c,d⟩ hy hf
    have hq := hp hx
    have hr := hp hy
    rw [hf, hr] at hq
    change r = q at hq
    subst r
    have hA := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 * p.1) hf
    have hB := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 * p.1) hf
    change (a / a.gcd b) * a.gcd b = (c / c.gcd d) * c.gcd d at hA
    change (b / a.gcd b) * a.gcd b = (d / c.gcd d) * c.gcd d at hB
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hA
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)] at hB
    subst c
    subst d
    rfl
  have hJ : T.image F ⊆ J := by
    intro p hp'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp'
    have hq := Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).1
    rcases he : F x with ⟨g,a,b,c⟩
    have h := hp hx
    rw [he] at h
    change g*a*b*c = x.1 at h
    have hqpos : 0 < g*a*b*c := h ▸ hq.1
    have hg := Nat.pos_of_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hqpos.ne')))
    have ha := Nat.pos_of_ne_zero (right_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul hqpos.ne')))
    have hb := Nat.pos_of_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hqpos.ne'))
    have hc := Nat.pos_of_ne_zero (right_ne_zero_of_mul hqpos.ne')
    have hdN (u : ℕ) (hu : u ∣ x.1) := (Nat.le_of_dvd hq.1 hu).trans hq.2
    simp only [J, Finset.mem_product, I, Finset.mem_Icc]
    exact ⟨⟨hg, hdN _ ⟨a*b*c, by rw [← h]; ring⟩⟩,
      ⟨ha, hdN _ ⟨g*b*c, by rw [← h]; ring⟩⟩,
      ⟨hb, hdN _ ⟨g*a*c, by rw [← h]; ring⟩⟩,
      hc, hdN _ ⟨g*a*b, by rw [← h]; ring⟩⟩
  calc
    _ ≤ ∑ q ∈ I, (q.divisors.card : ℝ)^2 / q := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
      have hphi := Nat.totient_pos.mpr hqpos
      have hqR : 0 < (q : ℝ) := by exact_mod_cast hqpos
      have hphiR : 0 < (q.totient : ℝ) := by exact_mod_cast hphi
      have hbound : q ≤ q.divisors.card * q.totient := by
        calc
          q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
          _ ≤ ∑ _d ∈ q.divisors, q.totient := Finset.sum_le_sum fun d hd =>
            Nat.le_of_dvd hphi (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
          _ = q.divisors.card * q.totient := by simp
      have hboundR : (q : ℝ) ≤ q.divisors.card * (q.totient : ℝ) := by exact_mod_cast hbound
      rw [div_le_div_iff₀ hphiR hqR]
      nlinarith [mul_le_mul_of_nonneg_left hboundR (Nat.cast_nonneg (α := ℝ) q.divisors.card)]
    _ = ∑ x ∈ T, w (F x) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro q hq
      have he (x : ℕ × ℕ) (hx : x ∈ q.divisors ×ˢ q.divisors) :
          w (F ⟨q,x⟩) = (q : ℝ)⁻¹ := by
        exact congrArg (fun k : ℕ => (k : ℝ)⁻¹) (hp (Finset.mem_sigma.mpr ⟨hq,hx⟩))
      rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
        Nat.cast_mul, pow_two, div_eq_mul_inv]
    _ = ∑ p ∈ T.image F, w p := (Finset.sum_image hInj).symm
    _ ≤ ∑ p ∈ J, w p := Finset.sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ => by
      dsimp [w]
      positivity
    _ = _ := by
      have hH : (∑ a ∈ I, (a : ℝ)⁻¹) = (harmonic N : ℝ) := by
        dsimp [I]
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        push_cast
        rfl
      simp_rw [J, Finset.sum_product]
      change (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I, ((a*b*c*d : ℕ) : ℝ)⁻¹) = _
      simp_rw [Nat.cast_mul, mul_inv_rev]
      rw [← hH, pow_succ, pow_succ, pow_two]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro _ _
      apply Finset.sum_congr rfl
      intro _ _
      apply Finset.sum_congr rfl
      intro _ _
      apply Finset.sum_congr rfl
      intro _ _
      ring

end OMA.S_mo_264605

namespace OMA.S_mo_264605

open scoped BigOperators

private theorem coprimeCount_nonneg (q : ℕ) (t : ℝ) : 0 ≤ coprimeCount q t := by
  unfold coprimeCount
  positivity

private theorem principalModulus_error {q : ℕ} (N : ℕ) (hq : 0 < q) :
    |(∑ n ∈ Finset.Icc 1 N, if n.Coprime q then (n.divisors.card : ℝ) else 0) /
        (q.totient : ℝ) -
      2 * (N : ℝ) * (∑ a ∈ Finset.Icc 1 N.sqrt,
        if q.Coprime a then (a : ℝ)⁻¹ * (q : ℝ)⁻¹ else 0)| ≤
      (N : ℝ) / q + 3 * (N.sqrt : ℝ) * ((q.divisors.card : ℝ) / q.totient) := by
  let Y := N.sqrt
  let C : ℝ := q.divisors.card
  let P : ℝ := q.totient
  let D : ℝ := ∑ n ∈ Finset.Icc 1 N, if n.Coprime q then (n.divisors.card : ℝ) else 0
  let T : ℝ := ∑ a ∈ Finset.Icc 1 Y, if q.Coprime a then coprimeCount q ((N : ℝ) / a) else 0
  let M : ℝ := ∑ a ∈ Finset.Icc 1 Y, if q.Coprime a then ((N : ℝ) / a) * P / q else 0
  let J : ℝ := ∑ a ∈ Finset.Icc 1 Y, if q.Coprime a then (a : ℝ)⁻¹ * (q : ℝ)⁻¹ else 0
  let A : ℝ := coprimeCount q Y
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hP : 0 < P := by dsimp [P]; exact_mod_cast Nat.totient_pos.mpr hq
  have hA0 : 0 ≤ A := coprimeCount_nonneg _ _
  have hA1 : A ≤ (Y : ℝ) := by
    unfold A coprimeCount
    rw [Nat.floor_natCast]
    exact_mod_cast ((Finset.card_filter_le (Finset.Icc 1 Y) (q.Coprime ·)).trans_eq (by simp))
  have hA2 : A ≤ (Y : ℝ) * P / q + C := by
    have h := (abs_le.mp (coprimeCount_error hq
      (show 0 ≤ (Y : ℝ) from Nat.cast_nonneg _))).2
    change A - (Y : ℝ) * P / q ≤ C at h
    linarith
  have hA_sq : A^2 ≤ (N : ℝ) * P / q + (Y : ℝ) * C := by
    have hy : (Y : ℝ)^2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
    calc
      A^2 ≤ (Y : ℝ) * A := by rw [pow_two]; gcongr
      _ ≤ (Y : ℝ) * ((Y : ℝ) * P / q + C) := by gcongr
      _ = (Y : ℝ)^2 * P / q + (Y : ℝ) * C := by ring
      _ ≤ _ := by gcongr
  have hM : |T - M| ≤ (Y : ℝ) * C := by
    unfold T M
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ Finset.Icc 1 Y, C := by
        apply Finset.sum_le_sum
        intro a _
        split_ifs
        · exact coprimeCount_error hq (by positivity)
        · simp only [sub_self, abs_zero]
          positivity
      _ = _ := by simp [nsmul_eq_mul]
  have hD : D + A^2 = 2*T := coprime_divisor_hyperbola q N
  have hJ : 2 * M / P = 2 * (N : ℝ) * J := by
    unfold M J
    simp_rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a ha
    have haR : 0 < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    split_ifs
    · field_simp
    · simp
  change |D / P - 2 * (N : ℝ) * J| ≤ (N : ℝ) / q + 3 * (Y : ℝ) * (C/P)
  rw [← hJ, ← sub_div, abs_div, abs_of_pos hP]
  have hEq : D - 2 * M = 2*(T-M) - A^2 := by linarith
  rw [hEq]
  calc
    _ ≤ (2*|T-M| + A^2)/P := by
      apply div_le_div_of_nonneg_right _ hP.le
      exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
        abs_of_nonneg (sq_nonneg A)])
    _ ≤ (2 * ((Y : ℝ)*C) + ((N : ℝ)*P/q + (Y : ℝ)*C))/P := by gcongr
    _ = _ := by field_simp; ring

private theorem principalSum_main (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, 2 * (N : ℝ) * (∑ a ∈ Finset.Icc 1 N.sqrt,
      if q.Coprime a then (a : ℝ)⁻¹ * (q : ℝ)⁻¹ else 0)) =
        2 * (N : ℝ) * coprimeHarmonic N.sqrt N := by
  unfold coprimeHarmonic
  rw [Nat.floor_natCast, Nat.floor_natCast, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact if_congr Nat.coprime_comm rfl rfl

private theorem harmonic_mass_bound {N : ℕ} (hN : 1 ≤ N) :
    (N.sqrt : ℝ) * (harmonic N : ℝ)^4 ≤ (9 : ℝ)^4 * N := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  have hr1 : 1 ≤ (N : ℝ) ^ (1/8 : ℝ) := Real.one_le_rpow hNR (by norm_num)
  have hh : (harmonic N : ℝ) ≤ 9 * (N : ℝ) ^ (1/8 : ℝ) := by
    have h := Real.log_le_rpow_div hN0 (show 0 < (1/8 : ℝ) by norm_num)
    linarith [harmonic_le_one_add_log N]
  have hh0 : 0 ≤ (harmonic N : ℝ) := by
    exact (Real.log_nonneg hNR).trans (by simpa using log_le_harmonic_floor N hN0)
  have hY : (N.sqrt : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by positivity) hN0]
    exact_mod_cast Nat.sqrt_le' N
  calc
    _ ≤ Real.sqrt (N : ℝ) * (9 * (N : ℝ) ^ (1/8 : ℝ))^4 := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1/8 : ℝ)), ← Real.rpow_mul hN0]
      norm_num
      rw [← Real.sqrt_eq_rpow, ← mul_assoc, mul_comm (Real.sqrt (N : ℝ)) _, mul_assoc,
        Real.mul_self_sqrt hN0]

private theorem principalSum_error {N : ℕ} (hN : 1 ≤ N) :
    |principalSum N - 2 * (N : ℝ) * coprimeHarmonic N.sqrt N| ≤
      (1 + 3 * (9 : ℝ)^4) * (N : ℝ) * (1 + Real.log N) := by
  have hH : (∑ a ∈ Finset.Icc 1 N, (a : ℝ)⁻¹) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    push_cast
    rfl
  unfold principalSum
  rw [← principalSum_main, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 N,
        ((N : ℝ) / q + 3 * (N.sqrt : ℝ) * ((q.divisors.card : ℝ) / q.totient)) :=
      Finset.sum_le_sum fun q hq => principalModulus_error N (Finset.mem_Icc.mp hq).1
    _ ≤ (N : ℝ) * (1 + Real.log N) + 3 * ((9 : ℝ)^4 * N) := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv (N : ℝ), ← Finset.mul_sum, hH]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (mul_le_mul_of_nonneg_left (divisor_weight_sum N) (by positivity)).trans
          (harmonic_mass_bound hN)
    _ ≤ _ := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hlog]

end OMA.S_mo_264605

namespace OMA.S_mo_264605

open Filter

private theorem complete_integer_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      |divisorProductSum N - principalSum N| ≤ C * (N : ℝ) * Real.log N := by
  obtain ⟨K, hK, hc⟩ := coprimeHarmonic_cancellation
  let B : ℝ := 20 + (1 + 3 * (9 : ℝ)^4) + 2*K
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨3*B, by positivity, fun N hN => ?_⟩
  let Y := N.sqrt
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos := show 0 < (N : ℝ) by linarith
  have hY : 1 ≤ (Y : ℝ) := by
    exact_mod_cast Nat.sqrt_pos.mpr (show 0 < N by omega)
  have hY2 : (Y : ℝ)^2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  have hY4 : (N : ℝ) ≤ 4 * (Y : ℝ)^2 := by
    have h1 : (N : ℝ) < ((Y : ℝ) + 1)^2 := by
      exact_mod_cast Nat.lt_succ_sqrt' N
    have h2 : (Y : ℝ) + 1 ≤ 2*(Y : ℝ) := by linarith
    have h3 : ((Y : ℝ) + 1)^2 ≤ (2*(Y : ℝ))^2 := by gcongr
    nlinarith
  have hlogY := Real.log_le_log (show 0 < (Y : ℝ) by linarith)
    (show (Y : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.sqrt_le_self N)
  have hcancel : |4 * (N : ℝ) * coprimeHarmonic Y Y -
      2 * (N : ℝ) * coprimeHarmonic Y N| ≤ 2*K*(N : ℝ)*(1 + Real.log N) := by
    rw [show 4 * (N : ℝ) * coprimeHarmonic Y Y - 2 * (N : ℝ) * coprimeHarmonic Y N =
      (2 * (N : ℝ)) * (2 * coprimeHarmonic Y Y - coprimeHarmonic Y N) by ring]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ))]
    calc
      _ ≤ (2 * (N : ℝ)) * (K * (1 + Real.log Y)) := by
        exact mul_le_mul_of_nonneg_left (hc Y N hY hY2 hY4) (by positivity)
      _ ≤ (2 * (N : ℝ)) * (K * (1 + Real.log N)) := by gcongr
      _ = _ := by ring
  have hlogN : (1 : ℝ)/2 ≤ Real.log (N : ℝ) := by
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h2
    exact h2.trans (Real.log_le_log (by norm_num) hNR)
  have hD := shiftedProduct_error hN
  have hP := principalSum_error (show 1 ≤ N by omega)
  let L := 4 * (N : ℝ) * coprimeHarmonic Y Y
  let R := 2 * (N : ℝ) * coprimeHarmonic Y N
  change |divisorProductSum N - L| ≤ _ at hD
  change |principalSum N - R| ≤ _ at hP
  change |L - R| ≤ _ at hcancel
  calc
    _ ≤ |divisorProductSum N - L| + |L - R| + |principalSum N - R| := by
      rw [abs_sub_comm (principalSum N) R]
      exact (abs_sub_le _ R _).trans (add_le_add_left (abs_sub_le _ L _) _)
    _ ≤ B * (N : ℝ) * (1 + Real.log N) := by
      dsimp [B]
      linarith [add_le_add (add_le_add hD hcancel) hP]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (show 1 + Real.log (N : ℝ) ≤ 3 * Real.log N by linarith)
        (mul_nonneg hB hNpos.le)
      exact h.trans_eq (by ring)

private theorem elementary_character_average :
    Asymptotics.IsBigO atTop average Real.log := by
  obtain ⟨C, hC, h⟩ := complete_integer_bound
  exact average_isBigO_of_integer_bound hC h

end OMA.S_mo_264605

theorem OMA.solution : type_of% @OMA.S_mo_264605.main := by
  exact OMA.S_mo_264605.elementary_character_average
