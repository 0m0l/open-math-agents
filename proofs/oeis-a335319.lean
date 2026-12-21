import OMAStatements.S_oeis_a335319

/-!
The positive totient series has Euler factors `(1 - p⁻²)⁻¹ (1 - p⁻¹ + p⁻³) / (1 - p⁻¹)`.
For primes at least 256, a quotient of products of factors `1 - p⁻ᵏ` matches the correction
factor through degree 43 in `p⁻¹`. Euler's transform of the alternating reciprocal power
series gives rational enclosures for the resulting zeta values.
-/

open scoped BigOperators Topology
open Filter Finset

namespace A335319

private noncomputable def a (n : ℕ) : ℝ := ((n : ℝ) * n.totient)⁻¹

private theorem a_nonneg (n : ℕ) : 0 ≤ a n := by unfold a; positivity

private theorem totient_sq_odd (n : ℕ) (h : ¬ 2 ∣ n) : n ≤ n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hne : p ≠ 2 := by
        rintro rfl
        exact h (dvd_pow_self _ hk.ne')
      omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow hp (Nat.succ_pos _), Nat.succ_sub_one]
    have h1 : p ≤ (p - 1) ^ 2 := by
      have hp' : p - 1 + 1 = p := by omega
      have hq : 2 ≤ p - 1 := by omega
      nlinarith
    have hj : 0 < p ^ j := pow_pos hp.pos _
    rw [pow_succ, mul_pow]
    exact Nat.mul_le_mul (by nlinarith) h1
  | coprime m n _ _ hmn ihm ihn =>
    rw [Nat.totient_mul hmn, mul_pow]
    exact Nat.mul_le_mul (ihm fun hm => h (dvd_mul_of_dvd_left hm _))
      (ihn fun hn => h (dvd_mul_of_dvd_right hn _))

private theorem totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨e, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  rw [Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.mpr hr).pow_left _), mul_pow]
  have h := totient_sq_odd r hr
  cases e with
  | zero => simp at *; omega
  | succ e =>
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos _)]
    simp only [Nat.succ_sub_one, mul_one, pow_succ]
    have hle : 2 ^ e ≤ (2 ^ e : ℕ) ^ 2 := by
      have hh : 0 < (2 : ℕ) ^ e := by positivity
      nlinarith
    calc 2 ^ e * 2 * r = 2 * (2 ^ e * r) := by ring
      _ ≤ 2 * ((2 ^ e : ℕ) ^ 2 * r.totient ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hle h)
      _ = _ := by ring

private theorem a_summable : Summable a := by
  refine Summable.of_nonneg_of_le a_nonneg (fun n => ?_)
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have htR : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have h : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by exact_mod_cast totient_sq n
  have hs : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    norm_num
  have hp : (n : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * n.totient := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [hs]
    nlinarith [sq_nonneg (n.totient : ℝ)]
  have he : (n : ℝ) ^ (3 / 2 : ℝ) = n * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnR, Real.rpow_one]
  rw [a, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul, he]
  nlinarith [mul_le_mul_of_nonneg_left hp hnR.le]

private noncomputable def signed (n : ℕ) : ℝ := (-1 : ℝ) ^ n * a n

private theorem signed_summable : Summable signed := by
  refine Summable.of_norm_bounded a_summable (fun n => ?_)
  rw [signed, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (a_nonneg n)]

-- The parity decomposition also occurs in the proof of oeis-a101992.
private theorem a_even_even (n : ℕ) : a (2 * (2 * n)) = a (2 * n) / 4 := by
  rw [a, a, Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 n)]
  push_cast
  rw [div_eq_mul_inv, ← mul_inv]
  congr 1
  ring

private theorem a_even_odd (n : ℕ) : a (2 * (2 * n + 1)) = a (2 * n + 1) / 2 := by
  have h : Nat.Coprime 2 (2 * n + 1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  rw [a, a, Nat.totient_mul h, Nat.totient_two]
  push_cast
  rw [div_eq_mul_inv, ← mul_inv]
  congr 1
  ring

private theorem sum_identity : Summable OMA.S_oeis_a335319.f ∧
    (∑' n, OMA.S_oeis_a335319.f n) = 1 - (∑' n, a n) / 5 := by
  let E := ∑' n, a (2 * n)
  let O := ∑' n, a (2 * n + 1)
  have injE : Function.Injective (fun n : ℕ => 2 * n) := by intro i j h; dsimp at h; omega
  have injO : Function.Injective (fun n : ℕ => 2 * n + 1) := by intro i j h; dsimp at h; omega
  have hE := a_summable.comp_injective injE
  have hO := a_summable.comp_injective injO
  have hEO : E + O = ∑' n, a n := tsum_even_add_odd hE hO
  have hEE := tsum_even_add_odd (f := fun n => a (2 * n))
    (hE.comp_injective injE) (hE.comp_injective injO)
  simp only [a_even_even, a_even_odd, tsum_div_const] at hEE
  change E / 4 + O / 2 = E at hEE
  have hsgn := tsum_even_add_odd (signed_summable.comp_injective injE)
    (signed_summable.comp_injective injO)
  simp only [signed, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul,
    tsum_neg] at hsgn
  change E + -O = ∑' n, signed n at hsgn
  have hf : OMA.S_oeis_a335319.f = fun n => signed n + if n = 1 then 1 else 0 := by
    funext n
    rcases n with _ | _ | n
    · norm_num [OMA.S_oeis_a335319.f, signed, a]
    · norm_num [OMA.S_oeis_a335319.f, signed, a]
    · have h : ¬ n + 1 + 1 < 2 := by omega
      simp [OMA.S_oeis_a335319.f, signed, a, h, div_eq_mul_inv]
  have hsingle : HasSum (fun n : ℕ => if n = 1 then (1 : ℝ) else 0) 1 :=
    hasSum_ite_eq 1 1
  rw [hf]
  refine ⟨signed_summable.add hsingle.summable, ?_⟩
  rw [signed_summable.tsum_add hsingle.summable, hsingle.tsum_eq]
  linarith

private noncomputable def z (k : ℕ) : ℝ := ∑' n : ℕ, ((n : ℝ) ^ k)⁻¹

private theorem z_summable {k : ℕ} (hk : 2 ≤ k) : Summable (fun n : ℕ => ((n : ℝ) ^ k)⁻¹) := by
  simp only [← Real.rpow_natCast]
  exact Real.summable_nat_rpow_inv.mpr (by exact_mod_cast (show 1 < k by omega))

private noncomputable def baseFactor (p k : ℕ) : ℝ := 1 - ((p : ℝ)⁻¹) ^ k

private theorem baseFactor_pos {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k) : 0 < baseFactor p k := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  rw [baseFactor, sub_pos]
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp') hk.ne'

private theorem z_euler {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (baseFactor p k)⁻¹) atTop (𝓝 (z k)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => ((n : ℝ) ^ k)⁻¹
      map_zero' := by simp [zero_pow (show k ≠ 0 by omega)]
      map_one' := by simp
      map_mul' := fun x y => by simp [Nat.cast_mul, mul_pow, mul_comm] }
  have hfn (n : ℕ) : ‖f n‖ = ((n : ℝ) ^ k)⁻¹ := Real.norm_of_nonneg (by
    change 0 ≤ ((n : ℝ) ^ k)⁻¹
    positivity)
  have hh := EulerProduct.eulerProduct_completely_multiplicative (f := f)
    (by simpa only [hfn] using z_summable hk)
  change Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - ((p : ℝ) ^ k)⁻¹)⁻¹)
    atTop (𝓝 (z k)) at hh
  simpa only [baseFactor, inv_pow] using hh

private noncomputable def correction (x : ℝ) : ℝ := (1 - x + x ^ 3) / (1 - x)

private theorem local_a {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, a (p ^ e)) = (baseFactor p 2)⁻¹ * correction ((p : ℝ)⁻¹) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hx : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpR
  have hs : Summable (fun e : ℕ => a (p ^ e)) :=
    a_summable.comp_injective (Nat.pow_right_injective hp.one_lt)
  have he (e : ℕ) : a (p ^ (e + 1)) = (((p : ℝ)⁻¹) ^ 2) ^ e / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [a, Nat.totient_prime_pow hp (Nat.succ_pos _), Nat.succ_sub_one,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one,
      pow_succ]
    have heq : (((p : ℝ)⁻¹) ^ 2) ^ e = (((p : ℝ) ^ e) ^ 2)⁻¹ := by
      simp only [inv_pow]
      rw [← pow_mul, Nat.mul_comm 2 e, pow_mul]
    rw [heq, div_eq_mul_inv, ← mul_inv]
    congr 1
    ring
  rw [hs.tsum_eq_zero_add, tsum_congr he, tsum_div_const, tsum_geometric_of_lt_one (by positivity)
    (pow_lt_one₀ (by positivity) hx (by decide)), baseFactor, correction]
  norm_num [a]
  have hB : 0 < baseFactor p 2 := baseFactor_pos hp.two_le (by decide)
  rw [baseFactor] at hB
  have hC : (↑p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [ne_of_gt hp0, ne_of_gt (sub_pos.mpr hpR), ne_of_gt (sub_pos.mpr hx), ne_of_gt hB, hC]
  ring

private theorem a_euler :
    Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n,
      (baseFactor p 2)⁻¹ * correction ((p : ℝ)⁻¹)) atTop (𝓝 (∑' n, a n)) := by
  have hm {m n : ℕ} (h : m.Coprime n) : a (m * n) = a m * a n := by
    simp only [a, Nat.totient_mul h, Nat.cast_mul, ← mul_inv]
    congr 1
    ring
  have hs : Summable (fun n => ‖a n‖) := by
    simpa only [Real.norm_of_nonneg (a_nonneg _)] using a_summable
  refine (EulerProduct.eulerProduct (f := a) (by simp [a]) hm hs (by simp [a])).congr ?_
  intro n
  exact Finset.prod_congr rfl fun p hp => local_a (Nat.prime_of_mem_primesBelow hp)


/-- The factors of the numerator and denominator of the rational approximation to
`(1 - x + x³) / (1 - x)`, obtained by cancelling through degree 43. -/
private def positivePowers : List (ℕ × ℕ) :=
  [(3, 1), (4, 1), (5, 1), (13, 1), (14, 1), (21, 1), (22, 2), (23, 2), (24, 1),
    (30, 3), (31, 5), (32, 5), (33, 2), (38, 1), (39, 8), (40, 14), (41, 13), (42, 4)]

private def negativePowers : List (ℕ × ℕ) :=
  [(8, 1), (9, 1), (10, 1), (17, 1), (18, 1), (19, 1), (25, 1), (26, 3), (27, 3),
    (28, 3), (34, 2), (35, 7), (36, 8), (37, 6), (43, 8)]

private def expandPowers (l : List (ℕ × ℕ)) : List ℕ := l.flatMap fun (k, e) => List.replicate e k

private def powerProd {G : Type*} [CommMonoid G] (l : List (ℕ × ℕ)) (f : ℕ → G) : G :=
  (l.map fun (k, e) => f k ^ e).prod

private theorem expand_prod {G : Type*} [CommMonoid G] (l : List (ℕ × ℕ)) (f : ℕ → G) :
    ((expandPowers l).map f).prod = powerProd l f := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨k, e⟩
    change (List.map f (List.replicate e k ++ expandPowers l)).prod =
      f k ^ e * powerProd l f
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, ih]

private def coeffSub : List ℤ → List ℤ → List ℤ
  | [], ds => ds.map Neg.neg
  | c :: cs, [] => c :: cs
  | c :: cs, d :: ds => (c - d) :: coeffSub cs ds

private theorem coeffSub_length (cs ds : List ℤ) (h : cs.length = ds.length) :
    (coeffSub cs ds).length = cs.length := by
  induction cs generalizing ds with
  | nil => simp [coeffSub, h]
  | cons c cs ih =>
    cases ds with
    | nil => simp at h
    | cons d ds => simp_all [coeffSub]

private noncomputable def polyEval (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + x * polyEval x cs

private theorem polyEval_append (x : ℝ) (cs ds : List ℤ) :
    polyEval x (cs ++ ds) = polyEval x cs + x ^ cs.length * polyEval x ds := by
  induction cs with
  | nil => simp [polyEval]
  | cons c cs ih => simp only [List.cons_append, List.length_cons, polyEval, ih, pow_succ]; ring

private theorem polyEval_replicate (x : ℝ) (n : ℕ) : polyEval x (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [polyEval, List.replicate_succ, ih]

private theorem polyEval_neg (x : ℝ) (cs : List ℤ) : polyEval x (cs.map Neg.neg) = -polyEval x cs := by
  induction cs with
  | nil => simp [polyEval]
  | cons c cs ih => simp [polyEval, ih]; ring

private theorem polyEval_sub (x : ℝ) (cs ds : List ℤ) :
    polyEval x (coeffSub cs ds) = polyEval x cs - polyEval x ds := by
  induction cs generalizing ds with
  | nil => simp [coeffSub, polyEval, polyEval_neg]
  | cons c cs ih =>
    cases ds with
    | nil => simp [coeffSub, polyEval]
    | cons d ds => simp [coeffSub, polyEval, ih]; ring

private def mass (cs : List ℤ) : ℕ := (cs.map Int.natAbs).sum

private theorem polyEval_abs_le {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1) (cs : List ℤ) :
    |polyEval x cs| ≤ mass cs := by
  induction cs with
  | nil => simp [polyEval, mass]
  | cons c cs ih =>
    simp only [polyEval, mass, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs] at *
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hx]
    exact add_le_add (le_refl _) ((mul_le_of_le_one_left (abs_nonneg _) h₁).trans ih)

private def shifted (k : ℕ) (cs : List ℤ) : List ℤ := List.replicate k 0 ++ cs

private def truncStep (k : ℕ) (cs : List ℤ) : List ℤ :=
  coeffSub cs ((shifted k cs).take cs.length)

private def lost (k : ℕ) (cs : List ℤ) : ℕ := mass ((shifted k cs).drop cs.length)

private theorem truncStep_length (k : ℕ) (cs : List ℤ) :
    (truncStep k cs).length = cs.length := by
  apply coeffSub_length
  simp [shifted]

private theorem truncStep_error {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1) (k : ℕ) (cs : List ℤ) :
    |polyEval x cs * (1 - x ^ k) - polyEval x (truncStep k cs)| ≤
      (lost k cs : ℝ) * x ^ cs.length := by
  have htake : ((shifted k cs).take cs.length).length = cs.length := by
    simp [shifted]
  have h := polyEval_append x ((shifted k cs).take cs.length) ((shifted k cs).drop cs.length)
  rw [List.take_append_drop, htake, shifted, polyEval_append, polyEval_replicate,
    List.length_replicate, zero_add] at h
  have he : polyEval x cs * (1 - x ^ k) - polyEval x (truncStep k cs) =
      - (x ^ cs.length * polyEval x ((shifted k cs).drop cs.length)) := by
    rw [truncStep, polyEval_sub]
    unfold shifted
    linarith only [h, show polyEval x cs * (1 - x ^ k) = polyEval x cs - x ^ k * polyEval x cs by ring]
  rw [he, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hx _), mul_comm]
  exact mul_le_mul_of_nonneg_right (polyEval_abs_le hx h₁ _) (pow_nonneg hx _)

private def truncateProduct : List ℕ → List ℤ → List ℤ × ℕ
  | [], cs => (cs, 0)
  | k :: ks, cs =>
    let next := truncateProduct ks (truncStep k cs)
    (next.1, lost k cs + next.2)

private theorem truncateProduct_error {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1)
    (ks : List ℕ) (cs : List ℤ) :
    |polyEval x cs * (ks.map fun k => 1 - x ^ k).prod - polyEval x (truncateProduct ks cs).1| ≤
      ((truncateProduct ks cs).2 : ℝ) * x ^ cs.length := by
  induction ks generalizing cs with
  | nil => simp [truncateProduct]
  | cons k ks ih =>
    have hp : |(ks.map fun k => 1 - x ^ k).prod| ≤ 1 := by
      rw [abs_of_nonneg]
      · have hb := List.prod_map_le_prod_map₀ (s := ks) (fun j => 1 - x ^ j)
          (Function.const ℕ (1 : ℝ)) (fun _ _ => sub_nonneg.mpr (pow_le_one₀ hx h₁))
          (fun _ _ => sub_le_self _ (pow_nonneg hx _))
        have hconst : (ks.map (Function.const ℕ (1 : ℝ))).prod = 1 := by
          rw [List.map_const, List.prod_replicate, one_pow]
        exact hb.trans_eq hconst
      · apply List.prod_nonneg
        intro v hv
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
        exact sub_nonneg.mpr (pow_le_one₀ hx h₁)
    simp only [List.map_cons, List.prod_cons, truncateProduct, Nat.cast_add, add_mul, ← mul_assoc]
    let g := (ks.map fun k => 1 - x ^ k).prod
    let b := polyEval x (truncStep k cs) * g
    have hb (a c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (a - b) (b - c)
    refine (hb _ _).trans (add_le_add ?_ ?_)
    · change |polyEval x cs * (1 - x ^ k) * g - polyEval x (truncStep k cs) * g| ≤ _
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans (truncStep_error hx h₁ k cs)
    · simpa only [truncStep_length] using ih (truncStep k cs)

private def numeratorSeed : List ℤ := [1, -1, 0, 1] ++ List.replicate 40 0
private def denominatorSeed : List ℤ := [1, -1] ++ List.replicate 42 0

private def numeratorTrunc : List ℤ × ℕ := truncateProduct (expandPowers positivePowers) numeratorSeed
private def denominatorTrunc : List ℤ × ℕ := truncateProduct (expandPowers negativePowers) denominatorSeed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem truncation_data : numeratorTrunc.1 = denominatorTrunc.1 ∧
    numeratorTrunc.2 + denominatorTrunc.2 ≤ 3000 := by decide +kernel

private theorem rational_error {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1) :
    |(1 - x + x ^ 3) * powerProd positivePowers (fun k => 1 - x ^ k) -
      (1 - x) * powerProd negativePowers (fun k => 1 - x ^ k)| ≤ 3000 * x ^ 44 := by
  have hN := truncateProduct_error hx h₁ (expandPowers positivePowers) numeratorSeed
  have hD := truncateProduct_error hx h₁ (expandPowers negativePowers) denominatorSeed
  rw [expand_prod, show numeratorSeed.length = 44 by rfl, ← numeratorTrunc] at hN
  rw [expand_prod, show denominatorSeed.length = 44 by rfl, ← denominatorTrunc] at hD
  have h1 : polyEval x numeratorSeed = 1 - x + x ^ 3 := by
    rw [numeratorSeed, polyEval_append, polyEval_replicate]
    simp [polyEval]
    ring
  have h2 : polyEval x denominatorSeed = 1 - x := by
    rw [denominatorSeed, polyEval_append, polyEval_replicate]
    simp [polyEval]
    ring
  rw [h1, truncation_data.1] at hN
  rw [h2] at hD
  let b := polyEval x denominatorTrunc.1
  have htriangle (u v : ℝ) : |u - v| ≤ |u - b| + |v - b| := by
    rw [show u - v = (u - b) + -(v - b) by ring, ← abs_neg (v - b)]
    exact abs_add_le ..
  refine (htriangle _ _).trans ((add_le_add hN hD).trans ?_)
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast truncation_data.2) (pow_nonneg hx _)

private theorem powers_ge_two (l : List (ℕ × ℕ)) (hl : l = positivePowers ∨ l = negativePowers) :
    ∀ q ∈ l, 2 ≤ q.1 := by
  have hp : (positivePowers.all fun q => 2 ≤ q.1) = true := by decide
  have hn : (negativePowers.all fun q => 2 ≤ q.1) = true := by decide
  rcases hl with rfl | rfl
  · simpa only [List.all_eq_true, decide_eq_true_eq] using hp
  · simpa only [List.all_eq_true, decide_eq_true_eq] using hn

private theorem powerProd_pos (l : List (ℕ × ℕ)) (f : ℕ → ℝ)
    (hf : ∀ q ∈ l, 0 < f q.1) : 0 < powerProd l f := by
  apply List.prod_pos
  intro v hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  exact pow_pos (hf q hq) _

private theorem powerProd_inv (l : List (ℕ × ℕ)) (f : ℕ → ℝ) :
    powerProd l (fun k => (f k)⁻¹) = (powerProd l f)⁻¹ := by
  simp only [powerProd, inv_pow, List.prod_inv, List.map_map, Function.comp_def]

private theorem powerProd_finset (l : List (ℕ × ℕ)) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    powerProd l (fun k => ∏ p ∈ s, f p k) = ∏ p ∈ s, powerProd l (f p) := by
  induction l with
  | nil => simp [powerProd]
  | cons q l ih =>
    change (∏ p ∈ s, f p q.1) ^ q.2 * powerProd l (fun k => ∏ p ∈ s, f p k) =
      ∏ p ∈ s, f p q.1 ^ q.2 * powerProd l (f p)
    rw [ih, Finset.prod_mul_distrib, Finset.prod_pow]

private noncomputable def localModel (p : ℕ) : ℝ :=
  powerProd negativePowers (baseFactor p) / powerProd positivePowers (baseFactor p)

private noncomputable def residual (p : ℕ) : ℝ := correction ((p : ℝ)⁻¹) / localModel p

private noncomputable def localError (p : ℕ) : ℝ := 6000 * ((p : ℝ)⁻¹) ^ 44

private theorem local_residual {p : ℕ} (hp : 256 ≤ p) :
    |residual p - 1| ≤ localError p := by
  let x := (p : ℝ)⁻¹
  have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 / 256 := by
    rw [one_div]
    exact (inv_le_inv₀ (by linarith : (0 : ℝ) < p) (by norm_num : (0 : ℝ) < 256)).mpr hpR
  have hx₁ : x ≤ 1 := by linarith
  have hpx : 0 < powerProd positivePowers (baseFactor p) :=
    powerProd_pos _ _ (fun q hq => baseFactor_pos (by omega)
      (by have := powers_ge_two _ (Or.inl rfl) q hq; omega))
  have hn : 1 - 47 * x ≤ powerProd negativePowers (baseFactor p) := by
    change 1 - 47 * x ≤ powerProd negativePowers (fun k => 1 - x ^ k)
    rw [← expand_prod]
    have hlen : (expandPowers negativePowers).length = 47 := by decide
    have hks : ∀ k ∈ expandPowers negativePowers, 1 ≤ k := by
      have hh : ((expandPowers negativePowers).all fun k => 1 ≤ k) = true := by decide
      simpa only [List.all_eq_true, decide_eq_true_eq] using hh
    calc 1 - 47 * x ≤ (1 - x) ^ 47 := by
          simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -x) (by linarith) 47
      _ = ((expandPowers negativePowers).map fun _ => 1 - x).prod := by
          change _ = ((expandPowers negativePowers).map (Function.const ℕ (1 - x))).prod
          rw [List.map_const, List.prod_replicate, hlen]
      _ ≤ _ := List.prod_map_le_prod_map₀ _ _ (fun _ _ => by linarith) (fun k hk => by
          have hh : x ^ k ≤ x := by
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hks k hk; omega⟩
            rw [pow_succ]
            exact mul_le_of_le_one_left hx (pow_le_one₀ hx hx₁)
          linarith)
  have hden : 1 / 2 ≤ (1 - x) * powerProd negativePowers (baseFactor p) := by
    have h1 : (3 / 4 : ℝ) ≤ 1 - x := by linarith
    have h2 : (3 / 4 : ℝ) ≤ powerProd negativePowers (baseFactor p) := by linarith
    exact (by norm_num : (1 / 2 : ℝ) ≤ (3 / 4) * (3 / 4)).trans
      (mul_le_mul h1 h2 (by norm_num) (by linarith))
  have hden' : 0 < (1 - x) * powerProd negativePowers (baseFactor p) := by linarith
  have hnpos : 0 < powerProd negativePowers (baseFactor p) := by linarith
  have he : residual p - 1 = ((1 - x + x ^ 3) * powerProd positivePowers (baseFactor p) -
      (1 - x) * powerProd negativePowers (baseFactor p)) /
      ((1 - x) * powerProd negativePowers (baseFactor p)) := by
    change correction x / localModel p - 1 = _
    rw [correction, localModel]
    field_simp [hpx.ne', hnpos.ne', show 1 - x ≠ 0 by linarith]
  rw [he, abs_div, abs_of_nonneg hden'.le, div_le_iff₀ hden']
  refine (rational_error hx hx₁).trans ?_
  calc 3000 * x ^ 44 = (6000 * x ^ 44) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

private theorem prod_one_sub_lower (s : Finset ℕ) (e : ℕ → ℝ)
    (h : ∀ p ∈ s, 0 ≤ e p ∧ e p ≤ 1) :
    1 - ∑ p ∈ s, e p ≤ ∏ p ∈ s, (1 - e p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have h₀ := h p (mem_insert_self _ _)
    have hs (q : ℕ) (hq : q ∈ s) := h q (mem_insert_of_mem hq)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr h₀.2))
    have hz : 0 ≤ ∑ q ∈ s, e q := sum_nonneg (fun q hq => (hs q hq).1)
    nlinarith [mul_nonneg h₀.1 hz]

private theorem prod_residual_bounds (s : Finset ℕ) (r e : ℕ → ℝ) (δ : ℝ)
    (he : ∀ p ∈ s, 0 ≤ e p) (hr : ∀ p ∈ s, |r p - 1| ≤ e p)
    (hs : ∑ p ∈ s, e p ≤ δ) (hδ : δ < 1) :
    1 - δ ≤ ∏ p ∈ s, r p ∧ ∏ p ∈ s, r p ≤ (1 - δ)⁻¹ := by
  have hel (p : ℕ) (hp : p ∈ s) : e p < 1 :=
    ((single_le_sum (f := e) (fun q hq => he q hq) hp).trans hs).trans_lt hδ
  have hb (p : ℕ) (hp : p ∈ s) := abs_le.mp (hr p hp)
  have h1 : 1 - δ ≤ ∏ p ∈ s, (1 - e p) :=
    (sub_le_sub_left hs 1).trans (prod_one_sub_lower s e fun p hp => ⟨he p hp, (hel p hp).le⟩)
  constructor
  · exact h1.trans (Finset.prod_le_prod (fun p hp => by linarith [hel p hp])
      (fun p hp => by linarith [(hb p hp).1]))
  · have h2 : ∏ p ∈ s, r p ≤ ∏ p ∈ s, (1 - e p)⁻¹ := by
      apply Finset.prod_le_prod
      · intro p hp
        linarith [hel p hp, (hb p hp).1]
      · intro p hp
        have hh : 0 < 1 - e p := by linarith [hel p hp]
        calc r p ≤ 1 + e p := by linarith [(hb p hp).2]
          _ ≤ (1 - e p)⁻¹ := by
            rw [← one_div, le_div_iff₀ hh]
            nlinarith [sq_nonneg (e p)]
    rw [Finset.prod_inv_distrib] at h2
    exact h2.trans ((inv_le_inv₀ (by linarith) (by linarith : 0 < 1 - δ)).2 h1)

private def smallPrimes : Finset ℕ := Nat.primesBelow 256
private def largePrimes (n : ℕ) : Finset ℕ := Nat.primesBelow n \ smallPrimes

private theorem small_subset {n : ℕ} (hn : 256 ≤ n) : smallPrimes ⊆ Nat.primesBelow n := by
  intro p hp
  obtain ⟨hlt, hpr⟩ := Nat.mem_primesBelow.mp hp
  exact Nat.mem_primesBelow.mpr ⟨hlt.trans_le hn, hpr⟩

private theorem large_mem {n p : ℕ} (hp : p ∈ largePrimes n) : 256 ≤ p ∧ p < n := by
  obtain ⟨hn, hs⟩ := mem_sdiff.mp hp
  obtain ⟨hlt, hpr⟩ := Nat.mem_primesBelow.mp hn
  exact ⟨Nat.le_of_not_gt fun h => hs (Nat.mem_primesBelow.mpr ⟨h, hpr⟩), hlt⟩

private noncomputable def δ : ℝ := (10 : ℝ)⁻¹ ^ 98

private theorem δ_pos : 0 < δ := by unfold δ; positivity
private theorem δ_lt_one : δ < 1 := by norm_num [δ]

private theorem error_sum {n : ℕ} (hn : 256 ≤ n) :
    ∑ p ∈ largePrimes n, localError p ≤ δ := by
  let t (j : ℕ) : ℝ := ((j : ℝ) - 1)⁻¹
  have ht (p : ℕ) (hp : 256 ≤ p) :
      localError p ≤ (6000 * (256 : ℝ)⁻¹ ^ 42) * (t p - t (p + 1)) := by
    have hpR : (256 : ℝ) ≤ p := by exact_mod_cast hp
    have hp' : (0 : ℝ) < p := by linarith
    have hp'' : 0 < (p : ℝ) - 1 := by linarith
    have hi : ((p : ℝ)⁻¹) ≤ (256 : ℝ)⁻¹ := (inv_le_inv₀ hp' (by norm_num)).2 hpR
    have hdiff : ((p : ℝ)⁻¹) ^ 2 ≤ t p - t (p + 1) := by
      simp only [t, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp [hp'.ne', hp''.ne']
      nlinarith
    rw [localError, show (44 : ℕ) = 42 + 2 by decide, pow_add]
    calc 6000 * (((p : ℝ)⁻¹) ^ 42 * ((p : ℝ)⁻¹) ^ 2)
        ≤ 6000 * ((256 : ℝ)⁻¹ ^ 42 * (((p : ℝ)⁻¹) ^ 2)) := by
          gcongr
      _ = (6000 * (256 : ℝ)⁻¹ ^ 42) * (((p : ℝ)⁻¹) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (by positivity)
  have htel (m : ℕ) : ∑ j ∈ Finset.Ico 256 (256 + m), (t j - t (j + 1)) = t 256 - t (256 + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 256 + (m + 1) = (256 + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
      ring
  have hs : largePrimes n ⊆ Finset.Ico 256 n := fun p hp => mem_Ico.mpr (large_mem hp)
  calc ∑ p ∈ largePrimes n, localError p ≤ ∑ p ∈ Finset.Ico 256 n, localError p :=
      sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by unfold localError; positivity)
    _ ≤ ∑ p ∈ Finset.Ico 256 n, (6000 * (256 : ℝ)⁻¹ ^ 42) * (t p - t (p + 1)) :=
      sum_le_sum (fun p hp => ht p (mem_Ico.mp hp).1)
    _ = (6000 * (256 : ℝ)⁻¹ ^ 42) * (t 256 - t n) := by
      rw [← mul_sum]
      simpa only [Nat.add_sub_of_le hn] using congrArg (fun r => (6000 * (256 : ℝ)⁻¹ ^ 42) * r)
        (htel (n - 256))
    _ ≤ δ := by
      have hnR : (256 : ℝ) ≤ n := by exact_mod_cast hn
      have ht0 : 0 ≤ t n := inv_nonneg.mpr (show 0 ≤ (n : ℝ) - 1 by linarith)
      refine (mul_le_mul_of_nonneg_left (sub_le_self _ ht0) (by positivity)).trans ?_
      norm_num [δ, t]

private theorem correction_pos {p : ℕ} (hp : 2 ≤ p) : 0 < correction ((p : ℝ)⁻¹) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h := sub_pos.mpr (inv_lt_one_of_one_lt₀ hpR)
  exact div_pos (add_pos_of_pos_of_nonneg h (by positivity)) h

private noncomputable def smallCorrection : ℝ :=
  ∏ p ∈ smallPrimes, correction ((p : ℝ)⁻¹)

private noncomputable def smallBase (k : ℕ) : ℝ := ∏ p ∈ smallPrimes, baseFactor p k

private noncomputable def finiteZ (s : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ p ∈ s, (baseFactor p k)⁻¹

private noncomputable def tailZ (k : ℕ) : ℝ := z k * smallBase k

private theorem z_pos {k : ℕ} (hk : 2 ≤ k) : 0 < z k := by
  have h : (1 : ℝ) ≤ z k := by
    have hh := (z_summable hk).le_tsum 1 (fun n _ => by positivity :
      ∀ n : ℕ, n ≠ 1 → 0 ≤ ((n : ℝ) ^ k)⁻¹)
    simpa [z] using hh
  linarith

private theorem tailZ_pos {k : ℕ} (hk : 2 ≤ k) : 0 < tailZ k := by
  unfold tailZ smallBase
  exact mul_pos (z_pos hk) (Finset.prod_pos fun p hp =>
    baseFactor_pos (Nat.prime_of_mem_primesBelow hp).two_le (by omega))

private theorem tailZ_tendsto {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n => finiteZ (largePrimes n) k) atTop (𝓝 (tailZ k)) := by
  refine ((z_euler hk).mul_const (smallBase k)).congr' ?_
  filter_upwards [eventually_ge_atTop (256 : ℕ)] with n hn
  change finiteZ (Nat.primesBelow n) k * smallBase k = finiteZ (largePrimes n) k
  have hh : finiteZ (largePrimes n) k * finiteZ smallPrimes k = finiteZ (Nat.primesBelow n) k :=
    Finset.prod_sdiff (small_subset hn)
  have he : finiteZ smallPrimes k = (smallBase k)⁻¹ := Finset.prod_inv_distrib _
  have hs : 0 < smallBase k := Finset.prod_pos fun p hp =>
    baseFactor_pos (Nat.prime_of_mem_primesBelow hp).two_le (by omega)
  rw [← hh, he, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

private theorem powerProd_tendsto (l : List (ℕ × ℕ)) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ q ∈ l, Tendsto (fun n => f n q.1) atTop (𝓝 (g q.1))) :
    Tendsto (fun n => powerProd l (f n)) atTop (𝓝 (powerProd l g)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons q l ih =>
    exact ((h q (List.mem_cons_self ..)).pow q.2).mul
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

private noncomputable def model (j : ℝ) (u : ℕ → ℝ) : ℝ :=
  j * smallCorrection * (powerProd positivePowers u / powerProd negativePowers u)

private theorem model_tendsto :
    Tendsto (fun n => model (finiteZ (Nat.primesBelow n) 2) (finiteZ (largePrimes n)))
      atTop (𝓝 (model (z 2) tailZ)) := by
  have ht (l : List (ℕ × ℕ)) (hl : l = positivePowers ∨ l = negativePowers) :=
    powerProd_tendsto l _ _ (fun q hq => tailZ_tendsto (powers_ge_two l hl q hq))
  have hden := powerProd_pos negativePowers tailZ
    (fun q hq => tailZ_pos (powers_ge_two _ (Or.inr rfl) q hq))
  exact ((z_euler (by decide : 2 ≤ 2)).mul_const smallCorrection).mul
    ((ht _ (Or.inl rfl)).div (ht _ (Or.inr rfl)) hden.ne')

private theorem model_partial_eq (n : ℕ) :
    model (finiteZ (Nat.primesBelow n) 2) (finiteZ (largePrimes n)) =
      finiteZ (Nat.primesBelow n) 2 * smallCorrection * ∏ p ∈ largePrimes n, localModel p := by
  have h (l : List (ℕ × ℕ)) : powerProd l (finiteZ (largePrimes n)) =
      (∏ p ∈ largePrimes n, powerProd l (baseFactor p))⁻¹ := by
    change powerProd l (fun k => ∏ p ∈ largePrimes n, (baseFactor p k)⁻¹) = _
    rw [powerProd_finset]
    simp_rw [powerProd_inv, Finset.prod_inv_distrib]
  rw [model, h, h, inv_div_inv]
  simp only [localModel, Finset.prod_div_distrib]

private theorem model_partial_pos (n : ℕ) :
    0 < model (finiteZ (Nat.primesBelow n) 2) (finiteZ (largePrimes n)) := by
  have h p (hp : p ∈ Nat.primesBelow n) : 2 ≤ p := (Nat.prime_of_mem_primesBelow hp).two_le
  unfold model smallCorrection
  refine mul_pos (mul_pos ?_ ?_) (div_pos ?_ ?_)
  · exact Finset.prod_pos fun p hp => inv_pos.mpr (baseFactor_pos (h p hp) (by decide))
  · exact Finset.prod_pos fun p hp => correction_pos (Nat.prime_of_mem_primesBelow hp).two_le
  all_goals
    apply powerProd_pos
    intro q hq
    apply Finset.prod_pos
    intro p hp
    apply inv_pos.mpr
    apply baseFactor_pos (h p (mem_sdiff.mp hp).1)
    first
    | exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (powers_ge_two _ (Or.inl rfl) q hq)
    | exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (powers_ge_two _ (Or.inr rfl) q hq)

private theorem partial_identity {n : ℕ} (hn : 256 ≤ n) :
    (∏ p ∈ Nat.primesBelow n, (baseFactor p 2)⁻¹ * correction ((p : ℝ)⁻¹)) =
      model (finiteZ (Nat.primesBelow n) 2) (finiteZ (largePrimes n)) *
        ∏ p ∈ largePrimes n, residual p := by
  rw [Finset.prod_mul_distrib, model_partial_eq]
  have hs : (∏ p ∈ Nat.primesBelow n, correction ((p : ℝ)⁻¹)) =
      (∏ p ∈ largePrimes n, correction ((p : ℝ)⁻¹)) * smallCorrection :=
    (Finset.prod_sdiff (small_subset hn)).symm
  have hl : (∏ p ∈ largePrimes n, correction ((p : ℝ)⁻¹)) =
      (∏ p ∈ largePrimes n, localModel p) * ∏ p ∈ largePrimes n, residual p := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hb (l : List (ℕ × ℕ)) (hl : l = positivePowers ∨ l = negativePowers) :
        0 < powerProd l (baseFactor p) :=
      powerProd_pos _ _ fun q hq => baseFactor_pos (by have := (large_mem hp).1; omega)
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) (powers_ge_two _ hl q hq))
    have hpos : 0 < localModel p := div_pos (hb _ (Or.inr rfl)) (hb _ (Or.inl rfl))
    rw [residual, mul_div_cancel₀ _ hpos.ne']
  rw [hs, hl]
  change finiteZ (Nat.primesBelow n) 2 * _ = _
  ring

private theorem model_bounds : (1 - δ) * model (z 2) tailZ ≤ ∑' n, a n ∧
    (∑' n, a n) ≤ model (z 2) tailZ / (1 - δ) := by
  have h (n : ℕ) (hn : 256 ≤ n) := prod_residual_bounds (largePrimes n) residual localError δ
    (fun p _ => by unfold localError; positivity) (fun _ hp => local_residual (large_mem hp).1)
    (error_sum hn) δ_lt_one
  constructor
  · refine le_of_tendsto_of_tendsto (model_tendsto.const_mul (1 - δ)) a_euler ?_
    filter_upwards [eventually_ge_atTop (256 : ℕ)] with n hn
    rw [partial_identity hn]
    rw [mul_comm (1 - δ)]
    exact mul_le_mul_of_nonneg_left (h n hn).1 (model_partial_pos n).le
  · refine le_of_tendsto_of_tendsto a_euler (model_tendsto.div_const (1 - δ)) ?_
    filter_upwards [eventually_ge_atTop (256 : ℕ)] with n hn
    rw [partial_identity hn, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (h n hn).2 (model_partial_pos n).le


/-- Iterates of the negative forward difference `u n - u (n + 1)`. -/
private noncomputable def differences (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => u n
  | m + 1, n => differences u m n - differences u m (n + 1)

private theorem differences_commute (u : ℕ → ℝ) (m : ℕ) :
    differences (fun n => u n - u (n + 1)) m = differences u (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext n
    change differences (fun n => u n - u (n + 1)) m n -
      differences (fun n => u n - u (n + 1)) m (n + 1) = _
    rw [ih]
    rfl

private theorem differences_const (c : ℝ) (m n : ℕ) : differences (fun _ => c) (m + 1) n = 0 := by
  induction m generalizing n with
  | zero => simp [differences]
  | succ m ih =>
    change differences (fun _ => c) (m + 1) n - differences (fun _ => c) (m + 1) (n + 1) = 0
    rw [ih, ih, sub_zero]

private theorem differences_linear (u : ℕ → ℝ) (m n : ℕ) :
    differences (fun i => ((i : ℝ) + 1) * u i) (m + 1) n =
      ((n : ℝ) + 1) * differences u (m + 1) n - ((m : ℝ) + 1) * differences u m (n + 1) := by
  induction m generalizing n with
  | zero => simp only [differences, Nat.cast_add, Nat.cast_zero, Nat.cast_one]; ring
  | succ m ih =>
    rw [differences, ih n, ih (n + 1)]
    rw [show differences u (m + 1 + 1) n = differences u (m + 1) n -
      differences u (m + 1) (n + 1) by rfl]
    rw [show differences u (m + 1) (n + 1) = differences u m (n + 1) -
      differences u m (n + 1 + 1) by rfl]
    push_cast
    ring

private noncomputable def unitSeq (k n : ℕ) : ℝ := (((n : ℝ) + 1) ^ k)⁻¹

private theorem unitSeq_differences_nonneg (k m n : ℕ) : 0 ≤ differences (unitSeq k) m n := by
  induction k generalizing m n with
  | zero =>
    have he : unitSeq 0 = fun _ => 1 := by funext i; simp [unitSeq]
    cases m with
    | zero => simp [he, differences]
    | succ m => simp [he, differences_const]
  | succ k ih =>
    induction m generalizing n with
    | zero => simp only [differences, unitSeq]; positivity
    | succ m ih' =>
      have he : (fun i : ℕ => ((i : ℝ) + 1) * unitSeq (k + 1) i) = unitSeq k := by
        funext i
        rw [unitSeq, unitSeq, pow_succ, mul_inv]
        have h : ((i : ℝ) + 1) ≠ 0 := by positivity
        field_simp [h]
      have h := differences_linear (unitSeq (k + 1)) m n
      rw [he] at h
      have hh : 0 ≤ ((n : ℝ) + 1) * differences (unitSeq (k + 1)) (m + 1) n := by
        linarith only [h, ih (m + 1) n, mul_nonneg (by positivity : 0 ≤ (m : ℝ) + 1) (ih' (n + 1))]
      exact nonneg_of_mul_nonneg_right hh (by positivity)

private theorem unitSeq_differences_le (k m n : ℕ) : differences (unitSeq k) m n ≤ unitSeq k n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (sub_le_self _ (unitSeq_differences_nonneg k m (n + 1))).trans ih

private noncomputable def eta (u : ℕ → ℝ) : ℝ := ∑' n, (-1 : ℝ) ^ n * u n

private theorem eta_summable {u : ℕ → ℝ} (hu : Summable u) (h0 : ∀ n, 0 ≤ u n) :
    Summable (fun n => (-1 : ℝ) ^ n * u n) := by
  refine Summable.of_norm_bounded hu (fun n => ?_)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (h0 n)]

private theorem eta_step (u : ℕ → ℝ) (h : Summable (fun n => (-1 : ℝ) ^ n * u n)) :
    2 * eta u = u 0 + eta (fun n => u n - u (n + 1)) := by
  have hsh : (fun n : ℕ => (-1 : ℝ) ^ n * u (n + 1)) =
      fun n => -((-1 : ℝ) ^ (n + 1) * u (n + 1)) := by
    funext n
    rw [pow_succ]
    ring
  have hs : Summable (fun n : ℕ => (-1 : ℝ) ^ n * u (n + 1)) := by
    rw [hsh]
    exact (h.comp_injective Nat.succ_injective).neg
  have he : eta (fun n => u n - u (n + 1)) = eta u - ∑' n, (-1 : ℝ) ^ n * u (n + 1) := by
    rw [eta, eta, ← h.tsum_sub hs]
    exact tsum_congr fun n => mul_sub _ _ _
  rw [he, hsh, tsum_neg]
  have hh := h.tsum_eq_zero_add
  simp only [pow_zero, one_mul] at hh
  change eta u = _ at hh
  linarith

private noncomputable def seqEval (cs : List ℤ) (u : ℕ → ℝ) : ℝ :=
  match cs with
  | [] => 0
  | c :: cs => (c : ℝ) * u 0 + seqEval cs (fun j => u (j + 1))

private theorem seqEval_sub (cs : List ℤ) (u v : ℕ → ℝ) :
    seqEval cs (fun j => u j - v j) = seqEval cs u - seqEval cs v := by
  induction cs generalizing u v with
  | nil => simp [seqEval]
  | cons c cs ih => simp only [seqEval, ih]; ring

private theorem seqEval_coeff_sub (cs ds : List ℤ) (u : ℕ → ℝ) :
    seqEval (coeffSub cs ds) u = seqEval cs u - seqEval ds u := by
  induction cs generalizing ds u with
  | nil =>
    induction ds generalizing u with
    | nil => simp [coeffSub, seqEval]
    | cons d ds ih =>
      simp only [coeffSub, List.map_cons, seqEval, Int.cast_neg]
      simp only [coeffSub, seqEval] at ih
      rw [ih]
      ring
  | cons c cs ih =>
    cases ds with
    | nil => simp [coeffSub, seqEval]
    | cons d ds => simp only [coeffSub, seqEval, ih, Int.cast_sub]; ring

/-- Integer coefficients of the Euler-transformed partial sums, scaled by `2 ^ m`. -/
private def weights : ℕ → List ℤ
  | 0 => []
  | m + 1 =>
    let w := weights m
    coeffSub (coeffSub w [-(2 ^ m : ℤ)]) (0 :: w)

private theorem eta_transform (m : ℕ) (u : ℕ → ℝ)
    (h : ∀ j, Summable (fun n => (-1 : ℝ) ^ n * differences u j n)) :
    (2 : ℝ) ^ m * eta u = seqEval (weights m) u + eta (differences u m) := by
  induction m generalizing u with
  | zero => simp [weights, seqEval, differences]
  | succ m ih =>
    let v : ℕ → ℝ := fun n => u n - u (n + 1)
    have h₁ := eta_step u (h 0)
    have h₂ := ih v (fun j => by simpa only [v, differences_commute] using h (j + 1))
    rw [show differences v m = differences u (m + 1) from differences_commute u m] at h₂
    rw [show seqEval (weights m) v = seqEval (weights m) u -
      seqEval (weights m) (fun n => u (n + 1)) from seqEval_sub _ _ _] at h₂
    rw [weights, seqEval_coeff_sub, seqEval_coeff_sub]
    simp only [seqEval, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_zero, zero_mul, zero_add,
      add_zero, pow_succ]
    change _ = _ + eta (differences u (m + 1))
    linarith only [h₂, congrArg (fun x : ℝ => (2 : ℝ) ^ m * x) h₁]

private theorem unitSeq_summable {k : ℕ} (hk : 2 ≤ k) : Summable (unitSeq k) := by
  unfold unitSeq
  simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    using (z_summable hk).comp_injective Nat.succ_injective

private theorem unitSeq_tsum {k : ℕ} (hk : 2 ≤ k) : ∑' n, unitSeq k n = z k := by
  have h := (z_summable hk).tsum_eq_zero_add
  simpa only [Nat.cast_zero, zero_pow (show k ≠ 0 by omega), inv_zero, zero_add,
    Nat.cast_add, Nat.cast_one, z, unitSeq] using h.symm

private theorem eta_unit_eq {k : ℕ} (hk : 2 ≤ k) :
    eta (unitSeq k) = (1 - 2 * ((2 : ℝ) ^ k)⁻¹) * z k := by
  let u : ℕ → ℝ := fun n => ((n : ℝ) ^ k)⁻¹
  let g : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * u n
  have hs : Summable u := z_summable hk
  have hg : Summable g := eta_summable hs (fun n => by dsimp [u]; positivity)
  have he : Function.Injective (fun n : ℕ => 2 * n) := by intro i j h; dsimp at h; omega
  have ho : Function.Injective (fun n : ℕ => 2 * n + 1) := by intro i j h; dsimp at h; omega
  have hZ := tsum_even_add_odd (hs.comp_injective he) (hs.comp_injective ho)
  have hG := tsum_even_add_odd (hg.comp_injective he) (hg.comp_injective ho)
  change (∑' n, u (2 * n)) + (∑' n, u (2 * n + 1)) = z k at hZ
  have hen : (∑' n, u (2 * n)) = ((2 : ℝ) ^ k)⁻¹ * z k := by
    rw [z, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [u, Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_inv]
  have hgZ : (∑' n, g n) = -(eta (unitSeq k)) := by
    rw [hg.tsum_eq_zero_add]
    have h0 : g 0 = 0 := by simp [g, u, zero_pow (show k ≠ 0 by omega)]
    rw [h0, zero_add, eta, ← tsum_neg]
    refine tsum_congr fun n => ?_
    simp [g, u, unitSeq, pow_succ, Nat.cast_add]
  simp only [g, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul, tsum_neg] at hG
  have hG' : (∑' n, u (2 * n)) - (∑' n, u (2 * n + 1)) = ∑' n, g n := hG
  rw [hen] at hZ hG'
  rw [hgZ] at hG'
  rw [sub_mul, one_mul]
  linarith

private theorem eta_error {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    |(2 : ℝ) ^ m * ((1 - 2 * ((2 : ℝ) ^ k)⁻¹) * z k) - seqEval (weights m) (unitSeq k)| ≤ z k := by
  have hS (j : ℕ) : Summable (differences (unitSeq k) j) :=
    Summable.of_nonneg_of_le (unitSeq_differences_nonneg k j) (unitSeq_differences_le k j)
      (unitSeq_summable hk)
  have hS' (j : ℕ) := eta_summable (hS j) (unitSeq_differences_nonneg k j)
  rw [← eta_unit_eq hk, eta_transform m _ hS']
  rw [add_sub_cancel_left, eta, abs_le, ← unitSeq_tsum hk]
  have hh (n : ℕ) : |(-1 : ℝ) ^ n * differences (unitSeq k) m n| ≤ unitSeq k n := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (unitSeq_differences_nonneg k m n)]
    exact unitSeq_differences_le k m n
  constructor
  · rw [← tsum_neg]
    exact Summable.tsum_le_tsum (fun n => (abs_le.mp (hh n)).1) (unitSeq_summable hk).neg (hS' m)
  · exact Summable.tsum_le_tsum (fun n => (abs_le.mp (hh n)).2) (hS' m) (unitSeq_summable hk)

private def roundedEval (k n : ℕ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c / ((n + 1) ^ k : ℕ) + roundedEval k (n + 1) cs

private theorem int_floor_bounds (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ((a / (b : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) / b ∧
      (a : ℝ) / b ≤ ((a / (b : ℤ) : ℤ) : ℝ) + 1 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hbR]
    exact_mod_cast Int.ediv_mul_le a hb'.ne'
  · rw [div_le_iff₀ hbR]
    exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb').le

private theorem roundedEval_bounds (k n : ℕ) (cs : List ℤ) :
    (roundedEval k n cs : ℝ) ≤ seqEval cs (fun j => unitSeq k (n + j)) ∧
      seqEval cs (fun j => unitSeq k (n + j)) ≤ (roundedEval k n cs : ℝ) + cs.length := by
  induction cs generalizing n with
  | nil => simp [roundedEval, seqEval]
  | cons c cs ih =>
    have he : (fun j => unitSeq k (n + (j + 1))) = (fun j => unitSeq k (n + 1 + j)) := by
      funext j
      congr 1
      omega
    have hb : 0 < (n + 1) ^ k := by positivity
    have h : ((c / (((n + 1) ^ k : ℕ) : ℤ) : ℤ) : ℝ) ≤ (c : ℝ) * unitSeq k n ∧
        (c : ℝ) * unitSeq k n ≤ ((c / (((n + 1) ^ k : ℕ) : ℤ) : ℤ) : ℝ) + 1 := by
      simpa only [unitSeq, Nat.cast_pow, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
        using int_floor_bounds c hb
    simp only [roundedEval, seqEval, Nat.add_zero, Int.cast_add, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    rw [he]
    obtain ⟨hl, hh⟩ := ih (n + 1)
    exact ⟨add_le_add h.1 hl, by linarith [h.2, hh]⟩

/-- Common denominator for the nonnegative rational interval endpoints. -/
private def scale : ℕ := 10 ^ 100

private theorem scale_pos : (0 : ℝ) < (scale : ℝ) := by unfold scale; positivity

private structure Box where
  low : ℕ
  high : ℕ

private def Box.contains (i : Box) (x : ℝ) : Prop :=
  (i.low : ℝ) ≤ (scale : ℝ) * x ∧ (scale : ℝ) * x ≤ i.high

private theorem Box.nonneg {i : Box} {x : ℝ} (h : i.contains x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans h.1) scale_pos

private theorem nat_floor_bounds (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧
      (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hbR]
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_le_iff₀ hbR]
    exact_mod_cast (show a ≤ (a / b + 1) * b by
      rw [Nat.add_mul, Nat.one_mul]
      exact (Nat.lt_div_mul_add hb).le)

private def Box.one : Box := ⟨scale, scale⟩
private theorem Box.contains_one : Box.one.contains 1 := by simp [Box.one, Box.contains]

private def Box.ofRatio (a b : ℕ) : Box := ⟨scale * a / b, scale * a / b + 1⟩

private theorem Box.contains_ratio (a b : ℕ) (hb : 0 < b) :
    (Box.ofRatio a b).contains ((a : ℝ) / b) := by
  have h := nat_floor_bounds (scale * a) hb
  rw [Nat.cast_mul, mul_div_assoc] at h
  exact h

private def Box.mul (i j : Box) : Box :=
  ⟨i.low * j.low / scale, i.high * j.high / scale + 1⟩

private theorem Box.contains_mul {i j : Box} {x y : ℝ} (hx : i.contains x) (hy : j.contains y) :
    (i.mul j).contains (x * y) := by
  have hS : 0 < scale := by unfold scale; decide
  have hL := (nat_floor_bounds (i.low * j.low) hS).1
  have hU := (nat_floor_bounds (i.high * j.high) hS).2
  rw [Nat.cast_mul] at hL hU
  constructor
  · refine hL.trans ((div_le_iff₀ scale_pos).2 ?_)
    rw [show (scale : ℝ) * (x * y) * scale = ((scale : ℝ) * x) * ((scale : ℝ) * y) by ring]
    exact mul_le_mul hx.1 hy.1 (by positivity) (mul_nonneg scale_pos.le (Box.nonneg hx))
  · refine ((le_div_iff₀ scale_pos).2 ?_).trans hU
    rw [show (scale : ℝ) * (x * y) * scale = ((scale : ℝ) * x) * ((scale : ℝ) * y) by ring]
    exact mul_le_mul hx.2 hy.2 (mul_nonneg scale_pos.le (Box.nonneg hy)) (by positivity)

private def Box.div (i j : Box) : Box :=
  ⟨scale * i.low / j.high, scale * i.high / max scale j.low + 1⟩

private theorem Box.contains_div {i j : Box} {x y : ℝ} (hx : i.contains x) (hy : j.contains y)
    (hy1 : 1 ≤ y) : (i.div j).contains (x / y) := by
  have hyS : (scale : ℝ) ≤ (scale : ℝ) * y := le_mul_of_one_le_right scale_pos.le hy1
  have hyL : 0 < max scale j.low := lt_of_lt_of_le (by unfold scale; decide) (le_max_left _ _)
  have hyH : 0 < j.high := by exact_mod_cast scale_pos.trans_le (hyS.trans hy.2)
  have Hy : (0 : ℝ) < (scale : ℝ) * y := scale_pos.trans_le hyS
  have hyM : ((max scale j.low : ℕ) : ℝ) ≤ (scale : ℝ) * y := by
    rw [Nat.cast_max]
    exact max_le hyS hy.1
  have h := (nat_floor_bounds (scale * i.low) hyH).1
  have h' := (nat_floor_bounds (scale * i.high) hyL).2
  rw [Nat.cast_mul] at h h'
  have hs : (scale : ℝ) * ((scale : ℝ) * x) / ((scale : ℝ) * y) = (scale : ℝ) * (x / y) := by
    rw [mul_div_assoc, mul_div_mul_left _ _ scale_pos.ne']
  constructor
  · refine h.trans (?_ : (scale : ℝ) * i.low / j.high ≤ (scale : ℝ) * (x / y))
    rw [← hs]
    exact (div_le_div_of_nonneg_left (by positivity) Hy hy.2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 scale_pos.le) Hy.le)
  · refine (?_ : (scale : ℝ) * (x / y) ≤ (scale : ℝ) * i.high / (max scale j.low : ℕ)).trans h'
    rw [← hs]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 scale_pos.le) Hy.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hyL) hyM)

private def Box.pow (i : Box) : ℕ → Box
  | 0 => Box.one
  | n + 1 => (i.pow n).mul i

private theorem Box.contains_pow {i : Box} {x : ℝ} (hi : i.contains x) (n : ℕ) :
    (i.pow n).contains (x ^ n) := by
  induction n with
  | zero => exact Box.contains_one
  | succ n ih => exact Box.contains_mul ih hi

private def zOrder : ℕ := 320
private def zWeights : List ℤ := weights zOrder
private def etaNumerator (k : ℕ) : ℤ := roundedEval k 0 zWeights
private def etaDenominator (k : ℕ) : ℕ := 2 ^ zOrder * (2 ^ k - 2)

private def zBox (k : ℕ) : Box :=
  ⟨scale * ((etaNumerator k).toNat * 2 ^ k) / (etaDenominator k + 2 ^ k),
    scale * ((etaNumerator k + (zWeights.length : ℤ)).toNat * 2 ^ k) / (etaDenominator k - 2 ^ k) + 1⟩

private theorem zBox_core (d e L : ℕ) (u : ℤ) (x : ℝ)
    (hd : 0 < d) (he : d < e) (hx : 0 ≤ x)
    (hlo : (u : ℝ) ≤ ((e : ℝ) / d + 1) * x)
    (hhi : ((e : ℝ) / d - 1) * x ≤ (u : ℝ) + L) :
    (⟨scale * (u.toNat * d) / (e + d),
      scale * ((u + (L : ℤ)).toNat * d) / (e - d) + 1⟩ : Box).contains x := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (d : ℝ) < e := by exact_mod_cast he
  constructor
  · have hpos : 0 < e + d := by omega
    have h := (Box.contains_ratio (u.toNat * d) (e + d) hpos).1
    refine h.trans (mul_le_mul_of_nonneg_left ?_ scale_pos.le)
    rw [Nat.cast_mul, Nat.cast_add, div_le_iff₀ (by positivity : 0 < (e : ℝ) + d)]
    by_cases hu : 0 ≤ u
    · have hcast : (u.toNat : ℝ) = (u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hu
      rw [hcast]
      have ht := mul_le_mul_of_nonneg_right hlo hdR.le
      convert ht using 1
      field_simp [hdR.ne']
    · have h0 := Int.toNat_of_nonpos (le_of_not_ge hu)
      rw [h0, Nat.cast_zero, zero_mul]
      exact mul_nonneg hx (by positivity)
  · have hpos : 0 < e - d := Nat.sub_pos_of_lt he
    have h := (Box.contains_ratio ((u + (L : ℤ)).toNat * d) (e - d) hpos).2
    refine (mul_le_mul_of_nonneg_left ?_ scale_pos.le).trans h
    rw [Nat.cast_mul, Nat.cast_sub he.le, le_div_iff₀ (sub_pos.mpr heR)]
    have hcast : ((u : ℝ) + L) ≤ ((u + (L : ℤ)).toNat : ℝ) := by
      exact_mod_cast Int.self_le_toNat (u + (L : ℤ))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcast hdR.le)
    have ht := mul_le_mul_of_nonneg_right hhi hdR.le
    convert ht using 1
    field_simp [hdR.ne']

private theorem zBox_ok {k : ℕ} (hk : 2 ≤ k) : (zBox k).contains (z k) := by
  let d : ℕ := 2 ^ k
  let e : ℕ := etaDenominator k
  let u : ℤ := etaNumerator k
  let L : ℕ := zWeights.length
  have hd : 4 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ zOrder := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by decide : 2 ≤ zOrder)
  have he : (e : ℝ) = (2 : ℝ) ^ zOrder * ((d : ℝ) - 2) := by
    change ((2 ^ zOrder * (d - 2) : ℕ) : ℝ) = _
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hed : d < e := by
    have hh : (d : ℝ) < e := calc
      (d : ℝ) < 4 * (d - 2) := by linarith
      _ ≤ e := by rw [he]; exact mul_le_mul_of_nonneg_right hpow (by linarith)
    exact_mod_cast hh
  have hT := abs_le.mp (eta_error hk zOrder)
  have hU := roundedEval_bounds k 0 zWeights
  simp only [Nat.zero_add] at hU
  change (u : ℝ) ≤ seqEval zWeights (unitSeq k) ∧ seqEval zWeights (unitSeq k) ≤ (u : ℝ) + L at hU
  have hc : (2 : ℝ) ^ zOrder * ((1 - 2 * ((2 : ℝ) ^ k)⁻¹) * z k) = (e : ℝ) / d * z k := by
    rw [he, show (2 : ℝ) ^ k = (d : ℝ) by simp [d, Nat.cast_pow]]
    field_simp [hdpos.ne']
  change -z k ≤ _ - seqEval zWeights (unitSeq k) ∧ _ - seqEval zWeights (unitSeq k) ≤ z k at hT
  rw [hc] at hT
  apply zBox_core d e L u (z k) (by omega) hed (z_pos hk).le
  · rw [add_mul, one_mul]
    linarith only [hT.1, hU.1]
  · rw [sub_mul, one_mul]
    linarith only [hT.2, hU.2]

private def smallList : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
    173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem smallList_spec : smallPrimes = smallList.toFinset ∧ smallList.Nodup := by decide +kernel

private theorem smallList_ge_two (p : ℕ) (hp : p ∈ smallList) : 2 ≤ p :=
  (Nat.prime_of_mem_primesBelow (smallList_spec.1 ▸ (List.mem_toFinset.mpr hp))).two_le

private theorem list_ratio (l : List ℕ) (a b : ℕ → ℕ) :
    ((l.map a).prod : ℝ) / ((l.map b).prod : ℝ) = (l.map fun p => (a p : ℝ) / b p).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ← ih]
    rw [div_mul_div_comm]

private def correctionDen (p : ℕ) : ℕ := p ^ 2 * (p - 1)

private def smallCorrectionBox : Box :=
  Box.ofRatio (smallList.map fun p => correctionDen p + 1).prod (smallList.map correctionDen).prod

private theorem smallCorrectionBox_ok : smallCorrectionBox.contains smallCorrection := by
  unfold smallCorrectionBox smallCorrection
  have hp (p : ℕ) (hp : p ∈ smallList) : 0 < correctionDen p := by
    have h := smallList_ge_two p hp
    exact Nat.mul_pos (pow_pos (by omega) _) (Nat.sub_pos_of_lt (by omega))
  have h := Box.contains_ratio (smallList.map fun p => correctionDen p + 1).prod
    (smallList.map correctionDen).prod (List.prod_pos (by simpa using hp))
  rw [list_ratio] at h
  rw [smallList_spec.1, List.prod_toFinset _ smallList_spec.2]
  have he : (smallList.map fun p : ℕ => correction ((p : ℝ)⁻¹)) =
      (smallList.map fun p => ((correctionDen p + 1 : ℕ) : ℝ) / correctionDen p) := by
    apply List.map_congr_left
    intro p hp'
    have hp2 := smallList_ge_two p hp'
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have h0 : (p : ℝ) ≠ 0 := by linarith
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    simp only [correction, correctionDen, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_one,
      Nat.cast_sub (show 1 ≤ p by omega)]
    field_simp [h0, h1]
  rw [he]
  exact h

private def smallBaseBox (k : ℕ) : Box :=
  Box.ofRatio (smallList.map fun p => p ^ k - 1).prod (smallList.map fun p => p ^ k).prod

private theorem smallBaseBox_ok (k : ℕ) : (smallBaseBox k).contains (smallBase k) := by
  have hp (p : ℕ) (hp : p ∈ smallList) : 0 < p ^ k := by
    have := smallList_ge_two p hp
    positivity
  unfold smallBaseBox smallBase
  have h := Box.contains_ratio (smallList.map fun p => p ^ k - 1).prod
    (smallList.map fun p => p ^ k).prod (List.prod_pos (by simpa using hp))
  rw [list_ratio] at h
  rw [smallList_spec.1, List.prod_toFinset _ smallList_spec.2]
  have he : (smallList.map fun p => baseFactor p k) =
      (smallList.map fun p => ((p ^ k - 1 : ℕ) : ℝ) / (p ^ k : ℕ)) := by
    apply List.map_congr_left
    intro p hp'
    simp only [baseFactor, inv_pow, Nat.cast_sub (hp p hp'), Nat.cast_one, Nat.cast_pow]
    have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by have := smallList_ge_two p hp'; omega)
    field_simp [h0]
  rw [he]
  exact h

private def tailZBox (k : ℕ) : Box := (zBox k).mul (smallBaseBox k)

private theorem tailZBox_ok {k : ℕ} (hk : 2 ≤ k) : (tailZBox k).contains (tailZ k) :=
  Box.contains_mul (zBox_ok hk) (smallBaseBox_ok k)

private theorem tailZ_one_le {k : ℕ} (hk : 2 ≤ k) : 1 ≤ tailZ k := by
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds (tailZ_tendsto hk) (fun n => ?_)
  apply Finset.one_le_prod
  intro p hp
  have hp' := (Nat.prime_of_mem_primesBelow (mem_sdiff.mp hp).1).two_le
  have hpos := baseFactor_pos hp' (Nat.lt_of_lt_of_le (by decide : 0 < 2) hk)
  have hle : baseFactor p k ≤ 1 := by unfold baseFactor; exact sub_le_self _ (by positivity)
  simpa using (inv_le_inv₀ zero_lt_one hpos).mpr hle

private def powerProdBox : List (ℕ × ℕ) → Box
  | [] => Box.one
  | q :: l => ((tailZBox q.1).pow q.2).mul (powerProdBox l)

private theorem powerProdBox_ok (l : List (ℕ × ℕ)) (h : ∀ q ∈ l, 2 ≤ q.1) :
    (powerProdBox l).contains (powerProd l tailZ) := by
  induction l with
  | nil => exact Box.contains_one
  | cons q l ih =>
    exact Box.contains_mul (Box.contains_pow (tailZBox_ok (h q (List.mem_cons_self ..))) q.2)
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

private def modelBox : Box := ((zBox 2).mul smallCorrectionBox).mul
  ((powerProdBox positivePowers).div (powerProdBox negativePowers))

private theorem modelBox_ok : modelBox.contains (model (z 2) tailZ) := by
  apply Box.contains_mul (Box.contains_mul (zBox_ok (by decide)) smallCorrectionBox_ok)
  apply Box.contains_div (powerProdBox_ok _ (powers_ge_two _ (Or.inl rfl)))
    (powerProdBox_ok _ (powers_ge_two _ (Or.inr rfl)))
  apply List.one_le_prod
  intro v hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  exact one_le_pow₀ (tailZ_one_le (powers_ge_two _ (Or.inr rfl) q hq))

private def lowerNumerator : ℕ :=
  2203856596437859787872828316480089662567173193787858634170495544871668868118526954975726604

private def upperNumerator : ℕ :=
  2203856596437859787872828316480089662567173193787858634170495544871668868118526954975726605

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem modelBox_data : lowerNumerator * 10 ^ 10 ≤ modelBox.low ∧
    modelBox.high ≤ upperNumerator * 10 ^ 10 := by decide +kernel

private theorem model_enclosure : (lowerNumerator : ℝ) / 10 ^ 90 ≤ model (z 2) tailZ ∧
    model (z 2) tailZ ≤ (upperNumerator : ℝ) / 10 ^ 90 := by
  have hl : (lowerNumerator : ℝ) * (10 : ℝ) ^ 10 ≤ modelBox.low := by exact_mod_cast modelBox_data.1
  have hu : (modelBox.high : ℝ) ≤ (upperNumerator : ℝ) * (10 : ℝ) ^ 10 := by exact_mod_cast modelBox_data.2
  have hs : (scale : ℝ) = (10 : ℝ) ^ 100 := by norm_num [scale]
  have h1 := hl.trans modelBox_ok.1
  have h2 := modelBox_ok.2.trans hu
  rw [hs] at h1 h2
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < (10 : ℝ) ^ 90)]
    linarith only [h1]
  · rw [le_div_iff₀ (by positivity : 0 < (10 : ℝ) ^ 90)]
    linarith only [h2]

private def decimalDigits : ℕ :=
  559228680712428042425434336703982067486565361242428273165900891025666226376294609004854

private theorem sum_enclosure :
    (decimalDigits : ℝ) / 10 ^ 87 ≤ 1 - (∑' n, a n) / 5 ∧
      1 - (∑' n, a n) / 5 < ((decimalDigits : ℝ) + 1) / 10 ^ 87 := by
  have hδ : 0 < 1 - δ := sub_pos.mpr δ_lt_one
  have hL := (mul_le_mul_of_nonneg_left model_enclosure.1 hδ.le).trans model_bounds.1
  have hU := model_bounds.2.trans (div_le_div_of_nonneg_right model_enclosure.2 hδ.le)
  constructor
  · calc (decimalDigits : ℝ) / 10 ^ 87 ≤ 1 - ((upperNumerator : ℝ) / 10 ^ 90 / (1 - δ)) / 5 := by
          norm_num [decimalDigits, upperNumerator, δ]
      _ ≤ _ := by linarith only [hU]
  · calc 1 - (∑' n, a n) / 5 ≤ 1 - ((1 - δ) * ((lowerNumerator : ℝ) / 10 ^ 90)) / 5 := by
          linarith only [hL]
      _ < _ := by norm_num [decimalDigits, lowerNumerator, δ]

end A335319

open A335319 OMA.S_oeis_a335319 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335319.main := by
  have hlen : digitsList.length = 87 := rfl
  have hval : Nat.ofDigits 10 digitsList.reverse = decimalDigits := by decide +kernel
  refine ⟨sum_identity.1, ?_⟩
  rw [Int.floor_eq_iff, Int.cast_natCast, hlen, hval, sum_identity.2]
  exact ⟨(div_le_iff₀ (by positivity)).mp sum_enclosure.1,
    (lt_div_iff₀ (by positivity)).mp sum_enclosure.2⟩
