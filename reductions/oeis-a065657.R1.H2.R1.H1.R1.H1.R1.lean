import OMAReductions.R_oeis_a065657_R1_H2_R1_H1_R1

/-!
Comparison with the support of 98845053 gives a narrow rational window for
the totient ratio. When 5, 7 and 11 divide the argument, no pair of remaining
primes can put the ratio in that window. Three extra primes force a lower
bound on the radical by the arithmetic-geometric mean inequality.
-/
namespace OMA.R_oeis_a065657_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a065657 Finset

private theorem golden_bounds : (1618033988 / 1000000000 : ℝ) < Real.goldenRatio ∧
    Real.goldenRatio < 1618033989 / 1000000000 := by
  have hlo : (2236067976 / 1000000000 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 5 < (2236067978 / 1000000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold Real.goldenRatio
  constructor <;> linarith

set_option maxRecDepth 4096 in
private theorem totient_candidate (t : ℕ) : (98845053 * 3 ^ t).totient = 61089600 * 3 ^ t := by
  induction t with
  | zero =>
    change (98845053 : ℕ).totient = 61089600
    rw [show (98845053 : ℕ) = 3 * (23 * (53 * (151 * 179))) by decide,
      Nat.totient_mul (by decide : (3 : ℕ).Coprime (23 * (53 * (151 * 179)))),
      Nat.totient_mul (by decide : (23 : ℕ).Coprime (53 * (151 * 179))),
      Nat.totient_mul (by decide : (53 : ℕ).Coprime (151 * 179)),
      Nat.totient_mul (by decide : (151 : ℕ).Coprime 179),
      Nat.totient_prime (by decide : Nat.Prime 3),
      Nat.totient_prime (by decide : Nat.Prime 23),
      Nat.totient_prime (by decide : Nat.Prime 53),
      Nat.totient_prime (by decide : Nat.Prime 151),
      Nat.totient_prime (by decide +kernel : Nat.Prime 179)]
  | succ t ih =>
    have hd : 3 ∣ 98845053 * 3 ^ t := dvd_mul_of_dvd_left (by decide : (3 : ℕ) ∣ 98845053) _
    calc
      (98845053 * 3 ^ (t + 1)).totient = (3 * (98845053 * 3 ^ t)).totient := by
        congr 1
        rw [pow_succ]
        ring
      _ = 3 * (98845053 * 3 ^ t).totient := Nat.totient_mul_of_prime_of_dvd (by decide) hd
      _ = 61089600 * 3 ^ (t + 1) := by
        rw [ih, pow_succ]
        ring

private theorem candidate_distance (t : ℕ) :
    OMA.S_oeis_a065657.dist (98845053 * 3 ^ t) = 98845053 / 61089600 - Real.goldenRatio := by
  unfold OMA.S_oeis_a065657.dist
  rw [totient_candidate]
  push_cast
  have hr : ((98845053 : ℝ) * 3 ^ t) / (61089600 * 3 ^ t) = 98845053 / 61089600 := by
    field_simp [pow_ne_zero t (by norm_num : (3 : ℝ) ≠ 0)] <;> ring
  have hpos : 0 ≤ (98845053 / 61089600 : ℝ) - Real.goldenRatio := by
    linarith [golden_bounds.2]
  rw [hr, abs_of_nonneg hpos]

private theorem digit_candidate {r : ℕ} (hr : 8 ≤ r) :
    ∃ t : ℕ, 10 ^ (r - 1) ≤ 98845053 * 3 ^ t ∧ 98845053 * 3 ^ t < 10 ^ r := by
  have hex : ∃ t : ℕ, 10 ^ (r - 1) ≤ 98845053 * 3 ^ t := by
    have pow_bound (t : ℕ) : t ≤ 3 ^ t := by
      induction t with
      | zero => decide
      | succ t ih =>
        have hpos : 0 < (3 : ℕ) ^ t := by positivity
        rw [pow_succ]
        omega
    let t := 10 ^ (r - 1)
    exact ⟨t, (pow_bound t).trans (by omega : 3 ^ t ≤ 98845053 * 3 ^ t)⟩
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases he : k with
  | zero =>
    have hcap : 100000000 ≤ (10 : ℕ) ^ r :=
      Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hr
    simpa [he] using (show (98845053 : ℕ) < 10 ^ r by omega)
  | succ j =>
    have hlt : j < Nat.find hex := by change j < k; omega
    have hj : 98845053 * 3 ^ j < 10 ^ (r - 1) := Nat.lt_of_not_ge (Nat.find_min hex hlt)
    calc
      98845053 * 3 ^ (j + 1) = 3 * (98845053 * 3 ^ j) := by rw [pow_succ]; ring
      _ < 3 * 10 ^ (r - 1) := Nat.mul_lt_mul_of_pos_left hj (by decide)
      _ ≤ 10 * 10 ^ (r - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ r := by
        calc
          10 * 10 ^ (r - 1) = 10 ^ (r - 1 + 1) := by rw [pow_succ, Nat.mul_comm]
          _ = 10 ^ r := congrArg (fun t : ℕ => 10 ^ t) (by omega)

private theorem narrow_ratio {r n : ℕ} (hr : 8 ≤ r) (hn : n ∈ M r) :
    (161803392 / 100000000 : ℚ) ≤ (n : ℚ) / n.totient ∧
      (n : ℚ) / n.totient ≤ 161803406 / 100000000 := by
  obtain ⟨t, hlow, hhigh⟩ := digit_candidate hr
  have hdist := hn.2.2 (98845053 * 3 ^ t) hlow hhigh
  rw [candidate_distance] at hdist
  unfold OMA.S_oeis_a065657.dist at hdist
  have hb := abs_le.mp hdist
  have hR : (161803392 / 100000000 : ℝ) ≤ (n : ℝ) / n.totient ∧
      (n : ℝ) / n.totient ≤ 161803406 / 100000000 := by
    constructor <;> linarith [hb.1, hb.2, golden_bounds.1]
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.1
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.2

private def factor (p : ℕ) : ℚ := p / ((p : ℚ) - 1)

private theorem factor_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold factor
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private theorem factor_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    factor q ≤ factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpqQ : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold factor
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith only [hpqQ])

private theorem factor_add_inv {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℚ) + 1 / p ≤ factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have he : factor p = 1 + 1 / ((p : ℚ)-1) := by
    unfold factor
    field_simp [show (p : ℚ) - 1 ≠ 0 by linarith] <;> ring
  rw [he]
  have hInv := one_div_le_one_div_of_le (by linarith : 0 < (p : ℚ)-1)
    (by linarith : (p : ℚ)-1 ≤ p)
  linarith only [hInv]

private theorem ratio_euler {n : ℕ} (hn : 0 < n) :
    (n : ℚ) / n.totient = ∏ p ∈ n.primeFactors, factor p := by
  have ht : (0 : ℚ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hProd : 0 < ∏ p ∈ n.primeFactors, (p-1) := by
    exact Finset.prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hcast : (∏ p ∈ n.primeFactors, ((p : ℚ)-1)) =
      (↑(∏ p ∈ n.primeFactors, (p-1)) : ℚ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  simp only [factor, Finset.prod_div_distrib]
  rw [hcast, ← Nat.cast_prod]
  apply (div_eq_div_iff ht.ne' (by exact_mod_cast hProd.ne')).mpr
  exact_mod_cast (Nat.totient_mul_prod_primeFactors n).symm.trans (mul_comm _ _)

private def lower : ℚ := 161803392 / 100000000
private def upper : ℚ := 161803406 / 100000000
private def alpha : ℚ := 77 / 48

private theorem alpha_nonneg : 0 ≤ alpha := by norm_num [alpha]

private theorem prime_ge_127 {p : ℕ} (hp : p.Prime) (h : alpha * factor p ≤ upper) : 127 ≤ p := by
  have h117 : 117 ≤ p := by
    by_contra! hlt
    have hc : upper < alpha * factor 116 := by norm_num [alpha, upper, factor]
    exact (hc.trans_le (mul_le_mul_of_nonneg_left
      (factor_antitone hp.two_le (by omega : p ≤ 116)) alpha_nonneg)).not_ge h
  by_contra! hlt
  have hGap : ∀ i : Fin 10, ¬ (117 + i.val).Prime := by decide +kernel
  exact hGap ⟨p-117, by omega⟩ (by
    change (117+(p-117)).Prime
    rwa [show 117+(p-117) = p by omega])

private def cut (p : ℕ) : ℕ :=
  let c := 161803399 * 48 * (p-1)
  c / (c - 100000000 * 77 * p)

set_option maxHeartbeats 1500000 in
private theorem checked_gaps : ∀ i : Fin 106, (i.val+127).Prime →
    let p := i.val+127
    2 ≤ cut p ∧ upper < alpha * factor p * factor (cut p) ∧
      alpha * factor p * factor (cut p + 1) < lower := by
  decide +kernel

private theorem pair_impossible_ordered {p q : ℕ} (hp : p.Prime) (hle : p ≤ q)
    (hLo : lower ≤ alpha * factor p * factor q)
    (hHi : alpha * factor p * factor q ≤ upper) : False := by
  have hp0 : 0 ≤ factor p := zero_le_one.trans (factor_ge_one hp.two_le)
  have hq0 : 0 ≤ factor q := zero_le_one.trans (factor_ge_one (hp.two_le.trans hle))
  have hAP : 0 ≤ alpha * factor p := mul_nonneg alpha_nonneg hp0
  have hlo : 127 ≤ p := prime_ge_127 hp
    ((le_mul_of_one_le_right hAP (factor_ge_one (hp.two_le.trans hle))).trans hHi)
  have hhi : p ≤ 232 := by
    by_contra! ht
    have ha := factor_antitone (p := 233) (by decide) (by omega : 233 ≤ p)
    have hb := factor_antitone (p := 233) (by decide) (by omega : 233 ≤ q)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left ha alpha_nonneg) hb hq0
      (show 0 ≤ alpha * factor 233 by norm_num [alpha, factor])
    have hbad : alpha * factor 233 * factor 233 < lower := by norm_num [alpha, factor, lower]
    exact ((hLo.trans hmul).trans_lt hbad).false
  let i : Fin 106 := ⟨p-127, by omega⟩
  have hi : i.val+127 = p := by dsimp [i]; omega
  have hiPrime : (i.val+127).Prime := by rwa [hi]
  have h := checked_gaps i hiPrime
  change 2 ≤ cut (i.val+127) ∧ upper < alpha * factor (i.val+127) * factor (cut (i.val+127)) ∧
    alpha * factor (i.val+127) * factor (cut (i.val+127)+1) < lower at h
  rw [hi] at h
  obtain ⟨hc, hleft, hright⟩ := h
  by_cases hq : q ≤ cut p
  · have hm := mul_le_mul_of_nonneg_left (factor_antitone (hp.two_le.trans hle) hq) hAP
    exact (hleft.trans_le (hm.trans hHi)).false
  · have hm := mul_le_mul_of_nonneg_left (factor_antitone (by omega : 2 ≤ cut p+1)
        (by omega : cut p+1 ≤ q)) hAP
    exact ((hLo.trans hm).trans_lt hright).false

private theorem pair_impossible {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hLo : lower ≤ alpha * factor p * factor q)
    (hHi : alpha * factor p * factor q ≤ upper) : False := by
  by_cases h : p ≤ q
  · exact pair_impossible_ordered hp h hLo hHi
  · have hswap : alpha * factor q * factor p = alpha * factor p * factor q := by ring
    exact pair_impossible_ordered hq (le_of_lt (lt_of_not_ge h))
      (by rwa [hswap]) (by rwa [hswap])

private theorem cubic_mean {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    27 * (x*y*z) ≤ (x+y+z)^3 := by
  let S := x+y+z
  let T := x*y + y*z + z*x
  let P := x*y*z
  have hS : 0 < S := by dsimp [S]; positivity
  have hT : 0 ≤ 3*T := by dsimp [T]; positivity
  have hST : 3*T ≤ S^2 := by
    dsimp [S,T]
    nlinarith only [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]
  have hTP : 3*P*S ≤ T^2 := by
    dsimp [S,T,P]
    nlinarith only [sq_nonneg (x*y-y*z), sq_nonneg (y*z-z*x), sq_nonneg (z*x-x*y)]
  have hSq := mul_le_mul hST hST hT (sq_nonneg S)
  have hC : (27*P)*S ≤ S^3*S := by nlinarith only [hSq,hTP]
  exact (mul_le_mul_iff_left₀ hS).mp hC

private theorem triple_bound {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : alpha * (factor a * factor b * factor c) ≤ upper) : 41063625 ≤ a*b*c := by
  let x : ℚ := 1/a
  let y : ℚ := 1/b
  let z : ℚ := 1/c
  have haQ : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbQ : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  have hcQ : (0 : ℚ) < c := by exact_mod_cast (by omega : 0 < c)
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hCross : 0 ≤ x*y+x*z+y*z+x*y*z := by positivity
  have hOne : 1+x+y+z ≤ (1+x)*(1+y)*(1+z) := by nlinarith only [hCross]
  have hFactors : (1+x)*(1+y)*(1+z) ≤ factor a * factor b * factor c := by
    apply mul_le_mul
    · exact mul_le_mul (factor_add_inv ha) (factor_add_inv hb) (by positivity)
        (zero_le_one.trans (factor_ge_one ha))
    · exact factor_add_inv hc
    · positivity
    · exact mul_nonneg (zero_le_one.trans (factor_ge_one ha)) (zero_le_one.trans (factor_ge_one hb))
  have hScaled := (mul_le_mul_of_nonneg_left (hOne.trans hFactors) alpha_nonneg).trans h
  have hS : x+y+z ≤ (1/115 : ℚ) := by
    norm_num [alpha, upper] at hScaled
    linarith only [hScaled]
  have hCube := (cubic_mean hx hy hz).trans (pow_le_pow_left₀ (by positivity) hS 3)
  have hInv : x*y*z = 1/((a : ℚ) * b * c) := by
    dsimp [x,y,z]
    field_simp [haQ.ne', hbQ.ne', hcQ.ne'] <;> ring
  rw [hInv, ← mul_div_assoc, mul_one] at hCube
  have hMul := (div_le_iff₀ (by positivity : 0 < (a : ℚ)*b*c)).mp hCube
  have hABC : (41063625 : ℚ) ≤ (a : ℚ)*b*c := by norm_num at hMul; linarith only [hMul]
  exact_mod_cast hABC

private def base : Finset ℕ := {5,7,11}

private theorem base_subset {n : ℕ} (hn : 0 < n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) :
    base ⊆ n.primeFactors := by
  intro p hp
  simp only [base, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by decide : Nat.Prime 5).mem_primeFactors h5 hn.ne'
  · exact (by decide : Nat.Prime 7).mem_primeFactors h7 hn.ne'
  · exact (by decide : Nat.Prime 11).mem_primeFactors h11 hn.ne'

private theorem base_prod {T : Type} [CommMonoid T] (f : ℕ → T) :
    (∏ q ∈ base, f q) = f 5 * f 7 * f 11 := by
  unfold base
  rw [Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7,11} : Finset ℕ)),
    Finset.prod_pair (by decide : (7 : ℕ) ≠ 11), mul_assoc]

private theorem ratio_rest {n : ℕ} (hn : 0 < n) (hbase : base ⊆ n.primeFactors) :
    (n : ℚ) / n.totient = alpha * ∏ q ∈ n.primeFactors \ base, factor q := by
  have hAlpha : factor 5 * factor 7 * factor 11 = alpha := by norm_num [alpha,factor]
  rw [ratio_euler hn, ← Finset.prod_sdiff hbase, base_prod, hAlpha, mul_comm]

private theorem radical_rest {n : ℕ} (hn : 0 < n) (hbase : base ⊆ n.primeFactors) :
    385 * ∏ q ∈ n.primeFactors \ base, q ≤ n := by
  have hProd : (∏ q ∈ n.primeFactors, q) = 385 * ∏ q ∈ n.primeFactors \ base, q := by
    rw [← Finset.prod_sdiff hbase, base_prod, show (5*7*11 : ℕ) = 385 by decide, mul_comm]
  rw [← hProd]
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

private theorem six_support {n : ℕ} (hn : 0 < n) (hBase : base ⊆ n.primeFactors)
    (hCard : 5 ≤ n.primeFactors.card)
    (hL : lower ≤ (n : ℚ)/n.totient) (hU : (n : ℚ)/n.totient ≤ upper) :
    6 ≤ n.primeFactors.card := by
  by_contra! h
  let rest := n.primeFactors \ base
  have hc : rest.card = 2 := by
    dsimp only [rest]
    rw [Finset.card_sdiff_of_subset hBase, show base.card = 3 by decide]
    omega
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ n.primeFactors := (Finset.mem_sdiff.mp (show a ∈ rest by rw [he]; simp)).1
  have hb : b ∈ n.primeFactors := (Finset.mem_sdiff.mp (show b ∈ rest by rw [he]; simp)).1
  have hr := ratio_rest hn hBase
  change (n : ℚ)/n.totient = alpha * ∏ q ∈ rest, factor q at hr
  rw [he, Finset.prod_pair hab, ← mul_assoc] at hr
  exact pair_impossible (Nat.prime_of_mem_primeFactors ha) (Nat.prime_of_mem_primeFactors hb)
    (hr ▸ hL) (hr ▸ hU)

private theorem big_support {n : ℕ} (hn : 0 < n) (hBase : base ⊆ n.primeFactors)
    (hCard : 6 ≤ n.primeFactors.card) (hU : (n : ℚ)/n.totient ≤ upper) :
    15809495625 ≤ n := by
  let rest := n.primeFactors \ base
  have hc : 2 < rest.card := by
    dsimp only [rest]
    rw [Finset.card_sdiff_of_subset hBase, show base.card = 3 by decide]
    omega
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hc
  let S : Finset ℕ := {a,b,c}
  have hSub : S ⊆ rest := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hprime (q : ℕ) (hq : q ∈ rest) : 2 ≤ q :=
    (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).two_le
  have hAtLeast (f : ℕ → ℚ) (hf : ∀ q ∈ rest, 1 ≤ f q) :
      (∏ q ∈ S, f q) ≤ ∏ q ∈ rest, f q :=
    Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun q hq => zero_le_one.trans (hf q (hSub hq))) (fun q hq _ => hf q hq)
  have hThree {T : Type} [CommMonoid T] (f : ℕ → T) :
      (∏ q ∈ S, f q) = f a * f b * f c := by
    unfold S
    rw [Finset.prod_insert (by simp [hab,hac] : a ∉ ({b,c} : Finset ℕ)),
      Finset.prod_pair hbc, mul_assoc]
  have hF := hAtLeast factor (fun q hq => factor_ge_one (hprime q hq))
  rw [hThree] at hF
  have hRatio := (mul_le_mul_of_nonneg_left hF alpha_nonneg).trans
    ((ratio_rest hn hBase).symm.trans_le hU)
  have habc := triple_bound (hprime a ha) (hprime b hb) (hprime c hc) hRatio
  have hRad : a*b*c ≤ ∏ q ∈ rest, q := by
    rw [← hThree (fun q => q)]
    exact Finset.prod_le_prod_of_subset_of_one_le hSub (fun _ _ => Nat.zero_le _)
      (fun q hq _ => (hprime q hq).trans' (by decide))
  exact (Nat.mul_le_mul_left 385 (habc.trans hRad)).trans (radical_rest hn hBase)

/-- Exactly six primes, with five, seven and eleven among them. -/
def H1 : Prop := ∀ r : ℕ, 11 ≤ r → ∀ n ∈ M r,
  ¬ 2 ∣ n → n.primeFactors.card = 6 → 5 ∣ n → 7 ∣ n → 11 ∣ n →
  15809495625 ≤ n → 3 ∣ n

/-- At least seven primes, with five, seven and eleven among them. -/
def H2 : Prop := ∀ r : ℕ, 11 ≤ r → ∀ n ∈ M r,
  ¬ 2 ∣ n → 7 ≤ n.primeFactors.card → 5 ∣ n → 7 ∣ n → 11 ∣ n →
  15809495625 ≤ n → 3 ∣ n

theorem main : H1 → H2 → OMA.R_oeis_a065657_R1_H2_R1_H1_R1.H1 := by
  intro hSix hMany r _ n hn h2 hc h5 h7 h11 hnLower
  have hnPos : 0 < n := by omega
  have hr : 8 ≤ r := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show r ≤ 7 by omega)
    have hLt := hn.2.1
    norm_num at hPow
    omega
  have ⟨hLo,hHi⟩ := narrow_ratio hr hn
  have hBase := base_subset hnPos h5 h7 h11
  have hSupport := six_support hnPos hBase hc hLo hHi
  have hBig := big_support hnPos hBase hSupport hHi
  have hr' : 11 ≤ r := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show r ≤ 10 by omega)
    have hLt := hn.2.1
    norm_num at hPow
    omega
  by_cases h : n.primeFactors.card = 6
  · exact hSix r hr' n hn h2 h h5 h7 h11 hBig
  · exact hMany r hr' n hn h2 (by omega) h5 h7 h11 hBig

end OMA.R_oeis_a065657_R1_H2_R1_H1_R1_H1_R1
