import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
The abundancy index restricts the prime support to `{3, 11, 19, 23, 29, 31, 37}`.
For this support, a bounded search of the exponents and explicit sums of divisors
certify pseudoperfection.
-/

namespace OMA.OddWeirdSevenNineteen

open Finset

private def primes : List ℕ := [3, 11, 19, 23, 29, 31, 37]

-- The power sums and abundancy bounds follow the merged proof
-- `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H1.lean`.
private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

private lemma powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private lemma powerSum_mul_pred_le {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) ≤ p ^ e * p := by
  have h := geom_sum_mul_add (p - 1) (e + 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), ← powerSum_eq_sum, pow_succ] at h
  exact Nat.le.intro h

private def ceiling (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private lemma ceiling_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ ceiling p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_pos.mpr hp').le

private lemma ceiling_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    ceiling q ≤ ceiling p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [ceiling, ceiling, div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  linarith

private lemma powerSum_ratio_le {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (powerSum p e : ℚ) / (p : ℚ) ^ e ≤ ceiling p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  rw [ceiling, div_le_div_iff₀ (pow_pos (zero_lt_one.trans hp') e) (sub_pos.mpr hp'), mul_comm (p : ℚ)]
  have h : (powerSum p e : ℚ) * ((p - 1 : ℕ) : ℚ) ≤ (p : ℚ) ^ e * p := by
    exact_mod_cast powerSum_mul_pred_le hp e
  simpa only [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] using h

private lemma abundancy_le_ceiling {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex ≤ ∏ p ∈ n.primeFactors, ceiling p := by
  calc
    n.abundancyIndex = ∏ p ∈ n.primeFactors,
        (powerSum p (n.factorization p) : ℚ) / (p : ℚ) ^ n.factorization p := by
      rw [Finset.prod_div_distrib, Nat.abundancyIndex, Nat.sum_divisors hn]
      simp_rw [powerSum_eq_sum, ← Nat.cast_pow, ← Nat.cast_prod,
        ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Finset.prod_le_prod (fun p _ => by positivity) fun p hp =>
      powerSum_ratio_le (Nat.prime_of_mem_primeFactors hp).two_le _

private abbrev Permitted (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 13 ∧ p ≠ 17

private lemma small_prime {p : ℕ} (hp : Permitted p) (hlt : p < 41) : p ∈ primes :=
  (show ∀ i : Fin 41, Permitted i.val → i.val ∈ primes from by decide) ⟨p, hlt⟩ hp

private lemma prime_ge {p lo hi : ℕ} (hp : Permitted p) (hlo : lo ≤ p)
    (hgap : ∀ q ∈ Finset.Ico lo hi, ¬ Permitted q) : hi ≤ p := by
  by_contra! hlt
  exact hgap p (Finset.mem_Ico.mpr ⟨hlo, hlt⟩) hp

private lemma support_eq {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card = 7) (hn5 : ¬ 5 ∣ n) (hn7 : ¬ 7 ∣ n)
    (hn13 : ¬ 13 ∣ n) (hn17 : ¬ 17 ∣ n) : n.primeFactors = primes.toFinset := by
  have permitted_of_mem {p : ℕ} (hp : p ∈ n.primeFactors) : Permitted p := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro he; subst p; first | exact ho.not_two_dvd_nat hd | contradiction
  by_contra hne
  let q := n.primeFactors.orderEmbOfFin hc
  have hq (i : Fin 7) : Permitted (q i) := permitted_of_mem (Finset.orderEmbOfFin_mem _ _ _)
  have h6 : 41 ≤ q 6 := by
    by_contra! hlt
    apply hne
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc]; decide)
    intro p hp
    have hr : p ∈ Set.range q := by
      simpa only [q, Finset.range_orderEmbOfFin, Finset.mem_coe] using hp
    obtain ⟨i, rfl⟩ := hr
    exact List.mem_toFinset.mpr (small_prime (hq i) ((q.monotone (Fin.le_last i)).trans_lt hlt))
  have h01 : q 0 < q 1 := q.strictMono (by decide)
  have h12 : q 1 < q 2 := q.strictMono (by decide)
  have h23 : q 2 < q 3 := q.strictMono (by decide)
  have h34 : q 3 < q 4 := q.strictMono (by decide)
  have h45 : q 4 < q 5 := q.strictMono (by decide)
  have h0 : 3 ≤ q 0 := prime_ge (hq 0) (hq 0).1.two_le (by decide)
  have h1 : 11 ≤ q 1 := prime_ge (hq 1) (show 4 ≤ q 1 by omega) (by decide)
  have h2 : 19 ≤ q 2 := prime_ge (hq 2) (show 12 ≤ q 2 by omega) (by decide)
  have h3 : 23 ≤ q 3 := prime_ge (hq 3) (show 20 ≤ q 3 by omega) (by decide)
  have h4 : 29 ≤ q 4 := prime_ge (hq 4) (show 24 ≤ q 4 by omega) (by decide)
  have h5 : 31 ≤ q 5 := prime_ge (hq 5) (show 30 ≤ q 5 by omega) (by decide)
  let b : Fin 7 → ℕ := ![3, 11, 19, 23, 29, 31, 41]
  have hb (i : Fin 7) : 2 ≤ b i := (show ∀ i : Fin 7, 2 ≤ b i from by decide) i
  have hle (i : Fin 7) : b i ≤ q i := by
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
  have hub : n.abundancyIndex ≤ 2 := calc
    _ ≤ ∏ p ∈ n.primeFactors, ceiling p := abundancy_le_ceiling ha.pos.ne'
    _ = ∏ i : Fin 7, ceiling (q i) := by
      rw [← Finset.map_orderEmbOfFin_univ n.primeFactors hc, Finset.prod_map]
      rfl
    _ ≤ ∏ i : Fin 7, ceiling (b i) := Finset.prod_le_prod
      (fun i _ => ceiling_nonneg (hq i).1.two_le) (fun i _ => ceiling_antitone (hb i) (hle i))
    _ ≤ 2 := by norm_num [b, ceiling, Fin.prod_univ_succ]
  exact (not_lt_of_ge hub) (Nat.abundant_iff_two_lt_abundancyIndex.mp ha)

private def number (ps : List ℕ) (f : ℕ → ℕ) : ℕ := (ps.map fun p => p ^ f p).prod

private def divisorSum (ps : List ℕ) (f : ℕ → ℕ) : ℕ :=
  (ps.map fun p => powerSum p (f p)).prod

private def denominator (ps : List ℕ) : ℕ := (ps.map (· - 1)).prod

private lemma divisorSum_mul_denominator_le {ps : List ℕ} (f : ℕ → ℕ)
    (hprime : ∀ p ∈ ps, 1 < p) :
    divisorSum ps f * denominator ps ≤ number ps f * ps.prod := by
  induction ps with
  | nil => simp [divisorSum, denominator, number]
  | cons p ps ih =>
    simp only [divisorSum, denominator, number, List.map_cons, List.prod_cons]
    change (powerSum p (f p) * divisorSum ps f) * ((p - 1) * denominator ps) ≤
      (p ^ f p * number ps f) * (p * ps.prod)
    calc
      _ = (powerSum p (f p) * (p - 1)) * (divisorSum ps f * denominator ps) := by ac_rfl
      _ ≤ (p ^ f p * p) * (number ps f * ps.prod) :=
        Nat.mul_le_mul (powerSum_mul_pred_le (hprime p (by simp)) _)
          (ih fun q hq => hprime q (List.mem_cons_of_mem _ hq))
      _ = _ := by ac_rfl

private lemma partial_ceiling {ps : List ℕ} {f : ℕ → ℕ} {m s : ℕ}
    (hprime : ∀ p ∈ ps, 1 < p)
    (hab : 2 * (m * number ps f) < s * divisorSum ps f) :
    2 * m * denominator ps < s * ps.prod := by
  have hden : 0 < denominator ps := by
    apply List.prod_pos
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact Nat.sub_pos_of_lt (hprime p hp)
  have hmul : (2 * m * denominator ps) * number ps f < (s * ps.prod) * number ps f := calc
    _ = (2 * (m * number ps f)) * denominator ps := by ac_rfl
    _ < (s * divisorSum ps f) * denominator ps := Nat.mul_lt_mul_of_pos_right hab hden
    _ = s * (divisorSum ps f * denominator ps) := by ac_rfl
    _ ≤ s * (number ps f * ps.prod) := Nat.mul_le_mul_left s (divisorSum_mul_denominator_le f hprime)
    _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right hmul

private def lower (p : ℕ) : ℕ := if p = 3 then 3 else 1

/-- Bound the remaining abundancy by the product of `p / (p - 1)` over the remaining primes.
The minimum prime powers of the remaining factors bound the exponent of the next prime. -/
private def search (check : ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [], m, s => if 2 * m < s then check m else true
  | p :: ps, m, s =>
    if s * (p :: ps).prod ≤ 2 * m * denominator (p :: ps) then true else
      let bound := Nat.log p ((10 ^ 21 - 1) / (m * number ps lower))
      (List.range' (lower p) (bound + 1 - lower p)).all fun e =>
        search check ps (m * p ^ e) (s * powerSum p e)

private lemma search_sound {check : ℕ → Bool} {ps : List ℕ} {f : ℕ → ℕ} {m s : ℕ}
    (hprime : ∀ p ∈ ps, 1 < p) (hlo : ∀ p ∈ ps, lower p ≤ f p) (hm : 0 < m)
    (hsize : m * number ps f < 10 ^ 21)
    (hab : 2 * (m * number ps f) < s * divisorSum ps f)
    (hcheck : search check ps m s = true) : check (m * number ps f) = true := by
  induction ps generalizing m s with
  | nil =>
    simp only [number, divisorSum, List.map_nil, List.prod_nil, mul_one] at hab ⊢
    simpa only [search, if_pos hab] using hcheck
  | cons p ps ih =>
    have hp := hprime p (by simp)
    have hprime' (q : ℕ) (hq : q ∈ ps) : 1 < q := hprime q (List.mem_cons_of_mem _ hq)
    have hlo' (q : ℕ) (hq : q ∈ ps) : lower q ≤ f q := hlo q (List.mem_cons_of_mem _ hq)
    have hmin : number ps lower ≤ number ps f :=
      List.prod_map_le_prod_map₀ _ _ (by simp) fun q hq =>
        Nat.pow_le_pow_right (by have := hprime' q hq; omega) (hlo' q hq)
    have hminpos : 0 < number ps lower := by
      apply List.prod_pos
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact pow_pos (Nat.zero_lt_of_lt (hprime' q hq)) _
    have hsize' : (m * p ^ f p) * number ps f < 10 ^ 21 := by
      simpa only [number, List.map_cons, List.prod_cons, Nat.mul_assoc] using hsize
    have hlt : p ^ f p * (m * number ps lower) < 10 ^ 21 := by
      have hle := Nat.mul_le_mul_left (m * p ^ f p) hmin
      simpa only [Nat.mul_assoc, Nat.mul_left_comm] using hle.trans_lt hsize'
    have hle : p ^ f p * (m * number ps lower) ≤ 10 ^ 21 - 1 := by omega
    have he := Nat.le_log_of_pow_le hp ((Nat.le_div_iff_mul_le (Nat.mul_pos hm hminpos)).mpr hle)
    have hmem : f p ∈ List.range' (lower p)
        (Nat.log p ((10 ^ 21 - 1) / (m * number ps lower)) + 1 - lower p) :=
      List.mem_range'_1.mpr ⟨hlo p (by simp), by omega⟩
    simp only [search, if_neg (not_le.mpr (partial_ceiling hprime hab))] at hcheck
    have hbranch := List.all_eq_true.mp hcheck (f p) hmem
    have hab' : 2 * ((m * p ^ f p) * number ps f) <
        (s * powerSum p (f p)) * divisorSum ps f := by
      simpa only [number, divisorSum, List.map_cons, List.prod_cons, Nat.mul_assoc] using hab
    have hresult := ih hprime' hlo' (Nat.mul_pos hm (pow_pos (Nat.zero_lt_of_lt hp) _))
      hsize' hab' hbranch
    simpa only [number, List.map_cons, List.prod_cons, Nat.mul_assoc] using hresult

private lemma primes_prime : ∀ p ∈ primes, Nat.Prime p := by decide

private lemma primes_nodup : primes.Nodup := by decide

private lemma sum_divisors_number {ps : List ℕ} (f : ℕ → ℕ)
    (hnd : ps.Nodup) (hprime : ∀ p ∈ ps, Nat.Prime p) :
    ∑ d ∈ (number ps f).divisors, d = divisorSum ps f := by
  rw [← ArithmeticFunction.sigma_one_apply]
  induction ps with
  | nil => simp [number, divisorSum]
  | cons p ps ih =>
    have hp := hprime p (by simp)
    have hprime' (q : ℕ) (hq : q ∈ ps) : q.Prime := hprime q (List.mem_cons_of_mem _ hq)
    obtain ⟨hpnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hcop : (p ^ f p).Coprime (number ps f) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact ((Nat.coprime_primes hp (hprime' q hq)).mpr (fun he => hpnot (he ▸ hq))).pow _ _
    change ArithmeticFunction.sigma 1 (p ^ f p * number ps f) =
      powerSum p (f p) * divisorSum ps f
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ih hnd' hprime',
      ArithmeticFunction.sigma_one_apply_prime_pow hp, powerSum_eq_sum]

private structure Certificate where
  powers : List ℕ
  omittedDivisors : List ℕ

private def Certificate.exponent (c : Certificate) (p : ℕ) : ℕ :=
  c.powers[primes.idxOf p]?.getD 0

private def Certificate.value (c : Certificate) : ℕ := number primes c.exponent

private abbrev Certificate.Valid (c : Certificate) : Prop :=
  0 < c.value ∧ c.omittedDivisors.Nodup ∧
    (∀ d ∈ c.omittedDivisors, d ∣ c.value ∧ d < c.value) ∧
    divisorSum primes c.exponent = 2 * c.value + c.omittedDivisors.sum

/-- Each row gives the prime exponents and a subset of proper divisors summing to the excess. -/
private def certificates : List Certificate :=
  [⟨[7, 3, 2, 2, 2, 2, 1],
      [26433297, 243967923, 10934593461, 1504172784537, 210038211396387, 5546564619467553]⟩,
   ⟨[7, 2, 2, 2, 2, 2, 2],
      [42849, 296703, 139216401, 48521702727, 197811207913869, 22267586404841877]⟩,
   ⟨[6, 3, 3, 2, 2, 2, 1],
      [20691, 44631, 14862123, 59877291771, 14817643611507, 1330242005510451]⟩,
   ⟨[9, 3, 2, 2, 2, 1, 2],
      [123101, 346357, 252494253, 96324252057, 24605495053227, 4297253516723871]⟩,
   ⟨[6, 3, 2, 2, 2, 2, 2],
      [1369, 1587, 572907, 68681657, 127064858679, 57429060362091,
        7422528801613959, 230098392850032729]⟩,
   ⟨[6, 2, 3, 2, 2, 2, 2],
      [2001, 858363, 7461981549, 3365408074149, 330359648181453, 23803282018968903]⟩,
   ⟨[7, 3, 3, 2, 2, 1, 2],
      [20691, 264627, 7075069767, 971670739617, 463031097265143, 10649715237098289]⟩,
   ⟨[8, 4, 2, 2, 2, 1, 2],
      [218457, 232551, 5920129611, 2008320332337, 910403316969399, 51892989067255743]⟩]

private lemma certificates_valid : ∀ c ∈ certificates, c.Valid := by decide +kernel

-- As in `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H4.lean`,
-- a subset summing to the excess gives a pseudoperfect witness by taking its complement.
private lemma certificate_sound {c : Certificate} (h : c.Valid) : c.value.Pseudoperfect := by
  obtain ⟨hpos, hnd, hproper, hsum⟩ := h
  have hsub : c.omittedDivisors.toFinset ⊆ c.value.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hproper d (List.mem_toFinset.mp hd))
  have htotal : ∑ d ∈ c.value.divisors, d = 2 * c.value + c.omittedDivisors.sum :=
    (sum_divisors_number c.exponent primes_nodup primes_prime).trans hsum
  have homit : ∑ d ∈ c.omittedDivisors.toFinset, d = c.omittedDivisors.sum := by
    simpa using List.sum_toFinset (fun d : ℕ => d) hnd
  refine ⟨hpos, c.value.properDivisors \ c.omittedDivisors.toFinset, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hsplit := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := c.value)
  omega

private def checkedDivisor (n : ℕ) : Bool := certificates.any fun c => decide (c.value ∣ n)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private lemma search_verified : search checkedDivisor primes 1 1 = true := by decide +kernel

end OMA.OddWeirdSevenNineteen

open OMA.OddWeirdSevenNineteen in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H3_R1.H4 := by
  intro n hn ho ha hd hc hn5 hn7 _h11 h3 hn13 hn17 _h19
  have hsupport := support_eq ho ha hc hn5 hn7 hn13 hn17
  have hnum : number primes n.factorization = n := by
    rw [number, ← List.prod_toFinset _ primes_nodup, ← hsupport]
    exact (Nat.prod_primeFactors_pow_factorization ha.pos.ne').symm
  have hsum := sum_divisors_number n.factorization primes_nodup primes_prime
  rw [hnum] at hsum
  have hab := (Nat.abundant_iff_sum_divisors.mp ha).trans_eq hsum
  have hlo (p : ℕ) (hp : p ∈ primes) : lower p ≤ n.factorization p := by
    by_cases he : p = 3
    · simpa [lower, he] using h3
    · have hpf : p ∈ n.primeFactors := by simpa [hsupport] using hp
      rw [lower, if_neg he]
      exact ((primes_prime p hp).dvd_iff_one_le_factorization ha.pos.ne').mp
        (Nat.dvd_of_mem_primeFactors hpf)
  have hcheck := search_sound (f := n.factorization) (ps := primes) (m := 1) (s := 1)
    (fun p hp => (primes_prime p hp).one_lt) hlo (by decide)
    (by simpa only [one_mul, hnum] using hn) (by simpa only [one_mul, hnum] using hab)
    search_verified
  rw [one_mul, hnum] at hcheck
  obtain ⟨c, hc, hcd⟩ := List.any_eq_true.mp hcheck
  have hdvd : c.value ∣ n := of_decide_eq_true hcd
  have hps := certificate_sound (certificates_valid c hc)
  by_cases he : c.value = n
  · exact he ▸ hps
  · have hlt := lt_of_le_of_ne (Nat.le_of_dvd ha.pos hdvd) he
    have hdef := hd c.value (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
    obtain ⟨_, t, ht, ht_sum⟩ := hps
    have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) ht
    rw [ht_sum] at hle
    exact (not_le_of_gt hdef hle).elim
