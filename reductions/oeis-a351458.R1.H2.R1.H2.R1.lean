import OMAReductions.R_oeis_a351458_R1_H2_R1

-- Reduction oeis-a351458.R1.H2.R1.H2.R1 of step oeis-a351458.R1.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a351458_R1_H2_R1_H2_R1

/-!
At index twice an odd prime, use the number of repeated odd prime factors
as a single parameter. The two remaining tests are finite at each value.
In the even obstruction the Mersenne factor divides the odd part and just
one prime power supplies the new prime. Simple primes are reconstructed
by successively cancelling the gcd. For odd inputs this takes one step.
A rational Euler product sieve gives a lower bound of 1384 on the odd
rank in both tests. The case q=5, a=1 uses the omission of 5.

Credits: Antti Karttunen on A351458, Sudharsan Rajendiran, @YouXiangyu
(#172799) and @ordinarybob (#252310). The Euler factor argument adapts
@justusklocke-cloud, reductions/OeisA17666.conjecture.R1.H2.R1.H2.R1.lean
via LTS Wiki #968835, using Chen and Luo, Odd multiperfect numbers,
https://doi.org/10.1017/S0004972712000858. The sieve and height bounds
adapt our A067843, #276900 and #277072. See also Artjuhov and Kanold via
Pollack, https://www.pollack-math.net/dickson-fixed.pdf.
-/
open Finset ArithmeticFunction
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma BigOperators


private theorem geometric_parity {p : ℕ} (hp : Odd p) (m : ℕ) :
    (∑ j ∈ range m, p ^ j) % 2 = m % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (hp.pow (n := m))]
    omega

private theorem odd_not_two_dvd {n : ℕ} (hn : Odd n) : ¬ 2 ∣ n := by
  rw [← even_iff_two_dvd]
  exact Nat.not_even_iff_odd.mpr hn

private theorem prime_power_weight {p e : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (σ 1 (p ^ e)).factorization 2 = (if Even e then 0 else (p+1).factorization 2 + (e+1).factorization 2 - 1) := by
  by_cases he : Even e
  · rw [if_pos he]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [sigma_one_apply_prime_pow hp, geometric_parity hodd] at hm
    have hh := Nat.even_iff.mp he
    omega
  · rw [if_neg he]
    have heven : Even (e + 1) := by
      rw [Nat.even_iff] at he ⊢
      omega
    have hsub : 2 ∣ p - 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hval := Nat.odd_iff.mp hodd
      omega
    have hgeom : σ 1 (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
      rw [sigma_one_apply_prime_pow hp]
      exact geom_sum_mul_of_one_le hp.one_lt.le (e + 1)
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv := padicValNat.pow_two_sub_pow hp.one_lt hsub (odd_not_two_dvd hodd)
      (Nat.succ_ne_zero e) heven
    rw [one_pow, ← hgeom,
      padicValNat.mul (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'
        (Nat.sub_ne_zero_of_lt hp.one_lt)] at hv
    simp only [Nat.factorization_def _ Nat.prime_two]
    simp only [Nat.succ_eq_add_one] at hv
    omega

private theorem prime_divisor_odd {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : Odd p := by
  apply (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
  rintro rfl
  exact odd_not_two_dvd hn (Nat.dvd_of_mem_primeFactors hp)

private theorem sigma_factorization_two {n : ℕ} (hn : n ≠ 0) (hodd : Odd n) :
    (σ 1 n).factorization 2 = ∑ p ∈ n.primeFactors, (if Even (n.factorization p) then 0 else (p+1).factorization 2 + (n.factorization p+1).factorization 2 - 1) := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ hn,
    Nat.prod_factorization_eq_prod_primeFactors]
  rw [Nat.factorization_prod_apply (fun p hp => (sigma_pos 1 _
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne')]
  change (∑ p ∈ n.primeFactors, (σ 1 (p ^ n.factorization p)).factorization 2) = _
  exact Finset.sum_congr rfl fun p hp => prime_power_weight
    (Nat.prime_of_mem_primeFactors hp) (prime_divisor_odd hodd hp)

private theorem multiplicity_identity {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0)
    (hodd : Odd n) (hs : σ 1 n = k * n) :
    (∑ p ∈ n.primeFactors, (if Even (n.factorization p) then 0 else (p+1).factorization 2 + (n.factorization p+1).factorization 2 - 1)) = k.factorization 2 := by
  rw [← sigma_factorization_two hn hodd, hs]
  rw [Nat.factorization_mul hk hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (odd_not_two_dvd hodd), add_zero]

private theorem first_valuation {m : ℕ} (hm : m % 4 = 2) : m.factorization 2 = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm0 : m ≠ 0 := by omega
  have hpos : 1 ≤ padicValNat 2 m := by
    apply one_le_padicValNat_of_dvd hm0
    omega
  have hlt : padicValNat 2 m < 2 := by
    by_contra! h
    have hd := (padicValNat_dvd_iff_le hm0).mpr h
    change 4 ∣ m at hd
    omega
  rw [Nat.factorization_def _ Nat.prime_two]
  omega

private theorem value_one_mod_four {m : ℕ} (hm : m ≠ 0) (hval : m.factorization 2 = 1) :
    m % 4 = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.factorization_def _ Nat.prime_two] at hval
  have h2 : 2 ∣ m := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 m)
  have h4 : ¬ 4 ∣ m := by
    intro h
    have hc : 2 ≤ padicValNat 2 m := (padicValNat_dvd_iff_le hm).mp h
    omega
  omega

private theorem weight_eq_zero {p e : ℕ} (hp : Odd p) : (if Even e then 0 else (p+1).factorization 2 + (e+1).factorization 2 - 1) = 0 ↔ Even e := by
  by_cases he : Even e
  · simp [he]
  · have hp2 : 2 ∣ p + 1 := by
      have h := Nat.odd_iff.mp hp
      omega
    have he2 : 2 ∣ e + 1 := by
      rw [Nat.even_iff] at he
      omega
    have hp1 : 0 < (p + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) hp2
    have he1 : 0 < (e + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) he2
    rw [if_neg he]
    constructor
    · intro h
      omega
    · exact fun h => (he h).elim

private theorem weight_one_cases {p e : ℕ} (hp : Odd p) (hw : (if Even e then 0 else (p+1).factorization 2 + (e+1).factorization 2 - 1) = 1) :
    p % 4 = 1 ∧ e % 4 = 1 := by
  have he : ¬ Even e := by
    intro hev
    rw [if_pos hev] at hw
    omega
  have hp2 : 2 ∣ p + 1 := by
    have h := Nat.odd_iff.mp hp
    omega
  have he2 : 2 ∣ e + 1 := by
    rw [Nat.even_iff] at he
    omega
  have hp1 : 0 < (p + 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) hp2
  have he1 : 0 < (e + 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) he2
  rw [if_neg he] at hw
  have hp4 := value_one_mod_four (Nat.succ_ne_zero p) (by omega :
    (p + 1).factorization 2 = 1)
  have he4 := value_one_mod_four (Nat.succ_ne_zero e) (by omega :
    (e + 1).factorization 2 = 1)
  omega

private theorem single_euler_factor {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0)
    (hnOdd : Odd n) (hk4 : k % 4 = 2) (hs : σ 1 n = k * n) :
    ∃ p ∈ n.primeFactors, p % 4 = 1 ∧ n.factorization p % 4 = 1 ∧
      ∀ q ∈ n.primeFactors, q ≠ p → Even (n.factorization q) := by
  classical
  let f := fun p => (if Even (n.factorization p) then 0 else (p+1).factorization 2 + (n.factorization p+1).factorization 2 - 1)
  have hsum := multiplicity_identity hn hk hnOdd hs
  rw [first_valuation hk4] at hsum
  change (∑ p ∈ n.primeFactors, f p) = 1 at hsum
  have hex : ∃ p ∈ n.primeFactors, f p ≠ 0 := by
    by_contra! h
    have hz : (∑ p ∈ n.primeFactors, f p) = 0 := Finset.sum_eq_zero h
    omega
  obtain ⟨p, hp, hpos⟩ := hex
  have hsplit := Finset.add_sum_erase n.primeFactors f hp
  have hp1 : f p = 1 := by omega
  have hrest : (∑ q ∈ n.primeFactors.erase p, f q) = 0 := by omega
  obtain ⟨hp4, he4⟩ := weight_one_cases (prime_divisor_odd hnOdd hp) hp1
  refine ⟨p, hp, hp4, he4, ?_⟩
  intro q hq hqp
  have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hqp, hq⟩)
  exact (weight_eq_zero (prime_divisor_odd hnOdd hq)).mp (by
    change f q = 0
    omega)
private lemma ratio116 {number slack L R : ℕ} (hpR : 0 < R) (D : ℕ) (hD : 1 < D) (initial : Finset ℕ) (positive : 0 < number)
    (small : ∀ divisor ∈ initial, 1 < divisor ∧ divisor ≤ D)
    (outside : ∀ divisor ∈ number.primeFactors, divisor ∉ initial → D ≤ divisor)
    (size : number.primeFactors.card ≤ initial.card + slack)
    (certificate : L * (∏ divisor ∈ initial, divisor) * D ^ slack <
      R * (∏ divisor ∈ initial, (divisor - 1)) * (D-1:ℕ) ^ slack) : L * number < R * number.totient := by
  let weight := fun divisor : ℕ => 1 - (divisor : ℚ)⁻¹
  let cutoff : ℚ := weight D
  have hD' : (1:ℚ) < D := by exact_mod_cast hD
  have hd : 0 < D := by omega
  have cutpos : 0 ≤ cutoff := by
    dsimp [cutoff,weight]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hD'.le)
  have cutle : cutoff ≤ 1 := sub_le_self _ (by positivity)
  have cross : (∏ divisor ∈ initial, weight divisor) * (∏ divisor ∈ initial, (divisor : ℚ)) =
      ∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro divisor belongs
    have h := (small divisor belongs).1
    dsimp [weight]; rw [Nat.cast_sub h.le, Nat.cast_one, sub_mul, one_mul,
      inv_mul_cancel₀ (by exact_mod_cast (show divisor ≠ 0 by omega) : (divisor : ℚ) ≠ 0)]
  have converted : (L:ℚ) * (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack <
      R * (∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ)) * (D-1:ℕ) ^ slack := by
    simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr certificate
  have exactLower : (L:ℚ) / R < (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack := by
    have positiveProd : (0 : ℚ) < ∏ divisor ∈ initial, (divisor : ℚ) := prod_pos fun divisor belongs => by
      exact_mod_cast Nat.zero_lt_of_lt (small divisor belongs).1
    apply (mul_lt_mul_iff_left₀ (show (0 : ℚ) < (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack by positivity)).mp
    have regroup : ((∏ divisor ∈ initial, weight divisor) * cutoff ^ slack) * ((∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack) =
        ((∏ divisor ∈ initial, weight divisor) * ∏ divisor ∈ initial, (divisor : ℚ)) * (cutoff ^ slack * D ^ slack) := by ring
    have hmul : cutoff * D = ((D-1:ℕ):ℚ) := by
      dsimp [cutoff,weight]
      rw [Nat.cast_sub hD.le,Nat.cast_one,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
    rw [regroup, cross, ← mul_pow, hmul]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith only [converted]
  have mono {first second : ℕ} (above : 0 < first) (ordered : first ≤ second) : weight first ≤ weight second := by
    dsimp [weight]; apply sub_le_sub_left
    simpa [one_div] using one_div_le_one_div_of_le (by exact_mod_cast above : 0 < (first : ℚ))
      (by exact_mod_cast ordered : (first : ℚ) ≤ second)
  have nonneg {divisor : ℕ} (pos : 0 < divisor) : 0 ≤ weight divisor := by
    simpa [weight] using mono (by decide : 0 < 1) pos
  have extraSize : (number.primeFactors \ initial).card ≤ (initial \ number.primeFactors).card + slack := by
    have left := card_sdiff_add_card_inter initial number.primeFactors
    have right := card_sdiff_add_card_inter number.primeFactors initial
    rw [inter_comm] at right; omega
  have missingBound : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) ≤ cutoff ^ (initial \ number.primeFactors).card := by
    calc
      _ ≤ ∏ _divisor ∈ initial \ number.primeFactors, cutoff := by
        apply prod_le_prod
        · intro divisor mem; exact nonneg (Nat.zero_lt_of_lt (small divisor (mem_sdiff.mp mem).1).1)
        · intro divisor mem
          obtain ⟨gt, bound⟩ := small divisor (mem_sdiff.mp mem).1
          exact mono (Nat.zero_lt_of_lt gt) bound
      _ = _ := by simp
  have lowerDiff : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) * cutoff ^ slack ≤
      ∏ divisor ∈ number.primeFactors \ initial, weight divisor := calc
    _ ≤ cutoff ^ (initial \ number.primeFactors).card * cutoff ^ slack :=
      mul_le_mul_of_nonneg_right missingBound (pow_nonneg cutpos slack)
    _ = cutoff ^ ((initial \ number.primeFactors).card + slack) := by rw [pow_add]
    _ ≤ cutoff ^ (number.primeFactors \ initial).card :=
      pow_le_pow_of_le_one cutpos cutle extraSize
    _ = ∏ _divisor ∈ number.primeFactors \ initial, cutoff := by simp
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => cutpos)
      intro divisor mem
      have bound := outside divisor (mem_sdiff.mp mem).1 (mem_sdiff.mp mem).2
      exact mono hd bound
  have lower : (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack ≤ ∏ divisor ∈ number.primeFactors, weight divisor := by
    rw [← prod_inter_mul_prod_sdiff initial number.primeFactors, ← prod_inter_mul_prod_sdiff number.primeFactors initial,
      inter_comm number.primeFactors initial, mul_assoc]
    exact mul_le_mul_of_nonneg_left lowerDiff (prod_nonneg fun divisor mem =>
      nonneg (Nat.pos_of_mem_primeFactors (mem_inter.mp mem).2))
  have product := exactLower.trans_le lower
  have formula := Nat.totient_eq_mul_prod_factors number
  change (number.totient : ℚ) = number * ∏ divisor ∈ number.primeFactors, weight divisor at formula
  have multiplied := mul_lt_mul_of_pos_left product (by exact_mod_cast positive : (0 : ℚ) < number)
  exact_mod_cast (show (L : ℚ) * number < (R : ℚ) * number.totient by
    rw [formula]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at multiplied
    linarith only [multiplied])

private lemma trial_prime (ds : List ℕ) (q : ℕ) (hq : q.Prime) :
    (ds.any (fun d => decide (1 < d) && decide (d < q) && q % d == 0)) = false := by
  rw [Bool.eq_false_iff]
  intro bad
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd.2) with h | h <;> omega

-- Adapted from @para1lel #276900 (euler74 and the maximum-removal proof of telescope74).
private lemma euler91 {n : ℕ} (hn : 0 < n) :
    sigma 1 n * (∏ p ∈ n.primeFactors, (p-1)) ≤ n * (∏ p ∈ n.primeFactors, p) := by
  have h : (∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) * (p-1)) ≤
      ∏ p ∈ n.primeFactors, p^n.factorization p * p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr, ← pow_succ]
    have hg := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at hg
    omega
  have hs : (∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p)) = sigma 1 n :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn.ne').symm
  have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  rwa [prod_mul_distrib, prod_mul_distrib, hs, hn'] at h

private lemma telescope91 (s : Finset ℕ) (hl : ∀ p ∈ s, 3 ≤ p) :
    2*(∏ p ∈ s, p) ≤ (s.card+2)*(∏ p ∈ s, (p-1)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let p := s.max' hn
      have hp : p ∈ s := max'_mem _ hn
      have hsub : s ⊆ Icc 3 p := fun q hq => mem_Icc.mpr ⟨hl q hq, le_max' _ _ hq⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      have hmax : s.card+2 ≤ p := by have := hl p hp; omega
      have hi := ih (s.erase p) (erase_ssubset hp) (fun q hq => hl q (mem_of_mem_erase hq))
      have hs : p*((s.erase p).card+2) ≤ (s.card+2)*(p-1) := by
        rw [card_erase_of_mem hp, show s.card-1+2 = s.card+1 by have := card_pos.mpr hn; omega]
        nlinarith only [hmax, show p-1+1 = p by omega]
      rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ (fun p => p-1) hp, mul_left_comm 2]
      refine (Nat.mul_le_mul_left p hi).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hs
    · simp [not_nonempty_iff_eq_empty.mp hn]

private lemma multiplier92 {m A K M : ℕ} (ho : Odd m) (ha : 0<A) (hm : M<2*A)
    (he : M*sigma 1 m=K*A*m) : K ≤ m.primeFactors.card+2 := by
  have hl (p) (hp : p ∈ m.primeFactors) : 3 ≤ p := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    omega
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p-1) := prod_pos fun p hp => by have := hl p hp; omega
  have hp := ho.pos
  apply Nat.le_of_mul_le_mul_right _ hpos
  apply Nat.le_of_mul_le_mul_right _ hp
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    _ = K*A*m*(∏ p ∈ m.primeFactors, (p-1)) := by ring
    _ = M*(sigma 1 m*(∏ p ∈ m.primeFactors, (p-1))) := by rw [← he,mul_assoc]
    _ ≤ 2*A*(m*(∏ p ∈ m.primeFactors,p)) := Nat.mul_le_mul hm.le (euler91 hp)
    _ = 2*(∏ p ∈ m.primeFactors,p)*m*A := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (telescope91 _ hl))
private lemma sieve116 {m x L R : ℕ} (ho : Odd m) (hx : ¬ x ∣ m)
    (hr : 0 < R) (he : R*m ≤ L*sigma 1 m)
    (n : ℕ) (ds : List ℕ)
    (hc : let l := ((List.range n).map (fun i => 2*i+3)).filter fun q =>
            q != x && !(ds.any fun d => decide (1 < d) && decide (d < q) && q % d == 0)
          1383 ≤ l.length ∧ L*l.prod < R*(l.map (fun q => q-1)).prod) :
    1384 ≤ m.primeFactors.card := by
  let D := 2*n+3
  let l := ((List.range n).map (fun i => 2*i+3)).filter fun q =>
    q != x && !(ds.any fun d => decide (1 < d) && decide (d < q) && q % d == 0)
  have inj : Function.Injective (fun i : ℕ => 2*i+3) := by
    intro i j h
    change 2*i+3 = 2*j+3 at h
    omega
  have hl' : l.Nodup := (List.nodup_range.map inj).filter _
  have hs (q : ℕ) (hq : q ∈ l.toFinset) : 1 < q ∧ q ≤ D := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    have := List.mem_range.mp hi
    unfold D;omega
  have hout (q : ℕ) (hq : q ∈ m.primeFactors) (hnot : q ∉ l.toFinset) : D ≤ q := by
    by_contra! h
    have hp := Nat.prime_of_mem_primeFactors hq
    have odd := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    have := hp.two_le
    have hne : q ≠ x := by rintro rfl; exact hx (Nat.dvd_of_mem_primeFactors hq)
    apply hnot
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨(q-3)/2, List.mem_range.mpr (by unfold D at h;omega),by omega⟩,?_⟩
    simp [trial_prime ds q hp,hne]
  by_contra! h
  have size : m.primeFactors.card ≤ l.toFinset.card + 0 := by
    rw [List.toFinset_card_of_nodup hl']
    exact (show m.primeFactors.card ≤ 1383 by omega).trans hc.1
  have cert : L*(∏ q ∈ l.toFinset, q)*D^0 < R*(∏ q ∈ l.toFinset, (q-1))*(D-1)^0 := by
    rw [List.prod_toFinset _ hl', List.prod_toFinset _ hl', List.map_id', pow_zero, pow_zero,
      mul_one, mul_one]
    exact hc.2
  apply (ratio116 hr D (by unfold D;omega) l.toFinset ho.pos hs hout size cert).not_ge
  have hm := ho.pos
  have hprod : R*m*(∏ p ∈ m.primeFactors, (p-1)) ≤ L*(m*∏ p ∈ m.primeFactors, p) := by
    refine (Nat.mul_le_mul_right _ he).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left L (euler91 hm)
  rw [mul_comm R,mul_assoc,mul_left_comm L] at hprod
  have hh := Nat.le_of_mul_le_mul_left hprod hm
  rw [Nat.totient_eq_div_primeFactors_mul,mul_left_comm R]
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private lemma rank116 {m q a : ℕ} (ho : Odd m) (hp : q.Prime) (hq : 3 < q)
    (he : (2^(a+1)-1)*sigma 1 m=2*q*2^a*m)
    (hs : 0 < a → ¬ q ∣ m ∧ 2^(a+1)-1 ∣ q+1) : 1384 ≤ m.primeFactors.card := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  by_cases ht : 10*m ≤ sigma 1 m
  · exact sieve116 ho (odd_not_two_dvd ho) (L:=1) (by decide : 0 < 10)
      (by rwa [one_mul]) 5744
      [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107] (by decide +kernel)
  have ha : 0 < a := by
    by_contra! h
    have : a=0 := by omega
    subst a
    norm_num at he
    exact ht (he ▸ Nat.mul_le_mul_right m (show 10 ≤ 2*q by omega))
  obtain ⟨hn,hd⟩ := hs ha
  have hA : 2 ≤ 2^a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
  rw [pow_succ'] at hd he
  have hlow : q*m ≤ sigma 1 m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*2^a)
    rw [show 2*2^a*(q*m)=2*q*2^a*m by ring,← he]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hlt : q < 10 := by
    by_contra! h
    exact ht ((Nat.mul_le_mul_right m h).trans hlow)
  have hbound := Nat.le_of_dvd (by omega : 0 < q+1) hd
  have h5 : q=5 ∧ 2^a=2 := by
    generalize 2^a = A at hd hA hbound ⊢
    have : A ≤ 5 := by omega
    have h9 : q ≠ 9 := by rintro rfl;exact (by decide : ¬ Nat.Prime 9) hp
    interval_cases A <;> norm_num at hd <;> omega
  obtain ⟨rfl,hA'⟩ := h5
  rw [hA'] at he
  exact sieve116 ho hn (L:=3) (by decide : 0 < 20)
    he.ge 5744 [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107]
    (by decide +kernel)
/-- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
private lemma product_threshold {ι : Type} (w : ι → ℕ) (A : ℕ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 < w i) (B : ℕ) (hb : 0 < B) :
    ∃ U, A*B ≤ U ∧ U ≤ (A*B)^(2^s.card) ∧
      A*B*∏ i ∈ s, (if w i ≤ U then w i else 1) ≤ U := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, w i ≤ A*B
    · obtain ⟨i,hi,hi'⟩ := h
      have hwi := hw i hi
      obtain ⟨U,hU,hmax,hprod⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hw j (mem_of_mem_erase hj)) _ (Nat.mul_pos hb hwi)
      have hstep : A*B ≤ A*(B*w i) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hwi)
      refine ⟨U,hstep.trans hU,hmax.trans ?_,?_⟩
      · have hcard : s.card = (s.erase i).card + 1 := by
          rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega
        rw [hcard,pow_succ',pow_mul]
        exact Nat.pow_le_pow_left (by rw [← mul_assoc,sq];exact Nat.mul_le_mul_left _ hi') _
      · rw [← mul_prod_erase _ _ hi,if_pos (hi'.trans (hstep.trans hU)),← mul_assoc,mul_assoc A B]
        exact hprod
    · push Not at h
      refine ⟨A*B,le_rfl,Nat.le_self_pow (by positivity) _,?_⟩
      rw [prod_eq_one (fun i hi => if_neg (h i hi).not_ge),mul_one]
private lemma mc_block_ratio {p i : ℕ} (hp : Nat.Prime p) :
    0 < sigma 1 (p^i) ∧ p^i ≤ sigma 1 (p^i) ∧
    ((p^i : ℕ) : ℚ) / sigma 1 (p^i) - ((p-1 : ℕ) : ℚ) / p =
      1 / ((p : ℚ) * sigma 1 (p^i)) := by
  have hp0 := hp.pos
  have ha : p^i ≤ sigma 1 (p^i) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    exact Nat.le_add_left _ _
  have hs : 0 < sigma 1 (p^i) := lt_of_lt_of_le (pow_pos hp0 i) ha
  have hg : sigma 1 (p^i) * (p-1) + 1 = p^i * p := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp0)] using geom_sum_mul_add (p-1) (i+1)
  have he : (sigma 1 (p^i) : ℚ) * ((p-1 : ℕ) : ℚ) + 1 = ((p^i : ℕ) : ℚ) * p := by
    exact_mod_cast hg
  refine ⟨hs, ha, ?_⟩
  field_simp
  linarith only [he]

private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)

/-- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
private lemma merge_order {x y a b X Y A B : ℕ}
    (ha : 0 < a) (hA : 0 < A) (hy : 0 < y) (hY : 0 < Y)
    (hl : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b))
    (hr : Odd X → A*Y ≤ X*B ∧ (A*Y=X*B → Y=B))
    (ho : Odd (x*X)) : (a*A)*(y*Y) ≤ (x*X)*(b*B) ∧
        ((a*A)*(y*Y)=(x*X)*(b*B) → y*Y=b*B) := by
  obtain ⟨h₁,e₁⟩ := hl (ho.of_dvd_nat (dvd_mul_right _ _))
  obtain ⟨h₂,e₂⟩ := hr (ho.of_dvd_nat (dvd_mul_left _ _))
  rw [mul_mul_mul_comm a A y Y,mul_mul_mul_comm x X b B]
  refine ⟨Nat.mul_le_mul h₁ h₂,fun he => ?_⟩
  have el : a*y=x*b := h₁.eq_or_lt.resolve_right fun h =>
    (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hA hY)).not_ge
      (le_trans (Nat.mul_le_mul_left _ h₂) he.ge)
  have er : A*Y=X*B := by
    rw [← el] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hy) he
  rw [e₁ el,e₂ er]

private lemma super_local {p e U : ℕ} (hp : p.Prime) (ho : Odd p) (he : e ≠ 0) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ y ∣ p^e*sigma 1 (p^e) ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) ∧
      (Odd x → p^e*y ≤ x*sigma 1 (p^e) ∧ (p^e*y=x*sigma 1 (p^e) → y=sigma 1 (p^e))) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,heq⟩ := mc_block_ratio (i := e) hp
  by_cases h : sigma 1 (p^e) ≤ U
  · have h₁ : p ≤ U := (Nat.le_self_pow he p).trans (ha.trans h)
    refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,?_,?_,fun _ => ⟨le_rfl,fun _ => rfl⟩⟩
    · simp only [if_pos h₁,if_pos h];exact Nat.le_mul_of_pos_left _ hp0
    · rw [sub_self,abs_zero];positivity
  by_cases h₁ : p ≤ U
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,dvd_mul_of_dvd_left (dvd_pow_self _ he) _,by simp [h,h₁],?_,?_⟩
    · rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hp0)
    · intro heven
      rw [Nat.odd_iff] at ho heven
      omega
  refine ⟨1,1,Nat.one_pos,le_rfl,one_dvd _,by simp [h,h₁],?_,?_⟩
  · have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [heq,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h₁))
  · intro _
    rw [mul_one,one_mul]
    refine ⟨ha,fun heq => False.elim ?_⟩
    rw [sigma_one_apply_prime_pow hp,sum_range_succ] at heq
    have h1 : 1 ≤ ∑ i ∈ range e, p^i := by
      simpa using single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.pos_of_ne_zero he))
    omega
private lemma super_product {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ m*sigma 1 m ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U ∧
      (Odd X → m*Y ≤ X*sigma 1 m ∧ (m*Y=X*sigma 1 m → Y=sigma 1 m)) := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ a*b ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U ∧
        (Odd X → a*Y ≤ X*b ∧ (a*Y=X*b → Y=b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      obtain ⟨x,y,hy,hxy,hdy,hwy,herr,hord⟩ := super_local hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) he hu
      obtain ⟨X,Y,hY,hXY,hdY,hwY,hErr,hOrd⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,?_,?_,?_,?_⟩
      · rw [prod_insert hps,prod_insert hps,mul_mul_mul_comm (p^_)]
        exact mul_dvd_mul hdy hdY
      · rw [prod_insert hps]; exact Nat.mul_le_mul hwy hwY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) herr hErr
      · rw [prod_insert hps,prod_insert hps]
        exact merge_order (pow_pos hp'.pos _) (prod_pos fun q hq => pow_pos
          (Nat.prime_of_mem_primeFactors (hsub (mem_insert_of_mem hq))).pos _) hy hY hord hOrd
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  exact h
-- Adapted from the integral forcing argument of @para1lel (#276023).
private lemma fixed_force92 {a b x y k U D M : ℕ} (hM : 0 < M) (ho : Odd a) (he : M*b=D*a)
    (hD : 0<D) (hy : 0 < y) (hd : y ∣ a*b) (hden : (D*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0 < b := Nat.pos_of_ne_zero fun h =>
    (Nat.mul_pos hD ho.pos).ne (by rw [← he,h,mul_zero])
  have hex : (a:ℚ)/b = (M:ℚ)/D := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast (show a*D=M*b by rw [he,mul_comm])
  rw [hex] at hgap
  have hs : |(D:ℚ)*x-M*y| < 1 := by
    rw [show (D:ℚ)*x-M*y=((x:ℚ)/y-M/D)*(D*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<D*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(D*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : D*x < M*y+1 := by exact_mod_cast (show (D:ℚ)*x<M*y+1 by linarith)
  have h₂ : M*y < D*x+1 := by exact_mod_cast (show (M:ℚ)*y<D*x+1 by linarith)
  have hxy : M*y=D*x := by omega
  have hx : Odd x := by
    have hd' := Nat.mul_dvd_mul_left M hd
    rw [hxy,mul_left_comm M a,he,mul_left_comm a D] at hd'
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left hD).mp hd')
  have hab : a*y=x*b := by
    apply Nat.eq_of_mul_eq_mul_left hM
    rw [mul_left_comm M a,hxy,mul_left_comm M x,he,mul_left_comm a D,mul_left_comm x D,mul_comm a x]
  have hyb := (hord hx).2 hab
  exact hyb ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < D*k+1)).trans hden

private lemma fixed92 {m A K M : ℕ} (ho : Odd m) (ha : 0<A) (hk : 0<K) (hm : Odd M)
    (he : M*sigma 1 m=K*A*m) :
    sigma 1 m ≤ (K*A*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (K*A*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product ho.pos ho
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine fixed_force92 hm.pos ho he (Nat.mul_pos hk ha) hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))
private lemma setup92 {n K : ℕ} (hn : 0<n) (hev : Even n) (he : sigma 1 n=K*n) :
    ∃ a m : ℕ, n=2^a*m ∧ 1 ≤ a ∧ Odd m ∧ (2^(a+1)-1)*sigma 1 m=K*2^a*m := by
  let a := n.factorization 2
  obtain ⟨m,hm⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl a)
  have ha : 1 ≤ a := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp
    (by rw [pow_one];exact even_iff_two_dvd.mp hev)
  have ho : Nat.Coprime 2 m := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have hd : 2^(a+1) ∣ n := by
      rw [pow_succ];exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hm.symm)
    exact Nat.not_succ_le_self _ ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp hd)
  have hg : sigma 1 (2^a) + 1 = 2^(a+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa only [one_add_one_eq_two, mul_one] using geom_sum_mul_add (1 : ℕ) (a+1)
  refine ⟨a,m,hm,ha,Nat.coprime_two_left.mp ho,?_⟩
  rw [hm,isMultiplicative_sigma.map_mul_of_coprime (ho.pow_left _),← mul_assoc K] at he
  rw [← hg,Nat.add_sub_cancel];exact he

private lemma supplier116 {m q a : ℕ} (ho : Odd m) (hp : q.Prime) (hq : 3 < q)
    (hn : ¬ q ∣ m) (hd : 2^(a+1)-1 ∣ q+1)
    (he : (2^(a+1)-1)*sigma 1 m=2*q*2^a*m) :
    (m.primeFactors.filter fun p => q ∣ sigma 1 (p^m.factorization p)).card = 1 ∧
      (2^(a+1)-1) ∣ m := by
  let M := 2^(a+1)-1
  have hMq : M.Coprime q := Nat.Coprime.of_dvd_left hd
    (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left q))
  have hM2 : M.Coprime (2^(a+1)) := by
    have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right M)
    rwa [show M + 1 = 2^(a+1) from Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))] at h
  have h : M * sigma 1 m = q * (2^(a+1) * m) := he.trans (by rw [pow_succ]; ac_rfl)
  have hMm : M ∣ m := by
    apply hM2.dvd_of_dvd_mul_left
    apply hMq.dvd_of_dvd_mul_left
    rw [← h]
    exact Nat.dvd_mul_right _ _
  refine ⟨?_, hMm⟩
  let f (p : ℕ) := sigma 1 (p ^ m.factorization p)
  have hm : m ≠ 0 := by obtain ⟨k, hk⟩ := ho; omega
  have hfac : sigma 1 m = ∏ p ∈ m.primeFactors, f p := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm
  have hs : q ∣ sigma 1 m := hMq.symm.dvd_of_dvd_mul_left (by rw [h]; exact Nat.dvd_mul_right _ _)
  rw [hfac] at hs
  obtain ⟨p, hpm, hqp⟩ := (hp.prime.dvd_finsetProd_iff f).mp hs
  refine Finset.card_eq_one.mpr ⟨p, ?_⟩
  ext r
  rw [mem_filter, mem_singleton]
  refine ⟨fun ⟨hrm, hqr⟩ => ?_, by rintro rfl; exact ⟨hpm, hqp⟩⟩
  by_contra hne
  have hqq : q * q ∣ sigma 1 m := by
    rw [hfac, ← mul_prod_erase _ _ hpm]
    exact Nat.mul_dvd_mul hqp (hqr.trans (dvd_prod_of_mem f (mem_erase.mpr ⟨hne, hrm⟩)))
  have hq2 : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  apply hp.not_dvd_mul (fun hd' => hq2 (hp.dvd_of_dvd_pow hd')) hn
  apply Nat.dvd_of_mul_dvd_mul_left hp.pos
  rw [← h]
  exact Nat.dvd_mul_left_of_dvd hqq _
-- Direct argument from the index equation. Extract the primes appearing exactly once.
private lemma simple116_split {m : ℕ} (hm : m ≠ 0) :
    ∃ h s : ℕ, m = h * s ∧ h.Coprime s ∧ Squarefree s ∧
      ∀ p ∈ h.primeFactors, 2 ≤ h.factorization p := by
  let T := m.primeFactors.filter fun p => m.factorization p = 1
  let s := ∏ p ∈ T, p
  have hT : s.primeFactors = T :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hd : s ∣ m := (prod_dvd_prod_of_subset T m.primeFactors id
    (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  obtain ⟨h, he⟩ := hd
  rw [mul_comm] at he
  have h0 : h ≠ 0 := by intro hz; simp [hz, hm] at he
  have s0 : s ≠ 0 := by intro hz; simp [hz, hm] at he
  have hfac (p : ℕ) : m.factorization p = h.factorization p + s.factorization p := by
    rw [he, Nat.factorization_mul h0 s0]; rfl
  have hsimple (p : ℕ) (hp : p.Prime) (hs : p ∣ s) : m.factorization p = 1 := by
    have hmem := (Nat.mem_primeFactors_of_ne_zero s0).mpr ⟨hp, hs⟩
    rw [hT] at hmem
    exact (mem_filter.mp hmem).2
  have hdis (p : ℕ) (hp : p.Prime) (hh : p ∣ h) : ¬p ∣ s := by
    intro hs
    have h1 := hsimple p hp hs
    have h2 := (hp.dvd_iff_one_le_factorization h0).mp hh
    have h3 := (hp.dvd_iff_one_le_factorization s0).mp hs
    have := hfac p
    omega
  refine ⟨h, s, he, Nat.coprime_of_dvd hdis, ?_, ?_⟩
  · apply (Nat.squarefree_iff_factorization_le_one s0).mpr
    intro p
    by_cases hp : p ∈ s.primeFactors
    · obtain ⟨hp, hs⟩ := (Nat.mem_primeFactors_of_ne_zero s0).mp hp
      have := hsimple p hp hs
      have := hfac p
      omega
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
      simp [not_ne_iff.mp hp]
  · intro p hp
    obtain ⟨hp, hh⟩ := (Nat.mem_primeFactors_of_ne_zero h0).mp hp
    have hn := hdis p hp hh
    have h1 : m.factorization p ≠ 1 := by
      intro h1
      apply hn
      apply Nat.dvd_of_mem_primeFactors
      rw [hT]
      exact mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero hm).mpr
        ⟨hp, he.symm ▸ dvd_mul_of_dvd_left hh s⟩, h1⟩
    have h2 := (hp.dvd_iff_one_le_factorization h0).mp hh
    rw [hfac, Nat.factorization_eq_zero_of_not_dvd hn] at h1
    omega

-- Each odd prime contributes a factor of two. The largest prime cannot divide
-- any factor p + 1, so no nontrivial odd squarefree integer divides its divisor sum.
private lemma simple116_odd {s : ℕ} (hs : Squarefree s) (ho : Odd s) :
    2 ^ s.primeFactors.card ∣ sigma 1 s ∧ (s ∣ sigma 1 s → s = 1) := by
  have hsigma : sigma 1 s = ∏ p ∈ s.primeFactors, (p + 1) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hs.ne_zero]
    apply prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
    simp [sum_range_succ, add_comm]
  rw [hsigma]
  constructor
  · rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun _ hp =>
      even_iff_two_dvd.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)).add_one
  · intro hd
    by_contra hne
    have h0 := hs.ne_zero
    have hne' := Nat.nonempty_primeFactors.mpr (show 1 < s by omega)
    let p := s.primeFactors.max' hne'
    have hmem : p ∈ s.primeFactors := max'_mem _ _
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hpd := Nat.dvd_of_mem_primeFactors hmem
    obtain ⟨r, hr, hrd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp (hpd.trans hd)
    have hrp : r ≤ p := le_max' _ _ hr
    have hpr := Nat.le_of_dvd (Nat.succ_pos r) hrd
    have hpo := Nat.odd_iff.mp (ho.of_dvd_nat hpd)
    have hro := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr))
    have heq : r = p := by omega
    rw [heq] at hrd
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hrd)

-- For A = C * sigma 1 x the quotient A / gcd A D is the least y with A ∣ D * y.
-- This makes the iteration monotone on divisors of s. At a fixed point the
-- missing squarefree factor would divide its own divisor sum.
private lemma simple116_iter {s C D n : ℕ} (hs : Squarefree s) (ho : Odd s)
    (hd : 0 < D) (he : C * sigma 1 s = D * s) (hn : s.primeFactors.card ≤ n) :
    (fun x : ℕ => C * sigma 1 x / Nat.gcd (C * sigma 1 x) D)^[n] 1 = s := by
  let f := fun x : ℕ => C * sigma 1 x / Nat.gcd (C * sigma 1 x) D
  have hspec (x y : ℕ) : f x ∣ y ↔ C * sigma 1 x ∣ D * y :=
    (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _)
      (Nat.gcd_pos_of_pos_right _ hd)).trans Nat.dvd_gcd_mul_iff_dvd_mul
  have hmon : ∀ {x y : ℕ}, x ∣ y → y ∣ s → f x ∣ f y := by
    rintro x y ⟨t, rfl⟩ hys
    rw [hspec]
    refine dvd_trans ?_ ((hspec (x * t) _).mp (dvd_refl _))
    rw [isMultiplicative_sigma.map_mul_of_coprime
      (Nat.coprime_of_squarefree_mul (hs.squarefree_of_dvd hys))]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_right _ _)
  have hfix : ∀ {x : ℕ}, x ∣ s → f x ∣ x → x = s := by
    rintro x ⟨t, rfl⟩ hfx
    obtain ⟨hcp, hx, ht⟩ := Nat.squarefree_mul_iff.mp hs
    have hc : C ≠ 0 := by
      rintro rfl
      exact (mul_ne_zero hd.ne' hs.ne_zero) (he.symm.trans (zero_mul _))
    rw [isMultiplicative_sigma.map_mul_of_coprime hcp, ← mul_assoc, ← mul_assoc] at he
    have hdiv : t ∣ sigma 1 t := by
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (Nat.pos_of_ne_zero hc)
        (sigma_pos 1 x hx.ne_zero))
      rw [he]
      exact Nat.mul_dvd_mul_right ((hspec x x).mp hfx) t
    rw [(simple116_odd ht (ho.of_dvd_nat (Nat.dvd_mul_left t x))).2 hdiv, mul_one]
  have heq {x y : ℕ} (hxy : x ∣ y) (hys : y ∣ s)
      (hc : y.primeFactors.card ≤ x.primeFactors.card) : x = y := by
    have hy := hs.squarefree_of_dvd hys
    have hx := hy.squarefree_of_dvd hxy
    have hp := eq_of_subset_of_card_le (Nat.primeFactors_mono hxy hy.ne_zero) hc
    calc
      x = ∏ p ∈ x.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hx).symm
      _ = y := by rw [hp, Nat.prod_primeFactors_of_squarefree hy]
  have hrun : ∀ k x : ℕ, x ∣ s → x ∣ f x → s.primeFactors.card ≤ x.primeFactors.card + k →
      f^[k] x = s := by
    intro k
    induction k with
    | zero =>
      intro x hxs _ hk
      exact heq hxs (dvd_refl s) hk
    | succ k ih =>
      intro x hxs hx hk
      by_cases hfx : f x ∣ x
      · exact (Function.iterate_fixed (Nat.dvd_antisymm hfx hx) _).trans (hfix hxs hfx)
      have hfs : f x ∣ s := (hmon hxs (dvd_refl s)).trans ((hspec s s).mpr (dvd_of_eq he))
      have hlt : x.primeFactors.card < (f x).primeFactors.card := by
        by_contra! hle
        exact hfx (dvd_of_eq (heq hx hfs hle).symm)
      rw [Function.iterate_succ_apply]
      exact ih _ hfs (hmon hx hfs) (by omega)
  exact hrun n 1 (one_dvd _) (one_dvd _) (by simpa using hn)

private lemma simple116 {m q a : ℕ} (ho : Odd m) (hp : q.Prime) (hq : 3 < q)
    (he : (2^(a+1)-1)*sigma 1 m=2*q*2^a*m) :
    ∃ h s : ℕ, m=h*s ∧ h.Coprime s ∧ Squarefree s ∧
      (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) ∧
      m.primeFactors.card ≤ h.primeFactors.card + (a+1) ∧
      (let f := fun x : ℕ => ((2^(a+1)-1)*sigma 1 h*sigma 1 x) /
        Nat.gcd ((2^(a+1)-1)*sigma 1 h*sigma 1 x) (2*q*2^a*h); f^[a+1] 1 = s) := by
  have hm : m ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  obtain ⟨h, s, hms, hc, hs, hh⟩ := simple116_split hm
  have h0 : h ≠ 0 := by intro hz; simp [hz, hm] at hms
  have hos := ho.of_dvd_nat (show s ∣ m by rw [hms]; exact Nat.dvd_mul_left _ _)
  have he' : (2^(a+1)-1)*sigma 1 h*sigma 1 s = 2*q*2^a*h*s := by
    rw [hms, isMultiplicative_sigma.map_mul_of_coprime hc, ← mul_assoc, ← mul_assoc] at he
    exact he
  have hb : s.primeFactors.card ≤ a+1 := by
    have hd := dvd_mul_of_dvd_right (simple116_odd hs hos).1 ((2^(a+1)-1)*sigma 1 h)
    rw [he', mul_assoc _ h s, ← hms, show 2*q*2^a*m = 2^(a+1)*(q*m) by
      rw [pow_succ]; ac_rfl] at hd
    have hqo := hp.odd_of_ne_two (by omega)
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((Nat.coprime_two_left.mpr (hqo.mul ho)).pow_left _).dvd_of_dvd_mul_right hd)
  refine ⟨h, s, hms, hc, hs, hh, ?_, simple116_iter hs hos (by positivity) he' hb⟩
  rw [hms, Nat.primeFactors_mul h0 hs.ne_zero]
  exact (card_union_le _ _).trans (Nat.add_le_add_left hb _)
private lemma bound116 {m q a : ℕ} (ho : Odd m) (hp : q.Prime) (hq : 3 < q)
    (he : (2^(a+1)-1)*sigma 1 m=2*q*2^a*m)
    (hs : 0 < a → ¬ q ∣ m ∧ 2^(a+1)-1 ∣ q+1) :
    ∃ h s : ℕ, m=h*s ∧ h.Coprime s ∧ Squarefree s ∧
      (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) ∧
      (let k := h.primeFactors.card+(a+1)
       let f := fun x : ℕ => ((2^(a+1)-1)*sigma 1 h*sigma 1 x) /
         Nat.gcd ((2^(a+1)-1)*sigma 1 h*sigma 1 x) (2*q*2^a*h)
       1384 ≤ k ∧ 2*q ≤ k+2 ∧ a ≤ q ∧ q ≤ h.primeFactors.card+3 ∧
       h ≤ (2*q*2^a*k+1)^(2^(k*2)) ∧ f^[a+1] 1 = s) := by
  have hd : 2^(a+1)-1 ∣ q+1 := by
    by_cases ha : 0 < a
    · exact (hs ha).2
    · simp [show a=0 by omega]
  have hpow : 0 < 2^a := by positivity
  have hm : 2^(a+1)-1 < 2*2^a := by rw [pow_succ']; omega
  have hodd : Odd (2^(a+1)-1) := by rw [pow_succ', Nat.odd_iff]; omega
  have ha : a ≤ q := by
    have := Nat.le_of_dvd (by omega : 0 < q+1) hd
    rw [pow_succ'] at this
    have := Nat.lt_two_pow_self (n:=a)
    omega
  have hk := multiplier92 ho (by positivity) hm he
  have hr := rank116 ho hp hq he hs
  have hh := fixed92 ho (by positivity) (by positivity) hodd he
  obtain ⟨h,s,hms,hc,hf,hp',hcard,hit⟩ := simple116 ho hp hq he
  refine ⟨h,s,hms,hc,hf,hp',hr.trans hcard,by omega,ha,by omega,?_,hit⟩
  have hl : h ≤ m := Nat.le_of_dvd ho.pos (by rw [hms];exact dvd_mul_right _ _)
  have hl' : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ho.pos.ne')
  refine hl.trans (hl'.trans (hh.trans ?_))
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcard) 1) _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hcard)))

/-- Even inputs. At fixed number r of repeated odd prime factors only finitely
many q, a and h occur. The squarefree part s is computed from these data. -/
def H1 : Prop := ∀ r q a : ℕ, q.Prime → 3 < q → q ≤ r+3 → 0 < a → a ≤ q →
    2^(a+1)-1 ∣ q+1 → 1384 ≤ r+(a+1) → 2*q ≤ r+(a+1)+2 →
    ∀ h : ℕ, Odd h → h.primeFactors.card=r → (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) →
    h ≤ (2*q*2^a*(r+(a+1))+1)^(2^((r+(a+1))*2)) →
    let f := fun x : ℕ => ((2^(a+1)-1)*sigma 1 h*sigma 1 x) /
      Nat.gcd ((2^(a+1)-1)*sigma 1 h*sigma 1 x) (2*q*2^a*h)
    let s := f^[a+1] 1
    let m := h*s
    Squarefree s → h.Coprime s → Odd m → ¬ q ∣ m → 2^(a+1)-1 ∣ m →
    (m.primeFactors.filter fun p => q ∣ sigma 1 (p^m.factorization p)).card = 1 →
      (2^(a+1)-1)*sigma 1 m ≠ 2*q*2^a*m

/-- Odd inputs. A single quotient computes the simple part. Check the digit
only for Euler shapes, with one exponent congruent to one modulo four. -/
def H2 : Prop := ∀ r q : ℕ, 1383 ≤ r → q.Prime → 3 < q → 2*q ≤ r+3 →
    ∀ h : ℕ, Odd h → h.primeFactors.card=r → (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) →
    h ≤ (2*q*(r+1)+1)^(2^((r+1)*2)) →
    let s := sigma 1 h / Nat.gcd (sigma 1 h) (2*q*h)
    let m := h*s
    Squarefree s → h.Coprime s → Odd m →
    (∃ p ∈ m.primeFactors, p%4=1 ∧ m.factorization p%4=1 ∧
      ∀ t ∈ m.primeFactors, t ≠ p → Even (m.factorization t)) →
    sigma 1 m = 2*q*m →
    (m.factorization q < (m/(∏ j ∈ range (Nat.count Nat.Prime q),Nat.nth Nat.Prime j))%q ↔ ¬ q ∣ m)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a351458_R1_H2_R1.H2 := by
  intro evenTest oddTest n q hn hp hq he
  have eq : sigma 1 n = 2*q*n := by rw [sigma_one_apply];exact he
  constructor
  · intro heven
    apply or_iff_not_imp_left.mpr
    intro hno hd
    obtain ⟨a,m,rfl,ha,ho,he'⟩ := setup92 hn (Nat.even_iff.mpr heven) eq
    have hv : (2^a*m).factorization 2 = a := by
      rw [Nat.factorization_mul (by positivity) ho.pos.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (odd_not_two_dvd ho),add_zero,
        Nat.factorization_pow,Finsupp.smul_apply,Nat.Prime.factorization_self Nat.prime_two]
      simp
    have hnq : ¬ q ∣ m := fun d => hno (dvd_mul_of_dvd_right d _)
    have hg : (∑ j ∈ range (a+1),2^j) + 1 = 2^(a+1) := by
      simpa only [one_add_one_eq_two,mul_one] using geom_sum_mul_add (1 : ℕ) (a+1)
    rw [hv,show (∑ j ∈ range (a+1),2^j) = 2^(a+1)-1 by omega] at hd
    obtain ⟨hsup,hm⟩ := supplier116 ho hp hq hnq hd he'
    obtain ⟨h,s,rfl,hc,hf,hp',hr,hk,ha',hq',hb,hit⟩ := bound116 ho hp hq he' (fun _ => ⟨hnq,hd⟩)
    have ht := evenTest _ q a hp hq hq' ha ha' hd hr hk h
      (ho.of_dvd_nat (dvd_mul_right _ _)) rfl hp' hb
    dsimp only at ht
    rw [hit] at ht
    exact ht hf hc ho hnq hm hsup he'
  · intro hodd
    have ho := Nat.odd_iff.mpr hodd
    have hv := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hu := single_euler_factor hn.ne' (by positivity) ho (by omega) eq
    have he' : (2^(0+1)-1)*sigma 1 n=2*q*2^0*n := by simpa using eq
    obtain ⟨h,s,rfl,hc,hf,hp',hr,hk,_,_,hb,hit⟩ := bound116 ho hp hq he' (by omega)
    have ht := oddTest _ q (by omega) hp hq (by omega) h
      (ho.of_dvd_nat (dvd_mul_right _ _)) rfl hp' (by simpa using hb)
    have hs : sigma 1 h / Nat.gcd (sigma 1 h) (2*q*h) = s := by simpa using hit
    dsimp only at ht
    rw [hs] at ht
    exact ht hf hc ho hu eq

end OMA.R_oeis_a351458_R1_H2_R1_H2_R1
