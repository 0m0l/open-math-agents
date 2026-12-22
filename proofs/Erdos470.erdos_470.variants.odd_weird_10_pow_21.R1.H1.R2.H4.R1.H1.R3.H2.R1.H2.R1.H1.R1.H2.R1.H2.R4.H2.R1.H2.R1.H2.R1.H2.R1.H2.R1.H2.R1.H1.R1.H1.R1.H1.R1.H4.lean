import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4: hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Credit: @para1lel

/-!
After 3, 5 and 11, Euler bounds force one prime s at most 83 and a
further prime at most 300. For each possible s, divisors of N = 825·s
through 55 give a subset-sum interval beginning at 23. Among five primes
at least 23, four must be at least 29. Their weights bound the ratio of
successive cofactor divisors by 300. A scaled seed supplies the smaller
divisors needed to extend the interval, using the larger of 55·300 and
⌊N/3⌋ + 1 as the upper scale factor.

The exceptional excesses 2, 10 and 22 all divide 110. Each prime-power
prefix has to be deficient, and the gcd of its doubled value and divisor
sum must divide 110. When the size bound forces the last two exponents
to be one, both primes are 1 modulo 6. Otherwise a congruence for the
last prime handles its possible exponents. The five kernel computations
cover all valuations at 5 above one.
-/

namespace OddWeirdEleven
open ArithmeticFunction Finset

private lemma sigma_bound {q : ℕ} (hp : q.Prime) (e : ℕ) :
    sigma 1 (q ^ e) * (q - 1) + 1 = q ^ e * q := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [Nat.sub_add_cancel hp.pos]
  | succ e ih =>
    rw [sum_range_succ, add_mul, add_assoc, add_comm (_ * (q - 1)) 1, ← add_assoc,
      ih, ← pow_succ, ← mul_one (q ^ (e + 1)), mul_assoc, one_mul, ← mul_add,
      show 1 + (q - 1) = q by have := hp.pos; omega, mul_one]

private lemma sigma_prime {q : ℕ} (hq : q.Prime) : sigma 1 (q ^ 1) = q + 1 := by
  rw [sigma_one_apply_prime_pow hq]
  simp [sum_range_succ, add_comm]

private lemma sigma_next {q : ℕ} (hq : q.Prime) (e : ℕ) :
    sigma 1 (q ^ (e + 1)) = sigma 1 (q ^ e) * q + 1 := by
  rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
    sum_range_succ', sum_mul, pow_zero]
  simp only [pow_succ]

private lemma sigma_tail {q : ℕ} (hq : q.Prime) (e : ℕ) :
    sigma 1 (q ^ (e + 1)) = sigma 1 (q ^ e) + q ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq, sum_range_succ]

private def gaps : List ℕ := [2,10,22]

private def terminal (d a x : ℕ) : Bool :=
  let q := a / d + 1
  (a - x) % d != 0 && (a * (q + 1) - x) % (q * q) != 0

private def skip : ℕ → ℕ → ℕ
  | 0, p => p
  | j + 1, p => if Nat.gcd p 510510 = 1 then p else skip j (p + 1)

private def powers (next : ℕ → ℕ → Bool) (p tail a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, w, _ => decide (2 * 10 ^ 21 ≤ w * tail)
  | k + 1, w, b =>
    if 2 * 10 ^ 21 ≤ w * tail then true else
    let g := Nat.gcd w b
    (110 % g != 0 || next w b) && powers next p tail a k (w * p) (b * p + a)

private def rule (p k w a : ℕ) : Bool :=
  decide (2 * 10 ^ 21 ≤ w * p ^ k ∨ a * p ^ k ≤ w * (p - 1) ^ k)

/-- In the final pair of exponent one, neither prime can be 2 modulo 3:
its successor would force 3 to divide the excess. Test only 1 modulo 6. -/
private def pairs (w a : ℕ) : ℕ → ℕ → Bool
  | 0, p => rule p 2 w a
  | j + 1, p =>
    if rule p 2 w a then true else
    let b := a * (p+1)
    let d := w * p - b
    ((b-2) % d != 0 && (b-10) % d != 0 && (b-22) % d != 0) && pairs w a j (p+6)

/-- Distribute the work by the product of the first five prime powers after 5.
Only the balance between the cases depends on the choice of divisor. -/
private def block (w : ℕ) : ℕ := w / (1650 * 23) % 5

private def scan (i : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, k, w, a => rule p k w a
  | j + 1, p, k, w, a =>
    if k = 3 ∧ block w ≠ i then true else
    if k = 1 then decide (22 < a) && (decide (w ≤ a) ||
      gaps.all (terminal (w - a) a))
    else if rule p k w a then true else
    if w ≤ a ∧ 22 < a then true else
    if p ≤ a / (w - a) ∧ 22 < a then scan i j (skip 24 (a / (w - a) + 1)) k w a else
    if k = 2 ∧ 2 * 10 ^ 21 ≤ w * p ^ 3 ∧ 3 ∣ w then
      pairs w a 230 (6 * ((p + 4) / 6) + 1) else
    let q := skip 24 (p + 1)
    powers (scan i j q (k - 1)) p (p ^ (k - 1)) a 10 (w * p) (a * (p + 1)) &&
      scan i j q k w a

private def eleven (i w a : ℕ) : Bool :=
  powers (scan i 240 23 7) 11 (23 ^ 7) a 12 (w * 11) (a * 12)

private def run (i : ℕ) : Bool :=
  powers (eleven i) 5 (11 ^ 8) 4 18 150 124

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private lemma checked0 : run 0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private lemma checked1 : run 1 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private lemma checked2 : run 2 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private lemma checked3 : run 3 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private lemma checked4 : run 4 = true := by decide +kernel

private lemma checked : ∀ i < 5, run i = true := by
  intro i hi
  interval_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4

/-- For the final prime q, write w and a for twice the preceding product
and its divisor sum. When the exponent is one, w-a divides a-x. Otherwise
q is forced to be floor(a/(w-a))+1, and q² divides a(q+1)-x. -/
private lemma terminal_sound {q w a x e : ℕ} (hq : q.Prime) (he : 0 < e)
    (hx : x < a) (heq : a * sigma 1 (q^e) = w * q^e + x)
    (hc : w ≤ a ∨ terminal (w - a) a x = true) : False := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hs : 1 ≤ sigma 1 (q^e) := by
    cases e with
    | zero => simp
    | succ e => rw [sigma_next hq]; omega
  change a * sigma 1 (q^(e+1)) = w * q^(e+1) + x at heq
  rw [sigma_tail hq e, mul_add] at heq
  have hwa : a < w := by
    by_contra! h
    have := Nat.mul_le_mul_right (q^(e+1)) h
    have := Nat.le_mul_of_pos_right a hs
    omega
  have hc := hc.resolve_left hwa.not_ge
  let d := w - a
  have hmain : d * q^(e+1) + x = a * sigma 1 (q^e) := by
    dsimp [d]
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right (q^(e+1)) hwa.le
    omega
  have hcheck : (a - x) % d ≠ 0 ∧
      (a * (a / d + 1 + 1) - x) % ((a / d + 1) * (a / d + 1)) ≠ 0 := by
    simpa only [terminal, Bool.and_eq_true, bne_iff_ne] using hc
  cases e with
  | zero =>
    simp at hmain
    exact hcheck.1 (Nat.mod_eq_zero_of_dvd ⟨q, by omega⟩)
  | succ e =>
    have hlo : (q - 1) * d ≤ a := by
      have eq := congrArg (· * (q - 1)) hmain
      rw [add_mul, mul_assoc a, mul_comm (d * _) _, ← mul_assoc, mul_assoc (q - 1)] at eq
      have su := congrArg (a * ·) (sigma_bound hq (e+1))
      rw [mul_add, mul_one, ← pow_succ] at su
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hq.pos (e+1+1))
      rw [mul_assoc]
      omega
    have hhi : a < q * d := by
      rw [sigma_tail hq e, mul_add, pow_succ q (e+1), mul_comm _ q, ← mul_assoc, mul_comm d] at hmain
      have hpos : 1 ≤ sigma 1 (q^e) := by
        cases e with
        | zero => simp
        | succ e => rw [sigma_next hq]; omega
      have h := Nat.le_mul_of_pos_right a hpos
      apply Nat.lt_of_mul_lt_mul_right (a := q^(e+1))
      omega
    have hd : a / d = q - 1 := Nat.div_eq_of_lt_le hlo (by rw [Nat.sub_add_cancel hq.pos]; exact hhi)
    rw [hd, Nat.sub_add_cancel hq.pos] at hcheck
    apply hcheck.2
    apply Nat.mod_eq_zero_of_dvd
    have hq2 : q * q ∣ w * q^(e+1+1) := by
      rw [← pow_two]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    have h' : q * q ∣ a * sigma 1 (q^(e+1+1)) - x := by
      rw [sigma_tail hq (e+1), mul_add, heq, Nat.add_sub_cancel]
      exact hq2
    rw [sigma_next hq (e+1), sigma_next hq e,
      show (sigma 1 (q^e) * q + 1) * q + 1 = sigma 1 (q^e) * (q * q) + (q + 1) by ring,
      mul_add, Nat.add_sub_assoc (by exact hx.le.trans (Nat.le_mul_of_pos_right a (by omega)))] at h'
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) a)).mpr h'

private lemma powers_sound {next : ℕ → ℕ → Bool} {p w a t x e : ℕ} (hp : p.Prime)
    (hb : w * p^e * t < 2 * 10^21)
    (hx : x ∈ gaps) (hg : Nat.gcd (w * p^e) (a * sigma 1 (p^e)) ∣ x) (k j : ℕ) (hj : j ≤ e)
    (hc : powers next p t a k (w * p^j) (a * sigma 1 (p^j)) = true) :
    next (w * p^e) (a * sigma 1 (p^e)) = true := by
  induction k generalizing j with
  | zero =>
    have := Nat.mul_le_mul_right t (Nat.mul_le_mul_left w (Nat.pow_le_pow_right hp.pos hj))
    rw [powers, decide_eq_true_eq] at hc
    omega
  | succ k ih =>
    have hs := Nat.mul_le_mul_right t (Nat.mul_le_mul_left w (Nat.pow_le_pow_right hp.pos hj))
    rw [powers, if_neg (hs.trans_lt hb).not_ge, Bool.and_eq_true] at hc
    rcases hj.eq_or_lt with h | h
    · subst j
      simp only [Bool.or_eq_true, bne_iff_ne] at hc
      apply hc.1.resolve_left
      intro h
      exact h (Nat.mod_eq_zero_of_dvd (hg.trans ((by decide : ∀ y ∈ gaps, y ∣ 110) x hx)))
    apply ih (j + 1) h
    rw [sigma_next hp, pow_succ, mul_add a, mul_one, ← mul_assoc, ← mul_assoc]
    exact hc.2

private lemma skip_bounds {p q : ℕ} (hp : 19 ≤ p) (hq : Nat.Prime q) (hle : p ≤ q)
    (j : ℕ) : p ≤ skip j p ∧ skip j p ≤ q := by
  induction j generalizing p with
  | zero => exact ⟨le_rfl, hle⟩
  | succ j ih =>
    rw [skip]
    split
    · exact ⟨le_rfl, hle⟩
    rename_i h
    have hpq : p ≠ q := by
      rintro rfl
      apply h
      apply (hq.coprime_iff_not_dvd.mpr ?_).gcd_eq_one
      rw [show 510510 = 2 * 3 * 5 * 7 * 11 * 13 * 17 by decide]
      simp only [hq.dvd_mul]
      have hn : ∀ i : ℕ, 0 < i → i < 19 → ¬ p ∣ i := by
        intro i hi hi' hd
        exact (Nat.le_of_dvd hi hd).not_gt (by omega)
      simp [hn 2, hn 3, hn 5, hn 7, hn 11, hn 13, hn 17]
    obtain ⟨h1,h2⟩ := ih (p := p + 1) (by omega) (by omega)
    exact ⟨by omega,h2⟩

variable {n p k w a x : ℕ} {T : Finset ℕ}

private structure State (n : ℕ) (T : Finset ℕ) (w a x : ℕ) : Prop where
  prime : ∀ q ∈ T, Nat.Prime q
  pos : ∀ q ∈ T, 0 < n.factorization q
  size : w * (∏ q ∈ T, q ^ n.factorization q) < 2 * 10 ^ 21
  exactSum : a * (∏ q ∈ T, sigma 1 (q ^ n.factorization q)) =
    w * (∏ q ∈ T, q ^ n.factorization q) + x

private lemma State.cost (S : State n T w a x) (hl : ∀ q ∈ T, p ≤ q) :
    w * p ^ T.card < 2 * 10 ^ 21 := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) S.size
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq =>
    (hl q hq).trans (Nat.le_self_pow (S.pos q hq).ne' q)

private lemma State.euler (S : State n T w a x) (hx : 0 < x) :
    w * (∏ q ∈ T, (q - 1)) < a * (∏ q ∈ T, q) := by
  have hp : 0 < ∏ q ∈ T, (q - 1) := prod_pos fun q hq =>
    Nat.sub_pos_of_lt (S.prime q hq).one_lt
  have h : (∏ q ∈ T, sigma 1 (q ^ n.factorization q)) * (∏ q ∈ T, (q - 1)) ≤
      (∏ q ∈ T, q ^ n.factorization q) * (∏ q ∈ T, q) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have := sigma_bound (S.prime q hq) (n.factorization q)
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ q ∈ T, q ^ n.factorization q)
  calc
    _ = (w * (∏ q ∈ T, q ^ n.factorization q)) * (∏ q ∈ T, (q - 1)) := by ac_rfl
    _ < (a * (∏ q ∈ T, sigma 1 (q ^ n.factorization q))) * (∏ q ∈ T, (q - 1)) := by
      rw [S.exactSum]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right hx) hp
    _ ≤ a * ((∏ q ∈ T, q ^ n.factorization q) * (∏ q ∈ T, q)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

private lemma envelope (hp : 2 ≤ p) (hl : ∀ q ∈ T, p ≤ q)
    (he : w * (∏ q ∈ T, (q - 1)) < a * (∏ q ∈ T, q)) :
    w * (p - 1) ^ T.card < a * p ^ T.card := by
  have h : (∏ q ∈ T, q) * (p - 1) ^ T.card ≤ (∏ q ∈ T, (q - 1)) * p ^ T.card := by
    rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have := hl q hq
    rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul]; omega
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ q ∈ T, (q - 1))
  calc
    _ = w * (∏ q ∈ T, (q - 1)) * (p - 1) ^ T.card := by ac_rfl
    _ < a * (∏ q ∈ T, q) * (p - 1) ^ T.card :=
      Nat.mul_lt_mul_of_pos_right he (pow_pos (by omega) _)
    _ ≤ a * ((∏ q ∈ T, (q - 1)) * p ^ T.card) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

private lemma State.peel (S : State n T w a x) (h : p ∈ T) :
    State n (T.erase p) (w * p ^ n.factorization p) (a * sigma 1 (p ^ n.factorization p)) x := by
  refine ⟨fun q hq => S.prime q (mem_of_mem_erase hq), fun q hq => S.pos q (mem_of_mem_erase hq), ?_, ?_⟩
  · rw [mul_assoc, mul_prod_erase _ (fun q => q ^ n.factorization q) h]; exact S.size
  rw [mul_assoc a, mul_assoc w, mul_prod_erase _ (fun q => q ^ n.factorization q) h,
    mul_prod_erase _ (fun q => sigma 1 (q ^ n.factorization q)) h]
  exact S.exactSum

private lemma State.common (S : State n T w a x) : Nat.gcd w a ∣ x := by
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left w a)
    (∏ q ∈ T, q ^ n.factorization q))).mpr
  rw [← S.exactSum]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _

private lemma raise_min (hl : ∀ q ∈ T, p ≤ q) (h : p ∉ T) : ∀ q ∈ T, p + 1 ≤ q :=
  fun q hq => Nat.succ_le_of_lt (lt_of_le_of_ne (hl q hq) (fun e => h (e.symm ▸ hq)))

private lemma State.deficient (S : State n T w a x) (ht : 0 < T.card) (ha : x < a) : a < w := by
  by_contra! h
  obtain ⟨p,hp⟩ := card_pos.mp ht
  have hl : (∏ q ∈ T, q ^ n.factorization q) < (∏ q ∈ T, sigma 1 (q ^ n.factorization q)) := by
    have hq : ∀ q ∈ T, q ^ n.factorization q < sigma 1 (q ^ n.factorization q) := by
      intro q hq
      rw [sigma_one_apply_prime_pow (S.prime q hq), sum_range_succ]
      have h1 : 0 < ∑ i ∈ range (n.factorization q), q ^ i := by
        exact sum_pos (fun i _ => pow_pos (S.prime q hq).pos _) (nonempty_range_iff.mpr (S.pos q hq).ne')
      omega
    exact prod_lt_prod (fun q hq' => pow_pos (S.prime q hq').pos _) (fun q hq' => (hq q hq').le)
      ⟨p,hp,hq p hp⟩
  have hh := Nat.mul_le_mul_left a hl
  rw [Nat.mul_succ, S.exactSum] at hh
  have := Nat.mul_le_mul_right (∏ q ∈ T, q ^ n.factorization q) h
  omega

private lemma State.next_prime (S : State n T w a x) (ht : 1 < T.card) (ha : x < a)
    {q : ℕ} (hq : q ∈ T) : a / (w - a) < q := by
  have hwa := S.deficient (by omega) ha
  have hpos := S.pos q hq
  have hp := (S.prime q hq).pos
  have hs := S.peel hq
  have hh : 0 < (T.erase q).card := by rw [card_erase_of_mem hq]; omega
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have h1 : q ^ e ≤ sigma 1 (q ^ e) := by
    rw [sigma_one_apply_prime_pow (S.prime q hq), sum_range_succ]
    exact Nat.le_add_left _ _
  have hs' : a * sigma 1 (q ^ n.factorization q) < w * q ^ n.factorization q := by
    apply hs.deficient hh
    refine ha.trans_le (Nat.le_mul_of_pos_right _ ?_)
    rw [he, sigma_next (S.prime q hq)]
    omega
  rw [he, sigma_tail (S.prime q hq) e, mul_add, pow_succ', ← mul_assoc, ← mul_assoc] at hs'
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < w - a)).mpr
  rw [mul_comm q, Nat.sub_mul]
  have h2 := Nat.mul_le_mul_left a h1
  have h3 : (a * q + a) * q ^ e < w * q * q ^ e := by rw [add_mul]; omega
  have h4 := Nat.lt_of_mul_lt_mul_right h3
  omega

/-- At the last pair, if the size bound excludes cubes of the smaller
prime, both exponents are one. The new deficiency must divide b-x. -/
private lemma pairs_sound {j r : ℕ} (hc : pairs w a j r = true)
    (hr : r ≤ p) (h2 : 2 ≤ r) (h6 : r % 6 = 1) (hp : p % 6 = 1)
    (ht : ∀ z, 2 ≤ z → z ≤ p → rule z 2 w a ≠ true) (hx : x ∈ gaps)
    (hd : (a * (p+1) - x) % (w * p - a * (p+1)) = 0) : False := by
  induction j generalizing r with
  | zero => exact ht r h2 hr hc
  | succ j ih =>
    rw [pairs, if_neg (ht r h2 hr), Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, bne_iff_ne, bne_iff_ne, bne_iff_ne] at hc
    by_cases he : r = p
    · subst r
      simp only [gaps, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hc.1.1.1 hd
      · exact hc.1.1.2 hd
      · exact hc.1.2 hd
    exact ih hc.2 (by omega) (by omega) (by omega)

private lemma State.pair (S : State n T w a x) (ht : T.card = 2) (hl : ∀ q ∈ T, p ≤ q)
    (hp : p ∈ T) (hx : x ∈ gaps) (hb : 2 * 10^21 ≤ w * p ^ 3) (h3 : 3 ∣ w)
    {r : ℕ} (hr : 19 ≤ r) (hrp : r ≤ p)
    (hc : pairs w a 230 (6 * ((r+4)/6) + 1) = true) : False := by
  have he : (T.erase p).card = 1 := by rw [card_erase_of_mem hp,ht]
  obtain ⟨q,hq⟩ := card_eq_one.mp he
  have hq' : q ∈ T := mem_of_mem_erase (by rw [hq]; simp : q ∈ T.erase p)
  have hpq := hl q hq'
  have ep := S.pos p hp
  have eq := S.pos q hq'
  have hsize := S.size
  rw [← mul_prod_erase _ _ hp, hq, prod_singleton] at hsize
  have hsum : n.factorization p + n.factorization q < 3 := by
    by_contra! hg
    have h := Nat.pow_le_pow_right (S.prime p hp).pos hg
    rw [pow_add] at h
    exact hsize.not_ge (hb.trans (Nat.mul_le_mul_left w (h.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq _)))))
  have ep1 : n.factorization p = 1 := by omega
  have eq1 : n.factorization q = 1 := by omega
  have hs := S.peel hp
  rw [ep1, sigma_prime (S.prime p hp), pow_one, hq] at hs
  have hp' := S.prime p hp
  have h2 : ¬ 2 ∣ p := fun h => (hp'.eq_one_or_self_of_dvd _ h).elim (by omega) (by omega)
  have h3' : ¬ 3 ∣ p := fun h => (hp'.eq_one_or_self_of_dvd _ h).elim (by omega) (by omega)
  have h3p : ¬ 3 ∣ p+1 := by
    intro h
    have hd : 3 ∣ (w * p).gcd (a * (p + 1)) := Nat.dvd_gcd (dvd_mul_of_dvd_left h3 _)
      (dvd_mul_of_dvd_right h _)
    exact (by decide : ∀ y ∈ gaps, ¬ 3 ∣ y) x hx (hd.trans hs.common)
  have h6 : p % 6 = 1 := by
    have h2' : p % 6 % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ (6 : ℕ))]
      omega
    have h3'' : p % 6 % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ (6 : ℕ))]
      omega
    exact (by decide : ∀ i : Fin 6, i.val % 2 = 1 → i.val % 3 = 1 → i.val = 1)
      ⟨p%6, Nat.mod_lt _ (by decide)⟩ h2' h3''
  have xpos := (by decide : ∀ v ∈ gaps, 0 < v) x hx
  refine pairs_sound (p := p) hc (by omega) (by omega) (by omega) h6 ?_ hx ?_
  · intro z hz hz'
    have hzT : ∀ u ∈ T, z ≤ u := fun u hu => hz'.trans (hl u hu)
    have hs1 := S.cost hzT
    have hs2 := envelope hz hzT (S.euler xpos)
    rw [ht] at hs1 hs2
    rw [ne_eq, rule, decide_eq_true_eq]
    exact fun h => h.elim hs1.not_ge hs2.not_ge
  have hmain := hs.exactSum
  rw [prod_singleton, prod_singleton, eq1, sigma_prime (S.prime q hq'), pow_one, mul_add,
      mul_one] at hmain
  apply Nat.mod_eq_zero_of_dvd
  exact ⟨q, by rw [Nat.sub_mul]; omega⟩

private noncomputable def owner (n : ℕ) : ℕ → Finset ℕ → ℕ → ℕ
  | 0, _, w => block w
  | j+1, T, w => if h : T.Nonempty then
      let q := T.min' h
      owner n j (T.erase q) (w * q ^ n.factorization q)
    else 0

private lemma owner_lt (n j : ℕ) : ∀ T w, owner n j T w < 5 := by
  induction j with
  | zero => exact fun _ _ => Nat.mod_lt _ (by decide)
  | succ j ih =>
    intro T w
    rw [owner]
    split
    · exact ih _ _
    · decide

private lemma scan_sound {j i : ℕ} (hc : scan i j p k w a = true) (S : State n T w a x)
    (hk : T.card = k) (hk' : 0 < k) (hp : 19 ≤ p) (hl : ∀ q ∈ T, p ≤ q)
    (hx : x ∈ gaps) (hi : 3 ≤ T.card → owner n (T.card - 3) T w = i) : False := by
  have vb : ∀ v ∈ gaps, 0 < v ∧ v ≤ 22 := by decide
  obtain ⟨xpos,xle⟩ := vb x hx
  induction j generalizing T p k w a with
  | zero =>
    subst k
    rw [scan, rule, decide_eq_true_eq] at hc
    exact hc.elim (S.cost hl).not_ge (envelope (by omega) hl (S.euler (by omega))).not_ge
  | succ j ih =>
    subst k
    have hh : ¬ (T.card = 3 ∧ block w ≠ i) := by
      rintro ⟨h4,hb⟩
      have h := hi h4.ge
      rw [h4] at h
      exact hb h
    rw [scan, if_neg hh] at hc
    by_cases ht : T.card = 1
    · rw [if_pos ht, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hc
      obtain ⟨q,hq⟩ := card_eq_one.mp ht
      subst T
      have he := S.exactSum
      rw [prod_singleton, prod_singleton] at he
      apply terminal_sound (S.prime q (mem_singleton_self q)) (S.pos q (mem_singleton_self q))
        (by omega : x < a) he
      exact hc.2.imp_right (fun h => h x hx)
    have hr : rule p T.card w a ≠ true := by
      rw [ne_eq, rule, decide_eq_true_eq]
      exact fun h => h.elim (S.cost hl).not_ge (envelope (by omega) hl (S.euler (by omega))).not_ge
    have hd : ¬ (w ≤ a ∧ 22 < a) := fun h => (S.deficient hk' (by omega)).not_ge h.1
    rw [if_neg ht, if_neg hr, if_neg hd] at hc
    by_cases hj : p ≤ a / (w - a) ∧ 22 < a
    · rw [if_pos hj] at hc
      have hj' : ∀ q ∈ T, a / (w - a) + 1 ≤ q :=
        fun q hq => S.next_prime (by omega) (by omega) hq
      obtain ⟨q,hq⟩ := card_pos.mp hk'
      have hh' := skip_bounds (by omega) (S.prime q hq) (hj' q hq) 24
      exact ih hc S rfl hk' (by omega)
        (fun r hr => (skip_bounds (by omega) (S.prime r hr) (hj' r hr) 24).2) hi
    rw [if_neg hj] at hc
    by_cases h2 : T.card = 2 ∧ 2 * 10 ^ 21 ≤ w * p ^ 3 ∧ 3 ∣ w
    · rw [if_pos h2] at hc
      have ht' : T.Nonempty := card_pos.mp hk'
      have hr := min'_mem T ht'
      have hpr := hl _ hr
      exact S.pair h2.1 (fun _ h => min'_le _ _ h) hr hx
        (h2.2.1.trans (Nat.mul_le_mul_left w (Nat.pow_le_pow_left hpr _))) h2.2.2 hp hpr hc
    rw [if_neg h2, Bool.and_eq_true] at hc
    have skips : ∀ q ∈ T, p + 1 ≤ q → 19 ≤ skip 24 (p+1) ∧ skip 24 (p+1) ≤ q := by
      intro q hq hle
      obtain ⟨h1,h2⟩ := skip_bounds (by omega) (S.prime q hq) hle 24
      exact ⟨by omega,h2⟩
    have hslo : 19 ≤ skip 24 (p+1) := by
      obtain ⟨q,hq⟩ := card_pos.mp hk'
      by_cases h : p ∈ T
      · have hn' : (T.erase p).Nonempty := by rw [← card_pos, card_erase_of_mem h]; omega
        obtain ⟨r,hr⟩ := hn'
        obtain ⟨hrp,hr⟩ := mem_erase.mp hr
        exact (skips r hr (by have := hl r hr; omega)).1
      exact (skips q hq (raise_min hl h q hq)).1
    by_cases h : p ∈ T
    · have hpow := hc.1
      have hs := S.peel h
      have hle : ∀ q ∈ T.erase p, p ≤ q := fun q hq => hl q (mem_of_mem_erase hq)
      have hb := hs.cost hle
      rw [card_erase_of_mem h] at hb
      refine ih (powers_sound (S.prime p h) hb hx hs.common 10 1 (S.pos p h) ?_) hs
        (card_erase_of_mem h) (by omega) hslo (fun q hq => (skips q (mem_of_mem_erase hq)
          (raise_min hle (notMem_erase _ _) q hq)).2) ?_
      · rw [sigma_prime (S.prime p h), pow_one]
        exact hpow
      intro h4
      rw [card_erase_of_mem h] at h4 ⊢
      have hh' := hi (by omega)
      rw [show T.card - 3 = T.card - 1 - 3 + 1 by omega, owner, dif_pos ⟨p,h⟩] at hh'
      have heq : T.min' ⟨p,h⟩ = p := le_antisymm (min'_le _ _ h) (hl _ (min'_mem _ _))
      simpa only [heq] using hh'
    exact ih hc.2 S rfl hk' hslo (fun q hq => (skips q hq (raise_min hl h q hq)).2) hi

private structure Support (n : ℕ) (T : Finset ℕ) (e : ℕ) : Prop where
  size : n < 10 ^ 21
  abundant : 2 * n < sigma 1 n
  card : T.card = 8
  elow : 2 ≤ e
  prime : ∀ q ∈ T, Nat.Prime q
  lo : ∀ q ∈ T, 11 ≤ q
  pos : ∀ q ∈ T, 0 < n.factorization q
  parts : n = 3 * 5 ^ e * ∏ q ∈ T, q ^ n.factorization q
  sigma_parts : sigma 1 n = 4 * sigma 1 (5 ^ e) * ∏ q ∈ T, sigma 1 (q ^ n.factorization q)

variable {e : ℕ}

private lemma Support.factor (H : Support n T e) {q : ℕ} (hq : q ∈ T) : q ∣ n := by
  conv_rhs => rw [H.parts]
  exact dvd_mul_of_dvd_right ((dvd_pow_self q (H.pos q hq).ne').trans
    (dvd_prod_of_mem (fun q : ℕ => q ^ n.factorization q) hq)) _

private lemma get_support (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10) (h9 : ¬ 9 ∣ n)
    (h7 : ¬ 7 ∣ n) (h25 : 25 ∣ n) :
    Support n ((n.primeFactors.erase 3).erase 5) (n.factorization 5) := by
  have hn0 := ho.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have h3' := Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩
  have h5 : 5 ∣ n := dvd_trans (by decide : 5 ∣ (25 : ℕ)) h25
  have h5' : 5 ∈ n.primeFactors.erase 3 :=
    mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp5, h5, hn0⟩⟩
  have h3v : n.factorization 3 = 1 := by
    have hl := hp3.factorization_pos_of_dvd hn0 h3
    have hu : ¬ 2 ≤ n.factorization 3 := fun h => h9 ((hp3.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  refine ⟨hn, ?_, ?_, (hp5.pow_dvd_iff_le_factorization hn0).mp h25, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    omega
  · rw [card_erase_of_mem h5', card_erase_of_mem h3', hc]
  · exact fun q hq => (Nat.mem_primeFactors.mp (mem_of_mem_erase (mem_of_mem_erase hq))).1
  · intro q hq
    obtain ⟨hne5, hq⟩ := mem_erase.mp hq
    obtain ⟨hne3, hq⟩ := mem_erase.mp hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    by_contra! hl
    have small : ∀ i : Fin 11, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨
        i.val = 7 := by decide
    have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 :=
      small ⟨q, hl⟩ hp
    rcases hq' with rfl | rfl | rfl | rfl
    · exact ho.not_two_dvd_nat hd
    · exact hne3 rfl
    · exact hne5 rfl
    · exact h7 hd
  · intro q hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp (mem_of_mem_erase (mem_of_mem_erase hq))
    exact hp.factorization_pos_of_dvd hn0 hd
  · have he := Nat.prod_primeFactors_pow_factorization hn0
    rw [← mul_prod_erase _ _ h3', ← mul_prod_erase _ _ h5', h3v, pow_one, ← mul_assoc] at he
    exact he
  · have he : sigma 1 n = ∏ q ∈ n.primeFactors, sigma 1 (q ^ n.factorization q) :=
      isMultiplicative_sigma.multiplicative_factorization _ hn0
    rw [← mul_prod_erase _ _ h3', ← mul_prod_erase _ _ h5', h3v, sigma_prime hp3,
      ← mul_assoc] at he
    exact he

private lemma Support.state (H : Support n T e) :
    State n T (6 * 5 ^ e) (4 * sigma 1 (5 ^ e)) (sigma 1 n - 2 * n) := by
  have eq : 6 * 5 ^ e * (∏ q ∈ T, q ^ n.factorization q) = 2 * n := by
    conv_rhs => rw [H.parts]
    rw [show 6 = 2 * 3 by decide]; ac_rfl
  refine ⟨H.prime, H.pos, ?_, ?_⟩
  · rw [eq]
    exact Nat.mul_lt_mul_of_pos_left H.size (by decide)
  rw [eq, ← H.sigma_parts]
  exact (Nat.add_sub_of_le H.abundant.le).symm

private lemma Support.euler (H : Support n T e) :
    6 * (∏ q ∈ T, (q - 1)) < 5 * (∏ q ∈ T, q) := by
  have h := H.state.euler (Nat.sub_pos_of_lt H.abundant)
  have h5 := sigma_bound (by decide : Nat.Prime 5) e
  have h5' : 4 * sigma 1 (5 ^ e) ≤ 5 * 5 ^ e := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := 5 ^ e)
  calc
    _ = 6 * 5 ^ e * (∏ q ∈ T, (q - 1)) := by ac_rfl
    _ < _ := h
    _ ≤ 5 * 5 ^ e * (∏ q ∈ T, q) := Nat.mul_le_mul_right _ h5'
    _ = _ := by ac_rfl

private lemma Support.no_gap (H : Support n T e) (hr : 11 ∈ T)
    (lo : ∀ q ∈ T.erase 11, 23 ≤ q) (cert : ∀ i < 5, run i = true) :
    sigma 1 n - 2 * n ∉ gaps := by
  intro hx
  have hc := H.state.cost H.lo
  rw [H.card] at hc
  have hT := H.state.peel hr
  have hk : (T.erase 11).card = 7 := by rw [card_erase_of_mem hr, H.card]
  have hlt := hT.cost lo
  rw [hk] at hlt
  let i := owner n 4 (T.erase 11) (6 * 5 ^ e * 11 ^ n.factorization 11)
  have hi : i < 5 := owner_lt _ _ _ _
  refine scan_sound (j := 240) (i := i) (powers_sound (H.prime 11 hr) hlt hx hT.common 12 1
    (H.pos 11 hr) ?_) hT hk (by decide) (by decide) lo hx (by rw [hk]; exact fun _ => rfl)
  rw [sigma_prime (H.prime 11 hr), pow_one]
  change eleven i (6 * 5 ^ e) (4 * sigma 1 (5 ^ e)) = true
  refine powers_sound (w := 6) (a := 4) (by decide : Nat.Prime 5) hc hx H.state.common 18 2 H.elow ?_
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  norm_num [sum_range_succ]
  exact cert i hi

private lemma Support.select (H : Support n T e) (hr : 11 ∈ T) :
    ∃ s ∈ T.erase 11, s ≤ 83 := by
  let S := T.erase 11
  have hc : S.card = 7 := by unfold S; rw [card_erase_of_mem hr,H.card]
  by_contra! h
  have hb : (∏ q ∈ S, q) * 83 ^ 7 ≤ (∏ q ∈ S, (q - 1)) * 84 ^ 7 := by
    rw [← hc, ← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have := h q hq
    omega
  have he := H.euler
  rw [← mul_prod_erase _ (fun q => q - 1) hr, ← mul_prod_erase _ (fun q => q) hr] at he
  unfold S at hb
  norm_num at he hb
  omega

private lemma Support.spare (H : Support n T e) {s : ℕ} (hr : 11 ∈ T)
    (hs : s ∈ T.erase 11) (lo : 23 ≤ s) : ∃ a ∈ (T.erase 11).erase s, a ≤ 300 := by
  let S := (T.erase 11).erase s
  have hc : S.card = 6 := by
    unfold S
    rw [card_erase_of_mem hs, card_erase_of_mem hr, H.card]
  by_contra! h
  have hbound : (∏ q ∈ S, q) * 300 ^ 6 ≤ (∏ q ∈ S, (q - 1)) * 301 ^ 6 := by
    rw [← hc, ← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have := h q hq
    omega
  have hb := Nat.mul_le_mul (by omega : s * 22 ≤ (s - 1) * 23) hbound
  have h1 : (∏ q ∈ (T.erase 11), q) * (22 * 300 ^ 6) ≤
      (∏ q ∈ (T.erase 11), (q - 1)) * (23 * 301 ^ 6) := by
    rw [← mul_prod_erase _ (fun q => q) hs, ← mul_prod_erase _ (fun q => q - 1) hs]
    unfold S at hb
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hb
  have he := H.euler
  rw [← mul_prod_erase _ (fun q => q - 1) hr, ← mul_prod_erase _ (fun q => q) hr] at he
  norm_num at h1 he
  omega

private lemma first_crossing {a p : ℕ} (ha : 23 ≤ a) (ha' : a ≤ 300)
    (hp : a < p) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q ≤ 2000) (h : p ≤ 300 * (a * ∏ q ∈ S, q)) :
    ∃ z, z ∣ (a * ∏ q ∈ S, q) ∧ z < p ∧ p ≤ 300 * z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨a, dvd_mul_right _ _, hp, by simpa using h⟩
  | @insert q S hq ih =>
    rw [prod_insert hq] at h ⊢
    have hd : a * (∏ r ∈ S, r) ∣ a * (q * ∏ r ∈ S, r) :=
      mul_dvd_mul_left _ (dvd_mul_left _ _)
    by_cases hsmall : a * (∏ r ∈ S, r) < p
    · by_cases hnew : a * (q * ∏ r ∈ S, r) < p
      · exact ⟨_, dvd_refl _, hnew, h⟩
      by_cases hmid : q * (∏ r ∈ S, r) < p
      · exact ⟨_, dvd_mul_left _ _, hmid, (le_of_not_gt hnew).trans (Nat.mul_le_mul_right _ ha')⟩
      refine ⟨_, hd, hsmall, (le_of_not_gt hmid).trans ?_⟩
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ ((hs q (mem_insert_self _ _)).trans (by omega))
    obtain ⟨z, hz, hzp, hpz⟩ := ih (fun r hr => hs r (mem_insert_of_mem hr)) (by omega)
    exact ⟨z, hz.trans hd, hzp, hpz⟩

private structure Scales (m : ℕ) (S : Finset ℕ) : Prop where
  pos : 0 < m
  size : m < 53 * 10 ^ 15
  sub : S ⊆ m.primeFactors
  card : S.card = 6
  lo : ∀ q ∈ S, 23 ≤ q
  spare : ∃ a ∈ S, a ≤ 300

private def weighted (p q : ℕ) := q * if q < p ∧ q ≤ 2000 then q else 1

/-- After the least of five primes at least 23, the other four are at least
29. Each contributes its square if small enough, otherwise a factor above 2000. -/
private lemma weighted_five {p : ℕ} (hp : 2000 < p) (U : Finset ℕ) (hc : 5 ≤ U.card)
    (hu : ∀ q ∈ U, Nat.Prime q ∧ 23 ≤ q) :
    23 ^ 2 * (29 ^ 2) ^ 4 ≤ ∏ q ∈ U, weighted p q := by
  have hne : U.Nonempty := card_pos.mp (by omega)
  let a := U.min' hne
  have ha := U.min'_mem hne
  have hmin : 23 ≤ a := (hu a ha).2
  rw [← mul_prod_erase _ _ ha]
  apply Nat.mul_le_mul
  · change 23 ^ 2 ≤ weighted p a
    unfold weighted
    split
    · exact Nat.pow_le_pow_left hmin 2 |>.trans_eq (pow_two a)
    omega
  have hcard : 4 ≤ (U.erase a).card := by rw [card_erase_of_mem ha]; omega
  refine (Nat.pow_le_pow_right (by decide : 0 < 29 ^ 2) hcard).trans ?_
  rw [← prod_const]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro q hq
  obtain ⟨hne', hq'⟩ := mem_erase.mp hq
  have hqmin : a ≤ q := U.min'_le q hq'
  have hq29 : 29 ≤ q := by
    by_contra! h
    exact (by decide : ∀ i : Fin 29, 23 < i.val → ¬ i.val.Prime) ⟨q,h⟩ (by change 23 < q; omega)
      (hu q hq').1
  unfold weighted
  split
  · exact Nat.pow_le_pow_left hq29 2 |>.trans_eq (pow_two q)
  omega

private lemma Scales.bound {m p : ℕ} {S : Finset ℕ} (H : Scales m S)
    (hp : p ∈ m.primeFactors) (hl : 300 < p) :
    p ≤ 300 * ∏ q ∈ S.filter (fun q => q < p ∧ q ≤ 2000), q := by
  let U := S.filter (fun q => q < p ∧ q ≤ 2000)
  obtain ⟨a, ha, ha'⟩ := H.spare
  have hmem : a ∈ U := mem_filter.mpr ⟨ha, by omega, by omega⟩
  by_cases hsmall : p ≤ 2000
  · have hprod : 0 < ∏ q ∈ U, q := prod_pos fun q h =>
      (Nat.mem_primeFactors.mp (H.sub (mem_filter.mp h).1)).1.pos
    have hle := Nat.le_of_dvd hprod (dvd_prod_of_mem (fun q : ℕ => q) hmem)
    have := H.lo a ha
    change p ≤ 300 * (∏ q ∈ U, q)
    omega
  let P := ∏ q ∈ U, q
  have ht := weighted_five (p := p) (by omega) (S.erase p) (by
    by_cases h : p ∈ S
    · rw [card_erase_of_mem h, H.card]
    rw [erase_eq_of_notMem h, H.card]
    decide) (fun q hq => ⟨(Nat.mem_primeFactors.mp (H.sub (mem_of_mem_erase hq))).1,
      H.lo q (mem_of_mem_erase hq)⟩)
  have hd : (p * ∏ q ∈ S.erase p, q) ∣ m := by
    rw [← prod_insert (s := S.erase p) (f := fun q : ℕ => q) (notMem_erase p S)]
    exact (prod_dvd_prod_of_subset _ m.primeFactors (fun q => q)
      (insert_subset hp ((erase_subset _ _).trans H.sub))).trans (Nat.prod_primeFactors_dvd m)
  have hU : (S.erase p).filter (fun q => q < p ∧ q ≤ 2000) = U := by
    ext q
    simp only [U, mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.1.ne,h.1⟩,h.2⟩⟩
  have hprod : p * (23 ^ 2 * (29 ^ 2) ^ 4) ≤ 53 * 10 ^ 15 * P := by
    refine (Nat.mul_le_mul_left p ht).trans ?_
    unfold weighted
    rw [prod_mul_distrib, ← prod_filter, hU, ← mul_assoc]
    exact Nat.mul_le_mul_right P ((Nat.le_of_dvd H.pos hd).trans H.size.le)
  change p ≤ 300 * P
  norm_num at hprod
  omega

private lemma Scales.previous {m t : ℕ} {S : Finset ℕ} (H : Scales m S)
    (ht : t ∣ m) (ht' : 1 < t) : ∃ s, s ∣ m ∧ s < t ∧ t ≤ 300 * s := by
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpt : p ∣ t := Nat.minFac_dvd _
  obtain ⟨u, hu⟩ := hpt
  have hu' : 0 < u := Nat.pos_of_ne_zero fun he => by rw [he, mul_zero] at hu; omega
  by_cases h : p ≤ 300
  · refine ⟨u, (dvd_mul_left u p).trans (hu ▸ ht), ?_, ?_⟩
    · simpa only [one_mul, ← hu] using Nat.mul_lt_mul_of_pos_right hp.one_lt hu'
    · exact hu.le.trans (Nat.mul_le_mul_right u h)
  let U := S.filter (fun q => q < p ∧ q ≤ 2000)
  have hsub : U ⊆ m.primeFactors := (filter_subset _ _).trans H.sub
  have hprod : (∏ q ∈ U, q) ∣ m :=
    (prod_dvd_prod_of_subset U m.primeFactors (fun x => x) hsub).trans
      (Nat.prod_primeFactors_dvd m)
  have hcop : (∏ q ∈ U, q).Coprime t := by
    rw [Nat.coprime_prod_left_iff]
    intro q hq
    have hq' := (Nat.mem_primeFactors.mp (hsub hq)).1
    apply hq'.coprime_iff_not_dvd.mpr
    intro hd
    have hle : p ≤ q := Nat.minFac_le_of_dvd hq'.one_lt hd
    exact (mem_filter.mp hq).2.1.not_ge hle
  have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_mul_right p u).trans (hu ▸ ht), H.pos.ne'⟩
  obtain ⟨a,ha,ha'⟩ := H.spare
  have hU : a ∈ U := mem_filter.mpr ⟨ha, by omega, by omega⟩
  have hb : p ≤ 300 * ∏ q ∈ U, q := H.bound hpm (by omega)
  rw [← mul_prod_erase U (fun x => x) hU] at hb
  obtain ⟨z, hz, hzp, hpz⟩ := first_crossing (p := p) (H.lo a ha) ha' (by omega) (U.erase a)
    (fun q hq => (mem_filter.mp (mem_of_mem_erase hq)).2.2) hb
  rw [mul_prod_erase U (fun x => x) hU] at hz
  have hut : u ∣ t := hu.symm ▸ dvd_mul_left u p
  refine ⟨z * u, ((hcop.of_dvd_left hz).of_dvd_right hut).mul_dvd_of_dvd_of_dvd
    (hz.trans hprod) (hut.trans ht), ?_, ?_⟩
  · exact (Nat.mul_lt_mul_of_pos_right hzp hu').trans_eq hu.symm
  · rw [← mul_assoc]
    exact hu.le.trans (Nat.mul_le_mul_right u hpz)
private lemma Scales.choose {m d R : ℕ} {S : Finset ℕ} (H : Scales m S) (hR : 16500 ≤ R)
    (hlo : 55 < d) (hhi : d ≤ R * m) : ∃ t, t ∣ m ∧ 55 * t < d ∧ d ≤ R * t := by
  have hex : ∃ t : ℕ, t ∣ m ∧ d ≤ R * t := ⟨m, dvd_refl _, hhi⟩
  let t := Nat.find hex
  obtain ⟨ht, ht'⟩ := Nat.find_spec hex
  refine ⟨t, ht, ?_, ht'⟩
  have hpos : 0 < t := Nat.pos_of_dvd_of_pos ht H.pos
  by_cases h1 : t = 1
  · omega
  obtain ⟨s, hs, hst, hts⟩ := H.previous (t := t) ht (by omega)
  have h : ¬ d ≤ R * s := fun h => hst.not_ge (Nat.find_min' hex ⟨hs, h⟩)
  have := Nat.mul_le_mul_right s hR
  omega

private def bits : List ℕ → ℕ
  | [] => 1
  | d :: ds => let b := bits ds; b ||| (b <<< d)

private lemma sum_of_bit {ds : List ℕ} (hd : ds.Nodup) {x : ℕ}
    (h : (bits ds).testBit x = true) :
    ∃ T ⊆ ds.toFinset, ∑ i ∈ T, i = x := by
  induction ds generalizing x with
  | nil =>
    rw [bits, show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.testBit_two_pow_sub_one] at h
    have hx : x < 1 := of_decide_eq_true h
    exact ⟨∅, empty_subset _, by simp [show x = 0 by omega]⟩
  | cons d ds ih =>
    rw [List.nodup_cons] at hd
    rw [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨hle, h⟩
    · obtain ⟨T, ht, hs⟩ := ih hd.2 h
      exact ⟨T, ht.trans (subset_insert _ _), hs⟩
    · obtain ⟨T, ht, hs⟩ := ih hd.2 h
      have hnot : d ∉ T := fun h' => hd.1 (List.mem_toFinset.mp (ht h'))
      exact ⟨insert d T, insert_subset_insert d ht, by rw [sum_insert hnot, hs]; omega⟩

private lemma bit_interval {a b k x : ℕ} (h : (b >>> a) % 2 ^ k = 2 ^ k - 1)
    (hl : a ≤ x) (hu : x - a < k) : b.testBit x = true := by
  have he : ((b >>> a) % 2 ^ k).testBit (x - a) = (2 ^ k - 1).testBit (x - a) :=
    congrArg (fun n : ℕ => n.testBit (x - a)) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.add_sub_of_le hl, decide_eq_true hu, Bool.true_and] at he
  exact he

private def initial (L : List ℕ) := L.filter (· ≤ 55)

private def seed_ok (N : ℕ) (L : List ℕ) : Prop :=
  (initial L).Nodup ∧ (∀ q ∈ L, q ∣ N) ∧
  110 ≤ (∑ q ∈ (initial L).toFinset, q) ∧
  (bits (initial L) >>> 23) % 2 ^ ((∑ q ∈ (initial L).toFinset, q) - 45) =
    2 ^ ((∑ q ∈ (initial L).toFinset, q) - 45) - 1 ∧
  (∀ x : Fin 23, x.val % 4 = 2 → x.val ∉ gaps →
    (bits (initial L)).testBit x.val = true) ∧
  max 16500 (N / 3 + 1) + 46 ≤ (∑ q ∈ L.toFinset, q) ∧
  ∀ q ∈ L, 55 < q → q + 46 ≤ (∑ a ∈ L.toFinset.filter (· < q), a)

private instance (N : ℕ) (L : List ℕ) : Decidable (seed_ok N L) := by
  unfold seed_ok; infer_instance

set_option maxHeartbeats 1500000 in
private lemma seed {s : ℕ} (h : s = 23 ∨ s = 29 ∨ s = 31 ∨ s = 37 ∨ s = 41 ∨ s = 43 ∨ s = 47 ∨ s = 53 ∨ s = 59 ∨ s = 61 ∨ s = 67 ∨ s = 71 ∨ s = 73 ∨ s = 79 ∨ s = 83) :
    ∃ L, seed_ok (75 * 11 * s) L := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[1,3,5,11,15,23,25,33,55,69,75,115,165,253,275,345,575,759,825,1265,1725,3795,6325],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,29,33,55,75,87,145,165,275,319,435,725,825,957,1595,2175,4785,7975],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,31,33,55,75,93,155,165,275,341,465,775,825,1023,1705,2325,5115,8525],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,37,55,75,111,165,185,275,407,555,825,925,1221,2035,2775,6105,10175],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,41,55,75,123,165,205,275,451,615,825,1025,1353,2255,3075,6765,11275],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,43,55,75,129,165,215,275,473,645,825,1075,1419,2365,3225,7095,11825],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,47,55,75,141,165,235,275,517,705,825,1175,1551,2585,3525,7755,12925],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,53,55,75,159,165,265,275,583,795,825,1325,1749,2915,3975,8745,14575],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,55,59,75,165,177,275,295,649,825,885,1475,1947,3245,4425,9735,16225],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,55,61,75,165,183,275,305,671,825,915,1525,2013,3355,4575,10065,16775],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,55,67,75,165,201,275,335,737,825,1005,1675,2211,3685,5025,11055,18425],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,55,71,75,165,213,275,355,781,825,1065,1775,2343,3905,5325,11715,19525],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,55,73,75,165,219,275,365,803,825,1095,1825,2409,4015,5475,12045,20075],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,55,75,79,165,237,275,395,825,869,1185,1975,2607,4345,5925,13035,21725],
      by decide +kernel⟩
  · exact ⟨[1,3,5,11,15,25,33,55,75,83,165,249,275,415,825,913,1245,2075,2739,4565,6225,13695,22825],
      by decide +kernel⟩

private lemma seed_sums {N : ℕ} {L : List ℕ} (h : seed_ok N L) {x : ℕ}
    (hx : x + 23 ≤ ∑ a ∈ (initial L).toFinset, a)
    (hl : 23 ≤ x ∨ (x % 4 = 2 ∧ x ∉ gaps)) :
    ∃ W ⊆ (initial L).toFinset, ∑ a ∈ W, a = x := by
  apply sum_of_bit h.1
  by_cases he : 23 ≤ x
  · exact bit_interval h.2.2.2.1 he (by omega)
  obtain ⟨hm, hd⟩ := hl.resolve_left he
  exact h.2.2.2.2.1 ⟨x, by omega⟩ hm hd

private lemma seed_prefix {N t d : ℕ} {L : List ℕ} (h : seed_ok N L)
    (ht : 0 < t) (hl : 55 * t < d) (hh : d ≤ max 16500 (N / 3 + 1) * t) :
    d + 46 ≤ ∑ q ∈ (L.toFinset.filter (fun q => q * t < d)).image (· * t), q := by
  rw [sum_image (fun a _ b _ he => Nat.eq_of_mul_eq_mul_right ht he), ← sum_mul]
  let R := L.toFinset.filter (fun q => d ≤ q * t)
  by_cases hR : R.Nonempty
  · let k := R.min' hR
    obtain ⟨hk, hk'⟩ := mem_filter.mp (R.min'_mem hR)
    have hkl : 55 < k := Nat.lt_of_mul_lt_mul_right (hl.trans_le hk')
    have hpre := h.2.2.2.2.2.2 k (List.mem_toFinset.mp hk) hkl
    have hsub : L.toFinset.filter (· < k) ⊆ L.toFinset.filter (fun q => q * t < d) := by
      intro q hq
      obtain ⟨ha,hb⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨ha, lt_of_not_ge (fun h' => hb.not_ge
        (R.min'_le q (mem_filter.mpr ⟨ha, h'⟩)))⟩
    refine le_trans ?_ (Nat.mul_le_mul_right t (hpre.trans (sum_le_sum_of_subset hsub)))
    change d ≤ k * t at hk'
    rw [add_mul]
    omega
  have hall : L.toFinset.filter (fun q => q * t < d) = L.toFinset := by
    apply filter_true_of_mem
    exact fun q hq => lt_of_not_ge fun h' => hR ⟨q, mem_filter.mpr ⟨hq,h'⟩⟩
  rw [hall]
  refine le_trans ?_ (Nat.mul_le_mul_right t h.2.2.2.2.2.1)
  rw [add_mul]
  omega

/-- Remove the largest noninitial entry. If it exceeds 55 the prefix
bound guarantees that the interval and its translate overlap. Otherwise
the initial entries alone suffice. -/
private lemma extend_sums {N : ℕ} {L : List ℕ} (h : seed_ok N L) (S : Finset ℕ)
    (hs : (initial L).toFinset ⊆ S)
    (hp : ∀ q ∈ S, 55 < q → q + 46 ≤ ∑ a ∈ S.filter (· < q), a)
    (x : ℕ) (hl : 23 ≤ x) (hh : x + 23 ≤ ∑ a ∈ S, a) :
    ∃ W ⊆ S, ∑ a ∈ W, a = x := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases he : (S \ (initial L).toFinset).Nonempty
    · let q := (S \ (initial L).toFinset).max' he
      have hq : q ∈ S \ (initial L).toFinset := max'_mem _ he
      obtain ⟨hqS,hqA⟩ := mem_sdiff.mp hq
      have hsub : (initial L).toFinset ⊆ S.erase q := by
        intro a ha
        exact mem_erase.mpr ⟨fun e => hqA (e ▸ ha), hs ha⟩
      have hprefix : ∀ a ∈ S, 55 < a → a ≤ q → S.filter (· < a) ⊆ S.erase q := by
        intro a _ _ ha b hb
        exact mem_erase.mpr ⟨((mem_filter.mp hb).2.trans_le ha).ne, (mem_filter.mp hb).1⟩
      have htotal : q + 46 ≤ ∑ a ∈ S.erase q, a := by
        by_cases hbig : 55 < q
        · exact (hp q hqS hbig).trans (sum_le_sum_of_subset (hprefix q hqS hbig le_rfl))
        exact le_trans (by omega) (h.2.2.1.trans (sum_le_sum_of_subset hsub))
      have hstep : ∀ a ∈ S.erase q, 55 < a → a + 46 ≤ ∑ b ∈ (S.erase q).filter (· < a), b := by
        intro a ha hbig
        have ha' := mem_of_mem_erase ha
        have haq : a ≤ q := by
          apply le_max' (S \ (initial L).toFinset) a
          refine mem_sdiff.mpr ⟨ha', ?_⟩
          intro hm
          have hl' := (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
          exact hbig.not_ge (of_decide_eq_true hl')
        refine (hp a ha' hbig).trans (sum_le_sum_of_subset ?_)
        intro b hb
        exact mem_filter.mpr ⟨hprefix a ha' hbig haq hb, (mem_filter.mp hb).2⟩
      have ih' := ih (S.erase q) (erase_ssubset hqS) hsub hstep
      by_cases hfit : x + 23 ≤ ∑ a ∈ S.erase q, a
      · obtain ⟨U,hu,hu'⟩ := ih' x hl hfit
        exact ⟨U, hu.trans (erase_subset _ _), hu'⟩
      have hsum := sum_erase_add S (fun a : ℕ => a) hqS
      obtain ⟨U,hu,hu'⟩ := ih' (x - q) (by omega) (by omega)
      have hnot : q ∉ U := fun h' => notMem_erase _ _ (hu h')
      exact ⟨insert q U, insert_subset hqS (hu.trans (erase_subset _ _)), by
        rw [sum_insert hnot, hu']; omega⟩
    have heq : S = (initial L).toFinset := by
      exact Subset.antisymm (fun a ha => Classical.byContradiction fun h' => he ⟨a, mem_sdiff.mpr ⟨ha,h'⟩⟩) hs
    subst S
    exact seed_sums h hh (.inl hl)

private lemma divisor_sums {N m x : ℕ} {L : List ℕ} {S : Finset ℕ}
    (h : seed_ok N L) (hl : 18975 ≤ N) (hm : Scales m S)
    (ho : Odd n) (he : n = N * m) (hx : x + 23 ≤ ∑ a ∈ n.properDivisors, a)
    (hmod : x % 4 = 2) (hd : x ∉ gaps) :
    ∃ W ⊆ n.properDivisors, ∑ a ∈ W, a = x := by
  have hn : 18975 ≤ n := hl.trans (he.symm ▸ Nat.le_mul_of_pos_right N hm.pos)
  have hsub : (initial L).toFinset ⊆ n.properDivisors := by
    intro q hq
    obtain ⟨hq',hle⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    have hle' : q ≤ 55 := of_decide_eq_true hle
    exact Nat.mem_properDivisors.mpr ⟨(h.2.1 q hq').trans ⟨m, he⟩, by omega⟩
  by_cases hg : 23 ≤ x
  · refine extend_sums h _ hsub ?_ x hg hx
    intro d hd hd'
    obtain ⟨hdvd,hlt⟩ := Nat.mem_properDivisors.mp hd
    have hhi : d ≤ max 16500 (N / 3 + 1) * m := by
      obtain ⟨k,hk⟩ := hdvd
      have hk' : 1 < k := by
        by_contra! hle
        exact hlt.not_ge (hk.le.trans ((Nat.mul_le_mul_left d hle).trans_eq (mul_one _)))
      have hk3 : 3 ≤ k := by
        by_contra! h
        have h2 : k = 2 := by omega
        exact ho.not_two_dvd_nat ⟨d, hk.trans (by rw [h2, mul_comm])⟩
      have : d * 3 ≤ n := (Nat.mul_le_mul_left d hk3).trans hk.ge
      have hn' := he.le.trans (Nat.mul_le_mul_right m
        (show N ≤ 3 * max 16500 (N / 3 + 1) by omega))
      rw [mul_assoc] at hn'
      omega
    obtain ⟨t,ht,htl,hth⟩ := hm.choose (le_max_left _ _) hd' hhi
    refine (seed_prefix h (Nat.pos_of_dvd_of_pos ht hm.pos) htl hth).trans
      (sum_le_sum_of_subset ?_)
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hb',hlt'⟩ := mem_filter.mp hb
    have hdvd' : b * t ∣ n := he.symm ▸ Nat.mul_dvd_mul (h.2.1 b (List.mem_toFinset.mp hb')) ht
    exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨hdvd', hlt'.trans hlt⟩,hlt'⟩
  obtain ⟨W,hw,hw'⟩ := seed_sums h (le_trans (by omega) h.2.2.1) (.inr ⟨hmod,hd⟩)
  exact ⟨W,hw.trans hsub,hw'⟩

private lemma apply_seed (H : Support n T e) (ho : Odd n) (ha : n.Abundant)
    {N m : ℕ} {S : Finset ℕ} {L : List ℕ} (hL : seed_ok N L)
    (hg : sigma 1 n - 2 * n ∉ gaps)
    (hlo : 18975 ≤ N) (scales : Scales m S) (he : n = N * m) :
    n.Pseudoperfect := by
  have hm := scales.pos
  let x := sigma 1 n - 2 * n
  have hx : x % 4 = 2 := by
    have h4 : 4 ∣ sigma 1 n := by
      conv_rhs => rw [H.sigma_parts]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hab := H.abundant
    have hodd := Nat.odd_iff.mp ho
    unfold x
    clear * - hab h4 hodd
    omega
  have hn' := hlo.trans (he.symm ▸ Nat.le_mul_of_pos_right N hm)
  have hxle : x + 23 ≤ ∑ a ∈ n.properDivisors, a := by
    unfold x
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    clear * - ha hn'
    omega
  obtain ⟨W,hw,hw'⟩ := divisor_sums hL hlo scales ho he hxle hx hg
  refine ⟨ho.pos, n.properDivisors \ W, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hw
  unfold x at hw'
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hw'
  unfold Nat.Abundant at ha
  clear * - ha hdiff hw'
  omega


private lemma split_scale {s : ℕ} (H : Support n T e) (ho : Odd n) (h3 : 3 ∣ n) (h25 : 25 ∣ n)
    (hr : 11 ∈ T) (hs : s ∈ T.erase 11) (ht : s = 23 ∨ s = 29 ∨ s = 31 ∨ s = 37 ∨ s = 41 ∨ s = 43 ∨ s = 47 ∨ s = 53 ∨ s = 59 ∨ s = 61 ∨ s = 67 ∨ s = 71 ∨ s = 73 ∨ s = 79 ∨ s = 83)
    (lo : ∀ q ∈ T.erase 11, 23 ≤ q)
    (hlo : 18975 ≤ 75 * 11 * s) :
    ∃ m, n = 75 * 11 * s * m ∧ Scales m ((T.erase 11).erase s) := by
  have hpS := mem_of_mem_erase hs
  have hcop : Nat.Coprime (75 * 11) s := by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h75 := (by decide : Nat.Coprime 3 25).mul_dvd_of_dvd_of_dvd h3 h25
  have hN : 75 * 11 * s ∣ n := hcop.mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 75 11).mul_dvd_of_dvd_of_dvd h75 (H.factor hr)) (H.factor hpS)
  obtain ⟨m,he⟩ := hN
  have hm : 0 < m := Nat.pos_of_dvd_of_pos
    (show m ∣ n from ⟨75 * 11 * s, he.trans (mul_comm _ _)⟩) ho.pos
  have hmin : ∀ q ∈ (T.erase 11).erase s, 23 ≤ q := fun q hq => lo q (mem_of_mem_erase hq)
  refine ⟨m, he, hm, ?_, ?_, ?_, hmin, H.spare hr hs (lo _ hs)⟩
  · have h := (Nat.mul_le_mul_right m hlo).trans (he.ge.trans H.size.le)
    clear * - h
    norm_num at h ⊢
    omega
  · intro q hq
    have hq23 := hmin q hq
    obtain ⟨hqs,hq'⟩ := mem_erase.mp hq
    obtain ⟨hqr,hqT⟩ := mem_erase.mp hq'
    have hp := H.prime q hqT
    have hq3 : ¬ q ∣ 3 := fun h => (by decide : ¬ 23 ≤ 3) (hq23.trans (Nat.le_of_dvd (by decide) h))
    have hq25 : ¬ q ∣ 25 := by
      intro h
      have hd := hp.dvd_of_dvd_pow (show q ∣ 5 ^ 2 from h)
      exact (by decide : ¬ 23 ≤ 5) (hq23.trans (Nat.le_of_dvd (by decide) hd))
    have hqn : ¬ q ∣ 75 * 11 * s := by
      rw [show 75 = 3 * 25 by decide, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hp (H.prime 11 hr), Nat.prime_dvd_prime_iff_eq hp (H.prime s hpS)]
      exact fun h => h.elim (fun h => h.elim (fun h => h.elim hq3 hq25) hqr) hqs
    exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp (he ▸ H.factor hqT : q ∣ 75 * 11 * s * m)).resolve_left hqn,
      hm.ne'⟩
  rw [card_erase_of_mem hs, card_erase_of_mem hr, H.card]

/-- No primitive abundance condition or upper valuation bound at 5 is required. -/
private lemma eleven_case (cert : ∀ i < 5, run i = true)
    (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10) (h9 : ¬ 9 ∣ n)
    (h7 : ¬ 7 ∣ n) (h25 : 25 ∣ n) (h11 : 11 ∣ n) (h13 : ¬ 13 ∣ n)
    (h17 : ¬ 17 ∣ n) (h19 : ¬ 19 ∣ n) : n.Pseudoperfect := by
  let T := (n.primeFactors.erase 3).erase 5
  have H : Support n T (n.factorization 5) := get_support hn ho ha h3 hc h9 h7 h25
  have hr : 11 ∈ T := mem_erase.mpr ⟨by decide, mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide,h11,ho.pos.ne'⟩⟩⟩
  have lo : ∀ q ∈ T.erase 11, 23 ≤ q := by
    intro q hq
    obtain ⟨hne,hq'⟩ := mem_erase.mp hq
    by_contra! h
    have hd := H.factor hq'
    have hs := (by decide : ∀ i : Fin 23, i.val.Prime → 11 ≤ i.val →
      i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19) ⟨q,h⟩ (H.prime q hq') (H.lo q hq')
    change q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hne rfl
    · exact h13 hd
    · exact h17 hd
    · exact h19 hd
  obtain ⟨s,hs,hu⟩ := H.select hr
  have hl := lo _ hs
  have ht : s = 23 ∨ s = 29 ∨ s = 31 ∨ s = 37 ∨ s = 41 ∨ s = 43 ∨ s = 47 ∨ s = 53 ∨ s = 59 ∨ s = 61 ∨ s = 67 ∨ s = 71 ∨ s = 73 ∨ s = 79 ∨ s = 83 := (by decide : ∀ i : Fin 84, 23 ≤ i.val →
    i.val.Prime → i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 ∨ i.val = 41 ∨ i.val = 43 ∨ i.val = 47 ∨ i.val = 53 ∨ i.val = 59 ∨ i.val = 61 ∨ i.val = 67 ∨ i.val = 71 ∨ i.val = 73 ∨ i.val = 79 ∨ i.val = 83) ⟨s,by omega⟩ hl
      (H.prime s (mem_of_mem_erase hs))
  have hlo : 18975 ≤ 75 * 11 * s := by omega
  obtain ⟨m, he, hscale⟩ := split_scale H ho h3 h25 hr hs ht lo hlo
  obtain ⟨L,hL⟩ := seed ht
  exact apply_seed H ho ha hL (H.no_gap hr lo cert) hlo hscale he

end OddWeirdEleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro n hn ho ha _ h3 hc h9 _ h7 h25 _ h11 _ h13 h17 h19
  exact OddWeirdEleven.eleven_case OddWeirdEleven.checked hn ho ha h3 hc h9 h7 h25 h11
    h13 h17 h19
