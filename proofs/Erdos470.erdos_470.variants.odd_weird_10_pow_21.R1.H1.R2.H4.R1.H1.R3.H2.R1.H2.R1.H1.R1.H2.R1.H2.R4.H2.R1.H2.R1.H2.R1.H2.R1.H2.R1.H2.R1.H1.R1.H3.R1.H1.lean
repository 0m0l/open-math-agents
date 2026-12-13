import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1
-- Credit: @para1lel

/-!
Let 17 and s be the two smallest prime factors after 3 and 5. The Euler
product forces s ≤ 43. Divisors of 75 · 17 · s give a subset-sum interval
starting at 65. Six remaining primes and a weighted product estimate give
a bound of 200 on the ratios of consecutive cofactor divisors. This lets
us extend the interval by inserting one divisor at a time, since a scaled
copy of the seed gives a lower bound for each prefix sum.

The only small gaps to exclude are 2, 10 and 14. Search the first seven
prime powers after 5. At each stage the gcd of twice the partial product
with its divisor sum must divide the excess. Every such partial product
must still be deficient. The final prime only needs two divisibility tests.
-/

namespace OddWeirdSeventeen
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

private def gaps : List ℕ := [2,10,14]

private def terminal (d a x : ℕ) : Bool :=
  let q := a / d + 1
  (a - x) % d != 0 && (a * (q + 1) - x) % (q * q) != 0

private def skip : ℕ → ℕ → ℕ
  | 0, p => p
  | j + 1, p => if Nat.gcd p 30030 = 1 then p else skip j (p + 1)

private def powers (next : ℕ → ℕ → Bool) (p tail a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, w, _ => decide (2 * 10 ^ 21 ≤ w * tail)
  | k + 1, w, b =>
    if 2 * 10 ^ 21 ≤ w * tail then true else
    let g := Nat.gcd w b
    (2 % g != 0 && 10 % g != 0 && 14 % g != 0 || next w b) && powers next p tail a k (w * p) (b * p + a)

private def rule (p k w a : ℕ) : Bool :=
  decide (2 * 10 ^ 21 ≤ w * p ^ k ∨ a * p ^ k ≤ w * (p - 1) ^ k)

private def scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, k, w, a => rule p k w a
  | j + 1, p, k, w, a =>
    if k = 1 then decide (14 < a) && (decide (w ≤ a) ||
      gaps.all (terminal (w - a) a))
    else if rule p k w a then true else
    if w ≤ a ∧ 14 < a then true else
    let q := skip 18 (p + 1)
    powers (scan j q (k - 1)) p (p ^ (k - 1)) a 9 (w * p) (a * (p + 1)) &&
      scan j q k w a

private def run : Bool := powers (scan 510 17 8) 5 (17 ^ 8) 4 14 150 124

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private lemma checked : run = true := by decide +kernel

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
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at hc
      apply hc.1.resolve_left
      intro h
      simp only [gaps, List.mem_cons, List.not_mem_nil, or_false] at hx
      have hm := Nat.mod_eq_zero_of_dvd hg
      rcases hx with rfl | rfl | rfl
      · exact h.1.1 hm
      · exact h.1.2 hm
      · exact h.2 hm
    apply ih (j + 1) h
    rw [sigma_next hp, pow_succ, mul_add a, mul_one, ← mul_assoc, ← mul_assoc]
    exact hc.2

private lemma skip_bounds {p q : ℕ} (hp : 17 ≤ p) (hq : Nat.Prime q) (hle : p ≤ q)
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
      rw [show 30030 = 2 * 3 * 5 * 7 * 11 * 13 by decide]
      simp only [hq.dvd_mul]
      have hn : ∀ i : ℕ, 0 < i → i < 17 → ¬ p ∣ i := by
        intro i hi hi' hd
        exact (Nat.le_of_dvd hi hd).not_gt (by omega)
      simp [hn 2, hn 3, hn 5, hn 7, hn 11, hn 13]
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

private lemma scan_sound {j : ℕ} (hc : scan j p k w a = true) (S : State n T w a x)
    (hk : T.card = k) (hk' : 0 < k) (hp : 17 ≤ p) (hl : ∀ q ∈ T, p ≤ q)
    (hx : x ∈ gaps) : False := by
  have vb : ∀ v ∈ gaps, 0 < v ∧ v ≤ 14 := by decide
  obtain ⟨xpos,xle⟩ := vb x hx
  induction j generalizing T p k w a with
  | zero =>
    subst k
    rw [scan, rule, decide_eq_true_eq] at hc
    exact hc.elim (S.cost hl).not_ge (envelope (by omega) hl (S.euler (by omega))).not_ge
  | succ j ih =>
    subst k
    rw [scan] at hc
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
    have hd : ¬ (w ≤ a ∧ 14 < a) := fun h => (S.deficient hk' (by omega)).not_ge h.1
    rw [if_neg ht, if_neg hr, if_neg hd, Bool.and_eq_true] at hc
    have skips : ∀ q ∈ T, p + 1 ≤ q → 17 ≤ skip 18 (p+1) ∧ skip 18 (p+1) ≤ q := by
      intro q hq hle
      obtain ⟨h1,h2⟩ := skip_bounds (by omega) (S.prime q hq) hle 18
      exact ⟨by omega,h2⟩
    have hslo : 17 ≤ skip 18 (p+1) := by
      obtain ⟨q,hq⟩ := card_pos.mp hk'
      have hn : (T.erase q).Nonempty := by rw [← card_pos, card_erase_of_mem hq]; omega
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
      refine ih (powers_sound (S.prime p h) hb hx hs.common 9 1 (S.pos p h) ?_) hs
        (card_erase_of_mem h) (by omega) hslo (fun q hq => (skips q (mem_of_mem_erase hq)
          (raise_min hle (notMem_erase _ _) q hq)).2)
      rw [sigma_prime (S.prime p h), pow_one]
      exact hpow
    exact ih hc.2 S rfl hk' hslo (fun q hq => (skips q hq (raise_min hl h q hq)).2)

/-- For choosing the seed, only the Euler product matters. Here w and a
accumulate the factors q-1 and q of the primes used so far. -/
private def exclude (L : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, k, w, a => decide (a * p^k ≤ w * (p-1)^k)
  | j + 1, p, k, w, a =>
    if a * p^k ≤ w * (p-1)^k then true else if k = 0 then false else
    exclude L j (p+1) k w a &&
      (if p.Prime ∧ p ∉ L then exclude L j (p+1) (k-1) (w*(p-1)) (a*p) else true)

private lemma exclude_sound {j : ℕ} {L : List ℕ} (hc : exclude L j p k w a = true)
    (hk : T.card = k) (hp : 2 ≤ p) (hl : ∀ q ∈ T, p ≤ q)
    (hL : ∀ q ∈ T, Nat.Prime q ∧ q ∉ L)
    (he : w * (∏ q ∈ T, (q - 1)) < a * (∏ q ∈ T, q)) : False := by
  induction j generalizing T p k w a with
  | zero =>
    subst k
    exact (envelope hp hl he).not_ge (of_decide_eq_true hc)
  | succ j ih =>
    subst k
    rw [exclude, if_neg (envelope hp hl he).not_ge] at hc
    by_cases ht : T.card = 0
    · simp [ht] at hc
    rw [if_neg ht, Bool.and_eq_true] at hc
    by_cases h : p ∈ T
    · rw [if_pos (hL p h)] at hc
      refine ih hc.2 (card_erase_of_mem h) (by omega)
        (raise_min (fun q hq => hl q (mem_of_mem_erase hq)) (notMem_erase _ _))
        (fun q hq => hL q (mem_of_mem_erase hq)) ?_
      rw [mul_assoc w, mul_assoc a, mul_prod_erase _ (fun q => q - 1) h,
        mul_prod_erase _ (fun q => q) h]
      exact he
    exact ih hc.1 rfl (by omega) (raise_min hl h) hL he

private structure Support (n : ℕ) (T : Finset ℕ) (e : ℕ) : Prop where
  size : n < 10 ^ 21
  abundant : 2 * n < sigma 1 n
  card : T.card = 8
  elow : 2 ≤ e
  prime : ∀ q ∈ T, Nat.Prime q
  lo : ∀ q ∈ T, 17 ≤ q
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
    (h7 : ¬ 7 ∣ n) (h25 : 25 ∣ n)
    (hmid : ¬ 11 ∣ n ∧ ¬ 13 ∣ n) :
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
    have small : ∀ i : Fin 17, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨
        i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide
    have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 :=
      small ⟨q, hl⟩ hp
    rcases hmid with ⟨h11,h13⟩
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ho.not_two_dvd_nat hd
    · exact hne3 rfl
    · exact hne5 rfl
    · exact h7 hd
    · exact h11 hd
    · exact h13 hd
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

private lemma Support.second (H : Support n T e) :
    19 ∈ T ∨ 23 ∈ T ∨ 29 ∈ T ∨ 31 ∈ T ∨ 37 ∈ T ∨ 41 ∈ T ∨ 43 ∈ T := by
  by_contra! h
  have he : exclude [19,23,29,31,37,41,43] 90 17 8 6 5 = true := by decide +kernel
  refine exclude_sound he H.card (by decide) H.lo (fun q hq => ⟨H.prime q hq, ?_⟩) H.euler
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact h.1 hq
  · exact h.2.1 hq
  · exact h.2.2.1 hq
  · exact h.2.2.2.1 hq
  · exact h.2.2.2.2.1 hq
  · exact h.2.2.2.2.2.1 hq
  · exact h.2.2.2.2.2.2 hq

private lemma Support.no_gap (H : Support n T e) (cert : run = true) :
    sigma 1 n - 2 * n ∉ gaps := by
  intro hx
  have hc := H.state.cost H.lo
  rw [H.card] at hc
  refine scan_sound (j := 510) (powers_sound (w := 6) (a := 4) (by decide : Nat.Prime 5) hc
    hx H.state.common 14 2 H.elow ?_) H.state H.card (by decide) (by decide) H.lo hx
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  norm_num [sum_range_succ]
  exact cert

private lemma Support.spare (H : Support n T e) {r s : ℕ}
    (hr : r ∈ T) (hs : s ∈ T.erase r) :
    ∃ a ∈ (T.erase r).erase s, a ≤ 200 := by
  let S := (T.erase r).erase s
  have hc : S.card = 6 := by
    unfold S
    rw [card_erase_of_mem hs, card_erase_of_mem hr, H.card]
  by_contra! h
  have hbound : (∏ q ∈ S, q) * 200 ^ 6 ≤ (∏ q ∈ S, (q - 1)) * 201 ^ 6 := by
    rw [← hc, ← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have := h q hq
    omega
  have hratio (q : ℕ) (hq : q ∈ T) : q * 16 ≤ (q - 1) * 17 := by
    have := H.lo q hq
    omega
  have H' := Nat.mul_le_mul (hratio r hr) (Nat.mul_le_mul (hratio s (mem_of_mem_erase hs)) hbound)
  have h1 : (∏ q ∈ T, q) * (16 * (16 * 200 ^ 6)) ≤
      (∏ q ∈ T, (q - 1)) * (17 * (17 * 201 ^ 6)) := by
    rw [← mul_prod_erase T (fun q => q) hr, ← mul_prod_erase (T.erase r) (fun q => q) hs,
        ← mul_prod_erase T (fun q => q - 1) hr, ← mul_prod_erase (T.erase r) (fun q => q - 1) hs]
    unfold S at H'
    simpa only [mul_assoc, mul_left_comm, mul_comm] using H'
  have h2 : 6 * (∏ q ∈ T, (q - 1)) < 5 * (∏ q ∈ T, q) := by
    exact H.euler
  norm_num at h1
  omega

private lemma first_crossing {a p : ℕ} (ha : 23 ≤ a) (ha' : a ≤ 200)
    (hp : a < p) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q ≤ 2000) (h : p ≤ 200 * (a * ∏ q ∈ S, q)) :
    ∃ z, z ∣ (a * ∏ q ∈ S, q) ∧ z < p ∧ p ≤ 200 * z := by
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
  size : m < 42 * 10 ^ 15
  sub : S ⊆ m.primeFactors
  card : S.card = 6
  lo : ∀ q ∈ S, 23 ≤ q
  spare : ∃ a ∈ S, a ≤ 200

private def weighted (p q : ℕ) := q * if q < p ∧ q ≤ 2000 then q else 1

private lemma weighted_step {p r s b k : ℕ} (hp : 2000 < p) (hr : r ≤ 43) (hs : s ≤ 44)
    (hnext : ∀ i : Fin 44, i.val.Prime → r < i.val → s ≤ i.val)
    (ih : ∀ U : Finset ℕ, k ≤ U.card → (∀ q ∈ U, Nat.Prime q ∧ s ≤ q) →
      b ≤ ∏ q ∈ U, weighted p q) (U : Finset ℕ) (hc : k + 1 ≤ U.card)
    (hu : ∀ q ∈ U, Nat.Prime q ∧ r ≤ q) : r ^ 2 * b ≤ ∏ q ∈ U, weighted p q := by
  have hne : U.Nonempty := card_pos.mp (by omega)
  let a := U.min' hne
  have ha : a ∈ U := U.min'_mem hne
  rw [← mul_prod_erase _ _ ha]
  apply Nat.mul_le_mul
  · have h := (hu a ha).2
    unfold weighted
    split
    · rw [pow_two]; exact Nat.mul_le_mul h h
    · have := Nat.pow_le_pow_left hr 2
      omega
  apply ih _ (by rw [card_erase_of_mem ha]; omega)
  intro q hq
  obtain ⟨hqa,hq'⟩ := mem_erase.mp hq
  have hpr := (hu q hq').1
  refine ⟨hpr,?_⟩
  have hle : a ≤ q := U.min'_le q hq'
  have hmin := (hu a ha).2
  by_cases h : q < 44
  · exact hnext ⟨q,h⟩ hpr (show r < q by omega)
  omega

private lemma weighted_five {p : ℕ} (hp : 2000 < p) (U : Finset ℕ) (hc : 5 ≤ U.card)
    (hu : ∀ q ∈ U, Nat.Prime q ∧ 23 ≤ q) :
    23^2 * (29^2 * (31^2 * (37^2 * (41^2 * 1)))) ≤ ∏ q ∈ U, weighted p q := by
  refine weighted_step (s := 29) hp (by decide) (by decide) (by decide) ?_ U hc hu
  refine weighted_step (s := 31) hp (by decide) (by decide) (by decide) ?_
  refine weighted_step (s := 37) hp (by decide) (by decide) (by decide) ?_
  refine weighted_step (s := 41) hp (by decide) (by decide) (by decide) ?_
  refine weighted_step (s := 43) hp (by decide) (by decide) (by decide) ?_
  intro V _ hv
  change 0 < ∏ q ∈ V, weighted p q
  apply prod_pos
  intro q hq
  have := (hv q hq).2
  unfold weighted
  split <;> exact Nat.mul_pos (by omega) (by omega)

/-- At least five other primes contribute either their square or a
factor above 2000. Distinctness lets us use 23, 29, 31, 37, 41. -/
private lemma Scales.bound {m p : ℕ} {S : Finset ℕ} (H : Scales m S)
    (hp : p ∈ m.primeFactors) (hl : 200 < p) :
    p ≤ 200 * ∏ q ∈ S.filter (fun q => q < p ∧ q ≤ 2000), q := by
  let U := S.filter (fun q => q < p ∧ q ≤ 2000)
  obtain ⟨a, ha, ha'⟩ := H.spare
  have hmem : a ∈ U := mem_filter.mpr ⟨ha, by omega, by omega⟩
  by_cases hsmall : p ≤ 2000
  · have hprod : 0 < ∏ q ∈ U, q := prod_pos fun q h =>
      (Nat.mem_primeFactors.mp (H.sub (mem_filter.mp h).1)).1.pos
    have hle := Nat.le_of_dvd hprod (dvd_prod_of_mem (fun q : ℕ => q) hmem)
    have := H.lo a ha
    change p ≤ 200 * (∏ q ∈ U, q)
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
  have hprod : p * (23^2 * (29^2 * (31^2 * (37^2 * (41^2 * 1))))) ≤ 42 * 10 ^ 15 * P := by
    refine (Nat.mul_le_mul_left p ht).trans ?_
    unfold weighted
    rw [prod_mul_distrib, ← prod_filter, hU, ← mul_assoc]
    exact Nat.mul_le_mul_right P ((Nat.le_of_dvd H.pos hd).trans H.size.le)
  change p ≤ 200 * P
  norm_num at hprod
  omega

private lemma Scales.previous {m t : ℕ} {S : Finset ℕ} (H : Scales m S)
    (ht : t ∣ m) (ht' : 1 < t) : ∃ s, s ∣ m ∧ s < t ∧ t ≤ 200 * s := by
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpt : p ∣ t := Nat.minFac_dvd _
  obtain ⟨u, hu⟩ := hpt
  have hu' : 0 < u := Nat.pos_of_ne_zero fun he => by rw [he, mul_zero] at hu; omega
  by_cases h : p ≤ 200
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
  have hb : p ≤ 200 * ∏ q ∈ U, q := H.bound hpm (by omega)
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
private lemma Scales.choose {m d : ℕ} {S : Finset ℕ} (H : Scales m S)
    (hlo : 95 < d) (hhi : d ≤ 19000 * m) : ∃ t, t ∣ m ∧ 95 * t < d ∧ d ≤ 19000 * t := by
  have hex : ∃ t : ℕ, t ∣ m ∧ d ≤ 19000 * t := ⟨m, dvd_refl _, hhi⟩
  let t := Nat.find hex
  obtain ⟨ht, ht'⟩ := Nat.find_spec hex
  refine ⟨t, ht, ?_, ht'⟩
  have hpos : 0 < t := Nat.pos_of_dvd_of_pos ht H.pos
  by_cases h1 : t = 1
  · omega
  obtain ⟨s, hs, hst, hts⟩ := H.previous (t := t) ht (by omega)
  have h : ¬ d ≤ 19000 * s := fun h => hst.not_ge (Nat.find_min' hex ⟨hs, h⟩)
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

private def initial (L : List ℕ) := L.filter (· ≤ 95)

private def seed_ok (N : ℕ) (L : List ℕ) : Prop :=
  (initial L).Nodup ∧ (∀ q ∈ L, q ∣ N) ∧
  300 ≤ (∑ q ∈ (initial L).toFinset, q) ∧
  (bits (initial L) >>> 65) % 2 ^ ((∑ q ∈ (initial L).toFinset, q) - 129) =
    2 ^ ((∑ q ∈ (initial L).toFinset, q) - 129) - 1 ∧
  (∀ x : Fin 65, x.val % 4 = 2 → x.val ∉ gaps →
    (bits (initial L)).testBit x.val = true) ∧
  19000 + 130 ≤ (∑ q ∈ L.toFinset, q) ∧
  ∀ q ∈ L, 95 < q → q + 130 ≤ (∑ a ∈ L.toFinset.filter (· < q), a)

private instance (N : ℕ) (L : List ℕ) : Decidable (seed_ok N L) := by
  unfold seed_ok; infer_instance

private lemma seeds {s : ℕ} (hs : s = 19 ∨ s = 23 ∨ s = 29 ∨ s = 31 ∨ s = 37 ∨ s = 41 ∨ s = 43) :
    ∃ L, seed_ok (75 * 17 * s) L := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[1, 3, 5, 15, 17, 19, 25, 51, 57, 75, 85, 95, 255,
            285, 323, 425, 475, 969, 1275, 1425, 1615, 4845, 8075], by decide +kernel⟩
  · exact ⟨[1, 3, 5, 15, 17, 23, 25, 51, 69, 75, 85, 115, 255,
            345, 391, 425, 575, 1173, 1275, 1725, 1955, 5865, 9775], by decide +kernel⟩
  · exact ⟨[1, 3, 5, 15, 17, 25, 29, 51, 75, 85, 87, 145, 255,
            425, 435, 493, 725, 1275, 1479, 2175, 2465, 7395, 12325], by decide +kernel⟩
  · exact ⟨[1, 3, 5, 15, 17, 25, 31, 51, 75, 85, 93, 155, 255,
            425, 465, 527, 775, 1275, 1581, 2325, 2635, 7905, 13175], by decide +kernel⟩
  · exact ⟨[1, 3, 5, 15, 17, 25, 37, 51, 75, 85, 111, 185, 255,
            425, 555, 629, 925, 1275, 1887, 2775, 3145, 9435, 15725], by decide +kernel⟩
  · exact ⟨[1, 3, 5, 15, 17, 25, 41, 51, 75, 85, 123, 205, 255,
            425, 615, 697, 1025, 1275, 2091, 3075, 3485, 10455, 17425], by decide +kernel⟩
  · exact ⟨[1, 3, 5, 15, 17, 25, 43, 51, 75, 85, 129, 215, 255,
            425, 645, 731, 1075, 1275, 2193, 3225, 3655, 10965, 18275], by decide +kernel⟩

private lemma seed_sums {N : ℕ} {L : List ℕ} (h : seed_ok N L) {x : ℕ}
    (hx : x + 65 ≤ ∑ a ∈ (initial L).toFinset, a)
    (hl : 65 ≤ x ∨ (x % 4 = 2 ∧ x ∉ gaps)) :
    ∃ W ⊆ (initial L).toFinset, ∑ a ∈ W, a = x := by
  apply sum_of_bit h.1
  by_cases he : 65 ≤ x
  · exact bit_interval h.2.2.2.1 he (by omega)
  obtain ⟨hm, hd⟩ := hl.resolve_left he
  exact h.2.2.2.2.1 ⟨x, by omega⟩ hm hd

private lemma seed_prefix {N t d : ℕ} {L : List ℕ} (h : seed_ok N L)
    (ht : 0 < t) (hl : 95 * t < d) (hh : d ≤ 19000 * t) :
    d + 130 ≤ ∑ q ∈ (L.toFinset.filter (fun q => q * t < d)).image (· * t), q := by
  rw [sum_image (fun a _ b _ he => Nat.eq_of_mul_eq_mul_right ht he), ← sum_mul]
  let R := L.toFinset.filter (fun q => d ≤ q * t)
  by_cases hR : R.Nonempty
  · let k := R.min' hR
    obtain ⟨hk, hk'⟩ := mem_filter.mp (R.min'_mem hR)
    have hkl : 95 < k := Nat.lt_of_mul_lt_mul_right (hl.trans_le hk')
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
  exact le_trans (by omega) (Nat.mul_le_mul_right t h.2.2.2.2.2.1)

/-- Remove the largest noninitial entry. If it exceeds 95 the prefix
bound guarantees that the interval and its translate overlap. Otherwise
the initial entries alone suffice. -/
private lemma extend_sums {N : ℕ} {L : List ℕ} (h : seed_ok N L) (S : Finset ℕ)
    (hs : (initial L).toFinset ⊆ S)
    (hp : ∀ q ∈ S, 95 < q → q + 130 ≤ ∑ a ∈ S.filter (· < q), a)
    (x : ℕ) (hl : 65 ≤ x) (hh : x + 65 ≤ ∑ a ∈ S, a) :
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
      have hprefix : ∀ a ∈ S, 95 < a → a ≤ q → S.filter (· < a) ⊆ S.erase q := by
        intro a _ _ ha b hb
        exact mem_erase.mpr ⟨((mem_filter.mp hb).2.trans_le ha).ne, (mem_filter.mp hb).1⟩
      have htotal : q + 130 ≤ ∑ a ∈ S.erase q, a := by
        by_cases hbig : 95 < q
        · exact (hp q hqS hbig).trans (sum_le_sum_of_subset (hprefix q hqS hbig le_rfl))
        exact le_trans (by omega) (h.2.2.1.trans (sum_le_sum_of_subset hsub))
      have hstep : ∀ a ∈ S.erase q, 95 < a → a + 130 ≤ ∑ b ∈ (S.erase q).filter (· < a), b := by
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
      by_cases hfit : x + 65 ≤ ∑ a ∈ S.erase q, a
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
    (h : seed_ok N L) (hl : 24225 ≤ N) (hh : N ≤ 54825) (hm : Scales m S)
    (ho : Odd n) (he : n = N * m) (hx : x + 65 ≤ ∑ a ∈ n.properDivisors, a)
    (hmod : x % 4 = 2) (hd : x ∉ gaps) :
    ∃ W ⊆ n.properDivisors, ∑ a ∈ W, a = x := by
  have hn : 24225 ≤ n := hl.trans (he.symm ▸ Nat.le_mul_of_pos_right N hm.pos)
  have hsub : (initial L).toFinset ⊆ n.properDivisors := by
    intro q hq
    obtain ⟨hq',hle⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    have hle' : q ≤ 95 := of_decide_eq_true hle
    exact Nat.mem_properDivisors.mpr ⟨(h.2.1 q hq').trans ⟨m, he⟩, by omega⟩
  by_cases hg : 65 ≤ x
  · refine extend_sums h _ hsub ?_ x hg hx
    intro d hd hd'
    obtain ⟨hdvd,hlt⟩ := Nat.mem_properDivisors.mp hd
    have hhi : d ≤ 19000 * m := by
      obtain ⟨k,hk⟩ := hdvd
      have hk' : 1 < k := by
        by_contra! hle
        exact hlt.not_ge (hk.le.trans ((Nat.mul_le_mul_left d hle).trans_eq (mul_one _)))
      have hk3 : 3 ≤ k := by
        by_contra! h
        have h2 : k = 2 := by omega
        exact ho.not_two_dvd_nat ⟨d, hk.trans (by rw [h2, mul_comm])⟩
      have : d * 3 ≤ n := (Nat.mul_le_mul_left d hk3).trans hk.ge
      have hn' := he.le.trans (Nat.mul_le_mul_right m hh)
      omega
    obtain ⟨t,ht,htl,hth⟩ := hm.choose hd' hhi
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
    (hlo : 24225 ≤ N) (hhi : N ≤ 54825) (scales : Scales m S) (he : n = N * m) :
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
  have hxle : x + 65 ≤ ∑ a ∈ n.properDivisors, a := by
    unfold x
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    clear * - ha hn'
    omega
  obtain ⟨W,hw,hw'⟩ := divisor_sums hL hlo hhi scales ho he hxle hx hg
  refine ⟨ho.pos, n.properDivisors \ W, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hw
  unfold x at hw'
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hw'
  unfold Nat.Abundant at ha
  clear * - ha hdiff hw'
  omega


private lemma split_scale {s : ℕ} (H : Support n T e) (ho : Odd n) (h3 : 3 ∣ n) (h25 : 25 ∣ n)
    (hr : 17 ∈ T) (hs : s ∈ T.erase 17) (ht : s = 19 ∨ s = 23 ∨ s = 29 ∨ s = 31 ∨ s = 37 ∨ s = 41 ∨ s = 43)
    (h19 : s = 19 ∨ 19 ∉ T)
    (hlo : 24225 ≤ 75 * 17 * s) :
    ∃ m, n = 75 * 17 * s * m ∧ Scales m ((T.erase 17).erase s) := by
  have hpS := mem_of_mem_erase hs
  have hcop : Nat.Coprime (75 * 17) s := by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h75 := (by decide : Nat.Coprime 3 25).mul_dvd_of_dvd_of_dvd h3 h25
  have hN : 75 * 17 * s ∣ n := hcop.mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 75 17).mul_dvd_of_dvd_of_dvd h75 (H.factor hr)) (H.factor hpS)
  obtain ⟨m,he⟩ := hN
  have hm : 0 < m := Nat.pos_of_dvd_of_pos
    (show m ∣ n from ⟨75 * 17 * s, he.trans (mul_comm _ _)⟩) ho.pos
  have hmin : ∀ q ∈ (T.erase 17).erase s, 23 ≤ q := by
    intro q hq
    obtain ⟨hqs,hq19⟩ := mem_erase.mp hq
    obtain ⟨hqr,hqT⟩ := mem_erase.mp hq19
    have hp := H.prime q hqT
    have hl := H.lo q hqT
    by_contra! hm'
    have hj := (by decide : ∀ k : Fin 23, k.val.Prime → 17 ≤ k.val → k.val = 17 ∨ k.val = 19)
      ⟨q,hm'⟩ hp hl
    have h : q = 19 := hj.resolve_left hqr
    rcases h19 with rfl | h19
    · exact hqs h
    · exact h19 (h ▸ hqT)
  refine ⟨m, he, hm, ?_, ?_, ?_, hmin, H.spare hr hs⟩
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
    have hqn : ¬ q ∣ 75 * 17 * s := by
      rw [show 75 = 3 * 25 by decide, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hp (H.prime 17 hr), Nat.prime_dvd_prime_iff_eq hp (H.prime s hpS)]
      exact fun h => h.elim (fun h => h.elim (fun h => h.elim hq3 hq25) hqr) hqs
    exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp (he ▸ H.factor hqT : q ∣ 75 * 17 * s * m)).resolve_left hqn,
      hm.ne'⟩
  rw [card_erase_of_mem hs, card_erase_of_mem hr, H.card]

private lemma Support.select (H : Support n T e) :
    ∃ s ∈ T.erase 17, (s = 19 ∨ s = 23 ∨ s = 29 ∨ s = 31 ∨ s = 37 ∨ s = 41 ∨ s = 43) ∧
      (s = 19 ∨ 19 ∉ T) := by
  by_cases h19 : 19 ∈ T
  · exact ⟨19, mem_erase.mpr ⟨by decide,h19⟩,.inl rfl,.inl rfl⟩
  rcases H.second.resolve_left h19 with h | h | h | h | h | h
  · exact ⟨23, mem_erase.mpr ⟨by decide,h⟩,by simp,.inr h19⟩
  · exact ⟨29, mem_erase.mpr ⟨by decide,h⟩,by simp,.inr h19⟩
  · exact ⟨31, mem_erase.mpr ⟨by decide,h⟩,by simp,.inr h19⟩
  · exact ⟨37, mem_erase.mpr ⟨by decide,h⟩,by simp,.inr h19⟩
  · exact ⟨41, mem_erase.mpr ⟨by decide,h⟩,by simp,.inr h19⟩
  · exact ⟨43, mem_erase.mpr ⟨by decide,h⟩,by simp,.inr h19⟩

/-- The statement holds without primitivity or any upper bound on the exponent of five. -/
private lemma seventeen (cert : run = true)
    (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10) (h9 : ¬ 9 ∣ n)
    (h7 : ¬ 7 ∣ n) (h25 : 25 ∣ n)
    (hmid : ¬ 11 ∣ n ∧ ¬ 13 ∣ n) (h17 : 17 ∣ n) : n.Pseudoperfect := by
  let T := (n.primeFactors.erase 3).erase 5
  have H : Support n T (n.factorization 5) := get_support hn ho ha h3 hc h9 h7 h25 hmid
  have hr : 17 ∈ T := mem_erase.mpr ⟨by decide, mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide,h17,ho.pos.ne'⟩⟩⟩
  obtain ⟨s,hs,ht,h19⟩ := H.select
  have hlo : 24225 ≤ 75 * 17 * s := by rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hhi : 75 * 17 * s ≤ 54825 := by rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨m, he, hscale⟩ := split_scale H ho h3 h25 hr hs ht h19 hlo
  obtain ⟨L,hL⟩ := seeds ht
  exact apply_seed H ho ha hL (H.no_gap cert) hlo hhi hscale he

end OddWeirdSeventeen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro n hn ho ha _ h3 hc h9 _ h7 h25 _ h11 h13 h17 _
  exact OddWeirdSeventeen.seventeen OddWeirdSeventeen.checked hn ho ha h3 hc h9 h7 h25 ⟨h11,h13⟩ h17
