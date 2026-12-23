import OMAReductions.R_oeis_a236025_R1

/-!
# Finite integer certificate for OEIS A236025 (step R1.H2)

We prove `OMA.R_oeis_a236025_R1.H2`: among all composite integers `1 < n ≤ 100000000`
satisfying `n + 1 = k * (u + r) ^ 2` and `(σ(n)) ^ 2 = (k * u ^ 2) ^ τ(n)` for positive
`k, r`, the unique solution is `n = 311903` with `k * r ^ 2 = 306456`.

Proof outline:
1. Eliminate all odd divisor counts `τ(n)` algebraically: `n`, `y = k * u ^ 2`, and `n + 1`
   would all be perfect squares, contradicting `1 < n`.
2. For even `τ(n) = 2 * m` (`m ≥ 2`), `σ(n) = y ^ m` and `(n + 1) * y` is a square.
   Using `n ≤ 100000000`, `n` has at most 8 distinct prime factors, giving uniform upper bounds
   on `σ(n) / n` (and sharper bounds for `m ∈ {2, 3, 4, 5, 6, 7}`).
3. For `m = 2` (`τ(n) = 4`), `n = p ^ 3` (`p ≤ 464`) is checked directly, `n = 2 * q` is
   eliminated modulo 3 and 4, and odd `n = p * q` is parametrized via `p + 1 = 2 * g * c ^ 2`,
   `q + 1 = 2 * g * d ^ 2` with `g = uc * ud * w ^ 2`, `c = uc * cp`, `d = ud * dp`,
   `(w * uc * ud) ^ 2 * cp * dp ≤ 6324`, and verified by kernel computation.
4. For `m = 3` (`τ(n) = 6`), `n = p ^ 5` (`p ≤ 39`) is checked directly, and `n = p ^ 2 * q`
   (`p ≤ 7071`, `y ≤ 615`) is filtered by divisibility into `lcm_{2 ≤ y ≤ 615} y ^ 3` and
   verified in the kernel.
5. For `m ≥ 4` (`4 ≤ m ≤ 29`), prime-power divisor inversion on `y ^ m` (ordered by increasing
   `σ(p ^ e)` with `d ^ 2 ≤ remS` and direct final-factor check) verifies in the kernel that
   `(n, y) = (311903, 24)` is the sole solution, yielding `k * r ^ 2 = 306456`.
-/

namespace OMAProofA236025H2

-- Section 1: Kernel-reducible arithmetic helpers and soundness

def newtonSqrtAux (x : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | fuel + 1, g =>
    if Nat.beq g 0 then 0
    else
      let g' := Nat.div (Nat.add g (Nat.div x g)) 2
      if Nat.ble g g' then g else newtonSqrtAux x fuel g'

def approxSqrt (x : ℕ) : ℕ :=
  if Nat.ble x 1 then x
  else
    let g0 :=
      if Nat.ble x 255 then 16
      else if Nat.ble x 65535 then 256
      else if Nat.ble x 16777215 then 4096
      else if Nat.ble x 4294967295 then 65536
      else if Nat.ble x 1099511627775 then 1048576
      else 268435456
    newtonSqrtAux x 14 g0

def isSq (x : ℕ) : Bool :=
  if Nat.testBit 531 (Nat.mod x 16) then
    if Nat.testBit 147 (Nat.mod x 9) then
      if Nat.testBit 19 (Nat.mod x 5) then
        if Nat.testBit 23 (Nat.mod x 7) then
          if Nat.testBit 571 (Nat.mod x 11) then
            if Nat.testBit 5659 (Nat.mod x 13) then
              if Nat.testBit 107287 (Nat.mod x 17) then
                let s := approxSqrt x
                !(Nat.ble (Nat.add (Nat.mul s s) 1) x &&
                  Nat.ble (Nat.add x 1) (Nat.mul (Nat.add s 1) (Nat.add s 1)))
              else false
            else false
          else false
        else false
      else false
    else false
  else false

def allRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, _, 0 => true
  | _ + 1, lo, 1 => f lo
  | fuel + 1, lo, len =>
    let half := Nat.div len 2
    allRange f fuel lo half && allRange f fuel (Nat.add lo half) (Nat.sub len half)

def geomSumAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | e + 1, pw, s =>
    let pw' := Nat.mul pw p
    geomSumAux p e pw' (Nat.add s pw')

def geomSum (p e : ℕ) : ℕ := geomSumAux p e 1 1

lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl
lemma nat_beq_eq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he; subst he; simp at h
  · intro hne
    cases h : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hne

lemma list_prod_map_sort (s : Finset ℕ) (r : ℕ → ℕ → Prop)
    [DecidableRel r] [IsTrans ℕ r] [Std.Antisymm r] [Std.Total r] (g : ℕ → ℕ) :
    ((s.sort r).map g).prod = ∏ x ∈ s, g x := by
  rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq s r, Multiset.map_coe, Multiset.prod_coe]

lemma coprime_of_eq_gcd_mul {a b g a' b' : ℕ} (hg : g = Nat.gcd a b) (hgpos : 0 < g)
    (ha : a = g * a') (hb : b = g * b') : Nat.Coprime a' b' := by
  have hdiv : Nat.Coprime (a / g) (b / g) := by
    rw [hg]; exact Nat.coprime_div_gcd_div_gcd (hg ▸ hgpos)
  rw [ha, hb, Nat.mul_div_cancel_left _ hgpos, Nat.mul_div_cancel_left _ hgpos] at hdiv
  exact hdiv

lemma allRange_spec (f : ℕ → Bool) :
    ∀ fuel lo len, allRange f fuel lo len = true → ∀ x, lo ≤ x → x < lo + len → f x = true
  | 0, _, _, h => by simp [allRange] at h
  | _ + 1, _, 0, _ => fun _ hx1 hx2 => by omega
  | _ + 1, lo, 1, h => fun x hx1 hx2 => by
      have : x = lo := by omega
      subst this
      simpa [allRange] using h
  | fuel + 1, lo, len + 2, h => fun x hx1 hx2 => by
      simp only [allRange, Bool.and_eq_true] at h
      have hhalf : Nat.div (len + 2) 2 = (len + 2) / 2 := rfl
      by_cases hx : x < lo + (len + 2) / 2
      · exact allRange_spec f fuel lo ((len + 2) / 2) h.1 x hx1 hx
      · exact allRange_spec f fuel (lo + (len + 2) / 2) (len + 2 - (len + 2) / 2) h.2 x
          (by omega) (by omega)

lemma sq_mod_mask {m mask s : ℕ} (hm : 0 < m)
    (h : ∀ r : Fin m, Nat.testBit mask ((r.val * r.val) % m) = true) :
    Nat.testBit mask (Nat.mod (s * s) m) = true := by
  have hmod : Nat.mod (s * s) m = ((s % m) * (s % m)) % m := by
    change (s * s) % m = ((s % m) * (s % m)) % m
    rw [Nat.mul_mod]
  rw [hmod]
  exact h ⟨s % m, Nat.mod_lt s hm⟩

lemma isSq_eq_true_of_sq {x s : ℕ} (hx : x = s * s) : isSq x = true := by
  subst hx
  have h16 : Nat.testBit 531 (Nat.mod (s * s) 16) = true :=
    sq_mod_mask (by decide) (by decide)
  have h9 : Nat.testBit 147 (Nat.mod (s * s) 9) = true :=
    sq_mod_mask (by decide) (by decide)
  have h5 : Nat.testBit 19 (Nat.mod (s * s) 5) = true :=
    sq_mod_mask (by decide) (by decide)
  have h7 : Nat.testBit 23 (Nat.mod (s * s) 7) = true :=
    sq_mod_mask (by decide) (by decide)
  have h11 : Nat.testBit 571 (Nat.mod (s * s) 11) = true :=
    sq_mod_mask (by decide) (by decide)
  have h13 : Nat.testBit 5659 (Nat.mod (s * s) 13) = true :=
    sq_mod_mask (by decide) (by decide)
  have h17 : Nat.testBit 107287 (Nat.mod (s * s) 17) = true :=
    sq_mod_mask (by decide) (by decide)
  simp only [isSq, h16, h9, h5, h7, h11, h13, h17, ↓reduceIte, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  by_contra hcon
  push Not at hcon
  have h1 : approxSqrt (s * s) * approxSqrt (s * s) + 1 ≤ s * s := by
    have ht := Bool.eq_true_of_not_eq_false hcon.1
    rw [nat_mul_eq, nat_add_eq] at ht
    exact Nat.le_of_ble_eq_true ht
  have h2 : s * s + 1 ≤ (approxSqrt (s * s) + 1) * (approxSqrt (s * s) + 1) := by
    have ht := Bool.eq_true_of_not_eq_false hcon.2
    rw [nat_add_eq, nat_add_eq, nat_mul_eq] at ht
    exact Nat.le_of_ble_eq_true ht
  have hlt : approxSqrt (s * s) < s := by
    by_contra hge
    have : s ≤ approxSqrt (s * s) := by omega
    nlinarith
  nlinarith

lemma geomSumAux_eq (p : ℕ) :
    ∀ e pw s, geomSumAux p e pw s = s + pw * ∑ i ∈ Finset.range e, p ^ (i + 1)
  | 0, pw, s => by simp [geomSumAux]
  | e + 1, pw, s => by
      simp only [geomSumAux, nat_mul_eq, nat_add_eq]
      rw [geomSumAux_eq p e (pw * p) (s + pw * p), Finset.sum_range_succ']
      have : ∑ k ∈ Finset.range e, p ^ (k + 1 + 1) = p * ∑ k ∈ Finset.range e, p ^ (k + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [this]
      ring

lemma geomSum_eq_sum (p e : ℕ) : geomSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [geomSum, geomSumAux_eq, Finset.sum_range_succ']
  simp [add_comm]

lemma geomSum_one (p : ℕ) : geomSum p 1 = p + 1 := by
  rw [geomSum_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
  omega

lemma geomSum_three (p : ℕ) : geomSum p 3 = p ^ 3 + p ^ 2 + p + 1 := by
  rw [geomSum_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
  ring

lemma geomSum_strictMono {p q e : ℕ} (he : 1 ≤ e) (hpq : p < q) :
    geomSum p e < geomSum q e := by
  rw [geomSum_eq_sum, geomSum_eq_sum]
  refine Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left hpq.le i) ?_
  exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hpq⟩

lemma geomSum_mul_sub_one (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * geomSum p e + 1 = p ^ (e + 1) := by
  rw [geomSum_eq_sum]
  induction e with
  | zero => simp; omega
  | succ e ih =>
      rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
      have h1 : p ^ (e + 1) + (p - 1) * p ^ (e + 1) = p * p ^ (e + 1) := by
        cases p with
        | zero => omega
        | succ k => simp [Nat.succ_mul]; ring
      calc
        p ^ (e + 1) + (p - 1) * p ^ (e + 1) = p * p ^ (e + 1) := h1
        _ = p ^ (e + 2) := by ring

lemma geomSum_ge_pow_two (p e : ℕ) (hp : 2 ≤ p) : 2 ^ (e + 1) - 1 ≤ geomSum p e := by
  have h1 : geomSum 2 e ≤ geomSum p e := by
    rw [geomSum_eq_sum, geomSum_eq_sum]
    exact Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left hp i
  have h2 := geomSum_mul_sub_one 2 e (by omega)
  omega

lemma sigma_prime_pow_eq_geomSum {p e : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ e) = geomSum p e := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp, geomSum_eq_sum]
  simp

lemma sigma_eq_prod_geomSum {n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.sigma 1 n = ∏ p ∈ n.primeFactors, geomSum p (n.factorization p) := by
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hn).symm
  conv_lhs => rw [hfac]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_prod (fun p => p ^ n.factorization p) n.primeFactors]
  · refine Finset.prod_congr rfl fun p hp => ?_
    exact sigma_prime_pow_eq_geomSum (Nat.prime_of_mem_primeFactors hp)
  · intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq |>.pow _ _

-- Section 2: Odd divisor counts eliminated and sigma/n bounds

lemma dvd_of_pow_two_dvd {a b : ℕ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b :=
  (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h

lemma isSquare_of_even_factorization {n : ℕ} (hn : n ≠ 0)
    (heven : ∀ p ∈ n.primeFactors, Even (n.factorization p)) : IsSquare n := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hn).symm
  conv_lhs => rw [hfac]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨j, hj⟩ := heven p hp
  rw [hj, show (j + j) / 2 = j by omega, ← pow_add]

lemma isSquare_of_coprime_mul_isSquare {a b : ℕ} (hcop : Nat.Coprime a b) (hsq : IsSquare (a * b)) :
    IsSquare a ∧ IsSquare b := by
  obtain ⟨r, hr⟩ := hsq
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by simpa using hcop
    subst hb1
    exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by simpa using hcop
      subst ha1
      exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    · have hr0 : r ≠ 0 := by
        intro h; subst h; simp only [mul_zero, mul_eq_zero] at hr
        exact ha0 (hr.resolve_right hb0)
      have hfac_eq : a.factorization + b.factorization = 2 • r.factorization := by
        rw [← Nat.factorization_mul ha0 hb0, hr, Nat.factorization_mul hr0 hr0, two_nsmul]
      have hev_a : ∀ p ∈ a.primeFactors, Even (a.factorization p) := by
        intro p hp
        have hbp : b.factorization p = 0 := by
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
          have hnpb : ¬ p ∣ b := fun hpb => hp_pr.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb))
          exact Nat.factorization_eq_zero_of_not_dvd hnpb
        have hval := congrArg (fun f : ℕ →₀ ℕ => f p) hfac_eq
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hbp, add_zero] at hval
        exact ⟨r.factorization p, by omega⟩
      have hev_b : ∀ p ∈ b.primeFactors, Even (b.factorization p) := by
        intro p hp
        have hap : a.factorization p = 0 := by
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors hp
          have hnpa : ¬ p ∣ a := fun hpa => hp_pr.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb))
          exact Nat.factorization_eq_zero_of_not_dvd hnpa
        have hval := congrArg (fun f : ℕ →₀ ℕ => f p) hfac_eq
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hap, zero_add] at hval
        exact ⟨r.factorization p, by omega⟩
      exact ⟨isSquare_of_even_factorization ha0 hev_a, isSquare_of_even_factorization hb0 hev_b⟩

lemma odd_divisors_card_false {k r u n : ℕ} (hk : 0 < k) (hr : 0 < r) (hn : 1 < n)
    (hn1 : n + 1 = k * (u + r) ^ 2)
    (hsigma : (ArithmeticFunction.sigma 1 n) ^ 2 = (k * u ^ 2) ^ n.divisors.card)
    (hodd : Odd n.divisors.card) : False := by
  have hn0 : n ≠ 0 := by omega
  set y := k * u ^ 2
  set S := ArithmeticFunction.sigma 1 n
  have hSpos : 0 < S := by
    have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn0
    rw [show S = ∑ d ∈ n.divisors, d from ArithmeticFunction.sigma_one_apply n]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, h1, by omega⟩
  have hypos : 0 < y := by
    by_contra hy0
    have hyz : y = 0 := by omega
    rw [hyz, zero_pow (by obtain ⟨j, hj⟩ := hodd; omega)] at hsigma
    nlinarith
  have hu : 0 < u := by
    by_contra hu0
    have : u = 0 := by omega
    simp [y, this] at hypos
  -- 1. n is a perfect square because n.divisors.card is odd
  have hsqn : IsSquare n := by
    rw [Nat.card_divisors hn0] at hodd
    have heven : ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
      intro p hp
      have hpodd : Odd (n.factorization p + 1) := by
        have hdvd : (n.factorization p + 1) ∣ ∏ q ∈ n.primeFactors, (n.factorization q + 1) :=
          Finset.dvd_prod_of_mem _ hp
        obtain ⟨c, hc⟩ := hdvd
        rw [hc] at hodd
        exact (Nat.odd_mul.mp hodd).1
      obtain ⟨j, hj⟩ := hpodd
      exact ⟨j, by omega⟩
    exact isSquare_of_even_factorization hn0 heven
  -- 2. y is a perfect square because S^2 = y^(2j+1)
  have hsqy : IsSquare y := by
    obtain ⟨j, hj⟩ := hodd
    rw [hj, pow_add, pow_one, mul_comm 2 j, pow_mul] at hsigma
    have hdvd : (y ^ j) ^ 2 ∣ S ^ 2 := ⟨y, by rw [hsigma, mul_comm]⟩
    obtain ⟨q, hq⟩ := dvd_of_pow_two_dvd hdvd
    have hmul : (y ^ j) ^ 2 * q ^ 2 = (y ^ j) ^ 2 * y := by
      rw [← mul_pow, ← hq, hsigma, mul_comm]
    have hyj0 : (y ^ j) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero j hypos.ne')
    have hyq : q ^ 2 = y := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hyj0) hmul
    exact ⟨q, by rw [← hyq, sq]⟩
  -- 3. n + 1 is a perfect square because (n + 1) * y = (k * u * (u + r))^2
  have hsqn1 : IsSquare (n + 1) := by
    obtain ⟨q, hq⟩ := hsqy
    have hqpos : 0 < q := by nlinarith
    have hprod : (n + 1) * q ^ 2 = (k * u * (u + r)) ^ 2 := by
      rw [sq, ← hq, hn1]; change k * (u + r) ^ 2 * (k * u ^ 2) = _; ring
    have hdvd : q ^ 2 ∣ (k * u * (u + r)) ^ 2 := ⟨n + 1, by rw [← hprod, mul_comm]⟩
    obtain ⟨b, hb⟩ := dvd_of_pow_two_dvd hdvd
    have hmul : q ^ 2 * (n + 1) = q ^ 2 * b ^ 2 := by
      rw [mul_comm, hprod, hb, mul_pow]
    have hnb : n + 1 = b ^ 2 := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    exact ⟨b, by rw [hnb, sq]⟩
  obtain ⟨a, ha⟩ := hsqn
  obtain ⟨b, hb⟩ := hsqn1
  have ha2 : 2 ≤ a := by nlinarith
  have hab : a < b := by nlinarith
  nlinarith

-- Section 3: Prime-count and sigma/n bounds

def P9 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

lemma sorted_primes_ge_P9 (L : List ℕ) (hsort : L.Pairwise (· < ·))
    (hpr : ∀ p ∈ L, p.Prime) :
    ∀ i, (hi1 : i < L.length) → (hi2 : i < 9) → P9.getD i 0 ≤ L[i] := by
  have hstep : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] := fun i j hi hj hij =>
    List.pairwise_iff_getElem.mp hsort i j hi hj hij
  have hpri : ∀ i (hi : i < L.length), (L[i]).Prime := fun i hi => hpr _ (List.getElem_mem hi)
  have h0 : ∀ (h : 0 < L.length), 2 ≤ L[0] := fun h => (hpri 0 h).two_le
  have h1 : ∀ (h : 1 < L.length), 3 ≤ L[1] := fun h => by
    have := h0 (by omega); have := hstep 0 1 (by omega) h (by omega); omega
  have h2 : ∀ (h : 2 < L.length), 5 ≤ L[2] := fun h => by
    have := h1 (by omega); have := hstep 1 2 (by omega) h (by omega); have hp := hpri 2 h
    by_contra hlt; have : L[2] = 4 := by omega
    rw [this] at hp; exact (by decide : ¬ Nat.Prime 4) hp
  have h3 : ∀ (h : 3 < L.length), 7 ≤ L[3] := fun h => by
    have := h2 (by omega); have := hstep 2 3 (by omega) h (by omega); have hp := hpri 3 h
    by_contra hlt; have : L[3] = 6 := by omega
    rw [this] at hp; exact (by decide : ¬ Nat.Prime 6) hp
  have h4 : ∀ (h : 4 < L.length), 11 ≤ L[4] := fun h => by
    have := h3 (by omega); have := hstep 3 4 (by omega) h (by omega); have hp := hpri 4 h
    by_contra hlt
    have hcases : L[4] = 8 ∨ L[4] = 9 ∨ L[4] = 10 := by omega
    rcases hcases with he | he | he <;> rw [he] at hp
    · exact (by decide : ¬ Nat.Prime 8) hp
    · exact (by decide : ¬ Nat.Prime 9) hp
    · exact (by decide : ¬ Nat.Prime 10) hp
  have h5 : ∀ (h : 5 < L.length), 13 ≤ L[5] := fun h => by
    have := h4 (by omega); have := hstep 4 5 (by omega) h (by omega); have hp := hpri 5 h
    by_contra hlt; have : L[5] = 12 := by omega
    rw [this] at hp; exact (by decide : ¬ Nat.Prime 12) hp
  have h6 : ∀ (h : 6 < L.length), 17 ≤ L[6] := fun h => by
    have := h5 (by omega); have := hstep 5 6 (by omega) h (by omega); have hp := hpri 6 h
    by_contra hlt
    have hcases : L[6] = 14 ∨ L[6] = 15 ∨ L[6] = 16 := by omega
    rcases hcases with he | he | he <;> rw [he] at hp
    · exact (by decide : ¬ Nat.Prime 14) hp
    · exact (by decide : ¬ Nat.Prime 15) hp
    · exact (by decide : ¬ Nat.Prime 16) hp
  have h7 : ∀ (h : 7 < L.length), 19 ≤ L[7] := fun h => by
    have := h6 (by omega); have := hstep 6 7 (by omega) h (by omega); have hp := hpri 7 h
    by_contra hlt; have : L[7] = 18 := by omega
    rw [this] at hp; exact (by decide : ¬ Nat.Prime 18) hp
  have h8 : ∀ (h : 8 < L.length), 23 ≤ L[8] := fun h => by
    have := h7 (by omega); have := hstep 7 8 (by omega) h (by omega); have hp := hpri 8 h
    by_contra hlt
    have hcases : L[8] = 20 ∨ L[8] = 21 ∨ L[8] = 22 := by omega
    rcases hcases with he | he | he <;> rw [he] at hp
    · exact (by decide : ¬ Nat.Prime 20) hp
    · exact (by decide : ¬ Nat.Prime 21) hp
    · exact (by decide : ¬ Nat.Prime 22) hp
  intro i hi1 hi2
  match i with
  | 0 => exact h0 hi1
  | 1 => exact h1 hi1
  | 2 => exact h2 hi1
  | 3 => exact h3 hi1
  | 4 => exact h4 hi1
  | 5 => exact h5 hi1
  | 6 => exact h6 hi1
  | 7 => exact h7 hi1
  | 8 => exact h8 hi1

lemma list_prod_ratio_le :
    ∀ (A B : List ℕ) (hlen : A.length = B.length),
      (∀ i (h : i < A.length), 2 ≤ A[i] ∧ A[i] ≤ B[i]'(hlen ▸ h)) →
      B.prod * (A.map (· - 1)).prod ≤ A.prod * (B.map (· - 1)).prod
  | [], [], _, _ => by simp
  | a :: as, b :: bs, hlen, hle => by
      have hlen' : as.length = bs.length := by simpa using hlen
      have h0 := hle 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      have hrest := list_prod_ratio_le as bs hlen' fun i hi => by
        have h' := hle (i + 1) (by simp; omega)
        simpa only [List.getElem_cons_succ] using h'
      have hab : b * (a - 1) ≤ a * (b - 1) := by
        obtain ⟨ha2, hle0⟩ := h0
        zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
        nlinarith
      simp only [List.prod_cons, List.map_cons]
      calc
        b * bs.prod * ((a - 1) * (as.map (· - 1)).prod)
            = (b * (a - 1)) * (bs.prod * (as.map (· - 1)).prod) := by ring
        _ ≤ (a * (b - 1)) * (as.prod * (bs.map (· - 1)).prod) := Nat.mul_le_mul hab hrest
        _ = a * as.prod * ((b - 1) * (bs.map (· - 1)).prod) := by ring

lemma primeFactors_sort_strict {n : ℕ} :
    (n.primeFactors.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort n.primeFactors (· ≤ ·)
  have hnd := Finset.sort_nodup n.primeFactors (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) fun heq => (ne_of_lt hij) (hnd.getElem_inj_iff.mp heq)

lemma primeFactors_card_le_eight {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 100000000) :
    n.primeFactors.card ≤ 8 := by
  by_contra hgt
  set L := n.primeFactors.sort (· ≤ ·)
  have hlen : 9 ≤ L.length := by
    have : L.length = n.primeFactors.card := Finset.length_sort (· ≤ ·)
    omega
  have hsort : L.Pairwise (· < ·) := primeFactors_sort_strict
  have hpr : ∀ p ∈ L, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hge := sorted_primes_ge_P9 L hsort hpr
  have hprod_le_n : L.prod ≤ n := by
    have h1 : L.prod = ∏ p ∈ n.primeFactors, p := by
      simpa [L] using list_prod_map_sort n.primeFactors (· ≤ ·) id
    rw [h1]
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)).symm
    conv_rhs => rw [hfac]
    exact Finset.prod_le_prod' fun p hp =>
      Nat.le_self_pow ((Nat.mem_primeFactors.mp hp).2.1 |> fun _ =>
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) (by omega)
          (Nat.dvd_of_mem_primeFactors hp) |>.ne') p
  have htake : (L.take 9).prod ≤ L.prod := by
    conv_rhs => rw [← List.take_append_drop 9 L, List.prod_append]
    have hpos : 1 ≤ (L.drop 9).prod := by
      refine List.one_le_prod_of_one_le fun x hx => ?_
      exact (hpr x (List.mem_of_mem_drop hx)).one_lt.le
    exact Nat.le_mul_of_pos_right _ hpos
  have h9 : 223092870 ≤ (L.take 9).prod := by
    have hL9 : L.take 9 = [L[0], L[1], L[2], L[3], L[4], L[5], L[6], L[7], L[8]] := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      simp only [List.getElem_take]
      have : i < 9 := by simpa using h2
      interval_cases i <;> rfl
    rw [hL9]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    have c0 := hge 0 (by omega) (by omega)
    have c1 := hge 1 (by omega) (by omega)
    have c2 := hge 2 (by omega) (by omega)
    have c3 := hge 3 (by omega) (by omega)
    have c4 := hge 4 (by omega) (by omega)
    have c5 := hge 5 (by omega) (by omega)
    have c6 := hge 6 (by omega) (by omega)
    have c7 := hge 7 (by omega) (by omega)
    have c8 := hge 8 (by omega) (by omega)
    simp only [P9, List.getD_cons_zero, List.getD_cons_succ] at c0 c1 c2 c3 c4 c5 c6 c7 c8
    have m01 := Nat.mul_le_mul c0 c1
    have m23 := Nat.mul_le_mul c2 c3
    have m45 := Nat.mul_le_mul c4 c5
    have m67 := Nat.mul_le_mul c6 c7
    have m03 := Nat.mul_le_mul m01 m23
    have m47 := Nat.mul_le_mul m45 m67
    have m07 := Nat.mul_le_mul m03 m47
    have m08 := Nat.mul_le_mul m07 c8
    linarith
  omega

lemma sigma_mul_bound_of_card_le {n K num den : ℕ} (hn : 1 < n) (hden : 0 < den)
    (hK8 : K ≤ 8) (hcard : n.primeFactors.card ≤ K)
    (hrat : (P9.take K).prod * den ≤ num * ((P9.take K).map (· - 1)).prod) :
    den * ArithmeticFunction.sigma 1 n < num * n := by
  have hn0 : n ≠ 0 := by omega
  set L := n.primeFactors.sort (· ≤ ·)
  have hlen : L.length = n.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hsort : L.Pairwise (· < ·) := primeFactors_sort_strict
  have hpr : ∀ p ∈ L, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hLne : L ≠ [] := by
    intro hemp
    have h0 : n.primeFactors.card = 0 := by rw [← hlen, hemp]; rfl
    have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hex := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    obtain ⟨p, hp, hpd⟩ := hex
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩
    rw [hpf] at hmem
    exact Finset.notMem_empty p hmem
  -- Step 1: S * prod(p-1) < n * prod(p)
  have hstep1 : ArithmeticFunction.sigma 1 n * (L.map (· - 1)).prod < n * L.prod := by
    have hS : ArithmeticFunction.sigma 1 n = (L.map (fun p => geomSum p (n.factorization p))).prod :=
      (sigma_eq_prod_geomSum hn0).trans
        (list_prod_map_sort n.primeFactors (· ≤ ·) (fun p => geomSum p (n.factorization p))).symm
    have hN : n = (L.map (fun p => p ^ n.factorization p)).prod := by
      have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hn0).symm
      exact hfac.trans
        (list_prod_map_sort n.primeFactors (· ≤ ·) (fun p => p ^ n.factorization p)).symm
    conv_lhs => rw [hS]
    conv_rhs => rw [hN]
    have haux : ∀ M : List ℕ, M ≠ [] → (∀ p ∈ M, p.Prime) →
        (M.map (fun p => geomSum p (n.factorization p))).prod * (M.map (· - 1)).prod <
        (M.map (fun p => p ^ n.factorization p)).prod * M.prod := by
      intro M hMne hMpr
      induction M with
      | nil => exact (hMne rfl).elim
      | cons p rest ih =>
          have hp := hMpr p (by simp)
          have h1 : geomSum p (n.factorization p) * (p - 1) < p ^ n.factorization p * p := by
            have := geomSum_mul_sub_one p (n.factorization p) hp.one_lt.le
            rw [pow_succ] at this
            linarith
          cases rest with
          | nil => simpa using h1
          | cons q qs =>
              have h2 := ih (by simp) fun x hx => hMpr x (by simp [hx])
              simp only [List.map_cons, List.prod_cons]
              calc
                geomSum p (n.factorization p) * ((q :: qs).map (fun r => geomSum r (n.factorization r))).prod *
                  ((p - 1) * ((q :: qs).map (· - 1)).prod)
                    = (geomSum p (n.factorization p) * (p - 1)) *
                      (((q :: qs).map (fun r => geomSum r (n.factorization r))).prod *
                        ((q :: qs).map (· - 1)).prod) := by ring
                _ < (p ^ n.factorization p * p) *
                      (((q :: qs).map (fun r => r ^ n.factorization r)).prod * (q :: qs).prod) :=
                    Nat.mul_lt_mul_of_lt_of_lt h1 h2
                _ = p ^ n.factorization p * ((q :: qs).map (fun r => r ^ n.factorization r)).prod *
                      (p * (q :: qs).prod) := by ring
    exact haux L hLne hpr
  -- Step 2: L.prod * prod(P9.take k - 1) <= prod(P9.take k) * prod(L - 1)
  have hge := sorted_primes_ge_P9 L hsort hpr
  have hratio1 : L.prod * ((P9.take L.length).map (· - 1)).prod ≤
      (P9.take L.length).prod * (L.map (· - 1)).prod := by
    refine list_prod_ratio_le (P9.take L.length) L (by simp [P9]; omega) fun i hi => ?_
    have hiL : i < L.length := by simp [P9] at hi; omega
    have hi9 : i < 9 := by omega
    have hget : (P9.take L.length)[i] = P9.getD i 0 := by
      rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [P9]; omega)]
      rfl
    rw [hget]
    refine ⟨?_, hge i hiL hi9⟩
    interval_cases i <;> decide
  -- Step 3: P9.take L.length ratio <= P9.take K ratio
  have hratio2 : (P9.take L.length).prod * ((P9.take K).map (· - 1)).prod ≤
      (P9.take K).prod * ((P9.take L.length).map (· - 1)).prod := by
    have hsplit : P9.take K = P9.take L.length ++ (P9.take K).drop L.length := by
      have h1 := (List.take_append_drop L.length (P9.take K)).symm
      rw [List.take_take, Nat.min_eq_left (by omega)] at h1
      exact h1
    rw [hsplit, List.prod_append, List.map_append, List.prod_append]
    have hdrop : (((P9.take K).drop L.length).map (· - 1)).prod ≤ ((P9.take K).drop L.length).prod := by
      have hsub : ∀ xs : List ℕ, (xs.map (· - 1)).prod ≤ xs.prod := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_le_mul (Nat.sub_le x 1) ih
      exact hsub _
    calc
      (P9.take L.length).prod *
          (((P9.take L.length).map (· - 1)).prod * (((P9.take K).drop L.length).map (· - 1)).prod)
          = (P9.take L.length).prod * ((P9.take L.length).map (· - 1)).prod *
            (((P9.take K).drop L.length).map (· - 1)).prod := by ring
      _ ≤ (P9.take L.length).prod * ((P9.take L.length).map (· - 1)).prod *
            ((P9.take K).drop L.length).prod := Nat.mul_le_mul_left _ hdrop
      _ = (P9.take L.length).prod * ((P9.take K).drop L.length).prod *
            ((P9.take L.length).map (· - 1)).prod := by ring
  -- Combine all positive factors!
  have hpos_L : 0 < (L.map (· - 1)).prod :=
    List.prod_pos fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have := (hpr p hp).two_le; omega
  have hpos_P : 0 < ((P9.take L.length).map (· - 1)).prod :=
    List.prod_pos fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hp9 : p ∈ P9 := List.mem_of_mem_take hp
      simp only [P9, List.mem_cons, List.not_mem_nil, or_false] at hp9
      rcases hp9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hpos_K : 0 < ((P9.take K).map (· - 1)).prod :=
    List.prod_pos fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hp9 : p ∈ P9 := List.mem_of_mem_take hp
      simp only [P9, List.mem_cons, List.not_mem_nil, or_false] at hp9
      rcases hp9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hmul_den : den * L.prod ≤ num * (L.map (· - 1)).prod := by
    have hA : den * L.prod * ((P9.take L.length).map (· - 1)).prod * ((P9.take K).map (· - 1)).prod ≤
        num * (L.map (· - 1)).prod * ((P9.take L.length).map (· - 1)).prod * ((P9.take K).map (· - 1)).prod := by
      calc
        den * L.prod * ((P9.take L.length).map (· - 1)).prod * ((P9.take K).map (· - 1)).prod
            = den * (L.prod * ((P9.take L.length).map (· - 1)).prod) * ((P9.take K).map (· - 1)).prod := by ring
        _ ≤ den * ((P9.take L.length).prod * (L.map (· - 1)).prod) * ((P9.take K).map (· - 1)).prod :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hratio1)
        _ = den * ((P9.take L.length).prod * ((P9.take K).map (· - 1)).prod) * (L.map (· - 1)).prod := by ring
        _ ≤ den * ((P9.take K).prod * ((P9.take L.length).map (· - 1)).prod) * (L.map (· - 1)).prod :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hratio2)
        _ = ((P9.take K).prod * den) * ((P9.take L.length).map (· - 1)).prod * (L.map (· - 1)).prod := by ring
        _ ≤ (num * ((P9.take K).map (· - 1)).prod) * ((P9.take L.length).map (· - 1)).prod * (L.map (· - 1)).prod :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrat)
        _ = num * (L.map (· - 1)).prod * ((P9.take L.length).map (· - 1)).prod * ((P9.take K).map (· - 1)).prod := by ring
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hA hpos_K) hpos_P
  have hfinal : den * ArithmeticFunction.sigma 1 n * (L.map (· - 1)).prod <
      num * n * (L.map (· - 1)).prod := by
    calc
      den * ArithmeticFunction.sigma 1 n * (L.map (· - 1)).prod
          = den * (ArithmeticFunction.sigma 1 n * (L.map (· - 1)).prod) := by ring
      _ < den * (n * L.prod) := Nat.mul_lt_mul_of_pos_left hstep1 hden
      _ = n * (den * L.prod) := by ring
      _ ≤ n * (num * (L.map (· - 1)).prod) := Nat.mul_le_mul_left n hmul_den
      _ = num * n * (L.map (· - 1)).prod := by ring
  exact Nat.lt_of_mul_lt_mul_right hfinal

-- Section 4: Case t = 4 (m = 2)

def findSqrtAux (x : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if Nat.ble (Nat.add hi 1) lo then none
    else
      let mid := Nat.div (Nat.add lo hi) 2
      let m2 := Nat.mul mid mid
      if Nat.beq m2 x then some mid
      else if Nat.ble (Nat.add m2 1) x then findSqrtAux x fuel (Nat.add mid 1) hi
      else if Nat.beq mid 0 then none
      else findSqrtAux x fuel lo (Nat.sub mid 1)

lemma findSqrtAux_spec (x s : ℕ) (hs : s * s = x) :
    ∀ fuel lo hi, lo ≤ s → s ≤ hi → hi - lo + 1 < 2 ^ fuel →
      findSqrtAux x fuel lo hi = some s
  | 0, lo, hi, _, _, hlt => by simp at hlt
  | fuel + 1, lo, hi, hlo, hhi, hlt => by
      have hle : ¬ Nat.ble (Nat.add hi 1) lo = true := by
        simp only [Nat.ble_eq, nat_add_eq]; omega
      simp only [findSqrtAux, hle, Bool.false_eq_true, ↓reduceIte, nat_div_eq, nat_add_eq, nat_mul_eq, nat_sub_eq]
      set mid := (lo + hi) / 2
      by_cases hmeq : mid * mid = x
      · have hms : mid = s := by nlinarith
        have hbeq : Nat.beq (mid * mid) x = true := by rw [Nat.beq_eq]; exact hmeq
        rw [hbeq, if_pos rfl, hms]
      · have hbeq : ¬ Nat.beq (mid * mid) x = true := by rw [Nat.beq_eq]; exact hmeq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hmlt : mid * mid < x
        · have hble : Nat.ble (mid * mid + 1) x = true := by rw [Nat.ble_eq]; omega
          simp only [hble, ↓reduceIte]
          have hms : mid < s := by nlinarith
          exact findSqrtAux_spec x s hs fuel (mid + 1) hi (by omega) hhi
            (by rw [pow_succ] at hlt; omega)
        · have hble : ¬ Nat.ble (mid * mid + 1) x = true := by rw [Nat.ble_eq]; omega
          have hgt_x : x < mid * mid := by omega
          have hmgt : s < mid := by nlinarith
          have hmid0 : ¬ Nat.beq mid 0 = true := by rw [Nat.beq_eq]; omega
          simp only [hble, hmid0, Bool.false_eq_true, ↓reduceIte]
          exact findSqrtAux_spec x s hs fuel lo (mid - 1) hlo (by omega)
            (by rw [pow_succ] at hlt; omega)

def checkT4Pow3One (p : ℕ) : Bool :=
  let S := Nat.mul (Nat.add 1 p) (Nat.add 1 (Nat.mul p p))
  if isSq S then
    match findSqrtAux S 15 1 10500 with
    | none => false
    | some y => !isSq (Nat.mul (Nat.add (Nat.mul (Nat.mul p p) p) 1) y)
  else true

def checkT4Pow3 : Bool := allRange checkT4Pow3One 10 2 463

theorem cert_t4_pow3 : checkT4Pow3 = true := by decide +kernel

def checkT4OneDP (g ud S2 cp p : ℕ) (dp : ℕ) : Bool :=
  let d := Nat.mul ud dp
  let q := Nat.sub (Nat.mul (Nat.mul 2 g) (Nat.mul d d)) 1
  if Nat.beq (Nat.mod q 3) 0 || Nat.beq (Nat.mod q 5) 0 || Nat.beq (Nat.mod q 7) 0 then true
  else
    let n := Nat.mul p q
    if Nat.ble 100000001 n then true
    else
      let z := Nat.mul (Nat.mul S2 cp) dp
      !isSq (Nat.mul (Nat.add n 1) (Nat.mul 2 z))

def checkT4OneCP (g uc ud S2 rem : ℕ) (cp : ℕ) : Bool :=
  let c := Nat.mul uc cp
  if Nat.beq (Nat.mod g 3) 2 && !Nat.beq c 1 then true
  else
    let gc2 := Nat.mul g (Nat.mul c c)
    if Nat.ble gc2 1 then true
    else
      let p := Nat.sub (Nat.mul 2 gc2) 1
      if (!Nat.beq p 3 && Nat.beq (Nat.mod p 3) 0) ||
         (!Nat.beq p 5 && Nat.beq (Nat.mod p 5) 0) ||
         (!Nat.beq p 7 && Nat.beq (Nat.mod p 7) 0) then true
      else
        let lo := Nat.add (Nat.div c ud) 1
        let hi := Nat.div rem cp
        if Nat.ble lo hi then
          allRange (checkT4OneDP g ud S2 cp p) 14 lo (Nat.add (Nat.sub hi lo) 1)
        else true

def checkT4OneUD (w uc : ℕ) (ud : ℕ) : Bool :=
  let g := Nat.mul (Nat.mul uc ud) (Nat.mul w w)
  if Nat.beq (Nat.mod g 3) 2 && !(Nat.beq g 2 && Nat.beq uc 1) then true
  else
    let S := Nat.mul (Nat.mul w uc) ud
    let S2 := Nat.mul S S
    let rem := Nat.div 6324 S2
    if Nat.beq rem 0 then true
    else allRange (checkT4OneCP g uc ud S2 rem) 14 1 rem

def checkT4OneUC (w : ℕ) (uc : ℕ) : Bool :=
  let udMax := Nat.div 79 (Nat.mul w uc)
  if Nat.beq udMax 0 then true
  else allRange (checkT4OneUD w uc) 8 1 udMax

def checkT4OneW (w : ℕ) : Bool :=
  let ucMax := Nat.div 79 w
  allRange (checkT4OneUC w) 8 1 ucMax

theorem cert_t4_pq_1 : allRange (checkT4OneCP 1 1 1 1 6324) 4 1 4 = true := by decide +kernel
theorem cert_t4_pq_2 : allRange (checkT4OneCP 1 1 1 1 6324) 14 5 6320 = true := by decide +kernel
theorem cert_t4_pq_3 : allRange (checkT4OneUD 1 1) 8 2 78 = true := by decide +kernel
theorem cert_t4_pq_4 : allRange (checkT4OneUC 1) 8 2 78 = true := by decide +kernel
theorem cert_t4_pq_5 : allRange checkT4OneW 8 2 78 = true := by decide +kernel

lemma checkT4OneCP_true_all {w uc ud cp : ℕ}
    (hw1 : 1 ≤ w) (hw79 : w ≤ 79)
    (huc1 : 1 ≤ uc) (hucM : uc ≤ 79 / w)
    (hud1 : 1 ≤ ud) (hudM : ud ≤ 79 / (w * uc))
    (hcp1 : 1 ≤ cp) (hcpM : cp ≤ 6324 / ((w * uc * ud) * (w * uc * ud)))
    (hg3 : (uc * ud * (w * w)) % 3 = 2 → uc * ud * (w * w) = 2 ∧ uc = 1) :
    checkT4OneCP (uc * ud * (w * w)) uc ud ((w * uc * ud) * (w * uc * ud))
      (6324 / ((w * uc * ud) * (w * uc * ud))) cp = true := by
  have hS_le : w * uc * ud ≤ 79 := by
    have h1 := (Nat.le_div_iff_mul_le (by nlinarith : 0 < w * uc)).mp hudM
    linarith
  have hS_pos : 1 ≤ w * uc * ud := by
    have : 1 ≤ w * uc := Nat.mul_pos hw1 huc1
    exact Nat.mul_pos this hud1
  have hrem_pos : 1 ≤ 6324 / ((w * uc * ud) * (w * uc * ud)) := by
    rw [Nat.le_div_iff_mul_le (by nlinarith)]
    nlinarith
  have hcheck_ud : checkT4OneUD w uc ud = true →
      checkT4OneCP (uc * ud * (w * w)) uc ud ((w * uc * ud) * (w * uc * ud))
        (6324 / ((w * uc * ud) * (w * uc * ud))) cp = true := by
    intro hud
    simp only [checkT4OneUD, nat_mul_eq, nat_div_eq, nat_mod_eq] at hud
    have hnot : ¬ (Nat.beq ((uc * ud * (w * w)) % 3) 2 &&
        !(Nat.beq (uc * ud * (w * w)) 2 && Nat.beq uc 1)) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Bool.and_eq_false_iff,
        nat_beq_eq_false_iff]
      rintro ⟨h1, h2⟩
      obtain ⟨ha, hb⟩ := hg3 h1
      rcases h2 with h2 | h2
      · exact h2 ha
      · exact h2 hb
    have hrem0 : ¬ Nat.beq (6324 / (w * uc * ud * (w * uc * ud))) 0 = true := by
      rw [Nat.beq_eq]; omega
    simp only [hnot, hrem0, Bool.false_eq_true, ↓reduceIte] at hud
    exact allRange_spec _ 14 1 _ hud cp hcp1 (by omega)
  by_cases hw : w = 1
  · subst hw
    by_cases huc : uc = 1
    · subst huc
      by_cases hud : ud = 1
      · subst hud
        have hcp_le : cp ≤ 6324 := by simpa using hcpM
        by_cases hcp4 : cp ≤ 4
        · simpa using allRange_spec _ 4 1 4 cert_t4_pq_1 cp hcp1 (by omega)
        · simpa using allRange_spec _ 14 5 6320 cert_t4_pq_2 cp (by omega) (by omega)
      · apply hcheck_ud
        exact allRange_spec _ 8 2 78 cert_t4_pq_3 ud (by omega) (by simp at hudM; omega)
    · apply hcheck_ud
      have huc_ok := allRange_spec _ 8 2 78 cert_t4_pq_4 uc (by omega) (by simp at hucM; omega)
      simp only [checkT4OneUC, nat_mul_eq, nat_div_eq] at huc_ok
      have hudM0 : ¬ Nat.beq (79 / (1 * uc)) 0 = true := by rw [Nat.beq_eq]; omega
      simp only [hudM0, Bool.false_eq_true, ↓reduceIte] at huc_ok
      exact allRange_spec _ 8 1 _ huc_ok ud hud1 (by omega)
  · apply hcheck_ud
    have hw_ok := allRange_spec _ 8 2 78 cert_t4_pq_5 w (by omega) (by omega)
    simp only [checkT4OneW, nat_div_eq] at hw_ok
    have huc_ok := allRange_spec _ 8 1 _ hw_ok uc huc1 (by omega)
    simp only [checkT4OneUC, nat_mul_eq, nat_div_eq] at huc_ok
    have hudM0 : ¬ Nat.beq (79 / (w * uc)) 0 = true := by rw [Nat.beq_eq]; omega
    simp only [hudM0, Bool.false_eq_true, ↓reduceIte] at huc_ok
    exact allRange_spec _ 8 1 _ huc_ok ud hud1 (by omega)

lemma card_divisors_eq_four_cases {n : ℕ} (hn : 1 < n) (ht : n.divisors.card = 4) :
    (∃ p, p.Prime ∧ n = p ^ 3) ∨ (∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q) := by
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0] at ht
  set L := n.primeFactors.sort (· ≤ ·)
  have hsort : L.Pairwise (· < ·) := primeFactors_sort_strict
  have hpr : ∀ p ∈ L, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hepos : ∀ p ∈ L, 1 ≤ n.factorization p := fun p hp =>
    Nat.Prime.factorization_pos_of_dvd (hpr p hp) hn0
      (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp))
  have hprod_t : (L.map (fun p => n.factorization p + 1)).prod = 4 := by
    exact (list_prod_map_sort n.primeFactors (· ≤ ·) (fun p => n.factorization p + 1)).trans ht
  have hprod_n : (L.map (fun p => p ^ n.factorization p)).prod = n := by
    have hfac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    exact (list_prod_map_sort n.primeFactors (· ≤ ·) (fun p => p ^ n.factorization p)).trans hfac
  match L, hsort, hpr, hepos, hprod_t, hprod_n with
  | [], _, _, _, hprod_t, _ => simp at hprod_t
  | [p], _, hpr, _, hprod_t, hprod_n =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod_t hprod_n
      left
      refine ⟨p, hpr p (by simp), ?_⟩
      rw [← hprod_n, show n.factorization p = 3 by omega]
  | [p, q], hsort, hpr, hepos, hprod_t, hprod_n =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod_t hprod_n
      have hp1 := hepos p (by simp)
      have hq1 := hepos q (by simp)
      have hpq : p < q := (List.pairwise_cons.mp hsort).1 q (by simp)
      have hep : n.factorization p = 1 := by nlinarith
      have heq : n.factorization q = 1 := by nlinarith
      right
      refine ⟨p, q, hpr p (by simp), hpr q (by simp), hpq, ?_⟩
      rw [← hprod_n, hep, heq, pow_one, pow_one]
  | p :: q :: r :: rest, _, _, hepos, hprod_t, _ =>
      simp only [List.map_cons, List.prod_cons] at hprod_t
      have hp1 := hepos p (by simp)
      have hq1 := hepos q (by simp)
      have hr1 := hepos r (by simp)
      have hrest : 1 ≤ (rest.map (fun x => n.factorization x + 1)).prod :=
        List.one_le_prod_of_one_le fun x hx => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx; omega
      have hqr : 4 ≤ (n.factorization q + 1) * ((n.factorization r + 1) * (rest.map (fun x => n.factorization x + 1)).prod) := by
        have h1 : 2 ≤ (n.factorization r + 1) * (rest.map (fun x => n.factorization x + 1)).prod := by nlinarith
        nlinarith
      nlinarith

lemma sq_prod_param {a b z : ℕ} (ha : 0 < a) (hab : a < b) (hz : a * b = z ^ 2) :
    ∃ g c d : ℕ, 0 < g ∧ 1 ≤ c ∧ c < d ∧ Nat.Coprime c d ∧
      a = g * (c * c) ∧ b = g * (d * d) ∧ z = g * c * d := by
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
  generalize hg : Nat.gcd a b = g at hg_pos ha' hb'
  have hcop_ab' : Nat.Coprime a' b' := coprime_of_eq_gcd_mul hg.symm hg_pos ha' hb'
  have hgz : g ∣ z := by
    apply dvd_of_pow_two_dvd
    refine ⟨a' * b', ?_⟩
    calc z ^ 2 = a * b := hz.symm
      _ = (g * a') * (g * b') := by rw [ha', hb']
      _ = g ^ 2 * (a' * b') := by ring
  obtain ⟨z', hz'⟩ := hgz
  have hab'z' : a' * b' = z' ^ 2 := by
    have hmul : g ^ 2 * (a' * b') = g ^ 2 * z' ^ 2 := by
      calc g ^ 2 * (a' * b') = (g * a') * (g * b') := by ring
        _ = a * b := by rw [← ha', ← hb']
        _ = z ^ 2 := hz
        _ = (g * z') ^ 2 := by rw [hz']
        _ = g ^ 2 * z' ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := isSquare_of_coprime_mul_isSquare hcop_ab' ⟨z', by rw [← sq, hab'z']⟩
  have hcop_cd : Nat.Coprime c d := by
    rw [hc, hd] at hcop_ab'
    exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hcop_ab').1).1
  have hc1 : 1 ≤ c := by
    by_contra hc0
    have hc0' : c = 0 := by omega
    rw [hc0', mul_zero] at hc
    rw [hc, mul_zero] at ha'
    omega
  have hcd : c < d := by
    have : a' < b' := by nlinarith
    nlinarith
  have ha_gcd : a = g * (c * c) := by rw [ha', hc]
  have hb_gcd : b = g * (d * d) := by rw [hb', hd]
  have hz_gcd : z = g * c * d :=
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by rw [← hz, ha_gcd, hb_gcd]; ring)
  exact ⟨g, c, d, hg_pos, hc1, hcd, hcop_cd, ha_gcd, hb_gcd, hz_gcd⟩

lemma g_sq_decomp {g c d M s' : ℕ} (hg_pos : 0 < g) (hc1 : 1 ≤ c) (hcd : c < d)
    (hcop_cd : Nat.Coprime c d) (hcop_gM : Nat.Coprime g M)
    (hgcdM_sq : (g * (c * d)) * M = s' * s') :
    ∃ w uc ud cp dp : ℕ, 1 ≤ w ∧ 1 ≤ uc ∧ 1 ≤ ud ∧ 1 ≤ cp ∧ 1 ≤ dp ∧
      g = uc * ud * (w * w) ∧ c = uc * cp ∧ d = ud * dp := by
  have hh_pos : 0 < Nat.gcd (c * d) M := Nat.gcd_pos_of_pos_left M (by nlinarith)
  obtain ⟨r', hr'⟩ := Nat.gcd_dvd_left (c * d) M
  obtain ⟨M', hM'⟩ := Nat.gcd_dvd_right (c * d) M
  generalize hh_eq : Nat.gcd (c * d) M = h at hh_pos hr' hM'
  have hcop_grM' : Nat.Coprime (g * r') M' := by
    have h1 : Nat.Coprime r' M' := coprime_of_eq_gcd_mul hh_eq.symm hh_pos hr' hM'
    have h2 : Nat.Coprime g M' := hcop_gM.coprime_dvd_right ⟨h, by rw [hM', mul_comm]⟩
    exact h2.mul_left h1
  have hh_dvd_s' : h ∣ s' := by
    apply dvd_of_pow_two_dvd
    refine ⟨g * r' * M', ?_⟩
    calc s' ^ 2 = s' * s' := sq s'
      _ = (g * (c * d)) * M := hgcdM_sq.symm
      _ = (g * (h * r')) * (h * M') := by rw [hr', hM']
      _ = h ^ 2 * (g * r' * M') := by ring
  obtain ⟨s'', hs''⟩ := hh_dvd_s'
  have hgrM'_sq : (g * r') * M' = s'' * s'' := by
    have hmul : h ^ 2 * ((g * r') * M') = h ^ 2 * (s'' * s'') := by
      calc h ^ 2 * ((g * r') * M') = (g * (h * r')) * (h * M') := by ring
        _ = (g * (c * d)) * M := by rw [← hr', ← hM']
        _ = s' * s' := hgcdM_sq
        _ = (h * s'') * (h * s'') := by rw [hs'']
        _ = h ^ 2 * (s'' * s'') := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hgr_sq : IsSquare (g * r') := (isSquare_of_coprime_mul_isSquare hcop_grM' ⟨s'', hgrM'_sq⟩).1
  have hug_pos : 0 < Nat.gcd g r' := Nat.gcd_pos_of_pos_left r' hg_pos
  obtain ⟨g', hg'⟩ := Nat.gcd_dvd_left g r'
  obtain ⟨r'', hr''⟩ := Nat.gcd_dvd_right g r'
  generalize hug_def : Nat.gcd g r' = ug at hug_pos hg' hr''
  have hcop_g'r'' : Nat.Coprime g' r'' := coprime_of_eq_gcd_mul hug_def.symm hug_pos hg' hr''
  have hg'r''_sq : IsSquare (g' * r'') := by
    obtain ⟨t0, ht0⟩ := hgr_sq
    have hug_dvd : ug ∣ t0 := by
      apply dvd_of_pow_two_dvd
      refine ⟨g' * r'', ?_⟩
      calc t0 ^ 2 = t0 * t0 := sq t0
        _ = g * r' := ht0.symm
        _ = (ug * g') * (ug * r'') := by rw [hg', hr'']
        _ = ug ^ 2 * (g' * r'') := by ring
    obtain ⟨t1, ht1⟩ := hug_dvd
    refine ⟨t1, ?_⟩
    have hmul : ug ^ 2 * (g' * r'') = ug ^ 2 * (t1 * t1) := by
      calc ug ^ 2 * (g' * r'') = (ug * g') * (ug * r'') := by ring
        _ = g * r' := by rw [← hg', ← hr'']
        _ = t0 * t0 := ht0
        _ = (ug * t1) * (ug * t1) := by rw [ht1]
        _ = ug ^ 2 * (t1 * t1) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  obtain ⟨w, hw⟩ := (isSquare_of_coprime_mul_isSquare hcop_g'r'' hg'r''_sq).1
  have hg_w : g = ug * (w * w) := by rw [hg', hw]
  have hw1 : 1 ≤ w := by
    by_contra hw0
    have hwz : w = 0 := by omega
    rw [hwz, mul_zero, mul_zero] at hg_w
    omega
  have hug_dvd_cd : ug ∣ c * d := dvd_trans ⟨r'', hr''⟩ ⟨h, by rw [hr', mul_comm]⟩
  have huc1 : 1 ≤ Nat.gcd ug c := Nat.gcd_pos_of_pos_left c hug_pos
  have hud1 : 1 ≤ Nat.gcd ug d := Nat.gcd_pos_of_pos_left d hug_pos
  obtain ⟨cp, hcp⟩ := Nat.gcd_dvd_right ug c
  obtain ⟨dp, hdp⟩ := Nat.gcd_dvd_right ug d
  have hug_eq : ug = Nat.gcd ug c * Nat.gcd ug d :=
    (Nat.gcd_eq_left hug_dvd_cd).symm.trans (hcop_cd.gcd_mul ug)
  generalize huc_def : Nat.gcd ug c = uc at huc1 hcp hug_eq
  generalize hud_def : Nat.gcd ug d = ud at hud1 hdp hug_eq
  have hcp1 : 1 ≤ cp := by
    by_contra h0
    have hcz : cp = 0 := by omega
    rw [hcz, mul_zero] at hcp
    omega
  have hdp1 : 1 ≤ dp := by
    by_contra h0
    have hdz : dp = 0 := by omega
    rw [hdz, mul_zero] at hdp
    omega
  exact ⟨w, uc, ud, cp, dp, hw1, huc1, hud1, hcp1, hdp1, by rw [hg_w, hug_eq], hcp, hdp⟩

lemma case_t4_odd_pq {p q y s : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hnle : p * q ≤ 100000000) (hSval : (p + 1) * (q + 1) = y ^ 2)
    (hs : (p * q + 1) * y = s * s) : False := by
  have hq5 : 5 ≤ q := by
    have : 4 ≤ q := by omega
    by_contra hlt
    have : q = 4 := by omega
    rw [this] at hq; exact (by decide : ¬ Nat.Prime 4) hq
  have hpodd : p % 2 = 1 := by
    have h2 : ¬ 2 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
    omega
  have hqodd : q % 2 = 1 := by
    have h2 : ¬ 2 ∣ q := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h; omega
    omega
  set a := (p + 1) / 2
  set b := (q + 1) / 2
  have ha_eq : 2 * a = p + 1 := by omega
  have hb_eq : 2 * b = q + 1 := by omega
  have ha2 : 2 ≤ a := by omega
  have hab : a < b := by omega
  have hy_even : 2 ∣ y := by
    have h4 : 2 ^ 2 ∣ y ^ 2 := ⟨a * b, by rw [← hSval, ← ha_eq, ← hb_eq]; ring⟩
    exact dvd_of_pow_two_dvd h4
  obtain ⟨z, rfl⟩ := hy_even
  have habz : a * b = z ^ 2 := by
    have : 4 * (a * b) = 4 * z ^ 2 := by
      have : (2 * a) * (2 * b) = (2 * z) ^ 2 := by rw [ha_eq, hb_eq, hSval]
      linarith
    omega
  have hz_le : z ≤ 6324 := by
    have h58 : 5 * ((p + 1) * (q + 1)) ≤ 8 * (p * q) := by nlinarith
    have hz2 : 5 * (4 * z ^ 2) ≤ 8 * 100000000 := by
      have : (p + 1) * (q + 1) = 4 * z ^ 2 := by rw [hSval]; ring
      nlinarith
    nlinarith
  obtain ⟨g, c, d, hg_pos, hc1, hcd, hcop_cd, ha_gcd, hb_gcd, hz_gcd⟩ :=
    sq_prod_param (by omega) hab habz
  have hM_even : 2 ∣ p * q + 1 :=
    Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, hpodd, hqodd])
  obtain ⟨M, hM⟩ := hM_even
  have hs_even : 2 ∣ s := by
    apply dvd_of_pow_two_dvd
    refine ⟨g * c * d * M, ?_⟩
    calc s ^ 2 = s * s := sq s
      _ = (p * q + 1) * (2 * z) := hs.symm
      _ = (2 * M) * (2 * (g * c * d)) := by rw [hM, hz_gcd]
      _ = 2 ^ 2 * (g * c * d * M) := by ring
  obtain ⟨s', rfl⟩ := hs_even
  have hgcdM_sq : (g * (c * d)) * M = s' * s' := by
    have h4 : 4 * ((g * (c * d)) * M) = 4 * (s' * s') := by
      calc 4 * ((g * (c * d)) * M) = (2 * M) * (2 * (g * c * d)) := by ring
        _ = (p * q + 1) * (2 * z) := by rw [← hM, ← hz_gcd]
        _ = (2 * s') * (2 * s') := hs
        _ = 4 * (s' * s') := by ring
    omega
  have hcop_gM : Nat.Coprime g M := by
    have hp_eq : (p : ℤ) = 2 * (g : ℤ) * (c : ℤ) ^ 2 - 1 := by
      have h1 : (p : ℤ) + 1 = 2 * (g : ℤ) * (c : ℤ) ^ 2 := by
        exact_mod_cast (show p + 1 = 2 * g * c ^ 2 by rw [← ha_eq, ha_gcd]; ring)
      linarith
    have hq_eq : (q : ℤ) = 2 * (g : ℤ) * (d : ℤ) ^ 2 - 1 := by
      have h1 : (q : ℤ) + 1 = 2 * (g : ℤ) * (d : ℤ) ^ 2 := by
        exact_mod_cast (show q + 1 = 2 * g * d ^ 2 by rw [← hb_eq, hb_gcd]; ring)
      linarith
    have hm_eq : (p : ℤ) * (q : ℤ) + 1 = 2 * (M : ℤ) := by exact_mod_cast hM
    have h2M : 2 * (M : ℤ) = (2 * (g : ℤ) * (c : ℤ) ^ 2 - 1) * (2 * (g : ℤ) * (d : ℤ) ^ 2 - 1) + 1 := by
      rw [← hm_eq, hp_eq, hq_eq]
    have hiscop : IsCoprime (g : ℤ) (M : ℤ) :=
      ⟨(c : ℤ) ^ 2 + (d : ℤ) ^ 2 - 2 * (g : ℤ) * (c : ℤ) ^ 2 * (d : ℤ) ^ 2, 1, by linarith⟩
    exact Int.isCoprime_iff_nat_coprime.mp hiscop
  obtain ⟨w, uc, ud, cp, dp, hw1, huc1, hud1, hcp1, hdp1, hg_param, hcp, hdp⟩ :=
    g_sq_decomp hg_pos hc1 hcd hcop_cd hcop_gM hgcdM_sq
  set S := w * uc * ud
  have hS_pos : 0 < S := Nat.mul_pos (Nat.mul_pos hw1 huc1) hud1
  have hS2_pos : 0 < S * S := Nat.mul_pos hS_pos hS_pos
  have hz_param : z = S * S * cp * dp := by
    calc z = g * c * d := hz_gcd
      _ = (uc * ud * (w * w)) * (uc * cp) * (ud * dp) := by rw [hg_param, ← hcp, ← hdp]
      _ = (w * uc * ud) * (w * uc * ud) * cp * dp := by ring
  have hS2_le : S * S ≤ 6324 := by
    have h1 : S * S ≤ S * S * cp := Nat.le_mul_of_pos_right _ hcp1
    have h2 : S * S * cp ≤ S * S * cp * dp := Nat.le_mul_of_pos_right _ hdp1
    omega
  have hS_le : S ≤ 79 := by nlinarith only [hS2_le]
  have hwuc_le : w * uc ≤ 79 := by
    have : w * uc ≤ w * uc * ud := Nat.le_mul_of_pos_right _ hud1
    omega
  have hw79 : w ≤ 79 := by
    have : w ≤ w * uc := Nat.le_mul_of_pos_right _ huc1
    omega
  have hucM : uc ≤ 79 / w := (Nat.le_div_iff_mul_le hw1).mpr (by rw [mul_comm]; exact hwuc_le)
  have hudM : ud ≤ 79 / (w * uc) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hw1 huc1)).mpr (by rw [mul_comm]; exact hS_le)
  have hcpM : cp ≤ 6324 / (S * S) := by
    refine (Nat.le_div_iff_mul_le hS2_pos).mpr ?_
    have : S * S * cp ≤ S * S * cp * dp := Nat.le_mul_of_pos_right _ hdp1
    rw [mul_comm]; omega
  have hdpM : dp ≤ (6324 / (S * S)) / cp := by
    rw [Nat.le_div_iff_mul_le hcp1, Nat.le_div_iff_mul_le hS2_pos]
    have hle : S * S * cp * dp ≤ 6324 := by rw [← hz_param]; exact hz_le
    have heq : dp * cp * (S * S) = S * S * cp * dp := by ring
    omega
  have hdp_lo : c / ud + 1 ≤ dp := by
    have hlt : c < ud * dp := by rw [← hdp]; exact hcd
    have : c / ud < dp := (Nat.div_lt_iff_lt_mul hud1).mpr (by rw [mul_comm]; exact hlt)
    omega
  have hq_mod3 : q % 3 ≠ 0 := fun h3 => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp (Nat.dvd_of_mod_eq_zero h3)
    omega
  have hq_mod5 : q % 5 ≠ 0 := fun h5 => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp (Nat.dvd_of_mod_eq_zero h5)
    have hp3' : p = 3 := by omega
    subst hp3'; subst this
    simp only [Nat.reduceAdd, Nat.reduceMul] at hSval
    have : (2 * z) ^ 2 ≠ 24 := by
      have : z ≤ 3 := by nlinarith only [hSval]
      interval_cases z <;> omega
    exact this hSval.symm
  have hq_mod7 : q % 7 ≠ 0 := fun h7 => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hq).mp (Nat.dvd_of_mod_eq_zero h7)
    have hp_cases : p = 3 ∨ p = 5 := by
      have : p < 7 := by omega
      interval_cases p
      · exact Or.inl rfl
      · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
      · exact Or.inr rfl
      · exfalso; exact (by decide : ¬ Nat.Prime 6) hp
    subst this
    rcases hp_cases with rfl | rfl <;>
    · simp only [Nat.reduceAdd, Nat.reduceMul] at hSval
      have : z ≤ 4 := by nlinarith only [hSval]
      interval_cases z <;> omega
  have hp_mod3 : p ≠ 3 → p % 3 ≠ 0 := fun hne h3 =>
    hne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h3)).symm
  have hp_mod5 : p ≠ 5 → p % 5 ≠ 0 := fun hne h5 =>
    hne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp (Nat.dvd_of_mod_eq_zero h5)).symm
  have hp_mod7 : p ≠ 7 → p % 7 ≠ 0 := fun hne h7 =>
    hne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp (Nat.dvd_of_mod_eq_zero h7)).symm
  have hg3 : g % 3 = 2 → g = 2 ∧ c = 1 := by
    intro hg32
    have hd3 : d % 3 = 0 := by
      by_contra hd3n
      have hd2 : (d * d) % 3 = 1 := by
        rw [Nat.mul_mod]; have := Nat.mod_lt d (by decide : 0 < 3); interval_cases (d % 3) <;> simp_all
      have hq3m : (2 * (g * (d * d))) % 3 = 1 := by
        rw [Nat.mul_mod, Nat.mul_mod g, hg32, hd2]
      have : q = 2 * (g * (d * d)) - 1 := by omega
      omega
    have hc3 : c % 3 ≠ 0 := fun hc30 => by
      have h3c : 3 ∣ c := Nat.dvd_of_mod_eq_zero hc30
      have h3d : 3 ∣ d := Nat.dvd_of_mod_eq_zero hd3
      have := Nat.dvd_gcd h3c h3d
      rw [hcop_cd.gcd_eq_one] at this
      exact (by decide : ¬ (3 ∣ 1)) this
    have hc2 : (c * c) % 3 = 1 := by
      rw [Nat.mul_mod]; have := Nat.mod_lt c (by decide : 0 < 3); interval_cases (c % 3) <;> simp_all
    have hp3m : (2 * (g * (c * c))) % 3 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod g, hg32, hc2]
    have hp_eq : p = 2 * (g * (c * c)) - 1 := by omega
    have hp3_0 : p % 3 = 0 := by omega
    have hp_is_3 : p = 3 := by
      by_contra hne; exact hp_mod3 hne hp3_0
    have hgc2 : g * (c * c) = 2 := by omega
    have hc_eq_1 : c = 1 := by nlinarith only [hgc2, hg_pos, hc1]
    have hg_eq_2 : g = 2 := by rw [hc_eq_1] at hgc2; omega
    exact ⟨hg_eq_2, hc_eq_1⟩
  have hg3_uc : (uc * ud * (w * w)) % 3 = 2 → uc * ud * (w * w) = 2 ∧ uc = 1 := by
    intro h3
    rw [← hg_param] at h3 ⊢
    obtain ⟨hg2, hc1'⟩ := hg3 h3
    exact ⟨hg2, by rw [hc1'] at hcp; nlinarith only [hcp, huc1, hcp1]⟩
  have hcp_ok := checkT4OneCP_true_all hw1 hw79 huc1 hucM hud1 hudM hcp1 hcpM hg3_uc
  rw [← hg_param] at hcp_ok
  simp only [checkT4OneCP, nat_mul_eq, nat_div_eq, nat_mod_eq, nat_sub_eq, nat_add_eq] at hcp_ok
  rw [← hcp] at hcp_ok
  have hnot_g3 : ¬ (Nat.beq (g % 3) 2 && !Nat.beq c 1) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, nat_beq_eq_false_iff]
    rintro ⟨h1, h2⟩; exact h2 (hg3 h1).2
  have hgc2_ge : ¬ Nat.ble (g * (c * c)) 1 = true := by
    simp only [Nat.ble_eq]; rw [← ha_gcd]; omega
  have hp_def : 2 * (g * (c * c)) - 1 = p := by rw [← ha_gcd]; omega
  have hnot_p : ¬ ((!Nat.beq p 3 && Nat.beq (p % 3) 0) || (!Nat.beq p 5 && Nat.beq (p % 5) 0) ||
      (!Nat.beq p 7 && Nat.beq (p % 7) 0)) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, nat_beq_eq_false_iff]
    rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact hp_mod3 h1 h2
    · exact hp_mod5 h1 h2
    · exact hp_mod7 h1 h2
  have hlohi : Nat.ble (c / ud + 1) (6324 / (w * uc * ud * (w * uc * ud)) / cp) = true := by
    rw [Nat.ble_eq]
    change c / ud + 1 ≤ 6324 / (S * S) / cp
    omega
  simp only [hnot_g3, hgc2_ge, hp_def, hnot_p, hlohi, Bool.false_eq_true, ↓reduceIte] at hcp_ok
  have hdp_ok := allRange_spec _ 14 (c / ud + 1) _ hcp_ok dp hdp_lo (by
    change dp < c / ud + 1 + (6324 / (S * S) / cp - (c / ud + 1) + 1)
    omega)
  simp only [checkT4OneDP, nat_mul_eq, nat_mod_eq, nat_sub_eq, nat_add_eq] at hdp_ok
  rw [← hdp] at hdp_ok
  have hq_def : 2 * g * (d * d) - 1 = q := by
    have : 2 * g * (d * d) = 2 * b := by rw [hb_gcd]; ring
    omega
  have hnot_q : ¬ (Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0) = true := by
    simp only [Bool.or_eq_true, Nat.beq_eq]
    rintro ((h | h) | h)
    · exact hq_mod3 h
    · exact hq_mod5 h
    · exact hq_mod7 h
  have hn_le' : ¬ Nat.ble 100000001 (p * q) = true := by rw [Nat.ble_eq]; omega
  simp only [hq_def, hnot_q, hn_le', Bool.false_eq_true, ↓reduceIte] at hdp_ok
  have hsq_true : isSq ((p * q + 1) * (2 * (w * uc * ud * (w * uc * ud) * cp * dp))) = true :=
    isSq_eq_true_of_sq (by change (p * q + 1) * (2 * (S * S * cp * dp)) = _; rw [← hz_param]; exact hs)
  rw [hsq_true] at hdp_ok
  exact Bool.noConfusion hdp_ok

lemma case_t4_false {k r u n y s : ℕ} (hk : 0 < k) (hn : 1 < n) (hnle : n ≤ 100000000)
    (hn1 : n + 1 = k * (u + r) ^ 2) (hy : y = k * u ^ 2)
    (hS : ArithmeticFunction.sigma 1 n = y ^ 2)
    (hs : (n + 1) * y = s * s) (ht : n.divisors.card = 4) : False := by
  rcases card_divisors_eq_four_cases hn ht with ⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, hpq, rfl⟩
  · -- Subcase n = p^3
    have hp2 : 2 ≤ p := hp.two_le
    have hp464 : p ≤ 464 := by
      by_contra hgt
      have : 465 ≤ p := by omega
      have : 465 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left this 3
      omega
    have hSval : ArithmeticFunction.sigma 1 (p ^ 3) = (1 + p) * (1 + p * p) := by
      rw [sigma_prime_pow_eq_geomSum hp, geomSum_eq_sum]
      simp [Finset.sum_range_succ]; ring
    have hysq : (1 + p) * (1 + p * p) = y * y := by rw [← hSval, hS, sq]
    have hypos : 1 ≤ y := by nlinarith
    have hyle : y ≤ 10500 := by
      have : (1 + p) * (1 + p * p) ≤ 465 * (1 + 464 * 464) := by nlinarith
      nlinarith
    have hok := allRange_spec checkT4Pow3One 10 2 463 cert_t4_pow3 p hp2 (by omega)
    simp only [checkT4Pow3One, nat_mul_eq, nat_add_eq] at hok
    have hsq1 : isSq ((1 + p) * (1 + p * p)) = true := isSq_eq_true_of_sq hysq
    have hfind : findSqrtAux ((1 + p) * (1 + p * p)) 15 1 10500 = some y :=
      findSqrtAux_spec _ y hysq.symm 15 1 10500 hypos hyle (by decide)
    simp only [hsq1, ↓reduceIte, hfind] at hok
    have hsq2 : isSq ((p * p * p + 1) * y) = true := isSq_eq_true_of_sq (by rw [← hs]; ring)
    simp [hsq2] at hok
  · -- Subcase n = p * q (p < q primes)
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
    have hSval : ArithmeticFunction.sigma 1 (p * q) = (p + 1) * (q + 1) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_pq]
      have hp1 : ArithmeticFunction.sigma 1 p = p + 1 := by
        have := sigma_prime_pow_eq_geomSum (e := 1) hp
        rw [pow_one, geomSum_eq_sum] at this
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one] at this
        omega
      have hq1 : ArithmeticFunction.sigma 1 q = q + 1 := by
        have := sigma_prime_pow_eq_geomSum (e := 1) hq
        rw [pow_one, geomSum_eq_sum] at this
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one] at this
        omega
      rw [hp1, hq1]
    by_cases hp2 : p = 2
    · -- Subcase n = 2 * q (q odd prime): algebraic mod 3 and mod 4 contradiction!
      subst hp2
      have hq3 : 3 ≤ q := by omega
      have hqodd : q % 2 = 1 := by
        have h2 : ¬ 2 ∣ q := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h; omega
        omega
      have hk1 : k ∣ 2 * q + 1 := ⟨(u + r) ^ 2, hn1⟩
      have hk2 : k ∣ 3 * (q + 1) := by
        have : 3 * (q + 1) = k ^ 2 * u ^ 4 := by
          have : (2 + 1) * (q + 1) = (k * u ^ 2) ^ 2 := by rw [← hSval, hS, hy]
          linarith [show (k * u ^ 2) ^ 2 = k ^ 2 * u ^ 4 by ring]
        exact ⟨k * u ^ 4, by rw [this]; ring⟩
      have hk3 : k ∣ 3 := by
        have h1 : k ∣ 2 * (3 * (q + 1)) := dvd_mul_of_dvd_right hk2 2
        have h2 : k ∣ 3 * (2 * q + 1) := dvd_mul_of_dvd_right hk1 3
        have hsub : 2 * (3 * (q + 1)) - 3 * (2 * q + 1) = 3 := by omega
        rw [← hsub]
        exact Nat.dvd_sub h1 h2
      have hk_cases : k = 1 ∨ k = 3 := by
        have hle : k ≤ 3 := Nat.le_of_dvd (by decide) hk3
        have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso; exact (by decide : ¬ (2 ∣ 3)) hk3
        · exact Or.inr rfl
      rcases hk_cases with rfl | rfl
      · -- k = 1: 2*q + 1 = (u + r)^2, impossible mod 4 since q is odd
        simp only [one_mul] at hn1
        have hmod4 : ((u + r) ^ 2) % 4 = 0 ∨ ((u + r) ^ 2) % 4 = 1 := by
          have h := Nat.mod_lt (u + r) (by decide : 0 < 4)
          rw [sq, Nat.mul_mod]
          interval_cases ((u + r) % 4) <;> decide
        omega
      · -- k = 3: 3 | 2*q + 1 and 9 | 3*(q + 1) => 3 | q + 1, contradiction!
        have h3a : 3 ∣ 2 * q + 1 := hk1
        have h3b : 9 ∣ 3 * (q + 1) := by
          have : 3 * (q + 1) = 9 * u ^ 4 := by
            have : (2 + 1) * (q + 1) = (3 * u ^ 2) ^ 2 := by rw [← hSval, hS, hy]
            linarith [show (3 * u ^ 2) ^ 2 = 9 * u ^ 4 by ring]
          exact ⟨u ^ 4, this⟩
        omega
    · -- Subcase 3 <= p < q (both odd primes)
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      exact case_t4_odd_pq hp hq hp3 hpq hnle (hSval.symm.trans hS) hs

-- Section 5: Case t = 6 (m = 3)

def M615 : ℕ :=
  6930015301178162525231368193832162590588286469093289199535665862002803664645050317093259414757122704209784466551543484069603888946925985446730184758882606788261876833914676802034681923785010512772625550275109859712591546047093596289670164015963614688290892260027745647816100729102223409855388926089266861736791936014232936148815652315634589792683785021864903209369945374152764294084832813709068536502587507106867632317347225651434891481943579341433718785145224969069024806558330458653270865345012935196990666233199043742914284418125476158023513121541078649028746548734008663305089893483768540305641620446929911684206988856878146627239984931373458906298507565449743922145037456763105290771977171619520029261062457165625010901733954161448239115922219382168098946202747851132810724033913683968000000000

def smallPrimeOk (p : ℕ) : Bool :=
  if Nat.ble p 1 then false
  else if Nat.beq p 2 || Nat.beq p 3 || Nat.beq p 5 || Nat.beq p 7 || Nat.beq p 11 ||
      Nat.beq p 13 || Nat.beq p 17 || Nat.beq p 19 || Nat.beq p 23 || Nat.beq p 29 then true
  else
    !Nat.beq (Nat.mod p 2) 0 && !Nat.beq (Nat.mod p 3) 0 && !Nat.beq (Nat.mod p 5) 0 &&
    !Nat.beq (Nat.mod p 7) 0 && !Nat.beq (Nat.mod p 11) 0 && !Nat.beq (Nat.mod p 13) 0 &&
    !Nat.beq (Nat.mod p 17) 0 && !Nat.beq (Nat.mod p 19) 0 && !Nat.beq (Nat.mod p 23) 0 &&
    !Nat.beq (Nat.mod p 29) 0

lemma smallPrimeOk_of_prime {p : ℕ} (hp : p.Prime) : smallPrimeOk p = true := by
  have hp2 : 2 ≤ p := hp.two_le
  have hnot1 : ¬ Nat.ble p 1 = true := by simp [Nat.ble_eq]; omega
  unfold smallPrimeOk
  simp only [hnot1, Bool.false_eq_true, ↓reduceIte]
  by_cases hsmall : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29
  · rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hcond : ¬ (Nat.beq p 2 || Nat.beq p 3 || Nat.beq p 5 || Nat.beq p 7 || Nat.beq p 11 ||
        Nat.beq p 13 || Nat.beq p 17 || Nat.beq p 19 || Nat.beq p 23 || Nat.beq p 29) = true := by
      simp only [Bool.or_eq_true, Nat.beq_eq]; tauto
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hnd : ∀ q : ℕ, q.Prime → p ≠ q → Nat.mod p q ≠ 0 := fun q hq hne hmod =>
      hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hmod)).symm
    have m2 := hnd 2 (by decide) (by tauto)
    have m3 := hnd 3 (by decide) (by tauto)
    have m5 := hnd 5 (by decide) (by tauto)
    have m7 := hnd 7 (by decide) (by tauto)
    have m11 := hnd 11 (by decide) (by tauto)
    have m13 := hnd 13 (by decide) (by tauto)
    have m17 := hnd 17 (by decide) (by tauto)
    have m19 := hnd 19 (by decide) (by tauto)
    have m23 := hnd 23 (by decide) (by tauto)
    have m29 := hnd 29 (by decide) (by tauto)
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨m2, m3⟩, m5⟩, m7⟩, m11⟩, m13⟩, m17⟩, m19⟩, m23⟩, m29⟩

def checkT6Pow5One (p : ℕ) : Bool :=
  let S := geomSum p 5
  allRange (fun y =>
    if Nat.beq (Nat.mul (Nat.mul y y) y) S then !isSq (Nat.mul (Nat.add (Nat.pow p 5) 1) y)
    else true) 11 2 614

def checkT6Pow5 : Bool := allRange checkT6Pow5One 7 2 38

theorem cert_t6_pow5 : checkT6Pow5 = true := by decide +kernel

def checkM615Dvd : Bool :=
  allRange (fun y => Nat.beq (Nat.mod M615 (Nat.mul (Nat.mul y y) y)) 0) 11 2 614

theorem cert_m615_dvd : checkM615Dvd = true := by decide +kernel

def checkT6OneP (p : ℕ) : Bool :=
  if !smallPrimeOk p then true
  else
    let A := Nat.add (Nat.add (Nat.mul p p) p) 1
    if !Nat.beq (Nat.mod M615 A) 0 then true
    else
      allRange (fun y =>
        let y3 := Nat.mul (Nat.mul y y) y
        if Nat.beq (Nat.mod y3 A) 0 then
          let q1 := Nat.div y3 A
          if Nat.ble q1 2 then true
          else
            let q := Nat.sub q1 1
            if Nat.beq q p then true
            else
              let n := Nat.mul (Nat.mul p p) q
              if Nat.ble 100000001 n then true
              else !isSq (Nat.mul (Nat.add n 1) y)
        else true) 11 2 614

def checkT6P2Q : Bool :=
  checkT6OneP 2 && allRange (fun k => checkT6OneP (Nat.add (Nat.mul 2 k) 1)) 13 1 3535

theorem cert_t6_p2q : checkT6P2Q = true := by decide +kernel

lemma card_divisors_eq_six_cases {n : ℕ} (hn : 1 < n) (ht : n.divisors.card = 6) :
    (∃ p, p.Prime ∧ n = p ^ 5) ∨ (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ 2 * q) := by
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0] at ht
  set L := n.primeFactors.sort (· ≤ ·)
  have hsort : L.Pairwise (· < ·) := primeFactors_sort_strict
  have hpr : ∀ p ∈ L, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hepos : ∀ p ∈ L, 1 ≤ n.factorization p := fun p hp =>
    Nat.Prime.factorization_pos_of_dvd (hpr p hp) hn0
      (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp))
  have hprod_t : (L.map (fun p => n.factorization p + 1)).prod = 6 :=
    (list_prod_map_sort n.primeFactors (· ≤ ·) (fun p => n.factorization p + 1)).trans ht
  have hprod_n : (L.map (fun p => p ^ n.factorization p)).prod = n := by
    have hfac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    exact (list_prod_map_sort n.primeFactors (· ≤ ·) (fun p => p ^ n.factorization p)).trans hfac
  match L, hsort, hpr, hepos, hprod_t, hprod_n with
  | [], _, _, _, hprod_t, _ => simp at hprod_t
  | [p], _, hpr, _, hprod_t, hprod_n =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod_t hprod_n
      left
      exact ⟨p, hpr p (by simp), by rw [← hprod_n, show n.factorization p = 5 by omega]⟩
  | [p, q], hsort, hpr, hepos, hprod_t, hprod_n =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod_t hprod_n
      have hp1 := hepos p (by simp)
      have hq1 := hepos q (by simp)
      have hpq : p < q := (List.pairwise_cons.mp hsort).1 q (by simp)
      have hcases : (n.factorization p = 2 ∧ n.factorization q = 1) ∨
          (n.factorization p = 1 ∧ n.factorization q = 2) := by
        have hle1 : n.factorization p ≤ 5 := by nlinarith
        have hle2 : n.factorization q ≤ 5 := by nlinarith
        interval_cases (n.factorization p) <;> omega
      right
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨p, q, hpr p (by simp), hpr q (by simp), hpq.ne, ?_⟩
        rw [← hprod_n, h1, h2, pow_one]
      · refine ⟨q, p, hpr q (by simp), hpr p (by simp), hpq.ne', ?_⟩
        rw [← hprod_n, h1, h2, pow_one, mul_comm]
  | p :: q :: r :: rest, _, _, hepos, hprod_t, _ =>
      simp only [List.map_cons, List.prod_cons] at hprod_t
      have hp1 := hepos p (by simp)
      have hq1 := hepos q (by simp)
      have hr1 := hepos r (by simp)
      have hrest : 1 ≤ (rest.map (fun x => n.factorization x + 1)).prod :=
        List.one_le_prod_of_one_le fun x hx => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx; omega
      have hqr : 4 ≤ (n.factorization q + 1) * ((n.factorization r + 1) * (rest.map (fun x => n.factorization x + 1)).prod) := by
        have h1 : 2 ≤ (n.factorization r + 1) * (rest.map (fun x => n.factorization x + 1)).prod := by nlinarith
        nlinarith
      nlinarith

lemma case_t6_false {n y s : ℕ} (hn : 1 < n) (hnle : n ≤ 100000000) (hy2 : 2 ≤ y)
    (hS : ArithmeticFunction.sigma 1 n = y ^ 3)
    (hs : (n + 1) * y = s * s) (ht : n.divisors.card = 6) : False := by
  rcases card_divisors_eq_six_cases hn ht with ⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, hpq, rfl⟩
  · -- Subcase n = p^5
    have hp2 : 2 ≤ p := hp.two_le
    have hp39 : p ≤ 39 := by
      by_contra hgt
      have : 40 ≤ p := by omega
      have : 40 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left this 5
      omega
    have hSval : ArithmeticFunction.sigma 1 (p ^ 5) = geomSum p 5 := sigma_prime_pow_eq_geomSum hp
    have hy615 : y ≤ 615 := by
      have hgm : (p - 1) * geomSum p 5 + 1 = p ^ 6 := geomSum_mul_sub_one p 5 (by omega)
      have hlt : geomSum p 5 < 2 * p ^ 5 := by
        have hp6 : p ^ 6 = p * p ^ 5 := by ring
        have hp2' : p ≤ 2 * (p - 1) := by omega
        have hmul : (p - 1) * geomSum p 5 < (p - 1) * (2 * p ^ 5) := by nlinarith
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hy3 : y ^ 3 < 200000000 := by rw [← hS, hSval]; omega
      by_contra hgt
      have : 616 ≤ y := by omega
      have : 616 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left this 3
      omega
    have hp_ok := allRange_spec checkT6Pow5One 7 2 38 cert_t6_pow5 p hp2 (by omega)
    simp only [checkT6Pow5One] at hp_ok
    have hy_ok := allRange_spec _ 11 2 614 hp_ok y hy2 (by omega)
    have hyeq : Nat.beq (Nat.mul (Nat.mul y y) y) (geomSum p 5) = true := by
      simp only [Nat.beq_eq, nat_mul_eq]
      rw [← hSval, hS]; ring
    simp only [hyeq, ↓reduceIte] at hy_ok
    have hsq : isSq (Nat.mul (Nat.add (Nat.pow p 5) 1) y) = true :=
      isSq_eq_true_of_sq (by simpa [nat_mul_eq, nat_add_eq, nat_pow_eq] using hs)
    rw [hsq] at hy_ok
    exact Bool.noConfusion hy_ok
  · -- Subcase n = p^2 * q (p != q primes)
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hp7071 : p ≤ 7071 := by
      have : 2 * p ^ 2 ≤ p ^ 2 * q := by nlinarith
      nlinarith
    have hcop : Nat.Coprime (p ^ 2) q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
    have hSval : ArithmeticFunction.sigma 1 (p ^ 2 * q) = (p * p + p + 1) * (q + 1) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
      have h1 : ArithmeticFunction.sigma 1 (p ^ 2) = p * p + p + 1 := by
        rw [sigma_prime_pow_eq_geomSum hp, geomSum_eq_sum]
        simp [Finset.sum_range_succ]; ring
      have h2 : ArithmeticFunction.sigma 1 q = q + 1 := by
        have := sigma_prime_pow_eq_geomSum (e := 1) hq
        rw [pow_one, geomSum_eq_sum] at this
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one] at this
        omega
      rw [h1, h2]
    have hy615 : y ≤ 615 := by
      have h37 : 3 * ((p * p + p + 1) * (q + 1)) ≤ 7 * (p ^ 2 * q) := by
        by_cases hpeq2 : p = 2
        · subst hpeq2; have hq3 : 3 ≤ q := by omega
          nlinarith
        · have hp3 : 3 ≤ p := by omega
          have hA : 9 * (p * p + p + 1) ≤ 14 * (p * p) := by nlinarith
          have hB : 2 * (q + 1) ≤ 3 * q := by omega
          have hAB : 18 * ((p * p + p + 1) * (q + 1)) ≤ 42 * (p * p * q) := by nlinarith
          have hsqp : p ^ 2 = p * p := by ring
          nlinarith
      have hy3 : 3 * y ^ 3 ≤ 7 * 100000000 := by
        rw [← hS, hSval]; nlinarith
      by_contra hgt
      have : 616 ≤ y := by omega
      have : 616 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left this 3
      omega
    have hM_dvd_y3 : y ^ 3 ∣ M615 := by
      have h := allRange_spec _ 11 2 614 cert_m615_dvd y hy2 (by omega)
      simp only [Nat.beq_eq, nat_mod_eq, nat_mul_eq] at h
      have hmod : M615 % (y ^ 3) = 0 := by simpa [show y * y * y = y ^ 3 by ring] using h
      exact Nat.dvd_of_mod_eq_zero hmod
    have hA_dvd_y3 : (p * p + p + 1) ∣ y ^ 3 := ⟨q + 1, by rw [← hS, hSval]⟩
    have hA_dvd_M : (p * p + p + 1) ∣ M615 := dvd_trans hA_dvd_y3 hM_dvd_y3
    have hp_ok : checkT6OneP p = true := by
      have hcert := cert_t6_p2q
      simp only [checkT6P2Q, Bool.and_eq_true] at hcert
      by_cases hpeq2 : p = 2
      · subst hpeq2; exact hcert.1
      · have hpodd : p % 2 = 1 := by
          have h2 : ¬ 2 ∣ p := fun h => hpeq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
          omega
        set k := p / 2
        have hpk : 2 * k + 1 = p := by omega
        have hk1 : 1 ≤ k := by omega
        have hk3535 : k < 1 + 3535 := by omega
        have := allRange_spec _ 13 1 3535 hcert.2 k hk1 hk3535
        simpa [nat_mul_eq, nat_add_eq, hpk] using this
    simp only [checkT6OneP, smallPrimeOk_of_prime hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      nat_mul_eq, nat_add_eq, nat_mod_eq] at hp_ok
    have hMmod : Nat.beq (M615 % (p * p + p + 1)) 0 = true := by
      rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hA_dvd_M
    simp only [hMmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp_ok
    have hy_ok := allRange_spec _ 11 2 614 hp_ok y hy2 (by omega)
    simp only [nat_div_eq, nat_sub_eq] at hy_ok
    have hy3_eq : y * y * y = (p * p + p + 1) * (q + 1) := by
      rw [show y * y * y = y ^ 3 by ring, ← hS, hSval]
    have hmod_y3 : Nat.beq ((y * y * y) % (p * p + p + 1)) 0 = true := by
      simp only [Nat.beq_eq, hy3_eq, Nat.mul_mod_right]
    have hdiv_y3 : (y * y * y) / (p * p + p + 1) = q + 1 := by
      rw [hy3_eq, Nat.mul_div_cancel_left _ (by nlinarith)]
    have hq1_gt2 : ¬ Nat.ble (q + 1) 2 = true := by simp [Nat.ble_eq]; omega
    have hq_ne_p : ¬ Nat.beq (q + 1 - 1) p = true := by simp [Nat.beq_eq]; omega
    have hn_le' : ¬ Nat.ble 100000001 (p * p * (q + 1 - 1)) = true := by
      simp only [Nat.ble_eq, show q + 1 - 1 = q by omega, show p * p * q = p ^ 2 * q by ring]; omega
    simp only [hmod_y3, hdiv_y3, hq1_gt2, hq_ne_p, hn_le', Bool.false_eq_true, ↓reduceIte] at hy_ok
    have hsq : isSq ((p * p * (q + 1 - 1) + 1) * y) = true :=
      isSq_eq_true_of_sq (by rw [← hs, show q + 1 - 1 = q by omega]; ring)
    rw [hsq] at hy_ok
    exact Bool.noConfusion hy_ok

-- Section 6: Case t >= 8 (m >= 4)

def divOut (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, e => (x, e)
  | fuel + 1, x, e =>
    if Nat.beq (Nat.mod x p) 0 then divOut p fuel (Nat.div x p) (Nat.add e 1)
    else (x, e)

def factorPrimes : List ℕ → ℕ → List (ℕ × ℕ)
  | [], x => if Nat.ble 2 x then [(x, 1)] else []
  | p :: ps, x =>
    let (x', e) := divOut p 9 x 0
    let rest := factorPrimes ps x'
    if Nat.ble 1 e then (p, e) :: rest else rest

def factor160 (y : ℕ) : List (ℕ × ℕ) := factorPrimes [2, 3, 5, 7, 11] y

def evalFac : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => Nat.mul (Nat.pow p e) (evalFac rest)

def isPrimeSmall (p : ℕ) : Bool :=
  Nat.ble 2 p && allRange (fun d => !Nat.beq (Nat.mod p d) 0) 9 2 (Nat.sub p 2)

theorem cert_fac160 :
    allRange (fun y => Nat.beq (evalFac (factor160 y)) y &&
      (factor160 y).all (fun pe => isPrimeSmall pe.1)) 9 2 159 = true := by decide +kernel

lemma isPrimeSmall_spec {p : ℕ} (h : isPrimeSmall p = true) : p.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, Nat.ble_eq, nat_sub_eq] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun d hlt hd => ?_⟩
  by_contra hne
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hok := allRange_spec _ 9 2 (p - 2) h.2 d (by omega) (by omega)
  simp only [Bool.not_eq_true', nat_beq_eq_false_iff, nat_mod_eq] at hok
  exact hok (Nat.mod_eq_zero_of_dvd hd)

lemma factor160_spec {y : ℕ} (hy1 : 2 ≤ y) (hy2 : y ≤ 160) :
    evalFac (factor160 y) = y ∧ ∀ pe ∈ factor160 y, pe.1.Prime := by
  have h := allRange_spec _ 9 2 159 cert_fac160 y hy1 (by omega)
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  exact ⟨h.1, fun pe hpe => isPrimeSmall_spec (h.2 pe hpe)⟩

lemma evalFac_powFac (m : ℕ) :
    ∀ fac : List (ℕ × ℕ), evalFac (fac.map fun pe => (pe.1, Nat.mul pe.2 m)) = (evalFac fac) ^ m
  | [] => by simp [evalFac]
  | (p, e) :: rest => by
      simp only [List.map_cons, evalFac]
      rw [evalFac_powFac m rest, nat_mul_eq, nat_mul_eq, nat_mul_eq, nat_pow_eq, nat_pow_eq, mul_pow, pow_mul]

def addPrimePowLe (lim p : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, pw, ds, acc =>
    ds.foldl (fun a d => let v := Nat.mul d pw; if Nat.ble v lim then v :: a else a) acc
  | e + 1, pw, ds, acc =>
    let acc' := ds.foldl (fun a d => let v := Nat.mul d pw; if Nat.ble v lim then v :: a else a) acc
    let pw' := Nat.mul pw p
    if Nat.ble pw' lim then addPrimePowLe lim p e pw' ds acc' else acc'

def divsOfFacLe (lim : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := divsOfFacLe lim rest
    addPrimePowLe lim p e 1 ds []

lemma mem_foldl_mul_le (lim pw : ℕ) :
    ∀ (ds acc : List ℕ),
      (∀ x ∈ acc, x ∈ ds.foldl (fun a d => let v := Nat.mul d pw; if Nat.ble v lim then v :: a else a) acc) ∧
      (∀ d ∈ ds, d * pw ≤ lim → d * pw ∈ ds.foldl (fun a d => let v := Nat.mul d pw; if Nat.ble v lim then v :: a else a) acc)
  | [], acc => ⟨fun _ hx => hx, fun _ hd => by simp at hd⟩
  | d0 :: ds, acc => by
      simp only [List.foldl_cons]
      set acc1 := if Nat.ble (Nat.mul d0 pw) lim then Nat.mul d0 pw :: acc else acc
      have ⟨ih1, ih2⟩ := mem_foldl_mul_le lim pw ds acc1
      constructor
      · intro x hx
        apply ih1
        dsimp [acc1]
        split_ifs
        · exact List.mem_cons_of_mem _ hx
        · exact hx
      · intro d hd hle
        rcases List.mem_cons.mp hd with rfl | hds
        · apply ih1
          dsimp only [acc1]
          split_ifs with h
          · simp only [nat_mul_eq]; exact List.mem_cons_self
          · exact absurd (by rw [nat_mul_eq, Nat.ble_eq]; exact hle) h
        · exact ih2 d hds hle

lemma mem_addPrimePowLe (lim p : ℕ) :
    ∀ (e pw : ℕ) (ds acc : List ℕ),
      (∀ x ∈ acc, x ∈ addPrimePowLe lim p e pw ds acc) ∧
      (∀ d ∈ ds, 1 ≤ d → ∀ i ≤ e, d * (pw * p ^ i) ≤ lim →
        d * (pw * p ^ i) ∈ addPrimePowLe lim p e pw ds acc)
  | 0, pw, ds, acc => by
      have ⟨h1, h2⟩ := mem_foldl_mul_le lim pw ds acc
      refine ⟨h1, fun d hd _ i hi hle => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      have hmul : d * (pw * p ^ 0) = d * pw := by simp
      rw [hmul] at hle ⊢
      exact h2 d hd hle
  | e + 1, pw, ds, acc => by
      simp only [addPrimePowLe]
      set acc' := ds.foldl (fun a d => let v := Nat.mul d pw; if Nat.ble v lim then v :: a else a) acc
      have ⟨hf1, hf2⟩ := mem_foldl_mul_le lim pw ds acc
      have ⟨ih1, ih2⟩ := mem_addPrimePowLe lim p e (Nat.mul pw p) ds acc'
      constructor
      · intro x hx
        split_ifs
        · exact ih1 x (hf1 x hx)
        · exact hf1 x hx
      · intro d hd hd1 i hi hle
        cases i with
        | zero =>
            have hmul : d * (pw * p ^ 0) = d * pw := by simp
            rw [hmul] at hle ⊢
            have hmem : d * pw ∈ acc' := hf2 d hd hle
            split_ifs
            · exact ih1 _ hmem
            · exact hmem
        | succ j =>
            have hmul : d * (pw * p ^ (j + 1)) = d * (Nat.mul pw p * p ^ j) := by
              rw [nat_mul_eq]; ring
            have hpw' : pw * p ≤ lim := by
              by_cases hp0 : p = 0
              · subst hp0; simp
              · have h1 : 1 ≤ p ^ j := Nat.one_le_pow j p (Nat.pos_of_ne_zero hp0)
                have h2 : pw * p ≤ (pw * p) * p ^ j := Nat.le_mul_of_pos_right _ h1
                have h3 : (pw * p) * p ^ j ≤ d * ((pw * p) * p ^ j) := Nat.le_mul_of_pos_left _ hd1
                have h4 : d * ((pw * p) * p ^ j) = d * (pw * p ^ (j + 1)) := by ring
                omega
            have hble : Nat.ble (Nat.mul pw p) lim = true := by rw [nat_mul_eq, Nat.ble_eq]; exact hpw'
            simp only [hble, ↓reduceIte]
            rw [hmul] at hle ⊢
            exact ih2 d hd hd1 j (by omega) hle

lemma mem_divsOfFacLe (lim : ℕ) :
    ∀ (fac : List (ℕ × ℕ)), (∀ pe ∈ fac, pe.1.Prime) →
      ∀ d, 1 ≤ d → d ≤ lim → d ∣ evalFac fac → d ∈ divsOfFacLe lim fac
  | [], _, d, _, _, hdvd => by
      simp only [evalFac] at hdvd
      have : d = 1 := Nat.eq_one_of_dvd_one hdvd
      simp [divsOfFacLe, this]
  | (p, e) :: rest, hpr, d, hd1, hdlim, hdvd => by
      have hp : p.Prime := hpr (p, e) (by simp)
      have hrest : ∀ pe ∈ rest, pe.1.Prime := fun pe hpe => hpr pe (by simp [hpe])
      simp only [evalFac, nat_mul_eq, nat_pow_eq] at hdvd
      obtain ⟨k1, k2, hk1, hk2, hmul⟩ := Nat.dvd_mul.mp hdvd
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hk1
      have hk2_pos : 1 ≤ k2 := by
        by_contra h0
        have hk2z : k2 = 0 := by omega
        rw [hk2z, mul_zero] at hmul
        omega
      have hk2_le : k2 ≤ lim := by
        have hp_pos : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
        have : k2 ≤ p ^ i * k2 := Nat.le_mul_of_pos_left _ hp_pos
        omega
      have hk2_mem : k2 ∈ divsOfFacLe lim rest := mem_divsOfFacLe lim rest hrest k2 hk2_pos hk2_le hk2
      simp only [divsOfFacLe]
      have hstep := (mem_addPrimePowLe lim p e 1 (divsOfFacLe lim rest) []).2 k2 hk2_mem hk2_pos i hi
      have heq : k2 * (1 * p ^ i) = d := by rw [one_mul, mul_comm]; exact hmul
      rw [heq] at hstep
      exact hstep hdlim

def findPAux (e d : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if Nat.ble (Nat.add hi 1) lo then none
    else
      let mid := Nat.div (Nat.add lo hi) 2
      let v := geomSum mid e
      if Nat.beq v d then some mid
      else if Nat.ble (Nat.add v 1) d then findPAux e d fuel (Nat.add mid 1) hi
      else if Nat.beq mid 0 then none
      else findPAux e d fuel lo (Nat.sub mid 1)

lemma findPAux_spec (e d p : ℕ) (he : 1 ≤ e) (hp : geomSum p e = d) :
    ∀ fuel lo hi, lo ≤ p → p ≤ hi → hi - lo + 1 < 2 ^ fuel → findPAux e d fuel lo hi = some p
  | 0, lo, hi, _, _, hlt => by simp at hlt
  | fuel + 1, lo, hi, hlo, hhi, hlt => by
      have hle : ¬ Nat.ble (Nat.add hi 1) lo = true := by rw [nat_add_eq, Nat.ble_eq]; omega
      simp only [findPAux, hle, Bool.false_eq_true, ↓reduceIte, nat_div_eq, nat_add_eq, nat_sub_eq]
      set mid := (lo + hi) / 2
      by_cases hveq : geomSum mid e = d
      · have hmp : mid = p := by
          rcases lt_trichotomy mid p with h | h | h
          · exact absurd (hveq.trans hp.symm) (ne_of_lt (geomSum_strictMono he h))
          · exact h
          · exact absurd (hp.trans hveq.symm) (ne_of_lt (geomSum_strictMono he h))
        have hbeq : Nat.beq (geomSum mid e) d = true := by rw [Nat.beq_eq]; exact hveq
        rw [hbeq, if_pos rfl, hmp]
      · have hbeq : ¬ Nat.beq (geomSum mid e) d = true := by rw [Nat.beq_eq]; exact hveq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hvlt : geomSum mid e < d
        · have hble : Nat.ble (geomSum mid e + 1) d = true := by rw [Nat.ble_eq]; omega
          have hmp : mid < p := by
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
            · exact hveq hp
            · exact absurd (hp ▸ hvlt) (not_lt_of_gt (geomSum_strictMono he hgt))
          simp only [hble, ↓reduceIte]
          exact findPAux_spec e d p he hp fuel (mid + 1) hi (by omega) hhi
            (by rw [pow_succ] at hlt; omega)
        · have hble : ¬ Nat.ble (geomSum mid e + 1) d = true := by rw [Nat.ble_eq]; omega
          have hmp : p < mid := by
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt'
            · exact hveq hp
            · exact hvlt (hp ▸ geomSum_strictMono he hlt')
          have hmid0 : ¬ Nat.beq mid 0 = true := by rw [Nat.beq_eq]; omega
          simp only [hble, hmid0, Bool.false_eq_true, ↓reduceIte]
          exact findPAux_spec e d p he hp fuel lo (mid - 1) hlo (by omega)
            (by rw [pow_succ] at hlt; omega)

def findP (e d : ℕ) : Option ℕ :=
  if Nat.beq e 1 then
    if Nat.ble 3 d then some (Nat.sub d 1) else none
  else if Nat.beq e 2 then
    if Nat.ble 7 d then
      let disc := Nat.sub (Nat.mul 4 d) 3
      if isSq disc then findPAux 2 d 16 2 24495 else none
    else none
  else
    let hi := if Nat.beq e 3 then 843 else if Nat.beq e 4 then 156 else if Nat.beq e 5 then 56 else 29
    if Nat.ble (Nat.sub (Nat.pow 2 (Nat.add e 1)) 1) d then findPAux e d 11 2 hi else none

lemma findP_spec {p e d : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) (hd : geomSum p e = d)
    (hd_lt : d < 600000000) : findP e d = some p := by
  have hp_pow_le : p ^ e ≤ d := by
    rw [← hd, geomSum_eq_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  by_cases he1 : e = 1
  · subst he1
    have hd_eq : d = p + 1 := by rw [← hd, geomSum_eq_sum]; simp [Finset.sum_range_succ]; omega
    simp [findP, Nat.ble_eq, hd_eq, show 3 ≤ p + 1 by omega]
  · by_cases he2 : e = 2
    · subst he2
      have hd_eq : d = p * p + p + 1 := by rw [← hd, geomSum_eq_sum]; simp [Finset.sum_range_succ]; ring
      have hd7 : 7 ≤ d := by nlinarith
      have hdisc : Nat.sub (Nat.mul 4 d) 3 = (2 * p + 1) * (2 * p + 1) := by
        rw [nat_sub_eq, nat_mul_eq, hd_eq]
        have : 4 * (p * p + p + 1) = (2 * p + 1) * (2 * p + 1) + 3 := by ring
        omega
      have hsq : isSq (Nat.sub (Nat.mul 4 d) 3) = true := isSq_eq_true_of_sq hdisc
      have hp_le : p ≤ 24495 := by nlinarith
      simp only [findP, show Nat.beq 2 1 = false by decide, show Nat.beq 2 2 = true by decide,
        Bool.false_eq_true, ↓reduceIte, show Nat.ble 7 d = true by rw [Nat.ble_eq]; omega, hsq]
      exact findPAux_spec 2 d p (by omega) hd 16 2 24495 hp hp_le (by decide)
    · have he3 : 3 ≤ e := by omega
      have hge2 : 2 ^ (e + 1) - 1 ≤ d := hd ▸ geomSum_ge_pow_two p e hp
      have hb1 : Nat.beq e 1 = false := nat_beq_eq_false_iff.mpr (by omega)
      have hb2 : Nat.beq e 2 = false := nat_beq_eq_false_iff.mpr (by omega)
      have hble : Nat.ble (Nat.sub (Nat.pow 2 (Nat.add e 1)) 1) d = true := by
        rw [nat_sub_eq, nat_pow_eq, nat_add_eq, Nat.ble_eq]; exact hge2
      simp only [findP, hb1, hb2, Bool.false_eq_true, ↓reduceIte, hble]
      by_cases he3' : e = 3
      · subst he3'
        have hp_le : p ≤ 843 := by
          by_contra hgt; have : 844 ≤ p := by omega
          have : 844 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left this 3; omega
        simp only [show Nat.beq 3 3 = true by decide, ↓reduceIte]
        exact findPAux_spec 3 d p (by omega) hd 11 2 843 hp hp_le (by decide)
      · by_cases he4 : e = 4
        · subst he4
          have hp_le : p ≤ 156 := by
            by_contra hgt; have : 157 ≤ p := by omega
            have : 157 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left this 4; omega
          simp only [show Nat.beq 4 3 = false by decide, show Nat.beq 4 4 = true by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact findPAux_spec 4 d p (by omega) hd 11 2 156 hp hp_le (by decide)
        · by_cases he5 : e = 5
          · subst he5
            have hp_le : p ≤ 56 := by
              by_contra hgt; have : 57 ≤ p := by omega
              have : 57 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left this 5; omega
            simp only [show Nat.beq 5 3 = false by decide, show Nat.beq 5 4 = false by decide,
              show Nat.beq 5 5 = true by decide, Bool.false_eq_true, ↓reduceIte]
            exact findPAux_spec 5 d p (by omega) hd 11 2 56 hp hp_le (by decide)
          · have he6 : 6 ≤ e := by omega
            have hp_le : p ≤ 29 := by
              by_contra hgt; have : 30 ≤ p := by omega
              have h1 : 30 ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left this 6
              have h2 : p ^ 6 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he6
              omega
            have hb3 : Nat.beq e 3 = false := nat_beq_eq_false_iff.mpr (by omega)
            have hb4 : Nat.beq e 4 = false := nat_beq_eq_false_iff.mpr (by omega)
            have hb5 : Nat.beq e 5 = false := nat_beq_eq_false_iff.mpr (by omega)
            simp only [hb3, hb4, hb5, Bool.false_eq_true, ↓reduceIte]
            exact findPAux_spec e d p (by omega) hd 11 2 29 hp hp_le (by decide)

def buildPP (exps : List ℕ) (ds : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ds.foldl (fun acc d =>
    if Nat.ble d 2 then acc
    else
      exps.foldl (fun acc2 e =>
        match findP e d with
        | none => acc2
        | some p =>
          if smallPrimeOk p then (d, p, e, Nat.pow p e) :: acc2 else acc2) acc) []

lemma mem_buildPP_inner (d : ℕ) :
    ∀ (exps : List ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ x ∈ acc, x ∈ exps.foldl (fun acc2 e =>
        match findP e d with
        | none => acc2
        | some p => if smallPrimeOk p then (d, p, e, Nat.pow p e) :: acc2 else acc2) acc) ∧
      (∀ e ∈ exps, ∀ p, findP e d = some p → smallPrimeOk p = true →
        (d, p, e, Nat.pow p e) ∈ exps.foldl (fun acc2 e =>
          match findP e d with
          | none => acc2
          | some p => if smallPrimeOk p then (d, p, e, Nat.pow p e) :: acc2 else acc2) acc)
  | [], acc => ⟨fun _ hx => hx, fun _ he => by simp at he⟩
  | e0 :: rest, acc => by
      simp only [List.foldl_cons]
      set acc1 := match findP e0 d with
        | none => acc
        | some p => if smallPrimeOk p then (d, p, e0, Nat.pow p e0) :: acc else acc
      have ⟨ih1, ih2⟩ := mem_buildPP_inner d rest acc1
      constructor
      · intro x hx
        apply ih1
        dsimp [acc1]
        cases hq : findP e0 d with
        | none => exact hx
        | some q =>
            simp only
            split_ifs
            · exact List.mem_cons_of_mem _ hx
            · exact hx
      · intro e he p hfp hsp
        rcases List.mem_cons.mp he with rfl | hrest
        · apply ih1
          simp [acc1, hfp, hsp]
        · exact ih2 e hrest p hfp hsp

lemma mem_buildPP_aux (exps : List ℕ) :
    ∀ (ds : List ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ x ∈ acc, x ∈ ds.foldl (fun acc d =>
        if Nat.ble d 2 then acc
        else exps.foldl (fun acc2 e =>
          match findP e d with
          | none => acc2
          | some p => if smallPrimeOk p then (d, p, e, Nat.pow p e) :: acc2 else acc2) acc) acc) ∧
      (∀ d ∈ ds, 3 ≤ d → ∀ e ∈ exps, ∀ p, findP e d = some p → smallPrimeOk p = true →
        (d, p, e, Nat.pow p e) ∈ ds.foldl (fun acc d =>
          if Nat.ble d 2 then acc
          else exps.foldl (fun acc2 e =>
            match findP e d with
            | none => acc2
            | some p => if smallPrimeOk p then (d, p, e, Nat.pow p e) :: acc2 else acc2) acc) acc)
  | [], acc => ⟨fun _ hx => hx, fun _ hd => by simp at hd⟩
  | d0 :: rest, acc => by
      simp only [List.foldl_cons]
      set acc1 := if Nat.ble d0 2 then acc else exps.foldl (fun acc2 e =>
        match findP e d0 with
        | none => acc2
        | some p => if smallPrimeOk p then (d0, p, e, Nat.pow p e) :: acc2 else acc2) acc
      have ⟨ih1, ih2⟩ := mem_buildPP_aux exps rest acc1
      have ⟨in1, in2⟩ := mem_buildPP_inner d0 exps acc
      constructor
      · intro x hx
        apply ih1
        dsimp [acc1]
        split_ifs
        · exact hx
        · exact in1 x hx
      · intro d hd hd3 e he p hfp hsp
        rcases List.mem_cons.mp hd with rfl | hrest
        · apply ih1
          have hnot2 : ¬ Nat.ble d 2 = true := by simp [Nat.ble_eq]; omega
          simp only [acc1, hnot2, Bool.false_eq_true, ↓reduceIte]
          exact in2 e he p hfp hsp
        · exact ih2 d hrest hd3 e he p hfp hsp

lemma mem_buildPP {exps ds : List ℕ} {d e p : ℕ}
    (hd : d ∈ ds) (hd3 : 3 ≤ d) (he : e ∈ exps) (hfp : findP e d = some p) (hsp : smallPrimeOk p = true) :
    (d, p, e, Nat.pow p e) ∈ buildPP exps ds :=
  (mem_buildPP_aux exps ds []).2 d hd hd3 e he p hfp hsp

def checkLast (y remS remT curN : ℕ) : Bool :=
  match findP (Nat.sub remT 1) remS with
  | none => true
  | some p =>
    if !smallPrimeOk p || Nat.beq (Nat.mod curN p) 0 then true
    else
      let pe := Nat.pow p (Nat.sub remT 1)
      let nn := Nat.mul curN pe
      if Nat.ble 100000001 nn then true
      else if Nat.beq nn 311903 && Nat.beq y 24 then true
      else !isSq (Nat.mul (Nat.add nn 1) y)

def checkDFS (y : ℕ) (pp : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, minD, minP, remS, remT, curN =>
    let okLast :=
      if Nat.ble minD remS then checkLast y remS remT curN else true
    if !okLast then false
    else if Nat.ble remT 3 then true
    else
      pp.all fun entry =>
        let d := entry.1
        let p := entry.2.1
        let e := entry.2.2.1
        let pe := entry.2.2.2
        if (Nat.ble (Nat.add minD 1) d || (Nat.beq d minD && Nat.ble (Nat.add minP 1) p)) &&
           Nat.ble (Nat.mul d d) remS &&
           Nat.beq (Nat.mod remS d) 0 &&
           Nat.beq (Nat.mod remT (Nat.add e 1)) 0 &&
           Nat.ble (Nat.mul curN pe) 100000000 &&
           !Nat.beq (Nat.mod curN p) 0 then
          checkDFS y pp fuel d p (Nat.div remS d) (Nat.div remT (Nat.add e 1)) (Nat.mul curN pe)
        else true

def validProperExps (t : ℕ) : List ℕ :=
  (List.range (Nat.sub t 1)).filter fun e => Nat.ble 1 e && Nat.beq (Nat.mod t (Nat.add e 1)) 0

def sBound (m : ℕ) : ℕ :=
  if Nat.beq m 4 then 250000000
  else if Nat.beq m 5 || Nat.beq m 7 then 300000000
  else if Nat.beq m 6 then 375000000
  else 600000000

def checkOneMY (m y : ℕ) : Bool :=
  let S := Nat.pow y m
  if Nat.ble (Nat.add (sBound m) 1) S then true
  else
    let t := Nat.mul 2 m
    let lim := Nat.add (approxSqrt S) 1
    if Nat.ble (Nat.add (Nat.mul lim lim) 1) S then false
    else
      let ds := divsOfFacLe lim ((factor160 y).map fun pe => (pe.1, Nat.mul pe.2 m))
      let pp := buildPP (validProperExps t) ds
      checkDFS y pp 9 3 0 S t 1

def checkTGe8ForM (m : ℕ) : Bool :=
  let ymax :=
    if Nat.beq m 4 then 125
    else if Nat.beq m 5 then 49
    else if Nat.beq m 6 then 26
    else 17
  allRange (checkOneMY m) 8 2 (Nat.sub ymax 1)

theorem cert_tge8_m4_a : allRange (checkOneMY 4) 7 2 58 = true := by decide +kernel
theorem cert_tge8_m4_b : allRange (checkOneMY 4) 6 60 30 = true := by decide +kernel
theorem cert_tge8_m4_c : allRange (checkOneMY 4) 6 90 20 = true := by decide +kernel
theorem cert_tge8_m4_d : allRange (checkOneMY 4) 5 110 16 = true := by decide +kernel
theorem cert_tge8_m5_29 : allRange checkTGe8ForM 6 5 25 = true := by decide +kernel

lemma checkDFS_spec (y s n : ℕ) (f : ℕ → ℕ) (pp : List (ℕ × ℕ × ℕ × ℕ))
    (hnle : n ≤ 100000000) (hs : (n + 1) * y = s * s) :
    ∀ (L : List ℕ) (fuel minD minP remS remT curN : ℕ),
      L ≠ [] → L.length ≤ fuel →
      L.Pairwise (fun p q => geomSum p (f p) < geomSum q (f q) ∨
        (geomSum p (f p) = geomSum q (f q) ∧ p < q)) →
      (∀ p ∈ L, p.Prime ∧ 1 ≤ f p) →
      (∀ p ∈ L, minD < geomSum p (f p) ∨ (geomSum p (f p) = minD ∧ minP < p)) →
      (∀ p ∈ L, ¬ p ∣ curN) →
      remS = (L.map (fun p => geomSum p (f p))).prod →
      remS < 600000000 →
      remT = (L.map (fun p => f p + 1)).prod →
      curN * (L.map (fun p => p ^ f p)).prod = n →
      (∀ p ∈ L, geomSum p (f p) * geomSum p (f p) ≤ remS → f p + 1 < remT →
        (geomSum p (f p), p, f p, Nat.pow p (f p)) ∈ pp) →
      checkDFS y pp fuel minD minP remS remT curN = true →
      n = 311903 ∧ y = 24
  | [], _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _, _ => (hne rfl).elim
  | [p], fuel, minD, minP, remS, remT, curN, _, hlen, _, hpr, hmin, hndvd, hremS, hSlt, hremT, hcurN, _, hchk => by
      cases fuel with
      | zero => simp at hlen
      | succ fuel' =>
          have ⟨hp, hfp⟩ := hpr p (by simp)
          have hp2 : 2 ≤ p := hp.two_le
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hremS hremT hcurN
          have hminp := hmin p (by simp)
          have hminD : minD ≤ remS := by rw [hremS]; rcases hminp with h | ⟨h, _⟩ <;> omega
          have hble : Nat.ble minD remS = true := by simp [Nat.ble_eq]; exact hminD
          simp only [checkDFS, hble, ↓reduceIte] at hchk
          have hlast : checkLast y remS remT curN = true := by
            by_contra hf
            have : checkLast y remS remT curN = false := Bool.eq_false_iff.mpr hf
            simp [this] at hchk
          simp only [checkLast] at hlast
          have hsub : Nat.sub remT 1 = f p := by rw [hremT]; simp
          rw [hsub] at hlast
          have hfp_find : findP (f p) remS = some p := findP_spec hp2 hfp hremS.symm hSlt
          rw [hfp_find] at hlast
          have hsp : smallPrimeOk p = true := smallPrimeOk_of_prime hp
          have hnd : ¬ Nat.beq (Nat.mod curN p) 0 = true := by
            simp only [Nat.beq_eq, nat_mod_eq]
            intro hmod; exact hndvd p (by simp) (Nat.dvd_of_mod_eq_zero hmod)
          have hnn : Nat.mul curN (Nat.pow p (f p)) = n := by simpa [nat_mul_eq, nat_pow_eq] using hcurN
          have hnotgt : ¬ Nat.ble 100000001 n = true := by simp [Nat.ble_eq]; omega
          simp only [hsp, Bool.not_true, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            hnn, hnotgt] at hlast
          have hsq : isSq (Nat.mul (Nat.add n 1) y) = true :=
            isSq_eq_true_of_sq (by simpa [nat_mul_eq, nat_add_eq] using hs)
          by_cases hhit : Nat.beq n 311903 && Nat.beq y 24
          · simp only [Bool.and_eq_true, Nat.beq_eq] at hhit; exact hhit
          · have hhitf : (Nat.beq n 311903 && Nat.beq y 24) = false := Bool.eq_false_iff.mpr hhit
            rw [hhitf] at hlast
            simp only [Bool.false_eq_true, ↓reduceIte, hsq, Bool.not_true] at hlast
  | p :: q :: rest, fuel, minD, minP, remS, remT, curN, _, hlen, hpw, hpr, hmin, hndvd, hremS, hSlt, hremT, hcurN, hpp, hchk => by
      cases fuel with
      | zero => simp at hlen
      | succ fuel' =>
          have ⟨hp, hfp⟩ := hpr p (by simp)
          have ⟨hq, hfq⟩ := hpr q (by simp)
          set dp := geomSum p (f p)
          set dq := geomSum q (f q)
          have hpw_cons := List.pairwise_cons.mp hpw
          have hpq_ord := hpw_cons.1 q (by simp)
          have hdp_le_dq : dp ≤ dq := by rcases hpq_ord with h | ⟨h, _⟩ <;> omega
          have hdp_pos : 1 ≤ dp := by
            have := geomSum_ge_pow_two p (f p) hp.two_le
            have : 2 ^ (f p + 1) ≥ 4 := by
              have : 2 ^ 2 ≤ 2 ^ (f p + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            omega
          have hrestS_pos : 1 ≤ (rest.map (fun r => geomSum r (f r))).prod :=
            List.one_le_prod_of_one_le fun x hx => by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
              have ⟨hpr_r, hfr⟩ := hpr r (by simp [hr])
              have := geomSum_ge_pow_two r (f r) hpr_r.two_le
              have : 2 ^ 2 ≤ 2 ^ (f r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
          have hrestT_pos : 1 ≤ (rest.map (fun r => f r + 1)).prod :=
            List.one_le_prod_of_one_le fun x hx => by
              obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; omega
          have hremS_eq : remS = dp * (dq * (rest.map (fun r => geomSum r (f r))).prod) := by
            simpa [dp, dq] using hremS
          have hremT_eq : remT = (f p + 1) * ((f q + 1) * (rest.map (fun r => f r + 1)).prod) := by
            simpa using hremT
          have hremT_gt3 : 4 ≤ remT := by
            rw [hremT_eq]
            have h1 : 2 ≤ f p + 1 := by omega
            have h2 : 2 ≤ f q + 1 := by omega
            have h3 : 2 ≤ (f q + 1) * (rest.map (fun r => f r + 1)).prod := by nlinarith
            nlinarith
          have hdp2 : dp * dp ≤ remS := by
            rw [hremS_eq]
            have : dp ≤ dq * (rest.map (fun r => geomSum r (f r))).prod := by nlinarith
            exact Nat.mul_le_mul_left dp this
          have hfp_lt : f p + 1 < remT := by
            rw [hremT_eq]
            have : 2 ≤ (f q + 1) * (rest.map (fun r => f r + 1)).prod := by nlinarith
            nlinarith
          have hmem_pp : (dp, p, f p, Nat.pow p (f p)) ∈ pp := hpp p (by simp) hdp2 hfp_lt
          simp only [checkDFS] at hchk
          have hnot_remT3 : ¬ Nat.ble remT 3 = true := by rw [Nat.ble_eq]; omega
          have hlast_ok : (if Nat.ble minD remS then checkLast y remS remT curN else true) = true := by
            by_contra hf
            have hf' : (if Nat.ble minD remS then checkLast y remS remT curN else true) = false :=
              Bool.eq_false_iff.mpr hf
            rw [hf'] at hchk
            exact Bool.noConfusion hchk
          rw [hlast_ok] at hchk
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_remT3,
            List.all_eq_true] at hchk
          have hstep := hchk (dp, p, f p, Nat.pow p (f p)) hmem_pp
          -- Verify all 6 guards on (dp, p, f p, p^(f p))
          have hg1 : (Nat.ble (Nat.add minD 1) dp || (Nat.beq dp minD && Nat.ble (Nat.add minP 1) p)) = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_add_eq]
            rcases hmin p (by simp) with h | ⟨h1, h2⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨h1, by omega⟩
          have hg2 : Nat.ble (Nat.mul dp dp) remS = true := by rw [nat_mul_eq, Nat.ble_eq]; exact hdp2
          have hg3 : Nat.beq (Nat.mod remS dp) 0 = true := by
            rw [nat_mod_eq, Nat.beq_eq, hremS_eq]; exact Nat.mul_mod_right _ _
          have hg4 : Nat.beq (Nat.mod remT (Nat.add (f p) 1)) 0 = true := by
            rw [nat_mod_eq, nat_add_eq, Nat.beq_eq, hremT_eq]; exact Nat.mul_mod_right _ _
          have hrestN_pos : 1 ≤ ((q :: rest).map (fun r => r ^ f r)).prod :=
            List.one_le_prod_of_one_le fun x hx => by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
              exact Nat.one_le_pow _ _ (hpr r (by simp [hr])).1.pos
          have hcurN_next : curN * p ^ f p * ((q :: rest).map (fun r => r ^ f r)).prod = n := by
            simpa [mul_assoc] using hcurN
          have hg5 : Nat.ble (Nat.mul curN (Nat.pow p (f p))) 100000000 = true := by
            rw [nat_mul_eq, nat_pow_eq, Nat.ble_eq]
            have : curN * p ^ f p ≤ n := by
              rw [← hcurN_next]; exact Nat.le_mul_of_pos_right _ hrestN_pos
            omega
          have hg6 : (!Nat.beq (Nat.mod curN p) 0) = true := by
            rw [Bool.not_eq_true', nat_beq_eq_false_iff, nat_mod_eq]
            intro hmod; exact hndvd p (by simp) (Nat.dvd_of_mod_eq_zero hmod)
          dsimp only at hstep
          rw [hg1, hg2, hg3, hg4, hg5, hg6] at hstep
          simp only [Bool.and_true, ↓reduceIte] at hstep
          have hremS_div : Nat.div remS dp = ((q :: rest).map (fun r => geomSum r (f r))).prod := by
            simp only [nat_div_eq, hremS_eq, List.map_cons, List.prod_cons]
            exact Nat.mul_div_cancel_left _ (by omega)
          have hremT_div : Nat.div remT (Nat.add (f p) 1) = ((q :: rest).map (fun r => f r + 1)).prod := by
            simp only [nat_div_eq, nat_add_eq, hremT_eq, List.map_cons, List.prod_cons]
            exact Nat.mul_div_cancel_left _ (by omega)
          have hremS_lt' : Nat.div remS dp < 600000000 := by
            have : Nat.div remS dp ≤ remS := Nat.div_le_self remS dp
            omega
          have hndvd_next : ∀ r ∈ q :: rest, ¬ r ∣ (Nat.mul curN (Nat.pow p (f p))) := by
            intro r hr hdiv
            simp only [nat_mul_eq, nat_pow_eq] at hdiv
            have hr_pr := (hpr r (by simp [hr])).1
            rcases hr_pr.dvd_mul.mp hdiv with h1 | h2
            · exact hndvd r (by simp [hr]) h1
            · have hrp : r ∣ p := hr_pr.dvd_of_dvd_pow h2
              have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr_pr hp).mp hrp
              have hord := hpw_cons.1 r hr
              rw [hreq] at hord
              rcases hord with h | ⟨_, h⟩ <;> omega
          exact checkDFS_spec y s n f pp hnle hs (q :: rest) fuel' dp p
            (Nat.div remS dp) (Nat.div remT (Nat.add (f p) 1)) (Nat.mul curN (Nat.pow p (f p)))
            (by simp) (by simp at hlen ⊢; omega) hpw_cons.2
            (fun r hr => hpr r (by simp [hr]))
            (fun r hr => (hpw_cons.1 r hr).imp id fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩)
            hndvd_next hremS_div hremS_lt' hremT_div
            (by simpa [nat_mul_eq, nat_pow_eq] using hcurN_next)
            (fun r hr hd2 hflt => hpp r (by simp [hr]) (le_trans hd2 (Nat.div_le_self remS dp))
              (lt_of_lt_of_le hflt (Nat.div_le_self remT _)))
            hstep

lemma sigma_le_250m_of_t8 {n : ℕ} (hn : 1 < n) (hnle : n ≤ 100000000) (ht : n.divisors.card = 8) :
    ArithmeticFunction.sigma 1 n ≤ 250000000 := by
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0] at ht
  set L := n.primeFactors.sort (· ≤ ·)
  have hsort : L.Pairwise (· < ·) := primeFactors_sort_strict
  have hpr : ∀ p ∈ L, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hepos : ∀ p ∈ L, 1 ≤ n.factorization p := fun p hp =>
    Nat.Prime.factorization_pos_of_dvd (hpr p hp) hn0
      (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp))
  have hprod_t : (L.map (fun p => n.factorization p + 1)).prod = 8 :=
    (list_prod_map_sort n.primeFactors (· ≤ ·) (fun p => n.factorization p + 1)).trans ht
  have hprod_n : (L.map (fun p => p ^ n.factorization p)).prod = n := by
    have hfac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    exact (list_prod_map_sort n.primeFactors (· ≤ ·) (fun p => p ^ n.factorization p)).trans hfac
  have hprod_S : (L.map (fun p => geomSum p (n.factorization p))).prod = ArithmeticFunction.sigma 1 n :=
    (list_prod_map_sort n.primeFactors (· ≤ ·) (fun p => geomSum p (n.factorization p))).trans
      (sigma_eq_prod_geomSum hn0).symm
  match L, hsort, hpr, hepos, hprod_t, hprod_n, hprod_S with
  | [], _, _, _, hprod_t, _, _ => simp at hprod_t
  | [p], _, hpr, _, _, hprod_n, hprod_S =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod_n hprod_S
      have hp := hpr p (by simp)
      have hgm := geomSum_mul_sub_one p (n.factorization p) hp.one_lt.le
      rw [pow_succ] at hgm
      have hp2 : 2 ≤ p := hp.two_le
      have hp2' : p ≤ 2 * (p - 1) := by omega
      have hmul : (p - 1) * geomSum p (n.factorization p) < (p - 1) * (2 * p ^ n.factorization p) := by nlinarith
      have hlt : geomSum p (n.factorization p) < 2 * p ^ n.factorization p := Nat.lt_of_mul_lt_mul_left hmul
      omega
  | [p, q], hsort, hpr, hepos, hprod_t, hprod_n, hprod_S =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod_t hprod_n hprod_S
      have hp := hpr p (by simp)
      have hq := hpr q (by simp)
      have hp1 := hepos p (by simp)
      have hq1 := hepos q (by simp)
      have hpq : p < q := (List.pairwise_cons.mp hsort).1 q (by simp)
      have hcases : (n.factorization p = 3 ∧ n.factorization q = 1) ∨
          (n.factorization p = 1 ∧ n.factorization q = 3) := by
        have : n.factorization p ≤ 7 := by nlinarith
        interval_cases (n.factorization p) <;> omega
      have h25 : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b →
          2 * (geomSum a 3 * geomSum b 1) ≤ 5 * (a ^ 3 * b) := by
        intro a b ha hb hab
        rw [geomSum_three, geomSum_one]
        have ha2 : 2 ≤ a := ha.two_le
        have hb2 : 2 ≤ b := hb.two_le
        by_cases haeq : a = 2
        · subst haeq; have hb3 : 3 ≤ b := by omega
          nlinarith
        · have ha3 : 3 ≤ a := by omega
          have h1 : 3 * (a ^ 3 + a ^ 2 + a + 1) ≤ 5 * a ^ 3 := by
            have ha_sq : 3 * a ^ 2 ≤ a ^ 3 := by nlinarith
            have ha_lin : 3 * a + 3 ≤ a ^ 3 := by nlinarith
            nlinarith
          have h2 : 2 * (b + 1) ≤ 3 * b := by omega
          nlinarith
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hprod_n hprod_S
        have := h25 p q hp hq hpq.ne
        rw [pow_one] at hprod_n
        omega
      · rw [h1, h2] at hprod_n hprod_S
        have := h25 q p hq hp hpq.ne'
        rw [pow_one] at hprod_n
        have hScomm : geomSum p 1 * geomSum q 3 = geomSum q 3 * geomSum p 1 := mul_comm _ _
        have hncomm : p * q ^ 3 = q ^ 3 * p := mul_comm _ _
        omega
  | [p, q, r], hsort, hpr, hepos, hprod_t, hprod_n, hprod_S =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod_t hprod_n hprod_S
      have hp1 := hepos p (by simp)
      have hq1 := hepos q (by simp)
      have hr1 := hepos r (by simp)
      have hqr4 : 4 ≤ (n.factorization q + 1) * (n.factorization r + 1) := by nlinarith
      have hfp1 : n.factorization p = 1 := by nlinarith
      have hfq1 : n.factorization q = 1 := by
        rw [hfp1] at hprod_t; nlinarith
      have hfr1 : n.factorization r = 1 := by
        rw [hfp1, hfq1] at hprod_t; omega
      rw [hfp1, hfq1, hfr1] at hprod_n hprod_S
      rw [pow_one, pow_one, pow_one] at hprod_n
      rw [geomSum_one, geomSum_one, geomSum_one] at hprod_S
      have hge := sorted_primes_ge_P9 [p, q, r] hsort hpr
      have hp2 : 2 ≤ p := by simpa [P9] using hge 0 (by simp) (by decide)
      have hq3 : 3 ≤ q := by simpa [P9] using hge 1 (by simp) (by decide)
      have hr5 : 5 ≤ r := by simpa [P9] using hge 2 (by simp) (by decide)
      have h1 : 2 * (p + 1) ≤ 3 * p := by omega
      have h2 : 3 * (q + 1) ≤ 4 * q := by omega
      have h3 : 5 * (r + 1) ≤ 6 * r := by omega
      have h12 : 6 * ((p + 1) * (q + 1)) ≤ 12 * (p * q) := by
        have hm := Nat.mul_le_mul h1 h2
        linarith
      have h123 : 30 * ((p + 1) * (q + 1) * (r + 1)) ≤ 72 * (p * q * r) := by
        have hm := Nat.mul_le_mul h12 h3
        linarith
      have hmuln : p * (q * r) = p * q * r := by ring
      have hmulS : (p + 1) * ((q + 1) * (r + 1)) = (p + 1) * (q + 1) * (r + 1) := by ring
      omega
  | p :: q :: r :: w :: rest, _, _, hepos, hprod_t, _, _ =>
      simp only [List.map_cons, List.prod_cons] at hprod_t
      have hp1 : 2 ≤ n.factorization p + 1 := Nat.succ_le_succ (hepos p (by simp))
      have hq1 : 2 ≤ n.factorization q + 1 := Nat.succ_le_succ (hepos q (by simp))
      have hr1 : 2 ≤ n.factorization r + 1 := Nat.succ_le_succ (hepos r (by simp))
      have hw1 : 2 ≤ n.factorization w + 1 := Nat.succ_le_succ (hepos w (by simp))
      have hrest : 1 ≤ (rest.map (fun x => n.factorization x + 1)).prod :=
        List.one_le_prod_of_one_le fun x hx => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx; omega
      have h1 : 2 ≤ (n.factorization w + 1) * (rest.map (fun x => n.factorization x + 1)).prod :=
        Nat.mul_le_mul hw1 hrest
      have h2 : 4 ≤ (n.factorization r + 1) * ((n.factorization w + 1) * (rest.map (fun x => n.factorization x + 1)).prod) :=
        Nat.mul_le_mul hr1 h1
      have h3 : 8 ≤ (n.factorization q + 1) * ((n.factorization r + 1) * ((n.factorization w + 1) * (rest.map (fun x => n.factorization x + 1)).prod)) :=
        Nat.mul_le_mul hq1 h2
      have h4 : 16 ≤ (n.factorization p + 1) * ((n.factorization q + 1) * ((n.factorization r + 1) * ((n.factorization w + 1) * (rest.map (fun x => n.factorization x + 1)).prod))) :=
        Nat.mul_le_mul hp1 h3
      omega

lemma card_le_of_divisors_card {n : ℕ} (hn0 : n ≠ 0) :
    (n.divisors.card = 10 → n.primeFactors.card ≤ 2) ∧
    (n.divisors.card = 12 → n.primeFactors.card ≤ 3) ∧
    (n.divisors.card = 14 → n.primeFactors.card ≤ 2) := by
  have hprod : ∀ L : List ℕ, (∀ p ∈ L, 2 ≤ n.factorization p + 1) →
      (L.map (fun p => n.factorization p + 1)).prod = n.divisors.card →
      ∀ k, k ≤ L.length → ((L.take k).map (fun p => n.factorization p + 1)).prod ∣ n.divisors.card := by
    intro L _ hEq k _
    rw [← hEq]
    conv_rhs => rw [← List.take_append_drop k L, List.map_append, List.prod_append]
    exact dvd_mul_right _ _
  set L := n.primeFactors.sort (· ≤ ·)
  have hlen : L.length = n.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hge2 : ∀ p ∈ L, 2 ≤ n.factorization p + 1 := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
    have hpos := Nat.Prime.factorization_pos_of_dvd hpr hn0
      (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp))
    omega
  have hEq : (L.map (fun p => n.factorization p + 1)).prod = n.divisors.card := by
    rw [Nat.card_divisors hn0]
    exact list_prod_map_sort n.primeFactors (· ≤ ·) (fun p => n.factorization p + 1)
  have no3 : ∀ t : ℕ, (t = 10 ∨ t = 14) → n.divisors.card = t → n.primeFactors.card ≤ 2 := by
    intro t ht hcard
    by_contra hgt
    have h3 : 3 ≤ L.length := by omega
    have hdvd := hprod L hge2 hEq 3 h3
    rw [hcard] at hdvd
    have hL3 : L.take 3 = [L[0], L[1], L[2]] := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      simp only [List.getElem_take]
      have : i < 3 := by simpa using h2
      interval_cases i <;> rfl
    rw [hL3] at hdvd
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hdvd
    set a := n.factorization L[0] + 1
    set b := n.factorization L[1] + 1
    set c := n.factorization L[2] + 1
    have ha : 2 ≤ a := hge2 L[0] (List.getElem_mem _)
    have hb : 2 ≤ b := hge2 L[1] (List.getElem_mem _)
    have hc : 2 ≤ c := hge2 L[2] (List.getElem_mem _)
    have hle : a * b * c ≤ t := by
      have : a * (b * c) ≤ t := Nat.le_of_dvd (by rcases ht with rfl | rfl <;> omega) hdvd
      linarith
    have habc : a * (b * c) ∣ t := hdvd
    have hbc : 4 ≤ b * c := Nat.mul_le_mul hb hc
    have habc_ge : 8 ≤ a * (b * c) := Nat.mul_le_mul ha hbc
    rcases ht with rfl | rfl
    · have hle10 : a * (b * c) ≤ 10 := Nat.le_of_dvd (by decide) habc
      have heq10 : a * (b * c) = 10 := by
        have hcases : a * (b * c) = 8 ∨ a * (b * c) = 9 ∨ a * (b * c) = 10 := by omega
        rcases hcases with h | h | h <;> rw [h] at habc
        · exact absurd habc (by decide)
        · exact absurd habc (by decide)
        · exact h
      have ha_le : a ≤ 2 := by nlinarith
      have ha2 : a = 2 := by omega
      rw [ha2] at heq10
      have hbc5 : b * c = 5 := by omega
      have hb_le : b ≤ 2 := by nlinarith
      have hb2 : b = 2 := by omega
      rw [hb2] at hbc5; omega
    · have hle14 : a * (b * c) ≤ 14 := Nat.le_of_dvd (by decide) habc
      have heq14 : a * (b * c) = 14 := by
        have hcases : a * (b * c) = 8 ∨ a * (b * c) = 9 ∨ a * (b * c) = 10 ∨ a * (b * c) = 11 ∨
            a * (b * c) = 12 ∨ a * (b * c) = 13 ∨ a * (b * c) = 14 := by omega
        rcases hcases with h | h | h | h | h | h | h <;> rw [h] at habc
        · exact absurd habc (by decide)
        · exact absurd habc (by decide)
        · exact absurd habc (by decide)
        · exact absurd habc (by decide)
        · exact absurd habc (by decide)
        · exact absurd habc (by decide)
        · exact h
      have ha_le : a ≤ 3 := by nlinarith
      have hca : 4 ≤ a * c := Nat.mul_le_mul ha hc
      have hb_le : b ≤ 3 := by
        have : b * (a * c) = 14 := by linarith
        nlinarith
      have hab' : 4 ≤ a * b := Nat.mul_le_mul ha hb
      have hc_le : c ≤ 3 := by
        have : c * (a * b) = 14 := by linarith
        nlinarith
      interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
  refine ⟨no3 10 (Or.inl rfl), ?_, no3 14 (Or.inr rfl)⟩
  intro hcard
  by_contra hgt
  have h4 : 4 ≤ L.length := by omega
  have hdvd := hprod L hge2 hEq 4 h4
  rw [hcard] at hdvd
  have hL4 : L.take 4 = [L[0], L[1], L[2], L[3]] := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_take]
    have : i < 4 := by simpa using h2
    interval_cases i <;> rfl
  rw [hL4] at hdvd
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hdvd
  have h0 := hge2 L[0] (List.getElem_mem _)
  have h1 := hge2 L[1] (List.getElem_mem _)
  have h2 := hge2 L[2] (List.getElem_mem _)
  have h3 := hge2 L[3] (List.getElem_mem _)
  have h23 : 4 ≤ (n.factorization L[2] + 1) * (n.factorization L[3] + 1) := Nat.mul_le_mul h2 h3
  have h123 : 8 ≤ (n.factorization L[1] + 1) * ((n.factorization L[2] + 1) * (n.factorization L[3] + 1)) := Nat.mul_le_mul h1 h23
  have h0123 : 16 ≤ (n.factorization L[0] + 1) * ((n.factorization L[1] + 1) * ((n.factorization L[2] + 1) * (n.factorization L[3] + 1))) :=
    Nat.mul_le_mul h0 h123
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

lemma case_tge8 {n y s m : ℕ} (hn : 1 < n) (hnle : n ≤ 100000000) (hy2 : 2 ≤ y)
    (hm4 : 4 ≤ m) (hS : ArithmeticFunction.sigma 1 n = y ^ m)
    (hs : (n + 1) * y = s * s) (ht : n.divisors.card = 2 * m) :
    n = 311903 ∧ y = 24 := by
  have hn0 : n ≠ 0 := by omega
  have hcard8 : n.primeFactors.card ≤ 8 := primeFactors_card_le_eight (by omega) hnle
  -- Uniform bound S < 600000000
  have hS_lt_600 : y ^ m < 600000000 := by
    have h := sigma_mul_bound_of_card_le (K := 8) (num := 6) (den := 1) hn (by decide) (by decide) hcard8
      (by decide)
    rw [hS] at h; omega
  have hm29 : m ≤ 29 := by
    by_contra hgt
    have : 30 ≤ m := by omega
    have h1 : 2 ^ 30 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) this
    have h2 : 2 ^ m ≤ y ^ m := Nat.pow_le_pow_left hy2 m
    omega
  -- Tight S <= sBound m and y <= ymax(m)
  have hS_bound : y ^ m ≤ sBound m := by
    by_cases hm4' : m = 4
    · subst hm4'
      have := sigma_le_250m_of_t8 hn hnle (by omega)
      simpa [sBound, hS] using this
    · by_cases hm5 : m = 5
      · subst hm5
        have hc2 := (card_le_of_divisors_card hn0).1 (by omega)
        have h := sigma_mul_bound_of_card_le (K := 2) (num := 3) (den := 1) hn (by decide) (by decide) hc2
          (by decide)
        rw [hS] at h; simp [sBound]; omega
      · by_cases hm6 : m = 6
        · subst hm6
          have hc3 := (card_le_of_divisors_card hn0).2.1 (by omega)
          have h := sigma_mul_bound_of_card_le (K := 3) (num := 15) (den := 4) hn (by decide) (by decide) hc3
            (by decide)
          rw [hS] at h; simp [sBound]; omega
        · by_cases hm7 : m = 7
          · subst hm7
            have hc2 := (card_le_of_divisors_card hn0).2.2 (by omega)
            have h := sigma_mul_bound_of_card_le (K := 2) (num := 3) (den := 1) hn (by decide) (by decide) hc2
              (by decide)
            rw [hS] at h; simp [sBound]; omega
          · have hb4 : Nat.beq m 4 = false := nat_beq_eq_false_iff.mpr (by omega)
            have hb5 : Nat.beq m 5 = false := nat_beq_eq_false_iff.mpr (by omega)
            have hb6 : Nat.beq m 6 = false := nat_beq_eq_false_iff.mpr (by omega)
            have hb7 : Nat.beq m 7 = false := nat_beq_eq_false_iff.mpr (by omega)
            simp only [sBound, hb4, hb5, hb6, hb7, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            omega
  have hy_ok_my : checkOneMY m y = true := by
    by_cases hm4' : m = 4
    · subst hm4'
      have hy125 : y ≤ 125 := by
        simp [sBound] at hS_bound
        by_contra hgt; have : 126 ≤ y := by omega
        have : 126 ^ 4 ≤ y ^ 4 := Nat.pow_le_pow_left this 4; omega
      by_cases h1 : y < 60
      · exact allRange_spec _ 7 2 58 cert_tge8_m4_a y hy2 (by omega)
      · by_cases h2 : y < 90
        · exact allRange_spec _ 6 60 30 cert_tge8_m4_b y (by omega) (by omega)
        · by_cases h3 : y < 110
          · exact allRange_spec _ 6 90 20 cert_tge8_m4_c y (by omega) (by omega)
          · exact allRange_spec _ 5 110 16 cert_tge8_m4_d y (by omega) (by omega)
    · have hm_ok := allRange_spec checkTGe8ForM 6 5 25 cert_tge8_m5_29 m (by omega) (by omega)
      simp only [checkTGe8ForM] at hm_ok
      by_cases hm5 : m = 5
      · subst hm5
        have hy49 : y ≤ 49 := by
          simp [sBound] at hS_bound
          by_contra hgt; have : 50 ≤ y := by omega
          have : 50 ^ 5 ≤ y ^ 5 := Nat.pow_le_pow_left this 5; omega
        simp only [show Nat.beq 5 4 = false by decide, show Nat.beq 5 5 = true by decide,
          Bool.false_eq_true, ↓reduceIte] at hm_ok
        exact allRange_spec _ 8 2 48 hm_ok y hy2 (by omega)
      · by_cases hm6 : m = 6
        · subst hm6
          have hy26 : y ≤ 26 := by
            simp [sBound] at hS_bound
            by_contra hgt; have : 27 ≤ y := by omega
            have : 27 ^ 6 ≤ y ^ 6 := Nat.pow_le_pow_left this 6; omega
          simp only [show Nat.beq 6 4 = false by decide, show Nat.beq 6 5 = false by decide,
            show Nat.beq 6 6 = true by decide, Bool.false_eq_true, ↓reduceIte] at hm_ok
          exact allRange_spec _ 8 2 25 hm_ok y hy2 (by omega)
        · have hm7 : 7 ≤ m := by omega
          have hy17 : y ≤ 17 := by
            by_contra hgt; have : 18 ≤ y := by omega
            have h1 : 18 ^ 7 ≤ 18 ^ m := Nat.pow_le_pow_right (by decide) hm7
            have h2 : 18 ^ m ≤ y ^ m := Nat.pow_le_pow_left this m
            omega
          have hb4 : Nat.beq m 4 = false := nat_beq_eq_false_iff.mpr (by omega)
          have hb5 : Nat.beq m 5 = false := nat_beq_eq_false_iff.mpr (by omega)
          have hb6 : Nat.beq m 6 = false := nat_beq_eq_false_iff.mpr (by omega)
          simp only [hb4, hb5, hb6, Bool.false_eq_true, ↓reduceIte] at hm_ok
          exact allRange_spec _ 8 2 16 hm_ok y hy2 (by omega)
  have hy160 : y ≤ 160 := by
    by_contra hgt; have : 161 ≤ y := by omega
    have h1 : 161 ^ 4 ≤ 161 ^ m := Nat.pow_le_pow_right (by decide) hm4
    have h2 : 161 ^ m ≤ y ^ m := Nat.pow_le_pow_left this m
    omega
  -- Extract checkDFS = true and lim^2 >= y^m from checkOneMY
  simp only [checkOneMY, nat_pow_eq, nat_mul_eq, nat_add_eq] at hy_ok_my
  have hnot_over : ¬ Nat.ble (sBound m + 1) (y ^ m) = true := by simp [Nat.ble_eq]; omega
  simp only [hnot_over, Bool.false_eq_true, ↓reduceIte] at hy_ok_my
  set lim := approxSqrt (y ^ m) + 1
  have hlim_ge : y ^ m ≤ lim * lim := by
    by_contra hlt
    have hble : Nat.ble (lim * lim + 1) (y ^ m) = true := by simp [Nat.ble_eq]; omega
    simp [lim, hble] at hy_ok_my
  have hnot_lim : ¬ Nat.ble (lim * lim + 1) (y ^ m) = true := by simp [Nat.ble_eq]; omega
  simp only [hnot_lim, Bool.false_eq_true, ↓reduceIte] at hy_ok_my
  -- Sort n.primeFactors by (geomSum p (n.factorization p), p) ascending!
  let r : ℕ → ℕ → Prop := fun p q =>
    geomSum p (n.factorization p) < geomSum q (n.factorization q) ∨
    (geomSum p (n.factorization p) = geomSum q (n.factorization q) ∧ p ≤ q)
  let _ : DecidableRel r := fun p q => by unfold r; infer_instance
  let _ : IsTrans ℕ r := ⟨fun a b c hab hbc => by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩⟩
  let _ : Std.Antisymm r := ⟨fun a b hab hba => by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    · exact absurd h1 (not_lt_of_gt h3)
    · exact absurd h1 (by omega)
    · exact absurd h3 (by omega)
    · exact le_antisymm h2 h4⟩
  let _ : Std.Total r := ⟨fun a b => by
    rcases lt_trichotomy (geomSum a (n.factorization a)) (geomSum b (n.factorization b)) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)⟩
  set L := n.primeFactors.sort r
  have hlen : L.length = n.primeFactors.card := Finset.length_sort r
  have hLne : L ≠ [] := by
    intro hemp
    have h0 : n.primeFactors.card = 0 := by rw [← hlen, hemp]; rfl
    have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩
    rw [hpf] at hmem; exact Finset.notMem_empty p hmem
  have hpw : L.Pairwise (fun p q => geomSum p (n.factorization p) < geomSum q (n.factorization q) ∨
      (geomSum p (n.factorization p) = geomSum q (n.factorization q) ∧ p < q)) := by
    have hle := Finset.pairwise_sort n.primeFactors r
    have hnd := Finset.sort_nodup n.primeFactors r
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    rcases hle i j hi hj hij with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, lt_of_le_of_ne h2 fun heq => (ne_of_lt hij) (hnd.getElem_inj_iff.mp heq)⟩
  have hpr : ∀ p ∈ L, p.Prime ∧ 1 ≤ n.factorization p := fun p hp => by
    have hmem := (Finset.mem_sort r).mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    exact ⟨hprime, Nat.Prime.factorization_pos_of_dvd hprime hn0 (Nat.dvd_of_mem_primeFactors hmem)⟩
  have hS_prod : y ^ m = (L.map (fun p => geomSum p (n.factorization p))).prod :=
    hS.symm.trans ((sigma_eq_prod_geomSum hn0).trans
      (list_prod_map_sort n.primeFactors r (fun p => geomSum p (n.factorization p))).symm)
  have hT_prod : 2 * m = (L.map (fun p => n.factorization p + 1)).prod :=
    ht.symm.trans ((Nat.card_divisors hn0).trans
      (list_prod_map_sort n.primeFactors r (fun p => n.factorization p + 1)).symm)
  have hN_prod : 1 * (L.map (fun p => p ^ n.factorization p)).prod = n := by
    rw [one_mul]
    have hfac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    exact (list_prod_map_sort n.primeFactors r (fun p => p ^ n.factorization p)).trans hfac
  obtain ⟨hfac_eval, hfac_pr⟩ := factor160_spec hy2 hy160
  set facM := (factor160 y).map fun pe => (pe.1, pe.2 * m)
  have hfacM_eval : evalFac facM = y ^ m := by
    simpa [facM, nat_mul_eq] using (evalFac_powFac m (factor160 y)).trans (by rw [hfac_eval])
  have hfacM_pr : ∀ pe ∈ facM, pe.1.Prime := by
    intro pe hpe
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpe
    exact hfac_pr q hq
  -- Verify every proper prime-power factor with d^2 <= y^m lies in pp
  have hpp_mem : ∀ p ∈ L, geomSum p (n.factorization p) * geomSum p (n.factorization p) ≤ y ^ m →
      n.factorization p + 1 < 2 * m →
      (geomSum p (n.factorization p), p, n.factorization p, Nat.pow p (n.factorization p)) ∈
        buildPP (validProperExps (2 * m)) (divsOfFacLe lim facM) := by
    intro p hp hd2 hflt
    have ⟨hprime, hfp⟩ := hpr p hp
    set d := geomSum p (n.factorization p)
    have hd3 : 3 ≤ d := by
      have := geomSum_ge_pow_two p (n.factorization p) hprime.two_le
      have : 2 ^ 2 ≤ 2 ^ (n.factorization p + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hd_le_lim : d ≤ lim := by nlinarith
    have hd_dvd : d ∣ evalFac facM := by
      rw [hfacM_eval, hS_prod]
      exact List.dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hd_mem : d ∈ divsOfFacLe lim facM := mem_divsOfFacLe lim facM hfacM_pr d (by omega) hd_le_lim hd_dvd
    have he_dvd : (n.factorization p + 1) ∣ 2 * m := by
      rw [hT_prod]
      exact List.dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have he_mem : n.factorization p ∈ validProperExps (2 * m) := by
      simp only [validProperExps, List.mem_filter, List.mem_range, Bool.and_eq_true,
        Nat.ble_eq, Nat.beq_eq, nat_mod_eq, nat_add_eq, nat_sub_eq]
      exact ⟨by omega, hfp, Nat.mod_eq_zero_of_dvd he_dvd⟩
    have hd_lt : d < 600000000 := by
      have : d ≤ y ^ m := Nat.le_of_dvd (by positivity) (hfacM_eval ▸ hd_dvd)
      omega
    exact mem_buildPP hd_mem hd3 he_mem (findP_spec hprime.two_le hfp rfl hd_lt) (smallPrimeOk_of_prime hprime)
  exact checkDFS_spec y s n n.factorization (buildPP (validProperExps (2 * m)) (divsOfFacLe lim facM))
    hnle hs L 9 3 0 (y ^ m) (2 * m) 1 hLne (by omega) hpw hpr
    (fun p hp => by
      have ⟨hprime, hfp⟩ := hpr p hp
      have hge := geomSum_ge_pow_two p (n.factorization p) hprime.two_le
      have h4 : 2 ^ 2 ≤ 2 ^ (n.factorization p + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      by_cases h3 : geomSum p (n.factorization p) = 3
      · exact Or.inr ⟨h3, by have := hprime.two_le; omega⟩
      · exact Or.inl (by omega))
    (fun p hp hdiv => (hpr p hp).1.ne_one (Nat.eq_one_of_dvd_one hdiv))
    hS_prod hS_lt_600 hT_prod hN_prod hpp_mem (by simpa [facM, nat_mul_eq] using hy_ok_my)

theorem main_proof : OMA.R_oeis_a236025_R1.H2 := by
  intro k r u n hk hr hn hnp hnle hn1 hsigma
  have hn0 : n ≠ 0 := by omega
  obtain ⟨ht3, _⟩ := OMA.R_oeis_a236025_R1.divisor_bounds n hn hnp
  by_cases hodd : Odd n.divisors.card
  · exact (odd_divisors_card_false hk hr hn hn1 hsigma hodd).elim
  · have heven : Even n.divisors.card := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m, hm⟩ := heven
    have ht_eq : n.divisors.card = 2 * m := by omega
    have hm2 : 2 ≤ m := by omega
    set y := k * u ^ 2
    set s := k * u * (u + r)
    have hS_eq : ArithmeticFunction.sigma 1 n = y ^ m := by
      have hsq : (ArithmeticFunction.sigma 1 n) ^ 2 = (y ^ m) ^ 2 := by
        rw [hsigma, ht_eq, mul_comm 2 m, pow_mul]
      exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq
    have hS_gt_n : n + 1 ≤ ArithmeticFunction.sigma 1 n := by
      rw [ArithmeticFunction.sigma_one_apply]
      have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h <;> rw [h]
        · exact Nat.one_mem_divisors.mpr hn0
        · exact Nat.mem_divisors_self n hn0
      have hsum := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
      rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ n)] at hsum
      omega
    have hy2 : 2 ≤ y := by
      by_contra hlt
      have hy01 : y = 0 ∨ y = 1 := by omega
      rcases hy01 with hy0 | hy1
      · rw [hy0, zero_pow (by omega)] at hS_eq; omega
      · rw [hy1, one_pow] at hS_eq; omega
    have hs_eq : (n + 1) * y = s * s := by
      rw [hn1]; dsimp [y, s]; ring
    have hny : n = 311903 ∧ y = 24 := by
      by_cases hm2' : m = 2
      · subst hm2'
        exact (case_t4_false hk hn hnle hn1 rfl hS_eq hs_eq ht_eq).elim
      · by_cases hm3' : m = 3
        · subst hm3'
          exact (case_t6_false hn hnle hy2 hS_eq hs_eq ht_eq).elim
        · exact case_tge8 hn hnle hy2 (by omega) hS_eq hs_eq ht_eq
    obtain ⟨hn_val, hy_val⟩ := hny
    refine ⟨hn_val, ?_⟩
    have hs_val : s = 2736 := by
      rw [hn_val, hy_val] at hs_eq
      nlinarith
    have hgap : k * r ^ 2 + 2 * s = (n + 1) + y := by
      rw [hn1]; dsimp [y, s]; ring
    omega

end OMAProofA236025H2

theorem OMA.solution : OMA.R_oeis_a236025_R1.H2 := OMAProofA236025H2.main_proof
