import OMAReductions.R_oeis_a006881_R2_H3_R1
import Mathlib
-- Adapted from @jmillertasirio PR #326268 (proof of oeis-a006881.R1.H1.R1.H3, same residue class, stronger statement).

/-!
# Sums of squarefree semiprimes in residue class 2 modulo 4

Exact exceptions and best bounds on one summand up to 100,000,000.
Of the representable inputs in this class, only 98975382 needs more
than 299; it needs 301. No common-factor exclusion is needed.

Credit: @jmillertasirio
-/

namespace SemiprimeTwo

open OMA.S_oeis_a006881

abbrev Part := IsSqfreeSemiprime

private theorem part_pos {n : ℕ} (h : Part n) : 0 < n := by
  obtain ⟨a,b,ha,hb,_,rfl⟩ := h
  exact Nat.mul_pos ha.pos hb.pos

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/325339 (prime table)
-- Adapted from our sieve for six distinct partitions:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/314869
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/314846 (comb)
-- For d>0 the binary expansion is a 1 every d places, k times.
private def comb (d k : ℕ) : ℕ := ((1 <<< (k*d)) - 1) / ((1 <<< d) - 1)

private theorem comb_mul {d : ℕ} (_hd : 0 < d) (k : ℕ) :
    comb d k * (2^d - 1) = 2^(k*d) - 1 := by
  have h : 2^d - 1 ∣ 2^(k*d) - 1 := by
    rw [Nat.mul_comm k, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2^d) 1 k
  simp only [comb, Nat.one_shiftLeft, Nat.div_mul_cancel h]

private theorem comb_succ {d : ℕ} (hd : 0 < d) (k : ℕ) :
    comb d (k+1) = (comb d k <<< d) ||| 1 := by
  have hp : 1 < 2^d := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hd.ne'
  rw [← Nat.shiftLeft_add_eq_or_of_lt hp, Nat.shiftLeft_eq]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^d - 1 by omega)
  rw [comb_mul hd, Nat.succ_mul, pow_add, add_mul, one_mul, Nat.mul_right_comm, comb_mul hd]
  have : 0 < 2^(k*d) := by positivity
  rw [Nat.sub_mul, one_mul]
  have h := Nat.mul_le_mul_right (2^d) this
  change 1 * 2^d ≤ _ at h
  rw [one_mul] at h
  omega

private theorem teeth {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    (comb d k).testBit i = true ↔ d ∣ i ∧ i < k*d := by
  induction k generalizing i with
  | zero => simp [comb]
  | succ k ih =>
    rw [comb_succ hd, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero,
      Nat.succ_mul]
    constructor
    · rintro (⟨h,hdi,hlt⟩|rfl)
      · exact ⟨(Nat.dvd_sub_iff_left h (dvd_refl d)).mp hdi,by omega⟩
      · exact ⟨dvd_zero _,by omega⟩
    · rintro ⟨hdi,hi⟩
      by_cases hz : i = 0
      · exact Or.inr hz
      have h := Nat.le_of_dvd (by omega : 0 < i) hdi
      exact Or.inl ⟨h,Nat.dvd_sub hdi (dvd_refl _),by omega⟩

private def line (N d : ℕ) := comb d (N/d+1) <<< (2*d)

private theorem line_bit {N i d : ℕ} (hi : i < N) (hd : 0 < d) :
    (line N d).testBit i = true ↔ 2*d ≤ i ∧ d ∣ i := by
  rw [line, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, teeth hd]
  have ht : N < (N/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  have h2 : d ∣ 2*d := dvd_mul_left _ _
  constructor
  · rintro ⟨h,hdi,-⟩
    exact ⟨h,(Nat.dvd_sub_iff_left h h2).mp hdi⟩
  · rintro ⟨h,hdi⟩
    exact ⟨h,Nat.dvd_sub hdi h2,by omega⟩

-- Sieve from 2 through k+1. A set bit means composite, so only
-- still-clear positions have to contribute a new line of multiples.
private def sieve (N : ℕ) : ℕ → ℕ :=
  Nat.rec 3 (fun i a => if Nat.beq (a &&& (1 <<< (i+2))) 0 then a ||| line N (i+2) else a)

private theorem sieve_succ (N k : ℕ) :
    sieve N (k+1) = if Nat.beq (sieve N k &&& (1 <<< (k+2))) 0 then
      sieve N k ||| line N (k+2) else sieve N k := rfl

private theorem survives {N i : ℕ} (hi : i < N) (hp : i.Prime) (k : ℕ) :
    (sieve N k).testBit i = false := by
  induction k with
  | zero =>
    have h : 2^2 ≤ 2^i := Nat.pow_le_pow_right (by decide) hp.two_le
    exact Nat.testBit_lt_two_pow (show 3 < 2^i by omega)
  | succ k ih =>
    rw [sieve_succ]
    split
    · rw [Nat.testBit_or, ih, Bool.false_or, Bool.eq_false_iff, ne_eq, line_bit hi (by omega)]
      rintro ⟨hle,hd⟩
      have := (Nat.prime_def_lt.mp hp).2 (k+2) (by omega) hd
      omega
    · exact ih

private theorem crossed {N i : ℕ} (hi : i < N) (h2 : 2 ≤ i) (hc : ¬ i.Prime)
    (k : ℕ) (h : i.minFac ≤ k+1) : (sieve N k).testBit i = true := by
  have hp := Nat.minFac_prime (show i ≠ 1 by omega)
  have hd := hp.two_le
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sieve_succ]
    by_cases prev : i.minFac ≤ k+1
    · split <;> simp [ih prev]
    have he : k+2 = i.minFac := by omega
    have hmul := (Nat.le_div_iff_mul_le hp.pos).mp (Nat.minFac_le_div (by omega) hc)
    have hle := (Nat.mul_le_mul_right i.minFac hd).trans hmul
    have hb := survives (show i.minFac < N by omega) hp k
    have ht : (sieve N k &&& (1 <<< (k+2))) = 0 := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow, he, hb]
      simp
    rw [if_pos (Nat.beq_eq.mpr ht), Nat.testBit_or, Bool.or_eq_true]
    right
    rw [he, line_bit hi hp.pos]
    exact ⟨hle,Nat.minFac_dvd i⟩

private def bits (N k : ℕ) := ((1 <<< N) - 1) ^^^ (sieve N k % (1 <<< N))

private def Correct (a N : ℕ) := ∀ i, 2 ≤ i → i < N → (a.testBit i = true ↔ i.Prime)

private theorem bits_ok (N k : ℕ) (hlen : N ≤ (k+2)^2) : Correct (bits N k) N := by
  intro i h2 hi
  have hbit : ((1 <<< N : ℕ) - 1).testBit i = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hi
  rw [bits, Nat.testBit_xor, hbit, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, decide_eq_true hi,
    Bool.true_and]
  by_cases hp : i.Prime
  · simp [hp, survives hi hp k]
  · have hk : i.minFac ≤ k+1 := by
      have hsq := Nat.minFac_sq_le_self (by omega) hp
      by_contra! hn
      have hm := Nat.pow_le_pow_left (show k+2 ≤ i.minFac by omega) 2
      omega
    simp [hp,crossed hi h2 hp k hk]

private def small := eval% bits 10001 100
private def mark (p : ℕ) := Nat.beq (small &&& (1 <<< p)) 0 == false

private theorem mark_ok {p : ℕ} (h : p < 10001) : mark p = true ↔ p.Prime := by
  by_cases h2 : 2 ≤ p
  · have eq : small = bits 10001 100 := by decide +kernel
    have ht := bits_ok 10001 100 (by decide) p h2 h
    rw [mark, eq, Nat.one_shiftLeft, Nat.and_two_pow, ← ht]
    cases (bits 10001 100).testBit p <;> simp
    rw [← Bool.not_eq_true,Nat.beq_eq]
    positivity
  · rcases (by omega : p = 0 ∨ p = 1) with rfl|rfl <;> decide +kernel

-- The j-th bit of a block indexed by b stands for b+j.
private def W : ℕ := 2000404

-- Hits at multiples of p strictly above p². For small p also record
-- the multiples of p²: on these we must not infer two distinct factors.
private def multiples (b d : ℕ) := comb d (W/d+2) >>> (b%d)

private def first (b p : ℕ) :=
  let z := p*p+1-b
  (multiples b p >>> z) <<< z

private def second (b p : ℕ) :=
  if Nat.ble p 465 then multiples b (p*p) else 0

private def sweep (b : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (0,0) (fun p a =>
    if mark p then
      let t := first b p
      (a.1 ||| t, a.2 ||| (a.1 &&& t) ||| second b p)
    else a)

private def semis (b : ℕ) :=
  let a := sweep b 10001
  a.1 ^^^ (a.1 &&& a.2)

private theorem multiples_ok {b d j : ℕ} (hd : 0 < d) (hj : j < W) :
    (multiples b d).testBit j = true ↔ d ∣ b+j := by
  rw [multiples, Nat.testBit_shiftRight, teeth hd]
  have ht : W < (W/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  have := Nat.mod_lt b hd
  rw [Nat.succ_mul (W/d+1), and_iff_left (by omega : b%d + j < (W/d+1)*d+d)]
  exact ((Nat.mod_modEq b d).add_right j).dvd_iff (dvd_refl _)

private def Hit (n p : ℕ) := p.Prime ∧ p*p < n ∧ p ∣ n

private theorem first_ok {b p j : ℕ} (hp : p.Prime) (hj : j < W) :
    (first b p).testBit j = true ↔ Hit (b+j) p := by
  simp only [first, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_shiftRight]
  by_cases h : p*p+1-b ≤ j
  · rw [and_iff_right h, Nat.add_sub_of_le h, multiples_ok hp.pos hj]
    exact ⟨fun hd => ⟨hp,by omega,hd⟩, fun a => a.2.2⟩
  · simp only [h, false_and, Hit, false_iff]
    rintro ⟨_,hlt,_⟩
    omega

private theorem swept {b j : ℕ} (hj : j < W) (k : ℕ) (hk : k ≤ 10001) :
    ((sweep b k).1.testBit j = true ↔ ∃ p < k, Hit (b+j) p) ∧
    ((sweep b k).2.testBit j = false →
      (∀ p < k, Hit (b+j) p → ∀ q < k, Hit (b+j) q → p = q) ∧
      (∀ p < k, Hit (b+j) p → p ≤ 465 → ¬p*p ∣ b+j)) := by
  induction k with
  | zero => simp [sweep]
  | succ k ih =>
    obtain ⟨ia,ib⟩ := ih (by omega)
    have step : sweep b (k+1) = if mark k then
        ((sweep b k).1 ||| first b k, (sweep b k).2 |||
          ((sweep b k).1 &&& first b k) ||| second b k) else sweep b k := rfl
    rw [step]
    have hm := mark_ok (show k < 10001 by omega)
    split
    next hp =>
      have hpr := hm.mp hp
      simp only [Nat.testBit_or, Nat.testBit_and]
      constructor
      · rw [Bool.or_eq_true, ia, first_ok hpr hj]
        exact (Nat.exists_lt_succ_right).symm
      · intro h
        simp only [Bool.or_eq_false_iff] at h
        obtain ⟨⟨hb,hc⟩,hd⟩ := h
        obtain ⟨huniq,hsq⟩ := ib hb
        have no : ∀ p < k, Hit (b+j) p → Hit (b+j) k → False := by
          intro p lt hit hit'
          rw [ia.mpr ⟨p,lt,hit⟩, (first_ok hpr hj).mpr hit'] at hc
          contradiction
        constructor
        · intro p pl ph q ql qh
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ pl) with h|rfl <;>
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ql) with g|rfl
          · exact huniq p h ph q g qh
          · exact (no p h ph qh).elim
          · exact (no q g qh ph).elim
          · rfl
        · intro p pl ph sm hdvd
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ pl) with h|e
          · exact hsq p h ph sm hdvd
          · subst p
            rw [second, if_pos (Nat.ble_eq.mpr sm), (multiples_ok (Nat.mul_pos hpr.pos hpr.pos) hj).mpr hdvd] at hd
            contradiction
    next hp =>
      have miss : ∀ p < k+1, Hit (b+j) p → p < k := by
        intro p h hit
        exact Nat.lt_of_le_of_ne (by omega) (by rintro rfl; exact hp (hm.mpr hit.1))
      exact ⟨ia.trans ⟨fun ⟨p,l,h⟩ => ⟨p,by omega,h⟩,
                         fun ⟨p,l,h⟩ => ⟨p,miss p l h,h⟩⟩,
        fun h => ⟨fun p l a q m c => (ib h).1 p (miss p l a) a q (miss q m c) c,
                  fun p l a => (ib h).2 p (miss p l a) a⟩⟩

-- If n=pq with p<q, any composite q supplies another divisor below √n.
-- The only possible collision of these divisors would imply p³ ≤ n.
private theorem single {n p : ℕ} (hn : n ≤ 100000000) (hit : Hit n p)
    (hu : ∀ r < 10001, Hit n r → p = r) (hs : p ≤ 465 → ¬p*p ∣ n) :
    IsSqfreeSemiprime n := by
  obtain ⟨hp,hl,hdiv⟩ := hit
  obtain ⟨q,he⟩ := hdiv
  have lt : p < q := Nat.lt_of_mul_lt_mul_left (hl.trans_eq he)
  have h2 := hp.two_le
  refine ⟨p,q,hp,?_,lt.ne,he⟩
  by_contra hc
  have hr := Nat.minFac_prime (show q ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hc
  have hq : q < n := by have := Nat.mul_le_mul_right q h2; omega
  have hw : q.minFac < 10001 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have e := hu q.minFac hw ⟨hr, by rw [← sq]; omega,
    dvd_trans (Nat.minFac_dvd q) (by rw [he]; exact dvd_mul_left _ _)⟩
  rw [← e] at hsq
  apply hs _
  · rw [he]
    exact Nat.mul_dvd_mul_left p (e.symm ▸ Nat.minFac_dvd q : p ∣ q)
  · by_contra! h
    have := Nat.mul_le_mul (show 466 ≤ p by omega) ((Nat.pow_le_pow_left (show 466 ≤ p by omega) 2).trans hsq)
    omega

private theorem semi_at {b j : ℕ} (hj : j < W) (hi : b+j ≤ 100000000)
    (h : (semis b).testBit j = true) : IsSqfreeSemiprime (b+j) := by
  simp only [semis, Nat.testBit_xor, Nat.testBit_and] at h
  have ha : (sweep b 10001).1.testBit j = true := by
    cases hx : (sweep b 10001).1.testBit j <;> simp_all only [Bool.false_and, Bool.false_xor, Bool.false_eq_true]
  rw [ha, Bool.true_and, Bool.true_xor, Bool.not_eq_true'] at h
  obtain ⟨ia,ib⟩ := swept (b := b) hj 10001 le_rfl
  obtain ⟨p,l,g⟩ := ia.mp ha
  exact single hi g ((ib h).1 p l g) ((ib h).2 p l g)

-- Independent trial division for the sparse table. One gcd with the
-- small primorial tests all potential factors at once.
private def product : ℕ → ℕ :=
  Nat.rec 1 (fun i a => if mark (i+1) then a*(i+1) else a)

private theorem no_factor {q : ℕ} (hq : q.Prime) (k : ℕ) (hk : k < q) : ¬q ∣ product k := by
  induction k with
  | zero => exact hq.not_dvd_one
  | succ k ih =>
    change ¬q ∣ (if mark (k+1) then product k * (k+1) else product k)
    split
    · rw [hq.dvd_mul]
      exact not_or.mpr ⟨ih (by omega),fun h => by have := Nat.le_of_dvd (by omega : 0 < k+1) h; omega⟩
    · exact ih (by omega)

private theorem has_factor {q : ℕ} (hq : q.Prime) (k : ℕ) (hk : q ≤ k) (ht : k < 10001) :
    q ∣ product k := by
  have := hq.two_le
  induction k with
  | zero => omega
  | succ k ih =>
    change q ∣ (if mark (k+1) then product k * (k+1) else product k)
    by_cases e : q = k+1
    · subst q
      rw [if_pos ((mark_ok ht).mpr hq)]
      exact dvd_mul_left _ _
    have h := ih (by omega) (by omega)
    split
    · exact dvd_mul_of_dvd_left h _
    · exact h

private def wheel := eval% product 10000

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem wheel_eq : wheel = product 10000 := by decide +kernel

private def trial (n : ℕ) : Bool :=
  if Nat.blt n 10001 then mark n else Nat.beq (n.gcd wheel) 1

private theorem trial_ok {n : ℕ} (h : n ≤ 100000000) : trial n = true ↔ n.Prime := by
  unfold trial
  split
  next hs => exact mark_ok (Nat.blt_eq.mp hs)
  next hs =>
    have hlo : 10001 ≤ n := Nat.le_of_not_gt (fun a => hs (Nat.blt_eq.mpr a))
    rw [wheel_eq, Nat.beq_eq]
    change n.Coprime (product 10000) ↔ n.Prime
    constructor
    · intro hc
      by_contra hn
      have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hh : n.minFac ≤ 10000 := by
        by_contra! h'
        have := Nat.minFac_sq_le_self (by omega : 0 < n) hn
        have := Nat.pow_le_pow_left (show 10001 ≤ n.minFac by omega) 2
        omega
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
        (has_factor hp 10000 hh (by decide)) hc
    · exact fun hp => hp.coprime_iff_not_dvd.mpr (no_factor hp _ (by omega))

-- Suggest a prime factor of n via 14 gcd filters. For bit i try to
-- retain only the prime divisors having bit i set. These are *hints*:
-- the checker tests both primality and divisibility for every suggestion.
private def filters := eval% (List.range 14).map fun i =>
  (List.range 10001).foldl (fun a p => if p.testBit i && mark p then a*p else a) 1

private def pick (n : ℕ) : ℕ := filters.foldl (fun a m =>
  let g := Nat.gcd a m
  if Nat.beq a 0 || Nat.beq g 1 then a else g) n

private def yes (n : ℕ) : Bool :=
  let p := pick n
  trial p && Nat.beq (n%p) 0 && !(Nat.beq (n/p) p) && trial (n/p)

private def no (n : ℕ) : Bool :=
  let p := pick n
  Nat.ble n 1 || (trial p && Nat.beq (n%p) 0 && (Nat.beq (n/p) p || !(trial (n/p))))

private theorem pick_le (n : ℕ) : pick n ≤ n := by
  unfold pick
  generalize filters = l
  induction l generalizing n with
  | nil => exact le_rfl
  | cons m l ih =>
    rw [List.foldl_cons]
    apply le_trans (ih _)
    by_cases h : n = 0
    · subst n
      simp
    · dsimp only
      split
      · exact le_rfl
      · exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)

private theorem yes_ok {n : ℕ} (hn : n ≤ 100000000) (h : yes n = true) :
    IsSqfreeSemiprime n := by
  simp only [yes,Bool.and_eq_true,Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hp,hd⟩,he⟩,hq⟩ := h
  refine ⟨pick n,n/pick n,(trial_ok ((pick_le n).trans hn)).mp hp,
    (trial_ok ((Nat.div_le_self _ _).trans hn)).mp hq,?_,(Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm⟩
  exact fun e => Bool.false_ne_true (he.symm.trans (Nat.beq_eq.mpr e.symm))

private theorem no_ok {n : ℕ} (hn : n ≤ 100000000) (h : no n = true) :
    ¬IsSqfreeSemiprime n := by
  rintro ⟨a,b,ha,hb,hne,he⟩
  simp only [no,Bool.or_eq_true, Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq, Bool.not_eq_true'] at h
  rcases h with h|⟨⟨hp,hd⟩,hnp⟩
  · have := Nat.mul_le_mul ha.two_le hb.two_le
    omega
  have pl := pick_le n
  generalize pick n = p at *
  have pp := (trial_ok (pl.trans hn)).mp hp
  have dv := Nat.dvd_of_mod_eq_zero hd
  have hq := trial_ok ((Nat.div_le_self n p).trans hn)
  rw [he, pp.dvd_mul, Nat.prime_dvd_prime_iff_eq pp ha, Nat.prime_dvd_prime_iff_eq pp hb] at dv
  have pq : n / p ≠ p ∧ (n / p).Prime := by
    rcases dv with e|e
    · rw [e,Nat.div_eq_of_eq_mul_right ha.pos he]
      exact ⟨hne.symm,hb⟩
    · rw [e,Nat.div_eq_of_eq_mul_left hb.pos he]
      exact ⟨hne,ha⟩
  exact hnp.elim pq.1 (fun e => Bool.false_ne_true (e.symm.trans (hq.mpr pq.2)))

/-- Inputs in this class having no representation at all. -/
def holes : List ℕ := [2, 6, 10, 14, 18, 22, 26, 34, 38, 46, 58, 62, 82]

abbrev Eligible (n : ℕ) := n % 4 = 2 ∧ n ∉ holes

/-- (First input, least possible summand) at each new record. -/
def records : List (ℕ × ℕ) :=
  [(30,15), (42,21), (74,35), (94,39), (142,51),
   (186,57), (698,65), (2438,69), (2930,85), (3774,87),
   (6342,93), (12630,115), (21234,155), (157362,201), (708126,235),
   (15168426,253), (27930342,259), (50149590,299), (98975382,301)]

/-- Non-record entries above the threshold 223. -/
def extra : List (ℕ × ℕ) :=
  [(26065290,247), (28254810,253), (30174270,247), (30707758,249), (36658410,237),
   (40174890,237), (42935970,235), (46825710,237), (51072450,235), (51238446,265),
   (52178046,237), (54889770,235), (57319098,235), (57375930,253), (63784578,235),
   (67527510,259), (69644190,235), (74984010,247), (76155870,235), (77290758,247),
   (82249050,253), (83836578,249), (85099386,235), (85383886,267), (85832398,237),
   (92483194,249), (93741330,295), (97892322,235), (98434518,235)]

private def choices : List ℕ :=
  [6,10,14,15,21,22,26,33,34,35,38,39,46,51,55,57,58,62,65,69,74,77,82,85,86,87,91,93,94,95,106,111,115,118,119,122,123,129,133,134,141,142,143,145,146,155,158,159,161,166,177,178,183,185,187,194,201,202,203,205,206,209,213,214,215,217,218,219,221]

private theorem choices_ok : ∀ p ∈ choices, Part p ∧ p ≤ 223 := by
  have h : ∀ p ∈ choices, yes p = true ∧ p ≤ 223 := by decide +kernel
  intro p hp
  obtain ⟨a,b⟩ := h p hp
  exact ⟨yes_ok (by omega) a,b⟩

/-- Bound on one summand. The other is necessarily positive. -/
def Works (n M : ℕ) : Prop := ∃ p, p ≤ M ∧ Part p ∧ Part (n-p)

private def clear (n : ℕ) : ℕ → Bool :=
  Nat.rec true (fun p a => a && (no p || no (n-p)))

private theorem excluded {n : ℕ} (h : n ≤ 100000000) (k : ℕ)
    (a : clear n k = true) {p : ℕ} (hp : Part p) (hq : Part (n-p)) : k ≤ p := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (clear n k && (no k || no (n-k))) = true at a
    rw [Bool.and_eq_true,Bool.or_eq_true] at a
    apply Nat.lt_of_le_of_ne (ih a.1)
    rintro rfl
    have le := part_pos hq
    exact a.2.elim (fun b => no_ok (by omega) b hp) (fun b => no_ok (by omega) b hq)

private def validate (e : ℕ × ℕ) : Bool :=
  let (n,p) := e
  Nat.ble n 100000000 && decide (Eligible n) && Nat.ble p n &&
    yes p && yes (n-p) && clear n p

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem valid : (records ++ extra).all validate = true := by decide +kernel

/-- Every entry gives an exact minimum. -/
theorem exact_entry {n p : ℕ} (h : (n,p) ∈ records ++ extra) :
    n ≤ 100000000 ∧ Eligible n ∧ ∀ M, Works n M ↔ p ≤ M := by
  have a := List.all_eq_true.mp valid _ h
  simp only [validate, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨hN,he⟩,hle⟩,hp⟩,hq⟩,hc⟩ := a
  refine ⟨hN,he,fun M => ⟨?_,?_⟩⟩
  · rintro ⟨r,hr,h₁,h₂⟩
    exact (excluded hN p hc h₁ h₂).trans hr
  · exact fun hM => ⟨p,hM,yes_ok (by omega) hp,yes_ok (by omega) hq⟩

-- Each choice of p shifts the mask of possible partners p places.
-- Clip at a record with bound ≥ p; this proves *every* prefix at once.
private def hits (b s p : ℕ) : ℕ :=
  match records.find? (fun e => Nat.ble p e.2) with
  | none => 0
  | some e =>
    let l := e.1-b
    ((s <<< p) >>> l) <<< l

private def scan (b s : ℕ) (xs : List ℕ) :=
  xs.foldr (fun p a => a ||| hits b s p) 0

private def Ordinary (n : ℕ) := ∃ e ∈ records, e.1 ≤ n ∧ Works n (min e.2 223)

private theorem hits_ok {b j p : ℕ} (hj : j < W) (hi : b+j ≤ 100000000)
    (_he : Eligible (b+j)) (hp : Part p) (hle : p ≤ 223)
    (h : (hits b (semis b) p).testBit j = true) : Ordinary (b+j) := by
  unfold hits at h
  split at h
  next => simp at h
  next e hfind =>
    have he' := List.mem_of_find?_eq_some hfind
    have hm := List.find?_some hfind
    rw [Nat.ble_eq] at hm
    simp only [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hl,hs,ht⟩ := h
    rw [Nat.add_sub_of_le hl] at hs ht
    have hq := semi_at (b := b) (j := j-p) (by omega) (by omega) ht
    refine ⟨e,he',by omega,p,le_min hm hle,hp,?_⟩
    rw [show b+j-p = b+(j-p) by omega]
    exact hq

private theorem scan_ok {b j : ℕ} (hj : j < W) (hi : b+j ≤ 100000000)
    (he : Eligible (b+j)) (xs : List ℕ) (hxs : ∀ p ∈ xs, Part p ∧ p ≤ 223)
    (h : (scan b (semis b) xs).testBit j = true) : Ordinary (b+j) := by
  induction xs with
  | nil => simp [scan] at h
  | cons p xs ih =>
    change (scan b (semis b) xs ||| hits b (semis b) p).testBit j = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    have ha := hxs p (List.mem_cons_self ..)
    exact h.elim (ih (fun a g => hxs a (List.mem_cons_of_mem _ g))) (hits_ok hj hi he ha.1 ha.2)

-- A second mask covers the finite exceptional sets. These positions
-- have independent, pointwise certificates, not assumed primality bits.
private def spots (b : ℕ) (xs : List ℕ) :=
  xs.foldr (fun n a => if Nat.ble b n && Nat.blt (n-b) W then a ||| (1 <<< (n-b)) else a) 0

private theorem spots_ok {b j : ℕ} (xs : List ℕ) (h : (spots b xs).testBit j = true) :
    b+j ∈ xs := by
  induction xs with
  | nil => simp [spots] at h
  | cons n xs ih =>
    change (if Nat.ble b n && Nat.blt (n-b) W then spots b xs ||| (1 <<< (n-b))
      else spots b xs).testBit j = true at h
    by_cases prev : (spots b xs).testBit j = true
    · exact List.mem_cons_of_mem _ (ih prev)
    split at h
    next hp =>
      have hl := Nat.ble_eq.mp (Bool.and_eq_true _ _ ▸ hp).1
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
        decide_eq_true_eq] at h
      have eq : n-b = j := h.resolve_left prev
      exact List.mem_cons.mpr (Or.inl (by omega))
    next => contradiction

private def special := holes ++ (records ++ extra).map Prod.fst
private def need (l r : ℕ) := (((comb 4 (W/4+1) <<< 2) % (1 <<< r)) >>> l)
private def test (k : ℕ) : Bool :=
  let b := k*2000004
  let l := if Nat.beq k 0 then 0 else 400
  let mask := need l (min W (100000001-b))
  let a := scan b (semis b) choices ||| spots b special
  Nat.beq ((a >>> l) &&& mask) mask

private theorem read {a l j r : ℕ} (hl : l ≤ j) (hr : j < r) (hw : j < W) (he : j % 4 = 2)
    (h : Nat.beq ((a >>> l) &&& need l r) (need l r) = true) : a.testBit j = true := by
  have ht : (need l r).testBit (j-l) = true := by
    rw [need, Nat.testBit_shiftRight,Nat.add_sub_of_le hl,Nat.one_shiftLeft,
      Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,teeth (by decide)]
    dsimp [W] at hw ⊢
    refine ⟨hr,by omega,?_,by omega⟩
    omega
  have e := congrArg (fun z : ℕ => z.testBit (j-l)) (Nat.beq_eq.mp h)
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_sub_of_le hl, ht, Bool.and_true] at e
  exact e

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked (k : Fin 50) : test k.val = true := by
  fin_cases k <;> decide +kernel

private theorem cover (n : ℕ) (hr : n ≤ 100000000) (he : Eligible n) :
    Ordinary n ∨ ∃ p, (n,p) ∈ records ++ extra := by
  let k := (n-400)/2000004
  let b := k*2000004
  let j := n-b
  have e : b+j = n := by dsimp [j,b,k]; omega
  have hw : j < W := by dsimp [W,j,b,k]; omega
  have hm : j % 4 = 2 := by have := he.1; dsimp [j,b,k]; omega
  have h := checked ⟨k,by dsimp [k]; omega⟩
  let l := if Nat.beq k 0 then 0 else 400
  have hlj : l ≤ j := by
    dsimp only [l]
    split
    · omega
    next h0 => have : k ≠ 0 := fun z => h0 (Nat.beq_eq.mpr z); dsimp [j,b,k]; unfold k at this; omega
  have hit := read (a := scan b (semis b) choices ||| spots b special)
    (r := min W (100000001-b)) hlj (by omega) hw hm h
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with h|h
  · exact .inl (e ▸ scan_ok hw (by omega : b+j ≤ 100000000) (e.symm ▸ he) choices choices_ok h)
  · have mem := spots_ok special h
    rw [e,special,List.mem_append] at mem
    obtain ⟨⟨m,p⟩,hp,eq⟩ := List.mem_map.mp (mem.resolve_left he.2)
    change m = n at eq
    subst m
    exact .inr ⟨p,hp⟩

/-- Uniform bound on one summand, except for the listed holes. -/
def Uniform (N M : ℕ) := ∀ n ≤ N, Eligible n → Works n M

private theorem relax {n p q : ℕ} (h : Works n p) (l : p ≤ q) : Works n q := by
  obtain ⟨x,lx,a,b⟩ := h
  exact ⟨x,lx.trans l,a,b⟩

/-- Exact bound for every prefix: take the largest record reached. -/
theorem prefix_iff {N M : ℕ} (hN : N ≤ 100000000) :
    Uniform N M ↔ ∀ e ∈ records, e.1 ≤ N → e.2 ≤ M := by
  have dom : ∀ e ∈ records ++ extra, ∃ r ∈ records, r.1 ≤ e.1 ∧ e.2 ≤ r.2 := by decide +kernel
  constructor
  · rintro h ⟨n,p⟩ he hn
    obtain ⟨-,hel,ha⟩ := exact_entry (List.mem_append_left extra he)
    exact (ha M).mp (h n hn hel)
  · intro h n hn hel
    rcases cover n (hn.trans hN) hel with ⟨e,he,hle,hw⟩ | ⟨p,hp⟩
    · exact relax hw ((min_le_left _ _).trans (h e he (hle.trans hn)))
    · obtain ⟨r,hm,lr,lp⟩ := dom _ hp
      exact ((exact_entry hp).2.2 M).mpr (lp.trans (h r hm (lr.trans hn)))

/-- All failures of a given bound ≥ 223 in this progression. -/
def above (M : ℕ) := (((records ++ extra).filter fun e => M < e.2).map Prod.fst).toFinset

theorem tail_iff {n M : ℕ} (hM : 223 ≤ M) :
    n ∈ above M ↔ n ≤ 100000000 ∧ Eligible n ∧ ¬ Works n M := by
  simp only [above,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨m,p⟩,⟨hp,hlt⟩,rfl⟩
    obtain ⟨hr,he,ha⟩ := exact_entry hp
    exact ⟨hr,he,fun h => not_lt_of_ge ((ha M).mp h) hlt⟩
  · rintro ⟨hr,he,hn⟩
    rcases cover n hr he with ⟨e,-,-,hw⟩ | ⟨p,hp⟩
    · exact (hn (relax hw ((min_le_right _ _).trans hM))).elim
    · have ha := (exact_entry hp).2.2
      exact ⟨(n,p),⟨hp,lt_of_not_ge (fun h => hn ((ha M).mpr h))⟩,rfl⟩

theorem unique {n : ℕ} (hr : n ≤ 100000000) (he : Eligible n) :
    ¬ Works n 299 ↔ n = 98975382 := by
  have ht : above 299 = {98975382} := by decide +kernel
  have h := Finset.ext_iff.mp ht n
  rw [tail_iff (by decide),Finset.mem_singleton] at h
  exact ⟨fun a => h.mp ⟨hr,he,a⟩,fun a => (h.mpr a).2.2⟩

theorem sharp (M : ℕ) : Uniform 100000000 M ↔ 301 ≤ M := by
  rw [prefix_iff le_rfl]
  have ht : ∀ e ∈ records, e.2 ≤ 301 := by decide +kernel
  exact ⟨fun h => h (98975382,301) (by decide +kernel) (by decide),fun h e he _ => (ht e he).trans h⟩

/-- Exact complement of the sumset in this residue class. -/
theorem sum_iff {n : ℕ} (hr : n ≤ 100000000) (he : n % 4 = 2) :
    IsSumOfTwo n ↔ n ∉ holes := by
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩ hm
    have no_sum : ∀ m ∈ holes, clear m (m+1) = true := by decide +kernel
    have hy' : Part (n-x) := by rwa [show n-x = y by omega]
    have := excluded hr (n+1) (no_sum n hm) hx hy'
    omega
  · intro hm
    obtain ⟨p,-,hp,hq⟩ := (sharp 301).mpr le_rfl n hr ⟨he,hm⟩
    have := part_pos hq
    exact ⟨p,n-p,hp,hq,by omega⟩

theorem solve (n : ℕ) (hl : 100000 < n) (hr : n ≤ 100000000) (he : n % 4 = 2) :
    IsSumOfTwo n := by
  have small : ∀ m ∈ holes, m ≤ 82 := by decide +kernel
  exact (sum_iff hr he).mpr (fun h => by have := small n h; omega)

end SemiprimeTwo

theorem OMA.solution : OMA.R_oeis_a006881_R2_H3_R1.H3 := by
  intro n lo hi he _ _
  exact SemiprimeTwo.solve n lo hi he
