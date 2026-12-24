import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2.H4: hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2
-- Credit: @Cameron-Lyons
-- H4 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,4,true),(5,2,true),(13,1,true)] 469 4 (10^21)

/-!
For 26325 times four ordered prime powers, the divisor sum interval
leaves only a possible excess of 2. The multiplicative mean and reduction
modulo 3 rule out repeated primes. For the four single primes, the product
of the last two is in a fixed residue class modulo 4·26257·(p+1)·(q+1).
There are at most eight lifts, each tested by a discriminant calculation.
-/

namespace Four469
open Finset ArithmeticFunction

def firsts : List ℕ := [
  487, 523, 541, 547, 577, 601, 607, 613, 631, 643, 661, 673, 691, 733, 751, 757,
  787, 811, 823, 853, 877, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093,
  1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453,
  1471, 1483, 1531, 1543]

def seconds : List ℕ := [
  487, 523, 541, 547, 577, 601, 607, 613, 631, 643, 661, 673, 691, 733, 751, 757,
  787, 811, 823, 853, 877, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093,
  1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453,
  1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1693, 1723, 1747, 1753, 1777, 1783, 1801,
  1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2083, 2113, 2137, 2143, 2161, 2203,
  2221, 2251, 2281, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2551, 2557,
  2593, 2617, 2647, 2671, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2851, 2857, 2887, 2917,
  2953, 2971, 3001, 3037, 3061, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3307, 3313, 3331, 3343,
  3361, 3373, 3391, 3433, 3463, 3511, 3517, 3541, 3547, 3571, 3583, 3607, 3631, 3637, 3643, 3673,
  3697, 3727, 3733, 3793, 3823, 3853, 3877, 3907, 3931, 3943, 3967, 4021, 4027, 4051, 4057, 4093,
  4111, 4153, 4177, 4201, 4231, 4243, 4261, 4273, 4297, 4327, 4357, 4363, 4423, 4441, 4447, 4483,
  4507, 4513, 4561, 4567, 4591, 4597, 4603, 4621, 4651, 4657, 4663, 4723, 4801, 4813, 4831, 4903,
  4933, 4951, 4957, 4987, 4993, 5011, 5023, 5077, 5101, 5107, 5113, 5167, 5197, 5227, 5233, 5281,
  5323, 5347, 5413, 5431, 5437, 5443, 5503, 5521, 5527, 5557, 5581, 5623, 5647, 5653, 5683, 5701,
  5737, 5743, 5791, 5821, 5827, 5851, 5857, 5881, 5923, 6007, 6037, 6043, 6067, 6073, 6091, 6121,
  6133, 6151, 6163, 6211, 6217, 6247, 6271, 6277, 6301, 6337, 6361, 6367, 6373, 6397, 6427, 6451,
  6481, 6547, 6553, 6571]

def eligible (p : ℕ) : Prop := p.Coprime (Nat.factorial 90) ∧ (p+1).Coprime 195

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
lemma first_cover : ∀ i : Fin 1081, eligible (469+i.val) → 469+i.val ∈ firsts := by
  unfold eligible
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma second_cover : ∀ i : Fin 6131, eligible (469+i.val) → 469+i.val ∈ seconds := by
  unfold eligible
  decide +kernel

def negInv (b u : ℕ) : ℕ := ((-b.gcdA u) % (u : ℤ)).toNat

/-- Given the proposed product m, compute the sum R from the divisor
equation and check whether the discriminant could be a square. -/
def candidate (X Y m : ℕ) : Prop :=
  Y*m < 10^21 ∧
  let R := (Y*m+1)/X-m-1
  (Nat.sqrt (R^2-4*m))^2+4*m = R^2

def pairTest (p q : ℕ) : Prop :=
  let X := 26257*(p+1)*(q+1)
  let Y := 26325*p*q
  let u := 4*X
  let a := negInv Y u
  p < q → X < Y → Y*q^2 < X*(q+1)^2 → u.gcd Y = 1 →
    u ∣ Y*a+1 ∧ ∀ i : Fin 8, ¬candidate X Y (u*i.val+a%u)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma checked : ∀ p ∈ firsts, ∀ q ∈ seconds, pairTest p q := by
  unfold pairTest candidate
  decide +kernel


lemma ratio {A B a b p t : ℕ} (h : A*b ≤ B*a) (ht : t ≤ p) :
    A*(p+1)*(b*t) ≤ B*p*(a*(t+1)) := by
  calc
    _ = A*b*((p+1)*t) := by ac_rfl
    _ ≤ B*a*(p*(t+1)) := Nat.mul_le_mul h (by rw [add_mul, mul_add, one_mul, mul_one]; omega)
    _ = _ := by ac_rfl

lemma tighten {A B a b : ℕ} (h : A*b ≤ B*a) (pos : 0 < b) (hi : B < A) : b < a := by
  by_contra! bad
  exact (not_lt_of_ge (h.trans (Nat.mul_le_mul_left _ bad))) (Nat.mul_lt_mul_of_pos_right hi pos)

lemma make_candidate {X Y r s : ℕ} (xp : 0 < X) (rs : r < s)
    (size : Y*(r*s) < 10^21) (eq : Y*(r*s)+1 = X*((r+1)*(s+1))) :
    candidate X Y (r*s) := by
  refine ⟨size, ?_⟩
  dsimp only
  rw [eq, Nat.mul_div_cancel_left _ xp]
  have R : (r+1)*(s+1)-r*s-1 = r+s := by
    rw [show (r+1)*(s+1) = r*s+1+(r+s) by ring]
    omega
  rw [R]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le rs.le
  have H : (r+(r+k))^2 = k^2+4*(r*(r+k)) := by ring
  rw [H, Nat.add_sub_cancel, Nat.sqrt_eq']

lemma prime_ok {p u Y : ℕ} (hp : p.Prime) (lo : 469 ≤ p)
    (cp : Nat.Coprime u Y) (hd : p+1 ∣ u) (hy : 195 ∣ Y) : eligible p := by
  refine ⟨?_, (cp.of_dvd_left hd).of_dvd_right hy⟩
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

lemma lift_exclude {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (lo : 469 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (size : 26325*p*q*r*s < 10^21)
    (eq : 26325*p*q*r*s+1 = 26257*(p+1)*(q+1)*(r+1)*(s+1)) : False := by
  let X := 26257*(p+1)*(q+1)
  let Y := 26325*p*q
  let u := 4*X
  let m := r*s
  have hi : Y*r*s < X*(r+1)*(s+1) := eq.le
  have h₀ : 26257*26325 ≤ 26325*26257 := by decide
  have pc : p < 1550 := by
    by_contra! h
    have bad := tighten (ratio (ratio (ratio (ratio h₀ h)
      (h.trans pq.le)) (h.trans (pq.trans qr).le)) (h.trans (pq.trans (qr.trans rs)).le))
      (by decide) hi
    exact absurd bad (by decide)
  have qc : q < 6600 := by
    by_contra! h
    have bad := tighten (ratio (ratio (ratio (ratio h₀ lo) h) (h.trans qr.le))
      (h.trans (qr.trans rs).le)) (by decide) hi
    exact absurd bad (by decide)
  have py : 0 < Y := by unfold Y; have := hp.pos; have := hq.pos; positivity
  have px : 0 < X := by unfold X; positivity
  have bal : Y*q^2 < X*(q+1)^2 := by
    have h := tighten (ratio (ratio (show X*Y ≤ Y*X by rw [mul_comm X]) qr.le)
      (qr.trans rs).le) (by have := hq.pos; positivity) hi
    simpa only [sq, mul_assoc] using h
  have hsmall : X < Y := by
    by_contra! h
    have h₁ : Y*(r+1)*(s+1) ≤ X*(r+1)*(s+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    have h₂ : Y*r*s ≤ Y*(r+1)*s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left Y (Nat.le_succ r))
    rw [mul_add (Y*(r+1)), mul_one] at h₁
    change Y*r*s+1 = X*(r+1)*(s+1) at eq
    have h₃ : 1 < Y*(r+1) :=
      lt_of_lt_of_le (by omega : 1 < r+1) (Nat.le_mul_of_pos_left _ py)
    omega
  have eq' : Y*m+1 = X*((r+1)*(s+1)) := by
    change Y*r*s+1 = X*(r+1)*(s+1) at eq
    simpa only [m, mul_assoc] using eq
  have hd : u ∣ Y*m+1 := by
    rw [eq', mul_comm X]
    have dr : 2 ∣ r+1 := by have := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega)); omega
    have ds : 2 ∣ s+1 := by have := Nat.odd_iff.mp (hs.odd_of_ne_two (by omega)); omega
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul dr ds) X
  have hcop : Nat.Coprime u Y := by
    have h := (Nat.gcd_dvd_left u Y).trans hd
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right u Y) m)).mp h)
  have hY : 195 ∣ Y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 195 ∣ 26325) p) q
  have pp := prime_ok hp lo hcop (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_left (p+1) 26257) (q+1)) 4) hY
  have qq := prime_ok hq (lo.trans pq.le) hcop
    (dvd_mul_of_dvd_right (dvd_mul_left (q+1) (26257*(p+1))) 4) hY
  have mp : p ∈ firsts := by
    have h := first_cover ⟨p-469, by omega⟩
    simp only [Nat.add_sub_of_le lo] at h
    exact h pp
  have mq : q ∈ seconds := by
    have h := second_cover ⟨q-469, by omega⟩
    simp only [Nat.add_sub_of_le (lo.trans pq.le)] at h
    exact h qq
  obtain ⟨cert, dis⟩ := checked p mp q mq pq hsmall bal hcop
  let a := negInv Y u
  have me : Y*m ≡ Y*a [MOD u] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr cert).symm)
  have mr : m%u = a%u := me.cancel_left_of_coprime hcop
  have size' : Y*m < 10^21 := by simpa only [m, Y, mul_assoc] using size
  have bound : m/u < 8 := by
    rw [Nat.div_lt_iff_lt_mul (by unfold u; positivity)]
    by_contra! high
    have y₀ : 26325*469*469 ≤ Y :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 26325 lo) (lo.trans pq.le)
    have u₀ : 4*(26257*470*470) ≤ u :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ lo))
        (Nat.succ_le_succ (lo.trans pq.le)))
    have bad := (Nat.mul_le_mul y₀ ((Nat.mul_le_mul_left 8 u₀).trans high)).trans_lt size'
    exact absurd bad (by decide)
  apply dis ⟨m/u, bound⟩
  change candidate X Y (u*(m/u)+a%u)
  rw [← mr, Nat.div_add_mod]
  exact make_candidate px rs size' eq'

end Four469
namespace Four469

open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L16-L17 (via LTS Wiki)
def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L34-L34 (via LTS Wiki)
def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L36-L38 (via LTS Wiki)
def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L40-L63 (via LTS Wiki)
lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L65-L67 (via LTS Wiki)
def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := (1 <<< (b + 1 - a)) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L69-L79 (via LTS Wiki)
lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb


lemma prime_divisor_sum {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

lemma omit_excess {n d E : ℕ} (hn : 0 < n) (hd : d ∣ n) (hl : E < n)
    (hx : E + 2*n = sigma 1 n) (hs : ∃ s ⊆ d.divisors, ∑ i ∈ s, i = E) :
    n.Pseudoperfect := by
  obtain ⟨s, hsub, hsum⟩ := hs
  have h : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (fun j _ => Nat.zero_le j) hi
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hsub hi)).1.trans hd,
      hle.trans_lt (hsum ▸ hl)⟩
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have htotal := sum_sdiff (f := fun i : ℕ => i) h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hx
  omega

/-- Only small divisors are needed to start the interval. -/
def seed : List ℕ :=
  [1,3,5,9,13,15,25,27,39,45,65,75,81,117,135,195,225,
   325,351,405,585,675,975,1053,1755,2025,2925,5265,8775]

lemma seed_mem : seed.toFinset ⊆ Nat.divisors 26325 := by
  have h : ∀ d ∈ seed, d ∣ 26325 := by decide +kernel
  intro d hd
  exact Nat.mem_divisors.mpr ⟨h d (List.mem_toFinset.mp hd), by decide⟩

lemma seed_cover : Covered (Nat.divisors 26325) 12 26000 := by
  have c := cover_of_bitIntervalOk (ds := seed) (a := 12) (b := 26000)
    (by decide +kernel) (by decide +kernel)
  intro x lo hi
  obtain ⟨t, ht, he⟩ := c x lo hi
  exact ⟨t, ht.trans seed_mem, he⟩

lemma seed_low {x : ℕ} (hx : 0 < x) (hl : x < 12) (hev : 2 ∣ x) (h₂ : x ≠ 2) :
    ∃ t ⊆ Nat.divisors 26325, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 12, 0 < i.val → 2 ∣ i.val → i.val ≠ 2 →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x, hl⟩ hx hev h₂)
  exact ⟨t, ht.trans seed_mem, he⟩

lemma base_sigma : sigma 1 26325 = 52514 := by
  rw [show (26325:ℕ) = 3^4*5^2*13 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4*5^2) 13),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (5^2)),
    sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_five,
    prime_divisor_sum (by decide : Nat.Prime 13)]
  decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9baac9f7a8bb6649fe359ca4440551ce4a46860e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2.H3.R1.H2.lean#L443-L455 (via LTS Wiki)
private lemma no_large_prime_dvd_26325 :
    ∀ p : ℕ, p.Prime → 13 < p → ¬ p ∣ 26325 := by
  intro p hp h13 hd
  have h26325 : 26325 = 3 ^ 4 * (5 ^ 2 * 13) := by norm_num
  rw [h26325] at hd
  rcases hp.dvd_mul.mp hd with h3 | h513
  · have : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h3) |>.resolve_left hp.ne_one
    omega
  · rcases hp.dvd_mul.mp h513 with h5 | h13d
    · have : p = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h5) |>.resolve_left hp.ne_one
      omega
    · have : p = 13 := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13d |>.resolve_left hp.ne_one
      omega

lemma base_coprime {p : ℕ} (hp : p.Prime) (lo : 469 ≤ p) : p.Coprime 26325 :=
  hp.coprime_iff_not_dvd.mpr (no_large_prime_dvd_26325 p hp (by omega))

/-- Below 12, every value or its immediate predecessor is available. -/
lemma nearby {m x : ℕ} (hm : 0 < m) (hd : 26325 ∣ m) (hx : x < 12) :
    ∃ t ⊆ m.divisors, (∑ i ∈ t, i) ≤ x ∧ x ≤ (∑ i ∈ t, i)+1 := by
  have small : ∀ i : Fin 12, (subsetBits seed).testBit i.val = true ∨
      (subsetBits seed).testBit (i.val-1) = true := by decide +kernel
  have sub := seed_mem.trans (Nat.divisors_subset_of_dvd hm.ne' hd)
  rcases small ⟨x,hx⟩ with h|h
  · obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel) h
    exact ⟨t, ht.trans sub, he.le, he.symm.le.trans (Nat.le_succ _)⟩
  · change (subsetBits seed).testBit (x-1) = true at h
    obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel) h
    exact ⟨t, ht.trans sub, by omega, by omega⟩

/-- Round the quotient down by at most one. The remainder then belongs to
[12,12+2q), where it can be represented using only divisors prime to q. -/
lemma cover_pow {m q U : ℕ} (hm : 0 < m) (hd : 26325 ∣ m) (hq : q.Prime)
    (hc : q.Coprime m) (hw : 2*q+12 ≤ U) (h : Covered m.divisors 12 U) (e : ℕ) :
    Covered (m*q^e).divisors 12 (U*q^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro x hl hu
    have pos := hq.pos
    have pm := Nat.mul_pos hm (pow_pos pos e)
    have above := Nat.mul_pos pm pos
    have sub := Nat.divisors_subset_of_dvd above.ne'
      ((dvd_mul_right m (q^e)).trans (dvd_mul_right _ q))
    let b := (x-12) / q
    have up : b ≤ U*q^e := (Nat.div_le_iff_le_mul pos).mpr (by omega)
    obtain ⟨t, ht, tl, tu⟩ :
        ∃ t ⊆ (m*q^e).divisors, (∑ i ∈ t, i) ≤ b ∧ b ≤ (∑ i ∈ t, i)+1 := by
      by_cases low : b < 12
      · exact nearby pm (hd.trans (dvd_mul_right m (q^e))) low
      obtain ⟨t, ht, he⟩ := ih b (by omega) up
      exact ⟨t, ht, he.le, he.symm.le.trans (Nat.le_succ _)⟩
    let a := x-q*(∑ i ∈ t, i)
    have bounds : 12 ≤ a ∧ a ≤ U ∧ a+q*(∑ i ∈ t, i) = x := by
      have l := Nat.mul_le_mul_left q tl
      have u := Nat.mul_le_mul_left q tu
      rw [mul_add, mul_one] at u
      have decomp : (x-12)%q + q*b = x-12 := Nat.mod_add_div (x-12) q
      have rem := Nat.mod_lt (x-12) pos
      dsimp only [a]
      omega
    obtain ⟨s, hs, se⟩ := h a bounds.1 bounds.2.1
    have disj : Disjoint s (t.image (q*·)) := by
      rw [disjoint_left]
      intro d hd hmem
      obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
      exact hq.coprime_iff_not_dvd.mp hc ((dvd_mul_right q i).trans (Nat.mem_divisors.mp (hs hd)).1)
    refine ⟨s ∪ t.image (q*·), union_subset (hs.trans sub) ?_, ?_⟩
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
      rw [Nat.mem_divisors, mul_comm q]
      exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (ht hi)).1 q, above.ne'⟩
    · rw [sum_union disj, sum_image (mul_right_injective₀ pos.ne').injOn, se, ← mul_sum]
      exact bounds.2.2


lemma sigma2025 : sigma 1 2025 = 3751 := by
  rw [show (2025:ℕ) = 3^4*5^2 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (5^2)),
    sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_five]
  decide

/-- The divisor n/13 controls the upper endpoint for every choice of exponents. -/
lemma excess {X : ℕ} (px : 0 < X) (cx : Nat.Coprime 26325 X)
    (cv : Covered (26325*X).divisors 12 (26000*X))
    (hw : (26325*X).Weird)
    (hd : ∀ d ∈ (26325*X).properDivisors, d.Deficient) :
    26325*X+1 = 26257*sigma 1 X := by
  have ha := hw.1
  have had : 2*(26325*X) < sigma 1 (26325*X) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    omega
  have small : sigma 1 (2025*X) < 2*(2025*X) := by
    have hd' := hd (2025*X) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right (by decide : 2025 ∣ 26325) X, by omega⟩)
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd'
    omega
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (cx.of_dvd_left (by decide : 2025 ∣ 26325)), sigma2025] at small
  let E := sigma 1 (26325*X) - 2*(26325*X)
  have hE : E + 2*(26325*X) = sigma 1 (26325*X) := Nat.sub_add_cancel had.le
  have hsig : E + 2*(26325*X) = 52514*sigma 1 X := by
    rw [hE, isMultiplicative_sigma.map_mul_of_coprime cx, base_sigma]
  have pn : 0 < 26325*X := by omega
  have hu : E < 4050*X := by omega
  suffices E = 2 by omega
  by_contra! bad
  apply hw.2
  by_cases h : E < 12
  · exact omit_excess pn (dvd_mul_right _ _) (by omega) hE
      (seed_low (by omega) h (by omega) bad)
  exact omit_excess pn (dvd_refl _) (by omega) hE (cv E (by omega) (by omega))

structure Block (X S : ℕ) : Prop where
  pos : 0 < X
  cop : Nat.Coprime 26325 X
  sig : sigma 1 X = S
  cover : Covered (26325*X).divisors 12 (26000*X)

lemma Block.add {X S t : ℕ} (h : Block X S) (ht : t.Prime)
    (hc : t.Coprime (26325*X)) (room : 2*t+12 ≤ 26000*X) (e : ℕ) :
    Block (X*t^e) (S*sigma 1 (t^e)) where
  pos := Nat.mul_pos h.pos (pow_pos ht.pos e)
  cop := h.cop.mul_right ((Nat.coprime_mul_iff_right.mp hc).1.symm.pow_right e)
  sig := by
    rw [isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_mul_iff_right.mp hc).2.symm.pow_right e), h.sig]
  cover := by
    simpa only [mul_assoc] using cover_pow (Nat.mul_pos (by decide) h.pos) (dvd_mul_right _ _) ht hc
      room h.cover e


lemma init {p : ℕ} (hp : p.Prime) (lo : 469 ≤ p) (room : 2*p+12 ≤ 26000) (a : ℕ) :
    Block (p^a) (sigma 1 (p^a)) :=
  ⟨pow_pos hp.pos a, (base_coprime hp lo).symm.pow_right a, rfl,
    cover_pow (by decide) (dvd_refl _) hp (base_coprime hp lo) room seed_cover a⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddb0321148634374c494f66833d2d20180d58347/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H1.lean#L9297-L9375 (via LTS Wiki)
theorem fang_multiplicative_mean {qs : List ℕ} {z : ℕ}
    (hprod : qs.prod ≤ z ^ qs.length) :
    (z + 1) ^ qs.length * qs.prod ≤ z ^ qs.length * (qs.map (· + 1)).prod := by
  by_cases hn : qs.length = 0
  · simp [List.length_eq_zero_iff.mp hn]
  let q (i : Fin qs.length) : ℝ := qs[i.val]
  let P : ℝ := ∏ i : Fin qs.length, q i
  let D : ℝ := ∏ i : Fin qs.length, (q i + 1)
  let w : ℝ := (qs.length : ℝ)⁻¹
  let p : ℝ := P ^ w
  let d : ℝ := D ^ w
  have hq (i : Fin qs.length) : 0 ≤ q i := Nat.cast_nonneg _
  have hq1 (i : Fin qs.length) : 0 < q i + 1 :=
    add_pos_of_nonneg_of_pos (hq i) zero_lt_one
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => hq i
  have hD0 : 0 < D := Finset.prod_pos fun i _ => hq1 i
  have hd0 : 0 < d := Real.rpow_pos_of_pos hD0 w
  have hw0 : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw : (∑ _i : Fin qs.length, w) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (qs.length : ℝ) ≠ 0)
  have mean_le (f : Fin qs.length → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ w ≤ ∑ i, w * f i := by
    rw [← Real.finsetProd_rpow Finset.univ f (fun i _ => hf i)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => w) f
      (fun _ _ => hw0) hw (fun i _ => hf i)
  have hratio := mean_le (fun i => q i / (q i + 1))
    (fun i => div_nonneg (hq i) (hq1 i).le)
  have hcomplement := mean_le (fun i => 1 / (q i + 1))
    (fun i => div_nonneg zero_le_one (hq1 i).le)
  rw [Finset.prod_div_distrib, Real.div_rpow hP0 hD0.le] at hratio
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Real.div_rpow zero_le_one hD0.le,
    Real.one_rpow] at hcomplement
  have hsum :
      (∑ i : Fin qs.length, w * (q i / (q i + 1))) +
        (∑ i : Fin qs.length, w * (1 / (q i + 1))) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin qs.length, w := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, ← add_div, div_self (hq1 i).ne', mul_one]
      _ = 1 := hw
  have hmean : p + 1 ≤ d := by
    rw [← one_mul d, ← div_le_iff₀ hd0, add_div]
    exact (add_le_add hratio hcomplement).trans_eq hsum
  have hP : P = (qs.prod : ℝ) := by
    change (∏ i : Fin qs.length, (qs[i.val] : ℝ)) = _
    rw [← Nat.cast_prod (fun i : Fin qs.length => qs[i.val]) Finset.univ,
      Fin.prod_univ_getElem]
  have hD : D = ((qs.map Nat.succ).prod : ℝ) := by
    let shifted (i : Fin qs.length) : ℕ := qs[i.val].succ
    have hshifted : (∏ i, shifted i) = (qs.map Nat.succ).prod :=
      Fin.prod_univ_fun_getElem qs Nat.succ
    calc
      D = ∏ i, (shifted i : ℝ) := by simp only [D, shifted, q, Nat.cast_succ]
      _ = ((∏ i, shifted i) : ℕ) := (Nat.cast_prod shifted Finset.univ).symm
      _ = ((qs.map Nat.succ).prod : ℝ) := congrArg (fun x : ℕ => (x : ℝ)) hshifted
  have hz0 : 0 ≤ (z : ℝ) := Nat.cast_nonneg _
  have hPz : P ≤ (z : ℝ) ^ qs.length := by
    rw [hP]
    exact_mod_cast hprod
  have hpz : p ≤ (z : ℝ) := by
    calc
      p ≤ ((z : ℝ) ^ qs.length) ^ w := Real.rpow_le_rpow hP0 hPz hw0
      _ = (z : ℝ) := Real.pow_rpow_inv_natCast hz0 hn
  have hlinear : ((z : ℝ) + 1) * p ≤ (z : ℝ) * d := by
    calc
      ((z : ℝ) + 1) * p = (z : ℝ) * p + p := by rw [add_mul, one_mul]
      _ ≤ (z : ℝ) * p + z := add_le_add_right hpz _
      _ = (z : ℝ) * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ (z : ℝ) * d := mul_le_mul_of_nonneg_left hmean hz0
  have hpowered := pow_le_pow_left₀
    (mul_nonneg (add_nonneg hz0 zero_le_one) (Real.rpow_nonneg hP0 w)) hlinear qs.length
  change (((z : ℝ) + 1) * (P ^ (qs.length : ℝ)⁻¹)) ^ qs.length ≤
    ((z : ℝ) * (D ^ (qs.length : ℝ)⁻¹)) ^ qs.length at hpowered
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hP0 hn,
    Real.rpow_inv_natCast_pow hD0.le hn, hP, hD] at hpowered
  exact_mod_cast hpowered


def shift (qs : List ℕ) : ℕ := (qs.map (·+1)).prod

lemma pow_lower {p e : ℕ} (hp : 0 < p) (he : 0 < e) : p ≤ p^e :=
  (pow_one p).symm.le.trans (Nat.pow_le_pow_right hp he)

lemma sigma_extra {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    sigma 1 (p^a) * p^b ≤ sigma 1 (p^(a+b)) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    show a+b+1 = b+(a+1) by omega]
  conv_rhs => rw [sum_range_add]
  apply le_trans _ (Nat.le_add_left _ _)
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [add_comm b i, pow_add])

lemma sigma_tail {p : ℕ} (hp : p.Prime) (b : ℕ) :
    (p+1)*p^b ≤ sigma 1 (p^(1+b)) := by
  simpa only [pow_one, prime_divisor_sum hp] using sigma_extra hp 1 b


/-- Write K for the extra multiplier after removing one copy of each prime.
If K were at least 8000, the geometric mean of the four primes would be at
most 1500. This forces a larger excess than is available. -/
lemma multiplier {K : ℕ} {qs : List ℕ}
    (hl : qs.length = 4) (pos : 0 < K*qs.prod)
    (size : 26325*(K*qs.prod) < 10^21)
    (upper : 26257*(K*shift qs) ≤ 26325*(K*qs.prod)+1) :
    K < 8000 := by
  by_contra! hk
  have hprod : qs.prod ≤ 1500^qs.length := by
    rw [hl]
    have := Nat.mul_le_mul_right qs.prod hk
    omega
  have h := fang_multiplicative_mean hprod
  rw [hl] at h
  change 1501^4*qs.prod ≤ 1500^4*shift qs at h
  have bound := Nat.mul_le_mul_left K h
  rw [mul_left_comm K, mul_left_comm K (1500^4)] at bound
  omega

lemma offsets {a b c d p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 469 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (size : 26325*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d) < 10^21)
    (he : 26325*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d)+1 =
        26257*sigma 1 (p^(1+a))*sigma 1 (q^(1+b))*sigma 1 (r^(1+c))*sigma 1 (s^(1+d))) :
    a+b+c+d ≤ 1 := by
  let K := p^a*q^b*r^c*s^d
  let qs := [p,q,r,s]
  have eq : 26325*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d) =
      26325*(K*qs.prod) := by
    simp only [K, qs, List.prod_cons, List.prod_nil, pow_add, pow_one]
    ring
  rw [eq] at size he
  have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 26257 (sigma_tail hp a)) (sigma_tail hq b))
      (sigma_tail hr c)) (sigma_tail hs d)
  rw [← he] at lower
  have up : 26257*(K*shift qs) ≤ 26325*(K*qs.prod)+1 := by
    refine le_trans (le_of_eq ?_) lower
    simp only [K, qs, shift, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have pos : 0 < K*qs.prod := by
    have := hp.pos
    have := hq.pos
    have := hr.pos
    have := hs.pos
    simp only [K, qs, List.prod_cons, List.prod_nil]
    positivity
  have hk := multiplier (by rfl) pos size up
  have step : 469^(a+b+c+d) ≤ K := by
    simp only [pow_add, K]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left lo a)
      (Nat.pow_le_pow_left (by omega) b)) (Nat.pow_le_pow_left (by omega) c))
      (Nat.pow_le_pow_left (by omega) d)
  by_contra! bad
  have h := (Nat.pow_le_pow_right (by decide : 0 < 469) bad).trans_lt (step.trans_lt hk)
  exact absurd h (by decide)


lemma square_sigma {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = p^2+p+1 := by
  rw [sigma_one_apply_prime_pow hp, sum_range_succ, sum_range_succ, sum_range_one, pow_zero, pow_one]
  ring

lemma step_mod {n p e : ℕ} (hp : p.Prime) (lo : 469 ≤ p) (h : n%3 = 0 ∨ n%3 = e) :
    (n*(p+1))%3 = 0 ∨ (n*(p+1))%3 = (e*2)%3 := by
  have h₀ : ¬3 ∣ p := by
    intro d
    rcases (Nat.dvd_prime hp).mp d with hd | hd <;> omega
  rw [Nat.mul_mod]
  rcases h with h | h
  · simp [h]
  rcases (show (p+1)%3 = 0 ∨ (p+1)%3 = 2 by omega) with h₁ | h₁
  · simp [h₁]
  · exact Or.inr (by rw [h, h₁])


/-- One square and three single primes give residue zero or two on the
right of the halved divisor-sum equation. Its left side is one modulo 3. -/
lemma sq_case {p q r t X : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (lp : 469 ≤ p) (lq : 469 ≤ q) (lr : 469 ≤ r)
    (he : 26325*X+1 = 26257*(t^2+t+1)*(p+1)*(q+1)*(r+1)) : False := by
  have h₀ : (t^2+t+1)%3 = 0 ∨ (t^2+t+1)%3 = 1 := by
    have h : t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2 := by omega
    rw [sq, Nat.add_mod (t*t+t) 1, Nat.add_mod (t*t) t, Nat.mul_mod t t]
    rcases h with h|h|h <;> rw [h] <;> decide
  have h₁ : (26257*(t^2+t+1))%3 = 0 ∨ (26257*(t^2+t+1))%3 = 1 := by
    rw [Nat.mul_mod 26257, show 26257%3 = 1 by decide, one_mul, Nat.mod_mod]
    exact h₀
  have v := step_mod hr lr (step_mod hq lq (step_mod hp lp h₁))
  rw [← he] at v
  rw [Nat.add_mod, Nat.mul_mod 26325, show 26325%3 = 0 by decide, zero_mul, Nat.zero_mod] at v
  exact absurd v (by decide)

set_option maxHeartbeats 1000000 in
lemma gaps {a b c d p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 469 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (size : 26325*p^a*q^b*r^c*s^d < 10^21)
    (eq : 26325*p^a*q^b*r^c*s^d+1 =
        26257*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)) : False := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a from ha)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b from hb)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c from hc)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d from hd)
  have bound := offsets hp hq hr hs lo pq qr rs size eq
  by_cases ha : a = 1
  · rw [ha, show b = 0 by omega, show c = 0 by omega, show d = 0 by omega] at eq
    simp only [show (1:ℕ)+1 = 2 by decide, add_zero, pow_one, square_sigma hp,
      prime_divisor_sum hq, prime_divisor_sum hr, prime_divisor_sum hs] at eq
    apply sq_case (t := p) (X := p^2*q^1*r^1*s^1) hq hr hs
      (by omega) (by omega) (by omega)
    simpa only [pow_one, mul_assoc, mul_comm, mul_left_comm] using eq
  by_cases hb : b = 1
  · rw [show a = 0 by omega, hb, show c = 0 by omega, show d = 0 by omega] at eq
    simp only [show (1:ℕ)+1 = 2 by decide, add_zero, pow_one, square_sigma hq,
      prime_divisor_sum hp, prime_divisor_sum hr, prime_divisor_sum hs] at eq
    apply sq_case (t := q) (X := p^1*q^2*r^1*s^1) hp hr hs
      (by omega) (by omega) (by omega)
    simpa only [pow_one, mul_assoc, mul_comm, mul_left_comm] using eq
  by_cases hc : c = 1
  · rw [show a = 0 by omega, show b = 0 by omega, hc, show d = 0 by omega] at eq
    simp only [show (1:ℕ)+1 = 2 by decide, add_zero, pow_one, square_sigma hr,
      prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hs] at eq
    apply sq_case (t := r) (X := p^1*q^1*r^2*s^1) hp hq hs
      (by omega) (by omega) (by omega)
    simpa only [pow_one, mul_assoc, mul_comm, mul_left_comm] using eq
  by_cases hd : d = 1
  · rw [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega, hd] at eq
    simp only [show (1:ℕ)+1 = 2 by decide, add_zero, pow_one, square_sigma hs,
      prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hr] at eq
    apply sq_case (t := s) (X := p^1*q^1*r^1*s^2) hp hq hr
      (by omega) (by omega) (by omega)
    simpa only [pow_one, mul_assoc, mul_comm, mul_left_comm] using eq

  simp only [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega,
    show d = 0 by omega, add_zero, pow_one, prime_divisor_sum hp, prime_divisor_sum hq,
    prime_divisor_sum hr, prime_divisor_sum hs] at eq size
  exact lift_exclude hp hq hr hs lo pq qr rs size eq


lemma room {X C p r : ℕ} (base : C ≤ X)
    (threshold : 10^21 ≤ 26325*C*(10000*C)^r)
    (size : 26325*X*p^r < 10^21) : 2*p+12 ≤ 26000*X := by
  have cut : p < 10000*C := by
    by_contra! h
    exact (not_le.mpr size) (threshold.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 26325 base) (Nat.pow_le_pow_left h r)))
  omega

lemma upper {p : ℕ} (hp : p.Prime) (lo : 10000 ≤ p) (a : ℕ) :
    9999*sigma 1 (p^a) ≤ 10000*p^a := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have step : 10000*p^a ≤ p^(a+1) := by
      rw [pow_succ, mul_comm (p^a)]
      exact Nat.mul_le_mul_right _ lo
    omega

lemma upper_mul {a b A B c d X Y : ℕ}
    (h : a*A ≤ b*B) (k : c*X ≤ d*Y) :
    a*c*(A*X) ≤ b*d*(B*Y) := by
  calc
    _ = a*A*(c*X) := by ac_rfl
    _ ≤ b*B*(d*Y) := Nat.mul_le_mul h k
    _ = _ := by ac_rfl

/-- Abundance bounds the first prime even when the exponents are unknown. -/
lemma first_room {a b c d p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 469 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (cq : q.Coprime (26325*p^a)) (cr : r.Coprime (26325*p^a*q^b))
    (cs : s.Coprime (26325*p^a*q^b*r^c))
    (hw : (26325*p^a*q^b*r^c*s^d).Weird) : 2*p+12 ≤ 26000 := by
  by_contra! h
  have hi : 10000 ≤ p := by omega
  have ha := hw.1
  have had : 2*(26325*p^a*q^b*r^c*s^d) < sigma 1 (26325*p^a*q^b*r^c*s^d) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ha
    omega
  rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right c),
    isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right b),
    isMultiplicative_sigma.map_mul_of_coprime ((base_coprime hp lo).symm.pow_right a),
    base_sigma] at had
  have bounds := upper_mul (upper_mul (upper_mul (upper hp hi a) (upper hq (by omega) b))
    (upper hr (by omega) c)) (upper hs (by omega) d)
  have bad : 52650*(p^a*q^b*r^c*s^d) < 52514*(sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)) := by
    rw [show (52650:ℕ) = 2*26325 by decide]
    simpa only [mul_assoc] using had
  omega

set_option maxHeartbeats 1200000 in
lemma four {a b c d p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 469 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (size : 26325*p^a*q^b*r^c*s^d < 10^21)
    (hw : (26325*p^a*q^b*r^c*s^d).Weird)
    (hdef : ∀ x ∈ (26325*p^a*q^b*r^c*s^d).properDivisors, x.Deficient) : False := by
  have bp := pow_lower hp.pos ha
  have bq := pow_lower hq.pos hb
  have br := pow_lower hr.pos hc
  have bs := pow_lower hs.pos hd
  have u₁ := lo.trans bp
  have u₂ := Nat.mul_le_mul u₁ ((show 469 ≤ q by omega).trans bq)
  have u₃ := Nat.mul_le_mul u₂ ((show 469 ≤ r by omega).trans br)
  have cq : q.Coprime (26325*p^a) := by
    exact base_coprime hq (by omega)
      |>.mul_right (((Nat.coprime_primes hq hp).mpr (by omega)).pow_right a)
  have cr : r.Coprime (26325*p^a*q^b) := by
    exact base_coprime hr (by omega)
      |>.mul_right (((Nat.coprime_primes hr hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes hr hq).mpr (by omega)).pow_right b)
  have cs : s.Coprime (26325*p^a*q^b*r^c) := by
    exact base_coprime hs (by omega)
      |>.mul_right (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right b)
      |>.mul_right (((Nat.coprime_primes hs hr).mpr (by omega)).pow_right c)
  have k₁ := init hp lo (first_room hp hq hr hs lo pq qr rs cq cr cs hw) a
  have wq : 2*q+12 ≤ 26000*(p^a) := by
    apply room (r := 3) u₁ (by decide)
    have lower := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (26325*p^a))
      bq)
      ((show q ≤ r by omega).trans br))
      ((show q ≤ s by omega).trans bs)).trans_lt size
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using lower
  have k₂ := k₁.add hq (by simpa only [mul_assoc] using cq) wq b
  have wr : 2*r+12 ≤ 26000*(p^a*q^b) := by
    apply room (r := 2) u₂ (by decide)
    have lower := (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (26325*p^a*q^b))
      br)
      ((show r ≤ s by omega).trans bs)).trans_lt size
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using lower
  have k₃ := k₂.add hr (by simpa only [mul_assoc] using cr) wr c
  have ws : 2*s+12 ≤ 26000*(p^a*q^b*r^c) := by
    apply room (r := 1) u₃ (by decide)
    have lower := (Nat.mul_le_mul (le_refl (26325*p^a*q^b*r^c))
      bs).trans_lt size
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using lower
  have k₄ := k₃.add hs (by simpa only [mul_assoc] using cs) ws d
  have eq := excess k₄.pos k₄.cop k₄.cover
    (by simpa only [mul_assoc] using hw) (by simpa only [mul_assoc] using hdef)
  rw [k₄.sig] at eq
  exact gaps hp hq hr hs lo pq qr rs ha hb hc hd size (by simpa only [mul_assoc] using eq)

end Four469

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2.H4 := by
  intro xs ys hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨u, i⟩, x₁, hi, hxs1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v, j⟩, x₂, hj, hxs2, rfl⟩ := List.forall₂_cons_left_iff.mp hxs1
  obtain ⟨⟨w, k⟩, x₃, hk, hxs3, rfl⟩ := List.forall₂_cons_left_iff.mp hxs2
  obtain rfl := List.forall₂_nil_left_iff.mp hxs3
  obtain ⟨⟨p, c⟩, ⟨q, d⟩, ⟨r, e⟩, ⟨s, f⟩, rfl⟩ := List.length_eq_four.mp len
  dsimp only at hi hj hk
  obtain ⟨_, rfl, _, ei⟩ := hi
  obtain ⟨_, rfl, _, ej⟩ := hj
  obtain ⟨_, rfl, _, ek⟩ := hk
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, hc, pq, _, hq, _, hd, qr, _, hr, _, he, rs, _, hs, _, hf, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← ei rfl, ← ej rfl, ← ek rfl, pow_one, ← mul_assoc,
    show (3:ℕ)^4*5^2*13 = 26325 by decide]
  exact Four469.four hp hq hr hs lo (by omega) (by omega) (by omega) hc hd he hf
