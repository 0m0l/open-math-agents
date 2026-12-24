import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1
-- Credit: @pankajarm
-- Step Mathoverflow75792.complexity_two_pow.R2.H1.R1.H2.R1.H1

/-!
The Selfridge bound is discretely convex. For a number of complexity at most 87,
removing each factor of three saves three units in the bound for its cofactor.
-/

namespace PowerTwoCertificate
open Mathoverflow75792 OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1

-- E and the positive-index values of G follow the bounds of the parent reduction by @zxcipo753
-- https://github.com/lefttosolve2/open-math-agents/pull/282398.
-- After removing factors of three the residual cost may be zero, with cofactor one.
def E (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 1 else if k % 3 = 0 then 3 ^ (k / 3)
  else if k % 3 = 1 then 4 * 3 ^ (k / 3 - 1) else 2 * 3 ^ (k / 3)

def G (k : ℕ) : ℕ :=
  if k ≤ 6 then
    match k with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 8
  else
    max (if k % 2 = 0 then 2 ^ (k / 2) else 0)
      (if k % 3 = 0 then 2 * 3 ^ (k / 3 - 1) + 2
       else if k % 3 = 1 then 3 ^ (k / 3) + 1
       else 4 * 3 ^ (k / 3 - 1) + 4)

-- The forward differences of the Selfridge bound are nondecreasing.
private lemma slopeE (k : ℕ) (h : k ≤ 85) :
    E (k+1) + E (k+1) ≤ E k + E (k+2) := by
  have aux : ∀ j : Fin 86, E (j.val+1) + E (j.val+1) ≤ E j.val + E (j.val+2) := by
    decide
  exact aux ⟨k, by omega⟩

private lemma pushE (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 86) :
    E (a+1) + E b ≤ E a + E (b+1) := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b h ih =>
    have hs := slopeE b (by omega)
    specialize ih (by omega)
    change E (a+1) + E (b+1) ≤ E a + E (b+2)
    omega

private lemma sumE (c a b : ℕ) (ha : c ≤ a) (hb : a ≤ b) (h : a + b ≤ 87) :
    E a + E b ≤ E c + E (a+b-c) := by
  induction a, ha using Nat.le_induction generalizing b with
  | base => rw [Nat.add_sub_cancel_left]
  | succ a hca ih =>
    have hx := pushE a b (by omega) (by omega)
    have hy := ih (b+1) (by omega) (by omega)
    rw [show a.succ + b - c = a + (b+1) - c by omega]
    exact hx.trans hy

private lemma pairE (c a b : ℕ) (ha : c ≤ a) (hb : c ≤ b) (h : a+b ≤ 87) :
    E a + E b ≤ E c + E (a+b-c) := by
  rcases le_total a b with hle|hle
  · exact sumE c a b ha hle h
  · rw [add_comm (E a), add_comm a]
    exact sumE c b a hb hle (by omega)

lemma fourSum (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (h : a+b ≤ 87) :
    E a + E b ≤ 4 + E (a+b-4) :=
  pairE 4 a b ha hb h

set_option maxHeartbeats 3000000 in
private lemma multG : ∀ a b : Fin 88, a.val + b.val ≤ 87 →
    G a.val * G b.val ≤ G (a.val + b.val) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma sumG : ∀ k : Fin 88, ∀ t : Fin 30,
    3^t.val ≤ 1 + E (k.val-1) →
    3*t.val ≤ k.val ∧
    ((1 + E (k.val-1)) / 3^t.val ≤ G (k.val-3*t.val) ∨ (k.val = 3 ∧ t.val = 0)) := by
  decide +kernel

private lemma valuationLE {i j x y : ℕ} (he : 3^i * x = 3^j * y) (hx : ¬ 3 ∣ x) : j ≤ i := by
  by_contra! h
  have hd : 3^i * 3 ∣ 3^i * x := by
    rw [he, ← pow_succ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 h) y
  exact hx ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3^i)).mp hd)

private lemma addG {k t u : ℕ} (hk : k ≤ 87) (hs : 3^t*u ≤ 1 + E (k-1)) (hu : ¬ 3 ∣ u) :
    3*t ≤ k ∧ u ≤ G (k-3*t) := by
  have ht : 3^t ≤ 1 + E (k-1) :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < u)).trans hs
  have h30 : t < 30 := by
    have hmax : ∀ i : Fin 88, 1 + E (i.val-1) < 3^30 := by decide
    exact Nat.lt_of_not_ge fun hn =>
      (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 3) hn).trans ht))
        (hmax ⟨k, by omega⟩)
  have h := sumG ⟨k, by omega⟩ ⟨t, h30⟩ ht
  change 3*t ≤ k ∧ ((1 + E (k-1)) / 3^t ≤ G (k-3*t) ∨ (k = 3 ∧ t = 0)) at h
  refine ⟨h.1, ?_⟩
  rcases h.2 with h'|⟨rfl,rfl⟩
  · exact le_trans ((Nat.le_div_iff_mul_le (by positivity : 0 < 3^t)).2
      (by rwa [Nat.mul_comm])) h'
  · change 1*u ≤ 1+2 at hs
    change u ≤ 2
    omega

lemma gBound {m k t u : ℕ} (hr : Reachable m k) (hk : k ≤ 87)
    (he : m = 3^t*u) (hu : ¬ 3 ∣ u) : 3*t ≤ k ∧ u ≤ G (k-3*t) := by
  induction hr generalizing t u with
  | one =>
    apply addG hk _ hu
    rw [← he]
    decide
  | @add x y a b hx hy _ _ =>
    apply addG hk _ hu
    rw [← he]
    exact le_trans (Nat.add_le_add (reachable_le_E hx) (reachable_le_E hy))
      (pairE 1 a b (reachable_pos_snd hx) (reachable_pos_snd hy) hk)
  | @mul x y a b hx hy ihx ihy =>
    have hx0 : x ≠ 0 := by obtain ⟨_, _, h, _⟩ := hx.dec; omega
    have hy0 : y ≠ 0 := by obtain ⟨_, _, h, _⟩ := hy.dec; omega
    obtain ⟨i,v,hv,hx'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx0 3 (by decide)
    obtain ⟨j,w,hw,hy'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy0 3 (by decide)
    obtain ⟨hi,hv'⟩ := ihx (by omega) hx' hv
    obtain ⟨hj,hw'⟩ := ihy (by omega) hy' hw
    have hp : 3^t * u = 3^(i+j)*(v*w) := by
      rw [← he, hx', hy', pow_add, mul_mul_mul_comm]
    have hvw : ¬ 3 ∣ v*w := fun hd =>
      ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hd).elim hv hw
    have htt : t = i+j := le_antisymm (valuationLE hp.symm hvw) (valuationLE hp hu)
    rw [htt] at hp
    have huu := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^(i+j)) hp
    refine ⟨by omega, ?_⟩
    rw [huu, show a+b-3*t = (a-3*i)+(b-3*j) by omega]
    exact (Nat.mul_le_mul hv' hw').trans (multG ⟨a-3*i, by omega⟩
      ⟨b-3*j, by omega⟩ (by dsimp; omega))

private def trialBlock (p : ℕ) : ℕ → ℕ → Bool
  | 0, a => p % a != 0
  | k + 1, a => trialBlock p k a && trialBlock p k (a + 2^k)

private theorem trialBlock_sound {p : ℕ} (k a : ℕ)
    (h : trialBlock p k a = true) (m : ℕ) (lo : a ≤ m) (hi : m < a + 2^k) :
    ¬ m ∣ p := by
  induction k generalizing a with
  | zero =>
    have hm : m = a := by simp only [pow_zero] at hi; omega
    subst m
    simpa only [trialBlock, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero] using h
  | succ k ih =>
    rw [trialBlock, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hm : m < a + 2^k
    · exact ih a h.1 lo hm
    · exact ih (a + 2^k) h.2 (by omega) (by omega)

private theorem trialPrime (p k : ℕ) (hp : 2 ≤ p) (hs : p < (2 + 2^k)^2)
    (h : trialBlock p k 2 = true) : Nat.Prime p := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, fun m lo hi =>
    trialBlock_sound k 2 h m lo (lt_of_le_of_lt hi ?_)⟩
  exact Nat.sqrt_lt.mpr (by simpa only [pow_two] using hs)

set_option maxHeartbeats 4000000 in
theorem p2 : Nat.Prime 2 :=
  Nat.prime_two

set_option maxHeartbeats 4000000 in
theorem p3 : Nat.Prime 3 :=
  trialPrime 3 0 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5 : Nat.Prime 5 :=
  trialPrime 5 0 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p7 : Nat.Prime 7 :=
  trialPrime 7 0 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p11 : Nat.Prime 11 :=
  trialPrime 11 1 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p13 : Nat.Prime 13 :=
  trialPrime 13 1 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p17 : Nat.Prime 17 :=
  trialPrime 17 2 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p19 : Nat.Prime 19 :=
  trialPrime 19 2 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p23 : Nat.Prime 23 :=
  trialPrime 23 2 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p31 : Nat.Prime 31 :=
  trialPrime 31 2 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p37 : Nat.Prime 37 :=
  trialPrime 37 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p41 : Nat.Prime 41 :=
  trialPrime 41 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p43 : Nat.Prime 43 :=
  trialPrime 43 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p71 : Nat.Prime 71 :=
  trialPrime 71 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p73 : Nat.Prime 73 :=
  trialPrime 73 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p79 : Nat.Prime 79 :=
  trialPrime 79 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p89 : Nat.Prime 89 :=
  trialPrime 89 3 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p109 : Nat.Prime 109 :=
  trialPrime 109 4 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p127 : Nat.Prime 127 :=
  trialPrime 127 4 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p151 : Nat.Prime 151 :=
  trialPrime 151 4 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p223 : Nat.Prime 223 :=
  trialPrime 223 4 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p257 : Nat.Prime 257 :=
  trialPrime 257 4 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p331 : Nat.Prime 331 :=
  trialPrime 331 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p337 : Nat.Prime 337 :=
  trialPrime 337 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p397 : Nat.Prime 397 :=
  trialPrime 397 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p431 : Nat.Prime 431 :=
  trialPrime 431 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p467 : Nat.Prime 467 :=
  trialPrime 467 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p683 : Nat.Prime 683 :=
  trialPrime 683 5 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2113 : Nat.Prime 2113 :=
  trialPrime 2113 6 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5419 : Nat.Prime 5419 :=
  trialPrime 5419 7 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p8191 : Nat.Prime 8191 :=
  trialPrime 8191 7 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9719 : Nat.Prime 9719 :=
  trialPrime 9719 7 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p13367 : Nat.Prime 13367 :=
  trialPrime 13367 7 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p43691 : Nat.Prime 43691 :=
  trialPrime 43691 8 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p61681 : Nat.Prime 61681 :=
  trialPrime 61681 8 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p65537 : Nat.Prime 65537 :=
  trialPrime 65537 8 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p121369 : Nat.Prime 121369 :=
  trialPrime 121369 9 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p122921 : Nat.Prime 122921 :=
  trialPrime 122921 9 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p131071 : Nat.Prime 131071 :=
  trialPrime 131071 9 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p174763 : Nat.Prime 174763 :=
  trialPrime 174763 9 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p524287 : Nat.Prime 524287 :=
  trialPrime 524287 10 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p599479 : Nat.Prime 599479 :=
  trialPrime 599479 10 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2099863 : Nat.Prime 2099863 :=
  trialPrime 2099863 11 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p164511353 : Nat.Prime 164511353 :=
  trialPrime 164511353 14 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p174401083 : Nat.Prime 174401083 :=
  trialPrime 174401083 14 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p616318177 : Nat.Prime 616318177 :=
  trialPrime 616318177 15 (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2147483647 : Nat.Prime 2147483647 :=
  trialPrime 2147483647 16 (by decide) (by decide) (by decide +kernel)
/-
A finite certificate for the remaining near-extremal values.
A row (m,k) rules out an expression for m with k or fewer ones. The certificate
is checked by strong induction on m, so rows may point to each other only at
strictly smaller arguments. Trial division is unnecessary: a factored product
covers all possible last multiplications, and the additive estimate leaves
only summands of cost one, two, or three.
-/

def v (m : ℕ) : ℕ :=
  if m % 3 != 0 then 0 else if m % 9 != 0 then 1 else
  if m % 27 != 0 then 2 else if m % 81 != 0 then 3 else
  if m % 243 != 0 then 4 else 5

def cheap (m k : ℕ) : Bool :=
  decide (E k < m) ||
  let t := v m
  let u := m / 3^t
  (u % 3 != 0 && m == 3^t * u && (decide (k < 3*t) || decide (G (k-3*t) < u)))

lemma cheap_sound {m k : ℕ} (hk : k ≤ 87) (hc : cheap m k = true) : ¬ Reachable m k := by
  intro hr
  simp only [cheap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq] at hc
  rcases hc with h | ⟨⟨hu,he⟩,hlt⟩
  · exact (not_lt_of_ge (show m ≤ E k from reachable_le_E hr)) h
  · obtain ⟨h₁,h₂⟩ := gBound hr hk he (mt Nat.dvd_iff_mod_eq_zero.mp hu)
    exact hlt.elim (not_lt_of_ge h₁) (not_lt_of_ge h₂)

abbrev Factors := List (ℕ × ℕ)

def value : Factors → ℕ
  | [] => 1
  | (p,e) :: tail => p ^ e * value tail

def divs : Factors → List ℕ
  | [] => [1]
  | (p,e) :: tail => (List.range (e+1)).flatMap fun i =>
        (divs tail).map (fun x => p ^ i * x)

lemma mem_divs {L : Factors} (h : ∀ f ∈ L, Nat.Prime f.1) {x : ℕ}
    (hx : x ∣ value L) : x ∈ divs L := by
  induction L generalizing x with
  | nil =>
    rw [value, Nat.dvd_one] at hx
    simp [divs, hx]
  | cons f tail ih =>
    rcases f with ⟨p,e⟩
    rw [value] at hx
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hx
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (h (p,e) (by simp))).mp ha
    rw [divs]
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b,ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hb,rfl⟩⟩

structure Row where
  m : ℕ
  k : ℕ
  fs : Factors
  code : ℕ

def blocked (L : List Row) (m k : ℕ) : Bool :=
  cheap m k || L.any (fun r => r.m == m && decide (k ≤ r.k))

def Below (L : List Row) (M : ℕ) : Prop :=
  ∀ r ∈ L, r.m < M → ¬ Reachable r.m r.k

lemma blocked_sound {L : List Row} {M m k n : ℕ} (ih : Below L M)
    (hm : m < M) (hk : k ≤ 87) (hc : blocked L m k = true)
    (hr : Reachable m n) : k < n := by
  by_contra! h
  simp only [blocked, Bool.or_eq_true] at hc
  rcases hc with hcheap | hw
  · exact cheap_sound hk hcheap (hr.le h)
  obtain ⟨r,hmem,hh⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨he,hle⟩ := hh
  subst m
  exact ih r hmem hm (hr.le (h.trans hle))

/-- Base-100 digits give a proposed threshold for the smaller factor.
Each is checked on both sides of the split. -/
def splits (L : List Row) (m k : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, z =>
    let y := m / x
    if 1 < x ∧ x ≤ y then
      let a := z % 100
      decide (a < k) && blocked L x a && blocked L y (k-a-1) &&
        splits L m k xs (z / 100)
    else splits L m k xs z

lemma splits_sound {L : List Row} {m k : ℕ} (ih : Below L m)
    (hk : k ≤ 87) (xs : List ℕ) (z : ℕ) (hs : splits L m k xs z = true)
    {x y a b : ℕ} (hmem : x ∈ xs) (hx : x < m) (hy : y < m) (hle : x ≤ y)
    (hmul : x * y = m) (hr : Reachable x a) (hr' : Reachable y b) :
    k < a + b := by
  induction xs generalizing z with
  | nil => simp at hmem
  | cons d ds step =>
    rw [splits] at hs
    rcases List.mem_cons.mp hmem with he | hmem
    · subst d
      have h1 : 1 < x := by
        by_contra! hn
        have hxy := Nat.mul_le_mul_right y hn
        rw [one_mul] at hxy
        omega
      have hd : m / x = y := by rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
      change (if 1 < x ∧ x ≤ m / x then _ else _) = _ at hs
      rw [if_pos (show 1 < x ∧ x ≤ m / x by rw [hd]; exact ⟨h1,hle⟩)] at hs
      simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨hzk,hx₀⟩,hy₀⟩,_⟩ := hs
      have ha := blocked_sound ih hx (by omega) hx₀ hr
      have hb := blocked_sound ih hy (by omega) hy₀ hr'
      omega
    · dsimp only at hs
      split at hs
      · rw [Bool.and_eq_true] at hs
        exact step _ hs.2 hmem
      · exact step _ hs hmem


lemma smallSummand {L : List Row} {m k : ℕ} (ih : Below L m)
    (hk : k ≤ 87) (h1 : blocked L (m-1) (k-1) = true)
    (h2 : blocked L (m-2) (k-2) = true) (h3 : blocked L (m-3) (k-3) = true)
    {x y a b : ℕ} (hy : y < m) (hxy : x + y = m) (h : a ≤ 3)
    (hr : Reachable x a) (hr' : Reachable y b) : k < a+b := by
  have ha := reachable_pos_snd hr
  have hx : x ≤ E a := reachable_le_E hr
  have hxa : x ≤ a := by interval_cases a <;> norm_num [E] at hx ⊢ <;> omega
  have hxy' : blocked L y (k-x) = true := by
    have : 1 ≤ x := by omega
    have : x ≤ 3 := by omega
    rw [show y = m - x by omega]
    interval_cases x <;> assumption
  have : k - x < b := blocked_sound ih hy (by omega) hxy' hr'
  omega

def checkRow (primes : List ℕ) (L : List Row) (r : Row) : Bool :=
  decide (2 ≤ r.m) && decide (r.k ≤ 87) &&
  decide (4 + E (r.k - 4) < r.m) &&
  r.fs.all (fun f => primes.contains f.1) &&
  (r.m == value r.fs) &&
  blocked L (r.m-1) (r.k-1) && blocked L (r.m-2) (r.k-2) && blocked L (r.m-3) (r.k-3) &&
  splits L r.m r.k (divs r.fs) r.code

lemma row_sound {primes : List ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {L : List Row} (r : Row) (ih : Below L r.m)
    (hc : checkRow primes L r = true) : ¬ Reachable r.m r.k := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm,hk⟩,h4⟩,hf⟩,he⟩,h1⟩,h2⟩,h3⟩,hs⟩ := hc
  have hpr : ∀ f ∈ r.fs, Nat.Prime f.1 :=
    fun f h => hp _ (List.contains_iff_mem.mp (List.all_eq_true.mp hf f h))
  intro hr
  obtain ⟨x,hx,y,hy,a,ha,b,hb,hab,hrx,hry,h⟩ :=
    (reachable_iff_of_two_le _ _ hm).mp hr
  rcases h with hadd | hmul
  · by_cases a3 : a ≤ 3
    · exact (ne_of_lt (smallSummand ih hk h1 h2 h3 hy hadd a3 hrx hry)) hab.symm
    by_cases b3 : b ≤ 3
    · have := smallSummand ih hk h1 h2 h3 hx ((Nat.add_comm _ _).trans hadd) b3 hry hrx
      omega
    have hsum := fourSum a b (by omega) (by omega) (by omega)
    rw [hab] at hsum
    have hxe : x ≤ E a := reachable_le_E hrx
    have hye : y ≤ E b := reachable_le_E hry
    omega
  · rcases le_total x y with hle | hle
    · have hmem : x ∈ divs r.fs := mem_divs hpr ⟨y,he.symm.trans hmul.symm⟩
      have := splits_sound ih hk _ _ hs hmem hx hy hle hmul hrx hry
      omega
    · have hmul' := (Nat.mul_comm _ _).trans hmul
      have hmem : y ∈ divs r.fs := mem_divs hpr ⟨x,he.symm.trans hmul'.symm⟩
      have := splits_sound ih hk _ _ hs hmem hy hx hle hmul' hry hrx
      omega

lemma rows_sound {primes : List ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {L : List Row} (hc : L.all (checkRow primes L) = true) (M : ℕ) :
    Below L M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro r h hr
    exact row_sound hp r (ih _ hr) (List.all_eq_true.mp hc r h)


def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 43, 71, 73, 79, 89, 109, 127, 151, 223, 257, 331, 337, 397, 431, 467, 683, 2113, 5419, 8191, 9719, 13367, 43691, 61681, 65537, 121369, 122921, 131071, 174763, 524287, 599479, 2099863, 164511353, 174401083, 616318177, 2147483647]

lemma primes_sound : ∀ p ∈ ps, Nat.Prime p := by
  intro p hp
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p5
  · exact p7
  · exact p11
  · exact p13
  · exact p17
  · exact p19
  · exact p23
  · exact p31
  · exact p37
  · exact p41
  · exact p43
  · exact p71
  · exact p73
  · exact p79
  · exact p89
  · exact p109
  · exact p127
  · exact p151
  · exact p223
  · exact p257
  · exact p331
  · exact p337
  · exact p397
  · exact p431
  · exact p467
  · exact p683
  · exact p2113
  · exact p5419
  · exact p8191
  · exact p9719
  · exact p13367
  · exact p43691
  · exact p61681
  · exact p65537
  · exact p121369
  · exact p122921
  · exact p131071
  · exact p174763
  · exact p524287
  · exact p599479
  · exact p2099863
  · exact p164511353
  · exact p174401083
  · exact p616318177
  · exact p2147483647

def table : List Row := [
  ⟨23,10,[(23, 1)],0⟩,
  ⟨31,10,[(31, 1)],0⟩,
  ⟨69,13,[(3, 1), (23, 1)],2⟩,
  ⟨79,13,[(79, 1)],0⟩,
  ⟨93,13,[(3, 1), (31, 1)],2⟩,
  ⟨115,14,[(5, 1), (23, 1)],4⟩,
  ⟨127,14,[(127, 1)],0⟩,
  ⟨345,17,[(3, 1), (5, 1), (23, 1)],70204⟩,
  ⟨381,17,[(3, 1), (127, 1)],2⟩,
  ⟨431,18,[(431, 1)],0⟩,
  ⟨445,18,[(5, 1), (89, 1)],4⟩,
  ⟨683,19,[(683, 1)],0⟩,
  ⟨1143,20,[(3, 2), (127, 1)],502⟩,
  ⟨1335,21,[(3, 1), (5, 1), (89, 1)],70204⟩,
  ⟨1985,22,[(5, 1), (397, 1)],4⟩,
  ⟨2047,22,[(23, 1), (89, 1)],10⟩,
  ⟨2049,22,[(3, 1), (683, 1)],2⟩,
  ⟨2107,22,[(7, 2), (43, 1)],511⟩,
  ⟨2113,22,[(2113, 1)],0⟩,
  ⟨5955,25,[(3, 1), (5, 1), (397, 1)],70204⟩,
  ⟨6141,25,[(3, 1), (23, 1), (89, 1)],130210⟩,
  ⟨6223,25,[(7, 2), (127, 1)],1105⟩,
  ⟨6321,25,[(3, 1), (7, 2), (43, 1)],802110511⟩,
  ⟨6339,25,[(3, 1), (2113, 1)],2⟩,
  ⟨8525,26,[(5, 2), (11, 1), (31, 1)],911040710⟩,
  ⟨15709,28,[(23, 1), (683, 1)],10⟩,
  ⟨18669,28,[(3, 1), (7, 2), (127, 1)],802110514⟩,
  ⟨18963,28,[(3, 2), (7, 2), (43, 1)],1105081402110511⟩,
  ⟨25575,29,[(3, 1), (5, 2), (11, 1), (31, 1)],1207101302091114040710⟩,
  ⟨35333,30,[(89, 1), (397, 1)],13⟩,
  ⟨37933,30,[(7, 1), (5419, 1)],5⟩,
  ⟨38227,30,[(7, 1), (43, 1), (127, 1)],51114⟩,
  ⟨38335,30,[(5, 1), (11, 1), (17, 1), (41, 1)],11130415070811⟩,
  ⟨45655,31,[(5, 1), (23, 1), (397, 1)],140410⟩,
  ⟨47127,31,[(3, 1), (23, 1), (683, 1)],130210⟩,
  ⟨48599,31,[(23, 1), (2113, 1)],10⟩,
  ⟨56007,31,[(3, 2), (7, 2), (127, 1)],1105140802110514⟩,
  ⟨78545,32,[(5, 1), (23, 1), (683, 1)],140410⟩,
  ⟨105999,33,[(3, 1), (89, 1), (397, 1)],160213⟩,
  ⟨113799,33,[(3, 1), (7, 1), (5419, 1)],80205⟩,
  ⟨114681,33,[(3, 1), (7, 1), (43, 1), (127, 1)],8140216051114⟩,
  ⟨115005,33,[(3, 1), (5, 1), (11, 1), (17, 1), (41, 1)],141607101114021113150415070811⟩,
  ⟨136965,34,[(3, 1), (5, 1), (23, 1), (397, 1)],17071302140410⟩,
  ⟨145797,34,[(3, 1), (23, 1), (2113, 1)],130210⟩,
  ⟨174763,34,[(174763, 1)],0⟩,
  ⟨176665,34,[(5, 1), (89, 1), (397, 1)],41317⟩,
  ⟨233017,35,[(43, 1), (5419, 1)],11⟩,
  ⟨235635,35,[(3, 1), (5, 1), (23, 1), (683, 1)],17071302140410⟩,
  ⟨341397,36,[(3, 2), (7, 1), (5419, 1)],1105080205⟩,
  ⟨344043,36,[(3, 2), (7, 1), (43, 1), (127, 1)],1117050814170216051114⟩,
  ⟨349525,36,[(5, 2), (11, 1), (31, 1), (41, 1)],1609111415041717071011⟩,
  ⟨524287,37,[(524287, 1)],0⟩,
  ⟨524288,37,[(2, 19)],171513110907050301⟩,
  ⟨529995,37,[(3, 1), (5, 1), (89, 1), (397, 1)],7160218041317⟩,
  ⟨699051,38,[(3, 1), (43, 1), (5419, 1)],140211⟩,
  ⟨940285,39,[(5, 1), (89, 1), (2113, 1)],180413⟩,
  ⟨1048575,39,[(3, 1), (5, 2), (11, 1), (31, 1), (41, 1)],1912141718072010131402161909111415041717071011⟩,
  ⟨1048576,39,[(2, 20)],19171513110907050301⟩,
  ⟨1355755,40,[(5, 1), (397, 1), (683, 1)],41719⟩,
  ⟨1398101,40,[(23, 1), (89, 1), (683, 1)],101319⟩,
  ⟨1443179,40,[(683, 1), (2113, 1)],19⟩,
  ⟨2097151,41,[(7, 2), (127, 1), (337, 1)],1119051417⟩,
  ⟨2097152,41,[(2, 21)],19171513110907050301⟩,
  ⟨2099863,41,[(2099863, 1)],0⟩,
  ⟨2820855,42,[(3, 1), (5, 1), (89, 1), (2113, 1)],21071602180413⟩,
  ⟨4063295,43,[(5, 1), (23, 1), (89, 1), (397, 1)],14182204101317⟩,
  ⟨4067265,43,[(3, 1), (5, 1), (397, 1), (683, 1)],7200222041719⟩,
  ⟨4194303,43,[(3, 1), (23, 1), (89, 1), (683, 1)],13160222101319⟩,
  ⟨4194304,43,[(2, 22)],2119171513110907050301⟩,
  ⟨8388608,45,[(2, 23)],2119171513110907050301⟩,
  ⟨16777216,47,[(2, 24)],232119171513110907050301⟩,
  ⟨33554432,49,[(2, 25)],232119171513110907050301⟩,
  ⟨67108864,51,[(2, 26)],25232119171513110907050301⟩,
  ⟨119304647,52,[(7, 1), (11, 1), (31, 1), (151, 1), (331, 1)],221215202205172123072426101417⟩,
  ⟨134217728,53,[(2, 27)],25232119171513110907050301⟩,
  ⟨268435456,55,[(2, 28)],2725232119171513110907050301⟩,
  ⟨357913941,55,[(3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)],25151823250820242610271317200222261215202205172123072426101417⟩,
  ⟨363595115,55,[(5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],20222425122325261327151718042627151719200718202108222310251213⟩,
  ⟨509033161,56,[(7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],21232526132426271427161719052627151719200718202108222310251213⟩,
  ⟨536870912,57,[(2, 29)],2725232119171513110907050301⟩,
  ⟨1073741823,58,[(3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)],2818212628112327131520230525151823250820242610272913172002222628122915202205172123072426101417⟩,
  ⟨1073741824,59,[(2, 30)],292725232119171513110907050301⟩,
  ⟨1090785345,58,[(3, 1), (5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],232527281526282916182021072918202223102123241125261328151602202224251223252613272815171804262729151719200718202108222310251213⟩,
  ⟨1431655765,59,[(5, 1), (17, 1), (257, 1), (65537, 1)],28132004230816⟩,
  ⟨1527099483,59,[(3, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],242628291627291719202208291820222310212324112526132815160221232526132426271427291617190526272915291719200718202108222310251213⟩,
  ⟨2147483647,60,[(2147483647, 1)],0⟩,
  ⟨2147483648,61,[(2, 31)],292725232119171513110907050301⟩,
  ⟨2545165805,61,[(5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],252729301728301820222310302022242512232526132728153017180421232526132426271427291617190526272915291719200718202108222310251213⟩,
  ⟨3272356035,61,[(3, 2), (5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2628301829192123241021232526132426271428291618190523252728152628291630182021072930182022231021232411252613281516023020222425122325261327281530171804262729152930171920073018202108222310251213⟩,
  ⟨4294967295,62,[(3, 1), (5, 1), (17, 1), (257, 1), (65537, 1)],311623072611190228132004230816⟩,
  ⟨4294967296,63,[(2, 32)],31292725232119171513110907050301⟩,
  ⟨4581298449,62,[(3, 2), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2729311930202223251121232526132426271428291618190524262829162729301730192022082930182022231021232411252613281516023121232526132426271427291630171905262729152930171920073018202108222310251213⟩,
  ⟨5726623061,63,[(43691, 1), (131071, 1)],30⟩,
  ⟨6663706835,63,[(5, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],222313241415042818180820101131⟩,
  ⟨7635497415,64,[(3, 1), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],28302031212325261323252728152628291630311820210724262829162729301730321920220829303218202223102123241125261328151602252729301728303118202223103020222425122325261327281530171804312123252613242627142729163017190526272915293017192007303118202108222310251213⟩,
  ⟨8589934591,64,[(7, 1), (23, 1), (89, 1), (599479, 1)],27141805221013⟩,
  ⟨8589934592,65,[(2, 33)],31292725232119171513110907050301⟩,
  ⟨9817068105,64,[(3, 3), (5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],29312132222426271324262829162729301731192122082628303118293132192123241032212325261324262714282916311819052325272815262829163031182021072930321820222310212324112526132815160230322022242512232526132728153017180426272915293017192007303118202108222310251213⟩,
  ⟨9972894583,64,[(43, 1), (127, 1), (337, 1), (5419, 1)],24271130141724⟩,
  ⟨10180663220,64,[(2, 2), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2931213222242627142426272916272930173032192021082527293017272930183120212309293119212324112224251226271429161703272931321930322022242512322224262714252728152930173218200623252728152627291629301819210727293017311921220920222310242512271415012527293017283031183220222310303220222425122325261327281530171804312123252613242627142729163017190526272915293017192007303118202108222310251213⟩,
  ⟨13743895347,65,[(3, 3), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],30322223252628142426282916272930173132192122082729313219303220222325113221232526132426271428291631181905242628291627293017303219202208293032183220222310212324112526132815160231212325261324262714272916301719052627291529301732192007303118202108222310251213⟩,
  ⟨17179869183,66,[(3, 1), (43691, 1), (131071, 1)],23033⟩,
  ⟨17179869184,67,[(2, 34)],3331292725232119171513110907050301⟩,
  ⟨19991120505,66,[(3, 1), (5, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],25261627171807312121112313140232222313241415042818180820101131⟩,
  ⟨22906492245,67,[(3, 2), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],3123242628291626283031182931321933212324102729313219303233202223251132212325261324262714282916311819052830323320313321232526133323252728152628291630311833202107242628291627293017303219202208293032183220222310212324112526132815160225272930172830311832332022231030323320222425122325261327281530171804313321232526132426271427291630171905262729152930173219200730311833202108222310251213⟩,
  ⟨29918683749,67,[(3, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],273014331720270224271130141724⟩,
  ⟨30541989660,67,[(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],3224252729301727293032193032332033222324112830323320303233212324261232222426271425272815293017321920062931332132222426271424262729162729301730321933202108252729301727293018313220212309293132193321232411222425122627142916170330322233232527281525272930172830311832332021230926283031182930321932332122241030323320222425122325261327281530171804272931321930323320222425123222242627142527281529301732182006332325272815262729162930183219210727293017313219212209323320222310242512271415012830323320313321232526133323252728152628291630311833202107242628291627293017303219332022082930321832332022231033212324112526132815160225272930172830311832332022231030323320222425122325261327281530171804313321232526132426271427291630171905262729152930173219200730311833202108222310251213⟩,
  ⟨34359738367,68,[(31, 1), (71, 1), (127, 1), (122921, 1)],22231026121433⟩,
  ⟨34359738368,69,[(2, 35)],3331292725232119171513110907050301⟩,
  ⟨68719476735,70,[(3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],342627293132192931333421323422242627133032342233352325262814352426282916272930173132193421220831332334242628291626283031182931321933342123241027293132193032332033352223251132333521232526132426271428291631181905283032332031333421232526133323252728152628291630311833202107342426282916272930173032193320220829303218323320222310333421232411252613281516022527293017283031183233202223103032332033222425123523252613272815301718043133342135232526132426271427291630171905262729152930173219200730311833202108222310251213⟩,
  ⟨68719476736,71,[(2, 36)],353331292725232119171513110907050301⟩,
  ⟨69810262081,70,[(7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],303216192230052427351130141724⟩,
  ⟨73300775185,70,[(5, 1), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],29301931212211322223132414150435242515271717072818180820101131⟩,
  ⟨78536544841,70,[(79, 1), (8191, 1), (121369, 1)],132533⟩,
  ⟨81445305761,70,[(467, 1), (174401083, 1)],17⟩,
  ⟨89756051247,70,[(3, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3033172023300527301433172027022427351130141724⟩,
  ⟨91625968980,70,[(2, 2), (3, 2), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2728303233203032333522333523252627143133352333242627291525272930172830311832332035222309323424352527293017272930321930323320333522232411283032332030323321342324261232342224262714252728152930173219200629313334213234352224262714342426272916272930173032193320210835252729301727293018313220342123092931321933342123241134222425122627142916170333252628303118283032332031333421352324261229313334213233352224252713332325272815262829163031183320210730323435223335232527281535252729301728303118323320352123092628303118293032193233212224103032332034222425122325261327281530171804272931321930323320343522242512323435222426271425272815293017321820063335232527281526272916293018321921072729301731321934212209323320352223102425122714150131333523342426282916262830311829313219333421232410272931321930323320333522232511323335212325261324262714282916311819052830323320313334213523252613333523252728152628291630311833202107342426282916272930173032193320220829303218323320222310333421232411252613281516022527293017283031183233203522231030323320333522242512352325261327281530171804313334213523252613242627142729163017190526272915293017321920073031183320210835222310251213⟩,
  ⟨91625968981,71,[(174763, 1), (524287, 1)],34⟩,
  ⟨137438953471,72,[(223, 1), (616318177, 1)],15⟩,
  ⟨137438953472,73,[(2, 37)],353331292725232119171513110907050301⟩,
  ⟨162890611522,72,[(2, 1), (467, 1), (174401083, 1)],190117⟩,
  ⟨183251937962,72,[(2, 1), (174763, 1), (524287, 1)],350134⟩,
  ⟨209430786243,73,[(3, 1), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],33351922253308273014331720270230321635192230052427351130141724⟩,
  ⟨219902325555,73,[(3, 1), (5, 1), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],323322342425143525261627171807272818302020103121211123131434022930193121221132222313241415350435242515271717072818180820101131⟩,
  ⟨244335917283,73,[(3, 1), (467, 1), (174401083, 1)],200217⟩,
  ⟨274877906942,73,[(2, 1), (223, 1), (616318177, 1)],170115⟩,
  ⟨274877906943,74,[(3, 1), (174763, 1), (524287, 1)],23437⟩,
  ⟨274877906944,75,[(2, 38)],37353331292725232119171513110907050301⟩,
  ⟨279241048324,73,[(2, 2), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],3336202326330928301533172028033134182124310726293613321518260130321635192230052427351130141724⟩,
  ⟨366503875924,74,[(2, 2), (174763, 1), (524287, 1)],335013437⟩,
  ⟨366503875925,75,[(5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3334243626261637272717291920092930193121221132222313241415350435242515271717072818180820101131⟩,
  ⟨488671834566,75,[(2, 1), (3, 1), (467, 1), (174401083, 1)],22041901200217⟩,
  ⟨488671834567,76,[(7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3522252735113032163519223005242735113037141724⟩,
  ⟨549755813886,75,[(2, 1), (3, 1), (174763, 1), (524287, 1)],4350136023437⟩,
  ⟨549755813887,76,[(7, 1), (79, 1), (8191, 1), (121369, 1)],18300537132533⟩,
  ⟨549755813888,77,[(2, 39)],37353331292725232119171513110907050301⟩,
  ⟨628292358729,76,[(3, 2), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],3622252836113033173620233005333519222533082730381433172027023032163519223005242735113037141724⟩,
  ⟨733007751850,76,[(2, 1), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3536263727281829291931212111303121332324133424251526161737063626271729181909302020102211123301333424362626163727271729192009293019312122113222231324141535043524251527171737072818180820101131⟩,
  ⟨837723144972,76,[(2, 2), (3, 1), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],3623262936123133183620233106333620232633092830153317202803343721242734102932163518212904313418372124310726293613321518260133351938222533082730381433172027023032163519223005242735113037141724⟩,
  ⟨977343669134,77,[(2, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3723262936133134183721243107262936133215182601353822252735113032163519223005242735113037141724⟩,
  ⟨1099511627774,77,[(2, 1), (7, 1), (79, 1), (8191, 1), (121369, 1)],203207142735011830380537132533⟩,
  ⟨1099511627775,78,[(3, 1), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3637273929291930302032222312323322342425143525261627171838073827281830202010312121112313143402333424362626163727271729192009293019312122113222231324141535043524251527171737072818180820101131⟩,
  ⟨1099511627776,79,[(2, 40)],3937353331292725232119171513110907050301⟩,
  ⟨1172812402961,78,[(23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],382226283110303134133538171922⟩,
  ⟨1466015503700,78,[(2, 2), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3738272930203031213323231332332335252615362627172818190838282919302021113221221224131435033536263727281839292919312121113031213323241334242515261617370636262717291819093020201022111233013334243626261637272717291920093929301931212211322223132414153504352425152717173707281818380820101131⟩,
  ⟨1466015503701,79,[(3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3825283038143335193822253308273038143317202702353822252735113032163519223005242735113037141724⟩,
  ⟨1954687338268,79,[(2, 2), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3925283138153336203923263309283038153317202803372326293613313418372124310726293613323915182601353822252735113032163519223005242735113037141724⟩,
  ⟨2199023255550,79,[(2, 1), (3, 1), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3839293031213232223424241433342436262716372728182919200939293020322122123323231325141536043536263727281839292919312121113031213323241334242515261617370636262717291819390930202010221112330136372739292919303020322223123233223424251435252616271718380738272818302020103121211123131434023334243626261637272717291920093929301931212211322223132414153504352425152717173707281818380820101131⟩,
  ⟨2199023255551,80,[(13367, 1), (164511353, 1)],27⟩,
  ⟨2199023255552,81,[(2, 41)],3937353331292725232119171513110907050301⟩,
  ⟨2932031007402,80,[(2, 1), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],4026293239163437212427341029323916351821290437392326293613313418372124310726293613323915182601382528303814333519382225330827303814331720270235382225273511303240163519223005242735113037141724⟩,
  ⟨3518437208883,81,[(3, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],25293134133334371638202225023840222628311030313413353817401922⟩,
  ⟨4398046511102,81,[(2, 1), (13367, 1), (164511353, 1)],290127⟩,
  ⟨4398046511103,82,[(3, 2), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2831331736382225283611303317362023300538252830381433351938222533082730381433401720270235382241252735113032401635192230054024273511303714401724⟩,
  ⟨4398046511104,83,[(2, 42)],413937353331292725232119171513110907050301⟩,
  ⟨5864062014804,82,[(2, 2), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2831341836392326293612313318362023310639252831381533362039232633092830381533172028034026293239163437214024273410293239163518212904373923262936133134183721243107262936133239151826013841252830381433351938222533082730381433401720270235382241252735113032401635192230054024273511303714401724⟩,
  ⟨5864062014805,83,[(5, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],26313235143435391840222326043840222628311030313413353817401922⟩,
  ⟨8796093022206,83,[(2, 1), (3, 2), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2932351937402427303713323519382124320740262932391634372140242734102932391635182129043739232629361331341837212431072629361332391518260141283133411736382241252836113033401736202330053841252830381433351938222533082730381433401720270235382241252735113032401635192230054024273511303714401724⟩,
  ⟨8796093022207,84,[(431, 1), (9719, 1), (2099863, 1)],182641⟩,
  ⟨8796093022208,85,[(2, 43)],413937353331292725232119171513110907050301⟩,
  ⟨17592186044414,85,[(2, 1), (431, 1), (9719, 1), (2099863, 1)],19270142182641⟩,
  ⟨17592186044415,86,[(3, 1), (5, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],293435381737384221432526290741432529313413333437163841202225024326313235143435391840222326043840222628311030313413353817401922⟩,
  ⟨17592186044416,87,[(2, 44)],43413937353331292725232119171513110907050301⟩]

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 12000 in
lemma table_checked : table.all (checkRow ps table) = true := by
  decide +kernel

lemma covered : ∀ n : Fin 45, 20 ≤ n.val →
    table.any (fun r => r.m == 2^n.val && decide (2*n.val ≤ r.k+1)) = true := by
  decide +kernel

end PowerTwoCertificate

open PowerTwoCertificate Mathoverflow75792
theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1.H1 := by
  intro n hn hn' k hk hr
  have h : table.any (fun r => r.m == 2^n && decide (2*n ≤ r.k+1)) = true :=
    covered ⟨n, by omega⟩ hn
  obtain ⟨r,hm,h'⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
  have hh : ¬ Reachable r.m r.k := rows_sound primes_sound table_checked (r.m+1) r hm (by omega)
  rw [h'.1] at hh
  exact hh (hr.le (by omega))
