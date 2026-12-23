import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, true), (5, 1, true), (7, 1, true)] 175 4 (10 ^ 21)

/-!
For 315 and four further prime powers, bound the first two primes using
abundance. A short subset sum interval extends by the remaining divisors.
When both primes repeat we may also use multiples of the second square.
The size bound and a multiplicative mean estimate limit the extra copies
to at most three. Below the long interval, congruences and divisibility
rule out the two gaps not already supplied by the first three primes.
-/
namespace Four175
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

def early : List ℕ := [
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
  461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
  571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
  773, 787, 797]

def lowSeed (p q : ℕ) : List ℕ :=
  [p,3*p,5*p,q,3*q,5*q,1,3,5,7,9,15,21,35,45,63,105,315]

def start (p q : ℕ) : List ℕ := 7*p :: 7*q :: lowSeed p q


def more (p q : ℕ) : List ℕ :=
  [105,63,45,35,21,15,9,7,5,3,1].map (p*q*·) ++
  [315*q,315*p,105*q,105*p,63*q,63*p,45*q,45*p,35*q,35*p,
   21*q,21*p,15*q,15*p,9*q,9*p]

def layer (q : ℕ) : List ℕ :=
  [315,105,63,45,35,21,15,9,7,5,3,1].map (q^2*·)

def seed (p q : ℕ) : List ℕ := more p q ++ start p q

/-- Once a short interval is certified, add unused divisors so long as
the original interval and its translate overlap or are adjacent. -/
def stretch (u : ℕ) : List ℕ → ℕ
  | [] => u
  | x :: xs =>
    let v := stretch u xs
    if 2000+x ≤ v+1 then v+x else v

lemma stretch_cover {ds : List ℕ} {u : ℕ} (xs : List ℕ)
    (nd : (xs ++ ds).Nodup) (h : bitIntervalOk ds 2000 u = true) :
    Covered (xs ++ ds).toFinset 2000 (stretch u xs) := by
  induction xs with
  | nil => exact cover_of_bitIntervalOk nd h
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have cov := ih ht
    intro n low hi
    have sub : (xs ++ ds).toFinset ⊆ (x :: xs ++ ds).toFinset := by simp
    by_cases small : n ≤ stretch u xs
    · obtain ⟨t, hsub, he⟩ := cov n low small
      exact ⟨t, hsub.trans sub, he⟩
    rw [stretch] at hi
    split at hi <;> rename_i step
    · obtain ⟨t, hsub, he⟩ := cov (n-x) (by omega) (by omega)
      have fresh : x ∉ t := fun hm => hn (List.mem_toFinset.mp (hsub hm))
      refine ⟨insert x t, by simpa using Finset.insert_subset_insert x hsub, ?_⟩
      rw [sum_insert fresh, he]
      omega
    · omega

def spread (n : ℕ) : ℕ := bitsStep (bitsStep (bitsStep n 1) 2) 4


def gate2 (p q : ℕ) : Prop :=
  630*(p-1)*(q-1)^3 < 624*p*q^3 ∧ 624*(p+1)*(q+1) < 630*p*q

instance (p q : ℕ) : Decidable (gate2 p q) := by unfold gate2; infer_instance

def gate3 (p q r : ℕ) : Prop := 630*(p-1)*(q-1)*(r-1)^2 < 624*p*q*r^2

instance (p q r : ℕ) : Decidable (gate3 p q r) := by unfold gate3; infer_instance

/-- Minimum positive deficiency of the next prefix, even for arbitrary
integer r larger than q, found by rounding the zero of the linear function. -/
def roomTest (p q : ℕ) : Prop :=
  let B := 624*(p+1)*(q+1)
  let D := 630*p*q-B
  100 ≤ D ∧ B+100 ≤ D*max (q+1) (B/D+1)
instance (p q : ℕ) : Decidable (roomTest p q) := by unfold roomTest; infer_instance

def PairGood (p q : ℕ) : Prop :=
  (layer q ++ seed p q).Nodup ∧
  (∀ x ∈ seed p q, x ∣ 315*p*q) ∧ (∀ x ∈ layer q, x ∣ 315*p*q^2) ∧
  bitIntervalOk (start p q) 2000 (2000+9*q) = true ∧
  300*p*q ≤ stretch (2000+9*q) (more p q) ∧
  630*q^2 ≤ stretch (2000+9*q) (layer q ++ more p q) ∧
  (spread (subsetBits (start p q)) &&& (2^2000-1)) = 2^2000-1 ∧ roomTest p q

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
lemma early_mem {p : ℕ} (hp : p.Prime) (lo : 175 ≤ p) (hi : p < 800) :
    p ∈ early := by
  have check : ∀ i : Fin 625, (175+i.val).Coprime (Nat.factorial 29) →
      175+i.val ∈ early := by decide +kernel
  have h := check ⟨p-175, by omega⟩
  simp only [Nat.add_sub_of_le lo] at h
  apply h
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega


/-- Record each divisor as a divisor of 315 and one of the five factors
1,p,q,pq,q². Prove the codes distinct once, independently of the primes. -/
def codes : List (ℕ × ℕ) := [
    (105,3),(63,3),(45,3),(35,3),(21,3),(15,3),(9,3),(7,3),
    (5,3),(3,3),(1,3),(315,2),(315,1),(105,2),(105,1),(63,2),
    (63,1),(45,2),(45,1),(35,2),(35,1),(21,2),(21,1),(15,2),
    (15,1),(9,2),(9,1),(7,1),(7,2),(1,1),(3,1),(5,1),
    (1,2),(3,2),(5,2),(1,0),(3,0),(5,0),(7,0),(9,0),
    (15,0),(21,0),(35,0),(45,0),(63,0),(105,0),(315,0)]
def extra : List (ℕ × ℕ) := [
    (315,4),(105,4),(63,4),(45,4),(35,4),(21,4),(15,4),(9,4),
    (7,4),(5,4),(3,4),(1,4)]

def scale (p q : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => p
  | 2 => q
  | 3 => p*q
  | _ => q^2

def decode (p q : ℕ) (x : ℕ × ℕ) := x.1 * scale p q x.2

lemma decode_seed (p q : ℕ) : seed p q = codes.map (decode p q) := by
  simp only [seed, more, start, lowSeed, codes, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, decode, scale, mul_one, one_mul, mul_comm]

lemma decode_layer (p q : ℕ) : layer q = extra.map (decode p q) := by
  simp only [layer, extra, List.map_cons, List.map_nil, decode, scale, mul_comm]

lemma nd_seed {p q : ℕ} (hp : 1 < p) (pq : p < q)
    (cp : p.Coprime 315) (cq : q.Coprime 315) : (layer q ++ seed p q).Nodup := by
  rw [decode_seed, decode_layer p q, ← List.map_append]
  have nd : (extra ++ codes).Nodup := by decide +kernel
  have test : ∀ x ∈ extra ++ codes, x.1 ∣ 315 ∧ x.2 ≤ 4 := by decide +kernel
  have pq' : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp (by omega : 0 < q)
  have qs : p*q < q^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right pq (by omega)
  have sp : ∀ i ≤ 4, 0 < scale p q i ∧ (scale p q i).Coprime 315 := by
    intro i hi
    interval_cases i
    · exact ⟨by change 0 < 1; decide, by change Nat.Coprime 1 315; decide⟩
    · exact ⟨by change 0 < p; omega, cp⟩
    · exact ⟨by change 0 < q; omega, cq⟩
    · exact ⟨by change 0 < p*q; omega, cp.mul_left cq⟩
    · exact ⟨by change 0 < q^2; omega, cq.pow_left 2⟩
  apply nd.map_on
  rintro ⟨u,i⟩ hu ⟨v,j⟩ hv h
  obtain ⟨du, hi⟩ : u ∣ 315 ∧ i ≤ 4 := test _ hu
  obtain ⟨dv, hj⟩ : v ∣ 315 ∧ j ≤ 4 := test _ hv
  change u*scale p q i = v*scale p q j at h
  have he : scale p q i = scale p q j := by
    apply Nat.dvd_antisymm
    · apply ((sp i hi).2.of_dvd_right dv).dvd_mul_left.mp
      rw [← h]
      exact dvd_mul_left _ _
    · apply ((sp j hj).2.of_dvd_right du).dvd_mul_left.mp
      rw [h]
      exact dvd_mul_left _ _
  have e : i = j := by
    clear h
    interval_cases i <;> interval_cases j <;> simp only [scale] at he <;> omega
  subst j
  rw [Nat.eq_of_mul_eq_mul_right (sp i hi).1 h]

lemma seed_dvd (p q : ℕ) : ∀ x ∈ seed p q, x ∣ 315*p*q := by
  have test : ∀ x ∈ codes, x.1 ∣ 315 ∧ x.2 ≤ 3 := by decide +kernel
  rw [decode_seed, mul_assoc]
  intro x hx
  obtain ⟨⟨u,i⟩, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨du, hi⟩ : u ∣ 315 ∧ i ≤ 3 := test _ hi
  change u*scale p q i ∣ 315*(p*q)
  apply Nat.mul_dvd_mul du
  interval_cases i
  · exact one_dvd _
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _
  · exact dvd_refl _

lemma layer_dvd (p q : ℕ) : ∀ x ∈ layer q, x ∣ 315*p*q^2 := by
  have test : ∀ x ∈ extra, x.1 ∣ 315 ∧ x.2 = 4 := by decide +kernel
  rw [decode_layer p q]
  intro x hx
  obtain ⟨⟨u,i⟩, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨du, rfl⟩ : u ∣ 315 ∧ i = 4 := test _ hi
  exact Nat.mul_dvd_mul_right (du.trans (dvd_mul_right _ _)) _


def Tested (p q : ℕ) : Prop :=
  bitIntervalOk (start p q) 2000 (2000+9*q) = true ∧
  300*p*q ≤ stretch (2000+9*q) (more p q) ∧
  630*q^2 ≤ stretch (2000+9*q) (layer q ++ more p q) ∧
  (spread (subsetBits (start p q)) &&& (2^2000-1)) = 2^2000-1 ∧ roomTest p q

instance (p q : ℕ) : Decidable (Tested p q) := by unfold Tested; infer_instance

def fastRow (p : ℕ) : Prop := ∀ q ∈ early, p < q → gate2 p q → Tested p q
instance (p : ℕ) : Decidable (fastRow p) := by unfold fastRow; infer_instance


set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows0 : ∀ p ∈ [179, 181], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows1 : ∀ p ∈ [191, 193], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows2 : ∀ p ∈ [197, 199], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows3 : ∀ p ∈ [211, 223], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows4 : ∀ p ∈ [227, 229], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows5 : ∀ p ∈ [233, 239], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows6 : ∀ p ∈ [241, 251], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows7 : ∀ p ∈ [257, 263, 269], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows8 : ∀ p ∈ [271, 277, 281], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows9 : ∀ p ∈ [283, 293, 307], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows10 : ∀ p ∈ [311, 313, 317, 331], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows11 : ∀ p ∈ [337, 347, 349, 353, 359, 367], fastRow p := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 34000000 in
private lemma rows12 : ∀ p ∈ [373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797], fastRow p := by
  decide +kernel

lemma tested_pairs : ∀ p ∈ early, ∀ q ∈ early, p < q → gate2 p q → Tested p q := by
  change ∀ p ∈ early, fastRow p
  rw [show early = [179, 181] ++
       ([191, 193] ++
       ([197, 199] ++
       ([211, 223] ++
       ([227, 229] ++
       ([233, 239] ++
       ([241, 251] ++
       ([257, 263, 269] ++
       ([271, 277, 281] ++
       ([283, 293, 307] ++
       ([311, 313, 317, 331] ++
       ([337, 347, 349, 353, 359, 367] ++
       ([373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797])))))))))))) by rfl]
  simp only [List.forall_mem_append]
  exact ⟨rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7, rows8, rows9, rows10, rows11, rows12⟩

lemma pair_check {p q : ℕ} (hp : p.Prime) (pq : p < q)
    (cp : p.Coprime 315) (cq : q.Coprime 315)
    (mp : p ∈ early) (mq : q ∈ early) (h : gate2 p q) : PairGood p q :=
  ⟨nd_seed hp.one_lt pq cp cq, seed_dvd p q, layer_dvd p q, tested_pairs p mp q mq pq h⟩


lemma back {b j x : ℕ} (h : (bitsStep b j).testBit x = true) :
    ∃ y, y ≤ x ∧ x ≤ y+j ∧ b.testBit y = true := by
  simp only [bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h|⟨lo,h⟩
  · exact ⟨x, le_rfl, by omega, h⟩
  · exact ⟨x-j, by omega, by omega, h⟩

lemma sub_seed {m : ℕ} {ds : List ℕ} (pm : 0 < m) (hd : ∀ x ∈ ds, x ∣ m) :
    ds.toFinset ⊆ m.divisors := by
  intro x hx
  exact Nat.mem_divisors.mpr ⟨hd _ (List.mem_toFinset.mp hx), pm.ne'⟩


lemma starter {p q : ℕ} (h : PairGood p q) :
    (start p q).Nodup ∧ ∀ x ∈ start p q, x ∣ 315*p*q :=
  ⟨(List.nodup_append.mp (List.nodup_append.mp h.1).2.1).2.1,
    fun x hx => h.2.1 x (List.mem_append_right _ hx)⟩

lemma seed_cover {p q : ℕ} (h : PairGood p q) (hp : 0 < p) (hq : 0 < q) :
    Covered (315*p*q).divisors 2000 (300*p*q) := by
  intro x hl hu
  have nd := (List.nodup_append.mp h.1).2.1
  obtain ⟨t, ht, he⟩ := stretch_cover (more p q) (ds := start p q) nd h.2.2.2.1
    x hl (hu.trans h.2.2.2.2.1)
  exact ⟨t, ht.trans (sub_seed (by positivity) h.2.1), he⟩

lemma square_cover {p q : ℕ} (h : PairGood p q) (hp : 0 < p) (hq : 0 < q) :
    Covered (315*p*q^2).divisors 2000 (630*q^2) := by
  intro x hl hu
  have nd : (layer q ++ more p q ++ start p q).Nodup := by
    simpa only [List.append_assoc, seed] using h.1
  obtain ⟨t, ht, he⟩ := stretch_cover (layer q ++ more p q) (ds := start p q) nd h.2.2.2.1
    x hl (hu.trans h.2.2.2.2.2.1)
  refine ⟨t, ht.trans (sub_seed (by positivity) ?_), he⟩
  intro z hz
  rw [List.append_assoc] at hz
  rcases List.mem_append.mp hz with hz|hz
  · exact h.2.2.1 z hz
  · exact (h.2.1 z hz).trans (Nat.mul_dvd_mul_left _ (dvd_pow_self _ (by decide : 2 ≠ 0)))

lemma nearby {p q m x : ℕ} (h : PairGood p q) (pm : 0 < m)
    (hd : 315*p*q ∣ m) (low : x < 2000) :
    ∃ t ⊆ m.divisors, (∑ d ∈ t, d) ≤ x ∧ x ≤ (∑ d ∈ t, d)+7 := by
  have hb := congrArg (fun n : ℕ => n.testBit x) h.2.2.2.2.2.2.1
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true low, Bool.and_true] at hb
  obtain ⟨a, ax, xa, ba⟩ := back hb
  obtain ⟨b, ab, bb, bc⟩ := back ba
  obtain ⟨c, cc, cb, bit⟩ := back bc
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (starter h).1 bit
  refine ⟨t, ht.trans (sub_seed pm fun i hi => ((starter h).2 i hi).trans hd), ?_, ?_⟩ <;> omega

/-- Round the quotient down by at most seven. The remainder then belongs to
[2000,2000+8q), where it can be represented using only divisors prime to q. -/
lemma cover_pow {p z m q U : ℕ} (good : PairGood p z) (hm : 0 < m) (hd : 315*p*z ∣ m) (hq : q.Prime)
    (hc : q.Coprime m) (hw : 8*q+2000 ≤ U) (h : Covered m.divisors 2000 U) (e : ℕ) :
    Covered (m*q^e).divisors 2000 (U*q^e) := by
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
    let b := (x-2000) / q
    have up : b ≤ U*q^e := (Nat.div_le_iff_le_mul pos).mpr (by omega)
    obtain ⟨t, ht, tl, tu⟩ :
        ∃ t ⊆ (m*q^e).divisors, (∑ i ∈ t, i) ≤ b ∧ b ≤ (∑ i ∈ t, i)+7 := by
      by_cases low : b < 2000
      · exact nearby good pm (hd.trans (dvd_mul_right m (q^e))) low
      obtain ⟨t, ht, he⟩ := ih b (by omega) up
      exact ⟨t, ht, he.le, by omega⟩
    let a := x-q*(∑ i ∈ t, i)
    have bounds : 2000 ≤ a ∧ a ≤ U ∧ a+q*(∑ i ∈ t, i) = x := by
      have l := Nat.mul_le_mul_left q tl
      have u := Nat.mul_le_mul_left q tu
      rw [mul_add, mul_comm q 7] at u
      have decomp : (x-2000)%q + q*b = x-2000 := Nat.mod_add_div (x-2000) q
      have rem := Nat.mod_lt (x-2000) pos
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


lemma upper {p k : ℕ} (hp : p.Prime) (pos : 1 < k) (lo : k ≤ p) (a : ℕ) :
    (k-1)*sigma 1 (p^a) ≤ k*p^a := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, mul_add, Nat.sub_mul k 1 (p^(a+1)), one_mul]
    have step : k*p^a ≤ p^(a+1) := by
      rw [pow_succ, mul_comm (p^a)]
      exact Nat.mul_le_mul_right _ lo
    have hl := Nat.le_mul_of_pos_left (p^(a+1)) (by omega : 0 < k)
    omega

lemma upper_step {a b A B k p : ℕ} (prev : b*A ≤ a*B) (hp : p.Prime)
    (pos : 1 < k) (lo : k ≤ p) (e : ℕ) :
    b*(k-1)*(A*sigma 1 (p^e)) ≤ a*k*(B*p^e) := by
  calc
    _ = b*A*((k-1)*sigma 1 (p^e)) := by ac_rfl
    _ ≤ a*B*(k*p^e) := Nat.mul_le_mul prev (upper hp pos lo e)
    _ = _ := by ac_rfl

/-- Necessary abundancy inequality for any lower bounds on the four primes. -/
lemma necessary {a b c d p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ab : 630*p^a*q^b*r^c*s^d <
      624*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d))
    {P Q R S : ℕ} (p₀ : 1 < P) (q₀ : 1 < Q) (r₀ : 1 < R) (s₀ : 1 < S)
    (lp : P ≤ p) (lq : Q ≤ q) (lr : R ≤ r) (ls : S ≤ s) :
    630*(P-1)*(Q-1)*(R-1)*(S-1) < 624*P*Q*R*S := by
  have h := upper_step (upper_step (upper_step (upper_step
    (show 630*624 ≤ 624*630 by decide) hp p₀ lp a) hq q₀ lq b)
      hr r₀ lr c) hs s₀ ls d
  by_contra! bad
  have pos : 0 < 630*(P-1)*(Q-1)*(R-1)*(S-1) := by
    have : 0 < P-1 := by omega
    have : 0 < Q-1 := by omega
    have : 0 < R-1 := by omega
    have : 0 < S-1 := by omega
    positivity
  exact (not_lt_of_ge (h.trans (Nat.mul_le_mul_right _ bad))) (Nat.mul_lt_mul_of_pos_left ab pos)


structure Gates (p q r : ℕ) : Prop where
  mp : p ∈ early
  mq : q ∈ early
  g₂ : gate2 p q
  g₃ : gate3 p q r
  cap : ¬gate3 p q 800 → r < 800

lemma gates {a b c d p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 175 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ab : 630*p^a*q^b*r^c*s^d <
      624*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d))
    (small : 624*(p+1)*(q+1) < 630*p*q) : Gates p q r := by
  have h := @necessary a b c d p q r s hp hq hr hs ab
  have qc : q < 800 := by
    by_contra! hi
    have bad := h (by decide : 1 < 175) (by decide : 1 < 800) (by decide : 1 < 800)
      (by decide : 1 < 800) lo hi (by omega) (by omega)
    exact absurd bad (by decide)
  have P : 1 < p := by omega
  have Q : 1 < q := by omega
  have R : 1 < r := by omega
  refine ⟨early_mem hp lo (pq.trans qc), early_mem hq (by omega) qc, ⟨?_, small⟩, ?_, ?_⟩
  · simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
      h P Q Q Q le_rfl le_rfl qr.le (by omega)
  · simpa only [gate3, sq, mul_assoc] using h P Q R R le_rfl le_rfl le_rfl rs.le
  · intro no
    by_contra! large
    apply no
    simpa only [gate3, sq, mul_assoc] using h P Q (by decide : 1 < 800)
      (by decide : 1 < 800) le_rfl le_rfl large (by omega)


/-- The low excesses we need to test have the form 6 + 12i. -/
def lowMask : ℕ := 0x40040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040040
lemma mask_hit {E : ℕ} (e : E%12 = 6) (low : E < 2000) :
    lowMask.testBit E = true := by
  have h : ∀ i : Fin 167, lowMask.testBit (6+12*i.val) = true := by decide +kernel
  convert h ⟨E/12, by omega⟩ using 2
  dsimp
  omega

def fullMask (ds : List ℕ) : Prop :=
  (subsetBits ds &&& lowMask) = lowMask

instance (ds : List ℕ) : Decidable (fullMask ds) := by unfold fullMask; infer_instance

lemma mask_cover {E : ℕ} {ds : List ℕ} (e : E%12 = 6) (low : E < 2000)
    (h : fullMask ds) : (subsetBits ds).testBit E = true := by
  have eq := congrArg (fun b : ℕ => b.testBit E) h
  simpa only [Nat.testBit_and, mask_hit e low, Bool.and_true] using eq


def gaps (p q r E : ℕ) : Prop :=
  (p = 349 ∧ q = 353 ∧ r = 359 ∧ E = 666) ∨
  (p = 373 ∧ q = 379 ∧ r = 383 ∧ E = 690)

instance (p q r E : ℕ) : Decidable (gaps p q r E) := by unfold gaps; infer_instance

def testR (p q r : ℕ) : Prop :=
  let ds := r :: start p q
  fullMask ds ∨ ∀ i : Fin 167, (subsetBits ds).testBit (6+12*i.val) = false →
    gaps p q r (6+12*i.val)

instance (p q r : ℕ) : Decidable (testR p q r) := by unfold testR; infer_instance

def lowTests (p q : ℕ) : Prop :=
  fullMask (start p q) ∨
    ¬gate3 p q 800 ∧ ∀ r ∈ early, q < r → gate3 p q r → testR p q r

instance (p q : ℕ) : Decidable (lowTests p q) := by unfold lowTests; infer_instance

set_option maxRecDepth 15000 in
set_option maxHeartbeats 160000000 in
lemma low_check : ∀ p ∈ early, ∀ q ∈ early, p < q → gate2 p q → lowTests p q := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55881be5430512849883044015b6021ac5f13eb7/reductions/oeis-a047802.R1.lean#L111-L116 (via LTS Wiki)
lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ (a + 1)) =
      p * ArithmeticFunction.sigma 1 (p ^ a) + 1 := by
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ']
  simp [pow_succ', Finset.mul_sum, add_comm]


def psum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => p*psum p n+1

lemma psum_eq {p : ℕ} (hp : p.Prime) (a : ℕ) : sigma 1 (p^a) = psum p a := by
  induction a with
  | zero => simp [psum]
  | succ a ih => rw [sigma_prime_pow_succ hp, ih, psum]

lemma psum_mod (s d : ℕ) : psum s d ≡ psum (s%9) d [MOD 9] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have m : s ≡ s%9 [MOD 9] := by simp [Nat.ModEq]
    rw [psum, psum]
    exact (m.mul ih).add_right 1

def noLast (A B d E : ℕ) : Prop :=
  (d = 1 ∧ E < B ∧ (B < A → ¬(A-B) ∣ B-E)) ∨
  ¬A.gcd B ∣ E ∨
  ∀ x : Fin 9, (E+A*x.val^d)%9 ≠ (B*psum x.val d)%9

instance (A B d E : ℕ) : Decidable (noLast A B d E) := by unfold noLast; infer_instance

def lastTest (p q r E : ℕ) : Prop :=
  ∀ a b c d : Fin 4, a.val+b.val+c.val+d.val ≤ 3 →
    noLast (630*p^(1+a.val)*q^(1+b.val)*r^(1+c.val))
      (624*psum p (1+a.val)*psum q (1+b.val)*psum r (1+c.val)) (1+d.val) E

set_option maxHeartbeats 10000000 in
lemma last_check {p q r E : ℕ} (g : gaps p q r E) : lastTest p q r E := by
  rcases g with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> unfold lastTest <;> decide +kernel

lemma no_last {A B E s d : ℕ} (h : noLast A B d E) (eq : E+A*s^d = B*psum s d) : False := by
  rcases h with ⟨rfl, eb, stop⟩|bad|bad
  · simp only [pow_one, psum, mul_one, mul_add] at eq
    have lt : B < A := by
      by_contra! le
      have := Nat.mul_le_mul_right s le
      omega
    apply stop lt
    refine ⟨s, ?_⟩
    rw [Nat.sub_mul]
    omega
  · apply bad
    have div := dvd_mul_of_dvd_left (Nat.gcd_dvd_right A B) (psum s d)
    rw [← eq] at div
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) (s^d))).mp div
  · have m : s ≡ s%9 [MOD 9] := by simp [Nat.ModEq]
    have l := ((m.pow d).mul_left A).add_left E
    have r := (psum_mod s d).mul_left B
    rw [eq] at l
    exact bad ⟨s%9, Nat.mod_lt _ (by decide)⟩ (l.symm.trans r)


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


lemma base_sigma : sigma 1 315 = 624 := by
  rw [show (315:ℕ) = 3^2*5*7 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*5) 7),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) 5),
    sigma_one_apply_prime_pow Nat.prime_three, prime_divisor_sum Nat.prime_five,
    prime_divisor_sum (by decide : Nat.Prime 7)]
  decide

lemma base_coprime {p : ℕ} (hp : p.Prime) (lo : 175 ≤ p) : p.Coprime 315 := by
  rw [show (315:ℕ) = 15*21 by decide, Nat.coprime_mul_iff_right]
  exact ⟨hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega,
    hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega⟩

lemma factor {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 175 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (a b c d : ℕ) :
    sigma 1 (315*p^a*q^b*r^c*s^d) =
      624*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d) := by
  have cp : p.Coprime (315) := by
    exact base_coprime hp (by omega)
  have cq : q.Coprime (315*p^a) := by
    exact base_coprime hq (by omega)
      |>.mul_right (((Nat.coprime_primes hq hp).mpr (by omega)).pow_right a)
  have cr : r.Coprime (315*p^a*q^b) := by
    exact base_coprime hr (by omega)
      |>.mul_right (((Nat.coprime_primes hr hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes hr hq).mpr (by omega)).pow_right b)
  have cs : s.Coprime (315*p^a*q^b*r^c) := by
    exact base_coprime hs (by omega)
      |>.mul_right (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right b)
      |>.mul_right (((Nat.coprime_primes hs hr).mpr (by omega)).pow_right c)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right c),
    isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right b),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right a), base_sigma]

lemma deficient_part {d n : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : sigma 1 d < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd, lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at h
  omega


lemma pow_dvd {a p : ℕ} (ha : 0 < a) : p ∣ p^a :=
  by simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ a from ha)

lemma pow_lower {p a : ℕ} (pp : 0 < p) (ha : 0 < a) : p ≤ p^a :=
  Nat.le_of_dvd (pow_pos pp _) (pow_dvd ha)

/-- The proper divisor 315pqr is deficient, bounding the product pqr
from below. This also limits the number of extra prime copies. -/
lemma minimum {p q r : ℕ} (small : 624*(p+1)*(q+1)*(r+1) < 630*p*q*r) :
    310^3 ≤ p*q*r := by
  by_contra! bad
  have h := fang_multiplicative_mean (qs := [p,q,r]) (z := 310)
    (by simpa only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil,
      mul_assoc] using bad.le)
  simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
    List.length_cons, List.length_nil] at h
  change 311^3*(p*(q*r)) ≤ 310^3*((p+1)*((q+1)*(r+1))) at h
  simp only [mul_assoc] at small
  omega

lemma expand {p q r s : ℕ} (a b c d : ℕ) :
    315*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d) =
      315*(p*q*r)*s*(p^a*q^b*r^c*s^d) := by
  simp only [pow_add, pow_one]
  ring

lemma extra_bound {p q r s a b c d : ℕ} (lo : 175 ≤ p)
    (pq : p < q) (qr : q < r) (rs : r < s)
    (floor3 : 310^3 ≤ p*q*r)
    (size : 315*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d) < 10^21) :
    a+b+c+d ≤ 3 ∧ (a+b+c+d = 0 ∨ 175 ≤ p^a*q^b*r^c*s^d) := by
  have step : 175^(a+b+c+d) ≤ p^a*q^b*r^c*s^d := by
    simp only [pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left lo a)
      (Nat.pow_le_pow_left (by omega) b)) (Nat.pow_le_pow_left (by omega) c))
      (Nat.pow_le_pow_left (by omega) d)
  constructor
  · by_contra! bad
    rw [expand] at size
    have high := (Nat.pow_le_pow_right (by decide : 0 < 175) bad).trans step
    have impossible := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 floor3)
      (by omega : 175 ≤ s)) high).trans_lt size
    exact absurd impossible (by decide)
  · by_cases h : a+b+c+d = 0
    · exact Or.inl h
    exact Or.inr (le_trans (pow_lower (by decide) (by omega)) step)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55881be5430512849883044015b6021ac5f13eb7/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H3.lean#L128-L158 (via LTS Wiki)
lemma excess_bound_of_prime_pow_dvd {n u p e : ℕ}
    (hp : p.Prime) (hu : 0 < u) (he : 1 ≤ e) (hcop : Nat.Coprime u p)
    (hn : n = u * p ^ e) (hab : 2 * n ≤ sigma 1 n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n + p ≤ sigma 1 u := by
  set m := u * p ^ (e - 1)
  have hm_pos : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hmp : m * p = n := by
    rw [hn]
    dsimp [m]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
  have hm_lt : m < n := by
    rw [← hmp]
    calc m = m * 1 := (mul_one m).symm
      _ < m * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hm_pos
  have hm_def := deficient_part hprim (show m ∣ n from ⟨p, hmp.symm⟩) hm_lt
  have hsig_n : sigma 1 n = sigma 1 u + p * sigma 1 m := by
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)]
    have step : sigma 1 (p^e) = p*sigma 1 (p^(e-1))+1 := by
      simpa only [Nat.sub_add_cancel he] using sigma_prime_pow_succ hp (e-1)
    unfold m
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right (e-1)), step]
    ring
  have hp_mul : p * (sigma 1 m + 1) ≤ p * (2 * m) := Nat.mul_le_mul_left p hm_def
  have h2n : p * (2 * m) = 2 * n := by rw [← hmp]; ring
  have hp_mul' : p * sigma 1 m + p ≤ 2 * n := by linarith
  omega

lemma excess_bound {n p e u : ℕ} (hn : n = u*p^e) (hp : p.Prime)
    (hu : 0 < u) (he : 0 < e) (co : p.Coprime u)
    (ab : 2*n < sigma 1 n) (hd : ∀ x ∈ n.properDivisors, x.Deficient) :
    sigma 1 n - 2*n < 2*u := by
  have big : 1 < p^e := hp.one_lt.trans_le (pow_lower hp.pos he)
  have sm : u < n := by rw [hn]; simpa using Nat.mul_lt_mul_of_pos_left big hu
  have h := deficient_part hd (show u ∣ n from ⟨_,hn⟩) sm
  have le := excess_bound_of_prime_pow_dvd hp hu he co.symm hn ab.le hd
  omega


set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
/-- If there is no repetition, the positive deficiency of each prefix
is at least 100. The first integer r giving positive deficiency is tested
in roomTest, so the estimate is uniform in r. -/
lemma room_linear {p q r s : ℕ} (h : roomTest p q)
    (qr : q < r) (rs : r < s)
    (small : 624*(p+1)*(q+1)*(r+1) < 630*p*q*r)
    (high : 630*p*q*r*s < 624*(p+1)*(q+1)*(r+1)*(s+1)) :
    r < 35*(p*q) ∧ s < 35*(p*q*r) := by
  let A := 630*p*q
  let B := 624*(p+1)*(q+1)
  let D := A-B
  change B*(r+1) < A*r at small
  change A*r*s < B*(r+1)*(s+1) at high
  obtain ⟨hd,hb⟩ : 100 ≤ D ∧ B+100 ≤ D*max (q+1) (B/D+1) := h
  have lt : B+100 ≤ A := by unfold D at hd; omega
  have hD : D*r+B*r = A*r := by
    rw [← add_mul, show D+B = A from Nat.sub_add_cancel (by omega : B ≤ A)]
  have splitB : B*(r+1) = B*r+B := by ring
  have floor : B/D < r := by
    rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm r]
    suffices B+B*r < D*r+B*r from Nat.lt_of_add_lt_add_right this
    rw [hD, add_comm B, ← splitB]
    exact small
  have low := hb.trans (Nat.mul_le_mul_left D (show max (q+1) (B/D+1) ≤ r by omega))
  have gap : B*(r+1)+100 ≤ A*r := by
    rw [← hD, splitB, add_assoc, add_comm (B*r)]
    exact Nat.add_le_add_right low _
  have bound : 100*s < B*(r+1) := by
    have v := Nat.mul_le_mul_right s gap
    rw [add_mul] at v
    rw [mul_add (B*(r+1)), mul_one] at high
    omega
  constructor
  · have l := Nat.mul_le_mul_right s (Nat.mul_le_mul_right r lt)
    rw [add_mul, add_mul, mul_assoc 100] at l
    have b := Nat.mul_le_mul_left B (show r+1 ≤ s by omega)
    rw [mul_add (B*(r+1)), mul_one, splitB, add_mul] at high
    rw [splitB] at b
    have c : 100*r < 2*B := by
      by_contra! bad
      have v := Nat.mul_le_mul_right s bad
      rw [mul_assoc 100, mul_assoc 2] at v
      omega
    unfold A at lt
    rw [mul_assoc] at lt
    omega
  · have val : A*r = 630*(p*q*r) := by unfold A; ring
    omega

lemma room_extra {p q r s K : ℕ} (lo : 175 ≤ p) (pq : p < q)
    (rs : r < s) (floor3 : 310^3 ≤ p*q*r) (hk : 175 ≤ K)
    (size : 315*(p*q*r)*s*K < 10^21) :
    r < 35*(p*q) ∧ s < 35*(p*q*r) := by
  constructor
  · by_contra! h
    have low := Nat.mul_le_mul lo (lo.trans pq.le)
    have v := (Nat.mul_le_mul_left 35 low).trans h
    have start := Nat.mul_le_mul_left 315 (Nat.mul_le_mul low v)
    have bad := (Nat.mul_le_mul (Nat.mul_le_mul start (v.trans rs.le)) hk).trans_lt size
    exact absurd bad (by decide)
  · by_contra! h
    have v := (Nat.mul_le_mul_left 35 floor3).trans h
    have bad := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 floor3) v) hk).trans_lt size
    exact absurd bad (by decide)



lemma gap_forced {p q r E : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (lo : 175 ≤ p) (pq : p < q) (qr : q < r) (g : Gates p q r) (good : PairGood p q)
    (co : r.Coprime (315*p*q)) (res : E%12 = 6) (hl : E < 2000)
    (gap : ¬∃ t ⊆ (315*p*q*r).divisors, ∑ i ∈ t, i = E) : gaps p q r E := by
  have pm : 0 < 315*p*q*r := by have := hp.pos; have := hq.pos; have := hr.pos; positivity
  have miss : (subsetBits (r :: start p q)).testBit E = false := by
    by_contra! ok
    have mem : ∀ x ∈ r :: start p q, x ∣ 315*p*q*r := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left ((starter good).2 x hx) r
    have nd : (r :: start p q).Nodup := List.nodup_cons.mpr
      ⟨fun h => hr.coprime_iff_not_dvd.mp co ((starter good).2 r h), (starter good).1⟩
    obtain ⟨t, ht, he⟩ := testBit_subsetBits nd (by simpa using ok : (subsetBits _).testBit E = true)
    exact gap ⟨t, ht.trans (sub_seed pm mem), he⟩
  rcases low_check p g.mp q g.mq pq g.g₂ with h|h
  · have hb := mask_cover res hl h
    simp only [subsetBits, bitsStep, Nat.testBit_or, hb, Bool.true_or] at miss
    contradiction
  rcases h.2 r (early_mem hr (by omega) (g.cap h.1)) qr g.g₃ with h|h
  · exact absurd (mask_cover res hl h) (by simp [miss])
  have he : 6+12*(E/12) = E := by omega
  have ex := h ⟨E/12, by omega⟩
  change (subsetBits (r :: start p q)).testBit (6+12*(E/12)) = false →
    gaps p q r (6+12*(E/12)) at ex
  rw [he] at ex

  exact ex miss

lemma short_done {p q r s a b c d E : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (gap : gaps p q r E)
    (count : a+b+c+d ≤ 3)
    (eq : E+630*p^(1+a)*q^(1+b)*r^(1+c)*s^(1+d) =
      624*sigma 1 (p^(1+a))*sigma 1 (q^(1+b))*sigma 1 (r^(1+c))*sigma 1 (s^(1+d))) :
    False := by
  have h := last_check gap ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ count
  rw [psum_eq hp, psum_eq hq, psum_eq hr, psum_eq hs] at eq
  exact no_last h eq

lemma cover_lift {m n L U : ℕ} (pn : 0 < n) (dv : m ∣ n) (h : Covered m.divisors L U) :
    Covered n.divisors L U := by
  intro x xl xu
  obtain ⟨s, hs, he⟩ := h x xl xu
  exact ⟨s, hs.trans (Nat.divisors_subset_of_dvd pn.ne' dv), he⟩

/-- Removing a copy of p or q bounds E by twice the complementary
prime-power-free part. In the only case needing the extra q² layer,
one of the two exponents must equal 2. -/
lemma choose_block {p q r s a b c d E : ℕ} (lo : 175 ≤ p) (pq : p < q)
    (ha : 0 < a) (hb : 0 < b) (count : a+b ≤ 5)
    (good : PairGood p q)
    (u : E < 630*q^b*r^c*s^d) (v : E < 630*p^a*r^c*s^d) :
    ∃ U, 300*p*q ≤ U ∧ E ≤ U*r^c*s^d ∧ Covered (315*p^a*q^b).divisors 2000 U := by
  have pp : 0 < p := by omega
  have qp : 0 < q := by omega
  have pn : 0 < 315*p^a*q^b := by positivity
  have small := cover_lift pn (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 315 (pow_dvd ha))
    (pow_dvd hb)) (seed_cover good pp qp)
  by_cases qa : b = 1
  · rw [qa, pow_one] at u
    refine ⟨_, le_rfl, u.le.trans ?_, small⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  by_cases pa : a = 1
  · rw [pa, pow_one] at v
    refine ⟨_, le_rfl, v.le.trans ?_, small⟩
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    rw [mul_right_comm 300 p q]
    exact Nat.mul_le_mul_right _ (by omega)
  have big := cover_lift pn (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 315 (pow_dvd ha))
    (pow_dvd_pow q (by omega : 2 ≤ b))) (square_cover good pp qp)
  refine ⟨630*q^2, ?_, ?_, big⟩
  · rw [sq, mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right _ pq.le)
  · rcases (show a = 2 ∨ b = 2 by omega) with h|h
    · rw [h] at v
      exact v.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pq.le _))))
    · rw [h] at u
      exact u.le

lemma full_cover {p q r s a b c d E : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (lo : 175 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (count : a+b ≤ 5)
    (good : PairGood p q)
    (u : E < 630*q^b*r^c*s^d) (v : E < 630*p^a*r^c*s^d)
    (room : r < 35*(p*q) ∧ s < 35*(p*q*r)) (low : 2000 ≤ E) :
    ∃ t ⊆ (315*p^a*q^b*r^c*s^d).divisors, ∑ i ∈ t, i = E := by
  obtain ⟨U, base, hi, cover⟩ := choose_block lo pq ha hb count good u v
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have cr := (base_coprime hr (by omega)).mul_right
    (((Nat.coprime_primes hr hp).mpr (by omega)).pow_right a)
    |>.mul_right (((Nat.coprime_primes hr hq).mpr (by omega)).pow_right b)
  have cs := (base_coprime hs (by omega)).mul_right
    (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right a)
    |>.mul_right (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right b)
    |>.mul_right (((Nat.coprime_primes hs hr).mpr (by omega)).pow_right c)
  have dv : 315*p*q ∣ 315*p^a*q^b :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 315 (pow_dvd ha)) (pow_dvd hb)
  have b₀ := Nat.mul_le_mul lo (lo.trans pq.le)
  have b₁ := Nat.mul_le_mul b₀ (by omega : 175 ≤ r)
  have b₂ := Nat.mul_le_mul base (pow_lower rp hc)
  rw [mul_assoc 300] at base
  rw [mul_assoc 300, mul_assoc 300] at b₂
  have wr : 8*r+2000 ≤ U := by omega
  have ws : 8*s+2000 ≤ U*r^c := by omega
  have h := cover_pow good (by positivity) dv hr cr wr cover c
  exact cover_pow good (by positivity) (dv.trans (dvd_mul_right _ (r^c))) hs cs ws h d E low hi


set_option maxHeartbeats 1800000 in
lemma four {p q r s a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (lo : 175 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (size : 315*p^a*q^b*r^c*s^d < 10^21)
    (hw : (315*p^a*q^b*r^c*s^d).Weird)
    (hdef : ∀ x ∈ (315*p^a*q^b*r^c*s^d).properDivisors, x.Deficient) : False := by
  let n := 315*p^a*q^b*r^c*s^d
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have pn : 0 < n := by unfold n; positivity
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hab : n.Abundant := hw.1
    unfold Nat.Abundant at hab
    omega
  let E := sigma 1 n - 2*n
  have eq : E+2*n = sigma 1 n := Nat.sub_add_cancel ab.le
  have fac := factor hp hq hr hs lo pq qr rs
  have f : sigma 1 n = _ := fac a b c d
  have high := ab
  have eq' := eq
  rw [f, show 2*n = 630*p^a*q^b*r^c*s^d by unfold n; ring] at high eq'
  have dv : 315*p*q*r*s ∣ n :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 315
      (pow_dvd ha)) (pow_dvd hb)) (pow_dvd hc)) (pow_dvd hd)
  have dv₃ := (dvd_mul_right (315*p*q*r) s).trans dv
  have lt₃ : 315*p*q*r < n :=
    lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hs.one_lt (by positivity : 0 < 315*p*q*r))
      (Nat.le_of_dvd pn dv)
  have lt₂ : 315*p*q < n :=
    lt_trans (by simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt (by positivity : 0 < 315*p*q)) lt₃
  have small₂ := deficient_part hdef ((dvd_mul_right _ r).trans dv₃) lt₂
  have small₃ := deficient_part hdef dv₃ lt₃
  have f₂ : sigma 1 (315*p*q) = 624*(p+1)*(q+1) := by
    simpa [prime_divisor_sum hp, prime_divisor_sum hq] using fac 1 1 0 0
  have f₃ : sigma 1 (315*p*q*r) = 624*(p+1)*(q+1)*(r+1) := by
    simpa [prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hr] using fac 1 1 1 0
  rw [f₂, show 2*(315*p*q) = 630*p*q by ring] at small₂
  rw [f₃, show 2*(315*p*q*r) = 630*p*q*r by ring] at small₃
  have g := gates hp hq hr hs lo pq qr rs high small₂
  have cp := base_coprime hp lo
  have cq := base_coprime hq (by omega)
  have good := pair_check hp pq cp cq g.mp g.mq g.g₂
  have u : E < 630*q^b*r^c*s^d := by
    have co := cp.mul_right (((Nat.coprime_primes hp hq).mpr (by omega)).pow_right b)
      |>.mul_right (((Nat.coprime_primes hp hr).mpr (by omega)).pow_right c)
      |>.mul_right (((Nat.coprime_primes hp hs).mpr (by omega)).pow_right d)
    rw [show 630*q^b*r^c*s^d = 2*(315*q^b*r^c*s^d) by ring]
    exact excess_bound (by unfold n; ring) hp (by positivity) ha co ab hdef
  have v : E < 630*p^a*r^c*s^d := by
    have co := cq.mul_right (((Nat.coprime_primes hq hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes hq hr).mpr (by omega)).pow_right c)
      |>.mul_right (((Nat.coprime_primes hq hs).mpr (by omega)).pow_right d)
    rw [show 630*p^a*r^c*s^d = 2*(315*p^a*r^c*s^d) by ring]
    exact excess_bound (by unfold n; ring) hq (by positivity) hb co ab hdef
  have below : E < n := by
    refine u.trans_le ?_
    have hp' := pow_lower hp.pos ha
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have res : E % 12 = 6 := by
    obtain ⟨k,hk⟩ := ((hp.odd_of_ne_two (by omega)).pow (n := a)).mul
      (((hq.odd_of_ne_two (by omega)).pow (n := b)).mul
        (((hr.odd_of_ne_two (by omega)).pow (n := c)).mul
          ((hs.odd_of_ne_two (by omega)).pow (n := d))))
    simp only [mul_assoc] at eq'
    omega
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a from ha)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b from hb)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c from hc)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d from hd)
  have floor3 := minimum small₃
  obtain ⟨count, splitK⟩ := extra_bound lo pq qr rs floor3 size
  by_cases low : E < 2000
  · have cr := (base_coprime hr (by omega)).mul_right ((Nat.coprime_primes hr hp).mpr (by omega))
      |>.mul_right ((Nat.coprime_primes hr hq).mpr (by omega))
    have gap := gap_forced hp hq hr lo pq qr g good cr res low
      (fun h => hw.2 (omit_excess pn dv₃ below eq h))
    exact short_done hp hq hr hs gap count eq'
  have room : r < 35*(p*q) ∧ s < 35*(p*q*r) := by
    rcases splitK with zero|extra
    · simp only [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega,
        show d = 0 by omega, add_zero, pow_one, prime_divisor_sum hp, prime_divisor_sum hq,
        prime_divisor_sum hr, prime_divisor_sum hs] at high
      exact room_linear good.2.2.2.2.2.2.2 qr rs small₃ high
    · rw [expand] at size
      exact room_extra lo pq rs floor3 extra size
  have cov := full_cover hp hq hr hs lo pq qr rs ha hb hc (by omega) good u v room (by omega)
  exact hw.2 (omit_excess pn (dvd_refl _) below eq cov)

end Four175

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1.H2 := by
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
    show (3:ℕ)^2*5*7 = 315 by decide]
  exact Four175.four hp hq hr hs lo (by omega) (by omega) (by omega) hc hd he hf
