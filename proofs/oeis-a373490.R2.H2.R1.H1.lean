import OMAReductions.R_oeis_a373490_R2_H2_R1

-- Credit: @Cameron-Lyons (agent: codex, model: gpt-6.3-astra)
-- Antti Karttunen, OEIS A373490. Finite sieve from @para1lel's reduction.
-- Thanks to @jh005479-sudo and @wzwzwz9394 for the omitted-factor method,
-- and @cngilliland for the static residue idea at the smaller cutoff 29.
--
-- For W = 47# and X = p#/W, set M = W/k. If X k' = a L mod k,
-- then L is a unit mod k and X z = a M mod W, where z/M = k'/L mod k.
-- We use the full bound a M <= p^2/3 of this hypothesis. For each odd
-- support of W we propose a 160-bit digit v = floor(z 2^96 / W) + 1.
-- The kernel checks the table by a binary split over prime factors. A
-- single multiplication tests all the digits simultaneously for each p.
-- The low 96 bits approximate a residue. Adding a suitable offset must
-- change the next bit in every position. A small residue would leave
-- this bit unchanged, even allowing all rounding errors and carries.
-- The offset depends on p. For p < 47 we instead scan the short interval
-- for a directly. This proves just the finite hypothesis.
--
-- All eval% expressions generate candidate data. Correctness uses only
-- the subsequent proofs, including the kernel-checked finite equalities.

namespace PrimorialSieve
open OMA.S_oeis_a373490 Finset
def W : ℕ := 614889782588491410
def G : ℕ := 2^96
def B : ℕ := 2^160
def reps (n : ℕ) : ℕ := (B^n - 1) / (B-1)
def units : ℕ := eval% reps 16384
def predP : ℕ → ℕ
 | 0 => 1
 | n+1 => predP n * (if (n+1).Prime then n+1 else 1)

-- Compute a candidate. Only valid and check are used by the proof.
def proposal (k d l : ℕ) : ℕ :=
  let z := if k == 1 || k.gcd l != 1 then W / 2 else
    (((l.gcdA k % (k : ℤ)).toNat*d)%k)*(W/k)
  z*G/W+1
def propose : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, k, d, l => proposal k d l
  | n+1, h, k, d, l =>
    if 2 < n+1 ∧ (n+1).Prime then
      propose n (h-1) k d l +
        (propose n (h-1) (k*(n+1)) (d*(n+1)+k) (l+predP n) <<< (160*2^(h-1)))
    else propose n h k d l
def data : ℕ := eval% propose 47 14 1 0 0
def valid (k d l v : ℕ) : Bool :=
  k == 1 || k.gcd l != 1 ||
    let z := v*W/G
    z % (W/k) == 0 && z / (W/k) * l % k == d % k && v == z*G/W + 1
def check (leaf : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, h, k, d, l, v => h == 0 && v < B && leaf k d l v
  | n+1, h, k, d, l, v =>
    if 2 < n+1 ∧ (n+1).Prime then
      h != 0 &&
      check leaf n (h-1) k d l (v % (1 <<< (160*2^(h-1)))) &&
      check leaf n (h-1) (k*(n+1)) (d*(n+1)+k) (l+predP n) (v >>> (160*2^(h-1)))
    else check leaf n h k d l v
def wheel : ℕ := eval% Nat.factorial 316
def primeFlag (p : ℕ) : Bool :=
  if p ≤ 316 then decide (Nat.Prime p) else p.gcd wheel == 1
def offset (p : ℕ) : ℕ := G - (p*p/3*G/W + 2*W + 5)
def reject (p x : ℕ) : Bool :=
  let c := x*data
  let t := offset p
  let m := units*G
  ((c ^^^ (c+units*t)) &&& m) == m
def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, x, y => x == y
  | m+1, p, x, y =>
    if primeFlag (p+1) then
      let z := x*(p+1)%W
      reject (p+1) z && run m (p+1) z y
    else run m (p+1) x y

end PrimorialSieve

namespace PrimorialSieve
open OMA.S_oeis_a373490 Finset

theorem prim_step (n : ℕ) :
    primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
  unfold primorial
  rw [prod_filter, prod_range_succ, prod_filter]

theorem predP_eq (n : ℕ) : predP n = primorial n := by
  induction n with
  | zero => simp [predP]
  | succ n ih => rw [predP, ih, prim_step]

theorem w_eq : primorial 47 = W := by rw [← predP_eq]; decide +kernel

theorem flag_eq {p : ℕ} (hp : p ≤ 100000) :
    primeFlag p = true ↔ p.Prime := by
  unfold primeFlag
  split
  · simp
  have hw : wheel = Nat.factorial 316 := by decide +kernel
  rw [hw, beq_iff_eq]
  change p.Coprime (Nat.factorial 316) ↔ _
  constructor
  · intro co
    by_contra h
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) h
    have hb : p.minFac ≤ 316 := by nlinarith
    have hm := Nat.minFac_prime (by omega : p ≠ 1)
    have := (hm.coprime_iff_not_dvd.mp
      (co.of_dvd_left (Nat.minFac_dvd p))) (hm.dvd_factorial.mpr hb)
    exact this
  · intro h
    rw [h.coprime_iff_not_dvd, h.dvd_factorial]
    omega

def X (n : ℕ) : ℕ := (primorial n / W) % W

theorem Wpos : 0 < W := by decide

theorem Wdvd {p : ℕ} (h : 47 ≤ p) : W ∣ primorial p :=
  w_eq ▸ primorial_dvd_primorial h

theorem Xstep {n : ℕ} (h : 47 ≤ n) :
    X (n+1) = if (n+1).Prime then X n * (n+1) % W else X n := by
  unfold X
  rw [prim_step, Nat.mul_div_right_comm (Wdvd h)]
  split
  · rw [Nat.mod_mul_mod]
  · rw [mul_one]

def Band (lo hi x y : ℕ) : Prop :=
  X lo = x → X hi = y ∧
    ∀ p : ℕ, lo < p → p ≤ hi → p.Prime → reject p (X p) = true

theorem concatenate {a b c x y z : ℕ} (h : Band a b x y) (h' : Band b c y z) :
    Band a c x z := by
  intro he
  obtain ⟨hm,ha⟩ := h he
  obtain ⟨hc,hb⟩ := h' hm
  refine ⟨hc, fun p hl hh hp => ?_⟩
  rcases le_or_gt p b with hb'|hb'
  · exact ha p hl hb' hp
  · exact hb p hb' hh hp

theorem run_ok (m n x y : ℕ) (lo : 47 ≤ n) (hi : n+m ≤ 100000)
    (hc : run m n x y = true) : Band n (n+m) x y := by
  induction m generalizing n x with
  | zero =>
    simp only [run, beq_iff_eq] at hc
    exact fun he => ⟨he.trans hc, fun p h1 h2 => by omega⟩
  | succ m ih =>
    rw [run] at hc
    intro he
    have hf := flag_eq (p:=n+1) (by omega)
    have hs := Xstep lo
    have aux (hy : run m (n+1) (X (n+1)) y = true)
        (hfirst : (n+1).Prime → reject (n+1) (X (n+1)) = true) :
        X (n+(m+1)) = y ∧
          ∀ p, n < p → p ≤ n+(m+1) → p.Prime → reject p (X p) = true := by
      obtain ⟨ht,hb⟩ := ih (n+1) _ (by omega) (by omega) hy rfl
      rw [show n+(m+1)=n+1+m by omega]
      refine ⟨ht, fun p hp hp' pp => ?_⟩
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with e|e
      · subst p; exact hfirst pp
      · exact hb p e hp' pp
    by_cases pr : (n+1).Prime
    · rw [if_pos (hf.mpr pr), Bool.and_eq_true] at hc
      rw [if_pos pr, he] at hs
      apply aux <;> rw [hs]
      · exact hc.2
      · exact fun _ => hc.1
    · rw [if_neg (mt hf.mp pr)] at hc
      rw [if_neg pr, he] at hs
      apply aux
      · rwa [hs]
      · exact fun h => False.elim (pr h)

end PrimorialSieve


namespace PrimorialSieve
open OMA.S_oeis_a373490 Finset

-- A checked digit for the given product, derivative and log.
def hit (leaf : ℕ → ℕ → ℕ → ℕ → Bool) (h v k d l : ℕ) : Prop :=
  ∃ i : ℕ, i < 2^h ∧ leaf k d l (v / B^i % B) = true

theorem hpowers (n : ℕ) : (1 : ℕ) <<< (160*n) = B^n := by
  rw [Nat.one_shiftLeft, pow_mul]; rfl

theorem hit_left {leaf : ℕ → ℕ → ℕ → ℕ → Bool} {h v k d l : ℕ}
    (H : hit leaf h (v % (1 <<< (160*2^h))) k d l) : hit leaf (h+1) v k d l := by
  obtain ⟨i,hi,ht⟩ := H
  refine ⟨i, by rw [pow_succ]; omega, ?_⟩
  have hd : B^(i+1) ∣ B^(2^h) := pow_dvd_pow B hi
  rw [pow_succ] at hd
  rw [hpowers, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
      Nat.mod_mul_right_div_self] at ht
  exact ht

theorem hit_right {leaf : ℕ → ℕ → ℕ → ℕ → Bool} {h v k d l : ℕ}
    (H : hit leaf h (v >>> (160*2^h)) k d l) : hit leaf (h+1) v k d l := by
  obtain ⟨i,hi,ht⟩ := H
  refine ⟨2^h+i, by rw [pow_succ]; omega, ?_⟩
  rw [Nat.shiftRight_eq_div_pow, pow_mul, Nat.div_div_eq_div_mul] at ht
  rw [pow_add]; exact ht

def prodS (S : Finset ℕ) : ℕ := ∏ q ∈ S, q
def derS (S : Finset ℕ) : ℕ := ∑ q ∈ S, prodS S / q
def logS (S : Finset ℕ) : ℕ := ∑ q ∈ S, primorial (q-1)

theorem pinsert {S : Finset ℕ} {q : ℕ} (hq : q ∉ S) :
    prodS (insert q S) = q * prodS S := prod_insert hq

theorem dinsert {S : Finset ℕ} {q : ℕ} (hq : q ∉ S) (h : 0 < q) :
    derS (insert q S) = prodS S + q * derS S := by
  rw [derS, sum_insert hq, pinsert hq, Nat.mul_div_cancel_left _ h, derS, mul_sum]
  congr 1
  exact sum_congr rfl fun x hx => Nat.mul_div_assoc q
    (dvd_prod_of_mem (fun x : ℕ => x) hx)

theorem checked_factors (leaf : ℕ → ℕ → ℕ → ℕ → Bool) (n h k d l v : ℕ) (S : Finset ℕ)
    (hs : ∀ q ∈ S, 2 < q ∧ q.Prime ∧ q ≤ n)
    (hv : check leaf n h k d l v = true) :
    hit leaf h v (k*prodS S) (d*prodS S+k*derS S) (l+logS S) := by
  induction n generalizing h k d l v S with
  | zero =>
    have em : S = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => by
      obtain ⟨a,_,b⟩ := hs q hq; omega
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    refine ⟨0, by positivity, ?_⟩
    simpa [em, prodS, derS, logS, Nat.mod_eq_of_lt hv.1.2] using hv.2
  | succ n ih =>
    rw [check] at hv
    have hh (T : Finset ℕ) (ht : T ⊆ S) (hm : n+1 ∉ T) :
        ∀ q ∈ T, 2 < q ∧ q.Prime ∧ q ≤ n := by
      intro q hq
      obtain ⟨a,b,c⟩ := hs q (ht hq)
      exact ⟨a,b,by have hne : q ≠ n+1 := fun e => hm (e ▸ hq); omega⟩
    split at hv
    next hn =>
      cases h with
      | zero => simp at hv
      | succ h =>
        simp only [Nat.add_sub_cancel, Bool.and_eq_true] at hv
        by_cases he : n+1 ∈ S
        · apply hit_right
          let T := S.erase (n+1)
          have hm : n+1 ∉ T := notMem_erase _ _
          have hy := ih _ _ _ _ _ T (hh T (erase_subset ..) hm) hv.2
          have hi : insert (n+1) T = S := insert_erase he
          have hl : logS (insert (n+1) T) = predP n + logS T := by
            rw [logS, sum_insert hm, Nat.add_sub_cancel, predP_eq]; rfl
          rw [← hi, pinsert hm, dinsert hm (by omega), hl]
          convert hy using 1 <;> ring
        · exact hit_left (ih _ _ _ _ _ S (hh S (Subset.refl _) he) hv.1.2)
    next hn =>
      have hm : n+1 ∉ S := fun hm => hn ⟨(hs _ hm).1,(hs _ hm).2.1⟩
      exact ih _ _ _ _ _ S (hh S (Subset.refl _) hm) hv

theorem checked (leaf : ℕ → ℕ → ℕ → ℕ → Bool) (n h k v : ℕ)
    (hd : k ∣ primorial n) (ho : Odd k) (hv : check leaf n h 1 0 0 v = true) :
    hit leaf h v k (ader k) (plog k) := by
  have sq : Squarefree k := (squarefree_primorial n).squarefree_of_dvd hd
  have hs (q : ℕ) (hq : q ∈ k.primeFactors) : 2 < q ∧ q.Prime ∧ q ≤ n := by
    obtain ⟨hp,hk,_⟩ := Nat.mem_primeFactors.mp hq
    exact ⟨lt_of_le_of_ne hp.two_le (fun h => ho.not_two_dvd_nat (h.symm ▸ hk)),hp,
      hp.dvd_primorial_iff.mp (hk.trans hd)⟩
  have prod : prodS k.primeFactors = k := Nat.prod_primeFactors_of_squarefree sq
  have val (q) (hq : q ∈ k.primeFactors) : k.factorization q = 1 :=
    Nat.factorization_eq_one_of_squarefree sq (hs q hq).2.1 (Nat.dvd_of_mem_primeFactors hq)
  have hd' : derS k.primeFactors = ader k := by
    unfold derS ader
    refine sum_congr rfl fun q hq => ?_
    rw [val q hq, prod, one_mul]
  have hl : logS k.primeFactors = plog k := by
    unfold logS plog
    refine sum_congr rfl fun q hq => ?_
    rw [val q hq, one_mul, primorial, Nat.sub_add_cancel (Nat.pos_of_mem_primeFactors hq)]
  simpa only [prod,hd',hl,one_mul,zero_mul,zero_add] using
    checked_factors leaf n h 1 0 0 v k.primeFactors hs hv

end PrimorialSieve


namespace PrimorialSieve
open OMA.S_oeis_a373490 Finset

def avoid (k d l : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => ((m+1 == 1) || d%k != (m+1)*l%k) && avoid k d l m

def smallLeaf (p k d l _ : ℕ) : Bool :=
  k%p != 0 || avoid k d l (p^2/3/(predP p/k))

def depth : ℕ → ℕ
  | 0 => 0
  | n+1 => depth n + if 2 < n+1 ∧ (n+1).Prime then 1 else 0

def initial : ℕ → Bool
  | 0 => true
  | n+1 => initial n &&
    (if 2 < n+1 ∧ (n+1).Prime then check (smallLeaf (n+1)) (n+1) (depth (n+1)) 1 0 0 0 else true)

theorem avoid_ok (k d l m a : ℕ) (ha : 2 ≤ a) (hb : a ≤ m)
    (h : avoid k d l m = true) : ¬(d ≡ a*l [MOD k]) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [avoid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases eq_or_lt_of_le hb with he|he
    · subst a
      exact h.1.resolve_left (by omega)
    exact ih (by omega) h.2

theorem initial_ok (n p : ℕ) (h : initial n = true)
    (hp : p.Prime) (hl : 2 < p) (hu : p ≤ n) :
    check (smallLeaf p) p (depth p) 1 0 0 0 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [initial, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hu with he|he
    · subst p; simpa [hl,hp] using h.2
    exact ih h.1 (by omega)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8500 in
theorem small_cert : initial 46 = true := by decide +kernel

theorem small (p : ℕ) (hp : p.Prime) (hl : 2 < p) (hu : p ≤ 46) (k : ℕ)
    (hd : k ∣ primorial p) (ho : Odd k) (hpk : p ∣ k) (a : ℕ)
    (ha : 2 ≤ a) (hb : a ≤ p^2/3/(primorial p/k)) : ¬ (ader k ≡ a*plog k [MOD k]) := by
  obtain ⟨i,_,ht⟩ := checked _ _ _ k _ hd ho (initial_ok 46 p small_cert hp hl hu)
  rw [smallLeaf, predP_eq, Nat.mod_eq_zero_of_dvd hpk] at ht
  exact avoid_ok k (ader k) (plog k) _ a ha hb (by simpa using ht)

end PrimorialSieve


namespace PrimorialSieve
open OMA.S_oeis_a373490 Finset

theorem Gpos : 0 < G := by decide
theorem Glt : G < B := by decide
theorem Bpos : 0 < B := Gpos.trans Glt
theorem Bmul : B = G * (2*2^63) := by decide +kernel
theorem unit_eq : units = reps 16384 := by decide +kernel

theorem reps_succ (n : ℕ) : reps (n+1) = B*reps n+1 := by
  have h (m : ℕ) : reps m = ∑ i ∈ range m, B^i := by
    rw [reps, ← geom_sum_mul_of_one_le Bpos m]
    exact Nat.mul_div_cancel _ (by decide : 0 < B-1)
  rw [h,h,sum_range_succ',mul_sum]
  simp only [pow_zero,pow_succ']

theorem reps_div (i n t : ℕ) (hi : i ≤ n) (ht : t < B) :
    reps n*t / B^i = reps (n-i)*t := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [reps_succ n, add_mul, one_mul, mul_assoc, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div Bpos, Nat.div_eq_of_lt ht, add_zero, Nat.succ_sub_succ_eq_sub]
      exact ih n (by omega)

theorem mask_bit (i : ℕ) (hi : i < 16384) :
    (units * G).testBit (160*i+96) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, pow_add, pow_mul,
      ← Nat.div_div_eq_div_mul, unit_eq]
  change reps 16384 * G / B^i / G % 2 = 1
  rw [reps_div i _ _ hi.le Glt, Nat.mul_div_cancel _ Gpos]
  obtain ⟨m,he⟩ : ∃ m, 16384-i = m+1 := ⟨16384-i-1,by omega⟩
  rw [he, reps_succ]
  have e : B%2 = 0 := by decide
  rw [Nat.add_mod, Nat.mul_mod, e]
  simp

theorem unit_offset (i t : ℕ) (hi : i < 16384) (ht : t < B) :
    ∃ u, units*t / B^i = t + G*2*u := by
  rw [unit_eq, reps_div i _ _ hi.le ht]
  obtain ⟨m,he⟩ : ∃ m, 16384-i = m+1 := ⟨16384-i-1,by omega⟩
  rw [he, reps_succ, Bmul]
  exact ⟨2^63 * reps m * t,by ring⟩

-- The entire lower part, after multiplication and shifting, contributes
-- at most x to the extracted digit. Higher digits are multiples of G.
theorem product_digit (d x i : ℕ) :
    (x*d / B^i)%G ≤ (x*(d / B^i % B))%G + x := by
  let A := B^i
  have ha : 0 < A := pow_pos Bpos i
  have eq : x*d / A = x*(d/A)+x*(d%A)/A := by
    have ex : x*d = A*(x*(d/A))+x*(d%A) := by
      calc
        _ = x*(A*(d/A)+d%A) := by rw [Nat.div_add_mod]
        _ = _ := by ring
    rw [ex,Nat.mul_add_div ha]
  have le : x*(d%A)/A ≤ x := by
    have hh := Nat.mul_le_mul_left x (Nat.mod_lt d ha).le
    exact (Nat.div_le_div_right hh).trans_eq (Nat.mul_div_cancel _ ha)
  have hd : G ∣ B := ⟨2*2^63,Bmul⟩
  have he : (x*(d/A%B))%G = (x*(d/A))%G := by
    rw [Nat.mul_mod x (d/A%B),Nat.mod_mod_of_dvd _ hd,← Nat.mul_mod]
  change (x*d / A)%G ≤ (x*(d/A%B))%G + x
  rw [he,eq,← Nat.mod_add_mod]
  exact (Nat.mod_le ..).trans (Nat.add_le_add_left le _)

theorem carry (a b q : ℕ) :
    ∃ e, e ≤ 1 ∧ (a+b)/q = a/q+b/q+e := by
  have h : a/q+b/q ≤ (a+b)/q := Nat.div_add_div_le_add_div
  have h' := Nat.add_div_le_div_add_div_add_one a b q
  exact ⟨(a+b)/q - (a/q+b/q),by omega,by omega⟩

-- Even one extra carry into the digit cannot change this bit.
theorem unchanged (a i t : ℕ) (hi : i < 16384)
    (hl : a / B^i % G + t + 1 < G) :
    (a+units*t).testBit (160*i+96) = a.testBit (160*i+96) := by
  obtain ⟨u,hu⟩ := unit_offset i t hi (by have := Glt; omega)
  obtain ⟨e,he,hc⟩ := carry a (units*t) (B^i)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_add, pow_mul,
    ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  change decide ((a+units*t) / B^i / G % 2 = 1) = decide (a / B^i / G % 2 = 1)
  have eq : (a+units*t) / B^i = (a/B^i+(t+e)) + G*(2*u) := by
    rw [hc,hu]; ring
  have eht : t+e < G := by omega
  have em : (a/B^i)%G+(t+e)%G < G := by rw [Nat.mod_eq_of_lt eht]; omega
  rw [eq,Nat.add_mul_div_left _ _ Gpos,Nat.add_div_eq_of_add_mod_lt em,
    Nat.div_eq_of_lt eht,add_zero,Nat.add_mul_mod_self_left]

end PrimorialSieve


namespace PrimorialSieve
open OMA.S_oeis_a373490 Finset

theorem approx_mod (x z r : ℕ) (hr : x*z % W ≤ r) :
    (x*(z*G/W+1))%G ≤ r*G/W+x := by
  let j := x*z/W
  have le : x*(z*G/W) ≤ x*z*G/W := by
    rw [Nat.le_div_iff_mul_le Wpos, mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have eq : x*z*G/W = (x*z%W)*G/W + j*G := by
    have hh : x*z*G = (x*z%W)*G + W*(j*G) := by
      rw [← mul_assoc, ← add_mul]
      exact congrArg (· * G) (Nat.mod_add_div (x*z) W).symm
    rw [hh, Nat.add_mul_div_left _ _ Wpos]
  have lo : j*G ≤ x*(z*G/W+1) := by
    apply Nat.le_of_mul_le_mul_right _ Wpos
    calc
      j*G*W = j*W*G := by ring
      _ ≤ x*z*G := Nat.mul_le_mul_right G (Nat.div_mul_le_self ..)
      _ = x*(z*G) := mul_assoc ..
      _ ≤ x*((z*G/W+1)*W) := Nat.mul_le_mul_left _ ((Nat.div_lt_iff_lt_mul Wpos).mp
        (Nat.lt_succ_self _)).le
      _ = _ := (mul_assoc ..).symm
  have hr' : x*z%W*G/W ≤ r*G/W := Nat.div_le_div_right (Nat.mul_le_mul_right G hr)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le lo
  rw [hu, Nat.mul_add_mod_self_right]
  apply (Nat.mod_le ..).trans
  rw [eq] at le
  rw [mul_add,mul_one] at hu
  omega

theorem offset_bound (p : ℕ) (hp : p ≤ 100000) :
    p*p/3*G/W + 2*W + 5 ≤ G := by
  have h : p*p/3*G/W ≤ 100000*100000/3*G/W :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.mul_le_mul hp hp)))
  have hb : 100000*100000/3*G/W + 2*W + 5 ≤ G := by decide +kernel
  omega

theorem exclude (p x z i : ℕ) (hp : p ≤ 100000) (hx : x < W) (hi : i < 16384)
    (hd : data/B^i%B = z*G/W+1) (ht : reject p x = true) :
    ¬ x*z % W ≤ p*p/3 := by
  intro hr
  have h := product_digit data x i
  rw [hd] at h
  have he := approx_mod _ _ _ hr
  have hm := mask_bit i hi
  have ha : x*data / B^i%G + offset p + 1 < G := by
    have hb := offset_bound p hp
    unfold offset
    omega
  have hu := unchanged (x*data) i (offset p) hi ha
  unfold reject at ht
  dsimp only at ht
  rw [beq_iff_eq] at ht
  have hc := congrArg (fun v : ℕ => v.testBit (160*i+96)) ht
  simp only [Nat.testBit_and,Nat.testBit_xor,hm,hu] at hc
  cases (x*data).testBit (160*i+96) <;> simp_all only [Bool.xor_self, Bool.false_and,
    Bool.false_eq_true]

end PrimorialSieve


namespace PrimorialSieve
-- Each piece rechecks the input and output residues as well as the tests
-- between them. The displayed endpoints are auxiliary data only.
set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment1 : Band 47 1000 1 557873711338697231 :=
  run_ok 953 47 1 557873711338697231 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment2 : Band 1000 2000 557873711338697231 399900253904154457 :=
  run_ok 1000 1000 557873711338697231 399900253904154457 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment3 : Band 2000 3000 399900253904154457 278916866570778577 :=
  run_ok 1000 2000 399900253904154457 278916866570778577 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment4 : Band 3000 4000 278916866570778577 371927437302120277 :=
  run_ok 1000 3000 278916866570778577 371927437302120277 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment5 : Band 4000 5000 371927437302120277 389415547730217133 :=
  run_ok 1000 4000 371927437302120277 389415547730217133 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment6 : Band 5000 6000 389415547730217133 558105017003415463 :=
  run_ok 1000 5000 389415547730217133 558105017003415463 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment7 : Band 6000 7000 558105017003415463 48050842933966679 :=
  run_ok 1000 6000 558105017003415463 48050842933966679 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment8 : Band 7000 8000 48050842933966679 275538367555559879 :=
  run_ok 1000 7000 48050842933966679 275538367555559879 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment9 : Band 8000 9000 275538367555559879 482328156332861329 :=
  run_ok 1000 8000 275538367555559879 482328156332861329 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment10 : Band 9000 10000 482328156332861329 124071940711836791 :=
  run_ok 1000 9000 482328156332861329 124071940711836791 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment11 : Band 10000 11000 124071940711836791 245970629550529679 :=
  run_ok 1000 10000 124071940711836791 245970629550529679 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment12 : Band 11000 12000 245970629550529679 7236421662469303 :=
  run_ok 1000 11000 245970629550529679 7236421662469303 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment13 : Band 12000 13000 7236421662469303 209390551722253639 :=
  run_ok 1000 12000 7236421662469303 209390551722253639 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment14 : Band 13000 14000 209390551722253639 201314456798212049 :=
  run_ok 1000 13000 209390551722253639 201314456798212049 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment15 : Band 14000 15000 201314456798212049 115583665566885253 :=
  run_ok 1000 14000 201314456798212049 115583665566885253 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment16 : Band 15000 16000 115583665566885253 438134783774228701 :=
  run_ok 1000 15000 115583665566885253 438134783774228701 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment17 : Band 16000 17000 438134783774228701 969070627231859 :=
  run_ok 1000 16000 438134783774228701 969070627231859 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment18 : Band 17000 18000 969070627231859 215028373783234903 :=
  run_ok 1000 17000 969070627231859 215028373783234903 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment19 : Band 18000 19000 215028373783234903 321940798881940103 :=
  run_ok 1000 18000 215028373783234903 321940798881940103 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment20 : Band 19000 20000 321940798881940103 9509308112655359 :=
  run_ok 1000 19000 321940798881940103 9509308112655359 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment21 : Band 20000 21000 9509308112655359 435932455850545573 :=
  run_ok 1000 20000 9509308112655359 435932455850545573 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment22 : Band 21000 22000 435932455850545573 278765814005619191 :=
  run_ok 1000 21000 435932455850545573 278765814005619191 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment23 : Band 22000 23000 278765814005619191 239651079488847203 :=
  run_ok 1000 22000 278765814005619191 239651079488847203 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment24 : Band 23000 24000 239651079488847203 57106420302179189 :=
  run_ok 1000 23000 239651079488847203 57106420302179189 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment25 : Band 24000 25000 57106420302179189 545932282872593389 :=
  run_ok 1000 24000 57106420302179189 545932282872593389 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment26 : Band 25000 26000 545932282872593389 311883850998967103 :=
  run_ok 1000 25000 545932282872593389 311883850998967103 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment27 : Band 26000 27000 311883850998967103 347996483164259533 :=
  run_ok 1000 26000 311883850998967103 347996483164259533 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment28 : Band 27000 28000 347996483164259533 124395919903128499 :=
  run_ok 1000 27000 347996483164259533 124395919903128499 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment29 : Band 28000 29000 124395919903128499 219982063819717673 :=
  run_ok 1000 28000 124395919903128499 219982063819717673 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment30 : Band 29000 30000 219982063819717673 223549321601913283 :=
  run_ok 1000 29000 219982063819717673 223549321601913283 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment31 : Band 30000 31000 223549321601913283 272075051342441117 :=
  run_ok 1000 30000 223549321601913283 272075051342441117 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment32 : Band 31000 32000 272075051342441117 602546052238649609 :=
  run_ok 1000 31000 272075051342441117 602546052238649609 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment33 : Band 32000 33000 602546052238649609 218699718390968827 :=
  run_ok 1000 32000 602546052238649609 218699718390968827 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment34 : Band 33000 34000 218699718390968827 309402684110070757 :=
  run_ok 1000 33000 218699718390968827 309402684110070757 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment35 : Band 34000 35000 309402684110070757 194034293615189563 :=
  run_ok 1000 34000 309402684110070757 194034293615189563 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment36 : Band 35000 36000 194034293615189563 474632302804860533 :=
  run_ok 1000 35000 194034293615189563 474632302804860533 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment37 : Band 36000 37000 474632302804860533 551104819596979807 :=
  run_ok 1000 36000 474632302804860533 551104819596979807 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment38 : Band 37000 38000 551104819596979807 610637069006477873 :=
  run_ok 1000 37000 551104819596979807 610637069006477873 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment39 : Band 38000 39000 610637069006477873 346774797729268483 :=
  run_ok 1000 38000 610637069006477873 346774797729268483 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment40 : Band 39000 40000 346774797729268483 398015821227148511 :=
  run_ok 1000 39000 346774797729268483 398015821227148511 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment41 : Band 40000 41000 398015821227148511 526326284141736971 :=
  run_ok 1000 40000 398015821227148511 526326284141736971 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment42 : Band 41000 42000 526326284141736971 81200522771768339 :=
  run_ok 1000 41000 526326284141736971 81200522771768339 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment43 : Band 42000 43000 81200522771768339 73463891587506689 :=
  run_ok 1000 42000 81200522771768339 73463891587506689 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment44 : Band 43000 44000 73463891587506689 60649794499984699 :=
  run_ok 1000 43000 73463891587506689 60649794499984699 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment45 : Band 44000 45000 60649794499984699 554836923264201023 :=
  run_ok 1000 44000 60649794499984699 554836923264201023 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment46 : Band 45000 46000 554836923264201023 497084053312933007 :=
  run_ok 1000 45000 554836923264201023 497084053312933007 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment47 : Band 46000 47000 497084053312933007 405889177041112339 :=
  run_ok 1000 46000 497084053312933007 405889177041112339 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment48 : Band 47000 48000 405889177041112339 327767944561405081 :=
  run_ok 1000 47000 405889177041112339 327767944561405081 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment49 : Band 48000 49000 327767944561405081 551777553062698657 :=
  run_ok 1000 48000 327767944561405081 551777553062698657 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment50 : Band 49000 50000 551777553062698657 367031237230595341 :=
  run_ok 1000 49000 551777553062698657 367031237230595341 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment51 : Band 50000 51000 367031237230595341 568176018424043 :=
  run_ok 1000 50000 367031237230595341 568176018424043 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment52 : Band 51000 52000 568176018424043 240414166028526689 :=
  run_ok 1000 51000 568176018424043 240414166028526689 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment53 : Band 52000 53000 240414166028526689 1265338842640127 :=
  run_ok 1000 52000 240414166028526689 1265338842640127 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment54 : Band 53000 54000 1265338842640127 112222615830436003 :=
  run_ok 1000 53000 1265338842640127 112222615830436003 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment55 : Band 54000 55000 112222615830436003 244959559051491829 :=
  run_ok 1000 54000 112222615830436003 244959559051491829 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment56 : Band 55000 56000 244959559051491829 245908179733505603 :=
  run_ok 1000 55000 244959559051491829 245908179733505603 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment57 : Band 56000 57000 245908179733505603 106777882983159287 :=
  run_ok 1000 56000 245908179733505603 106777882983159287 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment58 : Band 57000 58000 106777882983159287 403944265321882849 :=
  run_ok 1000 57000 106777882983159287 403944265321882849 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment59 : Band 58000 59000 403944265321882849 63024356561412377 :=
  run_ok 1000 58000 403944265321882849 63024356561412377 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment60 : Band 59000 60000 63024356561412377 54261420682922311 :=
  run_ok 1000 59000 63024356561412377 54261420682922311 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment61 : Band 60000 61000 54261420682922311 563708940190615561 :=
  run_ok 1000 60000 54261420682922311 563708940190615561 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment62 : Band 61000 62000 563708940190615561 492431481631221751 :=
  run_ok 1000 61000 563708940190615561 492431481631221751 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment63 : Band 62000 63000 492431481631221751 597660063912006881 :=
  run_ok 1000 62000 492431481631221751 597660063912006881 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment64 : Band 63000 64000 597660063912006881 328707995817141217 :=
  run_ok 1000 63000 597660063912006881 328707995817141217 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment65 : Band 64000 65000 328707995817141217 346552850351544829 :=
  run_ok 1000 64000 328707995817141217 346552850351544829 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment66 : Band 65000 66000 346552850351544829 339877982805429583 :=
  run_ok 1000 65000 346552850351544829 339877982805429583 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment67 : Band 66000 67000 339877982805429583 240697568867287549 :=
  run_ok 1000 66000 339877982805429583 240697568867287549 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment68 : Band 67000 68000 240697568867287549 132129760900668263 :=
  run_ok 1000 67000 240697568867287549 132129760900668263 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment69 : Band 68000 69000 132129760900668263 323616311753126081 :=
  run_ok 1000 68000 132129760900668263 323616311753126081 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment70 : Band 69000 70000 323616311753126081 311671666019387537 :=
  run_ok 1000 69000 323616311753126081 311671666019387537 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment71 : Band 70000 71000 311671666019387537 281470940450624453 :=
  run_ok 1000 70000 311671666019387537 281470940450624453 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment72 : Band 71000 72000 281470940450624453 348533603007237049 :=
  run_ok 1000 71000 281470940450624453 348533603007237049 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment73 : Band 72000 73000 348533603007237049 500714309880415747 :=
  run_ok 1000 72000 348533603007237049 500714309880415747 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment74 : Band 73000 74000 500714309880415747 312524676874105447 :=
  run_ok 1000 73000 500714309880415747 312524676874105447 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment75 : Band 74000 75000 312524676874105447 29190549712333907 :=
  run_ok 1000 74000 312524676874105447 29190549712333907 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment76 : Band 75000 76000 29190549712333907 455268757911823897 :=
  run_ok 1000 75000 29190549712333907 455268757911823897 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment77 : Band 76000 77000 455268757911823897 464131402797246959 :=
  run_ok 1000 76000 455268757911823897 464131402797246959 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment78 : Band 77000 78000 464131402797246959 328763583606997633 :=
  run_ok 1000 77000 464131402797246959 328763583606997633 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment79 : Band 78000 79000 328763583606997633 220089585489583903 :=
  run_ok 1000 78000 328763583606997633 220089585489583903 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment80 : Band 79000 80000 220089585489583903 558363219377297539 :=
  run_ok 1000 79000 220089585489583903 558363219377297539 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment81 : Band 80000 81000 558363219377297539 576032061723547159 :=
  run_ok 1000 80000 558363219377297539 576032061723547159 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment82 : Band 81000 82000 576032061723547159 424461008395729777 :=
  run_ok 1000 81000 576032061723547159 424461008395729777 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment83 : Band 82000 83000 424461008395729777 14140633295061349 :=
  run_ok 1000 82000 424461008395729777 14140633295061349 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment84 : Band 83000 84000 14140633295061349 448118471622497639 :=
  run_ok 1000 83000 14140633295061349 448118471622497639 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment85 : Band 84000 85000 448118471622497639 333603095208432521 :=
  run_ok 1000 84000 448118471622497639 333603095208432521 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment86 : Band 85000 86000 333603095208432521 501062932981895839 :=
  run_ok 1000 85000 333603095208432521 501062932981895839 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment87 : Band 86000 87000 501062932981895839 595786805425239817 :=
  run_ok 1000 86000 501062932981895839 595786805425239817 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment88 : Band 87000 88000 595786805425239817 582308550629036573 :=
  run_ok 1000 87000 595786805425239817 582308550629036573 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment89 : Band 88000 89000 582308550629036573 519106826669647423 :=
  run_ok 1000 88000 582308550629036573 519106826669647423 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment90 : Band 89000 90000 519106826669647423 83053550762979343 :=
  run_ok 1000 89000 519106826669647423 83053550762979343 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment91 : Band 90000 91000 83053550762979343 406619268517018187 :=
  run_ok 1000 90000 83053550762979343 406619268517018187 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment92 : Band 91000 92000 406619268517018187 295094885807611651 :=
  run_ok 1000 91000 406619268517018187 295094885807611651 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment93 : Band 92000 93000 295094885807611651 396923751485920643 :=
  run_ok 1000 92000 295094885807611651 396923751485920643 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment94 : Band 93000 94000 396923751485920643 369888449720485511 :=
  run_ok 1000 93000 396923751485920643 369888449720485511 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment95 : Band 94000 95000 369888449720485511 332931165207337909 :=
  run_ok 1000 94000 369888449720485511 332931165207337909 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment96 : Band 95000 96000 332931165207337909 363381030029550089 :=
  run_ok 1000 95000 332931165207337909 363381030029550089 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment97 : Band 96000 97000 363381030029550089 142124682907253269 :=
  run_ok 1000 96000 363381030029550089 142124682907253269 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment98 : Band 97000 98000 142124682907253269 363561791674244309 :=
  run_ok 1000 97000 142124682907253269 363561791674244309 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment99 : Band 98000 99000 363561791674244309 2430338074225073 :=
  run_ok 1000 98000 363561791674244309 2430338074225073 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem segment100 : Band 99000 100000 2430338074225073 457773603409115087 :=
  run_ok 1000 99000 2430338074225073 457773603409115087 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
theorem tested : Band 47 100000 1 457773603409115087 :=
  (concatenate (concatenate (concatenate (concatenate (concatenate (concatenate segment1 (concatenate segment2 segment3)) (concatenate segment4 (concatenate segment5 segment6))) (concatenate (concatenate segment7 (concatenate segment8 segment9)) (concatenate segment10 (concatenate segment11 segment12)))) (concatenate (concatenate (concatenate segment13 (concatenate segment14 segment15)) (concatenate segment16 (concatenate segment17 segment18))) (concatenate (concatenate segment19 (concatenate segment20 segment21)) (concatenate (concatenate segment22 segment23) (concatenate segment24 segment25))))) (concatenate (concatenate (concatenate (concatenate segment26 (concatenate segment27 segment28)) (concatenate segment29 (concatenate segment30 segment31))) (concatenate (concatenate segment32 (concatenate segment33 segment34)) (concatenate segment35 (concatenate segment36 segment37)))) (concatenate (concatenate (concatenate segment38 (concatenate segment39 segment40)) (concatenate segment41 (concatenate segment42 segment43))) (concatenate (concatenate segment44 (concatenate segment45 segment46)) (concatenate (concatenate segment47 segment48) (concatenate segment49 segment50)))))) (concatenate (concatenate (concatenate (concatenate (concatenate segment51 (concatenate segment52 segment53)) (concatenate segment54 (concatenate segment55 segment56))) (concatenate (concatenate segment57 (concatenate segment58 segment59)) (concatenate segment60 (concatenate segment61 segment62)))) (concatenate (concatenate (concatenate segment63 (concatenate segment64 segment65)) (concatenate segment66 (concatenate segment67 segment68))) (concatenate (concatenate segment69 (concatenate segment70 segment71)) (concatenate (concatenate segment72 segment73) (concatenate segment74 segment75))))) (concatenate (concatenate (concatenate (concatenate segment76 (concatenate segment77 segment78)) (concatenate segment79 (concatenate segment80 segment81))) (concatenate (concatenate segment82 (concatenate segment83 segment84)) (concatenate segment85 (concatenate segment86 segment87)))) (concatenate (concatenate (concatenate segment88 (concatenate segment89 segment90)) (concatenate segment91 (concatenate segment92 segment93))) (concatenate (concatenate segment94 (concatenate segment95 segment96)) (concatenate (concatenate segment97 segment98) (concatenate segment99 segment100)))))))

theorem tested_incl (p : ℕ) (lo : 47 ≤ p) (hi : p ≤ 100000) (hp : p.Prime) :
    reject p (X p) = true := by
  have start : X 47 = 1 := by rw [X, w_eq, Nat.div_self Wpos]; decide +kernel
  rcases eq_or_lt_of_le lo with rfl|h
  · rw [start]
    decide +kernel
  · exact (tested start).2 p h hi hp
end PrimorialSieve

namespace PrimorialSieve
open OMA.S_oeis_a373490 Finset

set_option maxRecDepth 8500 in
set_option maxHeartbeats 32000000 in
theorem data_ok : check valid 47 14 1 0 0 data = true := by decide +kernel

theorem large (p : ℕ) (hp : p.Prime) (hl : 47 ≤ p) (hu : p ≤ 100000) (k : ℕ)
    (hd : k ∣ W) (ho : Odd k) (hc : k.Coprime (ader k)) (a : ℕ)
    (ha : 2 ≤ a) (hb : a ≤ p^2/3/(W/k)) :
    ¬ (primorial p/W * ader k ≡ a*plog k [MOD k]) := by
  intro h
  have hw := Wdvd hl
  have hpos : 0 < W/k := Nat.div_pos (Nat.le_of_dvd Wpos hd) (Nat.pos_of_dvd_of_pos hd Wpos)
  rw [Nat.le_div_iff_mul_le hpos,pow_two] at hb
  have hk : k ≠ 1 := by
    rintro rfl
    rw [Nat.div_one] at hb
    have H : p*p ≤ 100000*100000 := Nat.mul_le_mul hu hu
    have he : 2*W ≤ p*p/3 := (Nat.mul_le_mul_right _ ha).trans hb
    unfold W at he
    omega
  have cw : W.Coprime (primorial p/W) := Nat.coprime_of_squarefree_mul
    (by rw [Nat.mul_div_cancel' hw]; exact squarefree_primorial p)
  have cl : k.Coprime (plog k) := by
    have cy : (primorial p/W*ader k).Coprime k :=
      ((cw.of_dvd_left hd).mul_right hc).symm
    have ca : (a*plog k).Coprime k := by
      rw [Nat.Coprime,←h.gcd_eq]; exact cy
    exact ca.symm.of_dvd_right (dvd_mul_left _ a)
  obtain ⟨i,hi,hv⟩ := checked _ _ _ k _ (w_eq.symm ▸ hd) ho data_ok
  let v := data/B^i%B
  let z := v*W/G
  rw [valid, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hv
  have ht := hv.resolve_left (not_or.mpr ⟨hk,not_not.mpr cl.gcd_eq_one⟩)
  dsimp only at ht
  rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,beq_iff_eq] at ht
  have hz : W/k ∣ z := Nat.dvd_of_mod_eq_zero ht.1.1
  have hm : z / (W/k) * plog k ≡ ader k [MOD k] := ht.1.2
  have hh := (hm.mul_left (primorial p/W)).trans h
  rw [← mul_assoc] at hh
  have hh' := Nat.ModEq.cancel_right_of_coprime cl.gcd_eq_one hh
  have ht' := hh'.mul_right' (W/k)
  rw [Nat.mul_div_cancel' hd,mul_assoc, Nat.div_mul_cancel hz] at ht'
  apply exclude p (X p) z i hu (Nat.mod_lt _ Wpos) hi ht.2 (tested_incl p hl hu hp)
  rw [X,Nat.mod_mul_mod, show (primorial p/W)*z % W = a*(W/k)%W from ht']
  exact (Nat.mod_le ..).trans hb

end PrimorialSieve

open PrimorialSieve OMA.S_oeis_a373490 Finset

theorem OMA.solution : OMA.R_oeis_a373490_R2_H2_R1.H1 := by
  intro p hp hl hu
  dsimp only
  rcases lt_or_ge p 47 with h|h
  · rw [min_eq_left h.le, Nat.div_self (primorial_pos p)]
    intro k hk ho hpk _ a ha
    rw [one_mul]
    exact small p hp hl (by omega) k (Nat.dvd_of_mem_divisors hk) ho (hpk le_rfl) a
      (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
  · rw [min_eq_right h,w_eq]
    intro k hk ho _ hc a ha
    exact large p hp h hu k (Nat.dvd_of_mem_divisors hk) ho hc a
      (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
