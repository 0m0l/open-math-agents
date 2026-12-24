import OMAReductions.R_oeis_a000954_R1_H2_R2
import Mathlib

/-!
# How small a summand suffices in a Goldbach partition?

`prefix_iff` describes the sharp bound for **each** endpoint through
200,000,000. `tail_iff` gives the exact exceptions to any bound ≥ 829
in the same range. In particular 60,119,912 is the only input needing
1093 through 100,000,000. The first failure of 1093 is at 113,632,822.

Credit: @jmillertasirio
-/

namespace GoldbachWindows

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

private def small := eval% bits 15000 125
private def mark (p : ℕ) := Nat.beq (small &&& (1 <<< p)) 0 == false


private theorem mark_ok {p : ℕ} (h : p < 15000) : mark p = true ↔ p.Prime := by
  by_cases h2 : 2 ≤ p
  · have eq : small = bits 15000 125 := by decide +kernel
    have ht := bits_ok 15000 125 (by decide) p h2 h
    rw [mark, eq, Nat.one_shiftLeft, Nat.and_two_pow, ← ht]
    cases (bits 15000 125).testBit p <;> simp
    rw [← Bool.not_eq_true,Nat.beq_eq]
    positivity
  · rcases (by omega : p = 0 ∨ p = 1) with rfl|rfl <;> decide +kernel

-- A band has two million odd numbers plus 414 places of overlap for
-- p = 829. Index j represents the odd number 2*(b+j)+1.
private def W : ℕ := 2000414

private def stripe (b d : ℕ) :=
  let p := 2*d+1
  let s := comb p (W / p + 2)
  if Nat.beq b 0 then s <<< (p+d) else s >>> ((b+p-d)%p)

private def strike (b : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun d a => if mark (2*d+1) then a ||| stripe b d else a)

private def band (b : ℕ) := ((1 <<< W) - 1) ^^^ strike b 7500

-- An odd composite has a prime divisor 2*d+1 below 15000. For b=0
-- the first multiple marked must be the *third* multiple of that prime.
private theorem stripe_ok {b j d : ℕ} (hj : j < W) (hp : (2*d+1).Prime)
    (hd : d < b+j) (hdvd : 2*d+1 ∣ 2*(b+j)+1) : (stripe b d).testBit j = true := by
  let p := 2*d+1
  have pos : 0 < p := hp.pos
  have ht : W < (W / p + 1)*p := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have hl : W + p < (W / p + 2)*p := by rw [Nat.succ_mul]; omega
  have hm : p ∣ b + p - d + j := by
    have ha : p ∣ 2 * (b + p - d + j) := by
      rw [show 2 * (b + p - d + j) = 2*(b+j)+1+p by dsimp [p]; omega]
      exact dvd_add hdvd (dvd_refl p)
    refine (hp.dvd_mul.mp ha).resolve_left ?_
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    have := hp.two_le
    omega
  change (if Nat.beq b 0 then comb p (W/p+2) <<< (p+d)
    else comb p (W/p+2) >>> ((b+p-d)%p)).testBit j = true
  split
  next he =>
    have hz := Nat.beq_eq.mp he
    have dvd : p ∣ j-d := by
      rw [show b+p-d+j = p + (j-d) by dsimp [p]; omega] at hm
      exact (Nat.dvd_add_right (dvd_refl p)).mp hm
    have := Nat.le_of_dvd (by omega : 0 < j-d) dvd
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, teeth pos]
    exact ⟨by omega, by rw [show j-(p+d) = j-d-p by omega]; exact Nat.dvd_sub dvd (dvd_refl p), by omega⟩
  next =>
    rw [Nat.testBit_shiftRight, teeth pos]
    have := Nat.mod_lt (b+p-d) pos
    exact ⟨(((Nat.mod_modEq (b+p-d) p).add_right j).dvd_iff (dvd_refl p)).mpr hm, by omega⟩

private theorem erased {b j d : ℕ} (hs : (stripe b d).testBit j = true)
    (hp : mark (2*d+1) = true) (k : ℕ) (hd : d < k) : (strike b k).testBit j = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (if mark (2*k+1) then strike b k ||| stripe b k else strike b k).testBit j = true
    by_cases e : d = k
    · subst d; simp [hp,hs]
    · have := ih (by omega); split <;> simp [this]

private theorem prime_at {b j : ℕ} (hj : j < W) (lo : 0 < b+j) (hi : b+j < 100000000)
    (h : (band b).testBit j = true) : (2*(b+j)+1).Prime := by
  let n := 2*(b+j)+1
  change n.Prime
  by_contra hc
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hc
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdiv := Nat.minFac_dvd n
  have ho := hp.eq_two_or_odd.resolve_left (by intro e; rw [e] at hdiv; omega)
  let d := n.minFac/2
  have he : n.minFac = 2*d+1 := by dsimp [d]; omega
  have hl : n.minFac < 15000 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  have hl' : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (by intro e; rw [e] at hp; contradiction)
  rw [he] at hp hdiv
  have hbit := erased (stripe_ok hj hp (by omega) hdiv) ((mark_ok (by omega : 2*d+1 < 15000)).mpr hp) 7500 (by omega)
  rw [band,Nat.testBit_xor,hbit,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true hj] at h
  contradiction

/-- Records up to and including the first input requiring 829. -/
def early : List (ℕ × ℕ) :=
  [(4,2), (6,3), (12,5), (30,7), (98,19),
   (220,23), (308,31), (556,47), (992,73), (2642,103),
   (5372,139), (7426,173), (43532,211), (54244,233), (63274,293),
   (113672,313), (128168,331), (194428,359), (194470,383), (413572,389),
   (503222,523), (1077422,601), (3526958,727), (3807404,751), (10759922,829)]

/-- For each input needing more than 829, its least possible summand. -/
def exceptions : List (ℕ × ℕ) :=
  [(24106882,929), (27789878,997), (35057018,877), (37998938,1039), (55364236,857),
   (60119912,1093), (62625088,857), (63480422,991), (68320822,953), (71445742,983),
   (73232288,859), (73952798,937), (74975402,883), (79097318,1009), (84433198,929),
   (87191474,907), (89822794,857), (96024398,859), (97924562,919), (100268708,877),
   (101260118,1039), (102613376,919), (103508494,953), (104008354,953), (104583088,887),
   (104599358,1009), (107120734,863), (112099048,857), (113161414,857), (113269192,1013),
   (113632822,1163), (114357422,1021), (115324292,1039), (115681688,877), (119851052,1051),
   (120018218,907), (120018248,877), (120307762,881), (124429388,859), (124776262,953),
   (126459896,1009), (126890836,857), (128510722,881), (129178328,859), (129796642,839),
   (130171178,859), (130284458,859), (131475424,881), (133238444,883), (134028106,857),
   (135925618,971), (139239808,839), (141979436,1087), (144516902,853), (144597932,991),
   (145451246,877), (146983348,839), (147001832,1039), (148603186,839), (148777268,877),
   (148993766,967), (150021518,859), (150386932,911), (151475434,911), (152277394,947),
   (154243772,883), (156129902,919), (156328154,907), (157045766,919), (157313588,919),
   (157641728,919), (158590238,907), (158701558,857), (158847602,883), (160626632,919),
   (161856452,853), (162502238,967), (163317106,857), (165655474,857), (165937622,859),
   (170625256,887), (172220228,907), (175803206,877), (176592232,863), (176645228,967),
   (176726422,911), (177414338,1087), (179493694,857), (179504552,1153), (180634732,881),
   (182341858,857), (182656664,907), (183228086,859), (184951318,857), (185020262,1033),
   (185737684,857), (186653552,859), (187690412,883), (187852862,1321), (191186782,911),
   (191292176,853), (193135928,859), (194226452,991), (199359604,863)]

/-- All records for the least summand through 200,000,000. -/
def records : List (ℕ × ℕ) := early ++
  [(24106882,929), (27789878,997), (37998938,1039),
   (60119912,1093), (113632822,1163), (187852862,1321)]

def Works (n M : ℕ) : Prop := ∃ p : ℕ, p ≤ M ∧ p.Prime ∧ (n-p).Prime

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

private theorem has_factor {q : ℕ} (hq : q.Prime) (k : ℕ) (hk : q ≤ k) (ht : k < 15000) :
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

private def wheel := eval% product 14999

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem wheel_eq : wheel = product 14999 := by decide +kernel

private def trial (n : ℕ) : Bool :=
  if Nat.blt n 15000 then mark n else Nat.beq (n.gcd wheel) 1

private theorem trial_ok {n : ℕ} (h : n ≤ 200000000) : trial n = true ↔ n.Prime := by
  unfold trial
  split
  next hs => exact mark_ok (Nat.blt_eq.mp hs)
  next hs =>
    have hlo : 15000 ≤ n := Nat.le_of_not_gt (fun a => hs (Nat.blt_eq.mpr a))
    rw [wheel_eq, Nat.beq_eq]
    change n.Coprime (product 14999) ↔ n.Prime
    constructor
    · intro hc
      by_contra hn
      have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hh : n.minFac ≤ 14999 := by
        by_contra! h'
        have := Nat.minFac_sq_le_self (by omega : 0 < n) hn
        have := Nat.pow_le_pow_left (show 15000 ≤ n.minFac by omega) 2
        omega
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
        (has_factor hp 14999 hh (by decide)) hc
    · exact fun hp => hp.coprime_iff_not_dvd.mpr (no_factor hp _ (by omega))

private def clearBelow (n : ℕ) : ℕ → Bool :=
  Nat.rec true (fun p a => a && !(mark p && trial (n-p)))

private theorem excluded {n : ℕ} (h : n ≤ 200000000) (k : ℕ) (hk : k < 15000)
    (a : clearBelow n k = true) {p : ℕ} (hp : p.Prime) (hq : (n-p).Prime) : k ≤ p := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (clearBelow n k && !(mark k && trial (n-k))) = true at a
    rw [Bool.and_eq_true] at a
    obtain ⟨prev,last⟩ := a
    have hl := ih (by omega) prev
    apply Nat.lt_of_le_of_ne hl
    rintro rfl
    rw [(mark_ok (by omega)).mpr hp, (trial_ok (by omega)).mpr hq] at last
    contradiction

private def validate (e : ℕ × ℕ) : Bool :=
  let (n,p) := e
  Nat.ble 4 n && Nat.ble n 200000000 && Nat.beq (n%2) 0 && Nat.blt p 15000 &&
    mark p && trial (n-p) && clearBelow n p

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem valid : (early ++ exceptions).all validate = true := by decide +kernel

/-- Every entry records an actual minimum, not just a witness. -/
theorem exact_entry {n p : ℕ} (h : (n,p) ∈ early ++ exceptions) :
    4 ≤ n ∧ n ≤ 200000000 ∧ Even n ∧ ∀ M, Works n M ↔ p ≤ M := by
  have a := List.all_eq_true.mp valid _ h
  simp only [validate, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨h4,hN⟩,he⟩,hk⟩,hp⟩,hq⟩,hc⟩ := a
  refine ⟨h4,hN,⟨n/2,by omega⟩,fun M => ⟨?_,?_⟩⟩
  · rintro ⟨r,hr,h₁,h₂⟩
    exact (excluded hN p hk hc h₁ h₂).trans hr
  · exact fun hM => ⟨p,hM,(mark_ok hk).mp hp,(trial_ok (by omega)).mp hq⟩

-- For p = 2*d+1, shift the prime band d places to pair p with
-- q = 2*(b+j-d)+1. This encodes a partition of n = 2*(b+j+1).
-- Clear bits for q < p and for n earlier than the first recorded
-- barrier that licenses this p. No order assumption on the list is needed.
private def hits (b s d : ℕ) : ℕ :=
  match early.find? (fun e => Nat.ble (2*d+1) e.2) with
  | none => 0
  | some e =>
    let l := max (2*d-b) ((e.1+1)/2-(b+1))
    ((s <<< d) >>> l) <<< l

private def scan (b s : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun d a => if mark (2*d+1) then a ||| hits b s d else a)

-- Exempt a sparse list of positions from the shift test. We check
-- their exact least summands separately (including primality of both).
private def spots (b : ℕ) (xs : List (ℕ × ℕ)) :=
  xs.foldr (fun e a =>
    let j := e.1/2-(b+1)
    if Nat.blt j W && Nat.beq (2*(b+j+1)) e.1 then a ||| (1 <<< j) else a) (0 : ℕ)

private def test (k : ℕ) : Bool :=
  let b := k*2000000
  let l := if Nat.beq k 0 then 2 else 414
  let r := min W (100000000-b)
  let a := scan b (band b) 415 ||| spots b exceptions
  Nat.beq ((a % (1 <<< r)) >>> l) ((1 <<< (r-l)) - 1)

private def Ordinary (n : ℕ) : Prop := ∃ e ∈ early, e.1 ≤ n ∧ Works n e.2

private theorem hits_ok {b j d : ℕ} (hj : j < W) (hi : b+j < 100000000)
    (hp : (2*d+1).Prime) (h : (hits b (band b) d).testBit j = true) :
    Ordinary (2*(b+j+1)) := by
  unfold hits at h
  split at h
  next => simp at h
  next e he =>
    have he' := List.mem_of_find?_eq_some he
    have hm := List.find?_some he
    rw [Nat.ble_eq] at hm
    simp only [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hl,hs,ht⟩ := h
    rw [Nat.add_sub_of_le hl] at hs ht
    have lo := hp.two_le
    have hq := prime_at (b := b) (j := j-d) (by omega) (by omega) (by omega) ht
    refine ⟨e,he',by omega,2*d+1,hm,hp,?_⟩
    rw [show 2*(b+j+1)-(2*d+1) = 2*(b+(j-d))+1 by omega]
    exact hq

private theorem scan_ok {b j : ℕ} (hj : j < W) (hi : b+j < 100000000)
    (k : ℕ) (hk : k ≤ 415) (h : (scan b (band b) k).testBit j = true) :
    Ordinary (2*(b+j+1)) := by
  induction k with
  | zero => simp [scan] at h
  | succ k ih =>
    change (if mark (2*k+1) then scan b (band b) k ||| hits b (band b) k
      else scan b (band b) k).testBit j = true at h
    split at h
    next hp =>
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      exact h.elim (ih (by omega)) (hits_ok hj hi ((mark_ok (by omega : 2*k+1 < 15000)).mp hp))
    next => exact ih (by omega) h

private theorem spots_ok {b j : ℕ} (xs : List (ℕ × ℕ)) (h : (spots b xs).testBit j = true) :
    ∃ p, (2*(b+j+1),p) ∈ xs := by
  induction xs with
  | nil => simp [spots] at h
  | cons e xs ih =>
    let i := e.1/2-(b+1)
    change (if Nat.blt i W && Nat.beq (2*(b+i+1)) e.1 then spots b xs ||| (1 <<< i)
      else spots b xs).testBit j = true at h
    by_cases prev : (spots b xs).testBit j = true
    · obtain ⟨p,hm⟩ := ih prev
      exact ⟨p,List.mem_cons_of_mem _ hm⟩
    split at h
    next hp =>
      rw [Bool.and_eq_true] at hp
      have he := Nat.beq_eq.mp hp.2
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
        decide_eq_true_eq] at h
      have eq : i = j := h.resolve_left prev
      rw [← eq,he]
      exact ⟨e.2,List.mem_cons.mpr (Or.inl rfl)⟩
    next => contradiction

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked (k : Fin 50) : test k.val = true := by
  fin_cases k <;> decide +kernel

private theorem read {a l j r : ℕ} (hl : l ≤ j) (hr : j < r)
    (h : Nat.beq ((a % (1 <<< r)) >>> l) ((1 <<< (r-l))-1) = true) : a.testBit j = true := by
  have he := congrArg (fun z : ℕ => z.testBit (j-l)) (Nat.beq_eq.mp h)
  simp only [Nat.one_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.add_sub_of_le hl, Nat.testBit_two_pow_sub_one, decide_eq_true hr,
    decide_eq_true (show j-l < r-l by omega), Bool.true_and] at he
  exact he

private theorem cover (n : ℕ) (hl : 4 ≤ n) (hr : n ≤ 200000000) (he : Even n) :
    Ordinary n ∨ ∃ p, (n,p) ∈ exceptions := by
  by_cases h4 : n = 4
  · subst n
    exact Or.inl ⟨(4,2),by decide,le_rfl,2,le_rfl,Nat.prime_two,Nat.prime_two⟩
  obtain ⟨m,rfl⟩ := he
  let k := (m-415)/2000000
  let b := k*2000000
  let j := m-1-b
  have e : m+m = 2*(b+j+1) := by dsimp [j,b,k]; omega
  have hw : j < W := by dsimp [W,j,b,k]; omega
  have hi : b+j < 100000000 := by omega
  have h := checked ⟨k,by dsimp [k]; omega⟩
  let l := if Nat.beq k 0 then 2 else 414
  have hlj : l ≤ j := by
    dsimp only [l]
    split
    next h0 => have := Nat.beq_eq.mp h0; dsimp [j,b]; omega
    next h0 => have : k ≠ 0 := fun z => h0 (Nat.beq_eq.mpr z); dsimp [j,b,k] at *; omega
  have bit := read (a := scan b (band b) 415 ||| spots b exceptions) (r := min W (100000000-b))
    hlj (by omega) h
  rw [Nat.testBit_or,Bool.or_eq_true] at bit
  rw [e]
  exact bit.imp (scan_ok hw hi 415 le_rfl) (spots_ok exceptions)

/-- A bound over a whole initial interval, including both endpoints. -/
def Uniform (N M : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ N → Even n → Works n M

private theorem relax {n M B : ℕ} (h : Works n M) (le : M ≤ B) : Works n B := by
  obtain ⟨p,hp,pr,hq⟩ := h
  exact ⟨p,hp.trans le,pr,hq⟩

/-- The exact bound over any initial interval can be read off from just
31 records: take the maximum second coordinate with first coordinate ≤ N. -/
theorem prefix_iff {N M : ℕ} (hN : N ≤ 200000000) :
    Uniform N M ↔ ∀ e ∈ records, e.1 ≤ N → e.2 ≤ M := by
  have subset : ∀ e ∈ records, e ∈ early ++ exceptions := by decide +kernel
  have dominates : ∀ e ∈ exceptions, ∃ r ∈ records, r.1 ≤ e.1 ∧ e.2 ≤ r.2 := by decide +kernel
  constructor
  · rintro h ⟨n,p⟩ he hn
    obtain ⟨hl,-,hev,ha⟩ := exact_entry (subset _ he)
    exact (ha M).mp (h n hl hn hev)
  · intro h n hl hr hev
    rcases cover n hl (hr.trans hN) hev with ⟨e,he,hle,hw⟩ | ⟨p,hp⟩
    · exact relax hw (h e (List.mem_append_left _ he) (hle.trans hr))
    · obtain ⟨r,hm,hn,hle⟩ := dominates _ hp
      have ha := (exact_entry (List.mem_append_right early hp)).2.2.2
      exact (ha M).mpr (hle.trans (h r hm (hn.trans hr)))

/-- The exact set of failures for any M ≥ 829, in the same window. -/
def above (M : ℕ) := ((exceptions.filter fun e => M < e.2).map Prod.fst).toFinset

theorem tail_iff {n M : ℕ} (hM : 829 ≤ M) :
    n ∈ above M ↔ 4 ≤ n ∧ n ≤ 200000000 ∧ Even n ∧ ¬ Works n M := by
  have small : ∀ e ∈ early, e.2 ≤ 829 := by decide +kernel
  simp only [above, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨m,p⟩,⟨hp,hlt⟩,rfl⟩
    obtain ⟨hl,hr,he,ha⟩ := exact_entry (List.mem_append_right early hp)
    exact ⟨hl,hr,he,fun h => not_lt_of_ge ((ha M).mp h) hlt⟩
  · rintro ⟨hl,hr,he,hn⟩
    rcases cover n hl hr he with ⟨e,hm,-,hw⟩ | ⟨p,hp⟩
    · exact (hn (relax hw ((small e hm).trans hM))).elim
    · have ha := (exact_entry (List.mem_append_right early hp)).2.2.2
      exact ⟨(n,p),⟨hp,lt_of_not_ge (fun h => hn ((ha M).mpr h))⟩,rfl⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem counts : (above 829).card = 104 ∧ ((above 829).filter (· ≤ 100000000)).card = 19 ∧
    (above 1092) = {60119912,113632822,179504552,187852862} ∧
    (above 1093) = {113632822,179504552,187852862} := by decide +kernel

/-- Through 100 million, the old record 1039 suffices everywhere
except at the unique new record. -/
theorem unique {n : ℕ} (hl : 4 ≤ n) (hr : n ≤ 100000000) (he : Even n) :
    ¬ Works n 1039 ↔ n = 60119912 := by
  have ht : (above 1039).filter (· ≤ 100000000) = {60119912} := by decide +kernel
  have h := Finset.ext_iff.mp ht n
  rw [Finset.mem_filter,tail_iff (by decide),Finset.mem_singleton] at h
  simp only [hr,hl,he,show n ≤ 200000000 by omega, true_and,and_true] at h
  exact h

/-- These bounds have no upper restriction on N. Once 113632822 is
included, no longer interval can satisfy the same bound. -/
theorem sharp_end (N : ℕ) : Uniform N 1093 ↔ N < 113632822 := by
  constructor
  · intro h
    by_contra! hn
    have a := (exact_entry (n := 113632822) (p := 1163) (by decide +kernel)).2.2.2
    have hp := h 113632822 (by decide) hn ⟨56816411,by decide⟩
    exact absurd ((a 1093).mp hp) (by decide)
  · intro h
    have ht : ∀ e ∈ records, e.1 < 113632822 → e.2 ≤ 1093 := by decide +kernel
    exact (prefix_iff (by omega : N ≤ 200000000)).mpr fun e he hn => ht e he (lt_of_le_of_lt hn h)

theorem sharp_bound (M : ℕ) : Uniform 100000000 M ↔ 1093 ≤ M := by
  constructor
  · intro h
    exact (prefix_iff (by decide : 100000000 ≤ 200000000)).mp h (60119912,1093)
      (by decide +kernel) (by decide)
  · intro h n hl hr he
    exact relax ((sharp_end 100000000).mpr (by decide) n hl hr he) h

end GoldbachWindows

theorem OMA.solution : OMA.R_oeis_a000954_R1_H2_R2.H1 :=
  (GoldbachWindows.sharp_bound 1093).mpr le_rfl
