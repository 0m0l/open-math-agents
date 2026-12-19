import OMAReductions.R_OeisA245211_conjecture_R3
import Mathlib

-- Credit: @longvvy

/-!
Write M for the full divisor moment. After removing entire prime powers,
the residual equation has the form A M(y) = C y with d = τ(y) known.
A/gcd(A,C) divides y. A certified prime of this quotient can be taken
next, regardless of its place in the ordering of the factors of y.
When no hint is used we instead bound the least prime by the residual gap.
-/

namespace MomentSearch
open Finset OeisA245211

private theorem moment_eq {x : ℕ} (hx : x ≠ 0) :
    (∑ d ∈ x.divisors, d * d.divisors.card) = a x + x * x.divisors.card := by
  conv_lhs => rw [← Nat.insert_self_properDivisors hx, sum_insert Nat.self_notMem_properDivisors]
  simp [a, add_comm]

private theorem moment_mul {x y : ℕ} (h : x.Coprime y) :
    (∑ d ∈ (x*y).divisors, d * d.divisors.card) = (∑ d ∈ x.divisors, d * d.divisors.card) * (∑ d ∈ y.divisors, d * d.divisors.card) := by
  rw [h.divisors_mul, sum_map]
  change (∑ z ∈ (x.divisors ×ˢ y.divisors).attach,
    z.val.1 * z.val.2 * (z.val.1 * z.val.2).divisors.card) = _
  rw [sum_attach (f := fun z : ℕ × ℕ => z.1*z.2*(z.1*z.2).divisors.card),
    sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

private theorem a_pos {x : ℕ} (hx : 1 < x) : 0 < a x := by
  have h := Finset.single_le_sum (f := fun d : ℕ => d*d.divisors.card)
    (fun _ _ => Nat.zero_le _) (Nat.one_mem_properDivisors_iff_one_lt.mpr hx)
  change 1 ≤ _
  simpa [a] using h

private theorem card_pos {x : ℕ} (hx : 0 < x) : 0 < x.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hx.ne'⟩

private theorem card_two {x : ℕ} (hx : 1 < x) : 2 ≤ x.divisors.card := by
  have h := card_pos (by omega : 0 < x)
  have h' : x.divisors.card ≠ 1 := fun e => (by omega : x ≠ 1) ((Nat.divisors_card_eq_one_iff x).mp e)
  omega

private theorem card_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^e).divisors.card = e+1 := by simp [Nat.divisors_prime_pow hp]

private theorem pow_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    a (p^(k+1)) = a (p^k) + p^k*(k+1) := by
  simp only [a, Nat.properDivisors_prime_pow hp, sum_map, Function.Embedding.coeFn_mk, card_pow hp, sum_range_succ]


private def M (x : ℕ) := ∑ d ∈ x.divisors, d * d.divisors.card

private def pm (q b : ℕ) :=
  ((b*(q-1)+q-2)*q^(b+1)+1) / ((q-1)^2)

private theorem pm_eq {q : ℕ} (hq : q.Prime) (b : ℕ) : pm q b = M (q^b) := by
  obtain ⟨t,ht⟩ : ∃ t, q = t+2 := ⟨q-2, by have := hq.two_le; omega⟩
  subst q
  unfold pm M
  rw [moment_eq (pow_pos hq.pos b).ne', card_pow hq]
  simp only [show t+2-1 = t+1 by omega, show ∀ i, i+(t+2)-2 = i+t by intros; omega]
  suffices h : (b*(t+1)+t)*(t+2)^(b+1)+1 =
      (a ((t+2)^b)+(t+2)^b*(b+1))*(t+1)^2 by
    rw [h, Nat.mul_div_cancel _ (by positivity)]
  induction b with
  | zero => simp [a]; ring
  | succ b ih =>
    rw [pow_step hq]
    simp only [pow_succ] at ih ⊢
    nlinarith only [ih]

private theorem tail {q : ℕ} (hq : q.Prime) (b : ℕ) :
    b*q^b ≤ q*a (q^b) ∧ q*a (q^b) ≤ b*q^b + a (q^b) := by
  induction b with
  | zero => simp [a]
  | succ b ih =>
    rw [pow_step hq, pow_succ]
    constructor
    · nlinarith only [Nat.zero_le (q*a (q^b))]
    · nlinarith only [ih.2, Nat.zero_le (q^b)]

private theorem split_off {y q : ℕ} (hy : 0 < y) (hq : q.Prime) (hd : q ∣ y) :
    ∃ b z : ℕ, 0 < b ∧ 0 < z ∧ (q^b).Coprime z ∧ y = q^b*z ∧
      y.divisors.card = (b+1)*z.divisors.card ∧ M y = pm q b * M z := by
  let b := y.factorization q
  let z := ordCompl[q] y
  have hc : (q^b).Coprime z := (Nat.coprime_ordCompl hq hy.ne').pow_left b
  have he : y = q^b*z := (Nat.ordProj_mul_ordCompl_eq_self y q).symm
  refine ⟨b,z,hq.factorization_pos_of_dvd hy.ne' hd,Nat.ordCompl_pos q hy.ne',hc,he,?_,?_⟩
  · exact (congrArg (fun x : ℕ => x.divisors.card) he).trans
      (hc.card_divisors_mul.trans (by rw [card_pow hq]))
  · exact (congrArg M he).trans ((moment_mul hc).trans (by rw [pm_eq hq]; rfl))

private theorem single {y : ℕ} (hy : 0 < y) (hd : y.divisors.card.Prime) :
    ∃ q b : ℕ, q.Prime ∧ 0 < b ∧ y = q^b ∧ y.divisors.card = b+1 := by
  have hn : y ≠ 1 := by rintro rfl; simp at hd
  have hq := Nat.minFac_prime hn
  obtain ⟨b,z,hb,hz,_,he,ht,_⟩ := split_off hy hq (Nat.minFac_dvd y)
  have hh := (Nat.dvd_prime hd).mp (show b+1 ∣ y.divisors.card from ⟨_,ht⟩)
  have hh' : z.divisors.card = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b+1)
    (by rw [← ht, mul_one]; omega)
  rw [(Nat.divisors_card_eq_one_iff z).mp hh', mul_one] at he
  exact ⟨_,b,hq,hb,he,by omega⟩

-- Lucas certificates, following the checker for A245211 R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H2.
private def fastPow (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e % m
  | f+1, e =>
    if e = 0 then 1 % m else
      let r := fastPow a m f (e/2)
      if e%2 = 0 then r*r%m else r*r*a%m

private theorem fast_eq (a m f e : ℕ) : fastPow a m f e = a ^ e % m := by
  induction f generalizing e with
  | zero => rfl
  | succ f ih =>
    rw [fastPow]
    split
    · subst e; simp
    rw [ih]
    split
    · conv_rhs => rw [show e = e/2+e/2 by omega,pow_add]
      exact (Nat.mul_mod _ _ _).symm
    · conv_rhs => rw [show e = e/2+e/2+1 by omega,pow_succ,pow_add]
      rw [← Nat.mod_mul_mod, ← Nat.mul_mod, Nat.mod_mul_mod]

private def powMod (a m : ℕ) := fastPow a m 160
private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := fast_eq _ _ _ _

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def tips (p : ℕ) : List ℕ :=
  if p = 5 then [11] else
  if p = 11 then [23] else
  if p = 17 then [19] else
  if p = 23 then [29,47] else
  if p = 29 then [59,1291] else
  if p = 37 then [367] else
  if p = 41 then [83,167] else
  if p = 43 then [191,5805889] else
  if p = 47 then [103,3361] else
  if p = 53 then [107,13352149] else
  if p = 59 then [223,2281,5281] else
  if p = 61 then [643] else
  if p = 73 then [103] else
  if p = 79 then [1997,65580481] else
  if p = 83 then [139,167,211,53244353,79866529,578114114257] else
  if p = 89 then [127,179,359,367,719,1439,11971,105518341] else
  if p = 97 then [4787,106411] else
  if p = 101 then [347,2879803,1873556527807,19664461202864809] else
  if p = 103 then [661,63017483,6569011187] else
  if p = 107 then [131,1571,21751,216577] else
  if p = 109 then [463,1277] else
  if p = 113 then [167,227,3923,5279,10559,19267,2755463,76147391,59737124597292648185414913209393] else
  if p = 127 then [349,401,601,779101,86560917171794057467] else
  if p = 131 then [263,491,983,25873,8902587622897,157180788509350849,206708690767055535173,60407435754889924251403] else
  if p = 137 then [673,1489,590572933] else
  if p = 139 then [4297] else
  if p = 149 then [229,293,1153,3041,8923,825906901,251341629210651754903736062193] else
  if p = 151 then [1021] else
  if p = 157 then [241,307,7703,339268871] else
  if p = 163 then [173,587,1297,2417,81097,1182320609,269108055386129410730579636027] else
  if p = 167 then [788071,10186496675969,24743766047126846088823634286961] else
  if p = 173 then [191,251,347,383,419,1201,137131,5425943,5680371563,24219708673] else
  if p = 179 then [199,223,227,359,647,719,881,1439,2539,2879,128718467849545940154241] else
  if p = 181 then [1481,24145770708001] else
  if p = 191 then [383,419,569,19181,20399,28771,45827,85347608904577] else
  if p = 193 then [227,277,1021,7019] else
  if p = 197 then [46237,58411] else
  if p = 199 then [2624279201] else
  if p = 211 then [1747,9072359] else
  if p = 223 then [401,1783,4003,7309,517881713,166905836755787,748389643234381] else
  if p = 227 then [401,443,521,577,3209,6421,77521,96893,2755463,59737124597292648185414913209393] else
  if p = 229 then [4241,4549,6201863,253325774113471] else
  if p = 233 then [397,467,577,6869,7193,81667,7083499,645642521,4929079429,78478332842421863213] else
  if p = 239 then [269,479,521,2341,2441,9439,23957,1051601,584300953] else
  if p = 241 then [929,2113,3701,5557] else
  if p = 251 then [503,521,4283,4987,10499,50461155281] else
  if p = 257 then [593,2803,3119,5843,6079,19913,383867527,8253323317,248721160695097] else
  if p = 263 then [409,491,499,557,983,26093941261,214805549993,429611099987,206708690767055535173,60407435754889924251403] else
  if p = 269 then [419,751,1433,2179,11069,47137,68389,280219,9332369,542512058959614745217387126772353] else
  if p = 271 then [419,1051,3709,2498503829] else
  if p = 277 then [547,569,601,691,821,2477,8245373261] else
  if p = 281 then [467,563,733,827,947,3511,82531,167687167009,63433604086292339] else
  if p = 283 then [691,1933,681673,33311847537949] else
  if p = 293 then [373,587,3137,5399,6793,630433,1131450572953163] else
  if p = 307 then [367,439,991,1579,1693,57427,208991,261122066990259630939902109869] else
  if p = 311 then [313,347,431,811,4561,7019,13477,37061,189485819,207104040061] else
  if p = 313 then [3257,1295309273607968370700398258494227] else
  if p = 317 then [331,337,353,641,821,1871,6571,72547,151051,920314054593070719437] else
  if p = 331 then [599,2141,5581,16217,160962157,535822240852170004076631088649327] else
  if p = 337 then [1493] else
  if p = 347 then [401,919,1553,2549,7481,16451,5680371563,24219708673,689895969905572117833965614053007201] else
  if p = 349 then [6581,1324361,615806327,6079958435472657705753874698301] else
  if p = 353 then [367,401,467,907,2683,2791,123059,246119,48575101] else
  if p = 359 then [521,593,613,617,719,809,881,1049,1439,1787,1931,2879,3511,11393,61706327,15376226549,15637974753223,128718467849545940154241] else
  if p = 367 then [563,4651,57467,158076857,30301253953,81466520999160404125489441,1405047978798897228287475012491849759020549] else
  if p = 373 then [397,421,727,1049,7591,114757,10776932423] else
  if p = 379 then [677,2803,5011,85517,21755477,53508796387,30929529806791119247] else
  if p = 383 then [409,661,733,1171,19181,28771,5536096597645057,321290896024828567001] else
  if p = 389 then [439,563,757,1319,122273,227371,244547,168541973,287121881,11250767351,63062515328887,735565777479761] else
  if p = 397 then [433,467,641,743,1657,1669,26293,119653,2183398967,5768119289,11536238579,63226064093] else
  if p = 401 then [773,2399,2777,7529,8269,69463,241603,41383633] else
  if p = 409 then [461,523,10459,285498811742277931917137438827867] else
  if p = 419 then [457,653,677,751,839,887,27449,50543,56249,263761,336631,604697,277280903,51467697121,826629447841] else
  if p = 421 then [1471,2879] else
  if p = 431 then [461,467,661,863,1373,3259,6091,7109,64439,279073,712183,5020139,75879569,26301193573,182731447799029,2771892741557562936922373] else
  if p = 433 then [467,503,683,2609,3079,3863,3931,15731,144967,1389371,58695306629,117390613259,19781638115274616449515068493368760265837781] else
  []


private def isP (n : ℕ) : Bool :=
  if n ≤ 20 then decide n.Prime else decide (n ≤ 433 ∧ Nat.gcd n 2432902008176640000 = 1)

private theorem isP_iff {n : ℕ} : isP n = true ↔ n ≤ 433 ∧ n.Prime := by
  unfold isP
  split
  · rw [decide_eq_true_eq]; exact ⟨fun h => ⟨by omega,h⟩,And.right⟩
  · rw [decide_eq_true_eq, show 2432902008176640000 = Nat.factorial 20 by decide,
      ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · rintro ⟨hle,h⟩
      refine ⟨hle,?_⟩
      by_contra hn
      have hh := Nat.minFac_sq_le_self (by omega : 0 < n) hn
      nlinarith
    · rintro ⟨hle,h⟩
      rw [h.minFac_eq]
      exact ⟨hle,by omega⟩


private def limitQ (A B C U H b k : ℕ) : ℕ :=
  let test := fun t => H^b * (H*C/(B*t))^(k-1) < U
  let l := b*k*A/B+1
  if isP k = true ∨ (k = 6 ∧ ¬2 ∣ C) then
    if test 1 then min H (l+1)
    else if test 32 then min H (l+32)
    else if test 1024 then min H (l+1024)
    else H
  else H

private def scan (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range ((hi+1-lo+255)/256)).all fun i =>
    let x := lo+i*256
    (List.range (min 256 (hi+1-x))).all fun j => f (x+j)

private def powerTest (p A B C b : ℕ) : Bool :=
  let test := fun q => decide (q ≤ p) || decide (A*pm q b ≠ C*q^b)
  test (b*A/B) && test (b*A/B+1)


private def pairs (d : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  (List.range (min d 20 + 1)).all fun i =>
    if 0 < i ∧ i*i ≤ d ∧ d % i = 0 then f i (d/i) && f (d/i) i else true

private theorem pairs_at {d j k : ℕ} {f : ℕ → ℕ → Bool} (hd : d ≤ 433)
    (hj : 0 < j) (hk : 0 < k) (he : d = j*k) (h : pairs d f = true) : f j k = true := by
  have h1 : ∀ a b : ℕ, 0 < a → 0 < b → a ≤ b → d = a*b →
      f a b = true ∧ f b a = true := by
    intro a b ha hb hl eq
    have hsq : a*a ≤ d := by rw [eq]; exact Nat.mul_le_mul_left a hl
    have hbnd : a ≤ 20 := by by_contra! hn; nlinarith
    have hle : a ≤ d := by nlinarith
    have hh := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
    rw [if_pos ⟨ha,hsq,Nat.mod_eq_zero_of_dvd (show a ∣ d from ⟨_,eq⟩)⟩,
      eq,Nat.mul_div_cancel_left _ ha,Bool.and_eq_true] at hh
    exact hh
  by_cases hl : j ≤ k
  · exact (h1 j k hj hk hl he).1
  · have hle : k ≤ j := by omega
    exact (h1 k j hk hj hle (he.trans (Nat.mul_comm _ _))).2

private def branch (p A B C U d : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  let H := d.log2*C/B
  let visit := fun q b k => next (A*pm q b) (C*q^b) k
  match (tips p).find? (fun q => U % q == 0) with
  | some q =>
    pairs d fun j k => if 2 ≤ j then visit q (j-1) k else true
  | none =>
    powerTest p A B C (d-1) &&
    pairs d fun j k =>
      if 2 ≤ j ∧ 2 ≤ k ∧ (j ≠ 3 ∨ 2 ∣ C) then
        let b := j-1
        scan (max (p+1) (b*k*A/B+1)) (limitQ A B C U H b k)
          fun q => if Nat.gcd q p.factorial = 1 then visit q b k else true
      else true

private def search (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, A, C, d =>
    if d = 1 then decide (A ≠ C)
    else if C ≤ d*A then true
    else
      let U := A / Nat.gcd A C
      let B := C-d*A
      if Nat.gcd U p.factorial ≠ 1 then true
      else if isP d then powerTest p A B C (d-1)
      else branch p A B C U d (search p fuel)

private def root (p : ℕ) : Bool :=
  if isP p then
    (List.range ((p-1)/4+1)).all fun e =>
      if 0 < e then
        let A := pm p e
        (List.range ((p-1)/e+1)).all fun d =>
          if 4 ≤ d ∧ isP d = false then search p 10 A (p^e*((e+1)*d+1)) d
          else true
      else true
  else true


private theorem expand {q b z : ℕ} (hq : q.Prime) (hz : 0 < z)
    (hc : (q^b).Coprime z) :
    a (q^b*z) = a (q^b)*z.divisors.card*z + M (q^b)*a z := by
  have h := moment_mul hc
  rw [moment_eq (Nat.mul_pos (pow_pos hq.pos b) hz).ne', hc.card_divisors_mul,
    moment_eq hz.ne', moment_eq (pow_pos hq.pos b).ne'] at h
  unfold M
  rw [moment_eq (pow_pos hq.pos b).ne']
  nlinarith only [h]

private theorem upper_pow {q : ℕ} (hq : q.Prime) (b : ℕ) :
    q*a (q^b) ≤ M (q^b) := by
  unfold M
  rw [moment_eq (pow_pos hq.pos b).ne',card_pow hq]
  nlinarith only [(tail hq b).2, Nat.zero_le (q^b)]

private theorem log_bound (y : ℕ) (hy : 0 < y) :
    y.minFac*a y ≤ y.divisors.card.log2 * M y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases he : y = 1
    · subst y; simp [a]
    have hq := Nat.minFac_prime he
    let q := y.minFac
    obtain ⟨b,z,hb,hz,hc,eq,ht,hm⟩ := split_off hy hq (Nat.minFac_dvd y)
    have hzlt : z < y := by
      have h := Nat.one_lt_pow hb.ne' hq.one_lt
      nlinarith only [eq, Nat.mul_lt_mul_of_pos_right h hz]
    have hz' : q*a z ≤ z.divisors.card.log2 * M z := by
      by_cases h : z = 1
      · subst z; simp [a]
      have hl : q ≤ z.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime h).two_le
        ((Nat.minFac_dvd z).trans ⟨q^b,eq.trans (Nat.mul_comm _ _)⟩)
      exact (Nat.mul_le_mul_right _ hl).trans (ih z hzlt hz)
    have hlog : z.divisors.card.log2+1 ≤ y.divisors.card.log2 := by
      apply le_of_not_gt
      intro h
      have hp := Nat.log2_self_le (card_pos hz).ne'
      have hl := (Nat.log2_lt (card_pos hy).ne').mp h
      rw [pow_succ] at hl
      nlinarith only [hl,hp,ht,Nat.mul_le_mul_right z.divisors.card hb]
    refine le_trans ?_ (Nat.mul_le_mul_right (M y) hlog)
    rw [hm,pm_eq hq]
    have hzm : z.divisors.card*z ≤ M z := by
      unfold M
      rw [moment_eq hz.ne', mul_comm]
      omega
    have haux : a y = a (q^b)*z.divisors.card*z + M (q^b)*a z :=
      (congrArg a eq).trans (expand hq hz hc)
    rw [haux]
    change q * _ ≤ _ * (M (q^b)*M z)
    nlinarith only [Nat.mul_le_mul (upper_pow hq b) hzm, Nat.mul_le_mul_left (M (q^b)) hz']

private theorem gap_eq {A B C y : ℕ} (hy : 0 < y)
    (he : A*M y = C*y) (hb : B + y.divisors.card*A = C) :
    B*y = A*a y := by
  unfold M at he
  rw [moment_eq hy.ne'] at he
  nlinarith only [he, congrArg (· * y) hb]

private theorem mandatory {A C y : ℕ} (ha : 0 < A) (he : A*M y = C*y) :
    A / Nat.gcd A C ∣ y := by
  have hg := Nat.gcd_pos_of_pos_left C ha
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  refine ⟨M y, Nat.eq_of_mul_eq_mul_left hg ?_⟩
  rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), he]

private theorem power_sound {p A B C q b : ℕ} (hq : q.Prime) (hp : p < q)
    (hB : 0 < B) (he : A*M (q^b) = C*q^b) (hg : B*q^b = A*a (q^b))
    (ht : powerTest p A B C b = true) : False := by
  have hpos := pow_pos hq.pos b
  have hlo : b*A ≤ q*B := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    nlinarith only [Nat.mul_le_mul_left A (tail hq b).1, congrArg (q*·) hg]
  have hhi : q*B ≤ b*A+B := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    nlinarith only [Nat.mul_le_mul_left A (tail hq b).2, hg, congrArg (q*·) hg]
  have h1 := (Nat.div_lt_iff_lt_mul hB).mpr (show b*A < (q+1)*B by nlinarith)
  have h2 := (Nat.le_div_iff_mul_le hB).mpr (show (q-1)*B ≤ b*A by
    have h := hq.one_lt
    rw [Nat.sub_mul]; omega)
  rw [← pm_eq hq] at he
  rcases (by omega : b*A/B = q ∨ b*A/B+1 = q) with h | h
  · simp [powerTest,h,hp.not_ge,he] at ht
  · simp [powerTest,h,hp.not_ge,he] at ht


private theorem square_even {q : ℕ} (hq : q.Prime) (ho : ¬2 ∣ q) :
    2 ∣ M (q^2) := by
  unfold M
  rw [moment_eq (pow_pos hq.pos _).ne', card_pow hq, pow_step hq 1, pow_one,
    show a q = 1 by simp [a,hq.properDivisors]]
  have h : q^2%2 = 1 := by rw [pow_two,Nat.mul_mod]; simp [show q%2=1 by omega]
  omega

private theorem six {z : ℕ} (hz : 0 < z) (hk : z.divisors.card = 6)
    (ho : ¬2 ∣ z) (hm : ¬2 ∣ M z) :
    ∃ q b : ℕ, q.Prime ∧ 0 < b ∧ z = q^b ∧ z.divisors.card = b+1 := by
  have hn : z ≠ 1 := by rintro rfl; simp at hk
  have hq := Nat.minFac_prime hn
  obtain ⟨b,w,hb,hw,_,eq,ht,he⟩ := split_off hz hq (Nat.minFac_dvd z)
  have hp := card_pos hw
  have hs : b+1 ∣ 6 := ⟨w.divisors.card,hk.symm.trans ht⟩
  have hb' : b = 1 ∨ b = 2 ∨ b = 5 := by
    have hh := Nat.le_of_dvd (by decide : 0 < 6) hs
    have h5 : b ≤ 5 := by omega
    interval_cases b <;> omega
  rw [pm_eq hq] at he
  rcases hb' with rfl | rfl | rfl
  · have h3 : w.divisors.card = 3 := by omega
    obtain ⟨r,i,hr,_,er,hi⟩ := single hw (h3.symm ▸ Nat.prime_three)
    have hi' : i = 2 := by omega
    subst i
    have hr' : ¬2 ∣ r := fun h => ho ((h.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
      (show r^2 ∣ z by rw [eq,er]; exact dvd_mul_left _ _))
    rw [er] at he
    exact (hm (he.symm ▸ dvd_mul_of_dvd_right (square_even hr hr') _)).elim
  · have hq' : ¬2 ∣ z.minFac := fun h => ho (h.trans (Nat.minFac_dvd z))
    exact (hm (he.symm ▸ dvd_mul_of_dvd_left (square_even hq hq') _)).elim
  · rw [(Nat.divisors_card_eq_one_iff w).mp (by omega),mul_one] at eq
    exact ⟨_,5,hq,by decide,eq,hk⟩


private theorem narrower {A B C U H q b z t : ℕ} (hz : 0 < z)
    (hq : q.Prime) (hc : (q^b).Coprime z)
    (he : A*M (q^b*z) = C*(q^b*z)) (hg : B*(q^b*z) = A*a (q^b*z))
    (hB : 0 < B) (hU : U ≤ q^b*z) (hH : q ≤ H) (hk : ∃ r i : ℕ, r.Prime ∧ 0 < i ∧ z = r^i ∧ z.divisors.card = i+1)
    (ht : 0 < t) (cut : H^b * (H*C/(B*t))^(z.divisors.card-1) < U) :
    q ≤ b*z.divisors.card*A/B+1+t := by
  obtain ⟨r,i,hr,_,ez,ek⟩ := hk
  have hlarge : H*C < r*(B*t) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hB ht)).mp
    by_contra! hh
    have hl := Nat.mul_le_mul (Nat.pow_le_pow_left hH b) (Nat.pow_le_pow_left hh i)
    rw [ek,Nat.add_sub_cancel] at cut
    rw [ez] at hU
    exact (not_lt.mpr (hU.trans hl)) cut
  have hrz : r*a z ≤ M z := ez.symm ▸ upper_pow hr i
  have hp := Nat.mul_pos (pow_pos hq.pos b) hz
  have hm : M (q^b*z) = M (q^b)*M z := moment_mul hc
  rw [hm] at he
  rw [expand hq hz hc] at hg
  have hu : q*B*(q^b*z) ≤ (b*z.divisors.card*A+B)*(q^b*z) + q*A*M (q^b)*a z := by
    nlinarith only [hg, congrArg (q*·) hg, Nat.mul_le_mul_right (A*z.divisors.card*z)
      (tail hq b).2, Nat.zero_le (A*M (q^b)*a z)]
  have hv : r*(q*B) ≤ r*(b*z.divisors.card*A+B)+q*C := by
    apply Nat.le_of_mul_le_mul_right _ hp
    nlinarith only [Nat.mul_le_mul_left r hu, Nat.mul_le_mul_left (q*A*M (q^b)) hrz,
      congrArg (q*·) he]
  have hw : q*B ≤ b*z.divisors.card*A+B+t*B := by
    apply Nat.le_of_mul_le_mul_left _ hr.pos
    nlinarith only [hv,hlarge,Nat.mul_le_mul_right C hH]
  have hh := (Nat.le_div_iff_mul_le hB).mpr
    (show (q-(1+t))*B ≤ b*z.divisors.card*A by rw [Nat.sub_mul,add_mul,one_mul]; omega)
  omega

private theorem interval {A B C U H q b z : ℕ} (hz : 1 < z) (ho : ¬2 ∣ q^b*z)
    (hq : q.Prime) (hc : (q^b).Coprime z)
    (he : A*M (q^b*z) = C*(q^b*z)) (hg : B*(q^b*z) = A*a (q^b*z))
    (ha : 0 < A) (hB : 0 < B) (hU : U ≤ q^b*z) (hH : q ≤ H) :
    b*z.divisors.card*A/B < q ∧ q ≤ limitQ A B C U H b z.divisors.card := by
  have hz' : 0 < z := by omega
  constructor
  · apply (Nat.div_lt_iff_lt_mul hB).mpr
    apply (Nat.mul_lt_mul_right (Nat.mul_pos (pow_pos hq.pos b) hz')).mp
    have hm : 0 < M (q^b) := by
      unfold M
      rw [moment_eq (pow_pos hq.pos b).ne',card_pow hq]
      exact Nat.add_pos_right _ (Nat.mul_pos (pow_pos hq.pos _) (by omega))
    rw [expand hq hz' hc] at hg
    nlinarith only [congrArg (q*·) hg, Nat.mul_le_mul_right (A*z.divisors.card*z)
      (tail hq b).1, Nat.mul_pos (Nat.mul_pos hq.pos ha) (Nat.mul_pos hm (a_pos hz))]
  · unfold limitQ
    dsimp only
    split
    · rename_i hk'
      have hk : ∃ r i : ℕ, r.Prime ∧ 0 < i ∧ z = r^i ∧ z.divisors.card = i+1 := by
        rcases hk' with h | ⟨h6,hodd⟩
        · exact single hz' (isP_iff.mp h).2
        · apply six hz' h6 (fun h => ho (dvd_mul_of_dvd_right h _))
          intro h
          have h2 : 2 ∣ C*(q^b*z) := by
            rw [← he, show M (q^b*z) = M (q^b)*M z from moment_mul hc]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
          exact ho ((Nat.prime_two.dvd_mul.mp h2).resolve_left hodd)
      have h := @narrower A B C U H q b z
      split
      · exact le_min hH (h hz' hq hc he hg hB hU hH hk (by decide : 0 < 1) (by assumption))
      split
      · exact le_min hH (h hz' hq hc he hg hB hU hH hk (by decide : 0 < 32) (by assumption))
      split
      · exact le_min hH (h hz' hq hc he hg hB hU hH hk (by decide : 0 < 1024) (by assumption))
      exact hH
    · exact hH

private theorem scan_at {lo hi q : ℕ} {f : ℕ → Bool} (h : scan lo hi f = true)
    (hl : lo ≤ q) (hu : q ≤ hi) : f q = true := by
  unfold scan at h
  let i := (q-lo)/256
  let j := (q-lo)%256
  have hi' := List.all_eq_true.mp h i (List.mem_range.mpr (by dsimp [i]; omega))
  have hj := List.all_eq_true.mp hi' j (List.mem_range.mpr (by dsimp [i,j]; omega))
  rwa [show lo+i*256+j = q by dsimp [i,j]; omega] at hj


private theorem search_sound (p : ℕ) (hp2 : 2 ≤ p) (hv : ∀ q ∈ tips p, Nat.Prime q)
    (fuel A C d y : ℕ) (ha : 0 < A) (hy : 0 < y)
    (bound : d ≤ 433) (hd : d = y.divisors.card) (he : A*M y = C*y)
    (hp : ∀ q : ℕ, q.Prime → q ∣ y → p < q)
    (hs : search p fuel A C d = true) : False := by
  induction fuel generalizing A C d y with
  | zero => simp [search] at hs
  | succ fuel ih =>
    subst d
    rw [search] at hs
    by_cases h1 : y = 1
    · subst y
      simp [M] at he
      simp [he] at hs
    have hy1 : 1 < y := by omega
    have hd := card_two hy1
    rw [if_neg (by omega : y.divisors.card ≠ 1)] at hs
    have hlt : y.divisors.card*A < C := by
      have h := he
      unfold M at h
      rw [moment_eq hy.ne'] at h
      apply (Nat.mul_lt_mul_right hy).mp
      nlinarith only [h,Nat.mul_pos ha (a_pos hy1)]
    rw [if_neg hlt.not_ge] at hs
    let U := A / Nat.gcd A C
    let B := C-y.divisors.card*A
    have hB : 0 < B := Nat.sub_pos_of_lt hlt
    have hg := gap_eq hy he (show B+y.divisors.card*A=C from Nat.sub_add_cancel hlt.le)
    have hu : U ∣ y := mandatory ha he
    have hcp : y.Coprime p.factorial := Nat.coprime_of_dvd fun q hq hqy hqp =>
      (hp q hq hqy).not_ge (hq.dvd_factorial.mp hqp)
    have gu : Nat.gcd U p.factorial = 1 := hcp.coprime_dvd_left hu
    dsimp only at hs
    rw [if_neg (not_not.mpr gu)] at hs
    have whole : ∀ q b : ℕ, q.Prime → 0 < b → y = q^b →
        powerTest p A B C (y.divisors.card-1) = true → False := by
      intro q b hq hb eq ht
      have hl := hp q hq (eq.symm ▸ dvd_pow_self q hb.ne')
      rw [eq,card_pow hq,Nat.add_sub_cancel] at ht
      exact power_sound hq hl hB (by rw [← eq]; exact he) (by rw [← eq]; exact hg) ht
    split at hs
    · rename_i hprime
      obtain ⟨q,b,hq,hb,eq,_⟩ := single hy (isP_iff.mp hprime).2
      exact whole q b hq hb eq hs
    have descend : ∀ q b z : ℕ, q.Prime → 0 < z → y = q^b*z →
        M y = pm q b*M z →
        search p fuel (A*pm q b) (C*q^b) z.divisors.card = true → False := by
      intro q b z hq hz eq hm hnext
      have hmpos : 0 < pm q b := by
        rw [pm_eq hq]
        unfold M
        rw [moment_eq (pow_pos hq.pos _).ne',card_pow hq]
        exact Nat.add_pos_right _ (Nat.mul_pos (pow_pos hq.pos _) (by omega))
      have hdz := Finset.card_le_card (Nat.divisors_subset_of_dvd hy.ne'
        (show z ∣ y from ⟨q^b,eq.trans (Nat.mul_comm _ _)⟩))
      refine ih _ _ _ z (Nat.mul_pos ha hmpos) hz (hdz.trans bound) rfl ?_
        (fun r hr hrz => hp r hr (hrz.trans ⟨q^b,eq.trans (Nat.mul_comm _ _)⟩)) hnext
      rw [mul_assoc,← hm,he,eq,mul_assoc]
    unfold branch at hs
    dsimp only at hs
    split at hs
    · rename_i q hfind
      have hq := hv q (List.mem_of_find?_eq_some hfind)
      have hh := List.find?_some hfind
      have hqu : q ∣ U := Nat.dvd_of_mod_eq_zero (eq_of_beq hh)
      obtain ⟨b,z,hb,hz,_,eq,ht,hm⟩ := split_off hy hq (hqu.trans hu)
      have htest := pairs_at bound (by omega : 0 < b+1) (card_pos hz) ht hs
      rw [if_pos (by omega : 2 ≤ b+1), Nat.add_sub_cancel] at htest
      exact descend q b z hq hz eq hm htest
    · rw [Bool.and_eq_true] at hs
      obtain ⟨hpow,hall⟩ := hs
      let q := y.minFac
      have hq : q.Prime := Nat.minFac_prime h1
      have hqy : q ∣ y := Nat.minFac_dvd y
      obtain ⟨b,z,hb,hz,hc,eq,ht,hm⟩ := split_off hy hq hqy
      by_cases hz1 : z = 1
      · rw [hz1,mul_one] at eq
        exact whole q b hq hb eq hpow
      have hz2 : 1 < z := by omega
      have hH : q ≤ y.divisors.card.log2*C/B := by
        apply (Nat.le_div_iff_mul_le hB).mpr
        apply Nat.le_of_mul_le_mul_right _ hy
        have hl : q*a y ≤ y.divisors.card.log2*M y := log_bound y hy
        nlinarith only [Nat.mul_le_mul_left A hl,congrArg (q*·) hg,
          congrArg (y.divisors.card.log2*·) he]
      have ho : ¬2 ∣ y := fun h => (hp 2 Nat.prime_two h).not_ge hp2
      have hj : b+1 ≠ 3 ∨ 2 ∣ C := by
        by_cases h : b = 2
        · subst b
          right
          have hq' : ¬2 ∣ q := fun h => ho (h.trans hqy)
          have h2 : 2 ∣ C*y := by
            rw [← he,hm,pm_eq hq]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (square_even hq hq') _) _
          exact (Nat.prime_two.dvd_mul.mp h2).resolve_right ho
        · left; omega
      obtain ⟨hl,hh⟩ := interval hz2 (by rw [← eq]; exact ho) hq hc
        (show A*M (q^b*z) = C*(q^b*z) by rw [← eq]; exact he)
        (show B*(q^b*z) = A*a (q^b*z) by rw [← eq]; exact hg)
        ha hB (show U ≤ q^b*z by rw [← eq]; exact Nat.le_of_dvd hy hu) hH
      have htest := pairs_at bound (by omega : 0 < b+1) (card_pos hz) ht hall
      rw [if_pos ⟨by omega,card_two hz2,hj⟩,Nat.add_sub_cancel] at htest
      have hnext := scan_at htest (max_le (hp q hq hqy) hl) hh
      rw [if_pos (show Nat.gcd q p.factorial = 1 from hcp.coprime_dvd_left hqy)] at hnext
      exact descend q b z hq hz eq hm hnext

private theorem conclude (n : ℕ) (hn : 1 < n) (hle : n.minFac ≤ 433)
    (hnot : ¬ ∃ p q e b : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ p≤439 ∧ 0<e ∧ 0<b ∧ n=p^e*q^b)
    (hf : a n = n) (hv : ∀ q ∈ tips n.minFac, Nat.Prime q)
    (hr : root n.minFac = true) : False := by
  let p := n.minFac
  have hpos : 0 < n := by omega
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨e,y,he,hy,hc,eq,ht,hm⟩ := split_off hpos hp (Nat.minFac_dvd n)
  have hl : ∀ q : ℕ, q.Prime → q ∣ y → p < q := by
    intro q hq hd
    have hle' : p ≤ q := Nat.minFac_le_of_dvd hq.two_le
      (hd.trans ⟨p^e,eq.trans (Nat.mul_comm _ _)⟩)
    apply lt_of_le_of_ne hle'
    rintro rfl
    exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (dvd_pow_self p he.ne')) hd
  have hn1 : y ≠ 1 := by
    intro h
    rw [h,mul_one] at eq
    have hmod : a (p^e)%p = 1 := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      clear eq ht hm hc
      induction i with
      | zero => simp [a,hp.properDivisors,Nat.mod_eq_of_lt hp.one_lt]
      | succ i ih =>
        rw [pow_step hp, Nat.add_mod,ih (by omega)]
        have hdiv : p ∣ p^(i+1)*(i+1+1) :=
          (dvd_pow_self p (by omega : i+1 ≠ 0)).trans (dvd_mul_right _ _)
        simp [Nat.mod_eq_zero_of_dvd hdiv,Nat.mod_eq_of_lt hp.one_lt]
    have hf' : a (p^e) = p^e := (congrArg a eq.symm).trans (hf.trans eq)
    rw [hf',Nat.mod_eq_zero_of_dvd (dvd_pow_self p he.ne')] at hmod
    omega
  have hy1 : 1 < y := by omega
  have hd : ¬ y.divisors.card.Prime := by
    intro h
    obtain ⟨q,b,hq,hb,ey,_⟩ := single hy h
    apply hnot
    refine ⟨p,q,e,b,hp,hq,hl q hq (ey.symm ▸ dvd_pow_self _ hb.ne'),by dsimp [p]; omega,he,hb,?_⟩
    rw [eq,ey]
  have hd4 : 4 ≤ y.divisors.card := by
    have hh := card_two hy1
    by_contra! h
    rcases (by omega : y.divisors.card = 2 ∨ y.divisors.card = 3) with h' | h'
    · exact hd (h'.symm ▸ Nat.prime_two)
    · exact hd (h'.symm ▸ Nat.prime_three)
  have hfull : M n = (n.divisors.card+1)*n := by
    unfold M
    rw [moment_eq hpos.ne',hf]; ring
  have heb : e*y.divisors.card < p := by
    have hp3 : 2 < p := by
      have hb := OMA.R_OeisA245211_conjecture_R3.divisor_count_bound hpos hp (Nat.minFac_dvd n) hf
      have := Nat.mul_le_mul_right y.divisors.card (show 2 ≤ e+1 by omega)
      omega
    have ho : ¬2 ∣ p^e*y := by
      rw [← eq]
      exact fun h => hp3.not_ge (Nat.minFac_le_of_dvd (by decide) h)
    have h := interval (A := 1) (B := 1) (U := 1) (C := n.divisors.card+1)
      hy1 ho hp hc (by rw [one_mul,← eq,hfull]) (by rw [← eq,hf])
      (by decide) (by decide) (by rw [← eq]; omega) (le_refl p)
    simpa using h.1
  have he4 : e ≤ (p-1)/4 := (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by
    have := Nat.mul_le_mul_left e hd4; omega)
  have hde : y.divisors.card ≤ (p-1)/e :=
    (Nat.le_div_iff_mul_le he).mpr (by rw [mul_comm]; omega)
  rw [root, if_pos (isP_iff.mpr ⟨hle,hp⟩)] at hr
  have h1 := List.all_eq_true.mp hr e (List.mem_range.mpr (Nat.lt_succ_of_le he4))
  rw [if_pos he] at h1
  have h2 := List.all_eq_true.mp h1 y.divisors.card (List.mem_range.mpr (Nat.lt_succ_of_le hde))
  have hi : isP y.divisors.card = false := Bool.eq_false_iff.mpr (fun h => hd (isP_iff.mp h).2)
  rw [if_pos ⟨hd4,hi⟩] at h2
  have hbound : y.divisors.card ≤ 433 := by
    have := Nat.mul_le_mul_right y.divisors.card he
    dsimp [p] at heb; omega
  refine search_sound p hp.two_le hv 10 _ _ _ y ?_ hy hbound rfl ?_ hl h2
  · rw [pm_eq hp]
    unfold M
    rw [moment_eq (pow_pos hp.pos _).ne',card_pow hp]
    exact Nat.add_pos_right _ (Nat.mul_pos (pow_pos hp.pos _) (by omega))
  · change pm p e * M y = p^e * ((e+1)*y.divisors.card+1) * y
    rw [← hm, hfull,ht,eq]; ring


private def groupTest (lo len : ℕ) (cs : List Certificate) :=
  (List.range' lo len).all fun p =>
    (tips p).all (cs.map Certificate.prime).contains && root p

private theorem cover {lo len : ℕ} {cs : List Certificate} (hc : checkAll cs [] = true)
    (hg : groupTest lo len cs = true) (p : ℕ) (hl : lo ≤ p) (hh : p < lo+len) :
    (∀ q ∈ tips p, Nat.Prime q) ∧ root p = true := by
  have h := List.all_eq_true.mp hg p (List.mem_range'_1.mpr ⟨hl,hh⟩)
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  exact ⟨fun q hq => checkAll_sound cs [] (by simp) hc q (h.1 q hq),h.2⟩

private def cert79 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨103,5,[2,3,17]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨167,5,[2,83]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨191,19,[2,5,19]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨223,3,[2,3,37]⟩,
  ⟨229,6,[2,2,3,19]⟩,
  ⟨79,3,[2,3,13]⟩,
  ⟨317,2,[2,2,79]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨367,6,[2,3,61]⟩,
  ⟨499,7,[2,3,83]⟩,
  ⟨643,11,[2,3,107]⟩,
  ⟨1291,2,[2,3,5,43]⟩,
  ⟨1997,2,[2,2,499]⟩,
  ⟨2281,7,[2,2,2,3,5,19]⟩,
  ⟨3361,22,[2,2,2,2,2,3,5,7]⟩,
  ⟨5281,7,[2,2,2,2,2,3,5,11]⟩,
  ⟨271,6,[2,3,3,3,5]⟩,
  ⟨2749,6,[2,2,3,229]⟩,
  ⟨5805889,7,[2,2,2,2,2,2,3,11,2749]⟩,
  ⟨123631,3,[2,3,5,13,317]⟩,
  ⟨13352149,10,[2,2,3,3,3,123631]⟩,
  ⟨3253,2,[2,2,3,271]⟩,
  ⟨65580481,26,[2,2,2,2,2,2,3,3,5,7,3253]⟩]

private def cert115 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨103,5,[2,3,17]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨127,3,[2,3,3,7]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨139,2,[2,3,23]⟩,
  ⟨167,5,[2,83]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨179,2,[2,89]⟩,
  ⟨211,2,[2,3,5,7]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨227,2,[2,113]⟩,
  ⟨229,6,[2,2,3,19]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨347,2,[2,173]⟩,
  ⟨359,7,[2,179]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨367,6,[2,3,61]⟩,
  ⟨409,21,[2,2,2,3,17]⟩,
  ⟨463,3,[2,3,7,11]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨661,2,[2,2,3,5,11]⟩,
  ⟨719,11,[2,359]⟩,
  ⟨757,2,[2,2,3,3,3,7]⟩,
  ⟨509,2,[2,2,127]⟩,
  ⟨1033,5,[2,2,2,3,43]⟩,
  ⟨1277,2,[2,2,11,29]⟩,
  ⟨1439,7,[2,719]⟩,
  ⟨157,5,[2,2,3,13]⟩,
  ⟨1571,2,[2,5,157]⟩,
  ⟨2393,3,[2,2,2,13,23]⟩,
  ⟨3923,2,[2,37,53]⟩,
  ⟨1039,3,[2,3,173]⟩,
  ⟨4787,2,[2,2393]⟩,
  ⟨5279,7,[2,7,13,29]⟩,
  ⟨5581,6,[2,2,3,3,5,31]⟩,
  ⟨197,2,[2,2,7,7]⟩,
  ⟨10559,23,[2,5279]⟩,
  ⟨11971,10,[2,3,3,5,7,19]⟩,
  ⟨1123,2,[2,3,11,17]⟩,
  ⟨19267,3,[2,3,13,13,19]⟩,
  ⟨21751,3,[2,3,5,5,5,29]⟩,
  ⟨3547,2,[2,3,3,197]⟩,
  ⟨106411,2,[2,3,5,3547]⟩,
  ⟨216577,5,[2,2,2,2,2,2,2,2,2,3,3,47]⟩,
  ⟨81043,5,[2,3,13,1039]⟩,
  ⟨2755463,5,[2,17,81043]⟩,
  ⟨1151,17,[2,5,5,23]⟩,
  ⟨2879803,3,[2,3,3,139,1151]⟩,
  ⟨53244353,3,[2,2,2,2,2,2,7,157,757]⟩,
  ⟨92401,34,[2,2,2,2,3,5,5,7,11]⟩,
  ⟨63017483,2,[2,11,31,92401]⟩,
  ⟨86531,2,[2,5,17,509]⟩,
  ⟨692249,3,[2,2,2,86531]⟩,
  ⟨76147391,13,[2,5,11,692249]⟩,
  ⟨79866529,11,[2,2,2,2,2,3,7,157,757]⟩,
  ⟨4441,21,[2,2,2,3,5,37]⟩,
  ⟨586213,2,[2,2,3,11,4441]⟩,
  ⟨105518341,2,[2,2,3,3,5,586213]⟩,
  ⟨92251,2,[2,3,3,5,5,5,41]⟩,
  ⟨3321037,2,[2,2,3,3,92251]⟩,
  ⟨6569011187,2,[2,23,43,3321037]⟩,
  ⟨1117,2,[2,2,3,3,31]⟩,
  ⟨24935909,2,[2,2,1117,5581]⟩,
  ⟨578114114257,5,[2,2,2,2,3,3,7,23,24935909]⟩,
  ⟨76801,17,[2,2,2,2,2,2,2,2,2,2,3,5,5]⟩,
  ⟨1382419,3,[2,3,3,76801]⟩,
  ⟨1873556527807,3,[2,3,3,17,43,103,1382419]⟩,
  ⟨26107,2,[2,3,19,229]⟩,
  ⟨21407,5,[2,7,11,139]⟩,
  ⟨1198793,6,[2,2,2,7,21407]⟩,
  ⟨4381564439141,3,[2,2,5,7,26107,1198793]⟩,
  ⟨19664461202864809,37,[2,2,2,3,11,17,4381564439141]⟩,
  ⟨4133,2,[2,2,1033]⟩,
  ⟨15308633,3,[2,2,2,463,4133]⟩,
  ⟨4091,2,[2,5,409]⟩,
  ⟨24547,2,[2,3,4091]⟩,
  ⟨4576002647,5,[2,83,1123,24547]⟩,
  ⟨5407,3,[2,3,17,53]⟩,
  ⟨12923,2,[2,7,13,71]⟩,
  ⟨25847,5,[2,12923]⟩,
  ⟨279509459,2,[2,5407,25847]⟩,
  ⟨3354113509,6,[2,2,3,279509459]⟩,
  ⟨234787945631,7,[2,5,7,3354113509]⟩,
  ⟨59737124597292648185414913209393,3,[2,2,2,2,227,15308633,4576002647,234787945631]⟩]

private def cert149 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨127,3,[2,3,3,7]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨139,2,[2,3,23]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨179,2,[2,89]⟩,
  ⟨191,19,[2,5,19]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨229,6,[2,2,3,19]⟩,
  ⟨251,6,[2,5,5,5]⟩,
  ⟨263,5,[2,131]⟩,
  ⟨67,2,[2,3,11]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨293,2,[2,2,73]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨349,2,[2,2,3,29]⟩,
  ⟨401,3,[2,2,2,2,5,5]⟩,
  ⟨443,2,[2,13,17]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨491,2,[2,5,7,7]⟩,
  ⟨503,5,[2,251]⟩,
  ⟨601,7,[2,2,2,3,5,5]⟩,
  ⟨617,3,[2,2,2,7,11]⟩,
  ⟨673,5,[2,2,2,2,2,3,7]⟩,
  ⟨743,5,[2,7,53]⟩,
  ⟨821,2,[2,2,5,41]⟩,
  ⟨947,2,[2,11,43]⟩,
  ⟨983,5,[2,491]⟩,
  ⟨1153,5,[2,2,2,2,2,2,2,3,3]⟩,
  ⟨149,2,[2,2,37]⟩,
  ⟨1487,5,[2,743]⟩,
  ⟨1489,14,[2,2,2,2,3,31]⟩,
  ⟨157,5,[2,2,3,13]⟩,
  ⟨137,3,[2,2,2,17]⟩,
  ⟨3041,3,[2,2,2,2,2,5,19]⟩,
  ⟨4297,5,[2,2,2,3,179]⟩,
  ⟨283,3,[2,3,47]⟩,
  ⟨8923,2,[2,3,1487]⟩,
  ⟨25873,10,[2,2,2,2,3,7,7,11]⟩,
  ⟨779101,2,[2,2,3,5,5,7,7,53]⟩,
  ⟨2139757,2,[2,2,3,17,17,617]⟩,
  ⟨590572933,2,[2,2,3,23,2139757]⟩,
  ⟨2521,17,[2,2,2,3,3,5,7]⟩,
  ⟨30253,2,[2,2,3,2521]⟩,
  ⟨825906901,11,[2,2,3,5,5,7,13,30253]⟩,
  ⟨21683,2,[2,37,293]⟩,
  ⟨41024237,2,[2,2,11,43,21683]⟩,
  ⟨8902587622897,5,[2,2,2,2,3,3,11,137,41024237]⟩,
  ⟨1303,6,[2,3,7,31]⟩,
  ⟨5276833,5,[2,2,2,2,2,3,11,19,263]⟩,
  ⟨57116440393,7,[2,2,2,3,11,41,5276833]⟩,
  ⟨157180788509350849,14,[2,2,2,2,2,2,3,11,1303,57116440393]⟩,
  ⟨33825601,7,[2,2,2,2,2,2,3,3,3,3,3,3,5,5,29]⟩,
  ⟨744163223,5,[2,11,33825601]⟩,
  ⟨398871487529,3,[2,2,2,67,744163223]⟩,
  ⟨797742975059,2,[2,398871487529]⟩,
  ⟨14359373551063,3,[2,3,3,797742975059]⟩,
  ⟨86560917171794057467,2,[2,3,3,3,3,127,293,14359373551063]⟩,
  ⟨53569,19,[2,2,2,2,2,2,3,3,3,31]⟩,
  ⟨86599,3,[2,3,3,17,283]⟩,
  ⟨102058480283,2,[2,11,53569,86599]⟩,
  ⟨2807016441703633,5,[2,2,2,2,3,3,191,102058480283]⟩,
  ⟨196491150919254311,7,[2,5,7,2807016441703633]⟩,
  ⟨206708690767055535173,2,[2,2,263,196491150919254311]⟩,
  ⟨3019,2,[2,3,503]⟩,
  ⟨2927,5,[2,7,11,19]⟩,
  ⟨23417,3,[2,2,2,2927]⟩,
  ⟨2659,2,[2,3,443]⟩,
  ⟨297809,3,[2,2,2,2,7,2659]⟩,
  ⟨95298881,6,[2,2,2,2,2,2,5,297809]⟩,
  ⟨190597763,2,[2,95298881]⟩,
  ⟨60407435754889924251403,2,[2,3,3,263,947,3019,23417,190597763]⟩,
  ⟨480107,2,[2,11,139,157]⟩,
  ⟨18244067,2,[2,19,480107]⟩,
  ⟨24631,3,[2,3,5,821]⟩,
  ⟨1034503,5,[2,3,7,24631]⟩,
  ⟨2898677407,6,[2,3,467,1034503]⟩,
  ⟨28986774071,26,[2,5,2898677407]⟩,
  ⟨3478412888521,11,[2,2,2,3,5,28986774071]⟩,
  ⟨5778784727260815889,14,[2,2,2,2,3,3,83,139,3478412888521]⟩,
  ⟨251341629210651754903736062193,3,[2,2,2,2,149,18244067,5778784727260815889]⟩]

private def cert173 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨127,3,[2,3,3,7]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨191,19,[2,5,19]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨227,2,[2,113]⟩,
  ⟨241,7,[2,2,2,2,3,5]⟩,
  ⟨251,6,[2,5,5,5]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨293,2,[2,2,73]⟩,
  ⟨307,5,[2,3,3,17]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨331,3,[2,3,5,11]⟩,
  ⟨347,2,[2,173]⟩,
  ⟨383,5,[2,191]⟩,
  ⟨419,2,[2,11,19]⟩,
  ⟨433,5,[2,2,2,2,3,3,3]⟩,
  ⟨443,2,[2,13,17]⟩,
  ⟨239,7,[2,7,17]⟩,
  ⟨547,2,[2,3,7,13]⟩,
  ⟨587,2,[2,293]⟩,
  ⟨641,3,[2,2,2,2,2,2,2,5]⟩,
  ⟨163,2,[2,3,3,3,3]⟩,
  ⟨653,2,[2,2,163]⟩,
  ⟨701,2,[2,2,5,5,7]⟩,
  ⟨787,2,[2,3,131]⟩,
  ⟨151,6,[2,3,5,5]⟩,
  ⟨509,2,[2,2,127]⟩,
  ⟨1021,10,[2,2,3,5,17]⟩,
  ⟨109,6,[2,2,3,3,3]⟩,
  ⟨1201,11,[2,2,2,2,3,5,5]⟩,
  ⟨1297,10,[2,2,2,2,3,3,3,3]⟩,
  ⟨157,5,[2,2,3,13]⟩,
  ⟨2417,3,[2,2,2,2,151]⟩,
  ⟨2593,7,[2,2,2,2,2,3,3,3,3]⟩,
  ⟨3851,2,[2,5,5,7,11]⟩,
  ⟨7703,5,[2,3851]⟩,
  ⟨81097,5,[2,2,2,3,31,109]⟩,
  ⟨137131,3,[2,3,5,7,653]⟩,
  ⟨788071,3,[2,3,5,109,241]⟩,
  ⟨2712971,2,[2,5,13,41,509]⟩,
  ⟨5425943,5,[2,2712971]⟩,
  ⟨33926887,3,[2,3,3,7,23,23,509]⟩,
  ⟨339268871,13,[2,5,33926887]⟩,
  ⟨1182320609,3,[2,2,2,2,2,7,7,41,53,347]⟩,
  ⟨612109,2,[2,2,3,3,7,7,347]⟩,
  ⟨142009289,3,[2,2,2,29,612109]⟩,
  ⟨2840185781,3,[2,2,5,142009289]⟩,
  ⟨5680371563,2,[2,2840185781]⟩,
  ⟨1087451,7,[2,5,5,7,13,239]⟩,
  ⟨24219708673,5,[2,2,2,2,2,2,2,2,3,29,1087451]⟩,
  ⟨1148701,6,[2,2,3,5,5,7,547]⟩,
  ⟨79582005281,19,[2,2,2,2,2,5,433,1148701]⟩,
  ⟨10186496675969,3,[2,2,2,2,2,2,2,79582005281]⟩,
  ⟨119611,2,[2,3,3,3,5,443]⟩,
  ⟨8525632859,2,[2,157,227,119611]⟩,
  ⟨68205062873,3,[2,2,2,8525632859]⟩,
  ⟨4575619,2,[2,3,3,17,19,787]⟩,
  ⟨1999,3,[2,3,3,3,37]⟩,
  ⟨2802599,7,[2,701,1999]⟩,
  ⟨7185863837,2,[2,2,641,2802599]⟩,
  ⟨1972786506239406181,6,[2,2,3,5,4575619,7185863837]⟩,
  ⟨269108055386129410730579636027,2,[2,68205062873,1972786506239406181]⟩,
  ⟨1993,5,[2,2,2,3,83]⟩,
  ⟨20402667853,2,[2,2,3,7,47,1993,2593]⟩,
  ⟨220663,5,[2,3,3,13,23,41]⟩,
  ⟨882653,2,[2,2,220663]⟩,
  ⟨196330272097,5,[2,2,2,2,2,3,7,331,882653]⟩,
  ⟨352498197135410022201209,3,[2,2,2,11,20402667853,196330272097]⟩,
  ⟨24743766047126846088823634286961,19,[2,2,2,2,3,5,7,7,47,127,352498197135410022201209]⟩]

private def cert190 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨179,2,[2,89]⟩,
  ⟨199,3,[2,3,3,11]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨223,3,[2,3,37]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨227,2,[2,113]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨311,17,[2,5,31]⟩,
  ⟨79,3,[2,3,13]⟩,
  ⟨359,7,[2,179]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨647,5,[2,17,19]⟩,
  ⟨719,11,[2,359]⟩,
  ⟨797,2,[2,2,199]⟩,
  ⟨881,3,[2,2,2,2,5,11]⟩,
  ⟨1439,7,[2,719]⟩,
  ⟨1481,3,[2,2,2,5,37]⟩,
  ⟨2539,2,[2,3,3,3,47]⟩,
  ⟨2879,7,[2,1439]⟩,
  ⟨197,2,[2,2,7,7]⟩,
  ⟨9007,3,[2,3,19,79]⟩,
  ⟨1134883,2,[2,3,3,7,9007]⟩,
  ⟨24145770708001,7,[2,2,2,2,2,3,3,3,5,5,5,197,1134883]⟩,
  ⟨6841,22,[2,2,2,3,3,5,19]⟩,
  ⟨1867,2,[2,3,311]⟩,
  ⟨2647,3,[2,3,3,3,7,7]⟩,
  ⟨10589,2,[2,2,2647]⟩,
  ⟨22374118403621,2,[2,2,5,71,797,1867,10589]⟩,
  ⟨44748236807243,2,[2,22374118403621]⟩,
  ⟨128718467849545940154241,11,[2,2,2,2,2,2,2,3,3,5,73,6841,44748236807243]⟩]

private def cert194 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨179,2,[2,89]⟩,
  ⟨191,19,[2,5,19]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨227,2,[2,113]⟩,
  ⟨277,5,[2,2,3,23]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨347,2,[2,173]⟩,
  ⟨383,5,[2,191]⟩,
  ⟨419,2,[2,11,19]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨569,3,[2,2,2,71]⟩,
  ⟨1021,10,[2,2,3,5,17]⟩,
  ⟨137,3,[2,2,2,17]⟩,
  ⟨7019,2,[2,11,11,29]⟩,
  ⟨19181,2,[2,2,5,7,137]⟩,
  ⟨20399,7,[2,7,31,47]⟩,
  ⟨28771,2,[2,3,5,7,137]⟩,
  ⟨2083,2,[2,3,347]⟩,
  ⟨45827,2,[2,11,2083]⟩,
  ⟨6803,2,[2,19,179]⟩,
  ⟨1043471353,5,[2,2,2,3,7,11,83,6803]⟩,
  ⟨85347608904577,5,[2,2,2,2,2,2,2,3,3,71,1043471353]⟩]

private def cert202 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨103,5,[2,3,17]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨241,7,[2,2,2,2,3,5]⟩,
  ⟨3853,2,[2,2,3,3,107]⟩,
  ⟨46237,2,[2,2,3,3853]⟩,
  ⟨58411,2,[2,3,3,5,11,59]⟩,
  ⟨1447,3,[2,3,241]⟩,
  ⟨2267,2,[2,11,103]⟩,
  ⟨2624279201,3,[2,2,2,2,2,5,5,1447,2267]⟩]

private def cert224 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨223,3,[2,3,37]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨67,2,[2,3,11]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨79,3,[2,3,13]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨97,5,[2,2,2,2,2,3]⟩,
  ⟨401,3,[2,2,2,2,5,5]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨101,2,[2,2,5,5]⟩,
  ⟨109,6,[2,2,3,3,3]⟩,
  ⟨1747,2,[2,3,3,97]⟩,
  ⟨1783,10,[2,3,3,3,3,11]⟩,
  ⟨4003,2,[2,3,23,29]⟩,
  ⟨7309,6,[2,2,3,3,7,29]⟩,
  ⟨133417,5,[2,2,2,3,3,17,109]⟩,
  ⟨4536179,2,[2,17,133417]⟩,
  ⟨9072359,7,[2,4536179]⟩,
  ⟨2677,2,[2,2,3,223]⟩,
  ⟨517881713,3,[2,2,2,2,107,113,2677]⟩,
  ⟨1667,2,[2,7,7,17]⟩,
  ⟨10253,2,[2,2,11,233]⟩,
  ⟨166905836755787,2,[2,29,101,1667,1667,10253]⟩,
  ⟨311711,7,[2,5,7,61,73]⟩,
  ⟨623423,5,[2,311711]⟩,
  ⟨112216141,10,[2,2,3,3,5,623423]⟩,
  ⟨748389643234381,6,[2,2,3,3,5,7,67,79,112216141]⟩]

private def cert232 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨227,2,[2,113]⟩,
  ⟨277,5,[2,2,3,23]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨367,6,[2,3,61]⟩,
  ⟨401,3,[2,2,2,2,5,5]⟩,
  ⟨409,21,[2,2,2,3,17]⟩,
  ⟨443,2,[2,13,17]⟩,
  ⟨463,3,[2,3,7,11]⟩,
  ⟨521,3,[2,2,2,5,13]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨577,5,[2,2,2,2,2,2,3,3]⟩,
  ⟨193,5,[2,2,2,2,2,2,3]⟩,
  ⟨1033,5,[2,2,2,3,43]⟩,
  ⟨109,6,[2,2,3,3,3]⟩,
  ⟨1091,2,[2,5,109]⟩,
  ⟨1153,5,[2,2,2,2,2,2,2,3,3]⟩,
  ⟨3209,3,[2,2,2,401]⟩,
  ⟨1039,3,[2,3,173]⟩,
  ⟨4241,3,[2,2,2,2,5,53]⟩,
  ⟨379,2,[2,3,3,3,7]⟩,
  ⟨4549,6,[2,2,3,379]⟩,
  ⟨6421,6,[2,2,3,5,107]⟩,
  ⟨1123,2,[2,3,11,17]⟩,
  ⟨77521,7,[2,2,2,2,3,5,17,19]⟩,
  ⟨24223,3,[2,3,11,367]⟩,
  ⟨96893,2,[2,2,24223]⟩,
  ⟨81043,5,[2,3,13,1039]⟩,
  ⟨2755463,5,[2,17,81043]⟩,
  ⟨16067,2,[2,29,277]⟩,
  ⟨6201863,5,[2,193,16067]⟩,
  ⟨6547,2,[2,3,1091]⟩,
  ⟨549949,2,[2,2,3,7,6547]⟩,
  ⟨253325774113471,3,[2,3,3,5,23,193,1153,549949]⟩,
  ⟨4133,2,[2,2,1033]⟩,
  ⟨15308633,3,[2,2,2,463,4133]⟩,
  ⟨4091,2,[2,5,409]⟩,
  ⟨24547,2,[2,3,4091]⟩,
  ⟨4576002647,5,[2,83,1123,24547]⟩,
  ⟨5407,3,[2,3,17,53]⟩,
  ⟨12923,2,[2,7,13,71]⟩,
  ⟨25847,5,[2,12923]⟩,
  ⟨279509459,2,[2,5407,25847]⟩,
  ⟨3354113509,6,[2,2,3,279509459]⟩,
  ⟨234787945631,7,[2,5,7,3354113509]⟩,
  ⟨59737124597292648185414913209393,3,[2,2,2,2,227,15308633,4576002647,234787945631]⟩]

private def cert238 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨227,2,[2,113]⟩,
  ⟨229,6,[2,2,3,19]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨349,2,[2,2,3,29]⟩,
  ⟨397,5,[2,2,3,3,11]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨491,2,[2,5,7,7]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨577,5,[2,2,2,2,2,2,3,3]⟩,
  ⟨101,2,[2,2,5,5]⟩,
  ⟨691,3,[2,3,5,23]⟩,
  ⟨727,5,[2,3,11,11]⟩,
  ⟨853,2,[2,2,3,71]⟩,
  ⟨983,5,[2,491]⟩,
  ⟨1201,11,[2,2,2,2,3,5,5]⟩,
  ⟨1693,2,[2,2,3,3,47]⟩,
  ⟨6869,2,[2,2,17,101]⟩,
  ⟨7193,3,[2,2,2,29,31]⟩,
  ⟨81667,3,[2,3,3,13,349]⟩,
  ⟨7083499,3,[2,3,983,1201]⟩,
  ⟨16141063,3,[2,3,7,227,1693]⟩,
  ⟨645642521,3,[2,2,2,5,16141063]⟩,
  ⟨20611,2,[2,3,3,5,229]⟩,
  ⟨4929079429,6,[2,2,3,3,7,13,73,20611]⟩,
  ⟨4363,2,[2,3,727]⟩,
  ⟨56299,10,[2,3,11,853]⟩,
  ⟨35933,2,[2,2,13,691]⟩,
  ⟨71867,2,[2,35933]⟩,
  ⟨6468031,21,[2,3,3,5,71867]⟩,
  ⟨78478332842421863213,2,[2,2,53,233,4363,56299,6468031]⟩]

private def cert249 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨67,2,[2,3,11]⟩,
  ⟨269,2,[2,2,67]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨463,3,[2,3,7,11]⟩,
  ⟨239,7,[2,7,17]⟩,
  ⟨479,13,[2,239]⟩,
  ⟨521,3,[2,2,2,5,13]⟩,
  ⟨929,3,[2,2,2,2,2,29]⟩,
  ⟨1429,6,[2,2,3,7,17]⟩,
  ⟨2113,5,[2,2,2,2,2,2,3,11]⟩,
  ⟨2341,7,[2,2,3,3,5,13]⟩,
  ⟨2441,6,[2,2,2,5,61]⟩,
  ⟨3701,2,[2,2,5,5,37]⟩,
  ⟨5557,2,[2,2,3,463]⟩,
  ⟨9439,22,[2,3,11,11,13]⟩,
  ⟨23957,2,[2,2,53,113]⟩,
  ⟨1051601,6,[2,2,2,2,5,5,11,239]⟩,
  ⟨631,3,[2,3,3,5,7]⟩,
  ⟨584300953,7,[2,2,2,3,3,3,3,631,1429]⟩]

private def cert256 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨251,6,[2,5,5,5]⟩,
  ⟨277,5,[2,2,3,23]⟩,
  ⟨307,5,[2,3,3,17]⟩,
  ⟨503,5,[2,251]⟩,
  ⟨521,3,[2,2,2,5,13]⟩,
  ⟨2141,2,[2,2,5,107]⟩,
  ⟨181,2,[2,2,3,3,5]⟩,
  ⟨4283,2,[2,2141]⟩,
  ⟨4987,2,[2,3,3,277]⟩,
  ⟨10499,2,[2,29,181]⟩,
  ⟨12281,3,[2,2,2,5,307]⟩,
  ⟨51361,37,[2,2,2,2,2,3,5,107]⟩,
  ⟨50461155281,3,[2,2,2,2,5,12281,51361]⟩]

private def cert274 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨103,5,[2,3,17]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨127,3,[2,3,3,7]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨139,2,[2,3,23]⟩,
  ⟨167,5,[2,83]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨179,2,[2,89]⟩,
  ⟨191,19,[2,5,19]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨251,6,[2,5,5,5]⟩,
  ⟨257,3,[2,2,2,2,2,2,2,2]⟩,
  ⟨263,5,[2,131]⟩,
  ⟨67,2,[2,3,11]⟩,
  ⟨269,2,[2,2,67]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨293,2,[2,2,73]⟩,
  ⟨307,5,[2,3,3,17]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨349,2,[2,2,3,29]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨97,5,[2,2,2,2,2,3]⟩,
  ⟨409,21,[2,2,2,3,17]⟩,
  ⟨419,2,[2,11,19]⟩,
  ⟨443,2,[2,13,17]⟩,
  ⟨461,2,[2,2,5,23]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨491,2,[2,5,7,7]⟩,
  ⟨499,7,[2,3,83]⟩,
  ⟨503,5,[2,251]⟩,
  ⟨557,2,[2,2,139]⟩,
  ⟨593,3,[2,2,2,2,37]⟩,
  ⟨751,3,[2,3,5,5,5]⟩,
  ⟨821,2,[2,2,5,41]⟩,
  ⟨151,6,[2,3,5,5]⟩,
  ⟨947,2,[2,11,43]⟩,
  ⟨977,3,[2,2,2,2,61]⟩,
  ⟨983,5,[2,491]⟩,
  ⟨1013,3,[2,2,11,23]⟩,
  ⟨1051,7,[2,3,5,5,7]⟩,
  ⟨1063,3,[2,3,3,59]⟩,
  ⟨1229,2,[2,2,307]⟩,
  ⟨1433,3,[2,2,2,179]⟩,
  ⟨2179,7,[2,3,3,11,11]⟩,
  ⟨2803,2,[2,3,467]⟩,
  ⟨1559,19,[2,19,41]⟩,
  ⟨3119,7,[2,1559]⟩,
  ⟨3709,2,[2,2,3,3,103]⟩,
  ⟨1039,3,[2,3,173]⟩,
  ⟨4157,2,[2,2,1039]⟩,
  ⟨5843,2,[2,23,127]⟩,
  ⟨6079,17,[2,3,1013]⟩,
  ⟨283,3,[2,3,47]⟩,
  ⟨8537,3,[2,2,2,11,97]⟩,
  ⟨2767,3,[2,3,461]⟩,
  ⟨11069,2,[2,2,2767]⟩,
  ⟨19913,3,[2,2,2,19,131]⟩,
  ⟨47137,5,[2,2,2,2,2,3,491]⟩,
  ⟨68389,2,[2,2,3,41,139]⟩,
  ⟨46703,5,[2,19,1229]⟩,
  ⟨280219,10,[2,3,46703]⟩,
  ⟨8101,6,[2,2,3,3,3,3,5,5]⟩,
  ⟨583273,5,[2,2,2,3,3,8101]⟩,
  ⟨9332369,3,[2,2,2,2,583273]⟩,
  ⟨13001,3,[2,2,2,5,5,5,13]⟩,
  ⟨383867527,7,[2,3,7,19,37,13001]⟩,
  ⟨1354937,3,[2,2,2,11,89,173]⟩,
  ⟨2498503829,2,[2,2,461,1354937]⟩,
  ⟨29347,3,[2,3,67,73]⟩,
  ⟨1056493,5,[2,2,3,3,29347]⟩,
  ⟨8253323317,6,[2,2,3,3,7,31,1056493]⟩,
  ⟨4253,2,[2,2,1063]⟩,
  ⟨26093941261,2,[2,2,3,5,293,349,4253]⟩,
  ⟨24943,5,[2,3,4157]⟩,
  ⟨8330963,2,[2,167,24943]⟩,
  ⟨214805549993,3,[2,2,2,11,293,8330963]⟩,
  ⟨429611099987,2,[2,214805549993]⟩,
  ⟨92413,2,[2,2,3,3,17,151]⟩,
  ⟨112142033,3,[2,2,2,2,821,8537]⟩,
  ⟨248721160695097,7,[2,2,2,3,92413,112142033]⟩,
  ⟨53569,19,[2,2,2,2,2,2,3,3,3,31]⟩,
  ⟨86599,3,[2,3,3,17,283]⟩,
  ⟨102058480283,2,[2,11,53569,86599]⟩,
  ⟨2807016441703633,5,[2,2,2,2,3,3,191,102058480283]⟩,
  ⟨196491150919254311,7,[2,5,7,2807016441703633]⟩,
  ⟨206708690767055535173,2,[2,2,263,196491150919254311]⟩,
  ⟨3019,2,[2,3,503]⟩,
  ⟨2927,5,[2,7,11,19]⟩,
  ⟨23417,3,[2,2,2,2927]⟩,
  ⟨2659,2,[2,3,443]⟩,
  ⟨297809,3,[2,2,2,2,7,2659]⟩,
  ⟨95298881,6,[2,2,2,2,2,2,5,297809]⟩,
  ⟨190597763,2,[2,95298881]⟩,
  ⟨60407435754889924251403,2,[2,3,3,263,947,3019,23417,190597763]⟩,
  ⟨144451,2,[2,3,3,3,5,5,107]⟩,
  ⟨10529,3,[2,2,2,2,2,7,47]⟩,
  ⟨138561641,6,[2,2,2,5,7,47,10529]⟩,
  ⟨7522901,2,[2,2,5,5,7,11,977]⟩,
  ⟨17603588341,7,[2,2,3,3,5,13,7522901]⟩,
  ⟨14635092528104565487,3,[2,3,138561641,17603588341]⟩,
  ⟨542512058959614745217387126772353,3,[2,2,2,2,2,2,2,29,257,269,144451,14635092528104565487]⟩]

private def cert287 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨103,5,[2,3,17]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨547,2,[2,3,7,13]⟩,
  ⟨281,3,[2,2,2,5,7]⟩,
  ⟨563,2,[2,281]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨569,3,[2,2,2,71]⟩,
  ⟨601,7,[2,2,2,3,5,5]⟩,
  ⟨691,3,[2,3,5,23]⟩,
  ⟨733,6,[2,2,3,61]⟩,
  ⟨821,2,[2,2,5,41]⟩,
  ⟨827,2,[2,7,59]⟩,
  ⟨151,6,[2,3,5,5]⟩,
  ⟨947,2,[2,11,43]⟩,
  ⟨1291,2,[2,3,5,43]⟩,
  ⟨1933,5,[2,2,3,7,23]⟩,
  ⟨619,2,[2,3,103]⟩,
  ⟨2477,2,[2,2,619]⟩,
  ⟨1511,11,[2,5,151]⟩,
  ⟨3511,7,[2,3,3,3,5,13]⟩,
  ⟨82531,3,[2,3,3,5,7,131]⟩,
  ⟨28403,5,[2,11,1291]⟩,
  ⟨681673,5,[2,2,2,3,28403]⟩,
  ⟨299179,2,[2,3,3,11,1511]⟩,
  ⟨412268663,5,[2,13,53,299179]⟩,
  ⟨8245373261,3,[2,2,5,412268663]⟩,
  ⟨20879,11,[2,11,13,73]⟩,
  ⟨417581,2,[2,2,5,20879]⟩,
  ⟨167687167009,7,[2,2,2,2,2,3,47,89,417581]⟩,
  ⟨32191,6,[2,3,5,29,37]⟩,
  ⟨193147,2,[2,3,32191]⟩,
  ⟨2053201,7,[2,2,2,2,3,5,5,29,59]⟩,
  ⟨33311847537949,2,[2,2,3,7,193147,2053201]⟩,
  ⟨12959,7,[2,11,19,31]⟩,
  ⟨25919,11,[2,12959]⟩,
  ⟨18350653,2,[2,2,3,59,25919]⟩,
  ⟨7151,7,[2,5,5,11,13]⟩,
  ⟨14303,5,[2,7151]⟩,
  ⟨32610841,22,[2,2,2,3,5,19,14303]⟩,
  ⟨63433604086292339,2,[2,53,18350653,32610841]⟩]

private def cert300 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨199,3,[2,3,3,11]⟩,
  ⟨263,5,[2,131]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨293,2,[2,2,73]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨373,2,[2,2,3,31]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨587,2,[2,293]⟩,
  ⟨787,2,[2,3,131]⟩,
  ⟨3137,3,[2,2,2,2,2,2,7,7]⟩,
  ⟨2699,2,[2,19,71]⟩,
  ⟨5399,7,[2,2699]⟩,
  ⟨283,3,[2,3,47]⟩,
  ⟨6793,10,[2,2,2,3,283]⟩,
  ⟨630433,5,[2,2,2,2,2,3,3,11,199]⟩,
  ⟨227696459,2,[2,11,23,29,59,263]⟩,
  ⟨1131450572953163,2,[2,7,11,41,787,227696459]⟩]

private def cert316 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨167,5,[2,83]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨251,6,[2,5,5,5]⟩,
  ⟨257,3,[2,2,2,2,2,2,2,2]⟩,
  ⟨263,5,[2,131]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨313,10,[2,2,2,3,13]⟩,
  ⟨347,2,[2,173]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨367,6,[2,3,61]⟩,
  ⟨373,2,[2,2,3,31]⟩,
  ⟨409,21,[2,2,2,3,17]⟩,
  ⟨431,7,[2,5,43]⟩,
  ⟨439,15,[2,3,73]⟩,
  ⟨491,2,[2,5,7,7]⟩,
  ⟨281,3,[2,2,2,5,7]⟩,
  ⟨563,2,[2,281]⟩,
  ⟨647,5,[2,17,19]⟩,
  ⟨811,3,[2,3,3,3,3,5]⟩,
  ⟨151,6,[2,3,5,5]⟩,
  ⟨983,5,[2,491]⟩,
  ⟨991,6,[2,3,3,5,11]⟩,
  ⟨109,6,[2,2,3,3,3]⟩,
  ⟨1249,7,[2,2,2,2,2,3,13]⟩,
  ⟨1579,3,[2,3,263]⟩,
  ⟨1693,2,[2,2,3,3,47]⟩,
  ⟨2777,3,[2,2,2,347]⟩,
  ⟨3257,3,[2,2,2,11,37]⟩,
  ⟨181,2,[2,2,3,3,5]⟩,
  ⟨3259,3,[2,3,3,181]⟩,
  ⟨4561,11,[2,2,2,2,3,5,19]⟩,
  ⟨7019,2,[2,11,11,29]⟩,
  ⟨1123,2,[2,3,11,17]⟩,
  ⟨13477,2,[2,2,3,1123]⟩,
  ⟨37061,2,[2,2,5,17,109]⟩,
  ⟨57427,2,[2,3,17,563]⟩,
  ⟨20899,2,[2,3,3,3,3,3,43]⟩,
  ⟨208991,17,[2,5,20899]⟩,
  ⟨189485819,2,[2,109,313,2777]⟩,
  ⟨1637,2,[2,2,409]⟩,
  ⟨207104040061,11,[2,2,3,5,647,1637,3259]⟩,
  ⟨13738712731,7,[2,3,5,373,983,1249]⟩,
  ⟨13921,7,[2,2,2,2,2,3,5,29]⟩,
  ⟨40829,2,[2,2,59,173]⟩,
  ⟨326633,3,[2,2,2,40829]⟩,
  ⟨245541131623,3,[2,3,3,3,13921,326633]⟩,
  ⟨33734190710130567924131,6,[2,5,13738712731,245541131623]⟩,
  ⟨67468381420261135848263,5,[2,33734190710130567924131]⟩,
  ⟨2105823120889190572095984757,2,[2,2,3,3,3,17,17,67468381420261135848263]⟩,
  ⟨261122066990259630939902109869,2,[2,2,31,2105823120889190572095984757]⟩,
  ⟨1543,5,[2,3,257]⟩,
  ⟨685093,5,[2,2,3,37,1543]⟩,
  ⟨4519,3,[2,3,3,251]⟩,
  ⟨6144547567,10,[2,3,23,59,167,4519]⟩,
  ⟨1032841,7,[2,2,2,3,3,5,19,151]⟩,
  ⟨1721,3,[2,2,2,5,43]⟩,
  ⟨96377,3,[2,2,2,7,1721]⟩,
  ⟨7710161,3,[2,2,2,2,5,96377]⟩,
  ⟨51284105359262441,3,[2,2,2,5,7,23,1032841,7710161]⟩,
  ⟨1295309273607968370700398258494227,2,[2,3,685093,6144547567,51284105359262441]⟩]

private def cert332 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨199,3,[2,3,3,11]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨79,3,[2,3,13]⟩,
  ⟨317,2,[2,2,79]⟩,
  ⟨331,3,[2,3,5,11]⟩,
  ⟨337,10,[2,2,2,2,3,7]⟩,
  ⟨347,2,[2,173]⟩,
  ⟨353,3,[2,2,2,2,2,11]⟩,
  ⟨281,3,[2,2,2,5,7]⟩,
  ⟨563,2,[2,281]⟩,
  ⟨599,7,[2,13,23]⟩,
  ⟨641,3,[2,2,2,2,2,2,2,5]⟩,
  ⟨661,2,[2,2,3,5,11]⟩,
  ⟨797,2,[2,2,199]⟩,
  ⟨821,2,[2,2,5,41]⟩,
  ⟨1013,3,[2,2,11,23]⟩,
  ⟨1291,2,[2,3,5,43]⟩,
  ⟨1871,14,[2,5,11,17]⟩,
  ⟨2027,2,[2,1013]⟩,
  ⟨2141,2,[2,2,5,107]⟩,
  ⟨1499,2,[2,7,107]⟩,
  ⟨5581,6,[2,2,3,3,5,31]⟩,
  ⟨6571,3,[2,3,3,5,73]⟩,
  ⟨16217,3,[2,2,2,2027]⟩,
  ⟨2083,2,[2,3,347]⟩,
  ⟨72547,2,[2,3,107,113]⟩,
  ⟨151051,3,[2,3,5,5,19,53]⟩,
  ⟨4471171,11,[2,3,5,11,17,797]⟩,
  ⟨160962157,2,[2,2,3,3,4471171]⟩,
  ⟨12911,23,[2,5,1291]⟩,
  ⟨18826432871,7,[2,5,7,37,563,12911]⟩,
  ⟨37652865743,5,[2,18826432871]⟩,
  ⟨725799727597058927,5,[2,7,661,2083,37652865743]⟩,
  ⟨920314054593070719437,2,[2,2,317,725799727597058927]⟩,
  ⟨11969,3,[2,2,2,2,2,2,11,17]⟩,
  ⟨179415311,11,[2,5,1499,11969]⟩,
  ⟨234809,3,[2,2,2,7,7,599]⟩,
  ⟨2817709,2,[2,2,3,234809]⟩,
  ⟨14051,2,[2,5,5,281]⟩,
  ⟨141241,19,[2,2,2,3,5,11,107]⟩,
  ⟨150212655155791,6,[2,3,3,5,29,29,14051,141241]⟩,
  ⟨1493245581621988783545433,10,[2,2,2,3,3,7,7,2817709,150212655155791]⟩,
  ⟨535822240852170004076631088649327,5,[2,179415311,1493245581621988783545433]⟩]

private def cert346 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨3,2,[2]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨373,2,[2,2,3,31]⟩,
  ⟨1493,2,[2,2,373]⟩]

private def cert348 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨347,2,[2,173]⟩,
  ⟨97,5,[2,2,2,2,2,3]⟩,
  ⟨401,3,[2,2,2,2,5,5]⟩,
  ⟨239,7,[2,7,17]⟩,
  ⟨919,7,[2,3,3,3,17]⟩,
  ⟨1171,2,[2,3,3,5,13]⟩,
  ⟨149,2,[2,2,37]⟩,
  ⟨1553,3,[2,2,2,2,97]⟩,
  ⟨2549,2,[2,2,7,7,13]⟩,
  ⟨2683,2,[2,3,3,149]⟩,
  ⟨3299,2,[2,17,97]⟩,
  ⟨6599,13,[2,3299]⟩,
  ⟨7481,6,[2,2,2,5,11,17]⟩,
  ⟨16451,7,[2,5,5,7,47]⟩,
  ⟨612109,2,[2,2,3,3,7,7,347]⟩,
  ⟨142009289,3,[2,2,2,29,612109]⟩,
  ⟨2840185781,3,[2,2,5,142009289]⟩,
  ⟨5680371563,2,[2,2840185781]⟩,
  ⟨1087451,7,[2,5,5,7,13,239]⟩,
  ⟨24219708673,5,[2,2,2,2,2,2,2,2,3,29,1087451]⟩,
  ⟨161599,6,[2,3,23,1171]⟩,
  ⟨10342337,3,[2,2,2,2,2,2,161599]⟩,
  ⟨122201,3,[2,2,2,5,5,13,47]⟩,
  ⟨977609,3,[2,2,2,122201]⟩,
  ⟨13686527,5,[2,7,977609]⟩,
  ⟨10733,2,[2,2,2683]⟩,
  ⟨64399,3,[2,3,10733]⟩,
  ⟨643991,17,[2,5,64399]⟩,
  ⟨7083901001,3,[2,2,2,5,5,5,11,643991]⟩,
  ⟨8957192457921032705423,5,[2,7,6599,13686527,7083901001]⟩,
  ⟨689895969905572117833965614053007201,21,[2,2,2,2,2,3,5,5,29,107,10342337,8957192457921032705423]⟩]

private def cert350 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨293,2,[2,2,73]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨347,2,[2,173]⟩,
  ⟨97,5,[2,2,2,2,2,3]⟩,
  ⟨443,2,[2,13,17]⟩,
  ⟨281,3,[2,2,2,5,7]⟩,
  ⟨563,2,[2,281]⟩,
  ⟨1601,3,[2,2,2,2,2,2,5,5]⟩,
  ⟨2003,5,[2,7,11,13]⟩,
  ⟨6581,14,[2,2,5,7,47]⟩,
  ⟨1324361,3,[2,2,2,5,113,293]⟩,
  ⟨615806327,5,[2,347,443,2003]⟩,
  ⟨4057,5,[2,2,2,3,13,13]⟩,
  ⟨4568183,5,[2,563,4057]⟩,
  ⟨971,6,[2,5,97]⟩,
  ⟨6451,3,[2,3,5,5,43]⟩,
  ⟨105667,3,[2,3,11,1601]⟩,
  ⟨634003,2,[2,3,105667]⟩,
  ⟨95100451,2,[2,3,5,5,634003]⟩,
  ⟨570602707,2,[2,3,95100451]⟩,
  ⟨2282410829,2,[2,2,570602707]⟩,
  ⟨57616269723274051271,11,[2,5,13,31,971,6451,2282410829]⟩,
  ⟨6079958435472657705753874698301,2,[2,2,3,5,5,7,11,4568183,57616269723274051271]⟩]

private def cert352 : List Certificate := [
]

private def cert358 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨3,2,[2]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨257,3,[2,2,2,2,2,2,2,2]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨367,6,[2,3,61]⟩,
  ⟨401,3,[2,2,2,2,5,5]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨151,6,[2,3,5,5]⟩,
  ⟨907,2,[2,3,151]⟩,
  ⟨149,2,[2,2,37]⟩,
  ⟨2683,2,[2,3,3,149]⟩,
  ⟨2791,6,[2,3,3,5,31]⟩,
  ⟨4733,5,[2,2,7,13,13]⟩,
  ⟨123059,2,[2,13,4733]⟩,
  ⟨246119,11,[2,123059]⟩,
  ⟨23131,3,[2,3,3,5,257]⟩,
  ⟨48575101,10,[2,2,3,5,5,7,23131]⟩]

private def cert360 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨179,2,[2,89]⟩,
  ⟨199,3,[2,3,3,11]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨311,17,[2,5,31]⟩,
  ⟨359,7,[2,179]⟩,
  ⟨521,3,[2,2,2,5,13]⟩,
  ⟨541,2,[2,2,3,3,3,5]⟩,
  ⟨281,3,[2,2,2,5,7]⟩,
  ⟨563,2,[2,281]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨593,3,[2,2,2,2,37]⟩,
  ⟨101,2,[2,2,5,5]⟩,
  ⟨613,2,[2,2,3,3,17]⟩,
  ⟨617,3,[2,2,2,7,11]⟩,
  ⟨163,2,[2,3,3,3,3]⟩,
  ⟨719,11,[2,359]⟩,
  ⟨193,5,[2,2,2,2,2,2,3]⟩,
  ⟨797,2,[2,2,199]⟩,
  ⟨809,3,[2,2,2,101]⟩,
  ⟨881,3,[2,2,2,2,5,11]⟩,
  ⟨1049,3,[2,2,2,131]⟩,
  ⟨1439,7,[2,719]⟩,
  ⟨1787,2,[2,19,47]⟩,
  ⟨1931,2,[2,5,193]⟩,
  ⟨2879,7,[2,1439]⟩,
  ⟨3511,7,[2,3,3,3,5,13]⟩,
  ⟨283,3,[2,3,47]⟩,
  ⟨11393,3,[2,2,2,2,2,2,2,89]⟩,
  ⟨9739,3,[2,3,3,541]⟩,
  ⟨2804833,5,[2,2,2,2,2,3,3,9739]⟩,
  ⟨61706327,5,[2,11,2804833]⟩,
  ⟨18257,5,[2,2,2,2,7,163]⟩,
  ⟨438169,11,[2,2,2,3,18257]⟩,
  ⟨15376226549,2,[2,2,31,283,438169]⟩,
  ⟨1009,11,[2,2,2,2,3,3,7]⟩,
  ⟨20269,2,[2,2,3,3,563]⟩,
  ⟨86102713,5,[2,2,2,3,3,59,20269]⟩,
  ⟨861027131,2,[2,5,86102713]⟩,
  ⟨15637974753223,3,[2,3,3,1009,861027131]⟩,
  ⟨6841,22,[2,2,2,3,3,5,19]⟩,
  ⟨1867,2,[2,3,311]⟩,
  ⟨2647,3,[2,3,3,3,7,7]⟩,
  ⟨10589,2,[2,2,2647]⟩,
  ⟨22374118403621,2,[2,2,5,71,797,1867,10589]⟩,
  ⟨44748236807243,2,[2,22374118403621]⟩,
  ⟨128718467849545940154241,11,[2,2,2,2,2,2,2,3,3,5,73,6841,44748236807243]⟩]

private def cert366 : List Certificate := [
]

private def cert368 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨167,5,[2,83]⟩,
  ⟨257,3,[2,2,2,2,2,2,2,2]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨313,10,[2,2,2,3,13]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨239,7,[2,7,17]⟩,
  ⟨491,2,[2,5,7,7]⟩,
  ⟨281,3,[2,2,2,5,7]⟩,
  ⟨563,2,[2,281]⟩,
  ⟨701,2,[2,2,5,5,7]⟩,
  ⟨1889,3,[2,2,2,2,2,59]⟩,
  ⟨1901,2,[2,2,5,5,19]⟩,
  ⟨487,3,[2,3,3,3,3,3]⟩,
  ⟨3779,2,[2,1889]⟩,
  ⟨3929,3,[2,2,2,491]⟩,
  ⟨4651,3,[2,3,5,5,31]⟩,
  ⟨57467,2,[2,59,487]⟩,
  ⟨16903,3,[2,3,3,3,313]⟩,
  ⟨158076857,3,[2,2,2,7,167,16903]⟩,
  ⟨6861697,5,[2,2,2,2,2,2,2,3,107,167]⟩,
  ⟨30301253953,5,[2,2,2,2,2,2,3,23,6861697]⟩,
  ⟨9767,5,[2,19,257]⟩,
  ⟨6481,7,[2,2,2,2,3,3,3,3,5]⟩,
  ⟨5003,2,[2,41,61]⟩,
  ⟨130079,11,[2,13,5003]⟩,
  ⟨37093847957,2,[2,2,11,6481,130079]⟩,
  ⟨222563087743,3,[2,3,37093847957]⟩,
  ⟨2670757052917,2,[2,2,3,222563087743]⟩,
  ⟨1878140457780504409,13,[2,2,2,3,3,9767,2670757052917]⟩,
  ⟨81466520999160404125489441,21,[2,2,2,2,2,3,5,23,3929,1878140457780504409]⟩,
  ⟨3659,2,[2,31,59]⟩,
  ⟨23041,11,[2,2,2,2,2,2,2,2,2,3,3,5]⟩,
  ⟨138247,3,[2,3,23041]⟩,
  ⟨1913,3,[2,2,2,239]⟩,
  ⟨6359,13,[2,11,17,17]⟩,
  ⟨218965807,3,[2,3,3,1913,6359]⟩,
  ⟨8163786703182503,5,[2,7,29,131,701,218965807]⟩,
  ⟨7232021071601471202599,11,[2,233,1901,8163786703182503]⟩,
  ⟨704037251320403221573012651,3,[2,3,5,5,11,59,7232021071601471202599]⟩,
  ⟨1405047978798897228287475012491849759020549,2,[2,2,3,3,29,3659,3779,138247,704037251320403221573012651]⟩]

private def cert377 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨313,10,[2,2,2,3,13]⟩,
  ⟨397,5,[2,2,3,3,11]⟩,
  ⟨421,2,[2,2,3,5,7]⟩,
  ⟨727,5,[2,3,11,11]⟩,
  ⟨1049,3,[2,2,2,131]⟩,
  ⟨149,2,[2,2,37]⟩,
  ⟨1789,6,[2,2,3,149]⟩,
  ⟨283,3,[2,3,47]⟩,
  ⟨7591,6,[2,3,5,11,23]⟩,
  ⟨114757,2,[2,2,3,73,131]⟩,
  ⟨9623,5,[2,17,283]⟩,
  ⟨10776932423,5,[2,313,1789,9623]⟩]

private def cert386 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨127,3,[2,3,3,7]⟩,
  ⟨167,5,[2,83]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨191,19,[2,5,19]⟩,
  ⟨199,3,[2,3,3,11]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨307,5,[2,3,3,17]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨383,5,[2,191]⟩,
  ⟨97,5,[2,2,2,2,2,3]⟩,
  ⟨397,5,[2,2,3,3,11]⟩,
  ⟨409,21,[2,2,2,3,17]⟩,
  ⟨463,3,[2,3,7,11]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨281,3,[2,2,2,5,7]⟩,
  ⟨661,2,[2,2,3,5,11]⟩,
  ⟨677,2,[2,2,13,13]⟩,
  ⟨733,6,[2,2,3,61]⟩,
  ⟨151,6,[2,3,5,5]⟩,
  ⟨509,2,[2,2,127]⟩,
  ⟨1171,2,[2,3,3,5,13]⟩,
  ⟨1783,10,[2,3,3,3,3,11]⟩,
  ⟨137,3,[2,2,2,17]⟩,
  ⟨2803,2,[2,3,467]⟩,
  ⟨181,2,[2,2,3,3,5]⟩,
  ⟨5011,2,[2,3,5,167]⟩,
  ⟨5557,2,[2,2,3,463]⟩,
  ⟨3299,2,[2,17,97]⟩,
  ⟨6599,13,[2,3299]⟩,
  ⟨19181,2,[2,2,5,7,137]⟩,
  ⟨27449,3,[2,2,2,47,73]⟩,
  ⟨28771,2,[2,3,5,7,137]⟩,
  ⟨21379,2,[2,3,7,509]⟩,
  ⟨85517,2,[2,2,21379]⟩,
  ⟨21755477,2,[2,2,151,181,199]⟩,
  ⟨9491,2,[2,5,13,73]⟩,
  ⟨53508796387,2,[2,3,17,31,1783,9491]⟩,
  ⟨5527,5,[2,3,3,307]⟩,
  ⟨364118761,7,[2,2,2,3,3,3,5,61,5527]⟩,
  ⟨5536096597645057,5,[2,2,2,2,2,2,2,2,3,3,6599,364118761]⟩,
  ⟨52267,2,[2,3,31,281]⟩,
  ⟨1459,3,[2,3,3,3,3,3,3]⟩,
  ⟨22229,2,[2,2,5557]⟩,
  ⟨49313349096611,2,[2,5,383,397,1459,22229]⟩,
  ⟨98626698193223,5,[2,49313349096611]⟩,
  ⟨30929529806791119247,3,[2,3,52267,98626698193223]⟩,
  ⟨281947,2,[2,3,7,7,7,137]⟩,
  ⟨154783264061,3,[2,2,5,27449,281947]⟩,
  ⟨321290896024828567001,6,[2,2,2,5,5,5,83,89,281,154783264061]⟩]

private def cert390 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨179,2,[2,89]⟩,
  ⟨191,19,[2,5,19]⟩,
  ⟨199,3,[2,3,3,11]⟩,
  ⟨263,5,[2,131]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨293,2,[2,2,73]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨373,2,[2,2,3,31]⟩,
  ⟨97,5,[2,2,2,2,2,3]⟩,
  ⟨439,15,[2,3,73]⟩,
  ⟨281,3,[2,2,2,5,7]⟩,
  ⟨563,2,[2,281]⟩,
  ⟨757,2,[2,2,3,3,3,7]⟩,
  ⟨151,6,[2,3,5,5]⟩,
  ⟨1061,2,[2,2,5,53]⟩,
  ⟨109,6,[2,2,3,3,3]⟩,
  ⟨659,2,[2,7,47]⟩,
  ⟨1319,13,[2,659]⟩,
  ⟨1747,2,[2,3,3,97]⟩,
  ⟨2399,11,[2,11,109]⟩,
  ⟨3389,3,[2,2,7,11,11]⟩,
  ⟨6779,2,[2,3389]⟩,
  ⟨3821,3,[2,2,5,191]⟩,
  ⟨122273,3,[2,2,2,2,2,3821]⟩,
  ⟨227371,11,[2,3,5,11,13,53]⟩,
  ⟨244547,2,[2,122273]⟩,
  ⟨168541973,2,[2,2,151,263,1061]⟩,
  ⟨5573,2,[2,2,7,199]⟩,
  ⟨312089,3,[2,2,2,7,5573]⟩,
  ⟨287121881,3,[2,2,2,5,23,312089]⟩,
  ⟨11250767351,13,[2,5,5,19,1747,6779]⟩,
  ⟨5861,3,[2,2,5,293]⟩,
  ⟨46889,3,[2,2,2,5861]⟩,
  ⟨4129,13,[2,2,2,2,2,3,43]⟩,
  ⟨1288249,17,[2,2,2,3,13,4129]⟩,
  ⟨74718443,2,[2,29,1288249]⟩,
  ⟨63062515328887,3,[2,3,3,46889,74718443]⟩,
  ⟨2239,3,[2,3,373]⟩,
  ⟨735565777479761,3,[2,2,2,2,5,73,131,179,2239,2399]⟩]

private def cert396 : List Certificate := [
]

private def cert408 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨103,5,[2,3,17]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨139,2,[2,3,23]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨227,2,[2,113]⟩,
  ⟨67,2,[2,3,11]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨311,17,[2,5,31]⟩,
  ⟨313,10,[2,2,2,3,13]⟩,
  ⟨347,2,[2,173]⟩,
  ⟨433,5,[2,2,2,2,3,3,3]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨601,7,[2,2,2,3,5,5]⟩,
  ⟨641,3,[2,2,2,2,2,2,2,5]⟩,
  ⟨743,5,[2,7,53]⟩,
  ⟨193,5,[2,2,2,2,2,2,3]⟩,
  ⟨773,2,[2,2,193]⟩,
  ⟨941,2,[2,2,5,47]⟩,
  ⟨109,6,[2,2,3,3,3]⟩,
  ⟨1657,11,[2,2,2,3,3,23]⟩,
  ⟨1669,2,[2,2,3,139]⟩,
  ⟨2399,11,[2,11,109]⟩,
  ⟨2777,3,[2,2,2,347]⟩,
  ⟨7529,3,[2,2,2,941]⟩,
  ⟨8269,2,[2,2,3,13,53]⟩,
  ⟨26293,6,[2,2,3,7,313]⟩,
  ⟨69463,6,[2,3,3,17,227]⟩,
  ⟨119653,2,[2,2,3,13,13,59]⟩,
  ⟨241603,2,[2,3,67,601]⟩,
  ⟨13063,5,[2,3,7,311]⟩,
  ⟨862159,6,[2,3,11,13063]⟩,
  ⟨41383633,5,[2,2,2,2,3,862159]⟩,
  ⟨112361,3,[2,2,2,5,53,53]⟩,
  ⟨155957069,2,[2,2,347,112361]⟩,
  ⟨2183398967,5,[2,7,155957069]⟩,
  ⟨12143,10,[2,13,467]⟩,
  ⟨1237,2,[2,2,3,103]⟩,
  ⟨59377,5,[2,2,2,2,3,1237]⟩,
  ⟨5768119289,3,[2,2,2,12143,59377]⟩,
  ⟨11536238579,2,[2,5768119289]⟩,
  ⟨8893,5,[2,2,3,3,13,19]⟩,
  ⟨1777411,2,[2,3,3,3,5,29,227]⟩,
  ⟨63226064093,2,[2,2,8893,1777411]⟩]

private def cert418 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨409,21,[2,2,2,3,17]⟩,
  ⟨461,2,[2,2,5,23]⟩,
  ⟨523,2,[2,3,3,29]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨3917,2,[2,2,11,89]⟩,
  ⟨2699,2,[2,19,71]⟩,
  ⟨197,2,[2,2,7,7]⟩,
  ⟨10459,2,[2,3,3,7,83]⟩,
  ⟨30401537,3,[2,2,2,2,2,2,2,2,2,2,11,2699]⟩,
  ⟨1069,6,[2,2,3,89]⟩,
  ⟨10691,2,[2,5,1069]⟩,
  ⟨5986961,3,[2,2,2,2,5,7,10691]⟩,
  ⟨188017,5,[2,2,2,2,3,3917]⟩,
  ⟨3372641,3,[2,2,2,2,2,5,107,197]⟩,
  ⟨40471693,2,[2,2,3,3372641]⟩,
  ⟨319593384716803,7,[2,3,7,188017,40471693]⟩,
  ⟨3826786260314991211367,5,[2,5986961,319593384716803]⟩,
  ⟨285498811742277931917137438827867,2,[2,3,409,30401537,3826786260314991211367]⟩]

private def cert420 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨229,6,[2,2,3,19]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨79,3,[2,3,13]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨97,5,[2,2,2,2,2,3]⟩,
  ⟨419,2,[2,11,19]⟩,
  ⟨443,2,[2,13,17]⟩,
  ⟨457,13,[2,2,2,3,19]⟩,
  ⟨491,2,[2,5,7,7]⟩,
  ⟨577,5,[2,2,2,2,2,2,3,3]⟩,
  ⟨163,2,[2,3,3,3,3]⟩,
  ⟨653,2,[2,2,163]⟩,
  ⟨677,2,[2,2,13,13]⟩,
  ⟨683,5,[2,11,31]⟩,
  ⟨727,5,[2,3,11,11]⟩,
  ⟨751,3,[2,3,5,5,5]⟩,
  ⟨839,11,[2,419]⟩,
  ⟨887,5,[2,443]⟩,
  ⟨983,5,[2,491]⟩,
  ⟨157,5,[2,2,3,13]⟩,
  ⟨4481,3,[2,2,2,2,2,2,2,5,7]⟩,
  ⟨8963,2,[2,4481]⟩,
  ⟨27449,3,[2,2,2,47,73]⟩,
  ⟨50543,5,[2,37,683]⟩,
  ⟨56249,3,[2,2,2,79,89]⟩,
  ⟨263761,17,[2,2,2,2,3,5,7,157]⟩,
  ⟨336631,6,[2,3,5,7,7,229]⟩,
  ⟨604697,3,[2,2,2,131,577]⟩,
  ⟨1429283,2,[2,727,983]⟩,
  ⟨277280903,5,[2,97,1429283]⟩,
  ⟨1709,3,[2,2,7,61]⟩,
  ⟨51467697121,29,[2,2,2,2,2,3,5,7,1709,8963]⟩,
  ⟨10337,3,[2,2,2,2,2,17,19]⟩,
  ⟨3617951,14,[2,5,5,7,10337]⟩,
  ⟨246020669,2,[2,2,17,3617951]⟩,
  ⟨826629447841,13,[2,2,2,2,2,3,5,7,246020669]⟩]

private def cert422 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨179,2,[2,89]⟩,
  ⟨359,7,[2,179]⟩,
  ⟨719,11,[2,359]⟩,
  ⟨1439,7,[2,719]⟩,
  ⟨1471,6,[2,3,5,7,7]⟩,
  ⟨2879,7,[2,1439]⟩]

private def cert430 : List Certificate := [
]

private def cert432 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨229,6,[2,2,3,19]⟩,
  ⟨277,5,[2,2,3,23]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨97,5,[2,2,2,2,2,3]⟩,
  ⟨389,2,[2,2,97]⟩,
  ⟨409,21,[2,2,2,3,17]⟩,
  ⟨431,7,[2,5,43]⟩,
  ⟨461,2,[2,2,5,23]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨101,2,[2,2,5,5]⟩,
  ⟨661,2,[2,2,3,5,11]⟩,
  ⟨683,5,[2,11,31]⟩,
  ⟨733,6,[2,2,3,61]⟩,
  ⟨863,5,[2,431]⟩,
  ⟨1373,2,[2,2,7,7,7]⟩,
  ⟨157,5,[2,2,3,13]⟩,
  ⟨181,2,[2,2,3,3,5]⟩,
  ⟨3259,3,[2,3,3,181]⟩,
  ⟨6091,7,[2,3,5,7,29]⟩,
  ⟨1777,5,[2,2,2,2,3,37]⟩,
  ⟨7109,2,[2,2,1777]⟩,
  ⟨64439,7,[2,11,29,101]⟩,
  ⟨279073,10,[2,2,2,2,2,3,3,3,17,19]⟩,
  ⟨4093,2,[2,2,3,11,31]⟩,
  ⟨712183,10,[2,3,29,4093]⟩,
  ⟨5020139,2,[2,97,113,229]⟩,
  ⟨8999,7,[2,11,409]⟩,
  ⟨75879569,3,[2,2,2,2,17,31,8999]⟩,
  ⟨24352957,2,[2,2,3,3,37,47,389]⟩,
  ⟨2191766131,3,[2,3,3,5,24352957]⟩,
  ⟨26301193573,2,[2,2,3,2191766131]⟩,
  ⟨12421,7,[2,2,3,3,3,5,23]⟩,
  ⟨50901259,2,[2,3,683,12421]⟩,
  ⟨2036050361,3,[2,2,2,5,50901259]⟩,
  ⟨182731447799029,10,[2,2,3,3,3,3,277,2036050361]⟩,
  ⟨14149,6,[2,2,3,3,3,131]⟩,
  ⟨93807871,6,[2,3,5,13,17,14149]⟩,
  ⟨30978047,5,[2,11,17,113,733]⟩,
  ⟨8559853947041,3,[2,2,2,2,2,5,11,157,30978047]⟩,
  ⟨2771892741557562936922373,2,[2,2,863,93807871,8559853947041]⟩]

private def cert433 : List Certificate := [
  ⟨2,1,[]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨3,2,[2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨103,5,[2,3,17]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨251,6,[2,5,5,5]⟩,
  ⟨277,5,[2,2,3,23]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨313,10,[2,2,2,3,13]⟩,
  ⟨431,7,[2,5,43]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨503,5,[2,251]⟩,
  ⟨599,7,[2,13,23]⟩,
  ⟨163,2,[2,3,3,3,3]⟩,
  ⟨653,2,[2,2,163]⟩,
  ⟨683,5,[2,11,31]⟩,
  ⟨193,5,[2,2,2,2,2,2,3]⟩,
  ⟨827,2,[2,7,59]⟩,
  ⟨1031,14,[2,5,103]⟩,
  ⟨109,6,[2,2,3,3,3]⟩,
  ⟨1931,2,[2,5,193]⟩,
  ⟨2399,11,[2,11,109]⟩,
  ⟨1223,5,[2,13,47]⟩,
  ⟨2447,5,[2,1223]⟩,
  ⟨2609,3,[2,2,2,2,163]⟩,
  ⟨3079,6,[2,3,3,3,3,19]⟩,
  ⟨3863,5,[2,1931]⟩,
  ⟨3931,2,[2,3,5,131]⟩,
  ⟨4799,7,[2,2399]⟩,
  ⟨1879,6,[2,3,313]⟩,
  ⟨8969,3,[2,2,2,19,59]⟩,
  ⟨4793,3,[2,2,2,599]⟩,
  ⟨9587,2,[2,4793]⟩,
  ⟨15731,2,[2,5,11,11,13]⟩,
  ⟨144967,3,[2,3,37,653]⟩,
  ⟨138937,5,[2,2,2,3,7,827]⟩,
  ⟨1389371,2,[2,5,138937]⟩,
  ⟨14449,22,[2,2,2,2,3,7,43]⟩,
  ⟨67621321,7,[2,2,2,3,3,5,13,14449]⟩,
  ⟨58695306629,2,[2,2,7,31,67621321]⟩,
  ⟨117390613259,2,[2,58695306629]⟩,
  ⟨13339,2,[2,3,3,3,13,19]⟩,
  ⟨17939,2,[2,8969]⟩,
  ⟨1619699,2,[2,431,1879]⟩,
  ⟨168448697,3,[2,2,2,13,1619699]⟩,
  ⟨38393,3,[2,2,2,4799]⟩,
  ⟨998219,2,[2,13,38393]⟩,
  ⟨1996439,7,[2,998219]⟩,
  ⟨1956510221,2,[2,2,5,7,7,1996439]⟩,
  ⟨207136723,2,[2,3,13,277,9587]⟩,
  ⟨4054908489449,3,[2,2,2,2447,207136723]⟩,
  ⟨19781638115274616449515068493368760265837781,2,[2,2,3,5,1031,13339,17939,168448697,1956510221,4054908489449]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
private theorem all_checked (p : ℕ) (hp : p ≤ 433) :
    (∀ q ∈ tips p, Nat.Prime q) ∧ root p = true := by
  have valid79 : checkAll cert79 [] = true := by decide +kernel
  have checked79 : groupTest 0 80 cert79 = true := by decide +kernel
  have valid115 : checkAll cert115 [] = true := by decide +kernel
  have checked115 : groupTest 80 36 cert115 = true := by decide +kernel
  have valid149 : checkAll cert149 [] = true := by decide +kernel
  have checked149 : groupTest 116 34 cert149 = true := by decide +kernel
  have valid173 : checkAll cert173 [] = true := by decide +kernel
  have checked173 : groupTest 150 24 cert173 = true := by decide +kernel
  have valid190 : checkAll cert190 [] = true := by decide +kernel
  have checked190 : groupTest 174 17 cert190 = true := by decide +kernel
  have valid194 : checkAll cert194 [] = true := by decide +kernel
  have checked194 : groupTest 191 4 cert194 = true := by decide +kernel
  have valid202 : checkAll cert202 [] = true := by decide +kernel
  have checked202 : groupTest 195 8 cert202 = true := by decide +kernel
  have valid224 : checkAll cert224 [] = true := by decide +kernel
  have checked224 : groupTest 203 22 cert224 = true := by decide +kernel
  have valid232 : checkAll cert232 [] = true := by decide +kernel
  have checked232 : groupTest 225 8 cert232 = true := by decide +kernel
  have valid238 : checkAll cert238 [] = true := by decide +kernel
  have checked238 : groupTest 233 6 cert238 = true := by decide +kernel
  have valid249 : checkAll cert249 [] = true := by decide +kernel
  have checked249 : groupTest 239 11 cert249 = true := by decide +kernel
  have valid256 : checkAll cert256 [] = true := by decide +kernel
  have checked256 : groupTest 250 7 cert256 = true := by decide +kernel
  have valid274 : checkAll cert274 [] = true := by decide +kernel
  have checked274 : groupTest 257 18 cert274 = true := by decide +kernel
  have valid287 : checkAll cert287 [] = true := by decide +kernel
  have checked287 : groupTest 275 13 cert287 = true := by decide +kernel
  have valid300 : checkAll cert300 [] = true := by decide +kernel
  have checked300 : groupTest 288 13 cert300 = true := by decide +kernel
  have valid316 : checkAll cert316 [] = true := by decide +kernel
  have checked316 : groupTest 301 16 cert316 = true := by decide +kernel
  have valid332 : checkAll cert332 [] = true := by decide +kernel
  have checked332 : groupTest 317 16 cert332 = true := by decide +kernel
  have valid346 : checkAll cert346 [] = true := by decide +kernel
  have checked346 : groupTest 333 14 cert346 = true := by decide +kernel
  have valid348 : checkAll cert348 [] = true := by decide +kernel
  have checked348 : groupTest 347 2 cert348 = true := by decide +kernel
  have valid350 : checkAll cert350 [] = true := by decide +kernel
  have checked350 : groupTest 349 2 cert350 = true := by decide +kernel
  have valid352 : checkAll cert352 [] = true := by decide +kernel
  have checked352 : groupTest 351 2 cert352 = true := by decide +kernel
  have valid358 : checkAll cert358 [] = true := by decide +kernel
  have checked358 : groupTest 353 6 cert358 = true := by decide +kernel
  have valid360 : checkAll cert360 [] = true := by decide +kernel
  have checked360 : groupTest 359 2 cert360 = true := by decide +kernel
  have valid366 : checkAll cert366 [] = true := by decide +kernel
  have checked366 : groupTest 361 6 cert366 = true := by decide +kernel
  have valid368 : checkAll cert368 [] = true := by decide +kernel
  have checked368 : groupTest 367 2 cert368 = true := by decide +kernel
  have valid377 : checkAll cert377 [] = true := by decide +kernel
  have checked377 : groupTest 369 9 cert377 = true := by decide +kernel
  have valid386 : checkAll cert386 [] = true := by decide +kernel
  have checked386 : groupTest 378 9 cert386 = true := by decide +kernel
  have valid390 : checkAll cert390 [] = true := by decide +kernel
  have checked390 : groupTest 387 4 cert390 = true := by decide +kernel
  have valid396 : checkAll cert396 [] = true := by decide +kernel
  have checked396 : groupTest 391 6 cert396 = true := by decide +kernel
  have valid408 : checkAll cert408 [] = true := by decide +kernel
  have checked408 : groupTest 397 12 cert408 = true := by decide +kernel
  have valid418 : checkAll cert418 [] = true := by decide +kernel
  have checked418 : groupTest 409 10 cert418 = true := by decide +kernel
  have valid420 : checkAll cert420 [] = true := by decide +kernel
  have checked420 : groupTest 419 2 cert420 = true := by decide +kernel
  have valid422 : checkAll cert422 [] = true := by decide +kernel
  have checked422 : groupTest 421 2 cert422 = true := by decide +kernel
  have valid430 : checkAll cert430 [] = true := by decide +kernel
  have checked430 : groupTest 423 8 cert430 = true := by decide +kernel
  have valid432 : checkAll cert432 [] = true := by decide +kernel
  have checked432 : groupTest 431 2 cert432 = true := by decide +kernel
  have valid433 : checkAll cert433 [] = true := by decide +kernel
  have checked433 : groupTest 433 1 cert433 = true := by decide +kernel
  by_cases h79 : p ≤ 79
  · exact cover valid79 checked79 p (by omega) (by omega)
  by_cases h115 : p ≤ 115
  · exact cover valid115 checked115 p (by omega) (by omega)
  by_cases h149 : p ≤ 149
  · exact cover valid149 checked149 p (by omega) (by omega)
  by_cases h173 : p ≤ 173
  · exact cover valid173 checked173 p (by omega) (by omega)
  by_cases h190 : p ≤ 190
  · exact cover valid190 checked190 p (by omega) (by omega)
  by_cases h194 : p ≤ 194
  · exact cover valid194 checked194 p (by omega) (by omega)
  by_cases h202 : p ≤ 202
  · exact cover valid202 checked202 p (by omega) (by omega)
  by_cases h224 : p ≤ 224
  · exact cover valid224 checked224 p (by omega) (by omega)
  by_cases h232 : p ≤ 232
  · exact cover valid232 checked232 p (by omega) (by omega)
  by_cases h238 : p ≤ 238
  · exact cover valid238 checked238 p (by omega) (by omega)
  by_cases h249 : p ≤ 249
  · exact cover valid249 checked249 p (by omega) (by omega)
  by_cases h256 : p ≤ 256
  · exact cover valid256 checked256 p (by omega) (by omega)
  by_cases h274 : p ≤ 274
  · exact cover valid274 checked274 p (by omega) (by omega)
  by_cases h287 : p ≤ 287
  · exact cover valid287 checked287 p (by omega) (by omega)
  by_cases h300 : p ≤ 300
  · exact cover valid300 checked300 p (by omega) (by omega)
  by_cases h316 : p ≤ 316
  · exact cover valid316 checked316 p (by omega) (by omega)
  by_cases h332 : p ≤ 332
  · exact cover valid332 checked332 p (by omega) (by omega)
  by_cases h346 : p ≤ 346
  · exact cover valid346 checked346 p (by omega) (by omega)
  by_cases h348 : p ≤ 348
  · exact cover valid348 checked348 p (by omega) (by omega)
  by_cases h350 : p ≤ 350
  · exact cover valid350 checked350 p (by omega) (by omega)
  by_cases h352 : p ≤ 352
  · exact cover valid352 checked352 p (by omega) (by omega)
  by_cases h358 : p ≤ 358
  · exact cover valid358 checked358 p (by omega) (by omega)
  by_cases h360 : p ≤ 360
  · exact cover valid360 checked360 p (by omega) (by omega)
  by_cases h366 : p ≤ 366
  · exact cover valid366 checked366 p (by omega) (by omega)
  by_cases h368 : p ≤ 368
  · exact cover valid368 checked368 p (by omega) (by omega)
  by_cases h377 : p ≤ 377
  · exact cover valid377 checked377 p (by omega) (by omega)
  by_cases h386 : p ≤ 386
  · exact cover valid386 checked386 p (by omega) (by omega)
  by_cases h390 : p ≤ 390
  · exact cover valid390 checked390 p (by omega) (by omega)
  by_cases h396 : p ≤ 396
  · exact cover valid396 checked396 p (by omega) (by omega)
  by_cases h408 : p ≤ 408
  · exact cover valid408 checked408 p (by omega) (by omega)
  by_cases h418 : p ≤ 418
  · exact cover valid418 checked418 p (by omega) (by omega)
  by_cases h420 : p ≤ 420
  · exact cover valid420 checked420 p (by omega) (by omega)
  by_cases h422 : p ≤ 422
  · exact cover valid422 checked422 p (by omega) (by omega)
  by_cases h430 : p ≤ 430
  · exact cover valid430 checked430 p (by omega) (by omega)
  by_cases h432 : p ≤ 432
  · exact cover valid432 checked432 p (by omega) (by omega)
  exact cover valid433 checked433 p (by omega) (by omega)

end MomentSearch

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R3.H1 := by
  intro n hn hle _ _ hnot _ hf
  obtain ⟨hv,hr⟩ := MomentSearch.all_checked n.minFac hle
  exact (MomentSearch.conclude n hn hle hnot hf hv hr).elim
