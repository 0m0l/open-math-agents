import OMAReductions.R_oeis_a268913_R1_H2_R1
import Mathlib

-- The periodic sieve proof is adapted from @Falcury's
-- proofs/oeis-a237712.R1.H1.lean. Only the upper part is needed here.
namespace OMA.P_oeis_a268913_R1_H2_R1_H1

private def scan (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if Nat.blt p (d*d) then true
    else if Nat.beq (p % d) 0 then false else scan p fuel (d+1)

private theorem scan_spec (p fuel d : ℕ) : scan p fuel d = true ↔
    ∀ m, d ≤ m → m < d + fuel → m*m ≤ p → ¬ m ∣ p := by
  induction fuel generalizing d with
  | zero => simp [scan]; omega
  | succ fuel ih =>
    simp only [scan, Nat.blt_eq, Nat.beq_eq]
    by_cases h : p < d*d
    · simp only [if_pos h, true_iff]
      intro m hdm _ hm
      have := Nat.mul_le_mul hdm hdm
      omega
    · simp only [if_neg h]
      by_cases hd : p % d = 0
      · simp only [if_pos hd, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hd)
      · rw [if_neg hd, ih]
        constructor
        · intro tail m hm hb hsq
          rcases eq_or_lt_of_le hm with rfl | hlt
          · exact fun hz => hd (Nat.mod_eq_zero_of_dvd hz)
          · exact tail m hlt (by omega) hsq
        · intro hall m hm hb hsq
          exact hall m (by omega) (by omega) hsq

private def trialPrime (p : ℕ) : Bool := Nat.ble 2 p && scan p p 2

private theorem trialPrime_spec (p : ℕ) : trialPrime p = true ↔ p.Prime := by
  rw [trialPrime, Bool.and_eq_true, Nat.ble_eq, scan_spec, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun m hm hroot => h m hm ?_ (Nat.le_sqrt.mp hroot)⟩
    have := Nat.sqrt_le_self p
    omega
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun m hm _ hsq => h m hm (Nat.le_sqrt.mpr hsq)⟩

-- A finite word represents multiples of p if shifting it p places and restoring
-- bit zero reproduces the word after truncation to its original width.
private theorem periodic_spec {word p width : Nat} (hp : 0 < p)
    (cert : word = (1 ||| (word <<< p)) % (2^width)) (i : Nat) (hi : i < width) :
    word.testBit i = true ↔ p ∣ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hb := congrArg (fun w : Nat => w.testBit i) cert
    simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
      Nat.testBit_or, Nat.testBit_shiftLeft] at hb
    rw [hb, Bool.or_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero,
      Bool.and_eq_true, decide_eq_true_eq]
    by_cases hn : i = 0
    · subst i
      simp
    · simp only [hn, false_or]
      by_cases hpi : p ≤ i
      · have hlt : i-p < i := by omega
        rw [and_iff_right hpi, ih (i-p) hlt (by omega)]
        have he : i-p+p = i := by omega
        calc p ∣ i-p ↔ p ∣ (i-p)+p := (Nat.dvd_add_left (Nat.dvd_refl p)).symm
             _ ↔ p ∣ i := by rw [he]
      · simp only [hpi, false_and, false_iff]
        intro hd
        exact hpi (Nat.le_of_dvd (by omega) hd)

private def geometricMask (p width : Nat) : Nat :=
  ((2^(p*(width/p+1))-1)/(2^p-1)) % (2^width)

private def basis : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997]

private def periodOK (p : Nat) : Bool :=
  let w := geometricMask p 1000001
  Nat.beq w ((1 ||| (w <<< p)) % (2^1000001))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem periodChecked : basis.all periodOK = true := by decide +kernel

private def unionMask : List Nat → Nat
  | [] => 0
  | p :: ps => geometricMask p 1000001 ||| unionMask ps

private theorem union_spec (ps : List Nat) (i : Nat) (hi : i < 1000001)
    (hall : ∀ p, p ∈ ps → 0 < p ∧ periodOK p = true) :
    (unionMask ps).testBit i = true ↔ ∃ p, p ∈ ps ∧ p ∣ i := by
  induction ps with
  | nil => simp [unionMask]
  | cons p ps ih =>
    have hp := hall p (by simp)
    have hc : geometricMask p 1000001 = (1 ||| (geometricMask p 1000001 <<< p)) % (2^1000001) := Nat.beq_eq.mp hp.2
    have ht := ih (fun q hq => hall q (by simp [hq]))
    rw [unionMask, Nat.testBit_or, Bool.or_eq_true, periodic_spec hp.1 hc i hi, ht]
    constructor
    · rintro (hd | ⟨q,hq,hd⟩)
      · exact ⟨p, by simp, hd⟩
      · exact ⟨q, by simp [hq], hd⟩
    · rintro ⟨q,hq,hd⟩
      rcases List.mem_cons.mp hq with he | hm
      · exact Or.inl (he ▸ hd)
      · exact Or.inr ⟨q,hm,hd⟩

private theorem basisData : basis.all (fun p => Nat.blt 0 p) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32768 in
private theorem basis_mem (p : Fin 1001) : trialPrime p = true → p.val ∈ basis := by
  revert p
  decide +kernel

private def survivors : ℕ := (2^1000001-1) ^^^ unionMask basis

private theorem sieve {p : ℕ} (lo : 1000 < p) (hi : p ≤ 1000000)
    (h : survivors.testBit p = true) : p.Prime := by
  have hb : p < 1000001 := by omega
  have hall : ∀ q, q ∈ basis → 0 < q ∧ periodOK q = true := by
    intro q hq
    exact ⟨by simpa only [Nat.blt_eq] using List.all_eq_true.mp basisData q hq,
      List.all_eq_true.mp periodChecked q hq⟩
  unfold survivors at h
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hb,
    Bool.true_xor, Bool.not_eq_true'] at h
  by_contra hn
  have hf := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hm : p.minFac ≤ 1000 := by
    by_contra! he
    nlinarith
  have hp := Nat.minFac_prime (by omega : p ≠ 1)
  have hm' := basis_mem ⟨p.minFac, Nat.lt_succ_of_le hm⟩ ((trialPrime_spec _).mpr hp)
  have hx := (union_spec basis p hb hall).mpr ⟨p.minFac,hm',Nat.minFac_dvd p⟩
  simp [hx] at h

private def Centers (d x : ℕ) : Prop :=
  d < x ∧ (x-d).Prime ∧ x.Prime ∧ (x+d).Prime

private def Gap (d x y : ℕ) : Prop :=
  x < y ∧ x+d ≠ y ∧ x+2*d ≠ y

private abbrev Target (n : ℕ) : Prop :=
  ∃ (a : Fin 3 → ℕ) (d : ℕ), 0 < d ∧ a 0 + a 1 + a 2 + 3*d = n ∧
    (∀ i j : Fin 3, Nat.Prime (a i + j.val*d)) ∧
    Function.Injective (fun p : Fin 3 × Fin 3 => a p.1 + p.2.val*d)

set_option maxHeartbeats 3000000 in
private theorem assemble {x y z d n : ℕ} (hd : 0 < d) (hn : x+y+z = n)
    (h1 : Centers d x) (h2 : Centers d y) (h3 : Centers d z)
    (h12 : Gap d x y) (h13 : Gap d x z) (h23 : Gap d y z) : Target n := by
  obtain ⟨hx,xa,xb,xc⟩ := h1
  obtain ⟨hy,ya,yb,yc⟩ := h2
  obtain ⟨hz,za,zb,zc⟩ := h3
  unfold Gap at h12 h13 h23
  have f2 : (2 : Fin 3).val = 2 := rfl
  refine ⟨![x-d,y-d,z-d],d,hd,?_,?_,?_⟩
  · change x-d + (y-d) + (z-d) + 3*d = n
    omega
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [f2] <;>
      simp [two_mul, ← add_assoc, Nat.sub_add_cancel hx.le,
        Nat.sub_add_cancel hy.le, Nat.sub_add_cancel hz.le, xa, xb, xc, ya, yb, yc, za, zb, zc]
  · rintro ⟨i,j⟩ ⟨k,l⟩ he
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [f2] at he ⊢ <;> try simp only [two_mul] at he
    all_goals omega

-- The gcd test rules out every possible small prime factor at once.
private def primeOK (b p : ℕ) : Bool :=
  decide (1 < p ∧ p ≤ b^2 ∧ Nat.gcd p (Nat.factorial b) = 1)

private theorem primeOK_sound {b p : ℕ} (h : primeOK b p = true) : p.Prime := by
  obtain ⟨hp, hb, hg⟩ := of_decide_eq_true h
  have hm : b < p.minFac := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hg
  by_contra hn
  have hf := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  nlinarith

private def centerOK (d x : ℕ) : Bool :=
  decide (d < x) && primeOK (min 90 (x-d-1)) (x-d) &&
    primeOK (min 90 (x-1)) x && primeOK (min 90 (x+d-1)) (x+d)

private theorem centerOK_sound {d x : ℕ} (h : centerOK d x = true) : Centers d x := by
  simp only [centerOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1, primeOK_sound h.1.1.2, primeOK_sound h.1.2, primeOK_sound h.2⟩

-- Shift a set of indices by the entries of a finite list and take the union.
private def addSet (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (s <<< x) ||| addSet s xs

private theorem addSet_sound {s n : ℕ} {xs : List ℕ} (h : (addSet s xs).testBit n = true) :
    ∃ x ∈ xs, ∃ k : ℕ, s.testBit k = true ∧ x+k = n := by
  induction xs with
  | nil => simp [addSet] at h
  | cons x xs ih =>
    rw [addSet,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨h₁,h₂⟩|h
    · exact ⟨x,by simp,n-x,h₂,by omega⟩
    · obtain ⟨y,hy,k,hk,he⟩ := ih h
      exact ⟨y,List.mem_cons_of_mem _ hy,k,hk,he⟩

-- A set bit at z certifies primality of z-30, z and z+30.
private def large (B : ℕ) : ℕ :=
  (((survivors <<< 30) &&& survivors &&& (survivors >>> 30)) >>> (B+61)) <<< (B+61)

private def inputs (A B : ℕ) (xs ys : List ℕ) : Bool :=
  (xs.all fun x => decide (x ≤ A) && centerOK 30 x) &&
  (ys.all fun y => decide (A+60 < y ∧ y ≤ B) && centerOK 30 y)

private theorem cover {n A B : ℕ} {xs ys : List ℕ}
    (hb : 1000 ≤ B) (hi : n ≤ 1000000) (hc : inputs A B xs ys = true)
    (h : (addSet (addSet (large B) ys) xs).testBit n = true) : Target n := by
  obtain ⟨x,hx,t,ht,hn⟩ := addSet_sound h
  obtain ⟨y,hy,z,hz,he⟩ := addSet_sound ht
  unfold inputs at hc
  obtain ⟨fa,fb⟩ := Bool.and_eq_true_iff.mp hc
  have ha := List.all_eq_true.mp fa x hx
  have hbb := List.all_eq_true.mp fb y hy
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha hbb
  have h1 := centerOK_sound ha.2
  have h2 := centerOK_sound hbb.2
  have h30 := h1.1
  unfold large at hz
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_shiftRight] at hz
  obtain ⟨hlo,hz⟩ := hz
  rw [Nat.add_sub_of_le hlo, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight] at hz
  simp only [Bool.and_eq_true] at hz
  have h3 : Centers 30 z := ⟨by omega,
    sieve (by omega) (by omega) hz.1.1.2, sieve (by omega) (by omega) hz.1.2,
    by rw [add_comm z]; exact sieve (by omega) (by omega) hz.2⟩
  exact assemble (by decide) (by omega) h1 h2 h3
    (by unfold Gap; omega) (by unfold Gap; omega) (by unfold Gap; omega)

private def xs0 : List ℕ := [37,41,43,53,59,67,71,73,83,97,101,109,127,137,167,181,193,197,211,227,241,263,281,307,337,367,379,389,409,419,431,449,461,479,491,571,577,587,601,617,631,643,647,661,739,757,827,853,857,907,911,937,941,967,983,1021,1039,1061,1063,1093,1123,1193,1201,1259,1289,1429,1453,1459,1481,1523,1553,1579,1583,1597]
private def ys0 : List ℕ := [1667,1693,1723,1753,1831,1877,1901,2069,2083,2099,2111,2113,2237,2243,2251,2267,2281,2311,2341,2381,2411,2447,2579,2647,2663,2677,2689,2719,2887,2909,2927,2939,2969,3049,3079,3221,3301,3329,3331,3343,3359,3361,3499,3529,3541,3613,3643,3739,3823,3833,3851,3877,3881,4019,4049,4129,4231,4241,4259,4327,4421,4451,4493,4591,4621,4673,4703,4721,4759,4831,4973,5051,5197,5303,5449,5471,5501,5653,5813,5821,5851,5897,6037,6121,6143,6173,6247,6287,6299,6329,6359,6367,6397,6451,6521,6551,6577,6607,6689]

set_option maxHeartbeats 3000000 in
private theorem lists0 : inputs 1600 6700 xs0 ys0 = true := by decide +kernel

private def xs1 : List ℕ := [37,41,43,53,59,67,71,73,83,97,101,109,127,137,167,181,193,197,211,227,241,263,281,307,337,367,379]
private def ys1 : List ℕ := [449,461,479,491,571,577,587,601,617,631,643,647,661,739,757,827,853,857,907,911,937,941,967,983,1021,1039,1061,1063,1093,1123]

set_option maxHeartbeats 3000000 in
private theorem lists1 : inputs 380 1140 xs1 ys1 = true := by decide +kernel

private def sums : ℕ :=
  addSet (addSet (large 6700) ys0) xs0 ||| addSet (addSet (large 1140) ys1) xs1

private def oddBits : ℕ := (2^1000001-1) ^^^ geometricMask 2 1000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem inclusion :
    (oddBits >>> 1925) &&& (sums >>> 1925) = (oddBits >>> 1925) := by decide +kernel

private theorem high (n : ℕ) (ho : Odd n) (lo : 1925 ≤ n) (hi : n ≤ 1000000) : Target n := by
  have hb : n < 1000001 := by omega
  have hmod : ¬ 2 ∣ n := by obtain ⟨k,hk⟩ := ho; omega
  have hcheck : periodOK 2 = true := by decide +kernel
  have he := periodic_spec (word := geometricMask 2 1000001) (p := 2) (width := 1000001)
    (by decide) (by simpa only [periodOK, Nat.beq_eq] using hcheck) n hb
  have hbit : oddBits.testBit n = true := by
    simp only [oddBits,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hb,
      Bool.true_xor,Bool.not_eq_true',← Bool.not_eq_true,he,hmod,not_false_eq_true]
  have hh := congrArg (fun w : ℕ => w.testBit (n-1925)) inclusion
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_sub_of_le lo,hbit,
    Bool.true_and,sums,Nat.testBit_or,Bool.or_eq_true] at hh
  rcases hh with h|h
  · exact cover (by decide) hi lists0 h
  · exact cover (by decide) hi lists1 h

-- For the initial interval use explicit centers. The third center is
-- determined by the sum, and the first two fit in eleven bits each.
private def test (n x y z d : ℕ) : Bool :=
  decide (0 < d ∧ x+y+z = n ∧
    (x < y ∧ x+d ≠ y ∧ x+2*d ≠ y) ∧
    (x < z ∧ x+d ≠ z ∧ x+2*d ≠ z) ∧
    (y < z ∧ y+d ≠ z ∧ y+2*d ≠ z)) &&
    centerOK d x && centerOK d y && centerOK d z

private theorem test_sound {n x y z d : ℕ} (h : test n x y z d = true) : Target n := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,hn,hxy,hxz,hyz⟩,hx⟩,hy⟩,hz⟩ := h
  exact assemble hd hn (centerOK_sound hx) (centerOK_sound hy) (centerOK_sound hz) hxy hxz hyz

private abbrev Row (i : ℕ) := Target (197+2*i)

private def entry (i t : ℕ) : Bool :=
  let n := 197+2*i
  let x := t%2048
  let y := t/2048%2048
  let d := t/4194304
  test n x y (n-x-y) d

private theorem entry_sound (i t : ℕ) (h : entry i t = true) : Row i := by
  unfold entry at h
  exact test_sound h

private def checkRows : ℕ → List ℕ → Bool
  | _, [] => true
  | a, x :: xs => entry a x && checkRows (a + 1) xs

private theorem checked {n a : ℕ} (xs : List ℕ)
    (hs : checkRows a xs = true) (lo : a ≤ n) (hi : n < a + xs.length) : Row n := by
  induction xs generalizing a with
  | nil => simp at hi; omega
  | cons x xs ih =>
    rw [checkRows, Bool.and_eq_true] at hs
    rw [List.length_cons] at hi
    by_cases e : n = a
    · subst n
      exact entry_sound a x hs.1
    · exact ih hs.2 (by omega) (by omega)


private def data0 : List ℕ :=
  [25192459,25315351,50477085,25200653,25241611,25241613,25212941,25241617,
   25315365,25262091,25262093,75581469,25241611,25241613,75642903,25241617,
   25315381,25262091,25262093,25303051,25274379,25274381,25315339,25315341,
   100751389,25315345,25274391,25303051,25303053,50452497,25192459,25315341,
   25303077,25200653,75622423,25315365,25212941,25376779,25376781,25384971,
   25384973,50477085,25192459,25241613,100833309,25192459,25376781,25262091,
   25200653,75622423,25274379,25212941,25192459,25274385,25241611,25200653,
   25274391,25241611,25212941,25262091,25315339,25315341,25262091,25262093,
   25241611,25274379,25274381,25241617,25274385,25262091,25262093,25274391]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial0 (n : ℕ) (lo : 0 ≤ n) (hi : n ≤ 71) : Row n :=
  checked data0 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data72 : List ℕ :=
  [25274379,25274381,50452497,25315339,25315341,25384971,25384973,25303051,
   25303053,25315351,25315339,25315341,75765783,25315345,50477073,25376779,
   25376781,25384971,25192459,25376781,25384971,25200653,125913125,25384977,
   25212941,25376779,25376781,25384971,25192459,50538513,25241611,25200653,
   75765783,25241617,25212941,25262091,25262093,75622423,25274379,25274381,
   25241611,25241613,25487371,25487373,25274391,25262091,25262093,50698257,
   25274379,25274381,25520139,25520141,25487371,25520139,25520141,25303051,
   25303053,75868183,25315339,25315341,25520139,25520141,50698257,25376779,
   25376781,25384971,25384973,125949989,25384977,25376791,25487407,25384983]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial72 (n : ℕ) (lo : 72 ≤ n) (hi : n ≤ 143) : Row n :=
  checked data72 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data144 : List ℕ :=
  [50452497,25376779,25376781,25384971,25384973,75642903,25384977,25376791,
   25643019,25643021,100751389,25643019,25643021,50477075,25643025,50370577,
   25384997,25643031,25487371,25487373,50821137,25487377,25376821,50477085,
   25487383,75868183,25520139,25520141,25487371,25487373,25692171,25692173,
   25520151,25704459,25704461,50452497,25520139,25520141,50538525,25520145,
   50616337,25487397,25520151,25692197,25520175,100833309,25704485,25520181,
   25692207,25520165,100894749,25192459,50640913,50640915,25200653,100751389,
   25643019,25212941,25692227,25643025,50698257,25704515,25643031,25241611,
   25241613,75765783,25192459,25643021,25262091,25200653,126052389,25274379]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial144 (n : ℕ) (lo : 144 ≤ n) (hi : n ≤ 215) : Row n :=
  checked data144 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data216 : List ℕ :=
  [25212941,25192459,25274385,50616337,25192459,25274391,25241611,25200653,
   101017629,25315339,25212941,25262091,25262093,25241611,25274379,25274381,
   25241611,25241613,25262091,25262093,25274391,25192459,25262093,50698257,
   25192459,25274381,25384971,25200653,25303051,25303053,25212941,25303051,
   25303053,25241611,25315339,25315341,25241611,25241613,25262091,25376779,
   25376781,25262091,25262093,126036005,25274379,25274381,25376779,25376781,
   25303051,25376779,25376781,25303051,25303053,50821137,25315339,25315341,
   50907165,25315345,126109733,25520139,25520141,25303077,25520145,76175383,
   25192459,25520151,25376779,25200653,25384971,25376779,25212941,25384971]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial216 (n : ℕ) (lo : 216 ≤ n) (hi : n ≤ 287) : Row n :=
  checked data216 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data288 : List ℕ :=
  [25384973,25487371,25520139,25520141,25241611,25241613,75622423,25241617,
   25520151,25262091,25262093,75642903,25274379,25274381,25487397,25274385,
   100751389,25643019,25643021,25303051,25303053,25487371,25315339,25315341,
   25487371,25487373,126089253,25487377,25315351,25520139,25520141,75622423,
   25520139,25520141,25487397,25520145,50370577,25376779,25376781,25384971,
   25384973,75765783,25643019,25643021,25692171,25692173,100874269,25704459,
   25704461,25487427,25704465,25692171,25692173,25704471,25692171,25692173,
   50452497,25704459,25704461,25643019,25643021,25733131,25643019,25643021,
   25487371,25487373,50882577,25487377,25643031,25692207,25487383,25692171]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial288 (n : ℕ) (lo : 288 ≤ n) (hi : n ≤ 359) : Row n :=
  checked data288 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data360 : List ℕ :=
  [25520139,25520141,25692171,25692173,75929623,25704459,25704461,25733167,
   25704465,25733131,25733133,25704471,25733131,25733133,126457893,25929739,
   25929741,25692207,25929745,75868183,25888779,25888781,25733157,25888785,
   50616337,25733157,25888791,25192459,25888781,76011543,25643019,25643021,
   50763807,25212941,75929623,25733223,25643031,25929739,25929741,25241611,
   25929739,25929741,25192459,25692173,25262091,25704459,25704461,25274379,
   25212941,100874269,25888779,25888781,25733131,25733133,25241611,25241613,
   25888791,25315339,25315341,25262091,25929739,25929741,25274379,25274381,
   50370577,25274385,25929751,25303077,25274391,25303051,25303053,25888821]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial360 (n : ℕ) (lo : 360 ≤ n) (hi : n ≤ 431) : Row n :=
  checked data360 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data432 : List ℕ :=
  [25315339,25315341,25384971,25384973,25704521,25384977,25315351,125974565,
   25384983,25929781,25303077,25733193,50452497,25315365,25929831,25376779,
   25376781,25384971,25888779,25888781,25384977,25888785,76175383,25384983,
   25888791,50415635,25733223,25487371,25929739,25929741,25192459,25929745,
   75642903,25192459,25929751,25520139,25200653,75622423,25520145,25212941,
   25487397,25520151,25241611,25192459,25704681,25241611,25200653,25262091,
   25262093,25212941,25262091,25262093,50616337,25274379,25274381,25241611,
   25241613,25303051,25303053,25274391,25262091,25262093,75765783,25274379,
   25274381,25643019,25643021,100874269,25643025,25274391,25303051,25303053]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial432 (n : ℕ) (lo : 432 ≤ n) (hi : n ≤ 503) : Row n :=
  checked data432 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data504 : List ℕ :=
  [50698257,25315339,25315341,25192459,25376781,25384971,25376779,25376781,
   25384971,25212941,100874269,26318859,26318861,50640925,26318865,25241611,
   25376779,25376781,25384971,25384973,25262091,25192459,25376791,25274379,
   25200653,75868183,26380299,25212941,25733157,26380305,25303051,25303053,
   26380311,25241611,25241613,101263389,26421259,26421261,25262091,25262093,
   75929623,25274379,25274381,25487371,25487373,50882577,25487377,25274391,
   25303051,25303053,25384971,25192459,25315341,25888779,25200653,75622423,
   25888785,25212941,25192459,25888791,50370577,25200653,25520181,25241611,
   25212941,101570589,25376779,25376781,25262091,25262093,25241611,25274379]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial504 (n : ℕ) (lo : 504 ≤ n) (hi : n ≤ 575) : Row n :=
  checked data504 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data576 : List ℕ :=
  [25274381,26408971,26408973,25262091,26421259,26421261,25274379,25274381,
   25692171,25315339,25315341,25520139,25520141,25303051,25704459,25704461,
   25315339,25315341,25733131,25733133,25704471,25192459,25487373,75642903,
   25376779,25376781,25384971,25212941,76175383,25520139,25520141,25376779,
   25376781,25241611,25241613,25520151,25241617,25376791,25262091,25262093,
   25643081,25274379,25274381,51169297,25274385,25376821,25384997,25274391,
   25303051,25303053,25520181,25315339,25315341,25692171,25192459,25376841,
   25704459,25200653,25487371,25520139,25212941,25487377,25520145,25733131,
   25192459,25520151,25241611,25200653,25384971,25888779,25212941,25262091]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial576 (n : ℕ) (lo : 576 ≤ n) (hi : n ≤ 647) : Row n :=
  checked data576 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data648 : List ℕ :=
  [25262093,50370577,25274379,25274381,25241611,25241613,51312657,25929739,
   25929741,25192459,25262093,50452497,25192459,25274381,26318859,25200653,
   101550109,25643019,25212941,25303051,25303053,25241611,25315339,25315341,
   25241611,25241613,25262091,25376779,25376781,25262091,25262093,75622423,
   25274379,25274381,25487397,25274385,25303051,25376779,25376781,25303051,
   25303053,50452497,25315339,25315341,26380299,26380301,25733131,25888779,
   25888781,25733137,25888785,26408971,26408973,25888791,25376779,25376781,
   25384971,25376779,25376781,25384971,25384973,50616337,25520139,25520141,
   25487371,25487373,75765783,25487377,25520151,25192459,25487383,25692171]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial648 (n : ℕ) (lo : 648 ≤ n) (hi : n ≤ 719) : Row n :=
  checked data648 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data720 : List ℕ :=
  [25192459,25520141,25704459,25200653,50370577,25888779,25212941,26409027,
   25888785,25241611,25241613,25888791,25241611,25241613,25262091,25929739,
   25929741,25262091,25262093,75868183,25274379,25274381,25929739,25929741,
   25303051,25192459,25274391,25303051,25200653,50698257,25315339,25212941,
   25692171,25692173,75929623,25704459,25704461,25241611,25241613,26408971,
   26408973,25704471,25262091,25262093,25384971,25274379,25274381,25384971,
   25384973,125974565,25643019,25643021,25303051,25303053,50370577,25315339,
   25315341,25929739,25929741,25692171,25692173,25315351,25692171,25692173,
   50616337,25704459,25704461,25192459,25704465,25487371,25192459,25376781]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial720 (n : ℕ) (lo : 720 ≤ n) (hi : n ≤ 791) : Row n :=
  checked data720 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data792 : List ℕ :=
  [25384971,25200653,50452497,26503179,25212941,25520139,25520141,25241611,
   25520139,25520141,25241611,25241613,25262091,25192459,25520151,25262091,
   25200653,126199845,25274379,25212941,50477085,25274385,25303051,26380299,
   26380301,25241611,25241613,51988497,25315339,25315341,25262091,25262093,
   26490891,25274379,25274381,25643019,25643021,100874269,25643019,25643021,
   25303051,25303053,25384971,25315339,25315341,25384971,25384973,25692171,
   25929739,25929741,25692171,25692173,51169297,25704459,25704461,25192459,
   25704465,25733131,25192459,25376781,25384971,25200653,50698257,25643019,
   25212941,25692207,25643025,25241611,25241613,25643031,25241611,25241613]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem initial792 (n : ℕ) (lo : 792 ≤ n) (hi : n ≤ 863) : Row n :=
  checked data792 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private theorem low (i : ℕ) (hi : i ≤ 863) : Row i := by
  by_cases h0 : i ≤ 71
  · exact initial0 i (by omega) h0
  by_cases h72 : i ≤ 143
  · exact initial72 i (by omega) h72
  by_cases h144 : i ≤ 215
  · exact initial144 i (by omega) h144
  by_cases h216 : i ≤ 287
  · exact initial216 i (by omega) h216
  by_cases h288 : i ≤ 359
  · exact initial288 i (by omega) h288
  by_cases h360 : i ≤ 431
  · exact initial360 i (by omega) h360
  by_cases h432 : i ≤ 503
  · exact initial432 i (by omega) h432
  by_cases h504 : i ≤ 575
  · exact initial504 i (by omega) h504
  by_cases h576 : i ≤ 647
  · exact initial576 i (by omega) h576
  by_cases h648 : i ≤ 719
  · exact initial648 i (by omega) h648
  by_cases h720 : i ≤ 791
  · exact initial720 i (by omega) h720
  exact initial792 i (by omega) hi

theorem result : OMA.R_oeis_a268913_R1_H2_R1.H1 := by
  intro n ho hl hh
  by_cases hn : 1925 ≤ n
  · exact high n ho hn hh
  obtain ⟨k, he⟩ := ho
  have ee : n = 197 + 2*(k-98) := by omega
  rw [ee]
  exact low (k-98) (by omega)

end OMA.P_oeis_a268913_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a268913_R1_H2_R1.H1 :=
  OMA.P_oeis_a268913_R1_H2_R1_H1.result
