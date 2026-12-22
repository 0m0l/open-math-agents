import OMAReductions.R_oeis_a277879_R1

/-!
# The finite case of Rassias's conjecture

The first 200 primes are below 1224. For each odd prime in that range,
check a witness `r ≤ 29` with `q = (p - 1) * r - 1`.
The successful tests certify both primalities and the defining equality.

The bit sieve below is adapted from @LordMike's proof of `mse-1464339.R1.H1`.
-/

namespace RassiasFinite

/-! The prime sieve on one big `Nat` is the project kernel toolkit (`KT_Tools`, @LordMike). -/

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

def pm (N p : ℕ) : ℕ := dbl p (pj N p) <<< (2 * p)

theorem pm_testBit (N p : ℕ) (hp : 0 < p) (i : ℕ) :
    (pm N p).testBit i = decide (2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p) := by
  rw [pm, Nat.testBit_shiftLeft, dbl_testBit p hp, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  have hd : p ∣ 2 * p := ⟨2, by ring⟩
  generalize p * 2 ^ pj N p = T
  generalize 2 * p = u at hd ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by omega⟩
    have : p ∣ (i - u) + u := dvd_add h2 hd
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.dvd_sub h2 hd, by omega⟩

/-- The composite mask. -/
def cm (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => pm N p ||| cm N L

theorem cm_testBit (N : ℕ) (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (i : ℕ) :
    (cm N L).testBit i = true ↔
      ∃ p ∈ L, 2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p := by
  induction L with
  | nil => simp [cm]
  | cons p L ih =>
    rw [cm, Nat.testBit_or, Bool.or_eq_true, pm_testBit N p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp

/-- Evaluate `m` once in the kernel and hand `f` the resulting literal. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

def sieveOK (N B : ℕ) (L : List ℕ) : Bool :=
  decide (N ≤ (B + 1) ^ 2) &&
  L.all (fun p => decide (2 ≤ p) && decide (N ≤ p * 2 ^ pj N p)) &&
  withVal (cm N L) fun m => allBelow (fun d => decide (d < 2) || m.testBit d || L.contains d) (B + 1)

theorem sieve_spec (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (i : ℕ) (h2 : 2 ≤ i)
    (hi : i < N) : (cm N L).testBit i = false ↔ i.Prime := by
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allBelow_spec,
    Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hB, hL⟩, hA⟩ := h
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  have sound : ∀ k, (cm N L).testBit k = true → ¬ k.Prime := by
    intro k hk hpr
    obtain ⟨p, hp, h1, h3, -⟩ := (cm_testBit N L hpos k).1 hk
    have := (hL p hp).1
    rcases (Nat.dvd_prime hpr).1 h3 with h | h <;> omega
  constructor
  · intro hf
    by_contra hnp
    have hq := Nat.minFac_prime (show i ≠ 1 by omega)
    have hqd := Nat.minFac_dvd i
    have hsq := Nat.minFac_sq_le_self (show 0 < i by omega) hnp
    generalize i.minFac = q at hq hqd hsq
    have hqB : q < B + 1 := by
      by_contra hc
      have : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hqL : q ∈ L := by
      rcases hA q hqB with (h | h) | h
      · have := hq.two_le; omega
      · exact absurd hq (sound q h)
      · exact h
    have hne : q ≠ i := fun e => hnp (e ▸ hq)
    obtain ⟨m, hm⟩ := hqd
    have hm2 : 2 * q ≤ i := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · rw [hm]; nlinarith [hq.two_le]
    have hN := (hL q hqL).2
    have : (cm N L).testBit i = true :=
      (cm_testBit N L hpos i).2 ⟨q, hqL, hm2, ⟨m, hm⟩, by omega⟩
    rw [hf] at this
    cases this
  · intro hpr
    by_contra hc
    exact sound i (by simpa using hc) hpr

open OMA.S_oeis_a277879

private def smallPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113,127,131,137,139,149,151]

private theorem sieve_checked : sieveOK 24400 156 smallPrimes = true := by decide +kernel

private def mask : ℕ := cm 24400 smallPrimes

private def checkPrime (bits i : ℕ) : Bool :=
  Nat.blt 1 i && Nat.blt i 24400 && Nat.beq (Nat.mod (Nat.shiftRight bits i) 2) 0

private theorem checkPrime_spec (i : ℕ) (hi : i < 24400) : checkPrime mask i = true ↔ i.Prime := by
  by_cases h2 : 2 ≤ i
  · have hs : mask.testBit i = false ↔ i.Prime := sieve_spec 24400 156 smallPrimes sieve_checked i h2 hi
    rw [← hs]
    have hb : mask.testBit i = decide (Nat.mod (Nat.shiftRight mask i) 2 = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
      rfl
    have hl : 1 < i := h2
    simp only [checkPrime, Nat.blt_eq, Nat.beq_eq, Bool.and_eq_true, hl, hi, and_self, true_and,
      hb, decide_eq_false_iff_not]
    change (mask.shiftRight i) % 2 = 0 ↔ ¬ (mask.shiftRight i) % 2 = 1
    exact ⟨fun h => by rw [h]; decide, (Nat.mod_two_eq_zero_or_one (mask.shiftRight i)).resolve_right⟩
  · have hl : ¬ 1 < i := by omega
    simp [checkPrime, Nat.blt_eq, hl]
    exact fun hp => h2 hp.two_le

private def qFor (p r : ℕ) : ℕ := Nat.sub (Nat.mul (Nat.sub p 1) r) 1

private def checkPair (bits p r : ℕ) : Bool :=
  let q := qFor p r
  checkPrime bits r && checkPrime bits q && Nat.blt r q && Nat.beq (Nat.mul p r) (Nat.add (Nat.add q r) 1)

private theorem checkPair_spec (p r : ℕ) (h : checkPair mask p r = true) : Rep p r (qFor p r) := by
  simp only [checkPair, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  have hrlt : r < 24400 := by
    have hh := h.1.1.1
    simp only [checkPrime, Bool.and_eq_true, Nat.blt_eq] at hh
    exact hh.1.2
  have hqlt : qFor p r < 24400 := by
    have hh := h.1.1.2
    simp only [checkPrime, Bool.and_eq_true, Nat.blt_eq] at hh
    exact hh.1.2
  exact ⟨(checkPrime_spec r hrlt).1 h.1.1.1, (checkPrime_spec _ hqlt).1 h.1.1.2, h.1.2, h.2⟩

/-- The sieve result as a literal, so each checked block can share it. -/
private def maskData : ℕ :=
  0x80000000000100000000000200000000000400000000000800000000001000000000002000000000004000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000000001000000000002000000000004000000000008000000000010000000000020008000010040020000040080080000100100200000400200800001000402000004000808000010001020000040002080000100004200000400008800001000012000004000028000010000060000040000080000100000300000400000a000010000024000040000088000100000210000400000820001000002040004000008080010000020100040000080200100000200400400000800801000002001004000008002010000020004040000080008100000200010400002800021000002000044000108000090000020000140008080000300000200000400400800001800002000005020008000012000020000045000080000108000200000490000800001020803002004048018020050080120200640901082004108210220050480500a0040180180200480c011028040090102220440841006084008110028242080500210c008010020261080140200480801102004a8801042004188010120040680100600400c0100300402a81002404008910021040182300204400809402814008030830040080181200500c012060044080108a40410a010320840480102a0140190104200600c0108280440981102204088412020840185140202400a0580200c008610020060080b4020048081510200420809242004088190520040282100e0040084500300400a810026040098300214400a2100204c00c0900201500803002004218018020050680120200444801482004189010220041482120a0042180500200440c0190280480901102205008410a2086008110068240080504280c00801012116008014220248080130204420801052084888050121041280100e2040288100340400e01006c0401881003104008310020442080b0060140082340b0040090189200500801232884448010c2004308010a34050480110a08c0180122225400c01402a0600901c033044084100a0840881b0420a40180520200c00b09002046008594020048286910202420a41042004498812120140a90104600c40a0100b00e00e0100351400881002384018210024440280900201e048030520050880398a42538c21e86214e4a138c210cd2919423084a598521a84751e6310a4270ac25086a14b4b1184230cc2949523094b18952328661084f10e57d08c21086a9685a11c4630cc69095232a621885356c461a84391ac258ac2508721495a318c310c42b0942748421c9521a946148e311a4652ac390a621584e1384210c42b09ca30c529885392a465094339b42518c215ae21484a9184a52c4392962308421cc7212c561494f10a62708c6908e29cc4a1184212c4b93d52308c298c521284650acb70a42788d61186214a4a5d84218c4ad094334842b8872168461184315b4351ae2108e61484a91c4310e4a92bc232c43189d612856308c350a42d48ca188ea1596a11a4210d729094b3186b5a85b368661c84330a42f09d2508639484f3584293c4690dce72c5218c7a328c6109d312b5250bc258e621ca4a1585652e629694238c4a198533bd467084394a4350ec21096694a6a1185e10de290943308c31a95332e4612cc316b72558c2129725484a99d4a99c42b1b6670842988ff12c4730857f0a4a548d6b086214d4a538f212d46f0f42b1c42188d293c46dac5714aca5c8f2108633e94a518429de539994235a461985a32c7e18a7710a42709ca1c96215a4a11dc210e6395946b38d2bc8fa1a8461685370e62508cb928731695e1184650eeab8953b1c6718ad2138c7949cb10a6350dc2b09627784e1384214f6298962389d738852d6c56b094316a6252cc6318ea5c85b11a6618c5ad1dc63994219a5292e461ab4711a4a528c31c86a3c84a5594330c62d294ab8873388d6168ce91d4b10ed6529e212d63348ca3197312e4290d5ef085659852d38669ce4338b42d18ea328735486abdc4354c42f69e63094b1b8721e86e1187390ac2509ce73a6294c4a19cc211e5b9fb4a3494258a529aad63386350a52d08cb518ef148cf11c5b38cd2b69ea309431c9d61296694ac750e46f49e351862169ea95d421ccc7d0f5230a46fe85ad28473884311e475baea9097e94c6b1184312cc2b0b6235a5219d56529461997712e46d68c29aa7a1c84ab395275c4290df330e5638c561aa4e738731ca6a538d210af394bca1be4e32c47b0962b58561e972369c7589431eb72f48c75097bf484f15a4733d4699dcbf08d2188731a8ce90ec356f4259ac293c671ca6e1b9c2d2c4a969537984b39c5a3786750ac3d1b5778fe2d88ee168da918f211c7296b62b4ce2b99f612a7e14d6b11a6a559cb3a96f1584a39a4394f42bdb4b7a853d8857b2ad6149cf7ce4a52ffa30f62d4e4e118e291d4298b4a3ee423dd53539ce1b85314a4359cf278e727e8ca5185291ed7b0d4236a4e9885b9a9d6f1c639cbc2589fe3496237a6b51c6e12f42d1b52338523e85e5ec6e108d730ed35adc393c637484b998cf95c6a94b5232a627ca5b33bc73094b38a6754ec25387fddd5fd7df7d5d57dddd7f7dd7ffd575fdffddd5757ff755dd755dff55d5ff5f775dd5fd7df775f7f5dfd75fd5f55d5fddf5777df75df775fddf75f7ff5d7fd5d77f5d5fddd5f57f5777d5fd5f5f55df775f77f5fdf5dd5755f5fddd5775ddf5df5757d575ddffddfd775ff775d775fd5ff7d5777fd7ddd7f75d7fdff57d7d775fd5757ff755fd75dff755ddf57dd7d5df7d7d777ddf77ff5757f7f7dd5775f5fd5ddfd7f7ffdf5fd7f5fddd57d5f77f5d7f7ddd757df7d7ff7ddf57f7dd75dd7757ddf75dd75ddf7f5d5775d5f5fd57dff7755f5f7df7fd7ddf75d77d7dff75f775fdd7d5d5ff7f5f5dd7fdff5775d57d7fd775dd75ffffd5d5f75fdfd5fd7fdd7775dd7ddf575ffdf55d5f5ff7f7fddfd5fff75dff55f5ff5d57d5d5f75f57ffddf7fd775dff775f57ffdd755ff7d7d5f57dd7ddddfd7d5f77d5fddd7777d775ddd755fd7d5ff7f5d7f55d5f7dd57f7f57f7f777dfd75dd5ffff5757df7d5ff77ffd7d5f77d5dff57d775ff77d5df775ddf7fdd7d7f5f55dff5ff7755fdf5ff7777d5f5fddfd7ddff5d7f77dd7ddd57ffddff5d7755f7f55ff77dd7ffdd5f75ddf5ff57d7f5777df75ff5777d77dfd775dfd7fdfdf77d7775f5fddf57d7f7ff5dd775dd7fdf5f7fdf7d7f7fd5f7755fff7dd775dfdfddf5f75dffd7dd77fd57dffdf5fd57d7d5775ff775df7dddf77fd5f75f5f57d7ffffdf77f775dd777fdd75ddd757f57d5ff775d7777d7f57fd7ddd7fdddff77d7ffddf75fff7f5d5fd5f5f5fdd75dfffffd5fffff775f57f5ddf75fdf7dffff7dd777f5fd5f7f5fdff7ff7fdff7f7fd5775dd7dff5ffdd77dff5777f7fddfdf5dfd75ddf75fdfff5dffdfd5f77ffff7f577dd777dfdf57d7fd7d777ff5775dff75f775df5fdddff7fd77fff77fdd5f7dfff5fff7dff5757fd7f7dd7ffff757f5ffdd5f5df77fff57f5fffdff57dff7ff5dd7fffdff5ff75dd7fd5dff57fffdff77ddf7ff5f5fddff77ff577ffd777f57f5df7d7dff77d7fddf5f7dd77dfffff7d57ffff7d7df77dd5fd7fdf5fddff7dff57d7fd7df77dfdff5ffff5f5f5dd7fd7dd757fd7dfff7dfdf7ffdffddf5f7dddf5dff7d7ffffdd7fddddff7fff75f5ffdf7f5dfd7f7df7f7f7ffdfd775fffddfdffddf77fff757d5fddff775f5f7fddf5df7fdddffd7ff7d7d57f5dff77df7ffdff5ff5fddff775fdf5ffdffff7f57d7f77d7f7ffd7dfdd7fffd7dfff7f7fffd5d7ffff7f77fd75fd7ff5dff7fddff5df7f5fff77ddfddf5f5ff5755fdf5ffffd5dff7ff7f7dffffff5f7ddf7f7fff7ff57dff7f7fd77fdddf57fdfdffd757df7fffdfdddf77dfd7f7fdffff5f7fd575fdf7fff77d5f77ddfd77fdfff5ffffdd7fffdffffdd7f5f77ffd7f7fdff75ff77ff5ff5df7d7f77dffffd7dd7f7ddfddff77ffdfdfddffff5ff5d7f7df5f75fdffff777ff7ffddfffff7ffff77ffdf7fdfdff7fffdfddffffff77fffd7df7fff7ff7d7ff7ffffdfdffdffffffffdfffffff77f7fdf7ffff7dfffd7fdffff7ffddffdfdd77df7f7df7fdffdf7ffdf77ff7dfdffddf7ffdffffffdffdf5ff7df7f7ddffdfffffd77f7dffdffdfffdf7dfdf75fffff7ffffffd7fdf5f7ffffffdd77ffdf77dffdfff75dfdff5f7ffffdffdfffffdfff7ff7fff7ffdffff7ffffff5ffdffff7df7dff7ffdd7ff7fdffff7fffff7fffdf5dfdfffdf7f7fff7ff7ffdffff7ff7dff7f75dffd7fd7ddf7f7fdffffdff5ffff7dfffdfff7dfffffdf7fd7dffffffffdf77ffff77dfdffff7fd7ff7ddfdff5f7ff7fdffff7f75fffd7dfffffffffd77fffdf5ff7ffff7fdffff5ffdfffdf7dfdfffffdffdf7fdffd7fffdf7ffffffff77ff7f75d7ff7ff7fffdffffffffddffff7ff5df7ffddf7ff5fffd7ff7df77ff7ff5f77ffdff7df7ffdfffdffff7dfdffff7fffdffdff7f77f7fd7fffddfff77ff7ffdf7fdf7ff5ff7ffdffdffff7fdffdffd7ffffffdd7fd7fd7fdfdf75ffffffdf5dfff77d77dfff7fffffffdfff7ff7ddf7f75fffffff7dffff75dfffffff7dfdfffff7ffff7dff7fffd77f7fdf7dfdf77fffdfff7dffdfffff7d7ffffff7f75d7fdffff5ffff77ff7f7fdfdffff75ff7f7dfffdfdfffffffffd7fffdfffd7ff7dd77ff7ff5ff7ffdffdffff7ffffd7ff7fff7ff7dfffffff7ff5f7fdffdffd7fffff75ffffffff5ff7ffff77f7ddffffdff5df7dfdf77fffffdff7fffdfdffdfffd7ff7fffdffff7ddffdffd77ffdf7ddf7dffdffff7f7ff77fffdf5ff7ffdd7ff7dff5ffdffdff7f7dfffff5fffff7dfdff5fffff7dffdfdfffdfff77d7ff7ff7fdfdff5ff7dffffdffffffffffffdf7dfff7df7ff7dff5ff7fffff7dffdf7df5f7dff7dfdd75dfff7ff77d7dfffffffffdfff7fdfdffdfffdf7f7fdffdf7ff7d77fffff5ffff7dfffd7fffdffffffff7d7ddffff7ffdf7fffddfdfffff7dfff7ff7ffffff5d7ff7ffffffdff7ffff7ffffffff7ddf7ffdfffdfdf7ff7ff7dffdff7ff7f7fdfffffdffffdfffffdf77ffffffdffd7fff5dfff7fdffdffffddf7f77df7ffdffddffff7f77ffdffdffdfffd77dffd7fffdffdd7fffddf7df7ff7f7fdffdffffdf7fd77d7ffffdfdffdfffd7fd75ffffffdfffffd7ddf7ff5ffff7fdf5ff5f7ff7fdffff7ff7ff5ff7ffff7fff5f7ffffdffd7fdfdfffdf7fffff5ffdff5fffffff77ffdff5fffd7ddffff7ff7ffff7fdffdf5f7df77fffdf7ff7ff5fffdfdd77dffff7f7fdfdf7ddffff7d7fffffffdffff7f7ffffd77ff5f7fff7f7ffffdfff7dff7f7dfffdfffffdf7dfdd7dff7fffdf7d7fff7ffff7df77dffff5ffdf77f7ffffff7ff5f7ff7fffff7fffff77ff7dffdffffff77d7fffdffddf5fffd7ff7ff77ffffffdf7dfdf7fffdff7fffffdf7ddfffffd77ffdf7ddf7ffffffdffdf5ffdff7dfff7fffdffffffdf7ffddffff5f7dfffffdd77fffffffffd7ff7fff7f7df77ffdd75dfffffdffffff7dff7fffd7ff7ffffdfff77df7dffd7ddffff7ffffffff7dfdf7df77ffdf7dffdff5d77ffffffffff77f77dffd75ffdff7ff7dffff5ffdff7f7fdfff7fff7ffddffffdf7dff7f77ff7ffdffdff7f7ddffd7fdffff5ff7df7f7fd7fdf5f77fffdfdf7fdffff7df7ffdffdffdff5f7fdfff7dff7f7ddffdfdfffff7ffddfffffff7ffdffdf77f7fdf7fffffdf77f7fd7fff7f7ff77dfdfffdfff77f77f7df7ddf7f7ddfff7fff7ffdffddfff7dd7dffffffd7ffffff5df5f7ddfff7fff7ffdff7fffdffd7fdf7f77f77dffd7fffdfffff7dfff75ffff7fdffdfffffff5f7ffffdfff7fdffffddfff7ddf7ffffffff7ffff75ff7ffdf7fffddffff5ff5fffffff77ffffffd7fdfdf75ffff75dfff7fffdff5fffff7f7fdfdffff75f7ffffdf5ff5ffdd77d7fdffffdfffdf7f7dfffdf7ffdff7ffdfffdfff7fdfff7ff7fdfdf7df7fdffffddf7ff5fffdfff7ffffff5f77ffddffdf7fffff7f7fdfdffdff5fffffff77df7f77f77ffff7dffdf77dfffffff7ffdf7ddfffffd75ffff77df7f7dffdffff75f77f7ddffffffffdffdffdf5ffdff7f7fdffff7dfff77fffdfdff7dfdffff7ff7df7ddffff7d7fdffdf7dfdfffdf7d7ff7fdf7f7df77f7dfffdf7ffddffdfddfdff7ff5dffffff77ffdf7ffffdffdfddfdf7fd7fd7ff7fff7f7dffffffff5dfdf7fffff7dd7ddfffffd7ffffdf5dffffff77ffff7dff5ff7dffd7df77ffdf7dff7ffff77fffff7d77dfdf7dffdf75ffffffff7ff7ff5fffd7fdfddffffdfffffdffddffffddf7f7ffffff5fffff7f7fff7df5f7ff77ffff77dfff7ff7ff7dff7ffdfffd7ffffdfddf7ff7ff7f7dffddf7f77fffffdfffdffffdd7fd7fdffff7ff5dffffdf77ff5ff5ff7ffff7fffff7fdf7f7dfffdfdff5ffffffdf7ff5f7fff7d7df7fdf7fffffff7fdfdff7fffdfff7ddf7ff5ffff77ffff77df7ff7f77ffdf7ddfdfffff7f7ffffff5fffdffd7ff7fdfff75dffffdd7ffffff7f7ffffdffdfff7dd7fdfdff5ffdfffd77f7df77ffff7ff7fffdffddfdf77f7fd7dfffff7f77d7ff7fd7dfffff5ffffffd7fffffffdf7fffdfdff5f7fff7dfff77ff7ff5f7ff7ddffdf7f7ff77dffd7fffdf77dffd7ffffdfdff5fffdffdf7ff5f77dffdfff7ffffffff77f7dffdff7ffdf7ff7df75fffff5d7fd7dff7df7ffdf7ffffdf5dfff77f7fffdff5dffffdfffd7ff7dffdf77ff7dfdffddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdffff7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff7d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdfff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff75df5f75ffff7fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7dfdf7dd77fffdf5ff5ff7d7fd7ddffdf7f7df77ffdf7ddfdff7f77ffff75dfff75dfff7fd75ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5f7dff7dffff5ffdf77f77f7ff75dfdf77d7fd7fdfddfdf77df7f7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f75d750

private theorem mask_eq : mask = maskData := by decide +kernel

/-- Five bits per index `p / 2`, encoding the small witnesses for odd primes. -/
private def hintData : ℕ :=
  0x580050080000002000020004000c0000040001600000b1800000000000050004000c0000c001000501c40180000000000c002dc000004b00000280021800000960014030000001c0010000280020006010000000050006000802000050000018000180400000000000180a201c0000000100b10140000000b80000146058c00000430000005c0000040000000080b000110080010000100600140010000180000140000800000600022000c05000000086000800100420000010000000a200800380055801d00040000020006b0004000c000004000c0000000000a20000000c0058060002201000018000003a02880200005000405800210000008a0000030000500c0000c00580a00080018000280050344000007000400000000805100e000000014000004300c001dc001000500040000025800200c6010000000400000018c021000000ae001400100a00080018c000026200060100000000202c40288020000300040180051004000c6000800180420080010c00100620084010840

private def hint (p : ℕ) : ℕ := Nat.mod (Nat.shiftRight hintData (Nat.mul 5 (Nat.div p 2))) 32

private def checkAt (bits p : ℕ) : Bool :=
  Nat.ble p 2 || !(checkPrime bits p) || checkPair bits p (hint p)

private def Block (j : ℕ) : Prop := allBelow (fun i => checkAt maskData (Nat.add (Nat.mul 102 j) i)) 102 = true

private instance (j : ℕ) : Decidable (Block j) := by unfold Block; infer_instance

private theorem block0 : Block 0 := by decide +kernel
private theorem block1 : Block 1 := by decide +kernel
private theorem block2 : Block 2 := by decide +kernel
private theorem block3 : Block 3 := by decide +kernel
private theorem block4 : Block 4 := by decide +kernel
private theorem block5 : Block 5 := by decide +kernel
private theorem block6 : Block 6 := by decide +kernel
private theorem block7 : Block 7 := by decide +kernel
private theorem block8 : Block 8 := by decide +kernel
private theorem block9 : Block 9 := by decide +kernel
private theorem block10 : Block 10 := by decide +kernel
private theorem block11 : Block 11 := by decide +kernel

private theorem search_covers (p : ℕ) (hp : p < 1224) (h2 : 2 < p) (hprime : p.Prime) :
    ∃ r q : ℕ, Rep p r q := by
  have hb (j : ℕ) (hj : j < 12) : Block j := by
    interval_cases j
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
  have he : 102 * (p / 102) + p % 102 = p := Nat.div_add_mod p 102
  have hc := (allBelow_spec _ _).1 (hb (p / 102) (by omega)) (p % 102) (Nat.mod_lt _ (by decide))
  change checkAt maskData (102 * (p / 102) + p % 102) = true at hc
  rw [he, ← mask_eq] at hc
  have hcp : checkPrime mask p = true := (checkPrime_spec p (by omega)).2 hprime
  have hle : ¬ p ≤ 2 := by omega
  simp only [checkAt, Nat.ble_eq, Bool.or_eq_true, hle, hcp, Bool.not_true, Bool.false_eq_true, false_or] at hc
  exact ⟨hint p, qFor p (hint p), checkPair_spec p (hint p) hc⟩

private def primePred (i : ℕ) : Prop := checkPrime maskData i = true
private instance (i : ℕ) : Decidable (primePred i) := by unfold primePred; infer_instance

private theorem count0 : Nat.count (fun i => primePred (0 + i)) 102 = 26 := by decide +kernel
private theorem count1 : Nat.count (fun i => primePred (102 + i)) 102 = 20 := by decide +kernel
private theorem count2 : Nat.count (fun i => primePred (204 + i)) 102 = 16 := by decide +kernel
private theorem count3 : Nat.count (fun i => primePred (306 + i)) 102 = 17 := by decide +kernel
private theorem count4 : Nat.count (fun i => primePred (408 + i)) 102 = 18 := by decide +kernel
private theorem count5 : Nat.count (fun i => primePred (510 + i)) 102 = 14 := by decide +kernel
private theorem count6 : Nat.count (fun i => primePred (612 + i)) 102 = 16 := by decide +kernel
private theorem count7 : Nat.count (fun i => primePred (714 + i)) 102 = 14 := by decide +kernel
private theorem count8 : Nat.count (fun i => primePred (816 + i)) 102 = 15 := by decide +kernel
private theorem count9 : Nat.count (fun i => primePred (918 + i)) 102 = 15 := by decide +kernel
private theorem count10 : Nat.count (fun i => primePred (1020 + i)) 102 = 16 := by decide +kernel
private theorem count11 : Nat.count (fun i => primePred (1122 + i)) 102 = 13 := by decide +kernel

private theorem fast_count : Nat.count primePred 1224 = 200 := by
  rw [show (1224 : ℕ) = 1122 + 102 by decide, Nat.count_add, count11]
  rw [show (1122 : ℕ) = 1020 + 102 by decide, Nat.count_add, count10]
  rw [show (1020 : ℕ) = 918 + 102 by decide, Nat.count_add, count9]
  rw [show (918 : ℕ) = 816 + 102 by decide, Nat.count_add, count8]
  rw [show (816 : ℕ) = 714 + 102 by decide, Nat.count_add, count7]
  rw [show (714 : ℕ) = 612 + 102 by decide, Nat.count_add, count6]
  rw [show (612 : ℕ) = 510 + 102 by decide, Nat.count_add, count5]
  rw [show (510 : ℕ) = 408 + 102 by decide, Nat.count_add, count4]
  rw [show (408 : ℕ) = 306 + 102 by decide, Nat.count_add, count3]
  rw [show (306 : ℕ) = 204 + 102 by decide, Nat.count_add, count2]
  rw [show (204 : ℕ) = 102 + 102 by decide, Nat.count_add, count1]
  have hc : Nat.count primePred 102 = Nat.count (fun n => primePred (0 + n)) 102 := by simp
  rw [hc, count0]

private theorem count_bound : 200 ≤ Nat.count Nat.Prime 1224 := by
  rw [← fast_count, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro i hi
  have ⟨hlt, hp⟩ := Finset.mem_filter.mp hi
  have he : checkPrime mask i = true := by simpa only [primePred, mask_eq] using hp
  exact Finset.mem_filter.mpr ⟨hlt, (checkPrime_spec i (by have := Finset.mem_range.mp hlt; omega)).1 he⟩

end RassiasFinite

open OMA.S_oeis_a277879 RassiasFinite in
theorem OMA.solution : OMA.R_oeis_a277879_R1.H1 := by
  intro n hn h200
  have hlt : prime n < 1224 := Nat.nth_lt_of_lt_count (show n - 1 < Nat.count Nat.Prime 1224 by
    have := count_bound
    omega)
  have hp : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have h2 : 2 < prime n := by
    have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n - 1 by omega)
    simpa only [Nat.nth_prime_zero_eq_two, prime] using hm
  exact search_covers (prime n) hlt h2 hp
