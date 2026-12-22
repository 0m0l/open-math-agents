import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1

-- Step OeisA247824.conjecture_1.R1.H1.R1.H1: hypothesis H1 of reduction OeisA247824.conjecture_1.R1.H1.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 300 →     ({ m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }).Nonempty
-- Method: for each n ≤ 300 the packed table `WP` gives the least witness m (the largest is 7351, at index 7350 the
-- prime is 74527) and the slot in the packed table `PK` holding prime(m - 1); slots 0, ..., 299 hold prime(0), ..., prime(299).
-- Each n is checked by `wok`: 0 < m and (m + n) divides prime(m - 1) + prime(n - 1). Minimality is not used.
-- Primes below NN = 74600 are classified by a sieve computed in the kernel on big numbers: the mask `CC` has bits 0, 1
-- and, for each prime d < 274, the multiples d*d + d*t, each written in closed form as a shifted geometric sum; below NN
-- the clear bits are exactly the primes (`CC_prime`). The 388 slots of `PK` (the needed primes plus checkpoints, so that
-- consecutive entries are at most 2000 apart) are pinned by incremental counting: between consecutive entries the clear
-- bits of a window of `CC` are counted (`pz`), giving `Nat.count Nat.Prime`, then `Nat.nth_count`. The table is checked
-- in 10 chunks and the rows in 5 chunks, each under `decide +kernel`.
-- The sieve, the trial-division test `td`/`isPr` (used only to confirm the list of primes below 274) and the incremental
-- prime-count pinning are adapted from @mkahugu's earlier proofs.

namespace OMA.A247824H1

/-- The primes below 274. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271]

/-- Trial division: `td n fuel d` is `true` when no `k` with `d ≤ k < d + fuel` and `k * k ≤ n` divides `n`. -/
def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && td n fuel (d + 1))

/-- Primality by trial division up to the square root. -/
def isPr (n : ℕ) : Bool := 2 ≤ n && td n n 2

theorem td_complete {n : ℕ} (hp : n.Prime) : ∀ fuel d, 2 ≤ d → td n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨fun h0 => ?_, ih (d + 1) (by omega)⟩
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · subst h; nlinarith

theorem isPr_complete {n : ℕ} (hp : n.Prime) : isPr n = true := by
  simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]

theorem PL_complete : ∀ m < 274, isPr m = true → m ∈ PL := by decide +kernel

theorem PL_two_le : ∀ d ∈ PL, 2 ≤ d := by decide +kernel

/-- `g d c = 2 ^ 0 + 2 ^ d + ... + 2 ^ (d * (c - 1))`: the bits at the first `c` multiples of `d`. -/
def g (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => g d c + 2 ^ (d * c)

theorem g_lt (d : ℕ) (hd : 1 ≤ d) : ∀ c, g d c < 2 ^ (d * c)
  | 0 => by simp [g]
  | c + 1 => by
    have := g_lt d hd c
    have h2 : 2 ^ (d * (c + 1)) = 2 ^ (d * c) * 2 ^ d := by rw [Nat.mul_succ, pow_add]
    have h3 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    rw [g, h2]; nlinarith

theorem g_bit (d : ℕ) (hd : 1 ≤ d) : ∀ c k, (g d c).testBit k = true ↔ ∃ t < c, k = d * t
  | 0, k => by simp [g]
  | c + 1, k => by
    have hl := g_lt d hd c
    rw [g, Nat.add_comm]
    rcases lt_trichotomy k (d * c) with h | h | h
    · rw [Nat.testBit_two_pow_add_gt h, g_bit d hd c k]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t, ?_, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | h'
        · exact h'
        · subst h'; omega
    · subst h
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hl]
      simp only [Bool.not_false, true_iff]
      exact ⟨c, by omega, rfl⟩
    · have hb : 2 ^ (d * c) + g d c < 2 ^ k := by
        calc 2 ^ (d * c) + g d c < 2 ^ (d * c) * 2 := by omega
          _ = 2 ^ (d * c + 1) := by rw [pow_succ]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
      rw [Nat.testBit_eq_false_of_lt hb]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro t ht hk
      have : d * t ≤ d * c := Nat.mul_le_mul_left d (by omega)
      omega

theorem g_mul (d : ℕ) (hd : 1 ≤ d) : ∀ c, g d c * (2 ^ d - 1) + 1 = 2 ^ (d * c)
  | 0 => by simp [g]
  | c + 1 => by
    have ih := g_mul d hd c
    have h2 : 2 ^ (d * (c + 1)) = 2 ^ (d * c) * 2 ^ d := by rw [Nat.mul_succ, pow_add]
    obtain ⟨e, he1, he2⟩ : ∃ e, 2 ^ d - 1 = e ∧ 2 ^ d = e + 1 :=
      ⟨2 ^ d - 1, rfl, by have := Nat.one_le_two_pow (n := d); omega⟩
    rw [g, h2]
    rw [he1] at ih ⊢
    rw [he2, ← ih]; ring

theorem g_eq (d : ℕ) (hd : 1 ≤ d) (c : ℕ) : (2 ^ (d * c) - 1) / (2 ^ d - 1) = g d c := by
  have h := g_mul d hd c
  have hp : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  apply Nat.div_eq_of_eq_mul_left hp; omega

/-- The sieve range: every number below `NN` is classified. -/
def NN : ℕ := 74600

/-- Number of multiples of `d` marked from `d * d` on, enough to pass `NN`. -/
def cnt (d : ℕ) : ℕ := (NN - d * d) / d + 1

/-- Bit mask of the multiples `d * d + d * t` with `t < cnt d`, computed in closed form. -/
def mk (d : ℕ) : ℕ := ((2 ^ (d * cnt d) - 1) / (2 ^ d - 1)) <<< (d * d)

theorem mk_bit (d k : ℕ) (hd : 1 ≤ d) : (mk d).testBit k = true ↔ d * d ≤ k ∧ ∃ t < cnt d, k - d * d = d * t := by
  rw [mk, g_eq d hd, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, g_bit d hd]

/-- The composite mask: bits `0` and `1`, and the multiples of each `d` in `PL` from `d * d` on. -/
def CC : ℕ := PL.foldr (fun d acc => acc ||| mk d) 3

theorem CC_bit_aux (k : ℕ) : ∀ L : List ℕ, (L.foldr (fun d acc => acc ||| mk d) 3).testBit k = true ↔
    k < 2 ∨ ∃ d ∈ L, (mk d).testBit k = true
  | [] => by
    simp only [List.foldr_nil, List.not_mem_nil, false_and, exists_false, or_false]
    constructor
    · intro h; by_contra h'
      rw [Nat.testBit_eq_false_of_lt (show 3 < 2 ^ k from by
        calc 3 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))] at h
      exact absurd h (by simp)
    · intro h; interval_cases k <;> decide
  | a :: L => by
    rw [List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true, CC_bit_aux k L]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

/-- Below `NN`, the clear bits of `CC` are exactly the primes. -/
theorem CC_prime (k : ℕ) (hk : k < NN) : CC.testBit k = false ↔ k.Prime := by
  rw [← Bool.not_eq_true, CC, CC_bit_aux]
  constructor
  · intro h
    have h2 : 2 ≤ k := by by_contra h2; exact h (Or.inl (by omega))
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hm := Nat.minFac_prime (show k ≠ 1 by omega)
    have hm2 := hm.two_le
    have hkk : k.minFac * k.minFac ≤ k := by nlinarith [hsq]
    have h274 : k.minFac < 274 := by
      by_contra h'; have : 274 * 274 ≤ k.minFac * k.minFac := Nat.mul_le_mul (by omega) (by omega)
      simp only [NN] at hk; omega
    apply h; right
    refine ⟨k.minFac, PL_complete _ h274 (isPr_complete hm), (mk_bit _ _ (by omega)).2 ⟨hkk, ?_⟩⟩
    obtain ⟨q, hq⟩ := Nat.minFac_dvd k
    refine ⟨q - k.minFac, ?_, ?_⟩
    · simp only [cnt, NN] at hk ⊢
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
      have : k.minFac * (q - k.minFac) = k - k.minFac * k.minFac := by rw [Nat.mul_sub]; omega
      rw [Nat.mul_comm] at this; omega
    · rw [Nat.mul_sub]; omega
  · intro hp h
    rcases h with h | ⟨d, hd, hb⟩
    · have := hp.two_le; omega
    · have h2 := PL_two_le d hd
      obtain ⟨hdd, t, _, ht⟩ := (mk_bit d k (by omega)).1 hb
      have hdk : d ∣ k := ⟨d + t, by rw [Nat.mul_add]; omega⟩
      rcases hp.eq_one_or_self_of_dvd d hdk with h' | h'
      · omega
      · subst h'; nlinarith

/-- `pz w l` counts the clear bits of `w` among bits `0, ..., l - 1`. -/
def pz (w l : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ r w => (1 - w % 2) + r (w / 2)) l w

theorem pz_eq : ∀ l w, pz w l = Nat.count (fun i => w.testBit i = false) l
  | 0, w => by simp [pz]
  | l + 1, w => by
    have ih := pz_eq l (w / 2)
    have e : pz w (l + 1) = (1 - w % 2) + pz (w / 2) l := rfl
    rw [e, ih, Nat.count_succ']
    simp only [Nat.testBit_succ, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [h, Nat.add_comm]

theorem count_congr' {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] :
    ∀ l, (∀ i < l, (p i ↔ q i)) → Nat.count p l = Nat.count q l
  | 0, _ => by simp
  | l + 1, h => by
    rw [Nat.count_succ, Nat.count_succ, count_congr' l (fun i hi => h i (by omega))]
    by_cases hp : p l
    · simp [hp, (h l (by omega)).1 hp]
    · simp [hp, mt (h l (by omega)).2 hp]

/-- The window of `CC` at bits `a, ..., a + l - 1`. -/
def win (a l : ℕ) : ℕ := (CC >>> a) % 2 ^ l

theorem count_step (a l : ℕ) (h : a + l ≤ NN) : Nat.count Nat.Prime (a + l) = Nat.count Nat.Prime a + pz (win a l) l := by
  rw [Nat.count_add, pz_eq]
  congr 1
  apply count_congr' l
  intro i hi
  rw [win, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, ← CC_prime (a + i) (by omega)]
  simp [hi]

/-- `Good x`: `x.1` is prime and exactly `x.2` primes lie below it, so `x.1` is the `x.2`-th prime (0-indexed). -/
def Good (x : ℕ × ℕ) : Prop := Nat.count Nat.Prime x.1 = x.2 ∧ x.1.Prime

theorem good_nth {x : ℕ × ℕ} (h : Good x) : Nat.nth Nat.Prime x.2 = x.1 := by
  rw [← h.1]; exact Nat.nth_count h.2


/-- The table: slot `j` (34 bits from bit `34 * j`) holds a prime `p` (low 17 bits) and its index `i`. -/
def PK : ℕ :=
  0x38004c000c00110002800340008000b00018001c0004000500008000c00000002 |||
  0x7800d4001c002f0006800ac001800290005800940014001f00048007400100017 <<< 272 |||
  0xb80164002c0053000a8013c0028004900098011c002400430008800f40020003b <<< 544 |||
  0xf8020c003c007f000e801c40038006d000d801ac00340067000c8019400300061 <<< 816 |||
  0x13802b4004c00a700128028c0048009d00118025c0044009500108022c00400089 <<< 1088 |||
  0x178037c005c00d300168031c005800c5001580304005400bf0014802d4005000b3 <<< 1360 |||
  0x1b8041c006c0101001a803ec006800f10019803bc006400e9001880394006000e3 <<< 1632 |||
  0x1f804dc007c0133001e804940078011b001d8046400740115001c8043c0070010d <<< 1904 |||
  0x238059c008c01610022805740088015b0021805440084014b0020804f400800139 <<< 2176 |||
  0x2780664009c0191002680634009801850025805fc0094017b0024805d40090016f <<< 2448 |||
  0x2b8072400ac01c1002a806ec00a801b70029806c400a401af00288069400a001a3 <<< 2720 |||
  0x2f807dc00bc01f3002e807ac00b801e7002d8077c00b401d3002c8073c00b001cd <<< 2992 |||
  0x33808e400cc02330032808b400c8022300318087400c4020b00308082400c001fd <<< 3264 |||
  0x378099400dc025f00368096400d8025700358094400d4024b00348090400d0023b <<< 3536 |||
  0x3b80a4c00ec028d003a80a1c00e80283003980a0400e402770038809ac00e00269 <<< 3808 |||
  0x3f80b3c00fc02c5003e80af400f802b3003d80aac00f402a5003c80a8400f00295 <<< 4080 |||
  0x4380c04010c02f9004280bd4010802ef004180b9c010402e3004080b74010002d7 <<< 4352 |||
  0x4780cec011c0337004680cd40118032b004580ca40114031d004480c4c01100305 <<< 4624 |||
  0x4b80dc4012c036d004a80d7c0128035b004980d6401240355004880d1c0120033d <<< 4896 |||
  0x4f80eb4013c03a9004e80e8401380397004d80e3c0134038b004c80ddc01300373 <<< 5168 |||
  0x5380f94014c03df005280f5c014803d1005180f2c014403c7005080ee4014003b3 <<< 5440 |||
  0x5781064015c040f00568102401580407005580ff4015403fb005480fd4015003f1 <<< 5712 |||
  0x5b81124016c0445005a8110c0168043f0059810b4016404270058810940160041b <<< 5984 |||
  0x5f8122c017c0481005e811fc01780469005d8118c0174045d005c811540170044f <<< 6256 |||
  0x638131c018c04c10062812f4018804b10061812a4018404a300608127401800493 <<< 6528 |||
  0x678140c019c04ff0066813f4019804eb006581384019404d500648133c019004cd <<< 6800 |||
  0x6b814a401ac0527006a8146c01a8051700698145401a4051100688142c01a00509 <<< 7072 |||
  0x6f8163c01bc0581006e815dc01b80565006d8157401b40557006c8154401b0052f <<< 7344 |||
  0x73816cc01cc05ad0072816ac01c805a700718167c01c4059900708165401c00593 <<< 7616 |||
  0x778179c01dc05db00768175401d805d100758173c01d405cb00748172401d005bf <<< 7888 |||
  0x7b8188c01ec061f007a8185c01e8061100798183401e406070078817ec01e005f3 <<< 8160 |||
  0x7f8194c01fc064d007e8192401f80647007d8190401f4063d007c818bc01f0062b <<< 8432 |||
  0x8381a74020c0685008281a0c0208067f0081819e40204066500808196c02000655 <<< 8704 |||
  0x8781b4c021c06cd008681b14021806bb008581ae4021406ad008481a8c021006a1 <<< 8976 |||
  0x8b81c4c022c0709008a81bf4022806fb008981bdc022406f1008881b7c022006d9 <<< 9248 |||
  0x8f81d54023c0751008e81d3c0238074b008d81d1402340737008c81c9c0230071f <<< 9520 |||
  0x9381e74024c078d009281e2c02480779009181dcc0244076d009081d8402400757 <<< 9792 |||
  0x11003d64043a0f4d010d83d0c042a0f0b009581f0c025407bb009481ed40250079f <<< 10064 |||
  0x11783f64045c0fd3011683f4404580fbb011503ecc04500fa7011303e84044a0f95 <<< 10336 |||
  0x120041e4047e1073011f041a4047a1051011e040fc04741039011b0407c046a100f <<< 10608 |||
  0x128043cc049e10f10125842ec049410b1012304274048a109301220424404861087 <<< 10880 |||
  0x2920a9540a462a4f02850a57409ee2881020b882c4067c18e5012a0445404a41105 <<< 11152 |||
  0x2b78b47c0ad02ce102b28b32c0a682ae302988ab140a602abb02978aae40a4e2a6b <<< 11424 |||
  0x51e9703c12ea54490456131e40fca44ad038c8f37c0c8e351d02b98b5340ae02d3b <<< 11696 |||
  0x6499cf9c191c73bd06449ce14190c736105e01ae5417686b2305d79ab8415fa63d9 <<< 11968 |||
  0x93aac854237aaa4d087ea8a0c20889ab707c7a4b9c1da08b21070b20dbc1a9c7bb3 <<< 12240 |||
  0xc15bc11c2f02e8790b62b82e42c08d8fb0aa8344bc2936c95f09f23065c2650b9dd <<< 12512 |||
  0xe3447ecc376d17f70d7ec40ec35c10ec10d68c385c348707a50cc5bff6431b8f80b <<< 12784 |||
  0xe5b48c7c391f21930e424843c38ef2077 <<< 13056

theorem good_of_count_step {x : ℕ × ℕ} {p i : ℕ} (hc : Nat.count Nat.Prime p = i) (h1 : p < x.1) (h2 : x.1 < NN)
    (h3 : CC.testBit x.1 = false) (h4 : i ≤ x.2) (h5 : pz (win p (x.1 - p)) (x.1 - p) = x.2 - i) : Good x := by
  refine ⟨?_, (CC_prime x.1 h2).1 h3⟩
  have := count_step p (x.1 - p) (by omega)
  rw [Nat.add_sub_cancel' (by omega), hc, h5] at this; omega

/-- The entry at the bottom of `X`: the prime in bits 0 to 16 and its index in bits 17 to 33. -/
def ent (X : ℕ) : ℕ × ℕ := (X % 2 ^ 17, (X >>> 17) % 2 ^ 17)

/-- Slot `j` of the table `PK`. -/
def slot (j : ℕ) : ℕ × ℕ := ent (PK >>> (34 * j))

/-- `stp x p i`: `p < x.1 < NN`, `x.1` is clear in `CC`, and exactly `x.2 - i` clear bits of `CC` lie in `[p, x.1)`. -/
def stp (x : ℕ × ℕ) (p i : ℕ) : Bool :=
  p < x.1 && x.1 < NN && !CC.testBit x.1 && i ≤ x.2 && pz (win p (x.1 - p)) (x.1 - p) == x.2 - i

theorem stp_sound {x : ℕ × ℕ} {p i : ℕ} (hc : Nat.count Nat.Prime p = i) (h : stp x p i = true) : Good x := by
  simp only [stp, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact good_of_count_step hc h1 h2 h3 h4 h5

/-- `ckp c X p i`: starting from `(p, i)`, the `c` entries at the bottom of `X` (34 bits each) pass `stp` in turn,
each one checked against the previous entry. -/
def ckp (c : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun _ r X p i => stp (ent X) p i && r (X >>> 34) (ent X).1 (ent X).2) c

theorem ckp_sound : ∀ (c X p i : ℕ), Nat.count Nat.Prime p = i → ckp c X p i = true →
    ∀ j < c, Good (ent (X >>> (34 * j)))
  | 0, _, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | c + 1, X, p, i, hc, h, j, hj => by
    have e : ckp (c + 1) X p i = (stp (ent X) p i && ckp c (X >>> 34) (ent X).1 (ent X).2) := rfl
    rw [e, Bool.and_eq_true] at h
    have g := stp_sound hc h.1
    cases j with
    | zero => rw [Nat.mul_zero, Nat.shiftRight_zero]; exact g
    | succ j =>
      have := ckp_sound c (X >>> 34) _ _ g.1 h.2 j (by omega)
      rwa [← Nat.shiftRight_add, show 34 + 34 * j = 34 * (j + 1) by ring] at this

theorem ckp_slot (c s p i : ℕ) (hc : Nat.count Nat.Prime p = i) (h : ckp c (PK >>> (34 * s)) p i = true) :
    ∀ j < c, Good (slot (s + j)) := by
  intro j hj
  have := ckp_sound c _ p i hc h j hj
  rw [← Nat.shiftRight_add, ← Nat.mul_add] at this
  exact this


theorem c0 : ∀ j < 40, Good (slot (0 + j)) := ckp_slot 40 0 0 0 (by simp) (by decide +kernel)

theorem c1 : ∀ j < 40, Good (slot (40 + j)) :=
  ckp_slot 40 40 (slot 39).1 (slot 39).2 (c0 39 (by norm_num)).1 (by decide +kernel)

theorem c2 : ∀ j < 40, Good (slot (80 + j)) :=
  ckp_slot 40 80 (slot 79).1 (slot 79).2 (c1 39 (by norm_num)).1 (by decide +kernel)

theorem c3 : ∀ j < 40, Good (slot (120 + j)) :=
  ckp_slot 40 120 (slot 119).1 (slot 119).2 (c2 39 (by norm_num)).1 (by decide +kernel)

theorem c4 : ∀ j < 40, Good (slot (160 + j)) :=
  ckp_slot 40 160 (slot 159).1 (slot 159).2 (c3 39 (by norm_num)).1 (by decide +kernel)

theorem c5 : ∀ j < 40, Good (slot (200 + j)) :=
  ckp_slot 40 200 (slot 199).1 (slot 199).2 (c4 39 (by norm_num)).1 (by decide +kernel)

theorem c6 : ∀ j < 40, Good (slot (240 + j)) :=
  ckp_slot 40 240 (slot 239).1 (slot 239).2 (c5 39 (by norm_num)).1 (by decide +kernel)

theorem c7 : ∀ j < 40, Good (slot (280 + j)) :=
  ckp_slot 40 280 (slot 279).1 (slot 279).2 (c6 39 (by norm_num)).1 (by decide +kernel)

theorem c8 : ∀ j < 40, Good (slot (320 + j)) :=
  ckp_slot 40 320 (slot 319).1 (slot 319).2 (c7 39 (by norm_num)).1 (by decide +kernel)

theorem c9 : ∀ j < 28, Good (slot (360 + j)) :=
  ckp_slot 28 360 (slot 359).1 (slot 359).2 (c8 39 (by norm_num)).1 (by decide +kernel)

theorem hE (j : ℕ) (hj : j < 388) : Good (slot j) := by
  by_cases a0 : j < 40
  · have := c0 (j - 0) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases a1 : j < 80
  · have := c1 (j - 40) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases a2 : j < 120
  · have := c2 (j - 80) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases a3 : j < 160
  · have := c3 (j - 120) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases a4 : j < 200
  · have := c4 (j - 160) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases a5 : j < 240
  · have := c5 (j - 200) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases a6 : j < 280
  · have := c6 (j - 240) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases a7 : j < 320
  · have := c7 (j - 280) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases a8 : j < 360
  · have := c8 (j - 320) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this
  · have := c9 (j - 360) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this

/-- Row `n` (22 bits from bit `22 * (n - 1)`): the least witness `m` (low 13 bits) and the slot of `prime (m - 1)`. -/
def WP : ℕ :=
  0x41800d0580304e0280780404a026008008020020200140800502001400001 |||
  0x1180904402311008c4a02611008c44023128098440230180101400b0000041400b <<< 264 |||
  0x1000c060040c0064020020c00643001911809046024100084400210f007c3c01f <<< 528 |||
  0x2b8160bc05f308188c40636f037cbc05f038021ba0de0380200a00602801806004 <<< 792 |||
  0x2d8171c00e12d8170a40532b8161c20e22d8170bc05f2e8178b805d2e8179ba0de <<< 1056 |||
  0x708388880456f037c8c0472481289404b298150b405b278141bc0df2b8160b805d <<< 1320 |||
  0x18010700396f037c080051f8101c20e200800884043000004840430000048c047 <<< 1584 |||
  0x580301400b038020100091a80d880041018010700390280180800501801008005 <<< 1848 |||
  0x6e0375b80ddbdeb4a8824b6e0375b80dd6e03769a50b9e08f81c00f0a80581400b <<< 2112 |||
  0xa79496a05289f09027a23f6e0376822457683ba82245a00912f9ae1a10919b80dd <<< 2376 |||
  0xa894c27e241a914c67a23fb0aec1b20da6e0376a6532a994caa4531a71491da0ee <<< 2640 |||
  0x67033d9e0d06883499e0d06883499c0cf66833ac6bc1beebfac4bb5aa14d6a2530 <<< 2904 |||
  0x6283198c0c767033d9e0d0688349980cd67033d9e0d0688349980cd67033d9a0ce <<< 3168 |||
  0x5e82f97a0be600305800c16003057a0be620315880c5620315820c26203158c0c7 <<< 3432 |||
  0x5e82f97a0be5f02fd7a0be5f02fd7a0be5e82f97c0bf5e82f97c0bf5f02fe82245 <<< 3696 |||
  0x51028d520aa51028e92255a30942902535f02fd7c0bf5f02fe8e2515a02d56a0b6 <<< 3960 |||
  0x3001c080050200140a0060280180a00603001c080050180100600401801004003 <<< 4224 |||
  0x3001c0e0080280180c007038020100090400241400b05002c1800d0680380e008 <<< 4488 |||
  0x1480a85202a1600b45a02e1d80f05202a0e80782c0170a0054280150a00540c007 <<< 4752 |||
  0x1480a83801d0e00743a01e1480a85802d1680b85802d0e80783a01e1480a85802d <<< 5016 |||
  0xab95c2aa5661e00f68824b1e00f6ac5691e00f47803d9e08fa722371d80f05a02e <<< 5280 |||
  0xb2b22a86247a289328824bb2b2287803d1d80f07603c1e00f47803da1091a8824b <<< 5544 |||
  0x9c08da7623d9e08fa72237ac95d27423bc071e2b2574b3b252ccc8fac95d272237 <<< 5808 |||
  0x98089a64229c0f2166822d9688726622b9a88ba622279c08db03c85ac15c6b2574 <<< 6072 |||
  0x96085a5e22196085a6822d97087b07cb79688726c22f9b88c264229c1724262227 <<< 6336

/-- Row `n` of `WP`. -/
def wr (n : ℕ) : ℕ := (WP >>> (22 * (n - 1))) % 2 ^ 22

/-- The witness `m` for `n`. -/
def wm (n : ℕ) : ℕ := wr n % 2 ^ 13

/-- The slot of `PK` holding `prime (wm n - 1)`. -/
def wj (n : ℕ) : ℕ := wr n / 2 ^ 13

/-- The check for `n`: both slots are pinned, they hold `prime (n - 1)` and `prime (m - 1)`, `0 < m`, and
`m + n` divides `prime (m - 1) + prime (n - 1)`. -/
def wok (n : ℕ) : Bool :=
  n - 1 < 388 && wj n < 388 && (slot (n - 1)).2 == n - 1 && (slot (wj n)).2 == wm n - 1 && 0 < wm n &&
    ((slot (wj n)).1 + (slot (n - 1)).1) % (wm n + n) == 0


theorem w0 : (List.range' 1 60).all wok = true := by decide +kernel

theorem w1 : (List.range' 61 60).all wok = true := by decide +kernel

theorem w2 : (List.range' 121 60).all wok = true := by decide +kernel

theorem w3 : (List.range' 181 60).all wok = true := by decide +kernel

theorem w4 : (List.range' 241 60).all wok = true := by decide +kernel

theorem wk (n : ℕ) (h0 : 0 < n) (h1 : n ≤ 300) : wok n = true := by
  have key : ∀ a c, (List.range' a c).all wok = true → a ≤ n → n < a + c → wok n = true :=
    fun a c h ha hb => List.all_eq_true.1 h n (List.mem_range'_1.2 ⟨ha, hb⟩)
  by_cases b0 : n < 61
  · exact key _ _ w0 (by omega) b0
  by_cases b1 : n < 121
  · exact key _ _ w1 (by omega) b1
  by_cases b2 : n < 181
  · exact key _ _ w2 (by omega) b2
  by_cases b3 : n < 241
  · exact key _ _ w3 (by omega) b3
  · exact key _ _ w4 (by omega) (by omega)

end OMA.A247824H1

open OMA.A247824H1 in
theorem OMA.solution : OMA.R_OeisA247824_conjecture_1_R1_H1_R1.H1 := by
  intro n h0 h1
  have hw := wk n h0 h1
  simp only [wok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨hl1, hl2⟩, ha⟩, hb⟩, hm⟩, hd⟩ := hw
  have ga := good_nth (hE _ hl1)
  have gb := good_nth (hE _ hl2)
  rw [ha] at ga
  rw [hb] at gb
  refine ⟨wm n, hm, ?_⟩
  show wm n + n ∣ Nat.nth Nat.Prime (wm n - 1) + Nat.nth Nat.Prime (n - 1)
  rw [ga, gb]
  exact Nat.dvd_of_mod_eq_zero hd
