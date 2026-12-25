import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R2

-- Credit: @bigdegenenergy

/-!
A reverse unit propagation certificate checks the center reflection case.
The bit mask soundness lemmas come from the earlier Green14 W(3,17) checker.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R2_H1

private def Avoid (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Nat), 0 < d → 12 ≤ a → a + (if b then 2 else 16) * d ≤ 266 →
    ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b

private def NearMirror (c : Nat → Bool) : Prop :=
  ∀ i : Nat, 23 ≤ i → i ≤ 255 → c (278 - i) = c i

private def fold (i : Nat) : Nat :=
  if 23 ≤ i ∧ i ≤ 255 then min i (278 - i) else i

private theorem fold_spec {c : Nat → Bool} (h : NearMirror c) (i : Nat) :
    c (fold i) = c i := by
  unfold fold
  split
  · rename_i hi
    by_cases he : i ≤ 278 - i
    · rw [min_eq_left he]
    · rw [min_eq_right (by omega : 278 - i ≤ i)]
      exact h i hi.1 hi.2
  · rfl

private def literal (c : Nat → Bool) (l : Nat) : Prop :=
  c (l / 2) = (l % 2 == 1)

private def flip (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

private theorem flip_false (c : Nat → Bool) {l : Nat} (h : literal c l) :
    ¬ literal c (flip l) := by
  unfold literal at h ⊢
  unfold flip
  split <;> rename_i hParity
  · rw [show (l + 1) / 2 = l / 2 by omega, show (l + 1) % 2 = 1 by omega, h]
    simp [hParity]
  · rw [show (l - 1) / 2 = l / 2 by omega, show (l - 1) % 2 = 0 by omega, h]
    simp [show l % 2 = 1 by omega]

private def Satisfied (c : Nat → Bool) (m : Nat) : Prop :=
  ∃ l, m.testBit l = true ∧ literal c l

private def Falsified (c : Nat → Bool) (m : Nat) : Prop :=
  ∀ l, m.testBit l = true → ¬ literal c l

private inductive Valid (c : Nat → Bool) : List Nat → Prop
  | nil : Valid c []
  | cons : Satisfied c m → Valid c ms → Valid c (m :: ms)

private def remaining (clause knownFalse : Nat) : Nat := clause ^^^ (clause &&& knownFalse)

private theorem remaining_sat {c : Nat → Bool} {clause knownFalse : Nat}
    (hs : Satisfied c clause) (hf : Falsified c knownFalse) :
    Satisfied c (remaining clause knownFalse) := by
  obtain ⟨l, hl, ht⟩ := hs
  have hm : knownFalse.testBit l = false := by
    cases h : knownFalse.testBit l
    · rfl
    · exact (hf l h ht).elim
  exact ⟨l, by simp [remaining, hl, hm], ht⟩

private theorem pow_sat {c : Nat → Bool} {l : Nat}
    (h : Satisfied c (2 ^ l)) : literal c l := by
  obtain ⟨j, hj, ht⟩ := h
  have : l = j := by simpa [Nat.testBit_two_pow] using hj
  rwa [this]

private def parityMask (odd : Bool) : Nat :=
  if odd then
    0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  else
    0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem parity_of_bit (odd : Bool) (l : Nat) (h : (parityMask odd).testBit l = true) :
    l % 2 = (if odd then 1 else 0) := by
  have small : parityMask odd < 2 ^ 640 := by cases odd <;> decide +kernel
  have hl : l < 640 := by
    by_contra! hn
    have hle : 2 ^ 640 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hn
    rw [Nat.testBit_lt_two_pow (small.trans_le hle)] at h
    contradiction
  have bits : ∀ j : Fin 640,
      (parityMask odd).testBit j.val = (j.val % 2 == (if odd then 1 else 0)) := by
    cases odd <;> decide +kernel
  have he := bits ⟨l, hl⟩
  exact beq_iff_eq.mp (he ▸ h)

private def swapMask (r : Nat) : Nat :=
  ((r &&& parityMask false) <<< 1) ||| ((r &&& parityMask true) >>> 1)

private theorem swap_false {c : Nat → Bool} {r : Nat}
    (hp : r.isPowerOfTwo) (hs : Satisfied c r) : Falsified c (swapMask r) := by
  obtain ⟨l, rfl⟩ := hp
  have hLit := pow_sat hs
  intro j hj
  simp only [swapMask, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and, Nat.testBit_two_pow, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hj
  have heq : flip l = j := by
    rcases hj with ⟨hle, he, hEven⟩ | ⟨he, hOdd⟩
    · have hParity := parity_of_bit false _ hEven
      have h : l % 2 = 0 := by simpa [← he] using hParity
      simp [flip, h]
      omega
    · have hParity := parity_of_bit true _ hOdd
      have h : l % 2 = 1 := by simpa [← he] using hParity
      simp [flip, h]
      omega
  rw [← heq]
  exact flip_false c hLit

private theorem union_false {c : Nat → Bool} {r s : Nat}
    (hr : Falsified c r) (hs : Falsified c s) : Falsified c (r ||| s) := by
  intro l hl
  simp only [Nat.testBit_or, Bool.or_eq_true] at hl
  exact hl.elim (hr l) (hs l)

private def rup : List Nat → Nat → Bool
  | [], _ => false
  | m :: ms, knownFalse =>
    let r := remaining m knownFalse
    if r = 0 then true
    else if (r &&& (r - 1)) = 0 then rup ms (knownFalse ||| swapMask r)
    else false

private theorem rup_false {c : Nat → Bool} {ms : List Nat} (hs : Valid c ms)
    {m : Nat} (hm : Falsified c m) (hc : rup ms m = true) : False := by
  induction hs generalizing m with
  | nil => simp [rup] at hc
  | @cons cl rest hCl hRest ih =>
    have hSat := remaining_sat hCl hm
    simp only [rup] at hc
    split at hc
    · rename_i hz
      rw [hz] at hSat
      simp [Satisfied] at hSat
    · rename_i hn
      split at hc
      · rename_i hs
        have hp := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mp hs
        exact ih (union_false hm (swap_false hp hSat)) hc
      · contradiction

private theorem rup_sound {c : Nat → Bool} {ms : List Nat} {m : Nat} (hs : Valid c ms)
    (hc : rup ms m = true) : Satisfied c m := by
  classical
  by_contra hn
  have hFalse : Falsified c m := fun l hb hl => hn ⟨l, hb, hl⟩
  exact rup_false hs hFalse hc

private def point (x : Nat) (b : Bool) : Nat := 2 * x + if b then 1 else 0

private theorem point_literal (c : Nat → Bool) (x : Nat) (b : Bool) :
    literal c (point x b) ↔ c x = b := by
  cases b with
  | false =>
    change c ((2 * x) / 2) = ((2 * x) % 2 == 1) ↔ c x = false
    rw [show (2 * x) / 2 = x by omega, show (2 * x) % 2 = 0 by omega]
    rfl
  | true =>
    change c ((2 * x + 1) / 2) = ((2 * x + 1) % 2 == 1) ↔ c x = true
    rw [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]
    rfl

private def width (b : Bool) : Nat := if b then 2 else 16

private def stretch (d mask : Nat) : Nat := mask ||| (mask <<< d)

private theorem stretch_hit (g n mask : Nat)
    (hh : ∀ t < n, mask.testBit (t * g) = true) :
    ∀ t < 2 * n, (stretch (n * g) mask).testBit (t * g) = true := by
  intro t ht
  simp only [stretch, Nat.testBit_or, Bool.or_eq_true]
  by_cases h : t < n
  · exact Or.inl (hh t h)
  · right
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Nat.mul_le_mul_right _ (by omega), ?_⟩
    rw [← Nat.sub_mul]
    exact hh (t - n) (by omega)

private def threeBits (g : Nat) : Nat :=
  stretch g 1 ||| (1 <<< (2 * g))

private def seventeenBits (g : Nat) : Nat :=
  stretch (8 * g) (stretch (4 * g) (stretch (2 * g) (stretch g 1))) ||| (1 <<< (16 * g))

private theorem one_hit (g : Nat) : ∀ t < 1, (1 : Nat).testBit (t * g) = true := by
  intro t ht
  have : t = 0 := by omega
  simp [this]

private theorem base_hit (g : Nat) (b : Bool) (t : Nat) (ht : t ≤ width b) :
    (if b then threeBits g else seventeenBits g).testBit (t * g) = true := by
  have h₂ := stretch_hit g 1 1 (one_hit g)
  simp only [Nat.one_mul] at h₂
  cases b
  · change t ≤ 16 at ht
    simp only [Bool.false_eq_true, if_false, seventeenBits, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : t < 16
    · left
      have h₄ := stretch_hit g 2 _ h₂
      have h₈ := stretch_hit g 4 _ h₄
      exact stretch_hit g 8 _ h₈ t h
    · right
      have : t = 16 := by omega
      simp [this]
  · change t ≤ 2 at ht
    simp only [if_true, threeBits, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : t < 2
    · exact Or.inl (h₂ t h)
    · right
      have : t = 2 := by omega
      simp [this]

private def rawAP (b : Bool) (a d : Nat) : Nat :=
  (if b then threeBits (2 * d) else seventeenBits (2 * d)) <<< point a (!b)

private theorem raw_hit (b : Bool) (a d t : Nat) (ht : t ≤ width b) :
    (rawAP b a d).testBit (point (a + t * d) (!b)) = true := by
  rw [rawAP, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  have hpt : point (a + t * d) (!b) = point a (!b) + t * (2 * d) := by
    simp only [point]
    ring
  rw [hpt]
  exact ⟨by omega, by simpa using base_hit (2 * d) b t ht⟩

private def band (first size : Nat) := (2 ^ size - 1) <<< first

private theorem band_hit (first size i : Nat) :
    (band first size).testBit i = decide (first ≤ i ∧ i < first + size) := by
  unfold band
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h₁ : first ≤ i <;> by_cases h₂ : i < first + size
  · simp [h₁, h₂, show i - first < size by omega]
  · simp [h₁, h₂, show ¬ i - first < size by omega]
  · simp [h₁]
  · simp [h₁]

private def fastAPMask (b : Bool) (a d : Nat) : Nat :=
  (rawAP b a d &&& (band 0 280 ||| band 512 48)) |||
    (rawAP b (278 - (a + width b * d)) d &&& band 46 232)

private theorem fast_hit (b : Bool) (a d t : Nat) (ht : t ≤ width b)
    (ha : a + width b * d ≤ 266) :
    (fastAPMask b a d).testBit (point (fold (a + t * d)) (!b)) = true := by
  have hx : a + t * d ≤ 266 := by
    have := Nat.mul_le_mul_right d ht
    omega
  have hp (x : Nat) : 2 * x ≤ point x (!b) ∧ point x (!b) ≤ 2 * x + 1 := by
    cases b <;> simp [point]
  simp only [fastAPMask, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    band_hit, decide_eq_true_eq]
  by_cases h : 140 ≤ a + t * d ∧ a + t * d ≤ 255
  · have hf : fold (a + t * d) = 278 - (a + t * d) := by
      unfold fold
      rw [if_pos (by omega), min_eq_right (by omega)]
    rw [hf]
    right
    constructor
    · have hm : (width b - t) * d + t * d = width b * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel ht]
      have he : (278 - (a + width b * d)) + (width b - t) * d = 278 - (a + t * d) := by omega
      rw [← he]
      exact raw_hit b _ d _ (by omega)
    · have := hp (278 - (a + t * d))
      omega
  · have hf : fold (a + t * d) = a + t * d := by
      unfold fold
      split
      · rename_i hi
        exact min_eq_left (by omega)
      · rfl
    rw [hf]
    refine Or.inl ⟨raw_hit b a d t ht, ?_⟩
    have := hp (a + t * d)
    omega

private def codeMask (code : Nat) : Nat :=
  fastAPMask (code % 2 == 1) ((code / 2) % 512) (code / 1024)

private def goodAPCode (code : Nat) : Bool :=
  let b := code % 2 == 1
  let a := (code / 2) % 512
  let d := code / 1024
  decide (0 < d ∧ 12 ≤ a ∧ a + width b * d ≤ 266)

private theorem ap_code_sat {c : Nat → Bool}
    (havoid : Avoid c) (hmirror : NearMirror c)
    {code : Nat} (hg : goodAPCode code = true) :
    Satisfied c (codeMask code) := by
  classical
  dsimp only [goodAPCode, codeMask] at hg ⊢
  generalize hb : (code % 2 == 1) = b at hg ⊢
  generalize ha : (code / 2) % 512 = a at hg ⊢
  generalize hd_eq : code / 1024 = d at hg ⊢
  simp only [decide_eq_true_eq] at hg
  obtain ⟨hd, hlo, hbound⟩ := hg
  have hbound' : a + (if b then 2 else 16) * d ≤ 266 := by
    cases b <;> simpa [width] using hbound
  obtain ⟨t, ht, hne⟩ : ∃ t ≤ width b, c (a + t * d) ≠ b := by
    by_contra! hall
    apply havoid b a d hd hlo hbound'
    intro t ht'
    exact hall t (by cases b <;> simpa [width] using ht')
  have hflip : c (a + t * d) = !b := by
    cases b <;> cases hc : c (a + t * d) <;> simp_all
  exact ⟨_, fast_hit b a d t ht hbound,
    (point_literal c _ _).mpr ((fold_spec hmirror _).trans hflip)⟩


private inductive Table where
  | leaf : Nat → Nat → Table
  | node : Table → Table → Table

private def tableGet (width : Nat) : Nat → Table → Nat → Nat
  | _, .leaf ends data, i =>
    let j := i % 32
    if width > 0 then (data >>> (width * j)) % (1 <<< width)
    else
      let lo := if j = 0 then 0 else (ends >>> (16 * (j - 1))) % 65536
      let hi := (ends >>> (16 * j)) % 65536
      (data >>> lo) % (1 <<< (hi - lo))
  | 0, .node _ _, _ => 0
  | n + 1, .node l r, i =>
    if i < (32 <<< n) then tableGet width n l i else tableGet width n r (i - (32 <<< n))

private def readGap : Nat → Nat × Nat
  | data =>
    if data % 16 < 8 then (data % 8, data >>> 4)
    else if (data >>> 4) % 16 < 8 then (data % 8 + 8 * ((data >>> 4) % 8), data >>> 8)
    else (data % 8 + 8 * ((data >>> 4) % 8) + 64 * ((data >>> 8) % 16), data >>> 12)

private def readMask : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, data, prev =>
    if data = 0 then 0
    else
      let (gap, more) := readGap data
      let bit := prev + gap
      (1 <<< (bit - 1)) ||| readMask n more bit

private def readRef (pos data : Nat) : Nat × Nat :=
  if data % 2 = 0 then
    ((data >>> 1) % 128, data >>> 8)
  else if data % 4 = 1 then
    (pos - (data >>> 2) % 64, data >>> 8)
  else
    ((data >>> 2) % 16384, data >>> 16)

private def readHints (pos : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, data =>
    if data = 0 then []
    else
      let (ref, more) := readRef pos data
      ref :: readHints pos n more


private def baseCount : Nat := 3938

private def baseHeight : Nat := 7
private def baseTable : Table :=
(.node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x0 0xb9ee0351c547f8d0c706a160a2001c978492f0ba4a1140c4a6d8209e099fe02454248281911121e60444c28818e0df151da1e3e42083870fb181ce203dc1c848290d8025a0c42c1087860ff)
              (.leaf 0x0 0x111ce1a47c2684888f308a1e463445867868eb0d1e6134441831054ff02a4a173e44c6f85d0b149a21a48c24858890f06a4e2e33c1a958691b201ae0749c3a6f87cdb1718e1a3bc04a7888ff))
            (.node
              (.leaf 0x0 0x923e0e4ac34858453b07a461240c507787d11131ae123fc448185d03132165009c3e858252f082263c36c406f81d230920e0d47c4477864f3219be1147c3a768a8db0a9f61948c02a78f8a7)
              (.leaf 0x0 0x21b4133e46c7087ce72818e2e37c04a586d0b0f9da1d44c149f8355307aa61342c746d8412f0da3a0348c367384519112460f44c32878acd1111c2263fc1c9388907089ee143fc90678212f)))
          (.node
            (.node
              (.leaf 0x0 0x139b62236c14978692f0aa3a1b3c440938493f112120653c227e875070aa461248c3e848651d1818e3336c06978e4bd1324a3a2dc0e5b0ccc909a760d4541c8787ce10b9de3933c229384d0f)
              (.leaf 0x0 0xba0e0e44c666881cce069fe2c3ac985b8790b082660f4bc429787519171ae173b41a918b9030ca061743488538692b00a6e203bc327c87127102263936c2286888e3042662235c0e95878df))
            (.node
              (.leaf 0x0 0x72361c4bc02918095306a1e2837c347d829130921e1c3bc3a7387cdf0127e322fc3c898b0c706a221f43c189b888eb07a824434c1c918e8ff171ce2c35c34838accd111ee2633c486b83cff)
              (.leaf 0x0 0x89f61150c20918950508a4a024dc1aa685cf30e1ce2a3bc546784d1b1620e114242e828550b0fa06084fc36798710f0d1fe2c36c1a9081cb2052361a4242299844ff1a17a073482e7d82927))))
        (.node
          (.node
            (.node
              (.leaf 0x0 0x10a161d5344a8481d330aa122c37c22a9898d3109c20942c269284147109b60954c2a868c0ed0d21e1047c407f85ceb06a3a134a4228e8851108a6a0251c3a7c8e4a71c9da024bc0c9b910c7)
              (.leaf 0x0 0x1997a0d4cc3e758314f1996e224bc1aa184529131de2744434a98d0e301a0c1449c327583844099f62c47c866d854f30d26e134ac1a948e4c30da223e2ac2690851371a9a2055747c4f8b90b))
            (.node
              (.leaf 0x0 0xbae22246c726689cd1129a2114fc2e8d81d1300aba1f3940e770a8d10e1ee074842288825410da822254c6477878ef19186392d42e848b8db07282064ec2e8e8991b03a1a1d48c408f878ff)
              (.leaf 0x0 0x131e21453c02b3899110ba322537c80738214707a8e0e3fc1c9b8e4b304a562639c8a5b875091c9621e3cc4292849270d24e263446c6d89ce1149ae1a3f4367d8a4e3111ca2839c4c71884ff)))
          (.node
            (.node
              (.leaf 0x0 0x191ca263dc3283814e8199860e41c2a9d81947092a60248c24958511f022c22c3dc2a9a8750d08a42025740e60049331918e213b4746f82123102163b2b4806686535129c22a3ec3e8a8b0c9)
              (.leaf 0x0 0x32a6133cc7e5b8055b121be3631c98478652f0a9ee3240c52638095f03a321544c14a78e8a7099ee0343014a98711f109c63437c1e8289ce70a24a2b41c348c880db0523e1d4ac3a8789cff))
            (.node
              (.leaf 0x0 0x151be1f434327485d1f171f60f42c089f835450f1ce343fc22b38e4ef09a822a4240ea081d3709a7e1358440b381d4f0526e174a422828cccd112660d5746079890db082060a2503a7d8ccf9)
              (.leaf 0x0 0x1999e0e57432928c8d70f9ee07310645e889130229e1141c4075850f31722a2733c1c8589cdd08ab6263cc7c718b8f701a700d57c6468864ed152160a5745266894ff1124e064bc1c140091f)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x0 0x19976014fc04b181510161fe393843a718093b00a6a0d138986381d5d07a4a1f44c34a08112f1f16e104fc3e83815531c9a20153458958215702a4e1a3dc8051864ef201320759c5c9782933)
              (.leaf 0x0 0x12a1a4a21c1e8d864e7129a60455c1e8c8214f0ba261f4bc1c9d83d5d0ca1a3338476778cce704a42055c4268f84d231598e2938436938acc50ca2a4427c3a828c10d04a460f40c54638153b))
            (.node
              (.leaf 0x0 0x2112e2640c7a5a880f9131f63a30c1a82914d713a463b3ec32908212b171d6015d44e818e8cf0729a0453438858751510a661c454447a8ecd10d9fe2a34c22958e4a91a9622943c725b81134)
              (.leaf 0x0 0x132761f48c1ca7835192212a2e4743892885031a98a134bc0c9f8151f1128609238089b8e4ff2590e21474566f805850ca221046c7c63841670ba863940ca84b8810f012ce1751c287d8393f)))
          (.node
            (.node
              (.leaf 0x0 0x169a22a3ac3a888bcc707296273e4068905d2706a5e035108a628b8ef03a6a014ec0e540552914a0a1e47c04b88253b0ba224a23c3a758311d2019e254743c91845651d15628344625e91499)
              (.leaf 0x0 0x13a26203743c8d805490623e254bc5c5f874ef03a5e094cc2ea58350907a223449c0e9f82c6a0326a0854c8a5e85d3b0fa761551c3284894eb2713e3236c08b386d1b1e97a103ecac538152b))
            (.node
              (.leaf 0x0 0x112522833c20a992c95191d62e3a4029a09ceb0c9ee4c2ec686786ce3201be3a39c3881815331a212015883e8e86d0d2e0ee054d85a6d8ad0b012842949c7a63821370f9e20e0f834818851b)
              (.leaf 0x0 0x5286143dc06951149f112421157c48918ad110ea062b36c369a814f21a1862644c36958612701af63537c28908f8df1426e2647c069f865672198e3541c58888ccb917196283fc22a083541))))
        (.node
          (.node
            (.node
              (.leaf 0x0 0x12660354412a78c8f70a2363c2dc14b881d0e12a263c2941a9b83d6b0726a3e36c02a9894d7139e60552c58618f8d90fa4e2e3340aa68910f00a5c0260c4e668acd914a161954c5e628b0d3)
              (.leaf 0x0 0xe9c2423846c738a9132392e1d4cc0eaf89943068981d4dc36a9879210dac2153e46c5b894e5151ce1e44460608e90f12a362040c0eb48512f229860b20006980f8d10628e2148c90638e4b9))
            (.node
              (.leaf 0x0 0x2113e4c29c08918a0f9039c03347402a5914ab0c246332fc0ab384d370ea4e0859c4e6b8cced0e1c23030c16380051f1a16a0e50c347a8b1131129e114bc02b3041150f2961b394885b82c6e)
              (.leaf 0x0 0x2613e1b51c14ab8b10f0d9d60161c32958751d1717a0151c8a6f80d32068c41b4244c938992b03a8a1c38c24af860ed099fa2746c586082c8e1820e422bc567b8c9250aad61f47c24a38d0eb)))
          (.node
            (.node
              (.leaf 0x0 0x1ad632314a83e84d1912a06054184c6c8651317982134d404a19308102a343a2bc5c61894f3042360c4ec648f81d1b0f9d22f2f46c5f8a8f7229a25623c8e4d89923192263731c34948491d)
              (.leaf 0x0 0xca9e393ac707686d4302a6a333dc2885888fb0f9f2034d8a46284d1d111ba3e35c1ab6835570415c4b2f41cab970271124a1f4cc1aa78096d161f60a53402908812b199823f344287e8b8f3))
            (.node
              (.leaf 0x0 0x52ce2548cb84b8a923131d2342fc2a88928c30520e073a84c8c8b8c51a97a342dc0a9781d552192e1b44c94538410b1227e014cc14a58dcd100ac8393cc36928494f1d1ba1d4fc18a989d05)
              (.leaf 0x0 0x2a036055f406920e8d3139f623434427387cff119b6065747c6785d41291020652c289183503171ca20414124b024a804ae6015d80c9980d571b97a5525458858197d0ca7e0957c04c382563))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x0 0x1d196155741cb5884d906ad60f5243282928b3141ee313b472558d1151d9ce322dc466e8a90f109f24437c068c0611d0d9fa1b40c5c768b0f30228e1c55c588e88947189fe054a442a98b0cd)
              (.leaf 0x0 0x11222394140caf899531f9da4e2dc02b28b4cf01abe1c4a41aa88d8c309a260a258449584d5f191a62e46c84718495709a8e2c3446e5a81d310da520d52402ca8455d012821e40c08ae8d0db))
            (.node
              (.leaf 0x0 0x9ace092688a588713f19a0e3a35c84558bcc3058e82542c2aa58a4fb022860955412888715d1029a054904c7681cf8241ae2653c8a6d8412905914432f4688181171181b60544c568f84d5d)
              (.leaf 0x0 0x149a63e0ac74668d91f08afa1b4ec247c8b1470e9e22d30c20bb90ce1142764534c08ad0a8e31a21e550940ea9880e300ac63a3dc5a8c8d12f042c2054fc5e7182c680aada253641644070f3)))
          (.node
            (.node
              (.leaf 0x0 0xb261753c1ab88e4c919a16342ec10a18792f1718208544329b86d33159922a41c7a528345e0132221504765e910b3021c4342c4429d83d4f0528e3137c348885d5302a3a4e1fca83d8ad2f)
              (.leaf 0x0 0xe21a0359466778f4f303226323cc5279814de04ace08574129386d05082563942408b481cdc08a36373fc8061834242705a3a2c4149d845310d1ca22504527c8bd2f068542b34c70688653b))
            (.node
              (.leaf 0x0 0x321e3a3ac8272831571a1ca2a324846f8792b2292a0a1f866628a54326116153bc38838990f082ae4236c5497891571626e0d0988e6788123049403232c3087879272014e134549a598a4dd)
              (.leaf 0x0 0x4a0e175345a858893f01ae2352ec08af85d210926e15484786385d3d1b1662442c488f84d4f2097a2a4ec1a330e515092ca3243458978c52300a7a4b23c6c678255d039c4274ec068f0ace1))))
        (.node
          (.node
            (.node
              (.leaf 0x0 0x179c23b2d48063930a90a9ea055bc9c4b86135179de293b492548691d1c9ae25374925b841350ba7e1459c7e548118f032181554c586285d3513242303843e948ad1315a0a0254804c280573)
              (.leaf 0x0 0x1a1823637c844d82c2c199fe452e47c7980560159fe3e2cc7861904e70624e10514149a81543029f8450b48675910db1d94e3742c1e95824b20f28e47254426f8fcb13488e034a456768353b))
            (.node
              (.leaf 0x0 0x2192a1151c526f8d8b5072ce0d0682a8c805720fa9a1f3cc20ae83d4d13a1e095ac349d83d7704a9a065dc04ab08919058f0064483a7b8554f102524531c06bb8287a1123e3b2a43aaf894f9)
              (.leaf 0x0 0x2a1860946484618a4ef00ac2254ac5c848615f058f43343c309d8cd1f1d9c2244747083851351d98e432d448938e4f7022823134c20988fcc91f9f2264d4068c8c8df1026a0a2384aa38096a)))
          (.node
            (.node
              (.leaf 0x0 0x10a6a2732c1244090d9119e21957450838b8c9072b64d2642eb391cbf2496a4a2fc1e838bcc9022780461c72568f4ed2812e045dc0cb6815730aa86015c08a13825371a1ce095d43c7283458)
              (.leaf 0x0 0x510c0b0a0369f8b533219921250c1e9f9149b049443931442798d90f1c95e0552404ba1489f1a20e014d814858713b1799a393044c7c8e8c11a9661a53c1e9c8c4c90320c2747452848714b))
            (.node
              (.leaf 0x0 0x2917a103e418af8250f042ea3e3ac588c865430723222434068f85d331f1f6065ec2a9b938a300af4402ac0e830b8e323972154fc125d06d0f17a060961456758055e229e61447432a38bcdb)
              (.leaf 0x0 0x128a065ac247d8095a08aae1d50c22a6811422613a0150c124803d671d98a383bc8477868e910ace0359ca25381d4d239b63f30c26a19488b221fe3434c06a0890e71d17e452b4568a83078)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x0 0x704c194a49a16928cd0c1de4a35c4e848b92b1d176253bc1eb88a0ed2710e234245a8280d61191f24c2aca647914c92296a174dc62688f4a7271160a49430a485d150a2924f2146c798c525)
              (.leaf 0x0 0x111da085dc9c0d84d57012f2293c4aa3e8e4d30e28e3b32c02a28d0f322926044ac74898113903a8e04554726c920bd17a161258402bf00d890d2922c414528d82949131ea3d3640c958eccf))
            (.node
              (.leaf 0x0 0x2996e0958498518751b03270322d430a98d8af2114e403e422a58f8ff013165208402c502892151c21c59c30828b0cb09ae64c21c8c478b5371f2161f48434908a4c90d9de324444a8f8e507)
              (.leaf 0x0 0x1c1ae1f4144a7e8c8b91818a145c406ae0494110242412a40aab8993f1f1c22a50c865d8cce51b1fe3338c6692828a206a7a4c2bc62608b4f3199be472d404b48295f14a8e054501e0d0d119)))
          (.node
            (.node
              (.leaf 0x0 0x201e631424649190ccd1419a015ec5075898eb102ee0a2a87a67885371f17e0156888678f8ed0433e4633c0e850b14f0a2be044cc6e878fcdf0ea5e2d41c8a73930c50a286334bc4e8f92c9d)
              (.leaf 0x0 0x2094e08390408a8cd1b2119e1d484706d924c10f9fa115a41a0c02543182465029c04a3075471ca264525c7067910ef1b95605428449d90cc11120a2d4447c5c81d79251160f4a47a518b4e1))
            (.node
              (.leaf 0x0 0x2217e4730c04b70f8af169920255c466b81122050544a2ac80549488501a562f3e4609480d13211465a1ec4e838e8b32816e015b8408e8218f0aa2a4c07c04950950717a4e0e4346a7c8fca7)
              (.leaf 0x0 0x68b41256c149c81d8b2016a1050c24a6910d710a263931c5c838307c19a221b5748e478e4e50e2821561c667d894fb06206073f002a88f4f7068d420494964c920db1d16a0b26808b588d27))))
        (.node
          (.node
            (.node
              (.leaf 0x0 0x1721a4b2a45e8f89d25141c60b21822c3964731f97a0952c04b78f4b1189e60352c7288930b327162363ec7c69884e50483811524707182c202f8d6440ac589d89ce91b2063730c5087948a7)
              (.leaf 0x0 0xf1d62c39c487b8d509012ea2c38c7e739608b2116e3d3949049895370d20a115dc52658251f1624a034d46a608396102b3e0b25010c4815790621a1e3a476698ad232a9462c3bc289d8297b))
            (.node
              (.leaf 0x0 0x181ae2254428a288507179ae422f418bb914e31e9c63741c4e77930cf2391a0160c1c23099670c23e2e49c885c8554d0d9f2075dc884e8a11f231b60f5e45e738bd092612e2f45468598dcef)
              (.leaf 0x0 0x119a6085c430b68a93502a70024f890168056d181763140c8c5180d4a08ada4b20c6e5c83979261961547cc82b8156504a72014c8741581cf0191ce0f45488738218709ae2353fc825f85d57)))
          (.node
            (.node
              (.leaf 0x0 0x1b4e2f444509481d0c059200164420888dcb7290ee19464566189d471a9962a3e4165206d1f012ee2353c4e9482c960e20a0465cc43088cdf0131c1d5cc145b0288202a8453204328f87d5f)
              (.leaf 0x0 0xd2661c47414bb851130aac2233bc5e948fcc7259265920c407d8dcf902274026486282861112a96e3b2fc04bf8d4ed15a1e124544aa78896511a823d3444c8a8516f0a2ee1757c767c8a4e7))
            (.node
              (.leaf 0x0 0x10a2a2257c5e76878f716206095c4229e880f3219520263c506497c6d0a2664f2bc825692cc12193a134e47e7584913101ea34414705887d49181965408404a508143112de44314548a918c7)
              (.leaf 0x0 0x12440f6ac24ae8e0bf161d23133440748510f14a562734c06be039552a8fe1a514506b8c4db049bc530ac4a9386d512b1060362c06ae874fd11a3609524164f0056a1c1660852c04d10d4af)))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x0 0x229c21363c528a8b11b09b0e1e41c6e6f910991aa160454864978d0291a9ae034f826a28f90723132512942a938395f2595a571ec1094914a5241161f50c4e9586915082ea283ccc230938c9)
              (.leaf 0x0 0x68904a26c20b886157279921b53c7a6290ccf00b04443b46e13978730621e5026c34b58b13f08aa22054c02a08912515a4e1f55c5c908499314a521c48c72718f4c100b2429434669088111))
            (.node
              (.leaf 0x0 0x172461158c6069954b508b121f4d4864f82c9c00ad80449c827783c2a2094a2e50c9a5a8096011a063334c32ba96477119f24c324985e8092e0e1e22d3e402be1602b2316a6118c8a6e8c8dd)
              (.leaf 0x0 0x4054135241c98900eb0e2a6055ec6c758dd2b1b9923533c9a5e8256507a1a193c4628d8850514a3e2f32c606492cdb0ab2e2c484726e8a8c52f0be4630c56718651b0523a303dc20a4930df)))
          (.node
            (.node
              (.leaf 0x0 0x2f0de1954430bb8a51d032aa393e42aa2834502e10e0f55c6c889289f0aa1e075847657829512212e11554569094cb906aca363440ac29547b092423831c7a75900db1d1520c6acbc4b88ce5)
              (.leaf 0x0 0x49ac3a3b4846290ca11f93e044ec02bc8891d0f27e1e4ec5e758114a149d22444c5c6c815400c206463bc18898096b189f6313ac6e8c908a510262234bc12be8f0ab25962324cc1aa580d25))
            (.node
              (.leaf 0x0 0x8af60a4f424b592cb92b9322647428b08a9531e19e1b4bc686b924971b1c60a60424b8834720133e195c41e1906d671b2161549422ba90ca503a340709842aa8a121289260a62c6a6d8d91b)
              (.leaf 0x0 0x1b99a224c404a700d6d1a9e62e44c146714ca9058fc4523c98418417f271b60a0881256088d91824e0a0681acb8355b171f20358078778dcf31d9ae1057c3ea7820be1898e09318805f83563))))
        (.node
          (.node
            (.node
              (.leaf 0x0 0xc27e064a876648e10d1524e1c46c40a4841251920e264bc367a834560a2a649244747780d421aa263635c9a538306a0f2120e4a4705b8853f0124c092d09a458f8e70d28659254409f80578)
              (.leaf 0x0 0x22cc2539c389a8056b00ad0453340c9810cd7012b6074700cb28953f048545e07c4e86894f102abe2347434ae954a514a46364340c8c0b123072f63e2741e908cd290a2c64729c586e8116f))
            (.node
              (.leaf 0x0 0x33165d1940c8f0693f12aa6065c4183d0d4e7101e21f46472138098c1b9b63d3ec06a40416912a22125544a678353902264511ec9450900e1031f4024c88a76884e91624e502cc6a958555f)
              (.leaf 0x0 0x249166c11c6e7299827159ba0157082138158f01b0e213c4a63b83593340ae402cc7a548695f01b02016ac745e828ba2d0360e0e00616130b10fa8a274bc447e9706b1221a482d4965580980)))
          (.node
            (.node
              (.leaf 0x0 0x921a3442c529791ca90da62035f806a183cfb1524a0360c5674828ca01aac402ec42a389515059600761c0ebe86967269ae0a5cc88658313502a5c0661c7675904c3199965022c66828611b)
              (.leaf 0x0 0x12a66026ac98699149d0630e0e41448a088d3f04a1a4140c8e6e8714304a3a1d4d43298809bb162664609c3e958b4d906ade293f4ba458c10f15236294448a53838181d1f25a1ac7a6d8bd1b))
            (.node
              (.leaf 0x0 0x1ca460355020b7839af0830e3e2a40ec1831071e1e6284341a3400964179b22a4fc805795c771924e2633430998c4e11797e1d55c507d8289a251ba264dc8e6f869652020a4637c845991cc5)
              (.leaf 0x0 0x200461167c605c8414f1720a1055466818458b0eaa64206ca655924c51a2366617c7c5d8097d1521a372bc209e8dcc106af23f33c6675871191228e234841ca39682701272116540ee68654b)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x0 0x17a263348c78538053027986332d430c3950a72f056045d88263824c400b182f3741e849548b02ad25520476558b10907084175a46689865770f21a092f85088824d0209c602524648284d55)
              (.leaf 0x0 0x3aa22f4ec109a918b72e8c6225dc26b2805771ba523f2740c990d4b511ac23e0648468854fd03ad62148496538ad3b1a9720261832858ccdd14a660c18092438b93b1a1de2c3e4567e8383a))
            (.node
              (.leaf 0x0 0x12f80963c18b7819362814201618646094c83139da0e5d43cae8d50f20992372c4069e0ecb104b0e5e1ec6a8682c721f036561ec847985157032523a4244ead80988201d23b2cc32c2904c5)
              (.leaf 0x0 0x172223a3ec1c110cd3b00aa0313e41e11134c7209420f43c68918accf0da0e2f4740c8d1985314a26442ac5ea48e8e1320ba4d25448979607f099ea1f5c442868059a022544b2dc6e818b90f)))
          (.node
            (.node
              (.leaf 0x0 0xfaea7209c1a0e0f90d03b02581b43a9290cdd08ade293ac10aa96023152320d40406b6005740eaaa512d41ac58cd09058ec025a0ae40809612698a4c30c04cb86d211b1a61c3acba3d89541)
              (.leaf 0x0 0x321c530a47651824e21b95a5e18c1abb8b5491f9d201420964f8f41d2518e462bc389e8f4b9049d02d32c06ad851071f142093601c250d0b916a8a045f8109d8ace712ad601694c04590cd1))
            (.node
              (.leaf 0x0 0x584c264a464848a4ff219322342cae1489d2711a963c32c3eb3809c9042fe2d4ac2ab3861130f2e25220c3a9481d752a952064f81a23110e308ad6155e4880f891671e1fe4b2d4a65a8c115)
              (.leaf 0x0 0x209c23b42c04df908b91a96e343848a108f5032105a1c57c3eb4805cd078383c34402ca1309b1c1fe06498487c8307200b64195b4906189d393907e0f4c402d48f9032a8ee0f5d41cc38716b))))
        (.node
          (.node
            (.node
              (.leaf 0x0 0x13a660e5b474718bcf30ea9e2855c9e1580d73033520259864708c0df05844025880ca1948ab169fa214ac7810908cb062924b0ac249e8b0290f20a2d31ca042829632a9324027cac4d8614d)
              (.leaf 0x0 0x7ab6026b050698219713a6a5521c826086947358b2055b40aa5124db2c052175441832130d7032c2145ec628f84d4b03aca2155cb447835550aa360a5946e848f4ff012e4184dc8483809b3))
            (.node
              (.leaf 0x0 0x19a32353849648920bb01ac4304d49070930931621a382e4867690ccb022fe2b504247e821852b13e651548857814ca161da5622c04d902969121fe1c3fc0ab0948232598e3d434c8318f823)
              (.leaf 0x0 0xf9c60d61c20a88ccd92419a3c2e432ad8a0cb013741d59432b08195b21972054c89249918b32911e1f5b4ae3682c1814a4a03540145308565291863547c82678754b191da243ec049b02961)))
          (.node
            (.node
              (.leaf 0x0 0x2414e035a408cf81d892c0f6472dc180e04987022da01620666b8518704326026586e67930bf02a72016607a789209b1328e0c4ac50a294c7515a5624484b04b85d312c0d64f1ec449b8095e)
              (.leaf 0x0 0x2a90a5f17c7a168bce92897e2846c86499408717a460f50cb0438256d20962322ec3e9c9288d139c64126cba4386d19271565d18426b785d23328e2085ac96508f8b5012ec0b20828a38c92b))
            (.node
              (.leaf 0x0 0x32de5225c3cb1889632584e5e1ac805e90caf0ea62312e408c0150772797a074986e8295c6f191fe4240c2e7a8d5250e2b61356c40a7881471f21e3d3e41ad381d2a1da065121c5479805a4)
              (.leaf 0x0 0x31bc12514106a0995d132962f4ac6e7b8995f290f6571c434ab861071c8560454c16530d8fd2905a0d5ec48948b52f0fab6373c4307b85d6b169f605654788389cf7102be334ac74868812f))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x0 0x2b1a135b41cb88e0d3131ca015100ed7824c21c1d66b1142e9697c691725a0a2901896805711c9ea3f3748a15818e00432a01530049a018be052320f0a01445034201c83a03410d62b828ac)
              (.leaf 0x0 0xe256224d482808287c03ac63947cd0298650103178400ac04969881b030446317440808654101204054e820108b535072020975448bb8b90104190364b47a8e8f0bf029fc3046ce6159408f))
            (.node
              (.leaf 0x0 0x2e8e63732cac50908d300ab03c2d4728083452062c229514ac398114e012901d5bca8519906f17a1a0a5fc50a4948870f0560142824bb83da90e2ee225cc7a55820d82c14604480da2981526)
              (.leaf 0x0 0x1f98a225a4a24a9807502a4606368a20c8952d1685a3c404047f03c202b10e01520309688ce7201de1065c72968f50f049d44506408b60292d068c06e11c627481cb41499e185c4641587541)))
          (.node
            (.node
              (.leaf 0x0 0x6aea194b40c690c92d012980562c32ab8306e0aa06472f4a24b904cb0425a145ac4e788493921202035380a8c8e10114a9a631bc02c781cf61aa36220ac5ca988529221360c4fc125b164a1)
              (.leaf 0x0 0xf2022b4041c2a04d77161c26817456968cc27290f2074500c71158b105a02044c02e9c8151e021cc334b404a208d371f9460a0b0140f00ce62e0ea2550c508985d8705040082a060968e50b))
            (.node
              (.leaf 0x0 0x27956204b40295828b800a5a1b3a482838c11f02a380c454b43c9cc470604c2e374b240814cc112ce105e4c83284d010a25a0838804ca8910110a9a0349c0c670dcbf01ab0601b4308082131)
              (.leaf 0x0 0x58d8045940690805962899e016407e4d81512068e00e67c2ebc811181d2221f4b496668c935209561a55486728b93f1b17a3c38c14541787f0bac2025f81448009810134a083a006760c52d))))
        (.node
          (.node
            (.node
              (.leaf 0x0 0x16a020e4449e1483c260a316080900ea18305a05184044b48a518c50f2792e1d4f40ab30750105306084080a968714d01b0c075ec1ad781ce8092ce3e32424808fcaf012700155096678955b)
              (.leaf 0x0 0x328c63b4247c7280d40021e44e24428ae81d1f11a02093c012c6914ef21842104b4388095c8d221c22d4744c968e0ab10266611b434bd8359500b16265548e4f85d012096a5e1b4984a814ea))
            (.node
              (.leaf 0x0 0x5958093507054864fb1826e2d4b4183b111012716a354746e8f80d66012523b3b47a808053c281064a264449683018169a6043a81a370890104930350b40e630bccf0725a07448b844904dd)
              (.leaf 0x0 0x62fa243ac7c13900ad1d1724933c1eca8ecbb2b90e3142ca245918a71a26e044e0086b1508508a5a274dc2e7f80d34092f6581dc387a8a519129c60157c6c8e8211d058381b52404aa1845d)))
          (.node
            (.node
              (.leaf 0x0 0xf2be2135c0ccb8c501012f6183f4a01483d010f25a3e32c32aa890e9029b4360a40e5c00506051a40266824c18382c1425a0960c16551549b059444f23ca064868f90520a06484546c878f1)
              (.leaf 0x0 0x318c0a2784ca09788b02a101267c1ca28dd011d23a5222410ad8d10104a12440741c1b0fd1119192074b80c75150b51c1ee014e01899841630daae035f41ec4958890591801500904f83101))
            (.node
              (.leaf 0x0 0x7a4e062e84e80805392691e5f1bc3ca181cb01b1823648c1a8993cbf01aa4452a404a01442304224284042aca93c7f00ba20d0b0b8378d52d07b0a561bc2280820a6068a80442034a693493)
              (.leaf 0x0 0x19e42b35c1cc580925348b630334047d0912d21176175fc02d80b4bf1d96e053583a9689cdf01a741640448838c10108276082d80c9a014f40490c324049c158c10b2195a254a44aaf89933)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x0 0x4a5a035908268918a101a5a104042484838401a04e054c00e6d02545041f4343dc26b48a0e515202015082683920af2404e144549c5d8357f00aac28374589682cae00ad23331c02a71806f)
              (.leaf 0x0 0x2785a4c36c6862950a51f1626d09c58a68b4e9039a8611ac1075084dd1d9722d334182b0acf91f9fe015187c80900a519966044a04878855490925a072982ea4821b302a5050234029f0c0bd))
            (.node
              (.leaf 0x0 0x41f0223a4d423901030baaa29404ac4b8dcd71ca4e062d8964b805521e1d64b3445a728249e16a060956c66809581d2a91e053500e5509501112d61a58c3e77818d418a663534c808080d0a)
              (.leaf 0x0 0xa20a4b224143b0a91107abe4c0aca8138341e0434e1d3cc68968346c2c8f6134b414c28d4c714a5a410a4967092895031840a330105a1548d112c22f4045a6090d010c28204520208685501)))
          (.node
            (.node
              (.leaf 0x0 0xa940d4b406bb0249204998043b80a680a127032484823c04c5055071a986016b81c0d14c7d211321a4b48085818d6159de6315c0c8a9607d121ca0826010b6808f6208561d56c228581544)
              (.leaf 0x0 0x517c5321c867987d01041484926c125515c7f11a5a2f41c40aa8c90b03a22681645e14828982483e70134cc318552d01a5c4b2941c150954d101fa4939c1ecb891151a2564735c705e950b7))
            (.node
              (.leaf 0x0 0x6b4608258740d869012005a3b08ca2428c5352817e2845430c787d3704978176644c70890ed1329236404428f8553d1e96604510526d8e90108b0a0c21886778093c171a25c22c4c80928cf)
              (.leaf 0x0 0x2413a083106265829bf1c9d258274748d8192d0da5a074b48c5f81125031945520c725d8082203b32213ac1e120d929022c6063b01ab4998611921e015f40c7b06d011ba4e053900c6406cf7))))
        (.node
          (.node
            (.node
              (.leaf 0x0 0x1d206353ac28809150113a5a4a28c0e610ed01271323549c04d5108d703a08382ec0e7f0f0a104b26154c40e94104b700a7405538389681192092c607340bc38820b807b062a4b404d4814e0)
              (.leaf 0x0 0x2220125bc34c0880ed04034420941c29010de10a0206408880c824222897208434885686d5f031dc014a41460120d316a46205e4a64c92ccb21846294d40e66108a92194e4837c6a808d4cd))
            (.node
              (.leaf 0x0 0x298f62359c081609ce50e2a20946c0a630111d08b6644294ac40851412d8ee1d5e47e5c8e823012a06d06404980288408b72072f8b23c8418d04aee0f4b4b03c9646901b866d084c42e89d15)
              (.leaf 0x0 0x42968bd2d)))
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0))))))))

private def stepHeight : Nat := 7
private def stepTable : Table :=
(.node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x750071e06e806b20664062e05f405c20590055a052404ea04780446041003da03a0036a02f402be02880252021c01e201b001760148011200dc00a2006c0036 0xcfec21923c0433cf087e28d014cf0c21707fc05338b59666666663ca02cce1c20729f405337f08188289018cdec210ffc0433730823fd010cd7c2170f6405335b085c19d014cd5c21e7063c0633533938383838383838383858050ccec2171e4043337084e3c9014cccc2160ba4053327081982bd018cc7c2070fec05331b211c1c1c1c1c1c1c1c1c2c8054cc5c2170aac05330f085c189014cc2c21a0e74053303087c2ed014cbfc206b8a240632ef085c69010cbac206b86b40632d3084af00ccafc20739b40532a3085c199014ca2c2072062406327f086a2bd014c9dc20731e4053263085c3af014)
              (.leaf 0x748070e06d4069e0668063205f805c20588051a04e404ae04780446041003da03a0036a033402fe02c4028e0258022201e801b20144010e00d800a2006c0036 0xd5bc206e8674063567085dc2cd018d54c2060ff405354b081fa79014d4fc217077405353b0818c1f9018d4cc2170b3c0535270818c2cd018d48f14a8a8a8a8a8a8a8a87b813351f081da5d014d45c2170b2c053513083c399014d40c2171bc0434ef085c1cd014d39c20f0fac0534e30818e2c9018d34c20a39240534cf0848389014d32c21e0bf40534bb0819c1d9018d26c21707ac053497085e3a9014d22c2170764053483081ba1f9018d1fc2170f340534778149e3e3e3e3e3e3e3e5804cd17c2060fa405345b085c1ef014d11c21e8be405343b081a3dd014d06c2130f34053417085c28b014))
            (.node
              (.leaf 0x79c0766072c06f606c00656062005ea05b0057a0544050e0490045a040803ce03980362032c02f602c0028a0254021e01e8017a0144010e00d800a2006c0036 0xdb7c21706f40536d7081d81bd018db4c20692640536cf082983d014db2cf69cf0f0f0f0f0f0f1e01036c3085c2bd014da1c20e0ff4053677081ca1d9018d9bc2170ea4053667083e3e9014d98c21f0a640536533da71a1a1a1a1a1a1a1a1a2ec054d93c20771640536473da72222222498028d8cc206a072406361f085c1cb014d85c2170e74053613082848d014d83c20e0fb405360b085c2dd014d81c2170e340535f7085c289014d7cc2170a740535db085c1bf014d72cf69c60606060606060ee01135c7085c1b9014d70c2128bf40535bb085c3ab014d6ac2170e640535a3085c2ef014d65c2120fa4053577085c39f014)
              (.leaf 0x91c08e208ac084207e807b20780074e071806c20688065205c4058e055804ea04bc048204040396035c032202ec02b60280024601d4019a016400ee00b8003a 0xe06c206e06a406380f085c2bb014e02cd4888908888888888e201238033da76666666663bc030dffc2170b6c0537f708448d010dfcc21717c0437ef085c2c9014dfacf69d11111110fb00b37e7081981e9018df4c2170a6c0537cf112182182182182182181c1a1a2f806cdf2c21e8a740537c7085c2eb014df0c159998719999999998ab01337bf083ad00cdedc207207740637af3da72828282828282828281f8054de8cf69ca8a8a8a8a8a8a8a6011379f081cc1cd018ddec20678aa406376f085c18b014dd8c2170ab405375b085c3cf014dcfc206a0a7406372f3da73a3a3a3a3a3a3a3a5e048dc9c21768abc06371b084a3d9014dc5cf69ca0a0a0a0a0a0a0a0a60133707085c1cf014dbfcf69cb0b0b0b0b0b0b0b0b06a01536e7081de1a9018)))
          (.node
            (.node
              (.leaf 0xae40a5a0a2009ea0974093a08c80892085c082a0794076206f4068a065405ae0578050a04d4046a043403fe03cc0396036002b60210017a014000d600a00036 0xe4aef586186186186079861861860b301a39270819a2b9018e46c2170e2c053917b11c1c1c1c381c1c1c1c2ba054e42c216b0b740639073da7a96666666661c6638c040e3ec2170ae40538f3085c28d014e3bc21713c0438e3996186186186181e1e1e1e1e1e1e1fa074e37c2171fc0438cb3da7383838383838381b8044e2fe34888888890888888e601238bb081fc6d014e2be146060606060a0606060606060606060a382138a3084c2f9014e27cf69c78787878787878b6011388f085c1c9014e22dd4888888888889088ea0123883082a3bd014e1dc21707b40538730863ed010e1bc2120f7405386b085c3bd014e19d74fb060b060f0b060b060b060b060b06062822385f591a1a1a2c1a1a1a1a1a1a1a1a1a1a1a1be084e16d55861861861860b07878787878787b01d3843081ac28d018e0fd34888888888908888e7012383b085c3bb014e08d15088888888888888be012381f085c2e9014)
              (.leaf 0xbb40b7e0aec0a9a0a6409b6098009120880084a0814077e0748071206d806a2062c058604f404ba048003da03a4036e02d4029e026401f601c0015600c8008e 0xe88c2170be4053a1f3f4f1c41c41c41c2841c41c41c42ae068e85cf69d1111110fe00a3a0b085c3bf014e81cfd3c68b068686868686868686868686868668213a03085c3b9014e7ecf69cb0b0b0b0b0b0b07e01139e73f4f2382383a23823823823a3a3a48068e77c2170e3c0539db081d869014e75cfd3d2288e08e0e88e08e08e08e0e9f01b39d3085c19f014e73c2138bb40539c3081aa1bd018e6fc20a29640539b33da71c1c1c1c1c1c1c1c2dc04ce6bff4ff06070607060b070b0b0b0b0b0b0b1b82139abf91c41c41c41c2841c41c2828281fa070e67c206f87a4063997085ce2cf018e63fb460a06060606060606060606060606073821398b085c3c9014e61c2168ee4053983e11c41c428482828282828282828286e078e5fc2170bf405396f081aa299018e57cf69c70707070707070be011395b085c1db014e55f34890888888888888bf0123947c961c61c61c2a61c61c61c2a2a1e806ce4ec2073872406392fc12182182182182182181a1a1a2fa06c))
            (.node
              (.leaf 0xa2009ea09b0097a0944090a0888081207dc07a2076c073606a0066a05ec05b6057c054a049c0462042c03b60380030e02d8024601c0014a011400a2006c0036 0xed2c2170bb4053b3f081dc1ad018eccc2170a3c053b2b085c2df014ec9c207b0634063b1f3da74983838383838383838188058ec5cfd3d1111106111111110ba8133b13085c2cd014ec2c20670ab4063aff085c1bb014ebdc21f8ba4053af33f4f1c41c41c41c2841c41c41c2829a06cebbc217077c053aeb3da72a2a2a2a2a2a2a2a2a1cc054eb9c21706ac053ae30818e1ed018eb4c20927c043ac73f4f181c181c182c1c181c181c182c2c2c1ae084eafc21e20674063ab7085a2dd014eaccfd3d9999987199999998b20133a8b085c2a9014ea0cfd3c888889088888888e30123a7f083a39d014e9dcfd3d871871870a98718718718a87f01a3a6f3da71818181818181818181838805ce9acf69c6868686868686868bf8133a53085c2af014e92cf69cf0f0f0f0f0f0f0f0f0123a3f086c2b9014e8ac2061274053a27085c1a9014)
              (.leaf 0xb200ae60a680a2e098809160868083207ac077606dc06a2060c05d60538050204cc04960460042a03f403be038802fa02c80292020c0196016000f200bc0086 0xf1cc20678734063c6b3da71e1e1e1e1e1e1e1e1e29c054f19c207b8624063c533f4f61861e1e3c1e1e1e1e1e1e1e1e1e19a07cf0ccfd3c888888888888890eb0123c2f3f4f2c1a1a1a1a1a1a1a1a1a1a1a1a1a1a188084f0ac21e0aa4053c1f3da71e1e1e1e1e1e1e1e1e1e1fe05cf06c2170634053c173f4f1c41c41c41c2841c4282828281ee070f03c206b06e4063c073f4f21821821821821822c1a1a1a2de06cf00c21707a4053bff3f4f1c41c41c41c2841c28282828281da074efec2170afc053be7081c3d9014ef8c21b8ab4053bdf081e3cd014ef5c20a0fe4053bcf085c1af014ef2c2170a7c053bbf085c2ff014eebcfd3c70707070e0707070707070a28193ba7085c6d010ee5c21b8e24053b8f3da71a1a1a1a1a1a1a1a1a1a2da05cee2cfd3c70707070e0707070b38133b87085c39b014edfcf69ca0a0a0a0a0a0a0ae0113b77086c38d014edcc20a2174053b533da72a2a2a2a2a2a2a2a2a2a1aa05c))))
        (.node
          (.node
            (.node
              (.leaf 0xb880af60a6009e60954091a08e008aa083c080607d0079a076406ee067805ca053404fe0458042203ec0376030002c60294026201b0011600e000aa0070003a 0xfbecfd8cc2acc42c2126cf0f0747c7a1e0102e3f6b404f3f0343118444381c1c1c1c2dc054a8f65ca98ca0a0a1a0a0c74b47ec123f6b0dc722df0e2fe318418418d7c281db040f62c206287f4063d87081be18d018f5bc2130f7c053d6b3da71a1a1a1a1a1a1a398044f59c2061264053d5f085c1f9014f56c21706b4053d53085c19b014f50cfd3d0611111111111110af8133d3b3f4f44444444418444442fe04cf4dcfd3c6070607060b07060706070607060b0768213d2f3f4f6186186186181e61861e1e1e2a806cf47c20f8e34053d033f4f44181818181818281818181818182be07cf3dc2170e24053cef0828c4d014f3acf69d2e0f0f0f0f0f0f0f1e0133ce73da718181818181818183a804cf38c20628b64063ccf08449d010f2fc20922c043cbb3f4f3e8181c181c182c1c182c2c2c2c2c2c18a088f26cfd3d8618618618607987878787878a281c3c97085c1fd014f24c21707ec053c8b081da1b9018f1ec2160ef4053c77085ea2cb018)
              (.leaf 0x100b0f990efb0ec50e8b0e190d6b0d350caf0c3d0bc70b910b1b0a890a5309dd09a308f50853081d07aa06b305e1052c049d03f9037602e0024601ba011c009a 0x60de7e9e4444444448444447340918339fa7b0e30e30e1530e1515151515150ce03a60b610bc59a029829840de0cc80c53e67e9e4448444444444445fc0918279fa78c0e0c0e0c160e0c0e0c0e161616160cd0426096107075202981b9fa78e0e0e0e1c0e0e0e0e0e14f02e605e7e9e4444484444444447140918159fa7a22222220c22222217d026604610b07ba02980d9ed396161616161616160e6026602e7e9e470470744704704704707474940d1809840f51e80a601e7b4e7e9eccccccccc38c7340798058436e0d780c600e7e9e3038303830583830383058585858583141097fd9fa78e20e20e20e14141414141414140dd03c53be10b8796029020c1e3c18fcbc610611470f3c0c26fc9f09956f8569a01b9fa19f1b9ed392221128da160e0c0d15151514c0364e67e865a6e20815e7e9e3444c43043046a4303083070545740e935f0443fd24133e972841d32c42c51b42842c281e80648c548046503838308ae388303050505500c9d3604067bd27e067c26a303088303030434730099020c1d8c08fa3cfcbc61070a4e0e7c0c2b2b2fe329df3da708296c3a3a5b193a198044fb5f68f94c12dcfcbc2b74224c7d870b8ea40a3e5b500dc283dc40aac68b4f5ce070b380e29f354251740333f4f3a1b2442422222422fe04c9484a93c3cfd03fc21469a868e4b7c0c2e3dff3f6b25cd3f773f034311844461c3ca038))
            (.node
              (.leaf 0xbf00bba0b840b4a0b140ade0a640a0e0998096208f008ba088007f2077c0722068005d2052404ea043c040603980366032c02ce022001ea01b4017a00dc00a2 0xc72c21a0b240531c7085c2fb014c6ec21a28a7c0631af0829a39014c69c20b0ee40531a33da748c3a3a3a3a3a3a3a198050ab7cf69c888888892380b31973da71e1e1e1e1e1e1e1e2ba04cc60c217063c0531733f4f2222222222222222ee048c5bc2170a6405316b081ea199018c59cfd3c8e08e0e88e08e08e08e08e1f01931533f4f44418444444444442ce04cc4bcf69c8888888892300c31173f4f1c41c41c41c2c282828282828281ae078c43cfd3c606060606060a06060606060606060a782131073f4f1a1a1a1a2c1a1a1a1a1a1a1a1a1a1a1d8084c3ec216e8b6c0630f73f4f181c181c182c1c181c181c181c181c1ea084c39c21a8e640530e33f4f1c1c1c1c381c1c2ea044c36c210fe40430cb081882dd018c30cf69d1111111110f700d30bf3f4f1a1a2c1a1a1a1a1a1a1a1a1a1a1a1a1ac084a93c20e8fe40530b3083c3ed014c29c206f07b40630a33f4f1c41c41c41c2842828282828281ce074c27c217a0ab40630933f4f21821821a1a1a2c1a1a1a1a1a1a2a8078)
              (.leaf 0xf700efe0e540da60cf80c560bac0afe0a6c09fa094c08ce085807ae075c06b2061c05a6053004c2048c0452041c03e2034002a6027001ea01b0017a01200072 0xd03cfd3c908888888888888be81233e73f4f21a1a1a1a1a2c1a1a1a1a1a1a1a1a1fc080cf5cfd3c60606060606060a060606060606060ab821339b3f4f181c181c182c1c181c181c181c2c2c1be084ce3cfd3c71071071120a0a0a0a0a0a0a0a06381e33773f4f181c181c182c1c181c2c2c2c2c2c2c6e080cd8cfd3c6868686868b06868686868686868687a82133473f4f2182182182182182181a21a38a068cc4cfd3d9999999999999987b81232cf3f4f1818181828181818181818181818181fe084cb0cf69c606060606060606060e601532bb3f4f44441844444444442da04ccabcfd3c6070607060b07060b0b0b0b0b0b0b1782032a73da766666663d8028ca4cfd3c6070607060b070b0b0b0b0b0b0b0b12820328f3f4f1c41c41c41c2841c41c4282828e06cc9ccfd3d1061111111111110b281332673da7383838383838383818804cacacf69ce8e8e8e8e8e8e866011325308283c9014c90c21720b6406323b081a49b014c8dc207a06740632273f4f61861861e3c1e1e1e1e1e1e1e1e1b8078c82cfd3d871871870a98718a8a8a8a8a86e01c31f3082c3ef014c7bcf69c70707070707070707070ab01731e70819a1dd018c77c207e1f40531db3da74444444443e8030c75cfd3cfa0a870a8f870a870a870a870a870f9282131cf3f4f22222224222222238e048)))
          (.node
            (.node
              (.leaf 0x126c11be111110700fd60f460e9c0dfe0d6c0cf60c800bee0b600ac20a1c096e08fc088a07f4074a069c062605b0051204a0040a037002ca025401ba01140076 0xa42b5cfa4f34fc7d01fc64c608608d4b068860e301525262416118fa23685a27485c85c85c62747474b80d923304433e5340833e9718444443c18182d2ef048e108ac080e48fc0cf63c74a060614c868e60102e4329cf7bd0aec1dcd0bc74625b0e86600f37ab3f4f1c1c381c1c1c1c1c1c1c1c1c1c1c1c7a080de9cfd3c86086086086868b06868686868ae81d37673f4f6186186186181e61861861e2be068dd4cfd3c71999999999999987f013374b3f4f44444184444444442de04cb4dcfd3c86086086086086086068860e301a37133f4f2382383a23823823823823a7a064dc3cfd3d11106060606060a06060606060b381d36f33f4f21821a1a1a1a2c1a1a1a1a1a1a1a28e07cdafcfd3c792287878f078787878787878787879f02136af3f4f2222222222222223b8048da3cfd3c888888888890888e7812364b3f4f6186186186181e6186181e1e2ae06cd8dcfd3c60b060f0b060b060b060b060b060b1782035cf3f4f1818182818181818181818181818181ee084d6dcfd3d9999871999999998ae813358b3f4f18444444444444442ba04cd5fcfd3d871871870a8a8a8a8a8a8a8a8a9e81d35473f4f2222222222222423aa048d4acfd3d2308e08e0e88e08e08e08e8e9e81b351b3f4f6186186186181e6181e1e1e1e298070d43cfd3d8787878f078787878787878787879f01f34f73f4f6661c6666666666629e04cd21cfd3c860860860860868b068686868b301c346f3f4f1c4282848282828282828282828284e07cd09cfd3d8618618618f0787878787878787381d34133f4f44444441844444442ee04c)
              (.leaf 0x1395131a1209116a10d8105a0f680eca0daf0d240c760bfb0b180a4c0999090e0880081d07a30710069105d7055c04c6044f03e00306029701f4017d00f20083 0x1020c46dd047d090c71110e4e0e6c0c2e060dde6d560b9e28207e5e7d2e09ae083e1cb680d628f60bcea58878690305780710dc080cfb5c2450fcbc8889860b4c6060cea412203037306933f2f076f1a1281d318183ac03cfb5f6812dc1850fcbc90bc70b8ea40b3ed73e9319d114103f2f40af41ab021b802273181e33182c2e6181e2ae06080cd00ecc5dbc0cbcf7cc60746ce0b47f066c102131a1799fff9f739f49a19fe4a139a077868c111331160c0d9a10c10e0f0d20f14c04042d306ff3e5306143f2f4442294183cf030d3cc1a4cf94d090d0c1cfcbcc60e146c606060e3011215ba0d7a01b9fd9853be0e0e175014400b15ff05f308f73deb3f2f40af41ab8071b318291b2c2e6182cc050b5034302133e9341ab088f31e318192b1e6181e1e1e1e29806885e60dfe096e0c287e5e835604365c111e5083079e041020c7b6de8f94c1850fcbd07471b0bac0a3efb27cf0a233e8f6c1b3c3c3c291b1ac044844e0e668486287a85873e041eff81659f499f11b0e19b30d9d781840a31d333e5f3df33e371f1f2c2b11a2fe03882461882867eee329e7038383859c079f6b9369a1319fd99fe59f1b820c110c99e1e0f0f16c024407330d73f572c2932c58581bd3b040a3d0c5d008cf63d1061111060714ac70be01420118b5d9f478fab8e0e1c0e17c01e42633ed7d522222226661c3d803cfa3cff7d020ca24c8d6d07cc18f94cf63d40606151ca4fce0b2010201181af89a5ab8e2b8e1c1c601a56b411b09048b0f633df32c7281c42848192bf04482379d947d2ee50a3650903257e07907bc159cf8dd0a8d07cc7d4e468b0e600c204182839f298c220c22be17781a411b0dc73d8f401f51b2848487d1db038))
            (.node
              (.leaf 0x1662153f143711cb1177110410550fbe0ed10e2a0d770cc70c080b7d0ac209ff098808e5086707b10737068505e7056804c9044e03d703080282020b016100cb 0x351fefa1dd86918faf89215d9f479f518d023b920677820dfb0d158c9f0cb330d899578285eb827b81d99fc3891ee59fdbc4111f419201c581e582178f8d38c0e9c24967020760683a1918a21ca03b5e10b979075a071da212d86ed8755873f8a918ca7891f479f51a03f8d0307c420c982f781c584eb880781e5a083891382738b578677820dfb0a3588c98d1e1d22d1578184a0f5b716273f9e0c701a435709d716bb40cb1f516663d802898e084e143e80b6106e640e0ea6ebe589cfe7831c0710f2fd4f84cfebc3074a0890890988898e601323c7628146149e073e04de7c26828683d67bae7c1645845a585c3859c07901cde8390c4efd077d07ccb4bcf10bcb07f466c0d208d8ff38147a0119f298f238c1c0e1620e141415c0285fd812da0e1a17d9f738d8e0d8b30e330e333316602c400b0e2b0bcb088f41ab293186356182c1e186181d2af064886040681061c308888305030307a5de0990c3cde0c424c38cd09ccf75d0bece915089110988e381020d1aa12d99ecba0d59dbdb0d98c30f0c0e8b0f3c0e79d83040230387407f7381931c1c1c2f803ccc82f63b5e7b967bae3e4444444444844887580a1fe581379edb9ee599718f1e1e16c01a4de7f87ea0e56832680ee7bae43e484444888888750091fef84b189398d9c1c15a9c1c14c0207fbe12c624e67e860d5770303638eacb4383870530091f1382478e838793d324f0d958d8d278dd0c70264023082708ef406b1c381c528338c03487371c04b6855e46a430344e24347c34585980b90d5c0b0d06ad01ad864ca9924e3c0c215b9123a0c99c0e0e29f8c997501e426b038b407741029b3e370242bb1e439241862422241c2ea054ff2c103cf85cf8dc6c60bcf07878b600f2091931f639d8e0e1c0e0e0e1670227e8608c6191fbc35a604138e044e3836b63fc3360610b183a9a0e1a157a7391111111211111660266e3ed742ef06e33e1740834243218224443933c1e1e1e2ba058)
              (.leaf 0x455543de40573eba3be63898364d33ec32052f662e6b2ba92a7a28ab259f2514237d21e121811edf1c501b48172c13ef11c50f400d9a0b1b088d07df052b026c 0x10d0c145d004c14413c0bacfa5d008c242a3e80fb5c35c40fdc275cfb1cfa0c88490aecf72cfa3d01fe2068f0efc0720cf8c55889f88ed870da03985fba1a188578275838f86318c158747a077a1859f6fa15d9fdb9f519f9d9fab83c183079f41a0d59201c581e581fb8217a151a0f981a5a91f4b817582ff82b583918f1d84858827a011828547891f47b6d01f6b8491203fc41f639ee584eb8d1e179cc012449d09ed105f880dac0eccfa7cf8dc490aecfa3cfa8d01dd064d06ac0e2c0f2ca680fb5c148901fe20fb1cf72c275d90f0efc0732ac241c813c551c3c0d079d03bd0d0c9e7c2a6de413ec506c13dcfe1c1488ee5017fc0bacfa5d008c447484230c0f9c526c144c4f9c28490aecfa3cfcecfd5d01fc1e0cfa0d01dd064c900e2c403c0fdc10bd94946068f0efc09266f11db41e706770d9f39e33f1331d31d6b15972f0f40e7425b0cab0a5b15233ee3194f053dcb3fb73ea33f3b3f571a060f88223e8341ab2405ef038b100f03cb042f051308c3299b1d431f2bf394175308430723223b40230d03e7123e8f6119407f181a3c2f39802c81de83ae0cee177e16e686860a85767b967f6e7d471008ee447d0680ee8326480716201e079607ee085e3a140a2611867d2e05d6447680461207ce247d1eba2a80fe3034785e471c061e731a27153f3dfb401b40732487128f0d9f42bb3ea33f3b3f570783060f04773ec7407741ab05ef038b03cb03f719149b08c39408431e3b40230503e7123e8f5911407f181a3c2f22f2df03884b618de57e6863e0a14b61bb67dc6329e84f7c58407667d3e7c6e2485767d1e7d4680fe351080ee83260bde0716201e07962a2936221a30c87877e04901cc386c7d7c341c51ad046cf72cfd5c681e0c183e2106ac275d44284f9c0f9c34103f09072c14720cb87c548cffcd09ef890aec4424f8dcfa3cfa8c4901dc0eccfa7d064c526c0e2c0f2c230c6190f13cbe00b20e990139bc99fdb9f9dc4111f419201e5821786b2148d8c6960c0c8d8ed02843fe2e2e81e67fe6120e454e83ce81de0cee1fc612b6d40526050681fe80b6804e2485767b967d1e7f6e7d467e767eaf1008ee447d0680ee8326480bde0716201e0796085e121427ce0a26293607ce11860a3034788776051075c6a8c39fd0c2d0aecfedcfa8c11dcfa0d01dd064c90403c0f2c1428230c6068f1f8b240b216d87098ba9a18fa0278547a920f99f6b8286909286778b578913a083891ee59f479f51a03f8d44111f6382f781c584eb8807a08d1e1f1c48125fba1a1a0398b699fc3852f82876d909b8d13a031a16d8ba9ca02ff8175a18fa011865d846181f38a4d844b89215d9f479f519faba03f8d03c18307c41f41a0c9a0d582f781c5880781fb82179ea083891382738b578677908e848c0d1e1f1c4816407327f70a9b3f572c2933d185b2c1f8040863e809e0e1e151ea4122e7dae0a8616247b967d1e7d4680ff10447d8e13ae07ee6a7bee0b2608363e5e322a34787c905920597ee868680e62da61c367f0e0b28804607ce112e2485767d1e7eae80fe0c1e7d06835607ee6209ce2a222dee3034787c90592069209ee0a3034787c90a57807163985eb916385b99017a1a1a15d9ee59fdb83c1c4023b911f41a03b9202f781c581e581fb821782738b578a819fdd8b7b873f9d0d844b828984218485949da01181f384891f479486a03f8c0d1e1f148fa95e02041b31ed31adb0bf72257153f40730d9f3e0f3f57060f22419341ab05ef3df7412b122704e7271b3fbb3cdb187f149b08c3157705ff940723090b293b402303e705123e8f2509407f181a3c2f72a1e52bc044fe33ed7411ba002833dcb407f078388223ec7038b09d721412b091a3c43a389028ce3271320ff389704c722c715473d83202f15770e7f434342db293b142308c313e70897090b0843175310ff02eb4183431f3edf411b12bf0b8fc2036f03b36a3e371242bb3dcb3e8f3ea33f57407f1a0783880477223e834077419341ab05ef038b100f03f71d3df74107412b122704e716af15030b8305930cef041b05643c3e389024f699017869185db8597941d8a118d5f89f3844b9f6b8709a16d848584218ba9ca0365a0118284889888c98b1191abfb200f891ee59f479f519faba03f8d03c18307c4023b911f63a03b82f781c584eb88078ca083a095891382738b578a8186778d1e1f2d1578167dfe6b260cee1fc6284611867dae35cf40148e050681fe247b967f6e80fe0c1f10447d067d8e832648071613ae0796085e09ce4e360837ec28d62c461a0a3478874b455e061abf17e73ed70bf7048b153f1f5f3e27090b06cb10ff402305187f239b16f7123dcb3e8f3ea33f57407f060f88223ec705ef09d7113df7122704e7041b401f0f7bf60eb723571623091a3c3e481a2af034ff7c2fdc80bd0bdc225cfb5e800a0d03fd0aecf72cfa3d01fc6a2088fa0cfb1c275c0fdc34139c33bcfc8c1468f10e96867c6600f2039870d924b83d9a1ef82865d84619f6f895ff16101b581d9b51f1b9fdb9f519faba03f8d03c18307c420c9a0d582f781c5880781fb8217a083891382738b5782c98677820d88c990b21e1f2d1578167c4e369617ee877e85ee2aee473661062dee85767f6e08ee7d068326079607ee7bee09ce2a0617067e461ef61d6e3a06de12112e284619767dbe7c6e0b267eaed47d4607678483560836c8787c903455e069f6b82619f979ee5a03fc4111f6384eb8d160c1df81270da03983d9924b865d8461a1ef8387895ff16101b581d9b51f1b9fdb9f519faba03f8d03c18307c420c9a0d582f781c5880781fb82179efba083891382738b5782c98677820d8f9788c98a8dad82b21e1f2d1514681a40ff40230e6f050910ff1b4b04c715772067283b0513070f430b3e4f123dcb3e8f3fb73ea33f3b407f8804772224038b03cb03f7042f3df70b8305930cef041b1f2ff628e3162311933fef1b571b5b1a3c3e481a2a28d03cbf742f743bb036f6a1242bb3e8f3e832404e73f23f63fef3e4f16f7283b1b4b10ff04c720670477881b571577070f041b05933df7119303f73ea31b5b1f2f0b8328e3430b643c3e481a2a28d03c)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x3e103cdd3a1837c83626344b32bb307c2d312bd627ce243d231c202b1d761b3317ee16e01510131410ae0e2c0d910b740a2f093705fe058f037402980179005b 0x852e192e81d60a0bee0b5e84e68536123bc07c564207366285767f6f110280b698788567300411cb1d2f09c340e740df3f43046bf607ef1242bb3dcb3e8f3fb73ea33f57407f060f887d9e4027405b03af02e30ea30293e44c8455066306cb039b9407233e2be00427035704f32d193eeb427305af1d1a270539342b3980249c343ab3f2707270cd318773dbb438b05046b053f3e6709391242bb3e8f3ea3407f1a8879402740ff03af02e344f451431f02eb218706cb039b94293e930357b20247193c4191a3980289d5c5fac74dc40dc22bd03acfd0c5e4d0aecfa3cfa8cfced009d016d3780109ec813cc94d4091c55d7d811ac14f10646864bfc0c206f874f845783f786e19edd82a15d9ee59f479fdb9faba03fc42013a02d8149a6422481cdca109f15f0021381ab8698812388b89e20c8d3415c018457a06fa133895390c982a15d9fdb9f51c4023ba013a02da6422281cd8e9f159f49f002138496812386b69e20ca33415c018438b2ac717eb36438308af40eb07ef123dcb3e8f3fb73ea33f57407f04776542bb4027405b02e30293444c8441431f06cb039b94193e2be0035705290247096933c41946682b8034e3e165e87167f8e12664676161e285e44f6346e46ce6bc681ce7e860e162d062b46144e2db61656822e7d962485767d1e7d4680fe340f0608eeca38804e81fe05c61d47c80c5689e87a1c0cc621de0d9647a6073610868197b8084e06ae09e637a60a2a4748567300490d0c1eac3a3c141befc5e01a4cf94d0bccf72d01fe2011dd75850aed1503fe83d1300bac44bcf10ace600a284cacbc578c68dcda6d0f7c94ac95fc14492cfbfd0f6c24577c24cd022d0e2c48fa3cfedcfa8cfcecfd5c681e0c183c71009d016d03fc0ebc0b8c3a8f9113d210d50c7c0bac17fc1b2c0e6e505d4c210cfb9d69e012fcfb2d045c081c568c1bec341c2ffbb41a4d0411dcf94d0bcd30f72d650aee8101fe2174bcf106468e600c346e38663c461426395e7b967f6e340f073c38804e1d47c80c569883060cc60bfe0e467dce132e2386097e2b47fc12662bbe0a87167d96822e88240d967d467d1e040e0e160df7d20d267a08ee7ca6f0b41086073605d61263e805c6075e81fe80b60c1e7e768576587883234d4d03307c091363277f3f27163b159f41133ecb02070b9715932952d1a282663363191c661c46c198078a178b8ba1d58a139ec9a1c1838583d58c219f658282359105a08db70d1382d79f758481238201d9706e1f499f15a16992891ee59f479fdb9f519faba03f8d03c1c4023ba6a8a15d8e2013a02da07f81d78171d0222642149e2159417c0145c5c50bc5e4cff7ca28c88ac1c9d052d037d059c48fa3cfedcfa8cfd5c68c5009d016d03fc0b8c94f8af80109c152d0a6d09cc16bc17dc11ad046db815101e0f710b4c868125350aed01fe207130f72c4ed0aca0be00b21c18a13a0a5a1c58235a08d83858797a1599f658284891f479fdb9f5183c1823ba02d8171a242109f15ee7001ab812382a5a1698ed01ee5a2a4a15da03fc40e261e20c8d1417c0184f1d037c788cb70ca28c9c7ca6fc5a7c65acff7c54ec1edc193c11bc1d1c176c149d047d046c2448fa3cfedcfd5c681e0c183ca679009d016d03fc0ebc0b8c3a8f9018ad10f8af7380109c0d5c152c14091d0b4c6680f72d050aed01fe207131144ed06468a0be00d3583270717b31033236f12570edb129e02e3a0dce00403054b1b1b48191d2f2de03c8af40df438f21933dbb053fb73ea304774027405b84153e2b3e93e00427054b42d311a03dcb393d42bb407f881c4c046b13b4191a21e492af0409c34343406f07270cd304bb18773f4b053ea31a402740ff03af02e344f43e93b2040342d30da03dcb353942bb407f881c4c053f24cf313b4191a21e492af044fe4c5facb00d0e0c990c40dd03aff01448fa3cfedcfa8c183c11dd016c0b8d13d21034f8af800d5ec8091fd88a3c51acc26d0b4c2680f72cc4d50aed01fe20713011acc4ed0651887924abc113f93226b414b43672213171f419f0b6f0a4b438f123e8f3fb73ea33f570477405b02e302934484093e2b3e93e0035704030247054b42d305a03dcb2d3142bb407f881c4c046b313834194621e492af048823615e60d26b47b960f06885878856505f0061a2742db0da7175305ff10ef431f411b05054b0247b20a33e0dc3e93090cef2b9f412b41073df7123dcb3e8f3ea3407f1a07838829402703af02e3a0e4443c42b7389024e25a1ef9fa1829f88c9fb1f51a03f8d2013a21f23a0839f4982138519d93a27a0d8fa9c0e8f94c026731a15ba1799ee59f51a03fc4023b8e90a15dd0261f23820d979e21d1c48145bfc9e3c13bc976cfb6d01cd0d0c4d0c0b4cf6cc317c597c34f9ac091c13cc106c5a0c1bec289d045cfb2d0b4d028d105c140e6c141c31bc5e5c0bacac4cfa5c24578b080dbc0bcc0ecc10f8dcf7ccf7bc48f72cfa3cfa8cfd5d01fc183e2064750aed0f0efc06217982b59f15b1111124af17781a42e704ef0933407302d3042305054b041b41173ecb42d340a3441709123dcb3e8f3ea33f57407f060f88111542bb3df33e373e9f0403b302f3036bc2e20d43c4f2f8020d1f427b401b1242bb3e8f3e373e9f03b3036b43f221a184222fe03c8236050e7e5e85e61fe67c567b9680fe0f0710121a8576080766081e05e685cc9e5f0049fa1818385698213a1699e45501ee59f479f51a03fc40284a15d9ef9820179a1e21dd80e446313e73ea374f2d39a020)
              (.leaf 0x37f33644335831562f4c2d492bf12a26295c277e26d32565237521e5215620e31f451dd41c701a73194818ad167f136011190f620e3f0c8c09880665051802d9 0x434f08af410b40eb3e6b0c630a8f050942bb3e8f3fb73ea388458b3e2b26054b11429b40ef4273182b05f70d04f32d3c29621f2ef02c9f318ab42db3cff11db3e1f34eb41e33db3455327f724871c5b17933dc33fa341cf3ea33f3b407f1a0783060f88f9fd42bbe1613e93b20403024740ef4273182b1a276e431f3e9705ff641753072304f329071f0905393c29621f2ef034f9ad03ac75ad0e0d01cc253c24ccf86cfa3cfedcfa8cfd5c183c11dfd7e50aed74f8ac98100c091d0a6cfbad03bc60ac2bfd9013cc941c7c14f0a588748bbc0c3f33401b43a780041fac04a340af10402303436422c318cf0fc71bb3065b3d8f40a3123e8f3ea3407ff1f542bbd9593e2b3e9303570403054b21053c1d1a238e028a3680161e463ece2087747c36401a0a2b8e0f5684e6120e161e5e0836144e1376856685467d96247f6e7d467eae08efdbe28577aaaa7d26048e3a4745e471c04929e839e87060e3e09e60bfe7d2e7d467c567d264c048e81de84e615fe6630c4c4303e6366c4c329255c0d146d002c693c221c7d9c4aac410cf86c80142448fa3cfa8cfd5f97a50aef3534fa4c0d5cfb2d0a8c26ec289c54106c3cbc1c2c8e874688e380b3f4306a70a6f104023123e8f3ea3407fe5c949252a34f2f8028fe8c379c2b7cf6cd09ec142413cc1c8c1b2c17fcfa5c48fa3cfa8f77850aef1514fa4c0d5c152c34fb2d0a8c26ec106c3cbc1c2c8e8746887cbbc0d20058be39fc79f49998c30c16388f30c30f0c1660305a680e684f612667f9e2485767d1e7d467eae0c1e7a06ae08060a960a7d9608360e160d96c84743a3443a45de071cde086e0be620460b9e12e6815e2086afb483de0a402e81c6893613ee126e85e6121a22247b967f6e7d467e7680ff1008efa3aa857772725e785e471c051cde086e0b9e12e6815e204286aec8319e7b1e247f6e7e7608ef6a126e13ee85e60a127b979a857680ff11a23e3027677e0510d5c2a3cfcbd01fc11df36c44bc4ecefc09227d83499f29823bd69609d9df8107e860d4e2080460a13efb485e6120f56055630561d1e1a856685467d96247b967d1e7d4680ff11838a857752525e4745e471c059d6b3f4340731f870d9f434306fb9402eb42bb3e8f3ea33f57060fc12542b30b5709f72919252d2f293d46c1ca050933067740730217036317fb18731d4309973e53123dcb3fb73f57060f88a12140ef4273231b633c1e3639803cfc1a13d8fa9a0a5a005a1e3828486868b8ecf85ab9ef5a1798a891ee59f479f51a03fc45adca15dce8e9f119f65a15184dd820d879783859791d0e8d11c701a438f2017196f42bb3fb73ea304773e233ecb041b3deb1d9f09f70d173a23a1d1c1c192e904080460be67c36247d1e80ff2a2a74789c25f0051f69a005a1a1849986cfa0398fc181699fbd82837dca3201759fab8307c8889f119f65a15984dd879783859ef585aba17984a1519ee5d4a15da03fc4569791d0e8d10f97781e4377249f3fef3fd72d83405741cf400b067713c76c2c4b1f531c3b0e5f29ef032f427b123e8f3fb73ea38d0d3e233ecb42b309bb041b0f2f070b093deb0b571d9f09f70d1742f30542a33dcba542bb407f88a905ff06cb06fb16db2f23a761a21f2ef03ccee105e126684f680e60736c80d968047fc040e06c62ff630e63a860d26132e7ca62485767b967d1e7f6e7d467eae80fe0c1f1112127d968546856608360e160a6584743a34471c07109ec0e6c1b2d008c0d8c1a4cf94d0bcc97cc24dd0a0c48f72cfa3cfa8d01fe2276850aee1414fb2d0a8c106c1c2cbc8e87468924b340f2e81239eff881fa18755a08b9ff982841b827fa0358e9f479f51a03f823bcec09e21dd80c750da70cef41073df705054b0247e0dc42d315123dcb3e8f407f88959942bb1c03af02e3a0e44c059b06ef103fec0837193c42d38e0209c33f2743ab072704bb3f4b0523e703a709053f220b146b3e6707ef3e8f3ea33f571a0783402740ff03af02e30ea30293e444f4843f874013059b04ff06ef025f1d23ec153e93e00427b242d311a03dcb919542bb407f881c4c0d3c42d438a02498e852662be859683ae7f6e7d4608ee80b67eb68026106e7c567d26143e048e0a964426074e0a0a7e28d60fde804fc0084e3a460ddfe889c81d460f0609fe1204bfd805267f0f087d1e0b36227eae85a61b407b971b22857680ff1038987883a308714059a372b2f3f4311db04f30a9b06cb02eb3ea33f573f87406b1b2e1c2371819281f1e371c381c1c387c08481f6098e871e6dc62d56859608360c2e7d967f6e7d4608ee80b7087eb680260b3609fe106e7c567d27c0143e12084e048e0a9685a60b407b970b12857680ff10389847485a71c04973b213b0b973f671dd70f031183434306171793073b44fb3fdf0693027f034713cb099742bb3dcb3e8f3f57407f1a07830477699e402740ff0ea344f44c843f5b3f874013406b059b04ff06ef0407025fec0837052c3c42d38e028))
            (.node
              (.leaf 0x2da72b50294b280825ff256c23b12304226121ce20751f0e1e7a1cfb1b7c1881170b154e14801359119d0fbe0f2f0d770c390bba09db07b0071905a303a80243 0x43430d77165f0b3306bf3f4321027b0ca73f7b459b0c6f02f3043e9f3df3050d1142bb3dcb3e8f310e3e97039b160a3e233ecb414342a342b3041b070b06fb16db151c1b22f3a21f2ef03cb4983e1a09d8bf793818761a00586cf9f0f8e81b189a181699fbd9ec7829f4796871f4b9fb1ca04218391851f119f65a151838584869ee58e329179d0f197781e43742f33eab06270443400f123fb7290e940a3ecb414342a342b316db093dcb1c6522f1a3e32ef03cf4987618a9781b189a1862781bba0078595990149817181d7a07f8e091ee59f479fdb92871fb1ca042183919f65a0a1a151a15983858b6d9790f8c3958f197782042f3fe3f1f3deb0a414342a31a21d283d902887c609d684e681660a128b361a2a12667f9e2485767b967d1e7f6e3a7d2e07362c7d9682868546856608360e162db65e45e7443a45de071e4340730d22c341533f6394093311525e31f22ef02c86c6040e100e7b967d1e2a1d28a492a36525de06101cc18dc0b4cf63cfd8e50fd47ca5fc7e00c2dae5480e686863ca64586361682a6829685767d1e1a7d2e7ec72885660e160df612660aa4bc63e4e5d00610d8c081c0ddc201c14c80a4d03fc70f72cfa3c24380e6e50f88cfb2d050d0acc106c501c253c8f8ac7c8bbc0b2e5c4e2c3fed022d9999871999998cd8ba0132031852d86ed876d9f718abf85cd8282f38820118a8201d904599f498ea03594daa2d3c40d203f9f51891f479e1df80a40ef050e53090d3fb73f3b883f8704ff04f70a1f04cb19391040af05e7402311b1123e8f406b45a7407f253c3938e01cf162c5683ae857608ee80267c567d260a967cde407e05ee4be67eb64cca04be08060b367b960d5e80a67e8618be1ca60a09ee815e127f0e143e6a7e760bce7f6f1009962a2080461b5a248b4e80fe7d468b167d1e80d609fe42783a3871c0497b92b390779ee59fad9fc382cd812f930265820188b0827f8357a01184d4891f47a0358ea2d3a03f9e1c8d58f58145dccfd0c0bdc203cff3cf72cfa8d162cfd6cfe1c166c097c98132c100c357413fc401abd008c169448fa3d01ac65169d01fcf0e474be4093f43154709c30504f33e8f3ea3458b406b04ff15093c582ef01cd8174e3d56868624857680ff3a802680d63e060b3609ee227d2e05d609e60a78b0f63f8049cde126e086e0be60bce815e2085e6da804642a20a247b967d1e7f6e7e7680ff108b1e8b1685768b4f327f0e80d609fe09ee1a5e7877e03902bc39bc24dc10dc17cc410bcd0d5d9414209c0d1c0bac48f72cfedcfced01fe2011dd163d162d0aed169cfe1d01ac166c13fc13dc24bcf160bbc0921a1837d830ba0099f4baaf99438ec0cc01a562011a031b20c67832d935d9ec78485cd8201d902852d86ed876d9f719f5d88891f479f51a03f8d4422c7a2c5a15da2d3c69e179cc00e7fee13ee261e815e85e612b2247b967d1e80ff1008ee8b1e8b1685768b4f12ba822e5e787471a04907bc16bcf8ad045cc68b0b0b0ce340d21a98917882b9ff79feba24d84fb849b8f8590d39ef5a179a89ee59fdb9f51a03fc4023ba2c7a2c5a15d8ca79f839ff98819aaa08b979e148c9c6816410b022b4167f63e1b402307271a7340af09051505f70aff427340ef3eeb429b2529054b040304cb0357263e2b451242bb3dcb3e8f3fb73f57407f88458bfd7d3c2f238e0208046151e7e5e247d1e80fff2f270789e5f0049fd183fb8977843586f39ed9a08dfb025b90029ee583c1a2c7a2c5a15dfaba9f49a139b70e9e86849c9e14b11c701643c7295b10171b8311630d07041f04a309734023123e8f407f1a060f88458f458b42bbf1713e9340cbb21d429b42730aff6e05f7193909053972d296238e0308b18b99820f825184b9a0119f0d891f47a03f8d0307c476b6a065d90ca14d857f82fb8a9a829e14b10e97c816410b07ef416711db0933407307271a7322e71757056442bb3dcb3e8f3fb73f57407f060f88458b693e2b26035704cb0403054b15429b3eeb40ef42730aff05f711313c2f21f2ef028)
              (.leaf 0x2ff32f242e8d2dbf2d2d2b5a29a5278324fa21e81f771d381a6a18bd172d16ce15c614571377127d10fa0fa70e030c9c0b6d096e07a705d504d6029101da00f3 0x41ef0db30d7b42f33ef33eeb3e833dcb22241d211a2c2c39804483de319e88f6828e0986c3e2e6323658730079f3785eb8973891ee59fdbd490c0d11b8c0d0d0d160d1615e0327dae086e0c4e7b967e5e09864c3e50879e05107bc6ecc0b3c1428fc85ecf8bd0a0c24085c1ddc455c22bd03ac341e9c096e3b5113ec275c5ddc1a4c3d3cf94e51850454d46952c69887cbbc1021260f66824e3b16881e52e68666158e193e247b967f6e1c7d2e073728855e0b960a86c3030623aa3448cc843446634443484c5c3f4129fd18345884987fd8bf59243848d85759fc189215d9f47cc871f4b81cd83919f738bfd8bbb84eba0e1ea02a1c7012d83d3a085845788ab810ba8d28f0e2a23310e197782845fc4a2d067c6ecc238d074d003c75bc48ed02dd00acfd0c28fc7d4c85ec4d1d0a0c1448f72cfa3cfede54fa5c1c8cd4fb9c5fec275d0abc61070d098f50096d13ed541a4cf94cd4694e46869887cbbc12297711db2f574073153f1d0b34b73f43079f15d71ac30ffb0c63104f10bf1bb302cf400f05234273426b1242bb3dcb3e8f3fb7910e3f63039b940843072331053ee717fb09d711c31841c3d48e025b07a744fb5106933e53351a5391a46621f2ef048aafa1a1a1ab87f7911d82619fd99f6bd8160b2787618f498a9783b981b189a18627a501bb816982d00149817181d78141a07f8e215d9ee59f47c6871f4b9fb1ca04218391a6952a40eb10f97781c434f123b402b42833644e305054344fb02173e533ed73e025309f708af40eb4037150942bb3dcb3fb7890e431f039b49291c405b40ff028303af02e30293a02a54831a621f2ef03ca5cc327c851c91ac48ecffbd0e4c8ebc1a2c4dcc3f0c424cf73c490aec390c7cfa5cfd8c0e6e50210c1c8e79016d03fc0a0c0ebc0b8e80f91d00dd03ad0cfc22bc74dc455cf9e0085d690abc60150c7d4786118758870cbbc1323b62cf61f6e51167de60a0496168e7d56125b6608e6605824063cce187c267b967f6f021c7d2f2838804e05c632a27e634c525de0792be86866c354e7e667bee17f68576fa1c863e7d2e07363880b681fe075e05c605260b560986168e6256236e48c523a5b409113ec1a4cf94c7d4470f78092f5c85ed0a0c45e0f94c1448f72cfede5103fc0a4e80606944e1cc686070cbbc142e19fa1a15b82f906b1a1799f7984828f826184b9881f55a15d9ee59f47b8874a0141d0130d289c398d16197782443b91518281a05b891fdba07f8149d0388d191cb98d1499f1614c02c7cde17ae801e247b967f6ed281fe05274012e60a3e30344658ae634585f4091fbc5c9cf9bc1e9d098d070d003d13ed685aede01a4cf94c48f72cfa3cfedd95009c0a4e80d469446879cd186070be8152059a01ba8a0f79901b59f4f9f1b9ef9828499a0459fe789215d9f47b09f4b81cdca1097aeb10e91778184039f55881d810b82759f75a0f7830984fb8351a01b9f2382a6889ee5ae8701cdca0ea04584998a0384a792ef952aeb10e917781a436344fbfa40b3047312030c051242bb3dcb3e8f590e3e97039b943e1b3fcf490d1909332a5392c621d22ef03c83dec01af67dae0be609867e5e7d560a7b96aa1d2881168a122a12663034a7258c43a45de08934413c6ecd0f8d09cd02cc640e382e1d070d13ec5fec1a4c490aecf72cfa3cfedd4438fa5c0e6cf86cff3c501c253c977d04144424ccd4694e4b188748bbc112215861fd9a1ab92598b4981bba1b182848235d0014981d78141a07f8e1ee59f47a6871fb1ca042183919f0d8a0384a795289f8eb0f917781e54583d2644ae09a62d260be60986100e7b967d1e921c7ec607372810860e468116280e4bbe3881fe075e05274008d6254e50a58383ac3e45de081138c2e1d13ec2e5c1a4d14f86d022c7103fc0ebc0a4c7d448f475870ccbb811284e7f4684f62a36580e7f1e878e0a12067e042e040e06c60885e604a613ee22ae81d622421a0e160836854682867d967c46142c2485767b967d1e1c7d2e07360e465e4d243e5de0590e2c09fc0b8c490aecfa3c0d8cb1205891890890be811213d90989fe789215d9f4781cd8b1f65820d8385a924a10d10e917781e76f3eab3ed7148f09d7038b3ec73dcb350e940a414342a31d1a218a2ef02c)))
          (.node
            (.node
              (.leaf 0x26b6262024872358222b216020c41fed1f8e1d911d061bba1a1c181216bf15f2147e139b0f410cca0c460b9c0a94093d08da08280579043a035c02ea0226013b 0x3f430a6f0a27221004b70273382a2f4c2dc02cb49813dac9f4f827782859386cf9f0fa3758481b189a19ec7868ddd81e5a057a2f69ee5a36d871fb18421839197b590f9778147e76c42d305cb42630c3fb3435765123dcb3d8f3f7b0363077341df666512a1c5481881ef048b4981bbd00149817181d7a07f9ee5a36d871fb1842183919ec789a181b1a420f948cf8ec01a41ef0d323df30504730c3e130994e140af392f4b2821f2ef030a543633dcb3e8f46db0e94511c62828292ef038a1a8a6405e6087c6e7be6227b9729b2079662303e965043e5de07100dc1547905286d4a4bbc0f2a368476856e0abe17767f8685767b967d1e8db67d2e073728812e815e07967be67c6e7d3e0805e66418de0a0e7a7f661186072e0536a3c82703436a525de08957d07bd0b4c888908886868b06954e6015343bec085d07bc15ac6ecc147513ec5ddcf94d0d8cf72cfa3d1b6c3a532502bc84606952ca087cbbc0f3fa3068b10933dcf3602170e9f115708af050e431f3e97072303cb07273ee7079b1777054344fb40af3e5351f513e1f5292ef03cfe8c267c38ecfc9c08bc0f0c143bec1c7d09cc350aec38fa5c1c8cf6ec0f2c1c9cfb9c5ddc243d0abf50172c150c52fc47ed13ed02bcf94d47d44e187d4a4bbc1020398f2186cfa1a182a15d9f479f4b9fb1ca1edda04b8bab81e5839383cd84878d8c9cb0fa948d68e502464bd01ccfd0c5b5c38ecf94c648b0798706068f987863463c192b1c2f2c5acc371c08bc1448fa3cfd8c0e6e50f6ed025d02bc5d5c0f2c1e6c5ddd4b04e186954714657060b87301920398c97a0819fa18345a0f79f2988c10d0d0f30d10c0d1f30f14e0345e0e19b64d1e852e48fe315e253e2bae833e83be6c4cae247e196e0d163ea614267e861df60c365fbe8686047e1a8eb41b860977401d46075e81fe80b6804e382485767f6e863e7d2e7ec6073610860e467b76812e3d8607960e4e37762ff60f362eee2386097e121e84c7a80a871c23f689f75a7ca686c61c815fdb287b967d1e0a3034a9065043e5de08107bcf84cae4c25b0147a4c9c0cfc5c5a4c13bd077cf87f641dcc0e2c09ec4d0c329d02fcfdecf6cc4454141c5e5cc80bcc10fa7cf8dcf7ccf7bc8448f72fa438fd8e50210c1c8ea4bd75887cbbc0b24094c9d460c4a8b8b9550b86078a28192b936c3ed7123dcb41df222421f73868383851ef050c9f05033e77433342b70f77f21242bb039b9427518312a6282e5542e181e28a068806e7fb683de7f5e7c261285767d1fb27d2e073729327be67c6e7d3e06d6642f2e0a225e9634c43e5de0695ad105cf7ccc8b1bca4bbc093ed702534037053dcb0402f3092181f4b1a621f2ef040b068686193e302605b612be7cee866682460d065d4e56de1eefe483de7dae05361a3e4be6260e83267f1e81662485767b967d1f9a7d2e0737291a7bde7be67c6e7d3e0805e606d6642f2e0a4303e723434c43e5de091f9d10ac31b0172cfecd0d5c1434680d077ee41dcc0d8c0e2cfdec44f448f72e24a9575887cbbc0c23971a5307f71ce33e8fc594084302d303630d9f5183c481881ef034fecd10ad0d5c89088999870f600e3b0c28bec0fa3ef650210c0b4c0d8c367c6d531206207bc0d20f79702619f55a08239861f09829ee5dc874a3c96952a58d310f97781c42f3025309f7240d05091104c305cf09733f2f3eab153dcbb50e94755529181a54b1a621f2ef040)
              (.leaf 0x2f2a2e202c952b382a3529a62870278626d724752362225020aa1f5d1e7a1c6619211806172415e91525125611270f770d570b8d08d406fc060004f5032900e7 0x3f270c6b145b0bfb0e6b42bb46db3e130aab56335161828661b1661c586c3a5e070856e0b86307e868e8e1ac685a6254e7de67d0685660a7c0a3e098612e6201285767b967d1e3940623034a90634c505f00818c34504d33f1f43273ed705f3408b47433dcb46db1c0293a0080704c30b47051f3e261a232c1c31a639804486ae1906864e7c2e7d560a7d068566127b968db740523034a563a634c505f00910b4c205e6870fa0cfbcc89886c78b0eec0d243f5f43570c8307474327412b411f3e1705153dcb3fb746db0293a0181a232b1d31a6282f804cfb5c1bfc1814205d0d8cf72cfa3d1b6e807460688cca074c698a0be01421ab9f63a19ba13182868c0d119a0e0e98d31417c02a4e761a0e87364d6e4d167f3e7d7e2076053e867e7c8ff80a1dd67e3e7dae7f6e3880b6075e05c6052740127f7e81c6233e153e1f56102e86c62a8db67b967d1e830344668383a634c505f00b1046c3e1c11ad0f8c4b9c48f72cfedd1b6d03fc0a4e8060688cd06899cc698a0be0163ed706ff0605119f213343630f2f0a3dcb3e8f46dba00d181a232291d31a6282f8050bf3c326cfd7c345c27dc182cf7ac14f72cfedd1b6c71016d03fc0ebc0b8c0a4e8024f88c106c3cbc60688c94786cc698a078b6817288e25ce2076199e1dd67e3e7dae247b967f6e8db6147c4608361e5e444cc8464a30c3c34c38cc5d00c90d5c3cbcf85d046d68275c5aec1a4df8f94cf72cc7d520ca0a0be00e2e9db10d0c795c551cfd0c09cf70881454fc332ca817ac173c40faac2a6c209c0d1c1bbc13fc166c7c0c0ecd01ad004c7650fa5c38490aecf72cfa3d1b6db47cbbc07265e30b6114640f67e86122a8e0a42d604960b767f5e7eee222a247d2e7ec683060e467f0e80274c80d60b3609fe387e860e20815e100e168e0bd628f67bf682a619960c661f062a7e376e540b9e7d567b961c104e07667d1e8db60dde068e153633285eda3e5de049b05dbc2e9c250d0c490aed004d01ac7c0c166ca4bc60606146c611120606061706601e28170cf3405f3dcb3fb746db04731d519191e2e2a2a4c1b72a4c7e068d84d86174e3da686862485767f0e802680d63e060b36523e30303030a36308890303030b83301018287c6247b967f6e8db67e5e815e4c3446e346a3438738091071c490c629c204cc030febcf84cfd0d0d0d0f8fa016ac0a4c0a0d016c490aecfedcfa5d004d01ac166c13fc40fcbd02bc130c17ad054c54fc6edca8173cfaacf72c38209c0eccfa3d1b6c1bbc0d1c2a6c1650bd20b47cbbc0b269813dc49f4f9ef784829ec78ea0f5a0d7a065931f499f15989ee5a36d8701cdb590f9778106b98275857fa0778593a0f7a3759a86158ddd8d3991739f659edd9ee59f47a18fca1f159320d79ec789a183b9831b97260d294977818761858385758282759f75c8cc849986cfa0ef9f0fa0f7a37584869f47a36dca0421911f159f49932065a0d7a0f582799ec79ed98169856f83b986f38a94aaeb10f9778147b86878ed80f8616767d9e09a67f46247b968db61c7d2e07360e46447c567d264c8196835e83d609e66a30846e3043c3cc3c656c78cd03380f1c6f08af164f179340df2a12a7e61e9304d30427e0290377a0029340ff405b402742bb3dcb3e8f3fb746db0e039b94072334bf3d8f02d30adf06370de71b6b050d04f341eb41af40cb263e933e2b22215481d621f2ef030a6b07c317ef413b400b0ec309330d9f3e1f46eb05070b041b42b342a33e8f46db0e3e97039b9408433d8f02d30adf624465271c1f196291b2dc058a6b0377029302e346db0e039b3d8f42a342b3041b661f271c1b4196292ef04c83de647c6e7be67d56815e7d960a7b968db61d287c568196835e2a965043e5de0514a67fb683de09a615a6d22f2e6406d67d3e7c6e7be67bde0a85767b967d1e8db61c7d2e0737287c567d264c8196835e83d6229634c43e5de059fc186f59f9995223b82578117c05601a1916186bd8284813982e7ee025184039f97a1b189215d9ee59f47a36d871f4b81cdca1f159f49932065a0d7a0f5827986aa58d310f9778184d304eb3eeb40a33dcb46db0e039b9424246191181c1a18661a72ef060))
            (.node
              (.leaf 0x32de31ca31172f5c2d552c2a287327a426e525f924b623ef2210216e1ed01d331a2d184215b5149713cc117f0e5a0d0b0bba0ade0a4f09b50838043b023200b8 0x334d0d0d046c420c099d0aecf72cf6ed02bc1c9d03fc12ec3eacc64b0c6c8ca0be00f225fa15b8677a0e1a15d9f47bab28953248cb15164024402b43cb42b70fab191340e343631a2f0c8321095d0e8b05475304730c41433faf3f773e13194d42bb3dcb3e8f46dbb12a54b1a6238e0308706486680567cde834604c6119e13ee821681d60a1f561dce1b9e1396391e83de5c168e0986127f6f5a927c267e067eee7f5e82861808e62a54469634c471c06902cd54490aecfa3d1b6cfebc201fe83ead07bc130cf84c11ccb9050c6478b15906988e381020bb891d81198e57955f9a7f9567a02b85fd99a587e99f5b8b2b8a43a0d1a0058a418d43813188ab8457a085a075a01b82906397bf89758679a08d83df8527837f827187d58c89a071a1b18d178fb38c67864185559f0d9021ab849ee59f47a36d9f099f819fbba3a98620a18c8c91958e20d31417c02643cb4d42bb3e8f46db3e133faf0c0473191e1f2242644639e04486c670864e7b967d1e8db68ea6188286432a565050730069347dae8f160d2609867e5e0a7de685661a7b97326a3034a9634c471c071118d038c234d0d8cfb5c320c2a3cf94c18150aecf72cfa3d1b6cfa0cfbcc6068c8ac710a0a0be01221b1cd2193a217a011891ee59f47a36d9938e0e2141417c01e438f0d17041b1641ef06ff08a309f71d9f3deb42633ed718cf447b41473e1b06090506930b4704c33f2f1142bb3dcb3fb78d29181a234b1a6238e03cfb5c999d0c9cf72cfcbc130c1a4c607d0a0f3c0a2a0e1712fb23cf10171c93280326c3439b18c33ebf1904830d7b098b02e73f1f3ed709f7115724410b3e4705123dcb3e8f3fb746db4307103f2f0973080705cf04c30b47477f0693181a23341d1b41a6282f8054c618269a1f186bd9f8f9f6b82f9a045a3c1891ee59fdba36d9f9784b9840382e7826185a3a3bf83498c0d119a0ea8d0d31cc0265b5e30fe3fbe42f61976250e17062d5e7e6615ce879684ce88c6493611a60756806e7f661425d6357e7dae8236149e0dfe09c61f5681c67f7e86c6345e3db61906151e828e7ca67c360c0a85767b967d1e7f6e8db6fa32303446565034c471c089068c1a0d022cf73c134c14455d0cfc9100dc443b9d0d8c189c35ec262c3bacfc7c790cdd0c9d10bd008c48f72cfa3d1b6de45460688dc70a06988e3812371e5806264e4e7687360a463628d6451e1fe682370c536e4d6e7f3e7d7e7f6e3c7e3e13160c4e7f7e81c686c6864e8db67b97f87c8e81d6821648199e1a885e804622247d1eea303446e383e234c471c0993219f43a13fa1bd840da0fba19b9f8fa8a0e210f1314310f120f88e14141430d253604a41a306833dcf46df138b424424266626442666666643c2a8070dc78d859005a1a184cd91958a358727a08d88418993939d87c3a0a59d8d9459a1f1a00789215d9fdb8f1f8f84c583139fdfa071a1b1a193a36d9ee59f479288d11b8e30d0d31417c02a559c4abc140c358c1ecc27a100ac1473fc59ec4a9ca22c67ec2f7c93fcfbcc344457e8092c16acf8147c2d1c130c201c25cc40f93c74b0c011cd0031050cfebcfddcf84cc586800a4c0b8c0ebd03fd016d009c710aecf72cfedd1b6d94a9520c6988e380d38788c99efb89578e61a1c5a15b891f479f099fbba0a186023986a15da28f1c8d23121311114159578304e7c71bca82aefa0257d0aecfa3cfedd1b6d009d016d03fd00b040130cfbe90c6546c6470f864b8af8142fec351b6c201c2d1c870908c49189448860990907109999607f023215b87359ee99fbba0a1860ca78c8f9cd0167e8638e608b6800e7d1e7eee3ce5223745300611f33642b71517095f42eb43431aa73f333df71242bb3dcb46db10097304c321c623166251221a661b191866581fc07cb958d03a06d8597a1a394518a2d82930987458887578e318735811988f7875f81c99f3b868975906384cd829fa00f9f33a08d8f6d8527837f85558889838d8271a1ab829d840b87d587739c06e78c89a071da21b19ee59f479fdba36d8e2013a02da07f81d781718149a29fbba0a18620023998160aa4952958e98d311c701e681c3edc2cbc4a0c402c597c241c150aecf72cfa3cfedd1b6c71009c0b8d050c310011cc11ecc0b1007c608c78646189c47099061886098864c70618891706382c20bf0fb7118b0fd31d2b42bb3dcb3fb746db1c4027405b02e3400473302c18231e191e271d2381a1a3871965c18e0808af0f2342b71242bb3d1c1b11c4e2422224222222dc060)
              (.leaf 0x3671349a329630042f492d412bbd2875256f24f0227e21af1f6d1e7a1cdb1b48191116b5159f143f12d712430ee70c5d0be60aab07c505d004a603cb02ad00ba 0x1046c220c3fccb62d0f3c893cf74d118ce40a6c153c0e5c230cfecc490aecf72cfa3cfedd1b6d214cfa7c103c0dac0f2c4751d06109906d48e381324fd0c225c3abc18ec0bdc205c256c678c0a6d00dcfb5e2812ed70f2800a4cf72cfa3d214cf7bcfa7c100bccfb2d025c0f2c1c9c1b9c1544607cac74ca08e380f2bb411b4073195bce0fab1027428b0512f708973f330a6b029b054f08c303ab40373ed71a2f1f671edb0a8f4147060942bb3dcb3e8f46db48533def3df33e373e9f04040f02f3036b4d181f2b281a6238e03c8686820e3681fe85767bde3c830363a6504d0d8743300b16461dcf780876055e13be83de09a6199e867e806e0a220c4e13163c3a3262247b967d1e8db690a67bde7be67c6e7d3e08081e05e606d68a303ee385034c471c0813be164681661dcf780876055e7f7e0a2485767d1e8db690a613160c4e322a5a06d67d3e7c6e82303ee38c3434c471c0890be3f5e40c64a9e453e86e683a62136293e7c660a3b26275e05b6046e823688c622bf0c32364b2629c6231e7f3e7d7e7ba67f8605367f6683de1a85767b967d1e7f6e8db67bde7be6087e3e13160c4e122a225206d67d3e7c6e081e7a90a6303ee830c3434c471c091521a039d6840d851d91958499a1b9a1bb8b2f9005a097a1a19ee59fdba36da4299ef78201b59f8f84c5814d9f5f9fcf861b935b84ef88c788af84af816d872791478a358ec9a2319ee9a0f79f1b9ef9a15d918db8a3a0b20d2318db12f895702e411ba40ff33dcb2832831d28282f803cfc9c426c597c393cf99d0f5d046cd2cc49bc0c9c457e18fe7cfafcb62d166c1c2c106c58490aecf72cfa3d1b6d214cf7bc103c78fc7c262c189c2414740dacfa7cf8dcc4607c95060a06988e3812273a059a1359220c9a03b89215d9f47a36d8d1fa2121211c701c46e05ee856e5f46182e7ba68167dc82361a1e059e1fe60f2e074605fe882e83e685460a2485767b967d1e8db690a67bde7be67c6e7d3e081e05e606d6522ac4836e385034c471c089118c234d038c150b4d0aecf72cf7cc100bcc944498906dc70a06988e3812211d86778e39a003a135a0599ee9a2318289215d9ee59f47a36d9ef99f1b9f4f82017981b5a01b814db8b3a3a0c0e20d311c70266c1c73272b052bc702f707eb0eaf02db023709c7123dcb3e8f48533def3e9f02f30a40370397029b11d474181c42a192fd0488686112e7e661496323613be875e85768db67c6e7f6611860a9e12be05b617762da605ee046e1d5e806e05e67d1e072e7d3e15fa7bde05367b960fd623a83630830854325fa099f7643fe7aee1fe60f2e4aa60a1f2e7e8688c6121a05360a9e1fde12b61186806e1485a71544b878d54005c680b6804e85767b967d1e7f6e8db67be67c6e0805e62a303ee383a634c471c089731a1a7a0eba15d9fdb9ef79f1b81799ee99ff7a3a08c22222140c0c0c2ba141570364a1a185dd816d84afa15da36d9ef79ef99f4f8202078179a07f81718149d007f782a798da178c8eb0d97e820751f8d8525e703bf82c59ee59f47f69ef79f4f8207817981499e2e05201b84ad814d840b8f215a8c19411c701e535844b8c479219b3333332bb30e0dd8e482e7e98e579b0a418457a15ba23182955f92059bc3912586cfa07fa02b9f07a1a1906384cd97bf86698679a00fa08d87d58c8989878c67855581119021b1a1aba3a9a48e4f82398803861f098684839381e58c3ba0579fa59f659edd9aa15d9ee59f47a36df2952a59411c701657665bb61fa645ae802e38ce271e868e1f26046623de7cee2485767d1e7e962eae3776200e506e403db63ece474e32261f560f7e86ae07967d9618815e0eaec632a38563e23ea985030830830487c3101110d5c320d0c9cf85c71944c7cf600b22318469a0719f6ba1b1898785479f298302a15d9ee59f47a36da05781e5948c0d29a41411c701c59a60f1686f6463683ee823687370c127e536e85f67f3e7d7e0a29060c367c8ff832120af681c67f7e86c6062e0c4e0abe7e3e3c866e885e8046247b967d1e7f6e8db7aa7b767d96812e815e2eae07960e4e4a1a3034a687850471c079bd73eb738eb364047050341e740ef427f408742bb3fb73ecb3f4b409703cb072743373f1f055f03173e474037433f08af061b0e9f11f3a341d76c2c1fe044fc9c266c334c393cf99d046c420c099d0aecf72cf6ed02bc1c9c262ca0c64bc6c8ca0be01023cd8641a19382e2d01ee5e49f65a05781e58c8c0d2a419411c701c7dae261e0c0a1a102e233e81c686c67b967d1e8db6815e2b41838a3034a67a650471c079055cdc2cfafd0fcc21bc3a7c22bcf91c150cdd1e6d0aecf72cfedd1b6f04f6ecfb2d025d02bc5d5c0f2d009c0ebc0a4e80370c98695c786cc6c58b0ba8143f5f093dcb3fb746db271462316182261a1c2c62a2c8068))))
        (.node
          (.node
            (.node
              (.leaf 0x2fb02e352d322bb82a6f27dc271f244d21b020931e9f1de11c6a1b571a76189717d915c81539136a1144101c0f720db20d360b1d08b106ee063304f80344007b 0x82067e8616461dcf780876055eca0a0ca612247d1e8db683967fe6aa0c1dd60c4e06d6b9bc324a303e56c34507300711f9d1fbe50f72d045d450cdc7835ec5aecf8dd73785484607caca06d4a4bbc103fdb09df990b230ee7bc94043b02af051242bb3e8f46db41cb43270eeb0627104b3e37036b5c71c42b61a1a6338d040b3b9feda0f7ca82a15d9f47a36da0e5a08ba19386bd877588259f1b81b5ae38e20d8c30d0d319c682440cf0ce30c9f43333e7705218b0ff30cc707970683428b0f77f20c6f039b0cab41831242bb3e8f46db41cb125710330643271e3f1f0d7b0eeb18b30c0b104b3e37036b1d8f5cde71c41b1861a1a191e2ef050a8d9fa1a15ba15d9f479ff9a08b8e0dbb0e1ebbaf94c0225be619c66c35be87e64a4e115e7c8e88c7cbaa0eae062e0ca607960e4e7e960b13282e5e41d681c7687d567b962485767d1e7f6e8db67fe6822e24ae20660c864e3c7e3e1af62d76316618160c4e20961a7a3034a5650507300711970f471083439b05282f228f3aa7411b862fa329b742fb0a6b08af14833e4740eb410b48bb3fb73ebb10330643371e3f1f0d7b0eeb0c0b390627bc0ee785943eab3dcb16bb46db432709181a52b281a639803cd6d8d6fa17f891f47892ba1939f8f86bd8c59882590758b97b940e2d0f8e38d69d360265b5815fa481e5a145828b3b814d846181cba01b9fd99f6b848681b581798207821f4f9f1b889ee5a15d9f479fdba36da0e5a08b9f5d98b10f9594141cc01a7ffe1776224e43167fe6822e7f66806e1eaeab076a71a0490add47b9066d046c449c3fcc0b3d1ebc229c3cfd105cf72d0aed072d045c40ccf7cc103c278c4ad0ac710a0ce340f329cca15b87aba01ba169d035511ee5a15da0e5a08b9ef9820179b10da241599c681a6c8cfb5cfaac320c2a3c0afcf94c14f72d1b6c8588694aca0a0e600e23eb84877d810ba0f7828684eb8bfdc702a19eabf86a1fd99f55a3fb8391ca072011889ee5891f47a36da0e5a08b9f5d892b8eb10d2b8e14141cc01e7f460d16059e81167f6632c30ca6a23058b43c3c3c3d80c9f530ffb40d70c630523429b41ef056b08a7104f43e33dcb123e8f3fb746db3ff33ebb10330e0cab039b3fb341c305cb05f094411715184657711a641a241c52ef05881462126805684e67f663434683a58730069c3c8bec3bec32ad0d0c150c8bfd215c243c5ddd0d5d1e6c12ec194c0f2c1c9cfd2c168103fcf72d0aed072d045c40cc3588695c7074ca0e6010218b44e3055b17b7077705190b04bf5a07a78e426341c33eab47f70cab94431f0e48873dcb3e8f46db41173ee31033091c405b40ff03af02e30293621a571c1d31a6398044d7317273e6f43e33dcb123e8f3fb746db0293a05a43321a231641e4331a21a781e1e1de078fb5eb8130cfcbc14f72c100bce04607d2ca08e380c24234cfd0c14277d040c2c8c15ec3b9ef010ec0abcfefc34189c262c1844b40f2d025cc448fa3d1b6d214cfa7c0dadf4607caca0a08e380e234520cfefc15ec47c7079c75ce380e2f0e1d4e825e810e8686117e0a06234612be816e7cee866685767f6e7bde05e67d96812e07960e4e7e3e0abe1316062e831613be1fce4b9e623687a52e32346d43fc0a103687ae80e6231e13be7f3e7d7e16d605360a9e806e7f668fce7b967f6e8db67bde7be67c6e08081e05e606d67d96812e2eae07960c3c7e3e0abe13160c4e164e13fee23683630383ea505f00990ebf380eac0a6c153c230d00dcfecd046d07bc68bc088d051c2414f72d1b6d214cf7ccf8dcfa7c103db4fb2c0f2c8475887caca0a08e380e223184699f6ba0f9a071a15d9ee5820179b123a0e1ef814411b0ff3ee41ef3ed74037053dcb48533df33e3704040f02f3653ecb1915621f74182828238e040cef022b3f43077f45029b03973ed7ce02ff1c73058b053dcb3e8f48533def3e9f0402f3613ecb409703cb1511621f741861a28238e044ef3859181158cbf845f8ea784db817b811ba15b82a0cda08d8687816787f98581879f81d1a0f79f6b8489215d9ee59f47a36da4299ef79ef99f1b9f4f820207817981b59f6581e58393837388ae86b10fba0c210d1411c7024434324433ed32d3a3a3913a3a1fc040)
              (.leaf 0x375335c13455334c329e30a72f742d842d0a2c4f29e32709249a21231fad1cde1adb1885176b1504140912ad122e116c107d0d7a097d08d7074c050003e602ab 0x7e2e2d265c0e28a61fe60f2e7b96247d1e8db67ef67b1e05a606c60c6e063e06d6194e10e65a8638e3c6383088585885380c167e08462c7ba683de09a67b962485768db67ef67b1e817e06c60c6e90a64c83866c48c34a6484848484345d00e92572a0940ff4073053e8f46db3d8f02d30363063746b0a81d6d181a52b48398030a828bc367cfa3d1b6c0b4c0d8d1ac06d5307207bc0b21a1a49d87f782698284ff899b9506258171a07f9ee5a15d9f47a36d9ec7816981b183b9a193a19b8f2304c5d8730165b2877583138a8c0d2958e9591c701e4343058318130542bb0773098be613372a40ff463e8f46db02d30363b071b52b31a41f238e040b8b0f2342b70b3f4907051242bb3f7b40bf0637038b485311570916cf408b09ff2a40ff463e8f46db02d3036302e3405b0eebb071b52b31a41f2182fe048fd0c170c50bc19531c6ca8754b700e21738f29820d8b09215d9f47a429926923132122794f8205b58b3b815f814d9fd9917d8ae99f6ba1a186d78599a039c684f18d119f5da08ba0e582e4813d8653817982079ef7969ee5a15d9fdba36d9ec7816981b183b9831b81c5856fa8b10f95a41cc0164d662c3e4bde80e612be2dee1016064e166687f681167b9e05fe882e7dae1856115e2ba60b4e806e7c8e81d682160a4290a67b962485767d1e7ef67b1e817e05a606c60c6e7c6e063e05e606d6194f8a5207169ac43e5690471c0610fec225cfccc29ac73bc1b9c0bdc1fac257c140eac0a6c153c240d07bc2a3c08ec236d051c24f72cfa3d1b6cf63c0d8cf7bcf8dcfa7c103c0bcc09ec21cf040e2d25214c7495887cad8e88e380d20239e218941889b8b499485a0b585599f0f9f13a0398b0d905593818c7b8b8992cf9769a15b9ee5a15d9fdba36d9ed9816981b1831b856f9ef79f4f820781798653813d8439a4299f0d846d854789779fd9848181d5a0f7811da0a38c9f1b9ec7de81c5a2b10da0c149d10c17f0225ee50460f2e0a05361206147dae1a7b967d1e06c67bde7d3e05e604f610e77207168290a62a3ac43ee38c74471c0710fec225cfccc292c646c2dac9cadb0af1c0bdc1fac257c271d118c14490aecfa3cfedd1b6cfdec1dcc18dc2b7cf7bcfa7c103c09ec21cd214cfecc28240c153c0a6cfb5c2446d40e2c0d8cf4f72c0bcc65887dc7090e88e380f23dd9395a12f85b58c7b92cf9ee99fdba36d9fbd9ec7816983b9831b856f8207813dd881c59fd98502a7814d9f6b81b19c9ee581798a9310fb8e12316179748245c0e40ee47de7d9ed81d8e138e856e0a1a1e1fe6059e15f60fce05fe882e85462485767d1e7ef67b1e05a60ee60c6e07167bde7d3e063e05e606d6194e04f690a62c3a8e83cca3e471c089f9981d3dc84899ee5a15d9f4783b9831ba429a151857d9b8f18da0c12398f16897402c40470f972ed3fd42b705225f06e7079702f70fef029b054f0903095b40370a3ed70c4ba0a2405b40273dcb42bb3e8f3fb703630adf3def3e9f02f3027b0873a5038b2d4853621b4482b238e034800e808ffa7cee85767f6e05e6804e80b61412b668e852836238c43265f40a1b47dae83de884e151e057e828e80460a12925e822e1a7b96247d1e7b1e05a606c607164ac434a5690730061200d1bac0e2d87144a87147ca4bbc112bf3ed7479b4aa03dcb0363038b4117621a52b1d42a38d03c8046151f407dae13ee806e0a90a67b96247d1e06c632c434a5690471c0690a0c0bdd0d3cf8fc497c1fac3abd0cad118c0eac240cfecd1f9c4c3c900c1c9cf6ecfb2c1448ac8acd036cff7c25109c68bc320c2a3c1fdd051cf86d008c44f72c490aecfa3cfedd40f63c0b4c0d8c1dcc0e2c2b7c55214d88694ad8e88e380e33d63b261b3e7c1e22fe1d864b762abe588605ee8506869e1e267dde7c667c7e24760fd633661d5e865688c60756542e12068126147f661285767f6e8db67b1e817e06c60ee60c6e071615be7c36828e11b6345e25de81b645666bae245622de7fbe0a884e19067b960fee80461a2490a67d1ea005a622c434a56c58c471c079514938bc99f47a36d816981b1a8d9c8c78c94781a43e7041b0d17104304231641efda1d9f42633ed73dcb42bb3d8f40bf03630adf093e1b41470a8f4221f1831e61e6238e048eaf2e9344631e97122b40db3fdf1a5313771793154b2a111307f73dff08170a3fb33ed74aa00ea303af40ff3dcb42bb3e8f46db503f7b02d3036307730637038b621a52b6743f2f803c94d235d234d220eb818fb5c15236c1a4c130d02bcfcbc2440cd84f72c607d2ca0e600b23c3a3c1a44184fb82f981798d91a08b8819ae9f97a05784b982e7a3bf83498298c0fa5941cc01861b43430fb7130b25cf22e3418b0b230ee7bc043b02af172f41efa508af02534037055c09e3036b3e371d06270c0b0eeb0d7b43374327293dcb1242bb3e8f3fb746db41cb41173ee33ebb103359181f2b2828398034))
            (.node
              (.leaf 0x3d1b3b42380d370932d3300a2e7b2c5b28a927ac26f624d722ca20791f131c661b1c19d9195e17a5163d147d13ed10640eb20c8a0b7c0a42078005fd05660339 0x462c08cc3afcfffc7fbc401d025c150aecfedd1b6c0b4c18dc1fec61ac0dac24103cfa3d016cf10d5e49050c30fddd94313c5508a4ac74ac8e380e33d60b061cf641fe87f63746a224760466072643b633664c6612be0a76153e1b9e1a127b968db67c2608e6a07b1e817e05a60c6e0ff61a9630d67bde7d3e063e06d6194e04f650f80a081e86af248286187eee227d1e80b6075e58c21d468452563a3ac471c07965e04c647462ba60d0e0b4ff818a01a9630d6063e10e650f834e5e34e3471c06919f8dd18cb9a00f87538fa3864fa1c38d0382c18b2f873da09788c5a1fda4891d8119875f81c990ed8cd9931984afa1999f3b829ee589215d9fdba36d9f099f819fd78239a429a81ec79ed9a05f816983b9831b856f83fd86a58c359ef79f4f820781b58653813d943e4f202d9e21abc920a1861fbb81d7962c862784a1148d8c338eb11c702267ac5dcc4cdc5bdc2ccc1c3d0fec79bd056c810cf9ec4abc730cfb4d071cfd0d0add0aecfa3cfedc30f84cfddcfebd050c11ccfdecf6cd02fc18dc1fec61ae48f7bc0c7c0bcc0daca1016cf0b03a8d14690e5d0646060bf8122231846988039fe1a187846181cba01b828abe1401b59f4fa49ba15d9f47a36d861f099fbb9fd78239a8b1495941411c701a59189858193a1a1830d8283938429868773821d8157a0f789215d9f47a36d9f099fd7a0a182399ef79ef99f4f81b5943e168207a49ba429a69ee588a11495941411c701c716e48ae231639ee2f964aee16460a0e7e1afe09c682360b0619a64cc63c5686862476046612be1f26856e2485767d1e7f6e8db6187eee7bde7d3e06d650f852081e7b976881c6055e08761b9e1dce20260dce10a6393e506e0e4e37763fde0eae83de7be682867c2608e692843a856cc836a505f009132f08bf12cf26bf123e8f3faf3df3040f191a41c55d732f1c1e1c1e1c1bc06cf91cfe0d0c3c490aecfa3d1b6cb4988890909098e201131d8cf1837385fd828e5184ada01b8c848149817181d79e45207fa02d9ee59f47a36d9f099fd7a0a1a4299ef79ef99f4f8207817981b5943e249b9eb14958e99411c701c4a0cf9ac1ecc257c5bdc175c11ad0d0d046c225c2aac508fa90aecfa3cfedcfddcfebc11cc65214cf72d03fcb0c100dc230c3fbd06ccc6061064c71094b530a60192a5e09b61d5e8236856e19a60c3686860eae097637760e4e0a153e81c685768db6187e067eee82867bde7be67d3e08502a081e926e90a66a7b9681fe075e05c605265e38e3a650471c071f239fc9a15b8289215d9f47861fbba0a18239a4299f4f81b5a49b817196207186e798978e1618d310cd0fe022516d0dcc2fec14597c160c39ed0d0c7448ec0e7c08cc0e4c3abc257c08dd00acf9dcf72d0aed1b6cf84c11cd214cf7bcf7ccfa7c103c0daca1f1016d03fcf124dc0ebc0b8cc0b43a8c0a4cbc70b0c6988646247f0132653307f05d72e3f2bcb1443ea3df74027047b2c300dcf0a9f053b3a2c366653f1846262242221fa068c3686861209760e4e200e0dce1a85767bde500a081e926e90a64a7b9681fe845236303a650471c089046c33cd066c4a0a0a0a0a1f47ec1028b68686258e2204661d5e05b6046e856e7b968576187eee7f5e828690a67bde7d3e05e65081fe05268463483630ce654585cc33c3300d17f6115e867e7c8e0a8db67c267bde7be67d3e081ef8926e3280b681fe075e05c60526845236303a634c471c0917f628b615561286860a073e12be05b61a85768db67c267bde7be67d3e081e50f8926e2a80b681fe075e05c6052684523630ce634c471c0917f618d67e66cccccccccc362cc383e55a0b19731a073d0f30bb118b1c2720bf205b204f05d70c9f0ea7296bea3df74373165f05830e7b412f43433dcb1242bb3fb746db3f033f773faf047348533def040f036b287c9e4027405b40ff3c03af02e32c303e774333402b02dbe8095f03930ebf0233123b4231a474186732a194f2ae058fe4c2aacf86cfd0c144abd0adc490aecfa3c30f84cfddcfebd050c11cd214cfa7c0daca228f124dc0b8cb0c0250ace5cc698860bf8102c4c5cacfe4c79bc681c5dcc303c481d0e0cd83e5cf9ecf72c490aecfa3cfedd1b6d214cf7bcf7ccfa7c0bcc0dad009d016c0b8c525c61d04706098cd91898874cb4cab81c2ab0ae463ed70512570904c305cf3f2f15036302d3913dcb3e8f46db181f6b398024fd0c351e1c27dd287e0c6c8cfa3cfdec0d8c1dcc0e2c40173d072cffcd045c6c7cb0a07cce340e262b172b17f716cf0ff31bc704d313cf4027115f8240732aa8e65eb0098bae4643370548533dcb123e8f3fb746db3f7b3d8f40bf02d3063743073f2f40af09731a03080705cf04c30b47477f03638948db0d181f6b238e028fa88d67e860a13ee944abe3f0611ee7dae7b967d1e7ef67b1e06c60ee607170a207e5e815e0b9e098612c43ed6471c0510d0c1f4c257d0aecfbcce8bd3c74e8e87f00f2cee83de14d645f6868613c6822e0a1efe164e09de166680e6b8194e7c6e23500c4e1dd60597cc13168c3c866e864e5a85768db67b1e05a606c60ee60c6efa303e569073005949f424b43fb278f1b9b165f212b43d744a34037191b25933f9f3dd3090a6b0548533dcb123fb746db40bf03630adf06432743371e098bb05ee602cb0eeb06273e37036b0ca70b3304ef09330a2f0b270f7f40735c0da806373d8f02d3467929181f2b48238e030)
              (.leaf 0x353131d531272fb02d952ba12ab2282b270b263c24df23e12296217e1fb11e3f1ce01a3017631422126e116a101a0f020d370ca50c2b0b2408e9083e069f02dd 0x10be3bce15367c4e5424168406210686861f367dde829682a687c640c6c011260edfb013167e3e7dae4a9e0be62e66558e81f68f068efe0bce0d2609860b9e0bd608ae815e7e5e0a7b962485767d1e7f6e8db7f07f0e7eb680274c80d607660b3609fe0dde7a32303e7f6039f55841381a3ca07029ee5a36d81d99c8c0f959ec01243e303cb0ae7053eab0d06273f1f1e43274023442f3dcb123e8f3fb746db406b03b3059b04ff3511181f2b682f802c8976856e0e7612be868621068296921e857680260b3609fe3c7e3e1316900c4f6881c61dce0a7d567b96864e8db61280467d1e885e1a076680d662243083656d05f00610be284e1f3615ce4a9e5ba61f0ec086de8f0608363dae7d967b967f6e8db67f0e7eb680d607660b3609fe123c7e3e91b00c4e47565a4a23e4345e905f007908bec00b4d1b6c1bbd10bd21008c0ecc48fa3c1501aca4bcaca4fcbe00b211b8a9f8ddb81f99ff991cb854d8141a42984218b81a0a5a1a182d5867d82f38a3da243834982f58802f650014981d7a07f9ee589215d9f479fdba36d9fc3a009a03581d982cd827f83779297a41dd80e742a9521aba27d9620a19fbb86029f47a36da03581d9827f8377a07ff61097958e9dd812492f106b3eab05114117093dcb46db03b3ec1d181f2b1d3bb02ca8b858d811fa27d813f8c8581a39ee589236d9fc3a03581d98377a07f81d78149d0208b96158e99491c681a7dae89f64cce864e7c2e0a2290a67b9680d60767401fc62a303e563a5a71c0690d0c243c12ec1c9d090c24faacf72d0aed1b6d004c0ecc166d03ffb0441435214c607cca074b4e380e2c11e6ca80e2c0d8c0b4cf72cfa3d1b6d01ac0ecc1bbd03fe83b034607c4a8750ebc0d258e84c6172e170e7f9e7ece89f627962d768f067d567b968db67f0e7eb680d607660b3609fe81fe052741d8120a90a6303e6503a6343071c089fafff013f81b195020d838585959ee59f479fdba36da03581d982cd827f8377a07f8149d076028c0f91f2597c0184d3d6902af7c05380fab09cb41ef09485304c32efa080703f340af11047341433faf3e13a93e8f2f6b39801cec7449b0263400b0fbb41a3320f1a03186b07fb0adf40bf3db349373dcb42bb3fb746db0c3f033f77430740af097303f3024b0b4740e31c8f1cff09cb0fab0dcf0ee741ef052e04c30d41433e130473a52a56b398020d03a0e387db84af8599a1a194b58d539f9985fd81799ef782a453a451a0028f8149981602d59f01d7a02da0139ee5a15d9fdba36d861f099fbb9fd78239a18388205784b981f981258403975082e7826185a38497a4159cc012559c63dc6c1c472ca86c4e7ca8681c11ac14fc73fd007c3edc3eec680d28313c1fec18dc0b4cfded24dcf72c48fa3cfedd1b6c11cd0c1cf93d02bc25cc092c201fe8b8173c2d1c1a4d214c0fce79009d016c0ebc16acb0c03a8d228cf8147c401674a9520ace600a241c666c0e4d00acf9dd02dd0adc373d038c142435229f4067cc3accfaecfb8cffcc850aec30f84cfddcfebd050c11ce64bcad20e60092dac0afc230c0e5d07bcfedd1b6d072cfaecf7cc103d046898910886068ce34132dac189ce0fc7c185524bcfedd1b6c30f84cfddcfebd050d072cfaed229f4066450aec14a94ad20e600a3a0a864e0451d4c1500b103fcfa3d1b6c31050c495d229f4056350aecbcac74ace600b2231848329880385fd829e4504f19f4fa15d9f47a36d9f099fbba0a182399f5d87598cf988198e202da07f81d781718149a00d22409519c68187e86333615567eee7fe7a0f23685a98530061b03299fa596161628c1d96161450244e3411b3eab47f70ab792435747533dcb46db0c3f7741437d0561c5328483980308686d20b060a13fe22ae266e541897cc0ee605a6926e5805c6075eb881fe80b683de0c4e15ae1d361dd613162d761af670864e1285767d1e8db67c26828608e6f25e5690471c0510adeb50aecfa3c30fddd050c358dc878e5cf4bf80c22318469a07185b58e5182848abe14013d8207a1abc9056f90a15d9f479fdba36d861f099fbb9fd7a0a1b8a429b1495a411c70167a26375e2e56240e7f1628865b962cf62fee202641fe803e37461f2624762786046643b61d8e33664c66856e1b9e055e81c683de7b962485767d1e7f6e8db6187c267eee7f5e828608e6a07ef67b1e817e05a60ee60c6e0ff61a9630d7247bde7d3e063e05e606d6194e04f650f8da843a872ca3e505f008128315333f431337095f43fb089720b7410720ff0a4b02f70fef0903095b0817053c3dcb123f033faf047348533f7b3db340bf063707fb0d4b3def3e9f02f3027b0873287c0d040f43579241430c3f7719693e8f6292b1d2b238e034)))
          (.node
            (.node
              (.leaf 0x38a3376835b134cd334e30ec2eda2e582dce2cdd2b32292a27f9263e259324bf238c20f01e211d0d1b51198a16cd142d116f0e5a0c370ad607dc056001ef016c 0x41ef029f22b33fdf48534a233502d33d8f503e8f3e2b41af040304ff11570a27055552b293af020817e0a44ae7c765906542b6e8b9624ae120a4f40075e81fe80460d861906dc3eee864e823e1c42247d1e8db68196440806a2a56c7940393864e4e2b1e7b96248db69a58ae3058385830383038783830383580f9099c7e9c4a9cf6ec150aecfedcfa4cf8ac152cf85d04adb83cbc10cd241d1d008d0c9c48fa3c38320c654ad8f0e38092a6f0d7343431e2f2edb3fdf0b3b0c77053dcb42bb2606c34027e043030e270d092dc32a46db1f77040340cb40ff11074740234327120e0c8304330f2f6e45412b3e17153e8f232b63c38e028cf8cdd3c5c7cfe2c3d0cd5cc11ad007c292c0e3cf72cfa3c9906bc100c152c390c9c7ddc320c1b0d009f80341d1c10cc3cbdb90504acf85d2b0d0b5dc78a9e07f0123fdf2e0b41030e191f383d2b1981b8040ff7c270c94bcfa3ce54ada0e1352c6e00e254e83ae84ce2eafd085767f6e7d267c560a966a23883086323889657e09112cd2103fc14bd1cff7d288c322c209c2f9c1bbc70fc7c0c166d01ad004c240b4d40faacf72c48fa3d1b6d032c100cc54ca18f28083afcfd0c462c109d016db027cec0a7fd0d0ca8490aecfa3cfedd1b6d032c8906bcfdec0b4c1dcc18dc21ac6dac379d288c100cb48cd0a86d3cf10f87898b0660183281fe80e76094ff5022960c4e0a127b1e05a60c6e7d567b9608068196528db6a650c74730051068cfb2c2a3c1fdcf86c35013d03fc2448fa3c88fa4d06bcfdecf6cc21ac2b7c379d214c14faacf72c100d032c951b6c714ca18e8e600c22e5a35582d79120d78201909ec7a05fa60f99c681048149828ca4299f559ee58201a0658ea36d8e299431d11717401e4a233fdf07f722b3404f41ef123e8f3e2b41af040319503f7b3d8f02d31c512a1c51f282f8040eaf3f431d4b155f1e9740db3f3704d33fdf11bb2cc71793164f0503770ecf0427a09e3e8f41eb22263e933e2b41af054b503f7b3d8f02d3077306373eab3dcb040340cb1546db1148531c531c4672b22e2e8044f160b061d7e0a56d64b3681be3cd6254e58867b767dd6120fee266e5485767d1e7f6e8db683d68196444c7c5608060a967ef67b1e817e05a60ee60c6e10d615be36d6804e80b605c741c0084e2206eea243834e83e4c505d00919de7e8684ce85767d1e7f6e447d267c560a961a7ef615be2cc388ea8303089057409967e0b0620367da6868634e60e4e09a67b962485768db683d681964c7d267c56835e0a961290a650c663830503084c8c48447a56d83300f934c0ddc0a4d008c1fdca81c2d0acd0a8cfb2c48fa3d07ac98fa4cf8ad06bc152cf63c0b4cfaacf72c100d032c151b6c71484a120a060ba01038ce50be2b1e63863b361abe4716444e1a86860a27b6475606a639ff68221d5e856e4a90a7f407e60bce28f60b9e0bd608ae20520d6682867eee7e06185a0dde09fe0b36076680d680267f0ed27b962485768db65e7f602920e3a562486231625c624f60a1f3e7e667f6e8db6387e08e6914e7c9e200986168e0497f4816e7cee80561ab60466856e420b9e0bd60d660b3680261882867eee09feca85776813964a1b9e701a525e39c55a0415a58fcd8ac78ea3911387878b819ee5891fdba36d9fc3a03581d98e1f83779f818802618a3d82f3fd242981f986ad8119a15b8e82e782f5835982cda0098620a19fbb827fb0a15dda04e581a9909c0492978d78df0c701677fc297c7e6c49ed07dc751c3c3cff9d0d0cfedd1b6cfe1c0ecc70fc1bbce4fc0cfebc11ccf93c4102bc115c130c2d1c179c0fcfe8f9dd00ac356c08cd0adc64173c17ac1acc166d004c31050cfddc13fd750aeed0272c74373ce01484bded68ab80933f81d39513338fbba09586829ee59f47a36d9fc383779fd7a3a981d984038125a42981f986ada15b8a82e782f58c835982cda0098620a19fbb8e827fa15dac978d9f400e563c385c6e0c357c14189cf72c491b6cfe1d01ac0ecc1bbcfc0c40173c179d57e9214c0fcc5465ca06cfa0082e1b1e1b23cb101726c3061f1703434348473e3b3dfb2a3dcb1242bb3e8f3fb746db3f874013406b059b06ef3f0306b3047305bb47530c03b3414343071040af05eb2e05cf0b47147b05e751024bfa485303f31115433706277281b68388028ba711373fe704372d8f4137053dcb3f873f5b03b3293f031040af080704c30b47024b485303f33e77402b0b430eaf023342b70905cf05eb0d06b3059b40130c41433f7704ff4d42bb116293183e8024b818ea386af8fcd950e9595a18c2d8e01903d8451817b9ee5891f479fdba36d9fc39fada0358e1f83779f819fd7a3a981d98804039702618a3d82f38125fd242981f9a199a015875786ad8d0d8119a15b8282e782f584835982cda0098620a19fbb827fa4a15d86b1498c21ee014434312af0dff1b2f33a39119e3a198048b6b06270ad7383f1f492f43573fb746db406b03b31d0c3e133f773faf414306b348a70504ff4142bb2f2b3d801c)
              (.leaf 0x379734b632b12efd2cd62a182985269325de23a021451ffb1d2d1b9f191e182c17a216ee15db149b142d12c710390eb10d510cf60a0d069d05c003df0331027f 0x77dc19dc662c129c8d9c08fc89ec14fb4cff1d0d0c35dc512c1a2d022c245a0c568c1bec198c63ec0a0c113c0bac6c7d0c7d046e71cbfa5969f8f94d020fd026ed01fc69050cfb2d0a8d0accfe5c7103fca4a9c460618d0d868e60123bee0cee3316385e6ab620163080de7e8682862c7c467d96854685667f2e804e81fe7ca72dfce481160d163b7e66cce323066e630c703c50cc54c47474748781299c61426833e4676248e3bee83ce7f8e87b6868635ce4d2659be7e660a094e346e46ce285e047e44f681ce1282862c147d96822e85673c80b681fe423e35e80c56990804ff2dfd3883060bfe05d6089e050647a60cc60df62b462d06097e8236b4fc810680fe85467f2e384254e2303048686c34730099177c485c491c564c6a6c501c8ddd0e3c58f88cfb2d045e79016d03fcfcec26ed32116809fe5bf8fd8c113c198c12fc241bec0bafd10acc747dc6c610d0646986d4a29a0173fc7434320931ccf100b28af2a9f1ebf26cf3c8f41fb110cb70a13169f0f0b3e031509402740ff0b2b211f1a3f3b09bbe4062b7e5a3f6305ff044f10ef066311c304bf0506fb02ebf442b331f719182434361a295f29805c8686447e311e81fe089e7432494f6d833007145785098b4f9f018290b98efb9fe3a1eda1a1938d8d058731966f9f99a0e1a0a18b051f65a08ba159a02da07f85958d203f84ddfa720315a6421f29bf2d4b4e1fb182ff8175822781418c7d8331837d8ad18b4199714921a1d0d2f94c024402c662cfd0d8a9999c6d870718e198a98f8e18e0f01f210345df15931a9b237740fb438b151b2ecf3e0305163ecb411742b39e405b40ff3f3b09bbf44c5a027f02079c3f6302eb044f066306fb04bf091f7191a4341261a422195f29806480de4a56280e58a6871e76de3c7e307e8682862c7c467d96822e38804e80b6347e7680fe137699087ca6fd2c040ffd38863e363e089e05060df62b4623863ee323486824c503636985300c13d826984a1519f658281d982079f4f9ef99ef78682a5a0d79f159f49932065a0f5d6a36d9ee59fd80645619a6117e098e0c762f060ca624be1d7e046e34e60dce50367e8609a6647914084fc140052680b683de7b967d1e8db683d68196444c7d267c56835e08060a967bde7be67c6e7d3e4da6081e076608be060e15a6135227f402149a2cd8269820d8385a151a08b9f658b1ee5a36da0f5a065931f499f15a0d782a5d29ef79ef99f4f820781d9829249dc00c55fd075c563c6edc380cf8ec166ca907bc9410cc3f1c1b0db82c5d04ad047cf85c64f51414b409cf7012dc173c25cd02bcfcbc4124f72c490aecfa3cfedd1b6d032cfa4cf8ad06bc100c152e854fec043d8f41ef090d0508af04ff08cf40eb3e2b41af0403dc02739d292c63c9018d82e6c16bcf8ad06bcbdb5cb0b0b0a280e2f82507bc14f8ad06bc100f72548413fcb1864a8e380a214b864b82fba139a15d9fdba0f591131f1582a5a085a075fe065fc889c940d9c701440200da0f789215d9f479f15a0d7820182a5a183a0578403ee0139c68c9f23827f9630cb331c70167b1e137c1af60a3262a65c794039f758269a0f79ee5a36da0f5a065931f499f15a0d7820182a59f97a0578403ee4288837781918c9948dc14f81652b622c688de0bee15fe85360a202e7d5e3c36537e38e65d6629467e86127b962485767d1e8db683d68196447c9e207e5e815e12e60b9e096e0947b804e7021a4a3a0dde23ce0646225238a65c3438738069296861e83de85768db67c56835e08060a96815e100fb8120dde24ae38e67e860a44207d1e096e04e6fa58a34ccfa53e06129683de81663056800e2485767d1e8db67c56835e08060a96815e100fb8f20a0dde24ae58a3438d63453e071202c1a9cfa3dd48a8f3c063f2e40662ca6820e87be1213562cb608ae801619ce13660c4e5b1e6bfe83660a18be46e67cf6800e7e8620b6376e05a654247d1e8db683d68196447d26835e0806860e7c9e207e5e815e0b9e096e0947b804e6e22a321aa65c354550051ca62ee67cae1f762e560a2cb60c66287e143e3e364b9e83362a2e5dfe590628d6202e3c367b96247f6e83d64c7d26860e7e5e815e12e6100e0947b8227c7682a605a6376e800e3cae18be722630567e8620b6548db60b9e080681961244207d1e096e04e62adaa6383435455006139309f33033223e9341af4007329181e1e1e1e1e1e1b2813c1dc06cc15a0f79fa182f39fbd8f0d828e658ecd8dc1c0038594ffa09b9ee5891f47a36d911f15a0d78201881f9784b982e7825bee0139b28486a9ca597f8107e865d56537e7d1e4420096e04e6c258a963383d6059fa19ff98279a4299f479108025b8139ae962ad97781055b2f1b2cef053f09c341030d158f22570e033e3b2a0527a003af40ff40274023043306c30c831f774327411f47f73eab050a2711570cbf04ff0db73e47093dcb123e8f46db40cb2604035952b3d8018))
            (.node
              (.leaf 0x33e8333932822fb32f042c9e2be329fa276826af243121df1f0c1e3a1d811cee1c431ba8198a17891519127f108a0faf0f240c1a093e078805f5050f042e024c 0x839e0d1681168486a230c30c30a323cc30943c5500c9073c36ec5d9d04dcf65d8618619c58607459e064a3c172147965da033b6126f8d59868b9323848285b384e9a0cd9f458aa0a18b051f119f65a159ff14817785538a8381b99ecb9f31e204a38285838389bfa01192a26d8101a1219f2981039ca151d099a22388c0c120d30c133d14c03241cf0f871bef41376186186716181e3349191e2a8064ffed0c4d0a3c667ca55c6a5c2415050c5828f88cfb2d045d0acff9136c294cf98f10192c142c1c1cf92d066cf27c274c2d9c080d090cf94c081d0a8e650cd111c646909068cc8908ecfca601d21f98c2157a0a1a151a1598d0c399398d160d0d1616602c5cec284c5b1cfacdb101cd0e3cb2ec2fbcfafd071cf94c0bbd06cc0dccf65d010c251c702c34bd0c4911861088c51108608c508889188a168e0786b82a3efb0bef0cb7183f0d670dd741cf27fb0905097707af1d1f3fcb171b411b41430a3e233ecb411742a34243fe154137150703730a533d973e63050b0d2f4023253e538d3341871185361a61a421a28482980709c991c3a0a5a00fb0c30c30c30c0f18d9e0e8f8f0fd0387df617de196e307e1ace1bae839e0a147c467d96822e85468487fc826e2a0e06e614a67b2e7cc68086128e0a1638161a5e57be0f5e12ee7f962e3682870a866830e230a32488c668843450523e530109019a1478b9d884d8f6fa1d394e58e7988858aef9f59a0a1851f119f65a08ba151a159a1219f298103ff209ba0d981b9a00fc0a19a0c388c28c9220e230c8988e20c2b8c0c0c3150e405843db0d173ebf438f160f148b0d7707ab124b3f3343a70f8b154f407328c303ff0b67107b411b04a70e4b0baf409f4143160a3e233ecb411742b3fe44db413703730a53020342433e5302071542a37d3344471181861a28538b05080f000b0c24167101fd0a8d090cf94c081de47dc4a064d0ee00d2467309c0606854684867ca6040e80feea303c746778051136d901501fdc470606107114d11060e6014208d84fda04fa011a03f8c0c20e0c9a0c0c1417c0284083114b40cb051c3f9742a36971286733b8028ffc5c5c29ae180d3fa8099d046d80143c14340caef00f1d0cdd020c54647bbc467fb1038d000c75050c58f88cfb2d045d0a8d0accfe5c71016d03fd94a9c4a19ccee00c2ece14d6349f0c069fd404ce7f96191e047e0a82862c7c467d96822e856680b68007d8233e3dde2a866e078f780656810685467f2e38c250e232ece32745f0081f7616ce07be403e81b614d67fbf0c069fd41afe0b2e7f96897682867c467d968566804e80b616568007d8233e0a764266220c866e1ac6078f780656810685467f2e38ba50e232ece3274d053009160b86e9929191d993459e1b992397658269897382758cc1b00287bb0288bba0a1851f119f65a159cf207f9fdfa071f608cf854f83219b9f8f89e7de0195a0418486a001a1519fcb8e08ac953894339a497781c663c564cfacc541c421d03cc29ae180d3c63ffa8ff2d050c58f88cfb2d045d0a8d0acc71016d0cdcfc7c358c113c0a0fc9554a84a09088dc86906154ba81721f1b97f4b013f9f29a0a19f65a151a1599fcb98fb97929961c601c40831873407f3f971c4d2c18192843bb0308e4c6decfd0c8c4d04fc543c41ccff7ca07c3c2c1c0c1b6c129c93dc5a9c682c5efd0f8cfd7ffa5b0009fc4f2c0d1d69f837dd090cfaac1420dc383c7c1c1aed01ad004cfe1c65050c58f88cfb2d0a8d0accfe5c7103fc2caca9c460619ccee00e2efc250d0c14341d6c530c44129c1cec08fd039cf77e73fa5b0009fc4f2c0d1df9020c097c40fc101d3393d026ed01fcfcec69050cfb2d0a8d0accfe5c7103fc2cacfe1cfd6d004e981aec748c383c185c5514a9c460618d0cee00f216f04c724372da720f31eb3901467414342a31c405b3f87401306bb0e0f083709bbf4e4025f027fc040e7023f412e3a42a2188328c03cf66594e23061e06871e86862c7c467d96822e856680b681fe7f0e80260d760c2e106fe9086c48886863846a3054637a3300c94e395db921b8d058bdf9fc3e01ca8da4140c2b0e941c0c1c14243e0365cec84ec2e5cfd9d045d0accfe5e79ccac6479dcec4f079dde0660183f2706fb02eb2fc31253411b067772965a7e3e530e8f07ab0737427340ef408309f4407f0541433ecb42a342b33f971c40ff312a71181867328398040d9321410f0f0b07171b9704a70bdb226f168315a3066318fb0283044f10fb0e6341c343e3411b436f72fe96027f5a7e3e533eab4143163ecb42a342b33f979e2a711818625328398044)
              (.leaf 0x30172e672db02bb6292e269724ce23372281211a1f531e151ba6197f1886174b167114ea136712a20f490dc20cd20bb50b2a0a24076f066605db035c022d0182 0x425a0059fd386dd977384a0d58101a1219f2983c39f31a021828585bfa1578c019981078209a631a8bb9332890c1213289230d17c034400b1e0b3fcf3f8f424351186186181d11e6183c2cc05ca4dc44ec88ac591c50ec326c542c14bd0e9c0ccf50095cf98d010dd00b1de42dfc142d06ac080d090cf94c1e1cf65d318d45dc99944860909944919e8a601a375cdbecbb2c564c369c2b1c150c172f50095d0abd0ebc12bc371c43ecf88d045d0acff80c0d9906ac0aaf11580adc080d39090cf94c081c1e1d0a8c0a9c192c142c2dfd318c607864609091064e0bbc1421ef8e098ebf906196b795b986c99f3da0059fa192458f059fe79fc79fcd810582538299a01198a0a18b051f119f65ff508181b320d581558101a721219f29810383c3d8a151a6318c3b88c0c30d0c0c1cc0264b9c51cd022c129c6ddcff0c94314d070c2414b40f1c1c4c340aad00cce5050cfb2d0a8d0acd090cf94c081ffa76b4dc61c46061868a0e601234845b9fe18e8f918a138f29c70a89851f119f65a151a1218103ff4cd4a019a0d581559481e38389a0c1b88c0c30d0e99cc0265e765a7ebe7ca6468243045444c48448444434345f00e9f4588d95046c142d59008c1f6c110c1428f88cfb2d0a8e85090cf94ff906ac0aacb4cd061c46061868a0e601321d391c3a0a582aa95ef9121a04fa08d8485bf82858163815bab1f3186851f119f65a151a1219f29ff46cea0d59499a0c388c2230d141cc0267f96078612ee2b1e7ebe828685468566055698c634a6ea30430430383043450830383058583901290d2c624d070d0abc7ccc25dc7cfcfa6c24ad0ebd0f8c6412bc43ed050c59045d0acd090cf94c081e1500cc0aac192d542dfc142d06ac84f65ffa550a8cfb2cf88c28dc61c4611186865ca4bbc1520d183458341a1d78287c38f918a138f29c70684a08d8253a04fa01188a0a18b051f119f65a151a159a1219f298103ff40c8a019a0d581558e99a0c388c2230d0c0c1cc02a749cff7d0e9cb55cfe3d090d054d052d446186186086c4708cca0b0f0a601c3459fa1a1d786298e5da0e18b1f11a1219f298103ff2019a0d581558e0d0ca231220c0fbc94c02a7e863c16669e1a7ebe7ca646a44c45444c484484444348cd05300f1068c1a2d022c1a0cf73cfe6c1412bc08bc28f88cfb2d0a8d090c081ff9c60500cd06ac0aac70dc461118686060a4bbc1520d18345a0458341a1d78a13c7051f119f65a151a1218103ff36bea019a0d58155811782578e1b88c2230d0e99497782851cd0dbcfe6d090cf94c8d48608a8898888890888868e281b286631e62ab61ffe7fde7da6851e878e4c7e103680e6325e1b060a20fe07ff0c13a70482361dfe106629963086c00aee0a1e0f56ec1a06e6154e08861276836605de826e484642078e866e4a8286147c467d968546856684867ca6040ffccaebba6e88e23030c3450730091073c307c58ed0e9c374c1428f88cfb2d0a8d090ff90cdd066e08648f65159c4a918a08861868647c8870690b90e86382538ecfd0d0d0c170cfb4c590acd090cf94c0f1d1474bce0e44e878707f0142c46124486813e82360a7d968486040ffcb2d2078e088614a668630e23a6c34cc87300990a2c0ffe921920490888910888934b3c143f8303ff86053ecb41170207516103c741370a5334318711d361a664427a29805cd499f7da189865b95f58c1f9fa189fd8a339fc1828ccf84bb946b94ab9f1f9fe59cb58b8d9f91a08da0a18b051f119f65a08ba151a1599f298103ff26ae81e3a09b822181b98529e29a18c388e9b0d332211d2414c032426d0fcd0e9c791cfafcf74d090cf94c8c50898989060690c6c918861247ca6020203988238c9b8993a0a9a396161499cc01840731f7f16c7434303ff419b051c7b3ed343a70eff0833155307ab0d09150d2f050b09473e6340233d03730aa7413744db02030a3e233ecb42a342b35142433e530207feb93344471181861a2839804c80e629f63ebe53965a803e823684876aa2c44830c4c438834c303083885830834470383581490e9c398cfccd090d446186186078799c4f0f0a60183ff0d210905050b3d9740233144db03734137020342433e530207fe4542a33ecb3e230aad3344471181861a61a638a054))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x334931b2313b2f7c2db82c492abd28bf27b1263324e423b622dc217220d11fc31d6a1c2f1b6c192217f7170c14a0112a0fc80eca0c540a29065b044402520087 0x1eacff2d0f1c25dc24ac25050c28f88cfb2d0a8cf9ccd560e5993814247c16cc4465332d318c64491c511890868606110e20182039840d9f0fb9616161614996401e40730a2f049f0ec3400b2ea73f8f43cf050a3e233ecb42a305b3091f124f2cfb112d580931664e4ccb191247122462421a1818443c2cc06cc9f25a707c30b1f43c73fcb0d7714cb068341430a3e233ecb42a342b3663e2f3e7342830e5f15af584c63167118623144191b44422e2cc064899618a683860d7e0cf6041636368286147c467d968546856606069ccc0da65298c63268e288c4830888307300a98a689960d7e0cf6041636361be48286147c467d968546856606069ccc0da64a99960a98c63268e288c484343030525de0b9fa186c9824f9fefa0398b618add82a0c99fc7a1e7833d810582538299a011848eac048f82d981018b1f11a151a73310a665a631a29a38a231210d0c0c1cc02a7fbe1ace5f6680167fce147c467d9685467c5ece23c48303263030c4c3c8705300d909f87618b5f89478395a0c9828add9f0fa0399fb19f11a7330ca66582d9848f8927ac0c9a38a231210d298c1497782e43c707abd23fcb050d41430a3e233ecb42a33e731158664e4ccb4c63167144624221851b18192b2cc064fe3c5afd002c19ec082c5ffc28f88cfb2d0a8c359939332c59c51090908860a14c64acb30193fe707abd20a3e233ecb42a33e1f15bb16711e6181b1991e31ef050f73d073d0f3c1f0c546cfe3d0f1c25dc14bc28f88cfb2d0a8c15619939332c59c511890886146c60648a4b301a2d7e3e6681167f9e7c4628844448448447e5f2091fef85db82d98101814b8253a26781c38267a03f8d2151a726319a3948c98e1d401a48bc375d002c1494ec0add59333c2432bc541c2dcd04dc345d8c5dfc2d5cf7ac0aad9106acfb5d020c26ed01fcfd5cfaad050c28f88cfb2d045d0a8d332c95318c6861c46061868a0e601221a18a33840983c593fd84cf8d4d957f8a77a07da0a1a1598155a1318553950d0f396973e8fe020400b10433e1b0a3e233ecb42a36715196182c182c182cc050ac0c78bcb3dca26c1424d14fd9027d046d103c94ec288c239c0add5844f88cfb2d0acfe4fd5d06ad91020c24dc2d5c5dfcfb5d01fcfaad0a8c29050c65318c6861c46111868a0e601221d397319f9984851f119f65a15184dda0d59ef585ab8473a8e9b88e0e9a0cb8fb4ae0de03041cf239f1f870bd73deb3d9712442262622261826419164462c1a2bc080b773fe723031dcf127f2fe7085f2b0727fb159323773eb30a3e233ecb42a342b33f3b09bb403341ab6402ab3deb0b57177f3d97c45602c70b5308e707074c6351d3711c1d34197619695c1bc064a8cc56fc51fc6a5c5f6c978c348c530c6ddc14923cf9cca5ec796c432c552c694c9fdd07ed046d002c410c4aac3a1fd9051cf86c8394f88cfb2d045d0acfa4fcecfd5c26ed00cd06ad9025fc196d020cf7ac24dc2d5c5dfcfb5d01fd0a8c29050c25318c6861c47118dc6060e60132f670e6f17e70d233fdf41433ecb42a31a3f3b3f5709bb1a18731a4423344441818221c661c184418281dc0a0ff7c912c544c55008c0d1c37dc1410fd000ed04744f94f84c7dc4a1868ee00d3f530c1f1a9743c7171760057707ab40ef7503ff03fbbc411b402303730aa70443087f03df02ef05160a3e233ecb411742a3dd42433e53feb4400340e320d31eef043f131b0d31f712861a2839803c8796c03c8e801e874e44a71c2a2615ce82960a04068286147c467d968546856684867ca6040ffd93b27f7e800681c641a6150e1de6087e26361298c663ee2388c3450730081a2595d399b3a033a08d87fd9fa9838f8c2182bb86c783d58e838793a0779fed8fd78a2f8f2394ed840d9791a0fb9f0fa1f7a0058f9984b584bb8c2f9f4da1f1a0a18b051f119f65a159ff62da1fdfa001a071906990998f778779821f898dde0101a1219f2981038543eaa15182a63198fb88e230d0e21cc02243af144760408b2d5712e73fdf087b8e1513415305078703c762480203c003470df702c30941433e233ecb42a342b342433e530207fec1d14c6331f71181861a3b803cbb8ca07c59ed027c93dc66ac5a9c93ec682c5efc15dd0f8d0dbd050cf88cfb2d0a8d0acd090cf94ff8fe1d004c0b0f010cdd881e1cd06dcbc860714e3c102a1d7868ac485bf82859f319ecb8c8155a0d58101b327018183c38e851f119f65a151a159a1219f298103ff5ce4a63198fb88c0c30d141cc02241c30551772665121824265124282f8064)
              (.leaf 0x38ef3646345b31622ef82db22c0f2b7629df2739269e2430227221c821061d2e1b151a3f190817c915d11407126310750d580b4a082806da050a038301d00152 0x6aac858c785c436c1f1c80ec576c3a5c14cc1e4d0c3d0e2c38cc945c3dcc8b4c4bac279cf9bc14410c2d2c0c6c5b6dc1051cf86c80240aac197e62d8e458fb2d045d332f840c0d9af5318ca9c460618686060e601221739f7b862983e38299a1f79fcde08b051f119f65a08ba151a6658181a73320d5db4c0155901f0da0a3b80b6d818d85a58821a1b8a8c930d0c0c1cc024771c491d0f6c8c4c1f0c252cfb3cff7c44b8ac942c364cfd0c082c129c918d008c15053c356056bc397c301c493c16cd0a0cf8bc65050c5828fb2d045d0a8d0acd332c0c0d39981b4d06ae60197c0aacc6d765318ca9c510618686060e601223972c671c5b0dcb43db374326fb2a1f020b16030516632e6f04af0dc7022f3f6341ab98065f032f3e2f3e73428305b3124f0c071f7358414f4c632222434321a44311c2712226187192e2b8088f13c2b1db07f3c2c7cff2d06ae60197c08bc371d318c68d146909447086078746490878f0978670232825784a586c9a1e79fa1833d81058253848b1f11a665a73320d5db4c032f9f3982d98927860392ac068cbb8a23130d0c0c1cc0265b0cff7c6465ca06060a0e0e0a06060a07a01a20d183419ee7a1e784bb825781179fe5a011a0a1851f119f65a151a0d58155cca665a6318c9b8a21111211310c0c21c216c0365d56468e328e4db636fe362e095e1e2641861b26861e7e8622361d2e0416094e813e2c060a1c664a2e2d56107613ce829e16de122c7d96822e999606069ccc83576d300cbe05563298c632ee28830c3488307300992bd02cd008c64c7071089089088888888e30193f430d930d673fdf0f6f16c30509cf0c53248b04af094b07c7203b3fcf3f8f3f9b020b04a7053307930d160a3ecb411742b34ccb03034e6641abb698065f02ab114c6319771446261a441839804cfe9ca9cc8dec14ccacbe9cb3cc359d0e9d002c28f88cfb2d0a8d0acc0c0cf81c1e4c14cc129cb5ec6459c511891107061449899244aa01d25133fdf0ec319728181828281838281818281e8070f97d02ccfe6c12bd008c64c70608908908908889088e301a2dbc769c652ca25cc52c880c6cdc711cc87d01ccff7c8fdc2acc2b6cff2ee86aacbb5c944d015cf83ca84a1c825c5a9c45cc93ec3a4cfccc1afc409c73bc410c72fdc1051c1880141f7f284a6c16dc165c0a5c135d001cfa5c7605050c28f88cfb2d0a8d0acd332c0c0d39981b4d318c64d1c460618686060e60143086294e7f9615b60ab0249e123e675e121a1f960c467e3e8046828614822e85669cccfa99967d2e800e052e0b2e0b6e2537940fbe3298c63268e28830c3430307300a1ad7a0399fef824f86b39fa18b0923aa0c330e0c1421631514c032401b14cb3e5f0a6b4143163e233ecb411742a342b303034e6606d31931b13844441842242fc054868e1ace7966650e7e861215b60a2c800f940fbe80467d2e9996052e32ee2838a24303030e7120a9ace7fbe7e86820626463ac6308618267f9682862c14822e85669ccc7d2e800e052e0b2e2537940fbe7e3e0c4683861d2698c6a8eea38a24303030e365dc0b12cb8ed39f7d9679824f86b39fa18df9856d8b051f119f65a151a003814b82cb82db83ef9f8f83119f998eb3a631a3b8a148920e0f8e19750287199fed9fcd82862987498dc3835f818db820a384a0a1851f119f65a151a1598181a7330369b2a6658c9a388c0c210d0c0c1cc02a61fe2d9653063bf62fc62b3e228e7f8e3ba686865421162b8f74853681de85667c3620867e667bee49f62d4e412e25ee250e50ec63883e23e27c9c3f80a98ab1b9340db43673fdf226b16c33dc32a050fbf187f141341933f4309020b04a705333e0740231bff3f63407318e75815af091f05b33e7302030f7316ab083b414f0b6f3f1f3e6f0d163ecb411742a342b34e5d4ccb4c631934714418421a1818398054d89c5d0c2c3cbecc8c4d04fc641f0c832d04ec0c0cf9bc20ec5aac3dcc0cbcf9cc16cc247c56bc639cfd8c6ffc9aac14cc985c64d1d46c4a14c74e460606d0a6c1b29371dc7340712470b0f07c320cb33df413b3ecf0ec316c32313413f3fdf2e2b0d930a030306d355414f16ab0f730e33032f3e2f124f29ef15af3eaf1bff26ab04a7020b261740233f63407318e7091f05b34ccb3f1f4c63193471447161a53185f2b9058ff2c34ac25dc19ec5afc1cad064c1560f9cca5050cf88d399945332d318c64d1c5118908686060e6015364cfd0cff7c129c143430cc127c608d01cc22dc5b0c56ecf70d07ec445934a4f9cd0a0d6064247c16cc94b5332c64491c5118908686060e601621858b719fe584bb8b5f82a0a1851f11a08ba159a2b3272665a631aa0b38a212111110c0c3120e20c21120e215150ee05241a310ab0a0716e3439f248b3f8f3f2b160a3e233ecb411742a342b34ccb4e664c635416711a424255186241a24186241c42a2a1dc098ff7c8d0c1badce0e0e0e0a51ac6e0113f8f43cf21067b020b04a7053e231939583d664e09091f05b3151d4ccb19124714462421a181818388060))
            (.node
              (.leaf 0x3fb63e223bb539b936f4341c334031892f4e2c862aa929c4288b26e5250422e5202b1fb51e3a1c751b08179d144c137410640dc20cee0a08077d06ae03f700b9 0x394c815ca6ed07ec5bfc792c1ecd050cfb2d045d0a8d0acc1a0d022c35dd9cd9088c491099860606109891913060b8b8620272b968686256e21963d7e878e31e62b3e82c60a147c467d968546856699969ccc7b2e7cc788e8054e0e0e83576c0556aca8058e81167cbe04161aee237e163e28fe3286e24c30663432ec3a5da0b9ca61b7642de714e8346158e0a8286147c467d968546856699967b2e0c9683560556056ea8058e0d06811634b637e63a6e24c8862430432e843aa45cd83980f98a343a70e531ebf205729bb156f16ff1e4b022f2f93413b414342b33d973e63c4064b070741ab02ab5602b75402c71cdf1a5b0d7744d306833e2342a33ecb0a4ccb408b195f147f1d3712644312182197421d522e1929f07cedf11bf19cb3fa72b4f2f9312b7085f0413020f41c31842af417b0510fb0e97067b0bdb41973e07093e233ecb42b34ccb4dab03034e663d973e63c440437402a707074d41abb64dcf02ab565402c729712a714418241a41c39804885f1b7f29033d97c4419710fb1a281a1f11a31c3b3a1a281a1da06c876e3126838630855e7f963e6612ee3e7e7d3612560a82862c7d96822ecc9b9e7b2e0c968a0556ac42d298c654e28830483483887180990e9c51bc36ec54104c083c0ccd05ec1f1c14bc1428f88cfb2d0a8d332d36ad3998f65cf98d010dd00a9c192c200c0f1d0506aed9373d580add507594a9c48906090690710e3014349f6c142b3cf96d113cfbec20ac811c36ec127c359cf80cf6ac44104c083c0ccc095d070c610abcff2d050c0c0d39981b4cf65cf98d010dd00a9c192c200c0f1ed80aad580add500b1d318c8650dc48879091065d078bb8182b26248e818e3d1683f6874e0a8286147c467d96854685667cc60c9610060e0e8356a898c6843a6e2434c44c443268c38448584c3430788349cd01594a70b77150b0a411742b33e63544c631d1a1d2a21972a23f32a28805ca1d869da1af8643a0b98b051f65a08b8181b30155aa0d090e22111e0e1120f10e8c961160df0447df64c1e7cb6d82bde3abe84ee38263d164d9e0a82867d968566855e30838698c6ca86e244e630485885448844c48870345837c1299cb2c4f3fa72adb05cb260f3ecf6c084b1d5f43ef0a3e233ecb42a342b3030341abb642af1841c30257543714731a42c441e24446244381a2c1be088828e1a0d7e0a12421c661ee6310e0ece829e16de84e6228286147c467d968546856699969b5606069ccc0da78807a6e89b9e1006078e0e0e924a3c8e23030c345073008978b9b4b99e38a859cb1869da1df93058c3f8a098c25a1ed810582539f039fe5ac048f82d99f39a0a18b051f65a08ba1598181b303699ecbe2202181e9ba0325840181e38383a6318d98d890f3110d89a960c241d0f60384a5b364383663c36636678f03f00a90bbc424c165c0a5d001c1afc48cd050c28f88cfb2d0a8d0acc0c0d39981b4d09cd318d14c6c506c6506071870bb8162225b60d7ffa07760636e0828e400a8286147c467d968546856699969b569ccc0da67cc78807a6e9ea10060e0e722a3c8e230c4c345073008992d9b43cf0297020b0521df407358091f05b3093e234ccb4dab03034e6603d37435f1111e471446261a28398044818e40ae43fe83f62dff7a827683460e5639be0d06879e2bca525e09aed8163e7f968286147c467d968546856606069ccc7b2e7cc6054e0c96078e1a065e7ce61cbe0deeb03046093e1243be80e6123e0b660a99960e0e1006e807a78863da9b5698c63c8e288c4c34508718091e1324731c47168707af0adb407315e342ef0bef42af40c719c70d7714cb19bf1cdf408b0a6b050f2b07bbca129b12db0597029704d7400712334143163e233ecb42a342b34ccb4dab03034e6606d3c403d374e9064b080303c707072d094c631e471446261a41c398048c6716a711730e9326931603036621931b31e4f293c3c1e5a188060b0f20cb413b26ab285f40731a3f0bb705b3032f02032617029704a7270f09fb0793050e330f73188719a3083b0767414f0b6f4273110a230b5398038704cf3f571a42a34ccb4dab03034ec403d37402a7e1080303c7254c632a71181863728398040ffbd0efc2cfc504c612c17bc0fdc10bd0f6c146e1ca4bc2efdb16070ec0cbc25050c5828fb2d045d0acc0c0d981b4cf65c0f4dd0192c200c0f1cfd5c1bcc133c0e1e6086478d86064c68d49078608f868a07b020319ca23c922cd41c5b10200c1c1c8706cc786cc6ccf1e0f06f0173fd7156f0b3f0e93408b1aaf43db121f15407344370f2b07dfca059712334143160a3e233ecb411742a342b303034e06d33d9703d37402a7064b03c707073f5706f304cf0387980b534c632191e361819318235241e1823e1a281ec08486ce282607ee83260a093e2a4e80e6b01cbe0b660406052e0cf6041617b67c0e1282862c147c467d96822e854685669997ea9c0da67b2e07a60c96078e2a7eae0de6070f31a298c654e230c4c6e507300810fbcff3cfe3d0f6c891118989111086079898860609860af821217a1c7a1ed90d58a538dc3949785dfb610ef8619824f8a93a039ac0e1d837b872f892782d9819782a0a18b051f119f65a08ba159a73303699f3181e98325840181e39f9d9fab81c3cc263190cbb8cb1319a0cba1c60285e2e2d4e22e61d264d262bc655ce1aee337e87b60a17de1866093e2a4e243e551680e61e560f760fbf9425b60b2e09ae246682862c147d96822e8546856606069ccc0da78807a6e80c961006078e0e0e7e767eae0de6099e070f3098c636ee32c432688ae87180994e729033fcf3f8f163ecb41173c1e322444422422de048)
              (.leaf 0x371233d43373322930282ea72e212c722b9b28c22739259e24db234920731f391cd31ab5189217eb160c141511fd0f020c400b5e09ac081d065f05e804a5026a 0x27430c671393244f2337143f0f6f113f4e73123f128b0b1bf21637417b051107229715730d67094143160a3e233ecb4dab3f8706170243026b03036606d34dd34862048740ef430bd20c13600d020302c3406b2d4e194ccb42a34c631c67118622221a441c38c05488a8f87079c99719c996c0185706421618a62a3e1e2682f6307e862c7c474c80d60c2e058650ce328444444844883276890305100f183f432fcb0d3f079305210b0c53151f1b17203b41930f133f9b163ecbf806170243026b03036606d34dd3020302c3406b4e42a34c63771f2222644221938f04897194c99fe590618c1fa182a0a18b1fc38707ec01018161a035a151a0c98a8fa6318e8c11188c11229940e160e14c0347df64fb61ace98c67267272678f03580793ed0f8cfd0c29cd122c295d001c2415000cfaad88fc7d01fd020d050c58fb2d0a8d0acd36ad01ac0b0c55318c6861c4a186860ea01020078a238d6ba0a19f65a151a159a0358d0c398e0c1389499c6026663cd8bc1ffc519c4e4cba3c20cd8014541c13ec5bbc5dbc0f7d04dc25050c28f88cfb2d045d0acd332cfd6d004c185d0cdcfc7d2360121cfefd038c3bcc4f6c0cacfaad01fd020d0a8d36ac0b0c35318c6861c4a10860860ea0122726191e37e685167a8286147c467d968546999680fe7e3e7f7e81c61de60656826e07f6ace2328684304c4b83cb43b80c112efc81ced0f2d0d0d80203c420c46cd003d0f8d004d01ad01fcfc7d218ad0fefd000c0cac9c486087cd0889888609da4ab81a204181e381af8285439ca151a6d5a63195389430d141cc01c7fb6e01c669ba606068846810651f617567e3e84e60a7d96854699969b567f7e8006150e1de66a98c654e250c3430307300811fd90b7dd0beda1778288138e77894da0038489438a218749835f8e5f827183df818db81026e989a58369b3270181a211833786a0a1851f119f65a08ba151a159a665a6d5da200185438f77877998a63195388f130d0c0c1cc02240be35565ece7c1e281e47ee163e060640e00636370e22e63cc5e830308632623888830305380e1fe3a1dfa1a1dd214da07785c187058e698857844d8c9d9fcd9a8b1f65a08ba1599fdf87798181a73326e98543b803df8e5f9f998dc38b53897ba2118337a665a001bb88ca9210d0c0c39c48267e8680ee30be09a687c607be8236891614ae0b2e800e7d2e0a0656866e0c80fe810682862c147c467d96854685669b568006150e1de64a98c63430e23c4c343030730099068d01dc3c9cff2c8b2c457e190bec134c147ccc25dc617c25050c28f88cfb2d0acd332d000c3bcd01fd0cdc0cad020d0a8d36ac2a1c85318c6861c478908686060e6014275a08d8c85b381ef89141b20921320c131517702c40b304ab193b03fb0904d30541430a3e233ecb411742b34ccb3fbf40030ef3407f4337032b408342a34dab0a87194c631a187121c2421a18183980549d682362cf607be14fe826e801e288e5bef0c7f3e7d7e82867c467d9685668006426680fe0c866f78810685469b56150e2a98c63430e2438484322507300a183e823687de878e09d6c00f560a21561207be826e09a68286147c467d968566999681c61de680fe866e0656810685469b56150e2298c6344ce243848430430307300b10d6c527cfcccf6ac875c253d060d0e9cfd0d046c323c1d0c519c4acd05cd34bd0c3c59045d332cfefd038c1904dc0f7c0fecf8fc14134c0cad01fcf88c29050d0accfb2c3bcd0cdd020d0a8d36ac2a1c35318c6899c48709086098860e60163f530c1f13574343419b0743159f411b43c743db04eb6007ab40ef054143160a3e233ecb411742b34ccbb43fbf400340e30ef3064337408342a34dab0a87413702ef03df087f090aa74c631a267121b12421a18182a2ee060ff2d34bcfefd000d01fc0cac21fc0fed318c4ed0490991888e0bb8123ecf6c41a31f730c07032f11020b408b0683050d54b641ab5503c708033e633d979d4dcf0a3e233ecb42a34ccb2a71181861a2839804087de205e12560a9baeb0180e52147c467d9685469b569ccc7b2eea12a96c8356a27cc7329b9e999654e2303048345073008948f5f9fe5a1f783e39fc79f95a1e7a0a1851f119f65a1519ecb8383a0d58155ab0163a6ebaa2665a6318e9b89121121111310cb9e16e0324dc7031b2016715196182c4c2cc044878e205e12560a1aee8116147c467d96854699967cc683576c9b9ea88b1a54e23030663483873009107ed031d0f1c3f0c0ccd070c610abcff2c15050c28f88cfb2d0a8d0acd332d36acf98c192c1c1d9506aed80aad595105022c082d373c737e2435dd318ca9c49860cc69070e601222d71edf33834343159f0bef0523f70ceb0e931b870907c70b1f42b34ccb03034e663e63c47402a7064b080341abb602ab5602b75402c73e5f020b1cdf1a5b0d771943712618331a4572b2ed058)))
          (.node
            (.node
              (.leaf 0x3400330731102fbc2f012c2728bd27d9272a230d1f7c1d9a1c081a09195e178d16e415ba152013cc125a113f0f6f0db50c220a73097d07e7041a02f901cb0073 0x919a281618479a03582a70181888b2151a66588a58aa631b89430d0c1d40186bf0b3b4dd342cb034317c7121b170f0f7316ab0b6f3e6f054143160a3e233ecb411742a342b340cb22429f263e2b11eb4e660d114ccb712861a1818398038a334e5306bf4e870387700541430a3e233ecb42a342b340cb263e2b4e66090d4ccb711e261a181839803c884680069cee819622960a129996e28344c3430307300818d9a17584f78caf8bf38b7184fd92478a59979f94bd88658aa5a0fda08da6e384ab89558743fb102667832d84bfb2026581abd904dd9fab9f5581a181618543a019a04185208ba151a159a0659108a5a6318c8c38940e20c1d402041c60ea65b2e0dd685de7df60a0f760fbf942536052e800e7d2e0406129d669d961c6610761ee6310e0ece829e84e61a054ee807a6cc9c048681060e0e078e0dae10b610060c97887cc67b2e423dae05860c2e1c1e80d67eb67f0f329b5682868546999698c654e250c347700610be334616a67b2f8884e6829e310e347463463a3a34507498503740c93b3c097cfd6c0b0c6c784879906c4d4ca461e87b01931d6787610ee5ede3abed84f0e42ee37e6163e232e85de5bd60ea64a567b36861641c65b2e645e0dd66e567df60a9d660f760fbf9414e6253625b6052e09ae800e1a82862c7d9699967f0e7eb680d61c1e0c2e7b2e7cc7880c9627d6100610b60e0e048604d69c0da607a6e8054e8106078e85469b5605871a2a98c654e23c4c34770069fdb3eb718eb408f1743087715c7d2430b429b115b3ecf085f158705235304070b53025f3f571a41433ecb42a33f873f5b406b0e0f061702c31ed73d973e63c4064b13eb080303c707070243026b4e7402a73e97400704d7029712db129b0a73ca07df07bb0f2b219771f713341918538a050c7dc72bc7f6cd0ac96fc578c63ac417d023c21dc757db049fcacfd050c58fb2d0a8d381b4c6994d1cc86860cd10a08a9109909089195ca8a9106a02a3fcb0977067b054dd75806f7025f091f0203414342a3406b02c303c702434e66035f03d3744c632191e11e24264191838f050868623067cbe0f66879e9d967c46822e85667f0e80260c2e27d60dae347e04be1cbe0dee0406058680d6078e854698c645e6c444484c4432303ac830d03f00e9108c19bd000c1595332d01ade4a9c4a186860ea00e251e7e86541b260dd60a1326804612249e0b66040610767e3e2285469b5680d604d606069c9ba6058699961ac2ea2c98c654e23030c343075008193f4e733fdf026b19728181828191f3848281e8060ccbcb9bc1becfe1c383c7b9c0cbcb75c080cfc7c0b0d01ad0a8d318c74d460a14a06cb70103f4307df0a734007406b026b4c12a19192fe030d08b70509072b14cb106f1d77020b3e5f408b3dcf110243664dd35102c3654ccb2a711862421a183a8044be6d1adcfbec512c572c726d008c080d0a8d0acd01ac383c090d39374c0b0cf97c082d318d5dca4c4607064e3c1021db83a995dd9da3a0e18c21579fe5a0a18b1f65a08ba6319cb0c0c198d20e10d15f0286eb88c18c7991759fc7a1a19ff38a578df9851f119f65a08ba151a1599fc3a009830b812181358181a4312631a0b388c330c230c1bb2949660307fce13260a660a7f1e879ec4221a9baeb07c5e42147c467d96854680d60c2e048604d69ccc9ba6820586aa999654e230c444434307500910d0c473c1a7c14281c519cfd0ca4590acd004d01ac185c090c09ad98ab4cb75d612188121dd04746589088c68c64c68be81820d3902b8ee39ab195858b7f9fe5a0a19f65a151a159a141872f8ad78789981f8629a6318e0e9b1213119b88f0c1150f97972e0c40427f961a5612ee0cf6879e832682867c469ccc98c6438a8484444488d05b0099fc7a1e79ff3833d84c9829982851f119f65a151a035830b8135a73326e98161a2a6659f17ac0898b33388c311110d0c1d40264cbc8cdcdf7ce98cfbec64441c359cf6acfd0c14e4fcbe6ca87bec6d0cff9c1c7d377c388c571cb44f48ff2c242a6c5a0c572d060d0c7d008d050c5828f88cfb2d0a8d0acd36acfe1d004e9901ac383c185c090c09ac368c0c0d3999374c0b0d05332cf8bc16cc247d6034b5318d999c46188888686070e30152a3e51b6879e2cb6741e65967f0e80d698c6444444444844aeae38383e323838d038f8111fc7a1e79ff384bb8971851f119f65a151a665a035830bb388c111111113114b8dae8f0fd03669f84888286098ab10101a151a03581218135a7330369a6e99081619aa665a63195388c311110d221d402444c306ab421f244224444443a8048)
              (.leaf 0x394e37da35ce34a9325531252fc52e8a2c2d294b284226932516236621c61f7d1e7f1dd91a7f17ad169f142e12b610030dd60ae10811076004a303290216018b 0x241c39fcffcc0e9c86ec8a9c26dd03bc180d079cfcecfd5d01fd01dc10bc78dd0690860c4690786986c864a8a681f341c548c39fc306c14868cff7c417c487c08fc351c24122d69046c69016fd39018ad3210fc0c0a8c1a5c0a0c291c3c1cf4d549051469106070898d0c606120b60172dc64a7eae0697ac80ee0a26130698c662430623443843062c883043c474a32505483b013920868629ee35ee1e0682c62250162a461cfe18360a123481ffe80c567e06148e07ee7cce1a1306b40a261e0e05060d2e0547ac069683e7089880b6234623448c44306863030905255e0e139e3a7e767eae0697ac80ee0a26130698c662430623443843062c883043c474a323c703b013121606242e0a1306b40a261e0e05060d2e0547ac069683e7089880b62346234434443068630309052703fe0f1067c18ec5f6c164c6a8c449cfcecfd5d01fd01dd318d898dd069094cc591060a08a860708a78202c3e833e1c162fb61a220a2a7e767eae7d46804e80b681ffc80c5699080696a5ac05460d2e80ee0506148e085e0bde1e0e0a26b413062e0e091698c623462344344488686304c74c5255e0e9561847fa073a19da0318b0f88c98a818d73829417873f8bd986ed852d9f5d9ff9876d8d1f9d9fab9f51a03fa013a02da07fa0f99f8181a5a96b203b81418523821782f78289a04fad0b838245a63188e9c90c1a18d3197b10f9578307e5d07ed067d031cfcecfd5cfa8c6070607060ca46898889088908869a0b06b824216b85c1a0cf86598bed84e7829f9d9fab9f5181a5eb203b8217828984c1a6319890c188d10e12218b2111310f1220c0d28ca70ec0524eec7f4cf7dc0bdc0e9c245cfeecf66cfd5d01fd07cf59027c3dec260cc468c468870860c469068788b554653876023241c2e0d067c131ca02c39fcffcc146d2c86ec8a9d03bc180d079cfcecfc0d01dc10bca38cc6c6d0608910c58698a90747874f877020245c5b8cd82e0c464d075cfd5cfa8c0d2f5901dc0fdc144c260c180d03bc8a9c86ed318cc6c6d0608910c586988a0a4796c7701e248e2fa6285e074e7fbe55e6136e271e84fe83ce071e1e760d8e1517d482360a0e3622262557ec828e22347eae80ff3c804fe8990883e7ac05460d2e98c6363030ae8c68630307300a11f58575885f9495817590c38d203fa91f29fb0743a6319da8da28da1c97781e7e86047e307bfe7d4680fe38ccc38c6836985b80890b98f67a1a194779fb98925954f8b7f92c5865b85098cb58b4f8785a0299f019ed59fa182a1811f83a5ea217d8c21579eff825f88e18331887781418227817582ff9fb1a08d84cbbc2d3f1f29a657a041828d1f51a03fcf207ffa720315a63190d220c1431a18c0c1cc02841c60dd686167df67f960a0f77940a3614e6253614f6800e246610b6048605860c2e1c1e11e680d67f0e12054ee89c06063a10060c96137e0f9e7cc67b2e7223d622969a999685668546822e7d96142c828698c6e250c34770051fc7a1c18ba18123d91fab91214f931f15994140f948c0c0c321111211111115603e668c6abc1afc89ac2cecaacd0b2c38cc20ec5f1c5c3c3dcd501d9c15050c5828f88cfb2d045d0a8d0acd032c890a7c98f8ac452c47acf65c26fc192d39980a9c5515332cc5318dc4a1868a0e600c30420ac127d0f3d3c7d3c6d5a62d814f88d032c890a7cf8ac47acf98c1f3d39980d7c4505332cb5c4789868a0e600d2039867585f7835fa165837b857f83d59fe5828795e5028d894d82db82cb9f4b84a0a18b051f119f65a08ba151a159a06591214f931f1588f59ecb83e784df8325a73301af81e9869ea66594a631a388f130d141cc01c6f2c6abc273d3a3c980c30cc127d01cc0d5c091ec8fd5c28f88d045d0acd032c8898452cf98c1f3c26fc0c0d39980d7c0f4dd00a9d318c68c6c7c864d065c61108b878aa81b248e3d1676c683f6163e8cce7f1e093e7d5e7f969bae879e80e606ae0dee1cbe123e0b667ce67c5e24669e368286147c467d96854644853e4c7c56229623d67cc60f9e100606069ccc06be07a6054e0a6a99964298c68e23c48434507300792968706139e9dc67c06d80a5fe60a3609ae13ec8236c80996048f647eae7e76881e7d56ac06860586150e806681062c147d96822e85468566819644853e4c7c56229623d67b2e7cc60f9e0c96100698c63230e2503883273e0817db23bb3ecf4c632282a22822822822821b55f1cb068d4da00591c78de5893f8f6f8b9f895b84f7893188df82851f119f65a08ba151a159a06591214f9ecb9f31e204df83258383a0198161815581a1ab015b81639f9d9fabd901238265b20473a6318f1b89629a0cbc2d8ee0267c06139e1212960a147d96822e8546856681968066150e05860556068698c63c6e2383030870344cc44484aa853c0f1052c250b2c5828fb2d045d0acc890a7cf8ac47ace06599998a8689989109464a781a23339fe791198f0c16388f30c160c16602c78b1a9b101b40fb109b3edb0dd742cb4143160a3ecb411742b322429f3e2b11eb4c6338196666661c1a266244251929e06c))
            (.node
              (.leaf 0x355134e631f2314b308430152f9e2e732b2d2855265823d022591fcc1dd61c381ac81a32176316bf163914f212f7128c0f370d390c2709f3095a081805c903a7 0x1020c18f94d318c7110614fac0a3eec15ec41fc4a4c14245d9c447d12fc3afcf9dd0adc0f7c29fc0ffc454d06ccfd7c34443ccc099ef014ec205ce1038ed21a0847fe900d3c4f3c358cfc7d0cdcfaad020c2f7dfba8136c5467154679009d318c868890610719cc6060e601521c98eff9f5bb0c30c30c31e0d98e89e1e0f0e7036404718ef3ebb4027405b41b31c41c456141b128281881fa05c856e7d367c863838ae38d05d406912ec08fc358c6c71d59d2ce0b200f225d811f9fe59c5a028786b19f55a041ad204fa08da02da6318e220c20e312994141416c02c484e1f763c460eae517681ce833612c613467c86161e7f96856e4666269e10fe07be14ff781a1622ee356e0a767081c68007688106814e51ee09d61b0e24d6e4210e8366826e0a0cc621de089e7ec67d2f5a733c804e80b681fe98c643444830838ce63030525de0b9df63c9686864d8e399e8136479e54ae196e32d61c7685867b560a8685f6855e268fa8097ef02cc65f9e08ce147e130e442e8506065e627bfe810612420b526a81fe7d2e7ec6089e31f621de98c6434448308308ce63030525de0c129311a3057b43e30ebf3e433e7742b70f3302673840e3a411fff207173f1f43373eab408318ff0bdf7ea59e044f06634c6321a22418418462532829282cf064877419f2d333e6f46df0ffb436f056f05123f151b068b0cb70a13196b0e3b0f0b40533e033dab023f41c30c42fbd49678027f3ee7293dff408319a12d405b40ff4c6321a2241841846734418291f2d8068ab62e4e7cde0a804e863eb4f0097e0f4e838684c67bff3a46684c308888484a6883083aa343878854583c503cb4161293128b1fbf7605090d22ff11fb079b11bb3f6f43e39e4027044f06635a027f789604bf07a7d442af1842fb0c41c34263023f05433dff994c63233426184442224253441841d51a1c3c42a2c1e281e5a0b4a5dc9b1cafecfcdd018d030c327c9a3cd6cc5bfe79009d03fcfd8d0c7c43bcfb9d69e0470c4f4c943d4c90786110614490869189514610e989930f8796829278b0dd34343409b236b31b7124b0cdb9e40ff3e973f63044f18fb06635a027f7804bf4c6371f3a4251e541d54635926a287806ccab0dd71aff2d8740ef427f0d733e97431f3f6f4c631a22218446424444218312182193661c221e1e228281ba0b8faae69e0149cc890610611894c60e47cb60192017911f9fcf8de79ed1a06f89dd832984ff83ab8d3ba04b833b83cfb00793a14d8281875f90db9f219fe5a15b86859c20719fdf82c2a013a02da07f9f4ba0c18227a19b9f8f84f9038ba6319399121320c231298c1c8f96c032611cb1f739f55c0a6318c132211111111299dc0267f962d9e7c2680b698c632aa5e785b00590f8c1e6c3a0d00acf9ac08fc351c306259e009fcf7fd020de5318c990890610611894c60e46cb701921a1897b827381c7a0cda08d82824982b98747dd20779f6f84d783ebfb20a384828981fba0c99f6386eb20f98a8ea03f9f519fabba8d220c1431b8c0c1cc024653e9709af3b51b191f392ef03889f86178a098c558db3964388ed870da0398aa385fba0cda1a18857863187058695827582b98747839ba185a0779f6f84858f1d882782b58365817582ff9fb19f4ba667b69f9d9fab9f51a03fa0f99f8181a5a96b021781fb82f78289a6318d98a0c20e319a0c0c1cc02a7e8e45be83361b5e071e0fde25be7f1e8246092618c7b40ae60e9681de7dbe135e0fae07cfec828e0ad27eae7d4680fe2283e7ac12344483050c6e3030730099f6f83a59fd982b59effa667b29fab9f51a03f86a0f9828d1120c20e31b8c0c1cc028487b6033b848584b582179f41828c738b4fa0398e1d823389a38901a141819782219fb1a669a6678ea184cb8c399f29a121a041b09faba03f84a63190d220c1431b8c0c1cc02660fd0cf7fcfa8d01fc71998718c7d3130a60122f70fbf1feb0e67230b0b6f510d4905069702a3d65241f355844c59407f1a4418286343181839804c84b664061cfe14b67d76167e07fe460fd47c960a33fe085e148e05069a18e60fae24d6568e2b2e826eaa347eae7d4680fe804e80b681fe83e67e060696a423430303a6c68630307300a95df8f9d90d198df868d9fef8b11824584c1829fa08d8d1fab9f51a02da07ffa7220f9a90151a09ba0d98acb95a3884389358639a6318d8c0c0e98ca18c0c0f132316c03443773acf41633b8314f71b8f21b32e2742db15230e7f0c1b0a5b3ebb3f07152e57100b21a33fdf17071d97053f3e67038f051eeb06c7230718cb7eea419b090f0705ef042f0a470283453d4d1a3f573ea3407f4027405bf4062b4c8441f33f03034b52d602a30697491a44181c2263431818398054)
              (.leaf 0x30202ef12dc02d492b59289725b223ca21f420e21f601ed81cb61b671830172f164c153d146e12f311d01079102b0f440d890c44094408000503042902de013f 0xc3e87ae86863d76183e1c767e3e84868337047da67fde0b86468243434585843034ec859e0c1acb1dbf068b41ef050f0e4f409f411b4d1f42430d37054341a2181818441818181841c2d80708236147e7ce6e505050a36505f0079f1687e680e616ce20f6040682371c04b683861830855e08ce11761c96175e813e800684867efe80468106a08792b2ea0a98c64c84483050c3430307300a1ecf8923867188d19f3b839f82bd83ab818ba15ba697853f81ff8275a0d98177828c7f9f4587998133c1520e84c386858d5ba071a0019fdfa0a287bbf91f8fa19ba6a0c19f4ba821e2aaa63190d1120c1430d0c0c1497782c4eecf67c22fc5d3c8afca15c529c1d0c14194c234d02dc5415bc1cfc1d5c0c5d025d0f8f05b50c7d060cfc7cfefd000d038ce045dc342e680d3e920a18099cf507c9410d25066c63fc3d3c58bc65318c868890607118686060a4bbc1735802414fa5d0c7d0cdcfc7fc8e045dc261ef1025cfdbc0c5c1d5c15ec15bd02dcf9dc234c140c194c5e0d14c886889cd099886cc860d9ce060b07f0222c2b198f3fc735434343238f0c6b13a708bf1c7f43373f1f3fbf9a3f6f0317057b056f3e7708d306534c63552f3441a247321831d729182c1fc074948c49ec733d037d021cfd8d318c9188886888689199868886448c5990708e0a20262857200b1d5b04c7198f16fb40fb3eb343373f1f3fbf389a4c633ee2352f1241e24218226731a1a18262a241c2a1bc0a8c8f3f4342b7751c661c2a2a1c62a2ba050fbec52ec258d0adc1460fcf6ad0fbc253c2cdc0c5c42acf8fcf6dcff2c13ad04dc26a4e4fa5cfd8cfc7d000d038ce094a7c9410cc5318c86889060a18686060a47cb601820d38a4f9f99a1e390eb83a19003a0b99f4ba0c19f8fa0719c4d121ab0c1218eb0f288c318ce960d703a437b28cb223f3f9f052ddb1bcf0ce3079f600f2716eb76429b4187065309ff0757055f03173f6f409709050308d3433342b70d15a1314d3e973f63431f418343373f1f3fbf400340e33811770d0b09879a1d21f25043294c6321a224181c461a1818291f2d806493da0ab8991a05b9f3ba631b1220c220d120e10f110c9a10d0c0c1d1520ed04c43cb60408b0f47400f43e33f1f27121821826244222244421a72fd07082de0c7e0af6062e812e0a7f7e8006713498c64e630344a2488448888e92785380d90f2d80a96d003cfc7cf97c9c4860860989108889110954e301b236f851d875387a39879a007a1f183cda15b829f739c9f8f86a001a0719c4d5e11a1912310c890d10c20e241e14e038416f063f057b03174097400f12533f1f4003389a4c632343181a25121a2181f493c29c06883de1b667dd61208ce240648461a6e08869a3e7d57f30a2a627d2fe498c64e688304c30c343030525de0b9e84958e0e2b8e1e501655f0c2343e3f13f1f3ee73eab4c6327121826224224422181c1838c06886de0f367c867e860b1c938e04b6838630147e130e24067c5e268e08867efe89b68107daf2124a7d2e98c64c84483050c343030525de0b1293128b1fbf0d8f7641ef151b068b04bf42af3fb342638e05cb4c631b461a31b62c291c2b3e1fa05cdd70917079f08bf46df0ffb079b08a73e6b05d407a7023f0d4741c342fb1842af3dff0e67056b0aeb0e1318fb0283431f3f63411b729678027f5a7e3ee73e533eab0dbf069702a31e3f0341f30940ff405be5714c631a4418286731818398048cdb409b0d730cb71d0b196b0f0b402741f31e7e5a78721b474c63471e382231b1e2f3f3e3a783c064b958ead82bd8ddfa1478923888f99d99f3b8281ef853f81ff85b38cff825588a9a0d9868799de029d840bc15201a789e79f8f9f55a0418f7590df8545bf7516852381419f639f419fbb8c8aeeb4cf2013a02da63190d220c143398c0c1cc0266c21be0e7e7e960bd4102e62348e32444a323034443c863685700f10d2c78ccc92cfaec180c3eed009d016cfb1d01dd064c291c14ecc479c6c894651060888790790ae01c387886f8617839f9fa58295d386959f219faf849fbb9f419f3990df9f8fd20355a041a631911318a310e0d10c1430d120d96783843e738ab1e333ebb06bf3f773e833ec7407741933e433e9b0d2b421911c37224421c6661c42ea064))))
        (.node
          (.node
            (.node
              (.leaf 0x3243301c2f182da22ce62c682bd52af52a56299c28e6260022d71ede1e2a1c1e1b27198416bc147211ab10e40f410da50c970bb009ac0891076e04fe042201eb 0x40ef0540bb0910df056f0c2f073f057b07573f4b40971950433f1f40e3bc0ae7032ba4110d7f1d089b400306ab3f77b421510b50b72545e52921a44181c4421a181839805493f5f18273ec3363f773e8321a35666222242446242666246237642c4281de09cc4fc338c2c8ca34c9dcd040d12fcbeed064cfc7cfa2c0d3e081cfc30bdd85060711111110c511c508695c6306f02124225cfd4cd86d99891868998cd8918869908a90a0778213fdf13fb0c8f1b3838729381981b804498e369654ee7eee305e787852367878394099a567f3687c67eee7d0680ee83264346a3830444444888844307180d143cff2d046d318c48a06986060a1070878b601624236942434d1f3eab4c6334418444418441818282f805880d940dcd090d020f75318c610c5060a0710a0a0be0143627c32fbb21030ce310df073f057b075782a41eeb3e8b4f2b3fcb03df0a7f19ff28f704eb41b305089b0ae70d0b40e340030d0f77f23f1f11090b10ff4183431f3e97504350b7bd3f773ec741931d4c6321a44182861a1818292ef05492388d19f3b9f13953f95d18587839f82bd83ab85939fcd8799d20f758d818b1787a78c7f9fe582a821ea9fbb9f63a03ba0c99f4b887f84859f8f9199f9066587bba001a0718d5b868584c3de06dca85b8573844d848ca63190d220c0e230d0c0c1497782c5e1d0ccd02dc6f3c5cbcf68cf89c4eeca9fcae8c2c3cd77ca59ce0dc12fc374c437c30bc15ec27fc1d5c157c2c9c848d003c660c627c42bc34ac926d80143c3c9d0a6d410f44fddcfa0cfb1d01dd064d060c43fc242cfc7c8ccc332c3ddd000d038c6adc342ef026d542dc2b9c226c1455318c8691060711869c460a4bbc1625ae74faac1446c542dc869106060618686060a4bbc17243db10dbea638172d070c24144a3c598c119c28fc261d0a0cf8bc0cbc25ac110d136d020d410f24fddcfa0d01dd064cfa5c242d318c990c5060a18910a0a4bbc15204585eba0f792178d87a1399fbb9f4190d18a321221bb2142160d0d15e0366c3e5b090f3efb400f144b1c9b068b408b16bf3e973f633ee704430f4f032f098704674c632332218262264262222253c4b2ac070f9f0dd3408711a30653057b031740970517670a5744bf05033e7742b70f3303ff861923a409d391411b087f03df0a7f03fb41b302ef09032b3840e33fbfb42d3f1f4337494d504350b7a1bd4c6321a224182861a18183980508d3d021c53dc302c445c282c187d058d044c374c41fdd90c2d34bd0cdcfc7c0bbd06cc0fec274e9069ec648e180ffcf9dc140c258d318c51990864d08889110986cc986c6d1e072022214d9b0d6d839f818b9fa5828dfb93b9975d9fa18311a17f889d8c2f9f21a1479faf8afb8a2f89d1a0e19fd98c2157848133c3415201a79f4586a821a85bccdaa29f8f9fdfa0019c4d019592a090d1120c0e230d0c0c1cc02a6041cf3f9b3f1f6356186642222222244224182c1e1e2a8084810e191e1d4e897e0ca60a06aa0ade812e335659867e6687c67ebf02866e7e3f68800681c671344e64ccca248484c4308585f00c14ae89760a0ade122227462a0a1e8236a087fb1b5272866e7e3f687f7e800681c671340656326a43444830388c343030905b00b9f938af98841a0a584cd1f33872784cd8669939930e290a211220c1a94141495783a400f18c7408b06bfa142fb3fb341c3222624426651218218466438c06481b3efb428f2263185309ff3f433fdb325b18c7185f3e9b3e433f5f3f1f3fbf4003389a032b050f42af1842fb41c34c63273261c52144224418442828292af074ade89769adf1c44867e3f68713406560a1e85f6838646863038a428c48830709255e0c90add6428ed122d003d0f8c0c5cff2da4fc7d318c9c488909198918889108870a868b601e3e2d381d0fcc610abc242d9c1441fc15dc3bfc20cdd903bd07bc0ffc47fe90274ca1ec5424ec731d04dc908c6434dd090d347cfaad410f95d644850cdcfc7c75318c8688906060618686060e6016282c4a4d10fc171c0bbd318d0d864b550b8892878e90b90e8e9701d20e78487ff86e983cd850582c4a19b9f8fa68fa1219f73a09b81778e63943d84e9c10c9181ffbb300419877f82bb883fa0f7d2069ba63191a09112310c118c920e0c141496783a40730d833b3b3f4341cf050fff17ef05c342b7853f1f4d1f42433ee741371cc7093b8203ff60057741efa40d372341222462182319241c181a6292cf078)
              (.leaf 0x368535cb3366320c311630762f082dcd2c762920285d27ac24fe23ce214f1ee51e621bd71992180f150a120610ae0ea00da80c7e0a4e08c806df0391028d018a 0x1281959c20719fdfa03f93993120d89221320c10d1c6030725c341c326c8cac57dc517c4e8ef1038d046cfaac212c57bca2cc3e1c2e1d022cff3c2e2c7c8e384c9d003d0f8c0f0d070c31410d00cd01fc18fc7c1c4c3cdc9cd4c988655868699070be0173eab8e02673f5f41c30c05411b0bcb055f403341ab0d407f063f1f07130f3759273182621e61a1835398050fb9c308cfaac15410d01fc18fc7d318c9cc98988609088860860e0a4b3c1b314099d01fc189cc9986c4909060860e0a4b3c193f6f110909873840e3400305155137f20713190be304af022f643e9750431c41ab4d21a18182861a1818292ef0549a16116e0abe7b9e1a6e18467d56a0863883560c7e3e0e2698c6326a64c4844c8443050f05500c1003c157d022c1418fc7c1c4c3544dd06ad410fc8442f8c12bd90fa5d1486086060a18686061074b4b281934f3fcb51676040871c7f0743241f13230fa317830653079b3e7740b751630bcb16b3056f057b0757031740970509871177108f088f40e30c231c4033431f022f0dc70643373f1f071309513741ab5043f20d0be304af643e97414c632182181828241a181841d2d2ca068856ea28ea29e0ca26e4e244c48384884444888434545d40e16bf0db39a1c4033063f1f071318652446422263b8040f89cd7ecbc8cf90c326d342d0f8c148c2a0d09cdd814263b50096c4c6cf94d0bcc172c150c57dc517c0f0fc021fd098d070c306034261c223d000ed065410c7100cd06ad9008bc2f8cd49906060a18686060a4bbc152f5c494d053cf9bd02cd395c7100ccfa5d9012bcf94c8cc894c8a918690888908875cb0af01e21a1a17593c587cf94bb9f1384658ba39ff59f7da10591319fa185e58b9183cd848782b783ab8e20d59f4b9fb1b21e41da200188bb868584c39f2987a788e1a6318e2a10c98d151a8e2b971c1f0e603642ae4806474e3d8683460e9e3f7e0e3e1e4e120a450e155659363cce85e60dfe0f7e7c367ca640a26e86aea0863883567d2e8306c8045e17c681c6111e521a161a4c8303034cc343030525de0b1048c919d00acf9bc64c70715da0ba80e2091951383298b71981d90ab8b59920191d382bd8f619fb7a1e58e20199f4ba0c1b2011786e38257a07184478847868584c3a89ba0d59f299f0da0a383df8433a63190faa3a0a130d310c30d9d8d50cd0384a4c715ce7fc40ac1fbc119c392d027c147efc4a2c363dd903bc34172e38096fc1098d070d0abcfdfc12fc110cf94cfaad410c7106ad9012bc75318c990606060618686060a4bbc17360fb9860381979093829f4b8221c702e59fbf9f29a821a0d58e06c7849f55b20ca6319320c0c0c0c30d0c0c20e977830733d273cfc9c374c97fc893c18fc47ecfbed0dbc38ac704c432c749c40bc7106acfa5cfd8d9008bc2f8cf94c5d6c110c3d3c12fd0abd070d098c096c0f0e38150c52fc172dd909cc363c4a2c3bec1c7c660d318c8dd4c606c6c69c651460bbc17374c40acbbcc893cf70d07ec0e3c375c916c5acc243c47ecb46cfdbd350c43cc2f4c119c22ec392d027c1500ccfa5c12bc5d6c110c3d3c12fd0abd070d098fc0096e38172cfdfcf94cfaad91410d06ac7045318c990606060618698860a4bbc172b1c28fd0a0cf8bc1500cd06ac08bc371d0abc096f50faad9034150c172c868606060d58698861074bbc183614cf10931ff3402b40b343e3050e2b102f251f50431c40333e97431f04af3e53175b04433fb3f0025bd48e3eab640905434c6321a1818183561a4221841d2ef064ac716b311fb403341ab022f0dc742af054305cb2951e352e5191853f2b8050800cb79ea5008c140dcc24f94d090cfaac7907cc45449d42dd318c691060a18686060e601228fc800c374c660c4a2c627c172e38b08d0abd07bc308c12fc242c43fc399c15ad410c79090cf94cfb9c6d1cfa0c144c0dcc25acfaad07cd318c6cc5060a189106060a4bbc1620030c73a14023050c6341ef8e02cf3fb33f7f5043fd1e42433e531b473eab41f350b7094c631a224182861a181839804c9f9a06b9081fa8711851f9f17900182e5825f8221a1219f29a1578c47214dbb06c79f558945a0f79fd9a821a6318d21120c0c1a921220c0c14af94c0386c4683ee51a62ece1ba60ca6897e7cee0a21be0ade0e7e5dbe0af642467e96812e121afe1e6607fe32470548360613a65a07be113681c6800768814e33fe095607f606e6836605de826e1a0d567e3e6a727d8e7eeeaaa216a086a16fea98c6434883050c343030730099bde851e8176327eee7d064346accc84484834484ccc488446ec8483c8503bc14909ac139d072d34bd01dd064cfc7c0fec12aca83c0ffd8e8d891060990f4b3c123ec3fd3f5f04e742430521089b0ae740e3400325504350b7510b3f773e833f1f06ab292de94921a44181c461a1818398050))
            (.node
              (.leaf 0x30462f422daf2c6b2bbf2af328ba263f24cb21ec20fa1ed41e2a1dbb1cf81aba18ca16e415211253119810510e860e270c6d0af608a7080d052203a802ee0167 0x252d068c0e3c4d6c6b7cfb8c7098908cc90989098879098cc618618c6cf07f0252031935d85cd86ed852d9f7182a0f59f498d1f9d9fab9f51a03fd901ab8265b2032dfb201f82718caaa3949b8c0c2499660284e784a583e38284a0659320d7a01981a182718cb18a59a631aa2aa3b8d0d220c10f20e990d315503a4db81d381158d20d20d20d20d20d20d20e8da15c03a4e789438931a065a0d7a631958db914114128e9411415144032498c5f6c08ac41fc2c1c2bfc41dd03bd046d1aad07bc221fd942cd414c390c17580d2c132c0d5ec8fd5cfcecfaac7907cd410d032c98f8ad06bc85318c6c6060a18686060e60123f7884d84f99f99a1a18aa39f358631857f82b98747a14da077a355a0f782882781759f4b848ca82191131f15a0d78f1f9d9fab9f5181ab826581a5a96b1f55a0f9a0658e8d8c0c20e30d0c0c1cc02648a53a63b84e1847f9fa18213a02da0659120d79f4ba18f885f8733a6319158d0c0d398c0c0d398c0c150cd0cc03e434328df3ef71e7f164f2a471b2f090f43048b0f17046b053f411b0d18d309c3142f3f4302a30427e084e4f440ff405b9e4ccf5043222641af1e3f573ea3b20247035704cb034b52d63eab41f340cb151b181841c61a1818282f80548c0caf6c5ecc2e6d032d06bd016d039d318caca887c48a0d24a86dca201623032bdb21b309cf23bf19a3413f11cb217f1ac320ef1e3f3b3f57034b52d640e708ff1a37192b409f0f1729331be34c63322e1c445744182a1d166531851b2818281ac094e3c765fa9009c690690690690dd0f0744fc6c7f01b2667b20e298c20e0cb8c0c1cc0224ccf643eab0e4312f341f3051cad1a18182861a181839804896dc387c853d073c3ffd002c088c280d046c221c0f9c3a1fd8174c68faac69ac219c2d2c255cf86cf94d008c32bcb8bc1f6d04dc14b5747106aea5318c8686060a18686060e6013241a3cfbdd0adc148cbc3544dc74088c658d046c221c0f9c3a1fd8f94d333c174c196cfa8cfd5cfcec6885410c7106ae9564a486860607118686060e60142b9725b74343297b0e1f068f050fff12af3ed35043203e5309573e73419b0a031963022322874c636236318231422261a18181a26231a1f61e2c1e809c8616139e83ae1d6624ee1abe8346839e3880668356407ca67c36828e12ae7f5e1556450e98c6cac6c4462844303434c343045c38450510111efb9fd18487ffa15b8292f1930f971b86918a618689db820b849b9f79a179a0198d1f9d9fab9f5184bf82e9901f0d844384ab8cb1811184fda08dfb289b8881f39f29a6678aa68e0ea0d5cca82190c10c0c0e230d0c0c1cc02a432f12773ef73f3f203e1b618618511e3b1783c3c1b805886ee3e167e0e7fe6139e245e20ae32de7fde7de698c66448583443030434cc30c63a450450334dc119074cd80c395cf7dc45ecffbd0a1d0adc3c7cb88cff7cb54c6ddd015c70f86c619c088d44dd06acfbccd89cd9d5098a8719864604a89287a01e2179a131861111211c9ee81674e22761c9617a680067ebe117680460f4f1c04b6a3067ca685e7e084c68386187f660aa0863883570a72124343030388c43030307300a9137d75046d0bcc1bfc138c1efc293c223d038cfaac255cf86cf94c810d5d410c7106ac9914c606998860a0a0be015215b8ad59fc782cfa1e7948284883dd202338bad9f73a08d9f55888d874b85e9869f85f59bcba04fa0018b0186879b83899f8f83203fa8218e2019a0d5be989398c0c1430d0c0c1cc0267ebf1c04b6838646a430344e2430430905f00b10bad0d0cf09c6fdcbaecdfeca76c363cfd0d0a3cfe6c7a8c90ec096c0f0d070c610abc894d44dcbcec916cfa6cf90c7100cd06ad01fc18fc7c1c4c3cdc5d6cbcfc619e920869ec648d2208d0d4d947586910e07146ca06060e0606f026317f0b2344bb185f032bbc108fb40503c35137102f0950431c41ab25407f0607130f377127318182861a1818438c050947d460e3b50faad318c606110c51111060611060be018215b8ad59fc7a1e7812d9f739f5586d9cd02cf82a8218e2019a0d5a03f831f8f8389879bb49398c0c10f30d0c0c21c602a408b400f0c23175b3ee73eab05090d50431c41ab19407f063f1f07130f37654c63273182621e61a1818438c054)
              (.leaf 0x34b032c23263311a2ef22d782bce28db281b25fa2549248e210620881f411dd61c7b1b20186d175614ad1339116a10690f390dc10cba0a93097006a6042a02a1 0xd8445c187cfadc3eec34cc2410ad06bcf8acfa4cfe1cfa5d0c7c2a6c4f6c14dd0cdd8af10b8cff2c15000ce0353fc901fd318d8c786dd8691064a0bbc13225bbb7c5a760d9f0d1c7812453cff2d0f2c143c0f7cfa5c353cfefd000fb101fcfc7fc8e0f8ac10ad318d8f1d8691064a120abc12273cfbad0c2c14253c321c50ac406c643d137c08bc423c0d0d00cc702445dc13cd0c7c34646a2c0f7c75a4084d038cfaadb62506bcfa4d032ea5318c6060a18686060e601024ab145f26130b8b24bf269f43cb3f9b41eb263e933e2b3fbf0213042b0a3303df4a52624224223a3f54c1c1c1ae06895016c440c457cff2c134c77c8143e69020d07ad032c98fa4cf8ad06bd000c10ac0f7c13cc63fd318cc651060647c7070a520abc16217b8edb8f3fa1e382878784f788559f1fa8799fe58881897dc3217d826982878727cd1f8fa04184a0f591214f931f499f15a0d7a001a0718109821585199f9181ef8d45906384cd8886ae9f55b0bea065cea6318c0c1430d0c0c1417c02442f90318b7d9f59aa9439940d140c8940d2d0d141d0c403c406d0bdd0f1c381c420d052d0f2cfe6c143c393e69008c38ac0d0d00cc7088fa4cf8ad06bcfefd000d038c084c10acfc8c0f7c6a2c266cc78c6115d88611060a124abc183880468106130e0656800698c683030308ae5a6750081046c261cf9cc14faad45032e346060a18686061a0ae012374cf9dce91d0e0d0decb05ca32c660c1c7c16bdd90a6c5a4cff2c9a2c198f8103fd016c2414440c4bec457e18fe7cfafc134c443ddfc8342c45dcfd8c6486f268fc7d020c95410d07ac890a7c98fa4cf8ad06bda4fefd000d038c084c10acfaad35032e25318c6060a18691061a0ae0123fcb60094ff24c6315a3c1b21f2d803483460e3e1e4e7f960a83d6447d26835e8006042608567e3fe498c66c3630323e8583c636854c5500c90d0c921c79fc573d0fbd068c3c3c52bc42ac88fa4d06bd038c084c10acfc7e68d86c6064acb078c864b98aa01821f78855a02d9fe582827584d9a09ba821a0f5911f49a0d79f8ff926319b0d8c0e9a1113221320eab16e03440df0427e0405b40274d2f03ff8641eb22429f263e2b3f1f41b309b30ed703fb6291f34222642224f2cf05081be084fc080b6804e0a10fe1dae13668366a3f60d7e1afe1e670c29668236a08683d644853e4c7d267c56835f687f7e800681c6042608561466627e3f3481061aa27d566a8196e21298c6303050c34883050905700a102ec37bd470d002d410cfc7c0d3d8c518608890cd088891109090689995d11e07202725260c3e20fe1066878e9a5e13a613660d7e183e23fe069e1e6604cf0c8236452e1ac609e61ade83d6444c7d267c56835e7f7e81c60426085614667e3f3481060a927d565a8196d298c6303050c3488307a565700a1044e4e804627ee3d76183e105609e6195e0a04ce2966833622388a80067d56528196ca4aa63050c348830d0570091002c9efd802c8cfe6ef01c4d008c241488fa4cf8ad06bcfefd000d038c084c10ac7100cc0d0c423c619c099cc78c6115d88611060f147cae0193a0ed87f36069e826e7b867f7e8006833604ceaa444448448843e56a3763380c1a136612447d26835e7f7e800681c6042608561466068663c63032ec4308830303236585700e1213660a2209e68236447d26835e6a7f7e800681c60426085614667d563281962a0686aaa63050c34883090505700a109ac7c8c1c7c4d6cfbdd002d0fbc7100cd860cc618618889910990898d58b701d21a18c8181e187038841a0a5a1e59fcd8284a784cf86438a15880da06591131f499f15a0d79fdf810982158e201981a188478279811788bb8f161a310c220c0c391f95c02e74309cf1aaf603eeb430b3fbf3eb316fb4c6362182c33221e2431926732182c6228288084f9ac804cf9dc374d068c9f3c898c4e5c660c1c7c741c3c9dd90a6cfbecfe6c704c732c8e2d04dcf70d07ec8898fa4cf8ad06bcfefd000d038c084c10ac7100cc0d0cfd8c13cc08bd318cc78c6115d8861106064607ca0ae01c3c9d068cfe6cbe3c261cfbed046c704c552c920c8e2d137d002c461c0d0d00cc70138c1efc219d442cf86c8088fa4cf8ad06bc84fefd000d038c084c10acfaac15032d05318c606146d8686060e6011355e35c62abe3cd64d5e0a82361d0fec1ed64072c8810606af6480fea0868196444c7d267a3a98c6303050c6e3030730081c6b0f5f434f1fb71457284f07c73f2b11050def12270941eb22429f263e933e2b41af3f57035704cb40330343640957203e1b0f6bf6419b04e319634083407f40cb14b302234c6331918242529371818492cf058)))
          (.node
            (.node
              (.leaf 0x3e1c3c003ad03a0938e136ce35e433d432f92e632d062c242a24285b275425c222e420551f381c0a1b07194116cc148312bf124110960df40a4b0766054502dd 0xb8702f70bd73fcb0fbf1feb41933f770508bb0dc33deb402b3e6f09967e78083740ff405b50433f873f5b406b6d40cb13cbc03eab198d114c63418181818673183a804480f40d70bd7023f0d470c1843573f87406b40cbc09e40ff78965342662a673182736382ce058a5461886ae0aa08681972c7d56308303088844c4a6905f00a98460b26a5467ebe7eeea08684867dce8196f004ff2c7d5698c6386a3088844c4a6905f00a1430c22ec41bc0bdc17ecff2df820dc1a5d016c15064cfa0cf7fc4bcc6d1c0f5cfc0d410cfe1cfd6d01ad75090d032c4f2f00faac25f5318dd06060606186860ea01220030467087b4023406b4243c03eab4c63444181818184418191f2f8058c573ddf022b067304e741933dff0c73d603d7408312d3409f40230b57f4424341cb09053d103f0407025f407f3f571a5043a6406b75554c6318181818637183a804085e7a807ae84c6187f6686ae0bde80d680fe3430c543270385f60813898b6582639c258a91873f9ff98296df83ad8ca38d9391858fe988678d7b8897a1a185c182c98a818c8b8c23929b9efb84924b82458363968384cba0a99fef868523841b8f838315f2202da01188827d8a0d81fb82178f65a0c99f639effa255eb028b844581eb9f818a949fada009a0358d1f9d9fab9f51a03f812f827b82039aa6b6a821a6318c0c0c0c211b8c1617e0264eecfeecf66c6d6c375d0d9fe0fe1cfd6d064d318c745989891087188894490910998860618790b8706f02b3e6f2c53038f1a444241a221a46441e41a184286181e2e2e2e2e4c0a8fbf23e3063b10eb1917434309a708ff073b3f873f5b40133f3b3ea3407f025f04f703d70517d63ec741931ecb03f704fb1b31461a1c23718191f1c4d6f1a8070c8b81c7a1a1862b839d9eef8339a04fa009d30d1faba03f812f827b8203881f828beb1f63a0c981fb8a0d827d8d9ab0d0c2118f8ca0d97c02c41ab4083479b051e270d406b407f21395950434c631c181818184237184c2dc0548ac1e9c096d070d0d5c14315cf77f00265e9901ac68fd5d01fc097c101c40fd027c1b6c17ec8dc618686108c7c6506cbe01729672de34c9b15d720ef17d71b972bab1d231f07e4022b02f702032f0f239341933e8341ab3f873f5b406b1a3f57407f025f0407103f409f219f270f06db087b05fb13cbc0298740e7073b0c574c635731b1a1c231f1941b6928f05c8686321621d605ee0a0e76047e7bbe2796132e09f607ee085e7d068106a096106f089880b63880467f0e7eb680274c80d6347e7680fe04be09ee080e207e2a5a9aa08698c63830303030846e3038705b80b9b4b14c304c70c2f2713150f419f3f773e83096b237352a21a1a61e1a4671d1a681ca07490dd07dca59cf7fc1e2c752c08fd039c575c83bc543c5f5d067cf77c0bdc38ec265dc809fd69020c20dc65ae113391016c7279008c15483aac55ec29dd014cf80fe0fe1cfd6d004e9901ac68fd5d01fc097c101c40fc35318c6188606108c7c646d074b6c1723cd833984cb9fef82a0358d203f8203853ba90d0c30d0c2118f8ca0d8e96d8304560f4e83868f3689568356246618ae2b2e80d67eae80fe04be14ee2af61d56a4813e0db61e1610f698c63430c34308463e328363a9851e0d19df3e271137157b0d6f3e033dab1947111b0e9705fb099309fb12d3409f402306df06331c4083050d0be708b32640cbf83f873f5ba6406b1a3ea3407f025f04074c631918621818631f191f2f8054d9784279fe79fc7817b862b84d3847fa0119fa1828dfa053da0e5a00382eb2901a584459fc39fada0359fab9f51a03f812f827b91130459d90123826590c8c310c0c318f8c8f97c02c4886782fd86938b4784fda04f9f03a01186a0359fab9f51a03f812fa065845982658282038d0445a96b263190c8c310c0c2118f8c8f97c02e7fbe45e631a6527070709a96703700890b3c5c3c498cfccd041c08acd29c317c65dc213cfd0cff7c23fd07ac890a7c98f8ac95060919111879068619060b0a9c658e06e02424571ac33f8b1b2f17c3046b0f431be3048b1a5f10cf09a718d308ff142f3f430427e0e4405b406b3f573ea3407f025f04f7040740cb2241af08b30be7b2024703d7088b034b524c63219282842341b191f2f8050be18d2f9133847f982f823582459fa1826381c78213f002658de985f38459850fa1499f99a1aba1a18141841ba63b83318227c2267207f1a02da01382eb29028b81eb9f81a0418175b20203827b812fa03f9f519fab9f5588854d86a781a39fb19f4ba821a009a03590a6318c0c1430d0c1c97782044fcf8cd025d0d0cf9ac4f1c318c15cd0a6d03bc6d9c24132c477c22cc287d0a7d0d5c15410cfe1d004d01acfa5cfd8cfcecfd5cfa8d01fc097c13dd900bac1b2cfc0c0f5c145c33dc399c0d2d4b59318cac6060618cd06064a0bbc1534be1a4e19672036ce8686121609f60bde07ee7f0e802680d67d2e7ec6068e1a9e15367eae80fe04be09ee080ec805d60d960a2e0696a5ac98c63c3a503263832505de091e26227e1bae812e7fe67e8631a6278e7a4636ce0996048f6423be1166143e853e447f0e80d67d2e7ec61a9e15367e767eae7d4680fe04be09eec80d9698c6e3450c30668c432503630d03d80d137b070f3e271117061f41633eb70fbb0b3703df41b3400f03173db70542e33fcb0935380f77f2bc9a623f1f4337407f44db29053713dbec41f34003b45043f83f87a6406b3e97431f03470d4f0a9b114c63181819761a18392ef044)
              (.leaf 0x292227fb257723a922cb218b1ff91f671ec91e5e1ca419bc180f155012c811d5112e0ffd0f3b0eb90de40cba0afe0a070956083b07b8067905f3042b034401b5 0x21458a278247897f9fa1869f8105843d9fcba0358135a03f9f8fa09f210c12213a2c95d0266c78dbd9fcd92c58c9f845d83d3ea1fefa7e78c81e1874b89b38319cc0101828bd7814b8105843d84c9829983c9a04f889fcb9fc3812181358ea035a17dac012bc61081eba6318e0c0dab0d0c0c9c78227bbe207e080e099e540a12222916417640de09f7814c048604d63280d63004af1807ae132610f60cf6052e3a2f5e0bf6303646c3430328716089ff3952f8aa79f059fcb8299814b8e8b0c0e89e0d9a48c8f0f0fd03240786eb9fa1841996c99f3b9fc3a035a1578c03a9827d905da631b19390d0c228b0e0e240f8fc8307df619ce159e540a40de13560406121536068e099e7ec67d2e80467f2e048604d61a80d630b007ae98c6ae56ac54326718071fa184d18ab9a035827d8c950cae8db94c01c5407860c66045e068e153665063a5032505de079108c19bd000cfe5dc715cf60083f9b0213042b3e2b415f05087f41c342fb42af093138032b9a623f1f407f4023e1ec41f340033fbf3dc9406be9504318182861a183a8038fbb238b33cb350b3fdf2347099b073b3de34343244b108302670b8b11b3448b3eef414b3f873f5b4013b441f323ab13db0537407f433748d8629abc42af41c3087f06ab4023ec406b40030b1b145f13a34c63181829252e2541f2f80488d1a8b1a1f982b782158c23a04b8281fd827d8b778aa821a071a0f9a03f9f8fb14d1c2011f62035f0e0a0019a8c0c0d330d0c1d401e61f3fe7172b42e30c8f247b08cb3f3f4f2b41d70ed702130a3341af3e9305093f873fbf41f313db0537407f43373f1f629abc1938d5413716ef03fb0d04fb114023ec406bdd400340e3b431bd504318181a661a18239e040a07428f3e27061f0ba70f9f3f331da7199f3db7193f3fcb51fb064303ff0c8f247b42b7f8a6b440e341f3d1407f3f1f04879a38413716ef04fb03fb4023ec406b40034c631a18621913362a271962f8058851614aea3f6897e24e7687f7e80fe7e3e06563652e48c44c4443ea5f00a112fd0adc8b6cf97cf8ad59870cccca8e18a8b201325ce7c5681160a2283e680fe7e3e90c53412708047d880d78a800630c36248c3430323e5f00a109a1e5849fdfa03f9f8f819598c3212892123113111cf02a7f970c229e80fe98c62785ae3667180611b743e30d400341f3407f3f1f9a3873186425124246462239e05499cff2cfd7c0c5c10ac611d01ad000d07cd01fcfc7d8a68e1318cc60a44868699587cbe0132b9d458cfd7c15bc1e6c611d025c1424444c6f01032d090d038d07cc14dec501fcfc7d8a68e1008fb101ad000dc6186dd86860647cbe013203ba1e5a9459fdfa001a0f9a03f9f8fcd0195b98c30d892111323111cf02a44157d01fd0cdcfc7d218950d10907064c68a5ce2014285fa861838bbf3c04828cb11f8f8f0ee021219f559ca035d6c68c0c0c0c30d0c1d402052a30c40cb57181a271218218482f8050a116e0abe18461aa08680d684867dce8197807d56866e3c7e3e90c498c668830304cc4885271e091f098292ba21220c22990c0d3b9417403250588bfa15b8d0582bb82c98731a1b7843da04f9f0389739fc3a035a1219f73a065e020459f2f88378edf92a9221220c22990c0d3b9417403442b715ab3f8f1daf0db3059f3e833f1f4c6371e32222222442243bc04c856e2b567f1e0b3e2d7e1846a5462eb629568356806638a08680d684867dce8197807d5698c638a6304cc4c430523e5f00a913b063b52a307a7025b41c3175b44ab08bb05fb046706db194023051550433f873f5b406b7140cbc03eab1d9141818181861a183a8044))
            (.node
              (.leaf 0x2f8c2de12c752bc22a7e295c2889275725c0249b22f12093202d1e941d1c1b69192316e8155613d111980efa0e5c0db60d2c0c690baa094c088a051801d90110 0xf8e861e294e44ee39961c0e242681967c167f2e826e0b6e0de685f6b004af181fafe00f260a66223698c63485c68834c430a85fe099846068624267d2686ae835683de0a0cf6804612527c167f2e826e0b6e0de73a063698c6aec434cc5430325fe0894409bd09cd04dc16dc1bcc0c6dd88861890a4a8bfc10247c080d01cd06acf7fc142bacfd8cfe5d04dc56ec16dc3dbe54840c6d318d5d886998e86460bbc1134340734927333e93429f3f97413715bb05b70f6f06f391031b1a7621a6243a196b29c04c804613261536120a5a9aa280d6a0867f2f223050c34303271e0710182658887a1ab83399fefa2678203cc0267812f8d1fcba0358135a631abb0e3228f8c9c781e70f258f1fcf052f431f3fcb4023050fbf0d284b402b4273153e0b3f97024345112549406b8950434c63182862181819738804087f9f139e9f6795094782990b8339845d9fcbfc5340a035a015a92b10f8a2140ca19c40267c1e3c2e1d863dc6729f9e18761cce04067f2e0486fa80d63dce1076835609f6813e0f2611760ce698c6a4a303e28838832867100a14f5968b92319f0396098b779fe581019dc98ee5890d8b8781a18479850f890988879fa1a1ab9fcb9fc3a0358121813586d19ca139a015a0a794259571841da631a8b30e28b10c0c0c9c78267bfe0e567c56aecccc6679405928f2a213f05b3417b0c2304fb419340773e833dff0503474023093f9771406b310d11357550434c63181e22421818197388048ef73fcb423304eb09ab02ef2504f308f308b3429f41eb02432d242b4023406b3f974c635576264422422819338c050827e219e26be20b69f9e23be11e6116686ae2576135609f78005de420cf60f26813e0486d280d6520a98c6aec434844845032867100a1fb19e799065909bb98ab987619cf7950f894781978339843d83c988018101a263827d9fbb9effa25583678ae194e99f499f739fcb9fc38121b2a03592a631abb0c9b31140cb9c4022434f237f10db3fcf13d73e073fc344c721cf026f3ebb06033db7190544c305b30d1507cb6248037b3f1f4337407f50433f973f870243026b61406b2521651b182861a181938f040997c21dcfd0c628c170ca51d0adc15131c157c082cf97cf8ad022d01fc780dec1f2d0598889864486860a0a06064cb0a601e31467fce10ee30260a067cee816e7c167f2e3c7e3e06f60f9681167c5604163aee0abe82c30483a24347063a58585300c9393181313f33e773e2744c7072b137b020b0683051efb1109ff3ecf2a3e0b3f97f8a60243026b55407f1e3f1f037b480487078709621519406b5950431b182861a18194f2c8048855cb1acab2cf7dd0d0c1c3cb8ec4f5c3a0c703c41ccb68c918d065cf81d131c09bc570cd13c25410cf82cfe1d004d01ac090c368d01fc78fc7c0ded21881f2d0c7d060c572c7bed1c6069888868a4a160a7c1528ab0508b7407f3f1f07cb47622266424b2ff03ca31c76bc308cfe5d25318dd8888908888888f20113fdf193f06eb026b73838191f382929f040897e80469f8f94052e7d2e7f2e80d604d6e70a2543271e06112ef2829cc17c885410d01ac09ad04606d58686064e3c0f287f113f0b0f0dcb123f080f0b9320471ad33fdf44bb0fd73ad70f6f16c315bb3dc341fb05193f87406b026b0da31842fb0c588c0b1b48d86207cb0787065ff206ab4761d5421a181938f044a84c5d054c14d501ad01fd201e1d1d875508686065ce20123fa73f0b274341570c673bab0fc325cb244f2d7b233741730877128b1107069f3eeb05265f105b143f0acf2a123f2297080f15733f430d3f87026b0da331406b42af0c41c34263025703d716370753407f3f1f486207cb0787065ff21106ab8c5842fb184761d5421a184573880488686274e2416739682ae3c6e2a6627f61b967df6420e44fe2b662096518e2a3e56de0a7f0e802604861884c607ae2c6e90090e1a7b56093e2ae6101e247e7e86120f96c47e3e80fe0ea71804aeb085f6855e0d5680d604d63098c683a346a8434c48ae743bcf00b9c370dd73f9b3f974c63296422422242422221c6666662bc070dd71c37408b3f9b144f048f3f973f8702434c632964224226244225731961c2ca068)
              (.leaf 0x367435b9336532e230fe2f272ca829e5294226da246d23532299223a209f20041d531ac019b816f21607155812ba0ff90cc90b7c09af090d0687047003d60160 0xd7e04de7dd683de7c167f2e48c66344308ccccccc7140a9f86139e20760a4604de1826861680365d864516541f960c46233794839636367c1680fe0c866e7e3e06f60f960f0e85f68386b1180a04ae0cbe0cde7f2e98c68e3036a5030308845fc09901cc637c4c9d054dcb0ca4a4cb0bb00e2b6cfd0c6c6cda7c170c427d0adc140d0a0c14ff2c441cae90082cf97cf8ac55410cfe5e2501fc180dec1f2c19bc197d519d318c6c6069986860ea00f225f856de51f4ba1e382849f059fcbc2928f1f8fa0458ebb839582afa26382979fe586a821810581bdd208a03faa33a6318d8c0d330d0c2d16702244bf0adbca1b1b1f9f41d318a305c3109f13f33f9781063f1f07cb066f065f408b055f0db35137072b3e2b3e3f181b40b71117053fcb095043020b037b5467a40d407f4c631b181a661a183f1b2ce04c93e7e8680e615b79436361efe3f3e83a631e645d631460b86213e528e856e7f2efa0c7e3e0f960cde0cbe81167cbe0abe1b66a26e0e567c567c7e30367f960aa086041606f6a8cf4880fe1298c6363034cc3430547059c099048c625f4903bcf8acf97c1cac747064ca4ea40c27cd037d0d3c299c17dc146c29ed02ed0adc1547ec758c1f7f280a5d072d001cfa5ee4458009bf4903bd07bd410cf82cfe5dd501fc190cdcfc7c0dec1f2c19bc197d519c6c60698906860ea01033de810e294e0a15b65dce820681ce897e0f3e816e866e7e3e06f60f960f0e81de7dd60d3e1826c0800e83960fbe0c46a3f67d2e3ac683de7c160cbe0cde7f2f9498c68ec83c46363030365fa099fd38c5d88c788af9fcf9f5f861ba03f831f8f9f4ba00388db83118e9d8d0de960ec01c7e66810e14d648c84c8448c48cccc84434483883857410144dc34ad0a7d5c70a4ea409289b8695a14fd0829f75a0f79455845b832f83c381bd8f219b84f6818d837982dba09ba8219f059fcbf8b08c1430d0c1497f81c6bf8c5841c342fb3e0b24633666516638398044883a72b991f85c99f01a0d18a811785f18e2d9fb188a0118ad988498ebb8105a04583419ee782871581e1f820d5810187eb8471c62c20e1a17da4a8219f059fcbaca09b82db8379818df4a6318e0c1430d0c1497f82071f24474e570c1f0b936c186709050d44d704af022f0be31c5b05cb3f634023193dc306f342fb41c38c0fd741abf003c310cb0e2b020308e33f97584555504305b7031be541374c631c1828241a18292ff044f53360d052f05233e0b3f9705b78c08e3431f0543166265343e191821b3a2a8058a81c907c326c1c7cfbad0c2d395c749c6f6cfbec34f82d07ed0bed070c095c762c0f0c704cfd8c716c2f8c08bd135e33c01bcc1412bd008c44080c238cfe5d6016dc0c6d04dcf5410d3775318c7060a0906860a46478b60152059854185c58b239fcb82db8379a17dac46782170da30c0c229716c82441a3146f094f6186186186181e6191822f1e1e28a074907cfbad0c2d395ca81c47dc7c8c3b7cf82d07ed0bed070c095c762c0f0c38ac716c2f8c08bd135c12bd008c1633c01bccbe3c080c238cfe5d60c505410c16dc0c6f4504dd318c7060a0906860a464707adbc1730ae1dbe480e21b60f8e7f1e89ae40963fe610760a18ae26262217a6456e2f5e0a662d861ede0de792855e3085f6838604af188357e007861c56040611c67f2eb05a7aa0860b6e06379a826e98c63830504834303a85fe0913e681be810e857e0a0e3e82b67dee7b2619361df610ae150604de7dd6127c1683f60de6855e3085f618838684c604af181fae8357e00786205e21967c0e0f260a66456e223617a6040611c67f2eb00b6e0636826e18ae98c6a3a43066448343030a8f051e0c14a7110b0b7732df4343213b099f3eb34c631821951e426218241a221d122466181a1b741a2864a7a0b4a8c81a1a788f189eb9edb84888379a17d862131c620d5f80817810184719fcbac02db818da09b9f03862ba631a8e90d99120d310c2a3c14782e7e861d062ffe7fbec3838c543a96c5470703700b154991dfa12397bb9f779fcd97b18c81812d946382cf8289899ee18b618c217d8621318ec5a0d5881781018471818d8801a0cb83c9915b84c62c037982dba09b9fcba631a8e93299120d310c2a3c14782e414b3f9b093fcf42bf415b3ef70edf0d41fb42af1842fb0c41c30fd703c3102f0e2b3e07053322b711058c5806f305b741373f970c5745426532241a6218547828f05cfe6c436c2e2d0bec48888891108886ce8b64142aaf3fbb412f8e1317437b43433f9b1d3b213b099f3fcf3e0b3f9741fb413705b706f342fb0c42635802578c1d8b41abf003c3102f10cb3e07419710f30c574c634541d32241a6267463481f28f06499f434341d31db72113052f3e3f41fb05b742af180c41c38c0fd703c3102f10cb1b45293184b1a1f4828e050)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x2ebb2c29292528442745266a247b20f41fca1f041ca91b7a193916cf147712b8107f10080f590edb0df90d2b0c5b0ae4091f088107b8061b04e00321027701b9 0x542f56827681be477e0c7e4c36044650e6812e8016257643ee09562c9683667c167f2e20060f260a6604160cf6052e81de84e7a404de10ae407c36e006ce2bb7b574092698c68aec4a6a630c32230a67100b1b9622c64a960c7e18667dee82ae0a13e6220616767e6612136636568d5615fe353e4c86ae106609d6095640de18e62c968366a9667c0e813e832e0a660cf6052e8536861684e7a4115604de10ae83de04167c167f2e8a68c4884cc470a67100994331243114740973e7b3eeb3f33184381c1c193b1c29431c1c1fa068810e0c7e478e812e878e81de84e64c6688cc4483843036324cc8830c3c55c0f9cdd07bd537d51ad133e600e1c133cf82cfe5d5d87198c7c60e600f267a0118b5f8233a1398101a0f784b581b9a0c9a03ba0d59effaa6f906989c1a0659f739f29a121a8219f059fcbaa33aa7bb482a6318f8c1430d0c1d401c42a73f0b276b082b40df400b05071f0f53415b3ef70c9b0efb05230a83069fd240ef3f9b298708bb07a7025b8ed413833ee73e530907db0bd3111b067b020b053307933e0740032103c3f098b641ab418c025758426341c30c42fb1842af50433e0b3f975467fd9d65181b561a183a8034fd0f14acdc321d06acf64cfbdd056c608654691098860910608614489199c48e90e986f02a2a13174153059598546703c33940031928181b561a183a803c848e107621b6420e44fe7f9e1e26127fb60a1bd67c76541aa0867f2fe3223085f61884c6b004af1883576d31e007868006832e0f260a6604160cf6a8ce0fb62a6a22503036ac34308738081f1cfe6c273c38cc5a5c167d05ccf82cfe5eda61318c650bd09060908888c48a8a0b0a0a201e2c0e4096262682ae7e8621b64db636fe420e5b26289e095e7f9e1e267e567fb67f2e3085f618838684c6b11883576d31e0832e04160cf61d2e0fb632832ceac34c4844a5ef03d80c1fa187a991a1824f864d88b182918137e92185a14d9fed8e07883984a583478117a09d9fcb8c217d8620e1ac4620d5db4c01e19f03a0cb829981058bd785e983ed8ca0c923ab0d0c222b614f82c6920059fed872384f384a583478ca39505a588c38aed862181b39f0d901f059fcbf0c0a4a17dac4620d5db4c01e1a001a04f82998105aa338bd7874b888d8292a631940c2b2b0d0c1d401e43431ea303ff23c3419b140f0b4b0c43200f1a6b082340230509148b1d030caf0d3f97dd7d45580257b6546703c321181b561a181c38c03caf79f7d9fd181ff9f7b867385679f1da0599502758257811785f182a19fb19f059fcba17dac4620d5db4c7801e1915d86578e81843f905da6318ca18c0d90c8d0c0c220c977830402304433e5331c2d31c1c1c38c03ca227f2eb004af6d300786a86303628503030887100a16828c98c0c18a2222220c220e1760325482a6045e424e80460a078698c6832630306288888883088385d80d1178ef79505a588c3862181e18e98e998a2222220c220e17603059185a588c3902a3589a59fcbdb4c21949a14220c220e21740286bf0823414744cf546b13a3087f134b20d341f34003053e0b3f97bd42fb0c41c34263588c54674181b561a183a803881d861d89c182848291813783a5e91f75a0f7814b8105829986a4e3a8219f059fcbdcac90a17d8620e1a131ac462a33a0c0c1ab0d0c1d401e7ca604060d7e98c64c44cccccc4884cccc7140a976743a743c7148b04ab0c731e1865216181b36531e1e2cc060e818101a05982679f4ba0118ad981678e1b9f2fa0a3a0f782a8219f059fcbd6a68aa17dac462a33a631a0c0c1ab0d0c0e1c6022400b22ef1a6b03673e1b20402304eb04ab05026fd23e0b8c49c73f9753462183528711844388050829685ee424e209e4a362b967d2e80460ae606ce220a85f618838684c7187dd60e960d3e1df612b07f2e98c6a68c43062850e230887100a9093c71f29a121a6318f8c0c18a0c22220c221c402c40609d67d2e8046059e828e98c630856a6323062387180918973f830915b31c37020b3e5f050d8c02575841c342fb11065f066f078707cb037b1e4337407f50433f97546799391b182861a183a8038)
              (.leaf 0x354433193235308b2d622bf82a61278d25c72549243b2345226e1f791d1c1ad919f01866173814a5135112cb11fa10520f740d6a0c2f0b6f081905880310008b 0x87463c3e350685be0a4786868611ae366e246e414683167c1685367dd7a40d3e04de407c36e006cf74092680ee1c167c76113e15460cd68a4a30aac856230303a583e5500d156e219e165e4098c6858aac834c8508343434343434343434343701291e19aa1a183358551844f846b90519505918f718ded837586e58e719fcb9f75834f90385d0255a2928c298c220c388c220d48ef834784c4efcf8eca73c91cd040ca82c8c1bac372c6cac8fad0adc92ecf17ca2dc3d4c7ebc9bdcfbdc7469ac722c65ecb22c6d0d0fbd002c24f82cfe5d03bd09cf4822ac09bc80f86dc00d9ee81485861637c5410e25555d53dd519d318c90606061869c4ea0103e1f140f4073131341033fdf131706eb413b2a1d631027ca3e973f9708ab2070ba19341d3185318711844388058868e82060dd680e6543ac6204f947d2e0a4e867c3e3a9a7f2eaaaf02417432b2faa9ef0bd2a8cea08648303030c34e2673a089e868376328e856e4a3c3e30b61546159e113e7f4654516e1c3e7bc60a227c167f2eaaaefa84e7a404de407c36e006cf741aa6343e0c7e04467c3e368623a632f639162af2a9ef03caa8cea08698c6c3030308434e2632925960a95044f83758f0b96d582846b891b8d65849fcb9f758455834f90385d06a9831f91d38111a631a2b8c298c220c3898a220c360e1e0c0e0cc0467e4e19a67cce745e67472274d833008946d8e438c1195228d41a09da6318cb8e98e20c0c20c228d8c0e1c0e1c0e0e0cc04a47d6525639c648562b9640e03686591632f698c68a3ea3685850325859609952cc13acfa5d008cfe5d09cc09bd556fc55d89199887c470e30113c3e86867f46563e62c681be27de32fe3e364bce390e7ec60a2a15479482a6320446092775b406cee07c367c167f2eaaaecac39aa9ee81de7dd684e60d3e04deaab7da812e1aa6343e0c7e9ba4a8ced2a086c30a630c304e263270305980b9aff09ef3e3f207f40df35197f42df0541eb42b7315557615dc954f740ef4273fde940970d531a1f063f49d26550433e1b03675467daba04930223240315618531861827131938183829c064852e320e11ae831634be2fce803e26be1219ce7df60a7f2e81de853684e611560d3e7c36e1b574092682a794113e159e154698c6846238446364cc4e2c444885088aac30c543d81312371acb1a5f1ce33f374c6342c51b444444444441c442c2c292f1b808087bd011c6b2c641c90ac697c433c883c81fcfe5d054f28227d318d908c4708870899891188891086910655869d6d46ac2a3efb1823220f10cf135f143706eb413bca089f0acf4c63451f28181c41c42c4191b56f1b806c81be0a3614f60a121a379683d6856e221c3e262e0dd682767d9e547f2fda9a936aa9ee81de84e611560d3fd3aa812e1aa6343e0c7e6ba4a2a0867c36e0a8cfb57409260446c30a630c304e2632703085900c11ae45ae7e4e19a6803e7cce26be7dd60c7e98c68585083030626230883888830303030883083878330159f7d99d3a069a631959e1e1e0e8f8f401e785c980c3d0c608c409dc1318c5147d46ce0a10a10b065ca3018235d0d0c77bc409cfd8cfbec14160c268c47bc2e7cfe5cfbac1a7dc2e904ec1bac4c5c387d318dc74c606061c58910cb460a4a7c1a3e9743433fdf28ff25d33eeb069fba71d1b2f165a38381e3a296f05cfa5d0d0d02ac235ca01c160c387d01cca814714c088ee8f86d0adcf7fc8f1c41dc6cecfe5cc503bcfbaf481a7c354c687c18fd14491886099864604d510b0b701a3759fd19f7d8c2d8567e51f059fcba139813785cf87a9a6318e8b0c1c0f8ca398f20c959c0f60365679f7d9506e5a09da6318cb9414140e228d8c1e3c0d6030674680f65485be82766aae1e8e0f3e1ea61d06173e7cee816e856e44e6478e343e7e96812e8016317e36767d7e80ee186e0a47e77406ce7c36403210ae04de0d3fa484e683de052e04160a660f26813e7c0e7c167f2f92524a5b22a9eea8cea0868303030c34303a71608974310df022340970a6b290f10731287413b2a10af0e0b06733f770511409f053340ef430b3eebd208ab026f2070036715dbdaba152125298dc541ef020b3e0b54f73f975467504341818186182181d38b0488d7132341671b2b41eb3fff0509063f022338cf1a1f3f4b4097400b3e0b3f973e0707930533020b067b029740ef429b430b3eeb4273d2026f0857203e1b0367da4c631916625521a18271953388058e43908d952585558d3f846b8dc5a023899183cf87a99f3ba05b9f059f03a04f83c982998105833da077a1859f75a139e90455842b901f0d8aeded5d11f98249a6318c88e3b9513b911b0fb0f2730ef03642b7065305af063f1c1c1c294182b2ea040))
            (.node
              (.leaf 0x32ea31c3302c2f9a2ea02cef2ae8285527b9273725cc24b52337214d1f491d0e1c011a72187f16b0159d134d11af1083102c0d570c28091207bd0660032c0275 0x200b8a219efb835fa03b911fbbda2001a071a0f9b1138a121318921320c3211415370f403e42ef089b443f41230f274017042b0d5340973f97b4400340e3134b138f0f1f0525d304e3546b4c635761b16622b1bd391af04cfbec3e4c2e7d000d318ce07d2cb5e1e1e00e3fdf1b772513240b55b7108fb44003134b700867546b4329728181818388040ca381118b91828aed888d874ba04f8485a5db20f79ab8101e9f059fcbaa7baaabaafba6aaf9aac7aa33a821a6318c0c0c30d0c1d401c43ef11e30e333ef742b75013144f3f8f095557fd203e1b700367403341abb6118741ef313e0b54f74955f3558f3f9750433925053305546718181861a18239e03c81561bde410e7dee874e839e1c8e13ce2626833612362e095e509e12967f1e7e560a1a32aaaffbf2407c36e006ce806683576c230e83de5a7c16a9ee8aabe6ab1e7f2ea8cea0866a42303030c343038718081c667fb67f867f2e5e44844444848444487300a9fe583e39fd7a631968f18d8f1e16c01c413f09135f0502230bcb17230d532070403341abb60b4b41ef3e0b3f974c63451d25322424218623544482c8068856e6dd680564c0618667f875258ee7f2ee00446238e64484444c4c463231a3e3d00d91fd8da18d5586e3891b89af88679fcb90385b08c385a586a98b9185e58111a631a2a0da8d8c0c0c1aa224242c0dc036441e26be219e1a044617962e461aa60a1546159e113eaaafcbc240e16c169683de2a7c16a9ee5bd2ab1e7f2ea8cea0863a98c6303030c3430389a57e091f16a0267f96856e289e0f8e7f1e7f5e7fb6aaafba40e006ce806683576c230e83de227c16a9ee53caab1e7f2ea8cea0860cd63298c6303030c34304349a57e0990add404c513cfe3d02cc14339c5eac19ac2a8c2b3c227c2469ac1f6c0bbd555f776481c00d9d00cd06aed8461d07bc34f82d53dc9785563cfe5d519d410c5460614d86860ea00e30467df6219e044617962e4640e16c169698c68a836a3630506328b858b0878f00d9040cff7c6b2c986c088cff6c252c1a3c08bc1baca8fe5c81c100ced8461c2d2c1f6c81bc650c74d4c9086188606120b20192005b68d3583ed82834781179505a588c386f5db20d5a019dd0e8137e921399f059fcbaaabe8e6eaaac7aa7ba821901f0d81b384aa338c0c0c30d389d401c439f058311473fc7434308d71b370b23ad3f975557cdc9d1558f54f750432070082340efd2069f5467ba0e1f6185744218271421e4382929f064a9660fb6052e2ac2aab604de84e60b8aa9ee239aab1ea8cea086308830c3430750071234e60a3ad654045e80461dae136640de3a06195e5c5e0fb683661846068624267d26853e86af6c8356806683de7c167f2eaaaf8b82a9ee1b92ab1ea8cea08698c6308830c34c4750071f7ba733a0e79f05aaabdeaa7ba019db1f49888781a1a1aba0d5a821e28117a011aac79fcbaa3398c20e30d21111310d0f16e02e4838c2d89b79c439f3ba05b9fa191739fb7a04b9f498d8e30d0c0c0c118d8c0f10d9794c03a54df41475761c6333ca02cba18f7da08111831f861786a9a04b8ef7aac59487870f8943898ba09d95028c885787058255a03b9fbb9698dd6d01b3b81026aab7aaad834f8455e91f75a185a0779fcbaaabdad8dcaac7aa7baa33a821c6a0c0c0c30d389d401e6102230d53558b1287050aa320700367da3f77407704ab4521462233262618711844492bf06c883c4d7c433c14fbec088d562c24783c516cf4fc451d0d0c75ad04242ca4ac90ac572cfd8c34f82d0a6cfbad09cc22ac1a7c09bc82e88fcc124cfddd01dc382c84a44412af680d9dc0227c2b3c2a8c19ad318d14851888cc989861c46111247caa01d3cf635b687465e96350685be407c364483267c761546c322830a230c5830832523624383c383cd874741396b72093152f1dfb0b8311737003673e3b089f3fc71b571e0f19211c571c387291c53222244221c2c71c908cb83275725871e7b3e5743a31e0f145b1b57280b11473fc7434309378f1a8342df1def3e0b3f9740ef429b430b3eebd2069f026f203e1bba049312d70e0b10af189f150504abda0367703e3b41530aa3066b166f0d1d452146223326261871184418391f2a807cab1621be7e667eee80ee483242344308cc3838d655a0b9bd72b5718eb3f073daf42873e5710df0c2f0d5343a3558b1e1f12f73e0b3f97203e1b7003673f7722407741933e3b0aa313bf066b42df1a836452146223122242243841931a18711e2e1a5918f0a4)
              (.leaf 0x389c36393568330f3140304e2d502c382b36299d26c025d12476228d208e1e6c1c9c1c161a43190b1500127611b40edd0c8f0abc08ba081607900542040e026b 0x87ae7f3e09be140e7d6e7bee09a68346116e490680160a7b2e7cc6800681c683e6087e06be107e2f9e077e0c866e7e3e07b73406567080b67b6e0f5e062e6a4830326303832683ca3123d80d19b71ad30dbb3e630603db193182c1c18193182c51f582c1c8070cdba0a58d6986dda1e3a26f828a3f9edb871585e5a8f7a08d879b83898447829b8163815bab20d58e28219f31a001a071a0f981af841f8be781df831f8fdc01eda49c0698c0cbb0d1dc0184ceb0c8f43e3513742b7050a3b16fb3e63400340e341f3035f03bf063f1fb803db9a38050f1d1f3db735662193182641911e741d29193a1ec07c9d6c27bc28cd0a7cf65f1010fcf8fc85dc6cbcca068cbcc74e868a07b0183fa7201b05cb3ecf21672d09f3414b4343101b084b20df099f40fb3e1b0504df0e071ec70213429f13a352b30413020f41c31842af0daa088f108f02c75441ab408350433d973e634043b441f3043f035f083f03bf3d4c631c1819761a3b8034e2b411b2104f320053d973e63035f565402c70537021304df1e36263728192942fa0488bd046cfe8d137d038d07cc7106ac14dc223d4c618d49070f879118f0787b01924ee7f467bfe1f1e26de1a0a1223c60d1e2aa0867b2e388356a8058e0a6e111e810683e6087e06be6298c63830322cc347700714f705f7132b275b09ef094f217709cf142b09b3042b435716fb33ff2dd315ef0dcf3e1b3eb33d973e63c43fbf40e3043f1abb1c403341ab5602b75402c7108f0537088faa41733e9b12b3068f16974c6319361b1641c196282f904ca55604267d2e077e0a6e810683e6087e06be5298c63830322ca2347700794afc3c7cf7fc15410d06ac0b1c14dc223c1a3c478c25020d07cc10fc0d7c95318c706064590868e90be81236c661be09e639962196826e83461209be1ed608567b2e7cc788800683e606be077e388356a80a6e111e11960d1e3bbe23c63c6c432363832c3685f40a13cd046cfe8c38ac920c142444137c26fc084cfa4d0d5c65410cf65c20fc7106ad500b1c223ea9103d5814dd020d07cc10fc0d7c75318c7060645986878e68103ecf158f09414b0caf0d6f04f30dbb43c743ef3d973e63b4400340e341f3035f083f17cf03bf1c41ab02b75402c70537088f3e93042b021304df1e362452f191f242fa048f0f434342cb051d0740ef41d7099f142b19f7101b40fbb43fbf403341ab088f429f3e933e2b042b0a3302131e541b1418381c5192a281c28a068f89c836c879c7065f0f86cacf8f86381121a184e184cf880d89c9a0058287c787d19f3b9ecb9f31a071a0f9841f8e20d5aa0163829b8447d51f4982158109826f8f18c0ca428e8d48ee0244cfa1a19fd18f3f88659241a0f98e20d5829b84479f4981098f1930caa40d8fa0f0c160f0f603441fb3a4f0a5f0ab326633e3f42e313231c633e7740b72a6b03930eb32db342b742f304df0f273eb73fa30d0b022f1ce322df431f3f1b44df1187095706ff0a4f0867180b139b3e1b2050433d973e6340433fbf40e317cf1abb1c403341ab02b75402c7108f088faa440f560537408341f3043f035f054c631c18541661a1e39a040ff2c226cfddc1424448e0c5bac503c97dc6f6c1bac372c902d036c84f41bfc293c138c1efc219c208dc0f86c8151ac4d2d000ed1063557ed57dd57cd563d555d53dcfe5d519d410d318c60a186860ea00c21342b72540e361912424263126421c1a2182221e442cc084a5e7f96868649460bae133625260af656863c1ea206839e7f460a25ae3f761ea680567cee7c167f2f0a800681c683e6407c36104609c6149e0dfe83162dd65b8e366e48e6383ea8d698c68a68c4322cc45844306232658385500f1403835fa05588b983ab926b9101822d8e238109826b9f059fcbda2001a071a0f989a59038041184338527837f891b8d9b8e0faa3587c990ada631a29a310c8b11996110d88c9795e03652bf12d7051fbb090d0f1f127716473e0b3f97400341f320086707bf04e30a4f22bf16eb2dc712371c1f534625411862c311c1932c1a21d858078846c445cb27c14bc935cff2c880cb2dc116c711c135d001cfe5ed1000d038d07cc5bac6cdcfbdc591c30cc856d318d4cb44864cb0c70464d11060693862170203e7cd8f89ed0fe8b06c646868b0b160b069f1601b3fcb15bf15eb4c6351e1e1953c7b1dd03cfbec30cc232c241447bc898c95dc295cff7c34fe5d57dd57edb557cd563d410ed1000c4d2c80f86dc0208c219c1efc138c293c1bfd51ac7485555d53dd519d318c60a1868607207a00f2e8ff2c2c8c226c2b9cfddd000c80219c138d040c295c95dd318ca9058611110606061a4a3c1620c3890d932da1398d9da005853585198215a0f5a15b9f059fcba001a071a0f9a631b0c892121318931110e0d10c1110f221660444187121b265b42731b3b400b06bf02130a3341eb42b705090d0f1f138f25d33e0b3f9761400340e341f3134b203e1b700823086707bf04e30a4f06ff546b4c6345346219166238181a8391af060)))
          (.node
            (.node
              (.leaf 0x315030832e052d052b1129fb28a027a226b32658250121e7211b1e201cf91ab4193e1754159514d213bd12850ffc0ec20df90c900ab707fc05b903f603470099 0xb7186899701a0e59f31a6319515138c90cb9510ea95150ff0327cee856e82ae042683960a352e062e7c7e7b6e85c6124a5bfe16ce07ff485a1b0e128e8366a0867cc681c606be2f9e077e866e7e3f701436710a85d61c2e1f37223d1f9a25f662c303286c347c5f40790668a2a878e81c683e67e3e3207fe6448c4c626e4483cc30c5665078703901010668222878e0a121a7cc681c683e606be2f9e077e0c866e7e3f7007b6143734708366128e07bf48324613a616ce2a07fea48c432832c4366830c83e59e0c9f99a1f9a0438fb58c779f5d9f4983019f31a0d990d11312211b0a330d99141117703640873905033e7742b7021341cb400740e343373f1f3841b3a403ff0b675661b13181182a1e41f2b6c1c8068e4140d0adc10ad038d0cdcfc7ce0fe55991c4610607448879070a91a107202121e384a071a0f99f8f8281ff9912313189b9120d230c3159941e1c0e4042446308d340e372f4d39a020856e13e67cee1f76520c3e81c6866f78836614fe07be07fe16ce6448c30626e443c8c307254278703900f9f3b8cc7a0798c77a04b83c582830f8a4f87cf9f999f6da1a18c5989fb87ed85878bb7ec29c38eaba009e25a1fdfa071821f81af841f81df83219b9f8fdc03d1850dcd5e01959c20d984a389bf853f81efa631a90d23a1920c10c991bb1c160c70cc03c7db8c19818b9edba171a19bde1a0f38da0f150dba0f260fc02e61f43430fb708cb0fdb183303173db742e33efb0b0f3fcb09ab176f62d853871d57085b4013411bc4b44003043f035f083f03bf064337b803db07a30a1b9abc3842eb13530e170f9b41b30947137f0a7f03df4c6371a2194328194f6d1eb04ca70e7f9682360a07be4262a086800606be077f7007b73a70c298c6c3032ec347c31c3d8089555ff0833538740f3050ed702130a33042b045341af3e93090b6709d303ff86a43e633fbf40e341f317cf3f1fb80a1b38413741b303fb137f0d2f0a7f5662194192b2d41f6b1ec054817c121f610fbc3e3c3e4cf65cf98d000d038d07ccfc7c1e8c286ef00cacd58618c6c60744870cd8e160a0606f01f205f0487d8ec050f8f0f9342b73d973e63400340e3035f17cf03bfb803db07a30a1bbc032b03fb137f0d2f0a7f03ff09d375662194192b2d41f6b1ec058851e33361816810e0a1283e60c866e7e3f3470836607f7490d0407fe16ce7cee11a60a06223ee64cc4328324703664434a6c3490583901090e4c281c63bd001cfc7d8d5860752c787879464f0787381a25260c3e293e1f3e81c6866e07f607bf4823fe13a698c63652832749254274743900a9f3e810e1ba60ca623460af6812e81c67cee98c67bc388cc8ea88303a24436683883c8d083901214a7199b08d340b742b70507573f4b0ceb293f5f5137098211ff026786a451ef0d50433e63400340e341f3043f035f083f03bf1abb0643373f1fb803db7d9a032b384135114c63618193461a3e18e1ec048971c545c6d8c323c232cf98f11000d07cc0d7c20fc0efc180f6c1e8c6ca4cb064cde4f066170143208567d26800683e6a2c44484848a244884c48383c345d00f15178209a73fcb538706d73f873e63400341f3035f083f03bf06b803db07a3384c631b61b32c19182918a1ec050a8bc104d3968c82ec29c3836b9fad84818b83d7a02da8219f31a001a0f981af841f81df831f8fdc01ed83d1b6cd1c1892b0c0cbb0d1f28c48f602470f1117061f3eb7181b180f3ea70fb728170fdb0b0f0b3703df137f176f41b3c4b4043f035f083f03bf0643370a1bbc42e3431b3db707af03171833401313eb1d5706d723ab13db5387d86271a1b432819182a1891ec05482ae25967cee856e0a07fe16ce836612352f041aff0d481aa086800681c683e6087e06be107e077e0c866e7e3f70cb340656703a85c67b6e7c7e062e52c3032ec34503ca3123d80a1099c20cc3e3d091d0cbc3b5c27bc137c084c28ccf65cfefd07cd0b8cf6dcf8fc60cd06cc2cdd5d19889c4c510606c508794ec68f0f06e02220d78269849231112121212112213123320d0d17403e68863ce61e8e1232137e04264a7e220641ce09a61466835e7c560a0a1e07be8236a086800683e6087e06be107e077e35760c866e7e3f7007b6b3340656702280b686367b6e7c7e062e3ac3032ec34503ca3ad83d80a92e75137218226246622182181a1a1a1a2e8070)
              (.leaf 0x2fa02e352cf62c172b2c28f92665253e249621c7204b1fb91f2e1cbd1bc1179516531575142213b710d90fdc0f250eb30dec0d090c4e0a6407e60598033100c7 0xf03b5e50eea26e7f5e7eee7c26120a81967dce84867d56a0862a80fe0c7e3f70ae7698c663030388c34d05b0081504d49cd44dea906ad410c78fc7ee00f6d090cfb9d032c142cfaad01fc455cecd4c60a1868ee00d2a11a08d8381a04f828486a03fdc01edab9d89220c0e230d3416c0225423083751ef3fcb09407fb803db573b4c631244182861a2c1e1e2d80509a1646ae83de336e1c9e0a1e4486813e82369a3ea84652ae392e062e0f5e80b6a0867b2e7cc60c3c7e3f7007b67dce1a6e0a1616fe7d5680fe0aae7668830388c34963a5b00914d6146627b73225f61c2e1a67fa33ee0426853e0a12062e0f5e7b6e80b67f961a3ac02df681167d664bea700657793407b7707e3e866e0caeee077e06be087e83e681c68006a086ae7698c63032ec34770059b5c134d0f8ca96c181d0add44dd022cf6dc28ec88988890909188860861144686d0cba820335046e540f7c0d7c0f6dc688650ca064e874b601321478fb58c778cc7851d87c79f3b86a15b81ff84d981ef82c108ff81a78133c328219f31e21fdfa071a0f9821f81af841f81df83219b9f8fdc01ed83d1ab9dcd5e01959c749f5992598b7d94598cfa88a6318c0cbb0d3496781a4d38b8185358a5982159f49828484658db1a001a0f9a0458133b31112121228910c13121c188c0c99616162c162e0527ebea26e43044c48cc44304303834345f00d10adc3a9c28cd038c706c470e06460be41039a687c68dbe328026098e377e36c60b0423fe6a3c66113615ce214680ee44a0867cc788800683e606be107e077e0c7e3f7007b60f473578065671b281f6446eae764966c013caa3032ec34770061706098e87e616ce29de33fe81f6447d43446a434c62343cc56243e6345740f92c618ce22463d1e26a622fe5f5e0a36ae112e8686123e5e09ce1d9659d7d47bee7e6687e607be14fe33fe09561a5e26fe128e09f6836616ce13a607fe1a34f6069f4836067d165a113615ce21ce214680ee4462a0867cc7887f7e800681c683e6087e06be107e077e0c866e7e3f7007b60f461436ae773578065671bba23032ec347c5f40696e7888f84b19f3b838790919fa59fb7a0d98255a6319b0d8f990c0d398d0d0d1610c0d12710dd04440be3efe384685d67cc621ceb230a63030307030503070305a31e0e946475000d038d07cc10fc0d7c20fc0efc18fc7ee00f6e680cace088226e918518864c686864b4acb3c152b182b2b0d98d0d0c92a49678264a664b8e26a636c71a119686860a112e1209ce19d7d47ebe1a7cc788800683e6087e06be107e077e35760c7e3e07b60f46143735780656704480ee21ce15ce113636074823ff047e96185e21be0e7e98c6cac3663434c64a9259e0997e71f7f1c23274f42eb3e63400310e70ae72e318181852b184828186d18f064964e527ede7e9645083c48384caa54434c3cc3c45100e9b1f619f21a8f962c1616160ef020510f1cd33ec312e7224623142646224421846641a4422e8074801ea876c4a70e800683e60c7e3f3470e630c362434430523a45f00b14e1d47bd0bbd000ce1318cc788645860612087878ae8163e2b8d9503173db751ef05091d12fb0f9b0e17135342eb4d5043400341f3043f035f083f03bf0643373f1fb803dbe99a032b38ada161819761a3e2fa038fbec4fec232d0bdc187cffec3edc084c34cc60cd0b8d102e44ff2d50ed894e1c4f6c216d004cfe1d000d07cc0d7c20fc0efc190cdcfc7ee00f6c1e8e6af0e1318d49186cc686864d5d8a8f06306601b253316a313f70fdb8d1703543b09a7d853873f870504db823e63400341f3035f083f03bf063f1fb803db07a30a1b9abc032b3813530f9b1e8f12fb4c63524621931a1a192d2b6c1eb05c856e544e0ca60a0ac60ade0af67e96812e59863357127ebea26ed2800681c683e6087e06be107e077e0c866e7e3f7007b60f46143735780656714823ff04a48c432634c4432683c56a5c5380d96df826394c9953b92e3a1678db1850b84659f9f94844b8a11829f31e22001a0f981af81df8d5da0839f999efb848675821fa6318e2121221289120d112119a12aa10d11a8c3220f10f0c52e06040b73609cf4c6322841e241c261a22821a621c61e22a1de084))
            (.node
              (.leaf 0x3a363827366c349e31f32e262c2029812888266d24ce21a820f41e6c1d7d1c3219f9196b18a4157714e913e4132f11b611340f270ce709b508bd05b80347015a 0x215b87c7a8c5a0e782bbb002b1a0f78e63b9069be020659f73a1219f5581ff851581fde628219ecbcaa03f830f1f8fdc01edab2b9dd201a7c102ab0c0e9b0d1dc01a4d0b031741ef89050f409f411b037372050b0d37c03ee73eab0a2b0713cc41370550433d9791407f1e3f1f03db573b1b182861a682d8038fb7c247c34ad88f90d05ec308d131c141cac1f7d064d01dcfa0c24197c0decfe5cf82de5410e3501fc18fc7ee15ced318c6c60711869a0b600f3d986758749836b9fc3a13ba0f7971d89eb8fb58f19909181379f5d8301aa5b943b9305833d9f03a821a021c4a03f831f8fdc1f059fcb81bd832f911f41a0c983ef8851ab9d839582baa6318d8c0e230d169d96c0227dfd0d0ca92c3a9c958c7eecf9dd02dc1c3d067c131cafdcab2c88dc772d03ec141b5c368d07bc4f5c0a5c438c082c1e4d065cf81d44dc7dacb92d131c873c09bca74ca2acbebcfaecfa4c180cf6dc25410cf65cf98f11010e1501fee01e8c286cf82cfe5c0f4dd00a9d5cec0dec197dc55860711869a0b600f29fb24a70f832d731073143b1b13419f3fbb434f41670643373f1f037b0787065f3e07020b3f870da304872d17411c41e1e21c231334246262282281c66a188094810e174e527c4e091e10b74df00ac00dee0ac6ec81de7f9614f60a36187e1e560f77948396800ea96609be0f9e24267c56853e12a08680fe0c866e7e3f70ae767f2e06f60f0e0cbed298c6ac30cc8c34d05b007908b103b555f407f43371e3f1f40ef60514264224661c633621a61c282ba070878e7da680268686295e0a5e7f96aade0abe04167cbe8116a96ea9660aa2a26ea0867cc6ea80fe0c3c7e3f700f467c167f2ee8ae7606f6c298c6eac30cc8c34d05b0081562c1bdc158c759d07bc74f97c144430fc1eec0a5d410d5cedc501fd0cdc78f82cfe5c0dec1e1c197d75d58619914469a0b6011289f140b0e93246b41e70c67087718f320b329473f8f3ed342b705181b19c7408b2b0f0adb0317052f07af41ef42ef09c46d1e0a1b3e0b3f9703d3740787065f51375043400741cb0c3f11b7350297037b59b8573b407f0d4c6375618664511a1e4a2d804c877050340b71e711a1a1a1a1a1a1a731a2c2c1a1fe074bef211b41bb1d673f33079f0f8f096333f340b7558b42b7556f06f7056308abd2430b40ef3d973e63407f43371eb80a1b7402a7037b0787065f40070297ca07bb0c3f4c637411c218419129252482d8058856e091fa40a1a10b6a08770052e9a0f76ae76eac30cc8a234527e5b00990adc28ec73cc150bbd410d01fee00ded001c24216c1eed5cec0a5d25318dd5861991446986cfcb6014281682ae7283ce1a12866e7e3e8396187e7f0e7eb604d63aafb014e64a0a10b60f7685c63a85de800e42052e06f680fea26f70e8ae768aa08698c6eac30cc8a234c363a545b00b1f7d861989fda03fa631a3f29e0d61e3c01a415725cb244f417343373f1f141c4281c2c1c48197481da05cc07a1bf9b0749917b8c5582848c75a0cf843b9ecb9f31a0219f8f850d9f059fcb82dbe51fc38135824385398297818b88a89bba069587858fa177a0038c8a81bddc203f842d861f8795814b94a82181539cab9d8f26a631bab0c332288d30d8e951161550327c4e79f67d6ff14c7c5a32523a9e5a3980898f31da71e371e3f1f03173562662181c2181e4471f21c26181e1e186282e780a4f1b888b9f3b8f0c0f0c0f0c0f38b8f8f0c2e17173c03e44fc140c7eed02dcf89c671c4ded022c1a0cfe5c0dec0a5f2be0fe1e9809ac2c7c0c5d1d9069c8468a4a94638768163fcb1e9f3e3f4c633c1b33c3c7f1d903889f8281a05b9f138ce389bd8341829fcbba01bda89bdc657c1fc3d301359f6784ff88ad89a99f7d8375814b842da03f83dda631ba0b30f2288d0c8c1f9ca68ed0327299227a0f3a0ab9a6d94f182a19b8f1f8fba01bda89bdc2003a0e5861f9fc3813584ff88ad89a986198beb9f7d8375814b842da03f83dda631ba0b30f21188d0c8c1f9ca68ed034480e2a16494fa481de161e7f9656b685c682ae0a7b2e7cc7880c866e7e3e143607a6e8054e06f60f0e0cbea26f70800e8397941e561fb6187e236e7f0e3aafb014e622b6186617de2fae7df60dd6052e10b680fe0f7698c6e8238544623432307ec569a3b40d18ce41667fde856e7cee7bcea26e432243438cc303c4743c3c7623cb43101011f33642b73e77415717d73efb115b06eb052e97052f3e3f42e342ef2673d81d57085b026b3f5b3f870c3f07bb0a73029741cb400741ef54170db32e17059f3eeb407f0643373f1f3e0b3f97037b065f5137b84c637411932624461a194f2d80549a98ac38492538587829ecb9f31e20301ed850d81e9ba015383c3832fa89b82dbe5079587ed88dba1719f1f88df8297a177a003dc014ba03f81bda631ba08e0f21188d31a9f2330d11320d63404062ad079c2fbd055c561c757c6c4c711cf65cf98d0cdcfc7c0f6c286dd00a9c0ded001d072c0a5c16df283cac30fd04710a0cb14f9199909890e8fc66c1d233f42b712b7158720b3117324a73f97078751377411c1c21a2818644418444422444264281a1f3b3a4e0b0)
              (.leaf 0x2a9b29ed293f28a127ff275526b3261524742416226620691ee21c8e1ace182016c4160414a0138812c311d711480eab0d2c0ab909d50721068705380452016f 0x5d1e98c6345c38343834383438343834385c5c338109c0ba6319ff0d170e0d0e0d0e0d0e171717171737042477e98c6858508508585858585858585858780e9b21a631a4621614214216161616161616163403c440698c6303070505050505050505050505050b81011f5a631a4421614214214161616161616163603c555e98c6450544504545454545454545454dc0e920f090e1b14ff407305150bbf1d057f030f408303f7042f0a239c3ea33f573f3b1a41ab4d51f9573b50434c633518286373b8030d41b1c6ca0a0a065a0afc0f341c606cb0cc15263cfddcfa0d064c612c0eec0c3c15fcf97c449c6a8c164c15ac3cfcd10c6c86110c486864a518e190a9070a07202431964c868236691e7e96130686062646139e0a7cc67eee80ee832630960776061e0afe0a26931e7d0698c668863643088843432a888844483ccc8548783901390bdcffecefcc68fd0d2c4b1c90bc3efc2dbd09ccf9bd010cfa0cfb1d01dd064d0c6c690d48ad5111089087998b907f01f3efc4c8c44dc1497ec3c1c1a5c0a8fd1016e78f98d010cfa0cfb1d01dc68fcecfd5cfa8e70239c288c10bc17bc0c3c144c737c696c449c6a8c15ac3cfc25318dd0c6c861118d0c64e7c13260c24fc6c68cc8c2c2c0c485c23fcf98c612c0eec439c0c3c15fc144d016c0a8c1c0c291cc60c6c8711064c647c888910792c7d070720243611933df70d1b0917430b0509230b0b0312170d0983411b0a470703028302a3e4f440ff405b191d253e634043184b03bb10e71a3f3b3f573ea39c08e70a23042f03f705ef030f057f05137431b2184424371939f04cd1b0b83171f16e30d073f773e8340774193054c632191b618261c1a644222222222244265742e641c1c80acd0715230e7f3f7741931b1b6282e631d62e282e6281c8068d0715230c1b05213f7741930513405b02a3069702830f070a4734431b64418273282c282a241c1a42281c808cfbf12c709cf3e833ec7407741934c6322431b1a41a1a41c21e2228261a221e1e1ea090963890786d786078151834b9ba0d20d20d21a5ad17a8f502e48a7fa039a051a0d59fab9f51818782bf8289bb8d90c2339a0caf964026411b048b177b030f1b282828194f192bf044db3889789b59ddd8f3d9b5b88df84e7890786d7870d9ecb9f31a0d59f419f63a03ba0c981dd88739f9d9fabce047382f7818782bf85e78289a185a1398995837b839b87478583a631bb8e8e0c29a390dc0f78264343286b14ff05730e8f407340a305196706c7419b41ab3e833f573ea303f7030f057f05137431b1a4643719582cf04c964e0ac626460e7e1b86185e7e96371e0a148e05060547e880b67cc680867eee7d0680ee8326309607767e767eaf38144607ee061e0afe0a267ce6319634663dd698c6e8636348c868632b059e0a1ebe1cfe122e7d067d8f3c054605061e0ee863634834eed6923c3d40a95168236161e0a7e19ce239624d61b0e267e050605460c57c93c842681460a26179e0afe18e616e64cd658960bde7d4681067d56095609f606e61a5e26fe128f9805de7cc7888356077621ce98c6eac430a6503273e079f5581b9e60286a03fab9dd48d8c1430d1dc018417b3ee7424353ff3eab055043a5407f061e3f1fb803db3e7356573ba486154193091b181c461a3b80349bd05ed07bc1f7c090cfe5cf82cf9cd064c846990888890989a4b3c142137919f828d91c7a039ac058689e520e5a0038845876586758611835f883faaad82b18137e91f75a185a077a0f7812191e183c381bd81e99fcb9f058284a821cea03f83219b8f1f8fdc1f39ab2b9dd2434106a631ab0c1430d1dc0184d8738d75423417b7e0d373ee742433eab3e6399407f061e3f1fb83e7356573ba486034f0905326182861a3b8034))))
        (.node
          (.node
            (.node
              (.leaf 0x126611c8113310b4100e0f680eba0e100d660cb80c0a0b5c0ab60a1c09ba095708a9080f077e06ed064b05b90523048e03e4034202c3025101e20177010d009e 0x28574c632282a2282282282a2a2a2a2a2a19a074b71a6319141511411411411411515150ee03642074c6343118184381c1c1c1c2dc054ab0d318cfe88a0a88a0a8a8a8a8a8a8a8a8a9e01f25234c6341841c1c1c1c1c1c1c1c1c1c1c1c1ec07cd00d318c68b870687068706870687068706870728212bb74c632838182818281828182818281838387c080ac0d318d060e07070707070707070707070707202024374c6328381828182818281828182818283818c08494cd318c6060606060606060606060606060607f02129934c6328181818181818181818181818181828c084ee6d318d06107060707070707070707070707e01f25b74c6342c284284284282c2c2c2c2c2c6c070fbed318cf0f0f0f0f0f1e00e2105a631a679e0e8f8f43c01c71b698c6303050303050505050505050505050318109d81a631a1614214214216161616161616340384d7d318d0b0a10a10a10a10a10a10a07a01a3c2e98c6858508508508508508508583b80d1b5da631a0c20e0c20c0e0e0e0e0e0e0e0e14603c604e98c6830838308308308308308385d00d1b81a631a0c20e0c20c20c20c20c0e0e16c036433d318d0b0a10a10a10a10a10b0b0b06e01b28db4c631c1c1c1c1c1c1c1c1c1c1c1c1c1c1c7c080f30d318d061070610707070707070707070a201e2247a63190c11221e99e0f0f0f15d02a4a3e98c68888888888888885f809106ed318d3b0f0f0f0f0f0f1e011204da6319e1e1e1e1e1e1e1e02040698c63030503030303075808910ed318c608864fcf07878b601132ab4c6342c284284282c2c2c2c2c2c2c2c48074)
              (.leaf 0x10790fcb0f5a0eac0e3a0dca0d730d100cb10c190b6f0acd0a7209f709a1094e08de0838079e072b069505e8057304f5047e040f03a902fb026b01d101330095 0x1b49a6318d170e0d0e0d0e0d0e0d0e0d1717170c504276bd318c888888888888888ef0122a334c631a2e1c1a1c1a1c1a1c1a1c1a1c1a2e1b8084a1dd318d088888888888888ef812308d318c908888888888888f20122245a6318e221e9c1cd816420f4c634311818461c3ca038855698c688888308887b8069ba698c67bc5c7485c85c85c85c85c87431c0e1c29a6318c0c141414141414141414141414143604079ae98c64505445454545454545454545454980f10c5d318d111106110fa00c2219a631a20c0c220c0e2958e17c0287ed698c6888883087d8059020d318d1111060fe00a375d318d999999999999998af0123cdf4c6341842c1c1c1c1c1c1c1c1c1c1c1c1dc07cc9ed318d0610706106106106070707070af01c2201a6318c2220c1e0c0c1697782477a698c68308383083083083083838385980d9b674c6318281818181818181818181818181829c084919a6318c0c140c0c0c0c0c1ce0266a5e98c63030503030303030307180a9061d318cf078787878787878a70132177a6319e0f0f0f0f0f0f15d0227f9698c6783c3c3c3c3c5b0079a1fa6319f40c0c1c14141414141414141414143e0424e7a63191415114114114114114114144034483e98c645054450450450454545454543740e11c7a631914151141141151515151515150cc03a460698c6450544504505454545454545454f00e93234c632282a2282282282282282a2a1de06c))
            (.node
              (.leaf 0x13a912dc11f2108610130fa40f130eac0e210dc60d350ca30c0d0b730ac50a2c097e08d00827077906cb061d058c04f9046403c60334029601fc01a501040099 0x1b9309e13f7710a3473561c66241a356218261a6482a3c1ac084ff1d0d0d0caca1ac7c9c88fa0dd58718c460a98718865c68e94fc6e01e241c6b0c1d9d0b8c747d675f65139cfddd01dc428cfb9c0c3c15fd1cd5871989068d5886098698a0a0a8f06b023226da6318c2220e140c0c1e97782444f34c633d224224262226398044beda631914151141141141141141150ff03441ff4c63184181997c281db03c846698c6583a658858a36850858503d00c1104d318c6110715f0bbc0c248e98c65c7485c85c85c85c85c85c74d00d1081a631971d21721721721721721720c7034603e98c67d87c74874874874874874874b40d96d5a631a1614214214214214161616160cc038539698c6387038383838383838383838383838358109a5f4c6342c2842842842842c2c2c2c2c18c070d19d318ca0e060a060a060a060a060a060a0606b0212bbf4c63381c1c1c1c1c1c1c1c1c1c1c1c1c1c198084cc7a631b0d160d0d0d0d0d0d0d0d0d0d0d0d0fd040712698c658343434343434343434343434343439c1096e7a6318d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0de042658e98c63458343434343434343434343434343d01092934c632e3a42e42e42e42e42e43a3a5c068880e98c6367227485c85c85c62747474b80d19474c6342c284284284284284282c2c1bc06cc00d318d06107061061060707070707070aa01d377f4c6341841c184184184184184182ec068cb6d318d06107061061070707070707070a701d3a374c6341841c1841841841c1c1c1c1c2b8070847e98c630838a3879e059aaf4c636462c1a1a1a1a1a1a1a1a1a1a1a28c078890698c64444c7a6303067520814a74c632282a2282282282282a2a2a2a1bc070)
              (.leaf 0x3b613a31376a368c359232753158303b2d982bbc2963270b237a22a2219e20471fd11ceb1c1819d3173614eb146710f10f280d250ae109eb07e8058c051902cd 0x10ee4ce6320624260ae9987f0e04d6061e0eb637be191837862cc3a36430323063e9a3a5160c10d0c572cfa5cfe9c143f0d05cd02dc394c24f98d010cf82dd330fe1d004d01ac09ac368c1b5c0c3d0b8cf8fc14bc1d9c453c1d6c6f7c431d0abc6031070d098e30083c104c2c6c148c6f0c5890746c8606460c7d3474a2c192c63070f42472b9b3ea718441c41c41c18181c4282841c52391da084fe9c253c212cf98d010c1d9d0abc61070c083c104c69c74a4cad1356076012278e1ca62e860eb60a120a5e163e85c61a2a23360e9620be243e0ea6066718855e3214e646a61e579425b6052e0d66839609ae800eb46e061e0dae04d604867f0e625b30070e7eae7e76a0867b2e7cc6b0eeb23e727f2ee8054f98ae76e3050c6e7700593c719eb15873e63404303d37402a73f5706f304cf581d3362181e2462466422461fe06c9e38cf5b608638d89a0219fcb81e99fab837981c3aac0e99b117118b33330e11c0e6036603d908771b1713c7158710c71647053e637402a73f3b3f579c06f304cf3f873f5b0243026b400706b3029712dbca0f2b0b570a738c0753121f105f119b5a3706d70387030fcc983f9765162b56374518292ee04cb11b1719e7060341e715870faf153d973e637402a71a3f579c06f304cf3f873f5b0243026b42af03330753121f1395191b51831861a21a61a2a8068886853d828d826f87039f159ecb9f319f05ba0153ce037982679fc39fad8121a003a0e58359896de5061f85ab8539ad1b836b81c38187e64c1fcba15783a983a5aa88e0ea8c8da8c1c78247d7e920778286853d828d826f8123d921abaa6f9ecb9f31ba01539fabce026785a99fc38121a003e5061f8539ad1b836b81c38187e64c1fcb8c8a90ac8fac3bab9da821b8c0d331b9dc018769caebc69ccfcccd8ad65ccd66c92dccdad079c3ebc896c131ca04c38cceb7c83cc5bccfcfc14f82cfe5cfcecfd5cfa8c1bcc133e60fe1cfd6d004c090c09ad001c135d072c1acc4b6f282d5c29ccfa4c484ec8091c146c29ec287d0d5c0e1d114598868908d149086cbc7198b09a86a02231424fa4ec9448890710789d5886118609908910888868688a28293ebc49fc1d6cf65cf98dd00a9cfd5c133cfe1c090d60a060a460886098bca2c15202384f9a0f39b07d78be390d59fe79fc79fab9f51d90123a9a20e2143918c0c20f13211221111171450467bfeb006ae070ea2cc54c6387560694a187d79fe9da82b18455e92077853d82fb857f84dfd909099f49a0f7a1abaa6f85f78619824f8a93890fa03985abe5096da0e5a003accb9ecb9f319f059fcb81e9ba0153e61fab9f51ce0379826781c3cc02a8b30d0c318dab9cc02241ef02cf074b3dff110f3e0b3f97038798751661a18632f398040897ad1da0a9a1a18747839bac9d82f781fb9fab8282b9834f8455a0f782bf8187accb84839583efba1fcb9f058aac91887381dd9f41a0d5a8219f31ab9dac3bac8fa8c1430d1dc016781d675d687c930c1b1c19cc579c2b3c227c4e2d01cc148c095d070d132cf98cfddd06acfa0d01dd064c0eecf82cfe5c0f4dd01f7c1cac4e0c0c3c15fc434c4b0d0c2d09cc158c2c1c70874611060610c8e7c1321a189eb8ae185b58c43869d8293058871833d84812f8a0d8135a009a0f7ac037b92718d1f848f82d99ecba021a0d59f41a03ba0c981dd9f059fcbba03ef8395a90d90c2230fa1cf8205c83b39edba1112112111110f9d17682850be4c6e12163dc6405e80be52de85ee427e43be7d3616d6561637260ece0a5eb456898e7b2e7cc7887eee7d0680ee83262146077607a6e8054e0fbe7ce685060b66249e347eb030fe7f0e7eb6802604d61b4610b6283604be83de0dee0e567c167f2e835643643088c3e836718089517023f0b1b020f5a2708373f87190703027f7e028340ff405b0511050b3eab596f3e633f7703bb5923591f5877573b504335182861a3b8030b44e170e0ece17ae87c655767f0e0a251e0dee08ce49c685067ce6b32e7eee8356447d060776b246b23eae76a086848612d67d56b2deb0ee1a6a3050cc8770061f2938e0ece87c60a2cc612167ec6a3067eee447d06214621ce12d6065e7ce649c608ce0dee251e268eb32e128486b246b23ea0860776ae7683567d56b2deb0ee6a3050cc85073007132b98ad9f2db60f618487825fa9a0c0e0c0e220d88c0eba140c0e3e0ce04243430a17136343730bc321bf1967419b411b0520a3203717270ceb16d70d09030f3e634043223e8310a303bb4243050b3eab596f5877573b1b35182861a3b8038b105cb128b8e03331983189f10af0b6b41ef090b10ff04bf056b41ab3ec74077419303bb5923591f504342433ee7096b0513172720370905030f3eab596f5877573b1b35182861a492ef0408236b4fc0506e63a503a650730071a8b3c616d61b1e0dee84e683de0a175e208e1c3680e67cc6835680ee8326077621ceb246b23ea08684867dce12d67d56b2deb0ee061e0afe179e0a26b2d6ae76366a3050cc8985d8081583432b091f27419b050d8f39f33683d551830f3f056b05931aa31dbf02cf408b06833e632203bb10e75923591f504342430e1b104729c31e630baf3eab596f21374073596b587741ab057f030f573b1b35182833644c2ec044)))
          (.node
            (.node
              (.leaf 0x3b2738f537a6353a335330c02e4a2d662b8e29d22823273923da1fdc1ee11dab1d151be2193617c4152d12680f440da90b5e09bd08b107ba045d03ae0293008f 0x488e287620561a761fae28deb49e0a7c167f2e093e3a7e14ce107617276c180e2e7e855e838604af18247fe08a26a844c623444cc304344830a684444850383043cc7c98781910d0d5d2d04bca0fc55bc217c267d03ecfacc68d5106860606860611446060608e86060698b0a130f02d321d0d7c911c50ec841c40ac34ec1424777c806c672cf65cf98d010cf82dd00a9f30127c3e3c36ec299c20ec2e4c0b1c301d0abd070c095e300ccc104c48ffc144cc6098c6c8618dcf463073c192d279f959f59842f94c3a0cbaceb87b78af385679ecbe21fcbe6024f8e9f841d85c9db2b015b81638b9f84159d33898eb140c318ca0f318c9b698e783643a709172fa70edf59d721430f6f0acf0d3b090d18573d973e6340433e0b3f977402a7cc049f0dbb0a67083b0b93b65602c70c07082b41c302578c0333041319cb201b1ddf5133182191b22973d1a7a1cf060f81cfe9d675c5dec2b3c34ec14245a5c615c729c34f65cf98d010cf82cfe5f3080127c36ec74fc299c20ec2e4ed9580b1ea8301c20ad0abc61070c095c083c104d44c6c98c6c8618dcf4ed60760193b7c50ecc31c40acf65cf98dd00a9f31070e307d9475995ca974a64113b7c50ec40ac71bc372c579c8a0cf65cf98cf82dd00a9f3036ec299c2e4c0b1c301d070c095e30104c729c615c5a5d506c8646c8a5cf469a877c163d43f5c51bc2dfd07ec2414f65cf98f11010c81580adc0b1ea90abc61070c083c104c48ffc060c758c49910898cd0b06464a9130e06a0222ceb865b887dad0f9fd38af78643b484259f31a021901f01ab550415a1578c20e181078209f80d97090d310c9a0fa8c8c952260ec03a7e56b49e226a304884c888ccc84ccc66848443458304304343c503101710d7c249f6c2b3cf96c321d675d687c672f50372d04ec326c836c879c14bd0e9c9e4c624c631c40bc7cfca68c19ecfa6cf65cf98d010cf82cfe5dd33080f80c127c3e3c36ec299c20ec2e4ed95aa8301c20ad0abd070c095e300ccc083c104fc04cd88c606c86065cf4b6c153fa7215304af43b7435f052f4343228359d71f3f067b3e9b0905082bf006df063314abaa5997123f07530b1b0413020f03338c02575841c31842af11080f0a73083b0a671d3f15730f8f049f15030f06d7085b13eb0da30243406ba640133f5b3f87f850433d973e63c440435877591f993f9774cc573b617182861a2938f034a867f4e7c4e220eec855e3083869348ce634836a3c56e8505834348cdcb0109f53842f9fd382578f05ad278b9f9a8c122132223332133319a12110d1150c10c10d0f140c405e7c4e1ade09be1f1e7de5e7c3a9836f8f8b009969ec484cfa4d0a7d0d5d537d410d61dd647e27315ced4501ac20ec29cc15c60699868a4e3c0e2fbd675d0b2cbd1c2e9cf89c1eef2969ec16bc2bfc123c158d09cdd903bd689c137c1f3c484cfa4d0a7d07ad0d5d537c1485410cf65d61dd647e14f82cfe5f3137e0fd6e9901ac090c216d5cedc60a1868a4ecb700f2ae34177211f7b119b07bb3e97050413020f41c31842af3e63c4404349406b0da306d7573b7181b561a293b2dc040b49e81f6ecae961f460a86095e480e1f5e218e37be0eb60be00dbe0c66a8b32ea0867b2e7cc6b0eeb23e7f2ee8054f987f0e80d6048627d60dae061e32855e30b004ae0666ae760ea6e3036a843452765b808943b0d3b0faf279306035a97094b068f022f050b053d973e634043793e0b7402a7413f873f5b0243026b13eb06d71542af1842630257033304130b1b0753063359973f97030f591fcc573b406b587181b5421a293b5828c04ce53113b419f0faf084b21533e073fa705151f0b9f1e070950433d973e6340435877757402a73d3f870243026b0da313eb06d71142af180c41c302578c0333020f04130b1b075354aa063359973f97030f591fcc573b406b587181b5421a293b3c1c28c054b49e81f6ec7d367c4eb52e0a8617c6068ff07f0e7eb74c855e84c60ea60c660dbfe0c632346648c48830ae4e243085058518101679cc4ac372d675c43ec14f65cf98d010dd00a9cfe1c090c09ac368c216c1b5c095c0ccc083c104c2c6c1d4d5018cc4d9d665cfe5c0c3f3101ad6147c6c6488a460a468f071a06b01a38de22762c8e287645061f5eb3ae42a67c0e854e7c16855e30838604aea8368e630458584848884444830883830434343478f016122a0ea60a220ecea086b0eeb23eca5a80d61b460daeae76e3050c345254325b80890a9c7dec466c1eecfa5cf98d010d0abc61070c083c104dcdcca4c7307600d3c264c6e3c0eb3ceb3ae60860cf672660dd682760f664ca60a83cfe00f8e26ce7fceb32e7cc67c167f2e07a6e9987f0e802680d6048604d61b4627d610b60dae061e85c67b6e7c7e0a5e0ece855eb004af180666041e16360a463786a2c3030632443032305432347c5180e90d0c1a3c267c74083ea87dc650a4cad14e9798728152d3d828d8909a14fa1abaa6fa821ac3bac8faae60e9edb83b3ab9db8c23330d2597681c4cfa1a1ad278347f803e3d52ccb88cd848282918107812bac21579fcbba661fc3a009a035812189f5836b8187829783b38defa8b30d18d90c0c8c15159f94583259970e9702973f971852b18382918828b044)
              (.leaf 0x30a82ed12d352bb92a8e293627f7273c26a5250e239f22162158210c1fbd1e861cef1adc1a08185916b6131211ff114c0fa50ec20cbb0a16084e072b04e10208 0x87de44ee133e0e1e86861a6613de42260a5e0a09be1c0e3d8e221e7c567d267b2e7c167f2ee96ca955180666041eaa266c48e36430c6ec5c5b80b92961283460a7b2e7c167f2e80676ca8855f180666041fe07d267c56221e3d8e1c0e0f9e09beaa266308e36430c6ec38345b80c9216ee2a16829686862036133e7b2e7cc6e9996ca8058f54041e08261c0f227d26b08066aa836363643032e3e65dc0a9b06c4cfb3cf70d0d7d068d0fbcf82cfe5c61458610861089106110888911110878f187f026227d6a3c859c267c321c837cf82d00cc095fc1032d0a7c381d551586c48608607107cca98b0b98a086f0222d1383e7f0a1ab828aab57a821ac3bac8fada1fecea019db0a01ab2a5516ab9db8c0d330d31d501a7cf095a2705703f97ccb65654313197326242186339f04c875e0f8e7b6e8066564444444488847a5da099059cfaec180d0ebc718c3e8c513d0adc438cf81d689cfe5d00ced8500cf86dc01544dd515b3060c4c65cc98908618ce4bb81721a789eb88f1a26392639f5d83019edba1d79ff79fc79fcba019db0a019f0db81898ca1991111210c3248c96c032401d071d13bc0e7c7dacfaec180cf6dd0ebdc144dcf7fd07acfebcf65cf82cfe5f315abc68c8589068909089898dce60183dff0aab41eb090541c35043591f5b437182861a2f389034dd27181a661a73a9034b44e0f9f8286ae0ab0eeb68799baaca87e6639761a5206ae76ad5e8386b23ea0866e3050c34c52712079021c478cdddc931cfaec180cf6dd0ebdc0f86cfe5d00ced8500cc4c65cc8888908999e10ab81721f781b3818d9f0dad3daaad82b181379ecbac3bada19f059fcbe66aba96db2a5502ab9dab57ac8fa821b8c0d330d39f97501e42972a0305f726b5435710274073108b0ceb3f330d050c3fca41cb09555bd24273429b40ef41ef56af1150435877591f5b433e0b3f9703d3573b7134182861a3b8030c334073443f29d7045b41eb3f9703d3ca232c1d12b72e1c2ce04487de06ce06367c36b4f67b2eb6879992427dd684e7a404de0ac6ae76aab683dead5eb23ed27c167f2eb0ee12a0866830508434770069562f680d9ea44e2c30fc3cad090dd33314fbac09bc158c1bdd07bd5abc15647d94f82cfe5d61dd410d5ceccd060a14468b8e281021dc2b6c1ebc3c8d079cf9dcecbcb85c14242e2cfbbd052cab9e6501cc671c7dec3f6c3caf2816dcfa5d665c631c56cc3f0c40ac0b3c70dc082cf97cf8ad051d022c1a0c35271c104c0cce30095d61070c310bec610abd410d010d61dd647fe4f82cfe5c0f4dd3315cef058464d0606d5868ee00d2097a1bb8deb8301a13fa0f3a1bfa20e0c0e0c220e0c20c0e214220e0c0e162e3504c42bf3eeb40ef182c1c182931c181c2c181c181c1ea07880e6120afe06ce0a0a4604de7dd683de7c1607a798855e3085f618838684c6b004af180826938e7f2ea24344306a48452e785b80a9090d554d56acf82cfe5d0bec31070d098d6230614d9994598e0e6010213b8ea99f59a16fad4b881d82b98427886985e7888789c1ad1b87b7e520a9a0219fcb8153e62077a1859f7581378d11890e20d112133190b30e0c10eabe0df046672cfe9c40ec2c1c441c148cfbad07bc0b3c4b0c4e0d68dc5def2901cc104c083e30095d61098d070c30610abc14242e4c20ec299c127c81410cf98d010d61dd647cf82cfe5c0f4f315ceea525c60a186974b6c0d33ad01cd562c1bdc158c416c443c99032d07ad07bd0d5d537d410d61dd647f74f82cfe5c0f4f315cee951480127c299c15c6069986974b6c0e2d3d9f49a14fa1abaa6f82d55b2821ac3bac8fece62b9dd0a090041da18c1430d2e96d81c6286fe3bbe0d1e1c0e82e61a764a1bd6220e0a4604de861681de0a7208271804ae83861830855e7b2e80867c1798093e1b7614ce10761726058f54180ea266c43063643032e7a5b60b10730edf59d721430acf0d3b2118571ca705094b068f022f050b06eb413b3ecf1d113d973e63c440433e0b7402a7cc049f25b30f8f0dbb0a670b935602b702c7aa0c07082b41c302578c020f0413355133621831b2186373d2db05885f3eb341975a4f59d70f6f0acf053f97049f1d3f083b0b93b6173f082b42af41c30257123ff0451354226311a22661821a24185342424281c18221c63e4c3c0c8))
            (.node
              (.leaf 0x366233b732c030712e762d272b362859276e255b24c0239621db21201e7d1c721b571ab1195c183e157814c412bd0fc60c6d0a8d09aa089c072c054f0351010b 0x207da1af9f1384a58a1ba811ad7b826f8703d91f15a179875b87bd882fce1f519f9d82a8219f31ac8fa157a17d9fd98620e1a13181998e2a557806ada1ac3b901b8b8da08dab2b9d889498c23ab0d0d31410e16d02c428f8e050b40cb3eab3e6342af180c41c354aa1c531844351818192f2f80548696170e850631267d367c86193686de08869a171c25e681967d56c8095e045e7b2e7cc6855e85f67f66188386066638a8078755e00a12b686b0eeae7663084aac3434c308a2385b40b9342c326c110c0d1d0a3e3b502dfc142c4bcd032cfb9cf94cfaac2a0c1d2c1bdc158cf65cf98d0abc610becfecc31070c71500f0ea88cc6060d4a1c8e4bb8122c8291812bd086f58541e93b2185a07782815bab58ec8153ba1fcba8219ecb9f31ab9db8c1430d1dc016559c2f8c931c615cf6dd0fbc2d2c310ca58c0d9c0c6cf86c140cce30095d0abe04f65cf98d6d0cf82cfe5dd16f6f56d9580add52b55cedc60a18698ea80c3da621b65ace3046b49eb40e1716833e0a1a5c9617c653a64f267dce12222a3a6ab2d2a0867b2e7cc6b0eeb23eb6867c167f2ee998b6f6b7b7a280676cac056ea8058f552a855eb004af180666041eae77e0fb52e30838c34c754069ecc3e8c513d054c858c559ed907598a9871090888888888888908af01f2d0f8659a0b9a06fa0cf8e828167886989c1a005fc9f319f059fcbe62019db0a01ab015baa5521578c062c012bc601998107f82899b121118e8c31b8c320d321650385a4f094b1317b641d662a61c66666661d29f058fb3d6bdd543f5c2dfd07ecf98d010d00cd52a8083fc108647dc4699064598d5086190b281c289f67a0fd9fd1a1f782f68b4b8c2b917b9ecba0219f059fcba019db0a01aa0163d52c4601998107f832899b1238d914bb0c20d3296483440df091702cf180c189331d1c1d3282841c42852f29a060ae9662767d9e86861a4286440e825e808e86ee2816312645ee0bca33ce5fde42a60c0684fe83ce7b2e80867c167f2ee880676c2806a8058f54855e3018b118041e0827e07a9aa266c488636430c6ec303ce59a0d1681c762c2dfd0fbc1434f65cf98d010cf82cfe5dd00a9f32d9580add52a8095e300ccc083fc1079c8c9c679f84180d6100cd44cc6110c6c8618dd861069ccb281c360693970996b397b7ad0389c19f059fcba019baa28d0c1151411410c0c1151510fe03c7f46059e0d0630c30ca6a230583c3c3c3c783d80d96430fc306830edf05094b413b4033b618588cf0541b42231218218618261844244424241951e2181ea0acf70db1693c41cc44ec6c4cfe5d0abc095cfb3c4c5d4ad0cd9998707078c59874ac7f01b3dc36c5a97107310c70c9b413b3ecf5a07050919e7232706030d0c872b671d5f408b3fcf3eb33d973e633e0b3f977402a7cc4033140354aa5802578c020ff0253550434961759de55b7b5b43591f573b71841c61a6392f903cc9b0b97d43d973e63408b2966511c66516619362e805482967f4e5cd6280e33965ab682761dbe281652e631267b2e7cc68086855e3018041e08267f9e81163a7610967dfe0c0650c8e2434cca2c48326c36832c583fc0f96a3c34227c859c2ddc542d052f050a5c624c615cfeec1455410cf65cf98d647d6d0cf82dd00a9f316def664500cc500d580add500b1ea9550abc603160095e300ccc104d5cefc1022c74ec837c212cf4321c267da5c60a18698e4ca0b38112586b52e3c961ede20e6827642ceb40e172e227633be218e171628ee2876833e0aa08788b0eeb23eb6867c1680662806058e08267d667f9e56ce446e41be133e23e006671804aeb030855e72a354a8056eaccb1baab6f798054ee87cc67b2eae76e3050c34c726508594091dbe827657eeb43eb41e0a113e127b2e7cc67c167f2ee8054f988066ac056ea954b004af180667e0811681f6190e86c4363643032ec326344885940d1363c4e0cfb9cf82cfe5f316231054c5dec61c986cc60986dd64afc143e2705cb054320db0fa321e70faf240742af18191d294e22242222222241aa18e06cfaf089f14075a1f0edf125311e31697068f16473e0b4033408b0c874561c21a184651241932222242262222b8088ba18cf38b4b85c59881a0a9a1a1adcd84cf829089900d82979ecb9f31ba0153db2b015bd521578c012b81998107b28998c238d90c31bb0e8c96e0326a9e14be818e3b6e33ce2d2e0d1e7d3682e686860ae96cac056ea954855e301804af18041fe085c67c7e0a5e422637860f8eca266308e3634c6ec30a325b80c985791a3895b9415886985e789c1a005828ae597f79ef19ecb9f31e220219f059fcbe65b2b2a0163d546019981079edb9f1f88df858f8a3f8de1b28998c238d941bb0c28c8e68c78366c314f3e0742bf0fd7102f3dc342af180c61951a731861e1c351e65821a1e1cc078)
              (.leaf 0x344932ba2f5d2eba2d692ca72b8b29be24f3232d21b520801f551e361cbf1b4f192716ca151f12f111490fde0d6f0b480921078b06f105ae045d03df03710303 0x1e7c326cf89c110c172c150c413ce7acea1cf65cf98d0bed070c4b0c0b3c096e7351d8158c1bdd0b486ca46c9ca44b8b20143f86253e181e0a1df6868651de399e85d6120cc647a623861c260a868306863e82360a8e047e0e06b4fce40d2e054681fe804e7b2e7cc68086855e85f67f6618838684c6041e08260afe179e21a62586b2d6059e848604b7380a163817a91c868834436ace632e30345dc0b9e6cd83fec51990999999886999998b0b0b07781d34c6b33e673e0a3a161a76217e1c26912a43038434344383044830a2c308844888844888304583c3501a123f9b8f9f9b8f8e0e0e0e0e0e0e0e0e0e0e0e2958e0d404469d82a3811fa0138b93a4e38c439ecba0219fd98209ce4718c0d1131a395b951716402a5dec34ed046c151c08fd69f9009c5c9d271c621d053c163a71694cf65d010cfecc104c547565e56d0d647d61dd5ced410cb0606d5868a0e600f219785c3865ba0c5923f932b8e3795fd9363a06d9f9ba0319347a0618a99864f82848f6183cd88fd825d8d3b9af782b19fb7a1f1833182a3811f899f8d79cb2d207fa0138688e18221825f82e582a18bbd887da18f9fb1a1479ecb9f31a1578c217d9fd98620e1a13181998107820988aaada1ac3ba821a885a1219f73a065812dce02858e05ab9dea472d29baac8f8c960c0d9930d141cc0204f168686b5c687be249646d619b684fe84867dce804e81feb47ede30ee34ee09760f36e643443c348e636244383483225038384383483901499b685b6158e289634b67cc6855e85f618863e21f60a860b96804e047e30c303846a6346c6524a5a34305c9874f8111a5b41ef0ac706f70a3f42833e2f5aff4243050b10fb51242242464181c21b71c5195c3e1cc07c9a160a16a5665866059e7c5683de0a0a460ece7b6e80b67b2e7f668448c43067c3e365da0910a3c0d1c142e70096d032d695c0c3c1b5d01acf98d0abc6031070d110606ccec60e3c0f26f9f13a17990a5ce1f5198836f83198187d37c02888c8e2821ab9dac3bac8fada1ae9fd986213198c0dab0d1dc01842f941fb2089f559415886985e7915d8979829ecbe220e18e2b01639f1f8a3f8291a119b10c1a940cb958d96d02c68391958425a0ab8e8ffb028d8703d91f15a14fa08da179890fb20511ce0d028c217d9fd98621318199ab015baa7821719f1f83e39882918c2119b10c1a940cb958d96d030476d6b2c369c38ec20ac5cfcf6ac12fca39c150c43ed073d6dfd1638a35c142cf94d090cfaacf65f10c50abd0becfecc700add52a8e4d4806d103d58b4148c708cc6060d4606065cacbb41721b7ce1f29a95982948a889d8cef95a78699886385c5a0d9a821ac3bac8fada1a69fd98620e1aa552b9d82918498c0dab0d2f96c81c70fe795e496e2ade2de667b65266813e256e8236a412fec8347d561c5eb2d625e67b2f883083860666041e38ac058e7c7e237e28fe0a4636466304c6285032e56d24d43500d93068236b40ec87eae7d56122e25e60a881e1a8366833e22a0867cc6b0eeb23eb6868a85f67f66aca954ae77e063036ac34945dc0710dbd032cf94cfaac1431070d52a8a506cc2e2c44ec742435647d410cf5056d0d61dd5ceca4c606d586928bb8102de78a1bacf3a811ad03fb053d83e781abd9208da17984bf890fb24e1fab9f9d9f31a17d9fd986213181078e015baa557820cfa0d985c5936f886392f5a207ab0c2118c90da8cb8cb8e30e96c83259e70a7b10f30d6f42f33e27025f097f9c3ea33f570d06df13670633030f406b3e633fb30c4263020f1c02b72141b30b8b26df10c725eb19df42336218352819183e2d9054a81f6b79e7c4e09be85e6c9387d46120dbe0c662956061f4df01aa0867b2e7cc6b23e2a7f661884c6066638ac056ea80787e03a626ab686b0eeae7663036ac3494385b408173badada0238cf383ada0f3a2498c217d9fd98621319fad9fab9f51812fa14f8a30e0e99138e8d8b21112121122111d14504668e427d5680d6061ea630306a3030323071e0990fbc255c390cf86c805414f65c24fecc0ccc7150443494a56d0d61dd5cecc606d5868a0a870b681225e67d56158ec80b960a86045e21f6823623f617962d66855e85f7541a881eac46630306a50c64a730091f5585bf84738c0c0c0c140c9417f8227d560ba67dcea630e23050770069f55ea032da98c0c1a941e97d81e43433d271eab2ff33e276c099f40fb1697239b0d1b5a07520eb70f7b097f105f3ea33eab0983596b12f305171b2037409f411b0d50433e635877591f42af42fb3fb341c30333020f1c5403c3aaf0440f1556573b318425561a1a618461c2da058)))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 0x423840513e823db33ab137e235cb350833e4315d30ec2ecb2d722bcd2a8826a0253d224621911ee21cc51b461821154612340f6b0ebf0d180a9507fa03e700f8 0xb43e8617ac38a61566241e1b5e8146b4a67e26c80bfe2ef67ec682360a07cfec110e3016828e7cc67e767eae7d4616a67d568830c4a68838832e730099687c2acc36bcfc4d0c2c2c1f5841dd65ac15fd028d694d5868ccf98cfcecfd5cfa8c2d4d051c602c221c0f9cfaad1061894d1071065d24b3c15208d916ffb02a0cd989f55ae7dac3b940c0e23320e34248fd82644ce37a6129e258e4d0e1a668636b43e241e4bb680e60bee15fe84e6160fac20eeb2d60afe81468d56b4ae0a06af64137e835e4c86aea0867cc68086b23eb687ca6a5a7e767eae7d464a0eae76177e7d56b9f6b0ee50308308cc838d0923f60a166bcb42cfb3c9ddc9bfcf89c4b1c2bfc16bc37ac2a0ce50dd8143adc3ded046cb9cd91103ea9010f84a4fd5cfa8c288c135d066d69cc9826fc137d5cec0d5d0d5d410cc5647d6d0cfaad73ed61dc74c61061199071a1247ec15203185cd852d9f71876d828491dd96859e639f67869f318d1f9d9fab9f51826ba0cd8781a14f9f49a0d7d904e1aa55032d8a11119b122110e9a319a0c2629e0f8ee0427c750235a4f403321b51864261c664266666426555f1cb07c9ef5a1704c7101b142b099f223740fb41af403354aa1672d22c6371f52a181a2a2a1dc06c874e39e6091685960f667c4e173643563eae16ee120a7b2e7cc680867eae7d4609ae83364a0e177e1e06853e7d26835e137e09bf641386a95417961ef61d6ea44466c48843e68c6683098a783e3039810905b5bcf3ef2f3e1d4c18f7c58048b0f912d90a5a07d9f138284f99c139b049fab9f51826ba0cd85df8781a0d7d901ab84e1a019b2032d85e587bd875ba9111992122120d9a30d0c16313396b8ca10c0e6050643d068d018c50dcdb1cba1c122c68fa8cfa4d06bec8196c2f2d490cc6061994d0a0f06145c7498b077820285683468706286e445609160a2e3e28ae1a66853e4c7d26835e55ae1e867de324c4848c884304ccc304504664ce5a50c30f8b0159ac3400b2a7b225b40fb3e273e9341af3f8b3ef19266246461826661822a33242c64286187c1a3e0aca5b5a4f43df145739a31877161f0e53250709c32e7304d705225b1f57214b40fb765bcf3e2706df1367063302c7545604cb0247b204f7097f643ea33f573f3b1a5a533eab08f308b30a1f04df07cf04533e93429f40cb41eb4357030f06d7406ba63f87f850433d973e63591f5b43b9d95877573b09182861a2938f030b3ce14f6218e6c3d56d87cc67c56835e08a60f9e09be7eae7d460996a54c5a364665050503030503c343980f1675c6ffcabbc39bc78dc4d1caaec2e1c28fcf9ccf8bd68cc140d1c37df50142e70096d032d090cb4cc22ec82ed053d09ccf9bd695dc42c6c58dc0c3c1b5c216d01acfe1c25d4083c310bed0abcf98d5ced61dd647d6d0f44606d5868ee00b2a2e047e81fe383038e238a638303858303858303d80f96b2c68cc483d6a3c0bac384c17fd0c7c14247fcc522c560c542d052c34114c0a8f93d1084d028f581d2c288cfa8cfd5cfcecfaacc40b3c2f3d44f98d0becfecd95b6a7256d0d647d61dd5ced410c606d5868a0e600d3f16487609b63466823632b27e8086855e838684c60666041e0afe179e3416a61446a5ad3dc80c570835e60e06267e047e0a8ee83c430628c68632684c304c94d43780f9031c212c72ad0d4c691c306ca88c296c653d010d0abc6031070c104c434cfcec417f58f8cc7fcc5346cca069a0ab40f35fe7cde83ce348e3f2e1e4608d682363d465d5e86861716157e26d67dde0a2a7cc6855e3085f618838684c60666041e21a67eaea5ac8426804fe9c80e060a8e81467d46059e0e967d564a8ab2c33ab686b23eae777ab0eea0867f663036ac3450d455c0790dfc74a58c221cf86c2adc14306c25010d0abc6031070c104c15fc2f3c434c4b0d65acfced4b580a8c1a5c114c44151f93d1028cfa8c0b3d084c1d2cfeccfaac85557666e56d0d647d61dd04083d5ced410c606d5868711a8ab8102fff0d07404b11404342af180c41c3033304131a0a238404530d470edb2a230c1b1a47050d0547e4f4020f069702a3421340a33ea302cf074b3fb3d6523eab1d596b12c310d30bcf057f3d51504359955877b55b43591f573b1847561a1c46a2ae040e19a12b9ecd8f11ad4b94358e9d89e39f59a1a1859f921d8f51826d85458ccb8d19a08d82a157a0e1a131819981078d1fab9f51851183a5cf2013fa720315c20381811f82a3a21133122a8ca1a29a130c1320e230d0c14604859f8235878b9fab9f51a0f9111110c121111695782a59732eaf412f09170cab41b343433602eb054305ff0e67431f42fb3fb302cf3f573ea3105f074bd632e1d19571e2b73a3a281dc05cb2e6825e122e1956836686860e1e05d60a860bfe1cce863e0a7d4e85f6041e7eae20bfac8427e9c80a8e81467d46059e0e967d561a5a82930ab686b23eae774ab0eea0867f66308eac34388d45251a0910c4c951ca0bc653c2cfc3c5cfc8c17110abc61070c0ccc083c104cfd5d49084c1c0c4cfc114c08fc151d028cfa8c0b3c1d2cfaac24a4f516056d0d647d5cee8561dd410cfecc212c611d5868710a128a4a341438796319039ad738fc588978d2386d7a1a1859f848b921d8f51826d85458ccb8d19ad4ba08da157a0e1a1318199810782bf85e789618d1fab85a98511882fa96b2109cf7a720315c2034b8d798381899f811f82a3a0519f51816783a59f55829ca0beada1ac8fab9dceac3ba8219fd99f538ea99284258c0dab0d0e2142411494682a407316d741df4343256b1c6b196718cb411b051363084b11073e0743730905730d8f0efb40ef41ef0d1d8e050b9c025b40cb3e5342433e63404342af1842fb3fb30c41c34263020f057f10d3596b02cf434221a2183561a197181a2ee064daf40874073171f2037057f10d3319421a1a641a21b521e42866312928d080)
              (.leaf 0x3bd539ee38db361c34013346323f319c2f3b2c642b15298f2904277d23361fd11e481d471b2416ee15ef1389117a0e410c220b4f09a708f60763066604c60236 0x18ec2bec1c0d057d42fc164c449d69fd02fd090cfb9d032cfddcfa0cfb1d064c1cbc0dcc25ac14fe5d100ddc640a0df809fc3c1c347d89109099ceec0e285f838b82d22d3fa31f8fa03f8aa1219f739f41a0c981b984b584a0db123331e501859e315531c9b167b59d7389b090b11db1a6321370baf0e1b415f40734d1f3f7b3d8f40bf42433ee740cb030b06b73f773e833ec705a3072f0a430373096b407f1e3f1f5ea8b0460787a4055f05931dbf4651c1f3653af0348176a3f6897e2fde128e325e80e681de08861276180683deb4f60a121a6e8d6151cc7e3e80fea26e86aea07ef67b1e84867dce8196184e06160d6e1a32cc48ccc794061342c157cf73cfb9c78fc7c34dd15860ac64b061a0aa012285fad3d838bbf3921219f73a89ba03f9f8ff32321aba065828cb31233339dd81a435740cb3e5305a95b43591f5043182861a3b8028fc5826d8501a08d86598227a15b8e2990739ee982838dfb09cd85e782bf9effad298229899f8d798315f20e4f14851185a99f518d1f55a821ab9dac3bac8fada1ae7dd2ce940c1430d1dc01843770f971cb742b7051cab28ff150b3f33092af33aaf24b7427f113e634043993f3b3ea30b532d405b40fff44c51373f0352d65a531c3e1b0887f603e73eab5cfb5877071b3dff0453573b5b43a1591f50432528182861823b803480967cf60446807eb42682361966089e80b67e06244c34c46e44ce243e2c583438c385858454544dc1493bf84db850b81118ccb91f186598c8b9f9f829ecb9f3182bf84d7a0f3988e12123aa310c10cb8d0c3238e92172e0d404a498f42b711c1841c1a2381c1e3a3a1fc060931e82460a12ba367d463a81ffe9acb4a6387d56b9f6b0ee0e367bfe08a6ae76b68722b23ea0862a503050c304d459c0796b7cd9acd86d0b3cb89d018c970cf45d0afc44fcb77c387c6efc78fc7b3c472c285c8c1c088c136c665c280d00fc8f8ca70c32cc645e40fcfcf65cf98d010c68fcecfd5cfa8c2d4c288e7871009d016d03ff9018ad32101c0d44dc114cfc0c15fc2f3c4b0d4b5826bc0a8cf86d051c4e6c7bdc221fd8444c1c6dd99894c8868d04865864e8a0ab81b377e227e2396044609b6332e8236089e0a2b062a167c667cc7027e767eae2b3dc80e06a26e7e060afe05467c3627363dee110e2226120e37ec135e7bffaca42586179eb4a63808a70899e881fe80b61a7d467d5712ba36b9f6b0eeae76b686b23ea086503050c304d45255a0897d3113f438f1e8f1cb75a97412351373e1b4147139b3dff3e333f33424246618422264424235642186461a43341a28c0a0ac1a4c7ad4ba09182b9a185a077989230c20c232120d19490c3216160c0fe044429707af1bcf4273429b40ef057310773546ab40a35a57053e2b429f24bf253b149b414b5a7343570d3d5043573b591f5b437d753ea3093eab5cfb58772818286643b8030b0fc55bd67fca4cd09fcff9db4cf4c29ec85fc431d0cecd87d5c852cf89d74b4e47c3d0c3adc3decab5c8e1d046d103ea80b1d500add5900ccf65cf98d010d746cfcecfd5cfa8c2d4d054d052cfbbc526c1b2cec1cb0dcd67c938c9a7c92fc250a7cfa4cf8ac26fc137ec90d5ce415c55ced410de5647d6d0cfaad73ed61dc74c60a1990ee00d208db22b2885fb03eb9eff8265a821ab9dac8fada1ae7dbab68c0e9b1b9dc0167c4ea04684e6edac3ebe1d6e1ef637c68d568146b4ae8236056e0f5e29660a5b6409be835e7c5686ae62a0867cc6b23eb686ba36ae76e2d27e767eae7d467d56b9f6b0ee5030388cc838738079018c9aec2e6c376c296cfb8c3b6c15046c196d103d5894d4f98c68fa8d69ccfa4ec8a50d5d6d0cb4faad95b5746d73ed647d61dd5ced410ca06071199071a0af011371e46ee73ee681624fe7f4683ae10be13de0a360f8e7c7e0a587e12286e20b609161a7b2f8816a61446b4e6853e7d267c56835e8066ac058e17961e863a1d6e1ef754a806af6409be137e7d467eae7e7680867cc6288466c4884434668326843c78a76503b81110e0c86ac7aac8c9d85b1681d408cf65cf98cfcecfd5cfa8d0a7c98f8ad06bc1f3ec8091c0d5d00cd52a825fc196c2f2c3d0c518c6598874d18cd08a068a15cb0a0770212d0f84a0d7a0198a22aa0d210c0d20e10f214130d110f0f0f50486a0a8118284a0d7a01987a188875b87bdd52a01abd9026f84df9f519fab9f9da0219f318a228cb220d19a0c9a10f1c229d940ee0404b1c34cc1f1c995155069068787878ce47878787a81c2d0b84f793bba81191dd9f67829f019f319f9d9faba0d7d92019aa5507bd875b87a18a0c8cb0c0e9a319a127229c1940ee03c7d5d34f89cfa8c137c0d5c25fc196cfbd464658b4c68cd20710a0a0e1f1601f27bd685c9ddd408c8eecfb3c4b1cf89c2bfc16bc37ac2a0dd89906bd00ccfbc511550690861910c646990a09955070a18631602a244c4b1c341c483c53fd01cc2bfc17dc158d0a6f5965ac15fd1aad028d695d010c68fd5cfa8c288d69cc98f8ad06bc26fec80d5c150d5d6d0c24faad0527e573ed647d61dd5ced410c71060711991f0af0102267094f2687431b5a1f05f740ef0e67d6107725db120f46ab40a35a5740731bd36405ff177b3f633e6340433f3b3f573ea33e2b41afb20357144186244221d3419718192ef064))
            (.node
              (.leaf 0x34dc3455316630a42f212cfe2ad92844274926aa24db21e31f811e4e1d5f1ae81931185e161f130f11b40fd90eb40e260cc709b606810493041002350161006f 0x83de059e83e67f663e343a5234347300796adcb4fcbf4c12fc172c606cffbd031d068d0fcd074c1e6c3b1d00acfa8d02dcfd0c4d1d6028fcf8bc64fdecf6cd02fd090cfb9d032c309c0c2c6031070d098c096e38f8fc5fcc6f0ca35c14148c249534fecd865547d888871960be80f2d41ef0767043f028f3d973d8f030b1186623c5533a2ed04083de0ac652839ebaef7016fe087e051e7b2e0a1a7ef67b1e84867dce184e06160d6f1a7f66b28a3a3ec44438cb85dc07107bc1c7cf73c261d068d0fcc1e6c3b1d00acfa8cfd0c4d1d603414fdecf63cf6cd02fd090cfb9d032c309c0c2e2460fecc31070c096e39550464247d8888718a8e8bb81026c6810e83a60f3e114e0f363ade816e7cd618c60ae62516853681de83de938e059e83e67ef67b1e817e819606163085f67f6618838684c604b68323884e36cae5c85dc099433079b3e7740b728df410f42970fdf0c630efb2a87429b40ef41ef49c741f3050d0b97110b1253084b1d3b0b87408b3f7b3d8f3ee7030b1842fb3fb30c41c342631eb781025b4d39111f62221c65932ee03c87e7e40f0ebc7e3e80fe0a817e81963018838604b71ca3e344ea38a68750081572c300d68dcf63d090d4c707070714d10e701121f98221ae17aebbaccbdc021f814783f19f319fbd9ec7a05fa121a0658185835bba8c0620e1812dc71682a04585c3a08fb1110e31597197702264f96c382b19277ae5d98c384869d8286aebb82098381821f8147a0219ecb9fa18888778331f91082a3811fcb2d3f3901bba2207fa02da013cf1fbd9ec79ed9a05f9f7386138185835bb88c217d9fd9a0e1812dea471e948fb120e339dd81865ee52de1b4e3a5e28ee6c1df67f8e7e4e3d1e399e64d67b66817e8486184e0d6e3085f67f663d6e04b7a87ec6297e7b2e7cc637ce051e087e041e32383aa43e30accee305083445ad6310101062c34ed0cbd40fdecf6cd090cfb9c309c0c2c1add44998608b08646c8a10e0b08b08b06f82021c98a298de3a0459fbd9ed9a1219f7386138185a88c30c0f28f3c95f022439314531bc73dcf050d46df0ebf13f3079b1d6f402b3e7740b73f7b3d8f3db342433ee70c27030b42fb3fb30c41c3025bd49e405b40ff440ecf0377725a96418314bf0663196181b1b743a62ef04484fe86b6b5c628ee833e1ff6817e819684c71c8dbe061604b67dce83867b1fa81885f63e3043224884326c708470847050c874858bc129091c1e7c5b3ce1ed009cf9dd00ac710710ec465c74d21a0768162063866d8a3ba0cfaccf87fd87098167a05fa0658c3f4b1fb191e98d99a05ba01587418eb7a36f83cd8185b9012d9f73a07fa0e19ec7ea0601bba17da02da22178d8dba1d317781e45f8bfba0ab8a0b816783f3a36fa1cd8e93a06d83cd8eb78763a0159f3b9fefa06b8288a87ba81fbd9ec7a05f9f73a0658185835b8c217d8620e1a131812dea47049fcbcf2013a02da07fa201bba8b93f2d4b06a3811f82a38e8fb120e33a597c01c5d7743f3043f028f3e633d8f40bf40cb030b06b7180c41c3025b8e3f97405b449631c62471b74182f2f8048baee87e6087e051e7cc60a12047eb4fc050606ee8881fe80b67f2e1a12d60d56a07b1e817e819606160d6e923018838604b71c2a34ac4838c7940617f71ee31d272fdb40db3fdf503f7b030b06b7d48e05a31a52b529341c1c18182828298064ff7c5ebc1c0c08fcad474e06ce06606e01120f781678631accb9fef82338bd7a02782888ca81fbd9ec7a1218185835b9fd9835581b98d2b33ab329d781a7efd6add07bc3f0d074c2e1c504d0a0cf8bc243d678db02ebc386cf87d077d01cc4d0c12fc172c242c78ec43fcfd8cfded02fd090d032c1adc60fecc31070d098c814c096f5238168c290c1aac0dcc25acb08d271cf63c0c2c695990c6d9520bbc102a06315683a62a8e121e31ce7c3ed880e62cc612163c767ec67fbe08ce268e387630fe2826147e85067ce6065eb32e050e07ee085e3a867e76340a12222a4212d606e614860e5e0b467d067eee52a07ef67b1e817e84868196184e06160d6e6a3ec48ccc794059d38a7d82c988938105a039ad43823385d7845da027849f738185835b9f419f63a0c982d1839784b5869ec79fbd82888e81b992a121988fb1233311e401859971b6f028f3d8f3818181851839f038b4f631ce3936b46e3cc6b3ae426e175e208e80e636661e9e7ec684867dce06160d6e7d060b4606e612d60a122a3a7b1e7ef6523ec48ccc4b25de07130e809eb46e15ce087e83e68006848606e66e2838ae38d05b8079fef944991ad821f8482bf0141a2202da8035b909fbb8a8fb1233339dd8185a2708bb427353c5195a1e2d8034)
              (.leaf 0x3366314730c12e822cdf2c2b2b78293d28ca285b27db25c6233120751fde1edd1e031cdb1b01182f153e12d310b80e970c450a87071a052f03ed025e015a00d0 0x212fa0a985179f67a0af8482c990158395a045828c25885182d1911fbb9ec7a05f9f3183f18db79f8ff35401e3dc23016581ed83d18c9294af398fa8c20e2130eb9cc0227d861ab4f6a484844444444448587300a96a8ceecc37ed027d689c14386d01cc427cacec3e9c770d054c34164c6a8c1cae90f63d02fcfc7f9aa118fddd01dd064c168c1cbc290d1586c9189c48914c70788b06868b187b8212d51a16f9ac78e8f8dc784838e4ba1719ec79ed99f8fd42301659f2f82afa2890f120c3891121990d30c1198c31310c1e0c536054695a0f7ad3d9ec7af398ca921211111111112161cc02e43870593072b221f71a1a552c2c1a1a1a1a1a1a1fc070b2683de851e09562146447f460a1219ce2bce7c7680e61456128e127607f61be61807987ef67b1e7b66817e7b2e7cc60fc67e3fcd50078e8c059607b6323630832e30a30e730099675cb2ae09206cf1b4cf0f06b01020f7b020459b8d0d16160f97c81e662d29e49ec7a20e0c2140c28c1cf8227e0d0f6d0b2c5a6cface35068c0dcc294f140f1c192cf65c1484f7f8108d0acd0a8d045cfb2c2859050d240c2c309d032cfb9d090cfdecf6cd02ffc47c610718f280b35b6623e63d65e96b3c61b1e2aa68536b44e5eae175e41ee80e69a3e8d50bc80feb32e06e60e5e0b4683260a7ef67b1e7b6684868196184e06160d6e8286854608463ae7da040ffc8a723a3e30838c5475006960e2874e208e7c3e84be0a121a1f2e249681de838e3b964abe7e862222162d367f9f0a83462a7ef67b1e7b66817e84867dce8196184e06160d6e82862c147d96822e854685660847d2040ffc826a3232c30838c54750071008d6bfd19000cf63c7060715d0614d0ea01126ee874eb44e27a61c967eae84867dce0616a288c303483caa87062783c5300d17eda1d39fef93599fb1a830c30c30c120c2b93170ea8d0d994c03c542039ad198a898c978bb3825391ada0819ec7a1218185835ba15181039729c29f3514781a7e26325e820640c6874e80168d6150bc24860b86ba624e5e284e7ef67b1e84867dce06160d6faa2c147d968546040ffc5a0a32c30838c54d657a0815e988e19fb18a87a0339f3d9fefaa91872585d7a0cba001862b96cf866d9f7fad13a1ed82bb86299f99829ee7848a8ca54b3f22281ec7a05fa0658185835ba0a18b051f65a08ba151a15982118da7e8ff148e8f8c20e339dd8186f5c95cc830c85bd0b7d0d0c3fec490c543d019cfd0c129d689c1c7c1bed057cfdecf63d02fd090cfb9d032c0c2d050c5828fb2d045d0a8d0acc108c6d3c081ff8fe5d03fd11c9f809fe58312c54f73cfbdc5f8c659c51871d0b534af41221ed863fa077ad1382822783318c7d8b418ad1a0af84b2a81fbd9ec7a05fa0658185835b851fcba2393f013fcb0625a506888aff0da78211a159a151a08b9f658b20a190e48f8c20e33be95f01c41c70f9720c3198b0ffb0d93150f3f431b97071704a70bdb226f3ee740cb4143160a3ecb411742b3020740ff729671921b1466242511a62511c1821e1a3e3e3e3e3c0a0cc583318b418a3396b79fefaa918dcb838b85ed8801862b8efb866dad13a0e3873182bb8629a065a0a18b051f65a08ba159bf4b38cb3ab312128d8f8d8c10e10c70dc03c7fbe18ae3dc6b44e86ceb5ce0aee17060b262a0659ae35ce7e6682be148e1e0e050614868326a0817e819606160d6e7f2f3c881d9ee4fcb404ff2c94aaaa434c84ce8e4303030f83f40d141a0afa0e382bb863fad13a85f838183259ecba05fa065a0a18b051f65a08ba151a1598211ff1fcba2393f013fcb250fbab0e3a0c1cf81c781d031c7f0c4a7c571c303c51dd067ca3bd138d3544104c2dfc1c1d010cf98cf65fc9060cfd0d1b7d057c151c08fdc91103fd009cfe5c14263b50aeeca48d098d070d0bec60fdecf63d02fd090cfb9d032c0c2d050c5828fb2d0a8d0acc108c75ced4081ff8347c611d58f280b21eb8221e60425c2a0d181e383f19f319ecb869fbd9ed9a05fa1219f73a06586138185d8a0a18b051f65a151a159ff0c20e1949184c70f8c23ab31de0187b2e8346122d372c7ef67b6684867dce184e06175a2c147d968547fc3052460b1c3e3062eac794061068c158cf65c1507bc24631c5a6ca68d053cf90c34e58638fecc61d4fdecf63cf6cd090cfb9c309c0c2ea47d890718f280b2a101ccb464bc4d1d040cfd0cfdecf63c0c2c1adc1546587071995d07930ae8143f43235b043f3f7b192a51d1b394c2ba040b870921050d0523113d8f030b9d3fb369552d1f62221c63ca030)))
          (.node
            (.node
              (.leaf 0x3219306f2e1c2d752a98287b268224c3224c206b1f5e1dea1beb1b0818b6183c17021633149013c212c312060fc20d9d0cc609d00859078506c205b703c001f7 0x163388bfad13872786fd950517870da0399ec7a05fa03fa19bd4582301659fbb82d1839785218355a99a8d150c2a913240c2e0f603043a3382b42df59e30dfb128f3e0f2a0a2f0e1b425f090b0f770ccb439b04ab0fa7503f7b3d8f3db340bf407f3f1fe65ea8b04602cb3f772205a34233351a22818561186183c5a1e1ce078956fa83de7b1ebce632a48484448444448587300b152f101f0ebb3e3b1097407343bf11730f7f0b8304d306bf050c13050f04ab0d2b07ab429b40ef090d11193b1d73042341173ecb163d8f40bf407f4337e65ea84602cb3f774077419305a30a4306ab1d42365714282657181e2fa054b0f837d85fba1a19fe3a1df88e789478a09967d9f399fbda05ff32f20c982d18397852183558b1f65a08b82118c9da077a14da18583d58695b0e1590ea1178c1615f02645fc58fc2f1d689c19cc3aecf8ed01cc3dfc734d0f9cf63d02fd01fd0cdcfc7ea2c1180b2cfddd01dd064c168c1cbc290c1aad8fc89955108861110b8af016209d9508bf86fd8339a04fad138a658a2990158395d21ec7a05fa03fa19bd82301659fbb8397852183559f6582118eb9ab2b9608eb9d401a78b10ff205743f3178718a325a7109f0d7714cb072b1bc7090505c33ed3092b3fd740bf407f43373f1fe65e02cb3f772240774193072f0a4306ab0d411704231b4f193b636575282651f1e192e90508bf8b1f85e3ad138339875d9f1da039896f87bf9ec7a05fa03fa19bd4582301659fbb82d18397852183559f6582118eb98495b0e168c28fb9417482050cc556c610d0e3c58fb2d045c24acfb4c610715d111110a0606115c70e0707e81f24ad0e3d0f9d045cfb2c5907bc42ac540c382cfbdcf73cf63d02fcfc7d180b2d01dd064c1aacd92d947c78f4af40f2147a0e18429a04b84a0058286f39fd186827583e58887d3a0f78a8e9092969fbd9ec79ed9a05fa03f9f8ff32f582301659ea2beaf398cab0c20e213161cc022428f12df05c305c7407f3f1f07cb04eb271b21a193a53b31a2c2a8058b0bd6add0a3c83ec214d025d048d002cfded02fd01fd0cdcfc7f997ac00b2d03bdd83e9c143c3bfc20cc0bbc1f2c13ad07bc5518f63cfbdc379c9cbd8d598918dc9947c7860b474aa01a2a376b3e3b282851b2828683d1eb048f8ed12ecfe8fc824c4f6ccfc7c3474144454b5b40b2ec178d4fded79cc6558610611098b0e60122e1a0059fa19f658b1f8fb1ab38a10f130e0c0c30f0c1e14c038428f555341c30c18071f0fa72941ef3d8f40bf407f43373f1fe65e4602cb050925652d0d150de75e7319566241844262c5b2bd050fe8c514cf73cfdecf6ccfc7c0b2d8d5860ac46147c7968aa0152e19fa1a15b85dd9f2f9086f9a0d7851fd99fbdaf3992b0c20e21150cc14c0247437cc28fecc15022d79cd6484655861071098b07cbe413300d689c134c583d0a0d0e9d0f6c772c170c60fd0c511c452c108d045cfb2c59050d34fdecf63d02fd01fd0cdcfc7f997ac1180b2c54ff3d022c5a6d8108d58610a0995c607cbe41522fe3b96c02ee62d3644be80160a0b865f3e1256a6364e286e7c7680e6216e145e13fe82767ef67b1e817ea280fe866e7e3ebd51608c0596bce632ac3083884c58f253e09967ec37cc6bbcf82cf63d01fd7aa10c8ad247c7070bc4e0707b01720b3152f23cb1d8707c33fef434343ef181318970bbb3e5f408b3dcf05058309a33e433f433f7b40bf407f43373f1fe65eb002cb091149413b09ff13373e3b101f14371b272b5340730a2fa810b7463d8f5e7319561841c4262c5e1b29f05487e63d8eaaa6838618127b1e817e8a80fe866e7e3fccbc0596bce682a619962c7c8632ac30830844474367ca5740b945e5480e6524e1b0682067b1e80ff51608ca3698ae3031251e07944dd0a7d69ed01fcfc7f99180b2d79cd59891890888f280e289ba14fad3d8288948165a35c01e3f31f8f9a83f1af399c960c20e2130eb9cc0205a270542b70bbb160b0c473fa30951371453055fa43e5f3e2b408b3e133f7b3db33d9707e343373f1fa8b003c7b802cb07a30a1b4556181c7126518739804cd5f8b3d8bf391758c0d83d7a1719fbd9ec7a05f9f3183f18db78a298d2d9f0598c9862394118b05884f8c97a3388c28c08f0da1e8c140fe038400b20b33e0b257b5aa31b271437101f407310b70a2f239f413b3f7b3d8f3e6307e31a4b1b6f3f1fa8b04602cb408b055f14534556181c711851877929f054)
              (.leaf 0x37b7367c33a9312e306a2eb32d412b5629e92761254e246322621f7b1ec01cf51bf8199518ea16c315981359118410ae0e760b870a70094e078f0603051703fe 0x43432caf09c359d73fdf401311330c8b407fe6a84851fb082708ef5061b3841d2833c18681e8050856e897612c63c5e470eb3ae22fe39663b0e5ef63ca70413fe82768686541f3623661f4e10f6829682a60a7ef6817e7f0e8026104e2266191611de80fe866fcd51608c0596c490b4a6bec67b1ebce66a52434303083884c7780810e1d066c82bd7dbd675c34339c14171c26ac300d6a1c1fec16ed050cfebcf84c30244540fded02fc209c44cc23bd01fcfc7f997aa2c1180b2d8921694d7d8cf63d79ccc4948686061071098a0e7012268d02eca947ed01fd46d9908cd987071061891986606e01d215b8c1d84d1afb79528fd8284d5860182e190578c21cda1f9a8205f84138477a03f9f8ff32f545823312411289130e0e3328daa9c502a40be13a68336b3ae19ce1d767c767ef67f0e226680febd51b0090e05de18061276541e1356903ea36ab03163780810d0c0ffd066d675c339c1426ac37cc300c24fccd40f6cd004c209c44cc322c23bd01ff9aa2c11921694d7d8cf63d79cc84548686061071098a06ce241425be6c856e5e36307645b61346bede7fbe54a3f680fe83867e663356446ac50a6c5438623030505834547037010921430a79ab3ae3f3e62eeb3c617d639b6216f04868654a3f60aa07ef67f0e8026104e2266191611de80ffccbd51608db0090e90b4a6bec67b1ebce61a83867e662f7e308e32383030830884c50367120a1678c2fac736d0d0c7e7cf97f2416a43e0c360cfdecfe1d004c322c23bf997aa360121d21694d7d8cf63d79cc25070cfccc5efc611c547060610611098a06d28afc162e189c99fa18da78b1fbd9f8faf580165b1ab38a14132b93c0f1e0ee02e64ec2dad0d0c164cfccd0e6c2fdd054c14241aac13ed064d01dc88fddd02fd004c209c322d01fcfc7f9979180b2d8921694ff4f63d79cc3470d46107198ef00e21b385c1830bb48211a08ba1cd9f138247870587d3bb207787db851784ffa09d9f67951ec79ed9a05ffc1fc39fadd30477a19bd8230165a41fbb9120c9839785218f658a0d835582827db12f731f8fa03f8413a299a8e1c29427964022439b04e70fcf40bf3f77221c35218218273193f2c2cc05880e64336145e87e687af50bc7e3e80feb4a609ce0fbe14860b467d067eee0a10d61f9e13b6800e7d2e527b1e817ebce7e25830838cc5873007166b3f435a5307e3407f3ea3053f7b3d8f5e73ed4007251e61841c662c39803c838e7b2e0aae0ac67e8683de0ff608b61d3682867c261887e632b643361b060a1350bdcc7e3e866eb4a6227ef67b1e817fd27d2e800e839613b61f9e389e10d642bce63cc30838c485873008101cc24f63c276c70608686894d147d310b0b07e01a20e382aba89ba0f78fa183fd822d874da0a19f098621c3a14787bf859385179ec7a05f9f4ba003826ba0e584ed87e78e278435a19b9f8ff32f0c9930e1489228f8d48f782a428f29d70ceb3fdf10b741035040bf3e974007116f0fcf086b1c1821a1a253194c1f42c8058b746b44e9d8e49ce9d66d80e0e078e1006084682860ae807a61fb636df887fbf9425b6052e2cd6178ea07ef67b1fb27d2e09ae22de1f9e58f610d622bce63a2c30838c485873008919b3dff2503a83eaf40730519bf093d8f09db086b0bc705b71be71a4b0fdb03d37402a73fdfca116f166b505e733e970d1d166241c6242c398044940c42dc91cd402f1c59ada07c60614ca060e0606060e0606601d33ad01cc1afea10cdd0d5d711d6e8f48158c09bd09ccfbad03bd07bcf63f34276c3f3c21acf82c6dbc3f6c30fc0f4f30ff7f2845bc59ad4179ccfa5c147459890709090b0e60122d3da0158b1fa1828c7b972da0398add9516f586c98ded83758d206d9fef848f9d2bac1b3f82d9a1419f17accb8299923181058c37860186fd833da04fa0278fe58b358a6985e39f05ad2986c8a81fbd9ec7af39e4960c20e213161cc01e427341ef2505072f3d8f5e73181952642226222242841974221822224223e3a68680ac9cbd6b9c3ebc7a2c108cfded02fd07ecf70cb9cad06c6d065d089888889088f8e9a1a02221cd8665a0a98a8b0582c98a2982afd24c86f99f61851f05828355911fbba08165a32f731f8fa03fa05faf39dec28c8d8c20e213161cc0225e3ad138483398282119f65d8b00b4d912f869ec7dcc0a03fa19bd82301659fbb82d1af3983559eb18d8c20e213161cc0226fd952d138517907ba0399ec7a03fd45823288d15152a90c1511616402a58fd689c45fc19cc3aecf8ecf63d02fcfddc1cbc290c78c7d1069065507868bccaf0182f07321340db333f39b70fb71787278f3d1b41a71b932a3f3e3f42e31dc718a72c133b433bb73e7b21eb243f5a2743f3439b0bf706730ebb0ccb41530509059311271453055f202b072ba41bc70d112d3d8f3db340bf407f43373f1fe65eb04602cb6d75ad3f772240774193072f0a435e7306ab31631b1841c4262c1e2fa04c))
            (.node
              (.leaf 0x35c634a431ed30a42f942d6e2bfa2a2827462524245c237b21b92099201d1e871c8e1b2b18e517541558140e11230fe40f610c000b8207b006bd04d702b000c0 0x3dff051341af41ef5f0b05056b5a5b0d454d42a31e41f3513d8f5e735f631841c663bc028e5e2776888e7d267b6eb4f60ab3aeb3a6203e0d8e5409d6160e18fe7dd685367b1e7b668546050e0fce15f611f6051e7d2e7ec683063666209e217e1cce1c2615d60ad6b4b61283e692bec6bce63c9a30838cc367520613bb1d87252f6c052305cb3f7b3d8f3db34183429b24e70c7f3fc2c4731e5611c1d3b1844971c1bc078b072a5f0b08e305190dfb3d8f5f6341f342a30287028f455e73391841c663938b030e9c726c164c449cfb1cff7cf7fc343c15acf8ad07bc41cc42dc64ac2c1c703ca81540f63d07cc790a8c0a1c2bec0a3cf57d8cd431cd0437ec311d79cc546119998e4e2c0c31fd07bd6a1cf8ad111d0d5c14b28cf63d07cc790a8c0a1c23ec31cc311c3444c4e4f57d8d79cc6119998e50bfc0d22cf03a7407314171e633fdf05072f05a341933e83503d8f41f31e42a30afb028f0c73090d2d355f635e7324f70aeb391e5b51841c663942ff038fb4c448cabdcceec726c61fc9bece43c8b3cf15d07bd660c318c23fd40f63d07ccfc0c790a8c0a1c1f9c2bec23ec0a3c400cf81d027d065c3d9c676c61bc311cbbbc349c30ec2bac4ddc796d064c1cbcc60c7507106147d51e0a3c1622b3e831e5b05933dff2a41ef5f0b0c57192b0c633fdf1f8f2607086b1c4f116f41cb3e97503d8f41f31e42a30287028f409f0c730dfb0c47318181c1c51651f54b2c805486b113dff08e3090506735e731e42a32d1841c66394c2bf038c1fa18687418eb59f4b9fbd814794af3983398c20e331c8e1c15f8204567dd681debe1684c686ae32b63f1e4c0e10d683960a7b1e83e63c8546051e42bec6bce632813e18e60ce6109e4a30838cc726307257e089284c60aa07ef67b1e0fce15f6051e3a42bec62a1ece33b6bce63083884c726307257e091a888ebce60ce6308cc84c729857e07916788b1a185829f75a14da077af858bd7a0e18c1f81a1519f03a0cb84278aa7998c20e23aa130e13298c0e0e98c3e160c6046721c08ac229c448cfd0c23fcac8d6b4d07ccfc0c790a8cf81d027d065c31cc349c30ec19cc213c1b1c553ccc60699071087909944860719cc9930e0b0630262139a0f785b59f159eff9ec7a0f98f21518143847d8286398623af3983398cbb8427888c21232131ca615f82045643262e1e7cde16d610d611e67c567bfe109e32ee0ce61f060a18e6813e0bf60db689660d9e19ee111607ae104e802683e63c8546050e11f6051e121abec6bce630838cc5a71e06116f23cb3fdf1073192b0b072a503d8f40bf41f3028708fb028f3e07409f0dfb19db0c3b3318181e1a292c318385c2a1ca06888b40732a1e6306eb3fdf091f22cf05b3597f0c3b07930d27186f0f670dfb0297160340231fcb166b0bc7503d8f41f31e028707e7028f31971841c1c53af03ca952bc097c16cd665c264c300c37ed12cc1552ac534c6423bc209da4f63d79cd7d8cb06107198ef00c21a1830b8c9d85b583958355a03b828491798d8b86a98e6d8bf9acf1a0a98682d987c1875d88a4316c03e581bd8165d8542f731f8fa19ba03f9fbd9ec7afb19fc3a00984138899864585e38a69aa558a8477af39b28c8d8c20e331de01c556f14cb43db5a2718a73ff3183f433f7b40bf3e0b0bc7166b41831181822a227721a6182f2bf06cb3ae173e12c680fe8316e5a78358f007143342fb19ef0c6b052f5a7b13930f53163e773f43117320af233759eb154f0673087b020b19db0f673e073f7b3d8f3f8740133e0b166b54ab43373f1fe65ea802cb037b07cbd86204873e3b0ebb0f8305b30548b0407f14d308ef08275e73595f6309191b1841c663938b040a952bc65ca06060a065c6060a0b201732d75adf04c715671c2f3acb29bb19c7137b1bc73dcf40870c5704a7052e7b0adb115b823fdf2a51fb6519ab195b118f3f3341c343f30fcb10bb086b1c4f0fcf116f06b341cb400709454862d846b0a85ee63f1f4337407f5a53503f7b3d8f40bf5f633f874013082711330c8b08ef515e731c181841c663bc0388246307625be091e81deb3aeb45e83863089845c666363c3c36678f0f00d116b84e9a0cdaceb867384d5acf182917987c19f1d848db5847984598a9fbd9fc38899a03faf546c0243ad29afb19ec7af39a49e8e0c0c20e2131de01e42c720af20cb2d59eb0c030f670beb3e0740bf3f870827407f3f1fe65ea8d804870be708b308f31b6b3e3b0f83101f0511395a535f633d8f455e731c181841c4263938b044b1bf559eb0c030f6740e7093fdf0510b7822a503d8f5f633f87082708ef407f5ea8b046d80487483e2b114b08b308f31b6b5e7336561841c423b4f2c8048f144bb09ab18533f7b08275e73566241c2223b4f691df04c)
              (.leaf 0x325e301f2f482d382c1129b0288b269c23fa22cb226c21311ff61ecb1d521bab19f3193018b5171d16ce14b7121410210dac0c0209640870058f044303d101b1 0x20e3880383fdad1382965b82878a9793c39ff79ec7a05fa02da07f862781bba5732f5426a21ecb84778229a003a0e58d7587e78e2787e587ed9701a2a8f11310c8c20c0d9597482e4387ea823f973f1f045303db07a3191d1a2c51c33e731a2c28e05c82599b43873fef2d43195b07bb4007095f9f050d27df0d8315e7415340bf3f1fe65ea8454403c7045303db07a3115a534d5f633f97793d8f5e731846663e4d2bf034c0ae7a8a83267e3fccbc8288078e07b61ab4a692bec67f2eea7b1ebce6a308c48c7c718069a7b599b2de32d4307bb1c2b5f9f3a8f42b7509e0ecf0c4f3d44c41be71a4b133f03c704533e3b15e7e827df375f101f050d8307a309a85a53455f633f973d8f715e7361846663e2a2b2bf040fc58673884384a390f5921fa84f076786278d25899f9f1d8af3880f9420c3415a0e0fe01e412318a7042703ff3f435f9f0d830b2be82a825a270c7f1c4f41933f8f3faf053f7b405b40ffb046355a533d5f633f973d8f445e73691846662a1c38c03483dcd8fd689c2fdc12acfddc14257dbc34339c5eac407c3aec360fa04464421c361c24ec0fec37cc87ac90fc7540fdee79016c3b3c313c0ddf997aa04f3cc5694ce57d8cfe5cf63d1179cd9461199907870e300e20e39f7ba89ba0918c538213a04b9fa19fbda05fa02da5740c0c2330c221a38d16159794c0324a6f0a475971b2a1d52dc03494de824617ee4a5e239619b627f681b73c279fd0523838ee883030303030a563050a6503035812147ec113d10fc171c1fed07ad689c14268e0904eca941016d03fd12c11946ca8cd9d1c7130b201225378d9782558275b02185a0779fbda05fa02da07faf5820d9849da40cba30951160c1640245fdc13ac143c20dd689e0904eca82cac75cd050cfded016d03fd100ddd7ac1184f3c0fec24ed46dc6cca11c70e30102d13c1041b95026985959f658520a182a02da07f81bb8625a573582301658aad298eafb19fcb9ec7a22f39a48c2312320f0e1c601e410288ad9528fdf404fc868435a0039f4b8aa81fbda07f8625a51f8ff32f582308ad298cafb19fcb9ec7a22f39a2b12312320f0e1c601e5ecb58af5a27405b4007045b281c4181b351286732a2d8058a2c694deea38cc38e365454545740a167ec07e4a6e2d36c443367d3612567c867ef6817e7f2e80b681fe887e3fccbd607d2e83961f9e1f96323636238a3085671809142fe90f46554bce300b2147855f84ffa04bad51a8878b838e69b11f6185238141911fbbad3fafcfa05fa02da07fa201bb9f8ff32f54230165ad29afb19fcb989ec7af399631231211121df01e7ef189b1e9705a30d0727bb222f44472e5b3ebb5a7f0aeb11bb4137050d16cf0c7f083742733eeb430b429b40ef110dbf028f08fb0afb42a31e3f0341f35f633f974027440ecf03774a2d5e732b1841c63e38c034b36643d6487eb4fe0a0d8e09161d7654a07ef6bec681fe8806ee83e63c85460fce11f6051e1b7e7dd684e618febce62d9e52160e121a5630838c7c8710071f47132f0d1b0283072f05a327bb1e3344473ebb3e933f7b3d8f3db340bf405b0c4f0afb429b427308370c7f05e80ebb279706c7101f2a028f40ff44255f630b070941f35e732b18431963e438803ce3c2fdc122c12ac168ca834238d070d7d8cfe5d009d03fd100ddd288507cc790a8c0a3d03bcfbac31fd79cc2c1cac611d58a4ea40d25e73fdf594b1417063b148b10df36050a470f070283072f05a341933e8309023f0d4703d702cf08e31eb741c33fb315503db35f633f97440ecf03774a41f31e42a30afb028f5e730dbf1d2b1841c6281e38c03c9a303a72a08a7e83f9740ff41f31e42a3332823c223741e23541a1e2bc06481d9983892fad4b9b51ad698d21ad578284d1899b885b887b84c1a09d951cc98cd9f41fa1a81fbd9ec7afb1a02da07fa2062781bb8625a520f99f818f03f3814786df8c20e19029af398471816781eb811f82a38a8eb0c23ab1e501866daced81c785ef854b8c65a0cd9fcba013a0f98f215186df999c0e233ba0f120c0c28f962c160cc03e7e863d8e44307ae365498985300713467e86071e084fc086ae0a216e32563f8e13068276540d8fd417be152e26ee8336b44e7ef67f2e804e80b681fe8806ee9483e67e063c8546051e65038ccce8a3c7180811370b031a770c1b27f3167b0f0702830a43072f3d8f40bf3f979e40274403774a41f31e42a30afb08fb0dbf1e71c287452a44c2b8048))))
        (.node
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0)))
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0)))
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0))))
        (.node
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0)))
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0)))
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0))))
        (.node
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0)))
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0)))
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0))))
        (.node
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0)))
          (.node
            (.node
              (.leaf 0 0)
              (.leaf 0 0))
            (.node
              (.leaf 0 0)
              (.leaf 0 0))))))))

private def packedStep (pos : Nat) : Nat := tableGet 0 stepHeight stepTable (pos - baseCount - 1)
private def stepMask (pos : Nat) : Nat :=
  let data := packedStep pos
  let width := data % 4096
  readMask 280 ((data >>> 12) % (1 <<< width)) 0
private def stepHints (pos : Nat) : List Nat :=
  let data := packedStep pos
  readHints pos 512 (data >>> (12 + data % 4096))

private def baseCode (id : Nat) : Nat := tableGet 19 baseHeight baseTable (id - 1)

private def boundary0 : List (Nat × Nat) := [
  (3939, 0x40000000000400000000000000000000000000000000000000000000000000000),
  (3940, 0x1000000000000000000000000100000000000000),
  (3941, 0x4000000000001000000000000000000000000000000000000000),
  (3942, 0x10000000000000000000000010000000000000000),
  (3944, 0x400000000000000000000000010000000000000),
  (3946, 0x4000000000000000000001000000000000000000000),
  (3947, 0x100000000001000000000000),
  (3948, 0x400000000000000000000100000000000000000000000000000000),
  (3949, 0x1000000000000001000000000000000000000000000000000000000000000),
  (3950, 0x1000000000001000000000000000000000000000000000000000000000000000),
  (3951, 0x1000000000010000000000000000),
  (3952, 0x400000000004000000000000000000000000000000000000),
  (3953, 0x8008008008008008008008008008000000000000000000000000000000000000000),
  (3955, 0x1000000000000000001000000000000000000000000000000000000000),
  (3956, 0x1000000000100000000000000000000000000000000000000000000),
  (3957, 0x400000000100000000000000000000000000000000000000000000000000000000),
  (3958, 0x10000000000100000000000000),
  (3960, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000),
  (3962, 0x1000000000010000000000000000000000000000000000000000000000000000000000),
  (3963, 0x5000000000000000000000000000000000000000000000000000000000000000),
  (3964, 0x44000000000000000000000000000000000000000000000000000000000000000),
  (3965, 0x1000000000000000100000000000000000000000000000000),
  (3966, 0x4000000000000000000000001000000000000000),
  (3967, 0x208208208208200000000000000000000000000000000000000000000000000000000),
  (3968, 0x4000000000040000000000000000000000000000000),
  (3969, 0x4000000000000001000000000000000000000000000000000),
  (3970, 0x10400000000000000000000000000000000000000000000000000000000000000000),
  (3971, 0x40000000000400000000000000000000000000000000),
  (3972, 0x1000000001000000000000000000000000000000000000000000000000000000000),
  (3973, 0x40100000000000000000000000000000000000000000000000000000000000),
  (3974, 0x4000000000000010000000000000000000000000000000000000000000000),
  (3975, 0x40000000000400000000000000000000000000000),
  (3976, 0x101000000000000000000000000000000000000000000000000000000000000),
  (3977, 0x8000000000000000000000000000000000000000000000000000000000000000000200000008000000200000008000000200000008000000200000008000000000),
  (3978, 0x100000000001000000000000000000000000000000000000000000000000000000000),
  (3979, 0x40000000000000000000001000000000000000000000000000000),
  (3980, 0x10000000000100000000000000000000000000),
  (3981, 0x4000000000010000000000000000000000000000000000000000000000000000),
  (3982, 0x4000000000040000000000000000000000000000),
  (3983, 0x1000000000000000000100000000000000000000000000),
  (3984, 0x10000000000000100000000000000000000000000000000000000000000000),
  (3985, 0x100000001000000000000000000000000000000000000000000000000),
  (3986, 0x400000000000000000000000000000000100000000),
  (3987, 0x4000000000000000010000000000000000000000000000000000000000),
  (3988, 0x40000004000000000000000000000000000000000000000000000000000000000000),
  (3990, 0x4000000000040000000000000),
  (3991, 0x1000000100000000000000000000000000000000000000000000000000),
  (3992, 0x4000000000040000000000000000000000000000000000000000)
]

private def boundary1 : List (Nat × Nat) := [
  (3993, 0x40000000000000000000000000100000000000),
  (3994, 0x200008000200008000200008000200008000200000000000000000000000000000),
  (3995, 0x10000000000000000100000000000000000000000000000000000000000),
  (3996, 0x40000000000400000000000000000000000000000000000000000),
  (3997, 0x100000000000000001000000000000000000000000000000),
  (3998, 0x100000000001000000000000000000000000000),
  (3999, 0x400000000000000000000000000000100000000000000),
  (4000, 0x101000000000000000000000000000000000000000000000000000000000000000),
  (4001, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000),
  (4002, 0x400000000000000000000010000000000000000000),
  (4004, 0x100000001000000000000000000000000000000000000000000000000000000000000),
  (4005, 0x400000000004000000000000000000000000000000000000000000000),
  (4006, 0x10000000000100000000000000000000000000000000000000000000000000),
  (4007, 0x4000000000040000000000000000000000000000000000000000000000000000),
  (4008, 0x40000000100000000000000000000000000000000000000000000000),
  (4009, 0x1000000000010000000000000000000000),
  (4010, 0x80808080808080800000000000000000000000000000000000000000000000000000),
  (4011, 0x40000000000400000000000000000000000),
  (4012, 0x10000000000100000000000000000000000000000000000),
  (4013, 0x10000000000100000000000000000000000000000000),
  (4014, 0x1000000000010000000000000000000000000000000000000000000000000),
  (4015, 0x1000000000010000000000000000000000000000000000000000000),
  (4016, 0x10000010000000000000000000000000000000000000000000000000000000000000),
  (4017, 0x1000100000000000000000000000000000000000000000000000000000000000000000),
  (4018, 0x100000000001000000000000000000000000000000000000000000000000000),
  (4019, 0x400000000004000000000000000000000000),
  (4020, 0x100000000000000000001000000000000000000000000),
  (4021, 0x2aaa800000000000000000000000000000000000000000000000000000000000000000),
  (4022, 0x10000000000000000000000000010000000000),
  (4023, 0x20080200802008020080200800000000000000000000000000000000000000000000),
  (4024, 0x10000000000000010000000000000000000000000000000000),
  (4025, 0x40000001000000000000000000000000000000000000000000000000000000000000),
  (4026, 0x1000000000010000000000000000000000000000000000000000000000000000),
  (4028, 0x1000001000000000000000000000000000000000000000000000000000000000000000),
  (4029, 0x100000000001000000000000000000000000000000000000000),
  (4031, 0x100000000000000000000000000000000010000000),
  (4032, 0x401000000000000000000000000000000000000000000000000000000000000000000),
  (4033, 0x10000000000000000000000000100000000000000000000000),
  (4034, 0x10000000000100000000000000000000000),
  (4035, 0x400000000000000000000000000100000000000000000000),
  (4036, 0x80000800008000080000800008000080000800008000080000000000000000000),
  (4037, 0x4000000000040000000000000000000000000),
  (4038, 0x800080008000800080008000800080008000000000000000000000000000000000),
  (4039, 0x4000000010000000000000000000000000000000000000000000000000000000000),
  (4040, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000),
  (4041, 0x2000000800000200000080000020000008000002000000800000200000000000),
  (4042, 0x10000000000000000000100000000000000000000000000000000000),
  (4043, 0x400000000004000000000000000000000000000000000000000000000000000000000)
]

private def boundary2 : List (Nat × Nat) := [
  (4044, 0x1000000000010000000000000000000000000000000000000),
  (4045, 0x4000000000040000000000000000),
  (4046, 0x40000000000000000001000000000000000000000000000000000000),
  (4047, 0x100000000000000000000000010000000000000000000000000),
  (4048, 0x200008000200008000200008000200008000000000000000000000000000000000),
  (4049, 0x800080008000800080008000800080008000800000000000000000000000000000),
  (4050, 0x1000000000000000000000001000000000000000000000000000),
  (4052, 0x8208208008208208208208208000000000000000000000000000000000000),
  (4053, 0x40000000000400000000000000000000000000000000000000000000),
  (4054, 0x40000000000000100000000000000000000000000000000000),
  (4055, 0xa0280a0280a0280800802008000000000000000000000000000000000000000000000),
  (4056, 0x4000000000040000000000000000000000000000000000),
  (4057, 0x10000000000000000010000000000000000000000000000),
  (4059, 0x1000000000010000000000000000000000000000000000000000),
  (4060, 0x40000000000400000000000),
  (4061, 0x1100000000000000000000000000000000000000000000000000000000000000000),
  (4062, 0x400000000004000000000000000000000000000000000000000000),
  (4063, 0x208208208208208000000000000000000000000000000000000000000000000000000),
  (4064, 0xaa8aaaaa800000000000000000000000000000000000000000000000),
  (4065, 0x40000000000400000000000000000000000000000000000000),
  (4066, 0x1000000000000000000000100000000000000000000),
  (4067, 0x10000000000100000000000000000000000000000000000000000000),
  (4068, 0x8aaaaaaa8000000000000000000000000000000000000000000000),
  (4069, 0x400000000004000000000000000000000000000000000000000000000000000000),
  (4070, 0xaaaaa8aa800000000000000000000000000000000000000000000000000),
  (4071, 0x1000000000000000000001000000000000000000000000000000000),
  (4072, 0x820208082020808000080020008002000800200080000000000000000000000000000),
  (4073, 0x2008020080000802008020080200802008020080200000000000000000000000),
  (4074, 0x200000000000000000000000000000000000000000000000000000000000020200002020000002000020200002020000202000020200002020000000000000000),
  (4075, 0x1000000000010000000000000000000000000000000000000000000000000000000),
  (4076, 0x10000000100000000000000000000000000000000000000000000000000000000000),
  (4079, 0x400010000000000000000000000000000000000000000000000000000000),
  (4080, 0xaaaaaa8a8000000000000000000000000000000000000000000000000000),
  (4081, 0x100000000001000000000000000000000000),
  (4083, 0x10000000010000000000000000000000000000000000000000000000),
  (4084, 0x202020202020002020202020202020202000000000000000000000000000000000),
  (4085, 0x100000000000000000000000000000010000000000000),
  (4086, 0xaaaa8aaa80000000000000000000000000000000000000000000000000),
  (4087, 0x8000008000008000008000008000008000008000008000000000000000000000),
  (4088, 0x400000000004000000000000000),
  (4089, 0x820208082020808002000800200080020008002000000000000000000000000000000),
  (4091, 0x100000000001000000000000000000000000000000000),
  (4092, 0x10000000000100000000000000000000000000000000000000),
  (4094, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000),
  (4095, 0x200200200200200000200200200200200000000000000000000000000000000000000),
  (4096, 0x400000000004000000000000000000000000000000000000000000000000),
  (4097, 0x400000000000000000100000000000000000000000000000000000000),
  (4098, 0x820208082020808002080820208080000000000000000000000000000000000000000)
]

private def boundary3 : List (Nat × Nat) := [
  (4099, 0xa0280a0280a0280802008020000000000000000000000000000000000000000000000),
  (4100, 0x40000000000000000000000001000000000000000000000000),
  (4101, 0x208008200208008000208008200208008000200008000000000000000000000000000),
  (4102, 0xa8aaaaaa80000000000000000000000000000000000000000000000),
  (4103, 0x40000000000400000000000000000000000000),
  (4104, 0x8008008008008008008008000000000000000000000000000000000000000000000),
  (4105, 0x4000000000000000000010000000000000000000000000000000000),
  (4106, 0x10000000000100000000000000000000000000000000000000000000000),
  (4107, 0x2002200220002000000020002000200020002000200020002000200020000000000000),
  (4108, 0x40000000001000000000000000000000000000000000000000000000000000000),
  (4109, 0x10000000000100000000000000000000000000000000000000000000000000000000),
  (4110, 0x2020002020202020202020202020202020000000000000000000000000),
  (4112, 0x4000000000000000000000010000000000000000000000000000),
  (4113, 0x2002200220022002000220022002000200020002000000000000000000000000000000),
  (4114, 0x200000000000000000000000000000000000000000000000000000000000000202002020020200002002000020000200002000020000200002000020000000000000),
  (4115, 0x8008008008008008008008008000000000000000000000000000000000000000000),
  (4116, 0x4000000000000000000000000000000010000000000),
  (4117, 0x40000000000000000000100000000000000000000000),
  (4118, 0x4000000001000000000000000000000000000000000000000000000),
  (4119, 0x4000000000040000000000000000000),
  (4120, 0x20000000000000000000000000000000000000000000000000000000000000000a0000028000008000002800000a000002800000a000002000000800000000000000),
  (4121, 0x100000000000000000000000001000000000000),
  (4122, 0x4000000000040000000000000000000000000000000000000000000000000),
  (4123, 0xa0000028000008000002800000a000002800000a000000800000200000080000000),
  (4124, 0x80000800008000080000800008000080000800000000000000000000000000000),
  (4125, 0x100000000001000000000000000000000000000000000000000000000000000000),
  (4126, 0x20080000802008020080200802008020080200802000000000000000000),
  (4127, 0x4000000000040000000000000000000000000000000000000000000000000000000),
  (4129, 0x2002200220022002000220022002200220000000000000000000000000000000000000),
  (4130, 0x1000000000010000000000000000000000000000000000000000000000),
  (4131, 0x10000000000100000000000000000000),
  (4132, 0x1010000000000000000000000000000000000000000000000000000000000000000000),
  (4133, 0x1000000000000100000000000000000000000000000000000000),
  (4135, 0x4000000000040000000000000000000000000000000000000),
  (4136, 0x20080200802008020080200000000000000000000000000000000000000000000000),
  (4137, 0x80808080808080808080800000000000000000000000000000000000000000000000),
  (4139, 0x4000001000000000000000000000000000000000000000000000000000),
  (4140, 0xaaa8aaaa8000000000000000000000000000000000000000000000000),
  (4141, 0x100000000001000000000000000000000000000000000000),
  (4143, 0x400000000010000000000000000000000000000000000000000000),
  (4144, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000),
  (4145, 0x202002020020200002002020020200202000020000200002000000000000000000000),
  (4146, 0x140000000000000000000000000000000000000000000000000000000000000000000),
  (4147, 0x40000000000000000100000000000000000000000000000),
  (4148, 0x40000000000400000000000000000000),
  (4149, 0x200008000200008000200008000200008000200008000000000000000000000000),
  (4150, 0x400000000004000000000000000000000000000),
  (4151, 0x2002200220022002000220022002200200020000000000000000000000000000000000)
]

private def boundary4 : List (Nat × Nat) := [
  (4152, 0x400000000000000100000000000000000000000000000000000000000000),
  (4153, 0x4000000000040000000000000000000000),
  (4154, 0x100000000000000000010000000000000000000000000000000000000),
  (4155, 0x10000000000100000000000000000000000000000000000000000),
  (4156, 0x2222222022222222200000000000000000000000000000000000000000000),
  (4157, 0x8000000000000000000000000000000000000000000000000000000000000000008000008000008000008000008000008000008000008000008000000000000000),
  (4158, 0x10000000000000000000000000000100000000000000000),
  (4159, 0x4000000000040000000000000000000000000000000000000000000),
  (4160, 0x400000000004000000000000000000000000000000000),
  (4161, 0x1000000000000000000000000001000000000000000000000),
  (4162, 0x100000000001000000000000000000000000000000000000000000000),
  (4163, 0x200008000200008000200008000200008000200008000200000000000000000000),
  (4165, 0x100000000000010000000000000000000000000000000000000000000000000),
  (4166, 0x800080008000800080008000800080000000000000000000000000000000000000),
  (4167, 0x40000000000400000000000000000000000000000000000000000000000000),
  (4168, 0x200200200200200000200200200200000000000000000000000000000000000000000),
  (4169, 0x20080200802008020080200802000000000000000000000000000000000000000000),
  (4170, 0x40000000000001000000000000000000000000000000000000000000000000),
  (4171, 0x1000000000010000000000000),
  (4172, 0x200200200200200000200200200200200200200000000000000000000000000000000),
  (4173, 0x40000000000400000000000000000000000000000000000000000000000),
  (4174, 0x40000000000400000000000000000000000000000000000),
  (4175, 0x400000000004000000000000000000000),
  (4176, 0x1000100000000000000000000000000000000000000000000000000000000000000),
  (4177, 0x4001000000000000000000000000000000000000000000000000000000000),
  (4178, 0x400000000000010000000000000000000000000000000000000),
  (4179, 0x10010000000000000000000000000000000000000000000000000000000000),
  (4180, 0x400000000004000000000000000000000000000000000000000),
  (4181, 0x2002200220022002000220020002000200020002000200000000000000000000000000),
  (4182, 0x1000000000010000000000000000000000000000),
  (4183, 0xa0280a0280a0280000802008020000000000000000000000000000000000000000000),
  (4184, 0x10000000000000000000010000000000000000000000),
  (4185, 0x2002200220022002000220022000200020002000200000000000000000000000000000),
  (4186, 0x10000000000100000000000000000),
  (4188, 0x100000000000001000000000000000000000000000000000000),
  (4190, 0xaaaaaaa880000000000000000000000000000000000000000000000000000),
  (4191, 0x820208002000800000080020008002000800200080020008002000000000000000000),
  (4192, 0x4000000000000000000000000000010000000000000000),
  (4194, 0x400000000000000000010000000000000000000000000),
  (4195, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000),
  (4196, 0x100000000010000000000000000000000000000000000000000000000000000000),
  (4197, 0x4000000000000000000000000010000000000000000000000),
  (4198, 0x400000000004000000000000000000000000000000),
  (4199, 0x1000000000010000000000000000000000000000000),
  (4200, 0x820208082020808002080020008002000800200000000000000000000000000000000),
  (4202, 0x140000000000000000000000000000000000000000000000000000000000000000),
  (4203, 0x110000000000000000000000000000000000000000000000000000000000000000000),
  (4204, 0x40000000000000001000000000000000000000000000000000000000000)
]

private def boundary5 : List (Nat × Nat) := [
  (4205, 0x80808080808080808000000000000000000000000000000000000000000000000000),
  (4207, 0x1000000000000000000000000000000001000000000),
  (4208, 0x100000000001000000000000000000000000000000000000000000000000),
  (4209, 0x2220202020202020002020202020202000000000000000000000000000000000000000),
  (4210, 0x400000010000000000000000000000000000000000000000000000000),
  (4211, 0x820208082020808002080820008002000800000000000000000000000000000000000),
  (4212, 0x202002020020200002002020020200202002020000200000000000000000000000000),
  (4213, 0x2222222222022222200000000000000000000000000000000000000000000000),
  (4214, 0x22022222222222222000000000000000000000000000000000000000),
  (4215, 0x400000000004000000000000000000),
  (4216, 0x100000000001000000000000000000000),
  (4217, 0x100000000001000000000000000000000000000000),
  (4218, 0x101000000000000000000000000000000000000000000000000000000000000000000),
  (4219, 0x20080200802008020080000000000000000000000000000000000000000000000000),
  (4220, 0x400000000400000000000000000000000000000000000000000000000000000000000),
  (4221, 0x40000000000000000000000100000000000000000),
  (4222, 0x400000000000000010000000000000000000000000000000),
  (4229, 0x400000100288a2aa8a00000000000000000000000000000000000000000000000),
  (4230, 0x10040000200000010200000200200000000000000000000000000000000000000000),
  (4231, 0x800104004000010000000000000000000000000000000000000000000000000000),
  (4232, 0x40002000000000000200000080000020000000000402000000800000000000000000),
  (4233, 0x80880080004000004000000000000000000000000000000000000000000000000000),
  (4240, 0x40000000000400000000000000000000000000000000000000000000000000000000),
  (4241, 0x2002200220022002000200020002000200020002000200020000000000000000000000),
  (4242, 0x202002020020200002002020020200002000020000200002000020000000000000000),
  (4243, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000),
  (4244, 0x208208208208208008200000000000000000000000000000000000000000000000000),
  (4245, 0x400000000000000000000000000010000000),
  (4246, 0xa0000028000008000002800000a000002800000a000002000000800000200000000),
  (4247, 0x80000800008000080000800008000080000800008000000000000000000000000),
  (4248, 0x1000000000100000000000000000000000000000000000000000000000000000000000),
  (4249, 0x222222222022222220000000000000000000000000000000000000000000000),
  (4250, 0x2aa8aaaaa000000000000000000000000000000000000000000000000),
  (4251, 0x200200200200200000200200200200200200000000000000000000000000000000000),
  (4252, 0x10000010000000000000000000000000000000000000000000000000000),
  (4253, 0x202002020020200002002020020200200002000020000200002000000000000000000),
  (4254, 0x2a8aaaaaa00000000000000000000000000000000000000000000000),
  (4255, 0x100000000000000000000001000000000000000000),
  (4256, 0x40000000000100000000000000000000000000000000000000000),
  (4257, 0x208008200208008000208008000200008000200008000200008000000000000000000),
  (4258, 0x2aaaa8aaa00000000000000000000000000000000000000000000000000),
  (4259, 0xa0280a008020080000802008020080200800000000000000000000000000000000000),
  (4260, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000),
  (4261, 0x2002200220022002000220002000200020002000200020000000000000000000000000),
  (4262, 0x10000000000000000000000100000000000000000000000000000),
  (4263, 0x100000010000000000000000000000000000000000000000000000000000000000000),
  (4264, 0x400000100000000000000000000000000000000000000000000000000000000000000),
  (4265, 0x8020080000802008020080200802008020080200800000000000000000000)
]

private def boundary6 : List (Nat × Nat) := [
  (4267, 0x100000000000000010000000000000000000000000000000000000000000),
  (4268, 0x1100000000000000000000000000000000000000000000000000000000000000),
  (4269, 0x200200200200200000200200200000000000000000000000000000000000000000000),
  (4271, 0x202002020020200002002020020200202002020020000000000000000000000000000),
  (4272, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000),
  (4273, 0x802008020080000802008020080200802008020080000000000000000000000000),
  (4274, 0x20202020202020002020202020202020200000000000000000000000000000000000),
  (4275, 0x2002200220022002000020002000200020002000200020002000000000000000000000),
  (4276, 0x2aaaa80000000000000000000000000000000000000000000000000000000000000000),
  (4277, 0x2222022222222222200000000000000000000000000000000000000000),
  (4278, 0xa0000028000008000002800000a000002800000a000002800000800000000000000),
  (4279, 0x40000000000000000000000000001000000000000000000),
  (4280, 0x1000000000010000000000000000000000000000000000),
  (4281, 0xaaaaaaaa000000000000000000000000000000000000000000000),
  (4282, 0x40000000000400000000000000000),
  (4284, 0x2aaaa00000000000000000000000000000000000000000000000000000000000000000),
  (4285, 0x200000000000000000000000000000000000000000000000000000000000000002000000800000200000080000020000008000002000000800000000000000000),
  (4286, 0x100001000000000000000000000000000000000000000000000000000000),
  (4287, 0x40000000000000000000000000000000001000000),
  (4289, 0x4000000000040000000000000000000000000000000000000000000000),
  (4290, 0x10000000000010000000000000000000000000000000000000000),
  (4291, 0x2aaa8aaaa0000000000000000000000000000000000000000000000000),
  (4292, 0x200000000000000000000000000000000000000000000000000000000000200008008000200000008008000200200008008000200200008008000000200000000),
  (4294, 0x1000000000000000000000000000001000000000000000),
  (4295, 0x4000000000000000001000000000000000000000000000),
  (4297, 0x4000040000000000000000000000000000000000000000000000000000000000000),
  (4298, 0x208008200208008000208008200008000200008000200008000000000000000000000),
  (4299, 0x820208082000800000080020008002000800200080020008000000000000000000000),
  (4300, 0x100000000000000000000000000010000000000000000000),
  (4301, 0x1004000000000000000000000000000000000000000000000000000000000000000000),
  (4303, 0x1000100000000000000000000000000000000000000000000000000000000),
  (4304, 0x2000000800000200000080000020000008000002000000800000000000000000),
  (4306, 0x222022222222222220000000000000000000000000000000000000000),
  (4307, 0x2002200220022002000220022002200020002000000000000000000000000000000000),
  (4308, 0x202002020020200002002000020000200002000020000200002000020000200000000),
  (4309, 0x208208208208000000000000000000000000000000000000000000000000000000000),
  (4310, 0x202002020020200002002020000200002000020000200002000020000200000000000),
  (4311, 0x22222022222222222000000000000000000000000000000000000000000),
  (4313, 0x2020202020002020202020202020202020000000000000000000000000000000),
  (4314, 0x8208208208208208208208200000000000000000000000000000),
  (4315, 0xa0280a0280a0280802802000000000000000000000000000000000000000000000000),
  (4316, 0x200802008020080000802008020080200802008020000000000000000000000000000),
  (4317, 0x202002020020200002002020020000200002000020000200002000020000000000000),
  (4318, 0x2002200220022000000020002000200020002000200020002000200000000000000000),
  (4319, 0x202002020020200002002020020200202002000020000200000000000000000000000),
  (4320, 0x2020202020202020002020202020202020000000000000000000000000000000000000),
  (4321, 0xa00802008020080000802008020080200802008000000000000000000000000000000),
  (4322, 0x28aaaaaaa0000000000000000000000000000000000000000000000)
]

private def boundary7 : List (Nat × Nat) := [
  (4323, 0x22222222022222222000000000000000000000000000000000000000000000),
  (4324, 0x820208082020800000080020008002000800200080020000000000000000000000000),
  (4325, 0x2002200020002000000020002000200020002000200020002000200020002000000000),
  (4326, 0xa0280a0280a0080000802008020080000000000000000000000000000000000000000),
  (4327, 0x208208008208208208208208200000000000000000000000000000000000),
  (4328, 0x820008002000800000080020008002000800200080020008002000800000000000000),
  (4329, 0x820208082020808002080800200080020008000000000000000000000000000000000),
  (4330, 0x80000000000000000000000000000000000000000000000000000000000000000a0000028000008000002800000a000002800000a000000800000200000000000000),
  (4331, 0x2aaaaaa8a0000000000000000000000000000000000000000000000000000),
  (4332, 0x208008200208008000200008000200008000200008000200008000200000000000000),
  (4333, 0x2022222222222222200000000000000000000000000000000000000),
  (4335, 0x20202020002020202020202020202020200000000000000000000000000000),
  (4336, 0x20200002020000002000020200002020000202000020200002020000200000000000),
  (4337, 0x820208082020808002080820200080020000000000000000000000000000000000000),
  (4338, 0x2aaaaa8aa000000000000000000000000000000000000000000000000000),
  (4339, 0x2aaaaaaa800000000000000000000000000000000000000000000000000000),
  (4340, 0x800200000000000000000000000000000000000000000000000000000000000000008002000800000080020008002000800200080020008002000800000000000000),
  (4341, 0xa02802008020080000802008020080200802000000000000000000000000000000000),
  (4342, 0x2222202020202020002020202020200000000000000000000000000000000000000000),
  (4343, 0xa0000028000008000002800000a000002800000a000002800000200000000000000),
  (4344, 0xa0280a0280a0280802808000000000000000000000000000000000000000000000000),
  (4345, 0x222222022222222220000000000000000000000000000000000000000000),
  (4346, 0x8008208208208208208208208000000000000000000000000000000),
  (4347, 0x820208082020808002080820208002000000000000000000000000000000000000000),
  (4348, 0xa0280a028020080000802008020080200000000000000000000000000000000000000),
  (4349, 0x200200200000200200200200200200200200200200200200200000000000000),
  (4357, 0x400084000002008000080000000000000000000000000000000000000000000000000),
  (4358, 0x4080008400800080000000804000000000000000000000000000000000000000),
  (4359, 0x400004080008008800080000000804000000000000000000000000000000000000000),
  (4362, 0xaaaa08208008000000000000000000000000000000000000000000000000000000000),
  (4365, 0x80000800048000080000000008000000000800000000000000000000004000000),
  (4367, 0x201000000000200000200200200200000000000000000000000000000000000000000),
  (4368, 0x20004000800008000180200000000000000000000000000000000000000000000000),
  (4369, 0x208009208200400000000000000000000000000000000000000000000000000000),
  (4370, 0x80000004400004000000000000000000000000000000000000000000000000000),
  (4371, 0x40000000000004008000000800000080000008000400800000000000000000000),
  (4372, 0x88004004000000000000400000000000000000000000000000000000000000000),
  (4373, 0x40004404000000000000000000000000000000000000000000000000000000000),
  (4374, 0x900048080400008002080800200080020008000000000000000000000000000000000),
  (4375, 0x1020048080004008000080000208080000000000000000000000000000000000000000),
  (4376, 0x10200000000000000200200200000000000000000000000000000000000000000000),
  (4377, 0x48080000084008080808000000000000000000000000000000000000000000000000),
  (4379, 0x80aa08280000808012280a00200080220008000000000000000000000000000000000),
  (4380, 0x808004008000008000040000000000000000000000000000004000000000000000000),
  (4381, 0x2a048080024808000080000208080020000000000000000000000000000000000000),
  (4382, 0xa2000004004000010000000000000000000000000000000000000000000000000000),
  (4383, 0x40180008004808080000000000000000000000000000000000000000000000000000),
  (4389, 0x4004008000000000100000000000000000000000000000004000000000000000000)
]

private def boundary8 : List (Nat × Nat) := [
  (4390, 0x1000000200200200000200200200200000000000000000000000000000000000000000),
  (4391, 0x2004040000080000008002000800000000000000000000000000000000000000000),
  (4393, 0x200000200200210000000201200000000000000000000000000000000000000000000),
  (4394, 0x208048000208000000040000000000000000000000000000000000000000000000000),
  (4395, 0xa428080281a0080000002008000080000000000000000000000000000000000000000),
  (4399, 0x4008000008000008000108000008000008000000000000000000000000000000000),
  (4401, 0x2400001200080000008000000800000000000000000000000000000000000000000),
  (4410, 0x400000044000008000080000000000000000000000000000004000000000000000000),
  (4415, 0x100000000000004000040000000010000000000000002000000200000000000000000),
  (4451, 0x10200000000040000200000000000000000000000000000000000000000000000000),
  (4522, 0x120080000800008000090000000000000000000000000000000000000000000000000),
  (4535, 0x2082082080082082082092080000000000000000000000000000000000000000000),
  (4542, 0x200a00100010000000000000000000000000000000000000000000000000000000000),
  (4582, 0xa8aa08208008000000000000000000000000000000000000000000000000000000000),
  (4587, 0x400004000000000000080004000000000000000000000000000000000000000000000),
  (4610, 0x100000100004000008000000008000000000000000000000000000000000000000000),
  (4649, 0x201000000000201000200000000000000000000000000000000000000000000000000),
  (4707, 0x400002000000800000200000180000020000008000000000000000000000000000000),
  (4781, 0x82082082082082080182080080010000000000000000000000000000000000000),
  (4785, 0x1800080008000800080008000000000000004000000000000000000000000000000),
  (4809, 0x20000200002000021010000002000020000200000000000000000000000000000000),
  (4810, 0x1000000000000008011000008000000008000000000000000000000000000000000),
  (4836, 0x1002000004800000200000180000000000000000002000000800000000000000000),
  (4860, 0x8040008000008000000400008000000000000000008000000000000000000000),
  (4871, 0x900008080020008002000800200080100018000000800000000000000000000000000),
  (4883, 0x100000200000000000010200002000020000200000000000000000000000000000000),
  (4893, 0x2000000805000000004000000000000008000000000000800000000000000000),
  (4907, 0x800008080400044000000000000000000000000000000000000000000000000000000),
  (4908, 0x240008100000284800008000000000000000000000000000000000000000000000000),
  (4915, 0x808088008048808080008000000000000000000000000000000000000000000000),
  (4918, 0x40008180008048800000000000000000000000000000000000000000000000000000),
  (4930, 0x860208082021008002080800000002000800000000000000000000000000000000000),
  (4977, 0x208184020808000080800008080000000000000000000000000000000000000000),
  (4980, 0x488100008048008000000000000000000000000000000000000000000000000000),
  (4993, 0x4080000800008000080000800048000000000000000000000000000000000000000),
  (5042, 0x280080120008012004800000080000000000000800000000000000000000000000000),
  (5048, 0x80040100080002804080002800000012000080000000000000000000000000000000),
  (5102, 0x100000082020248022002802000000000000000000000000000000000000000),
  (5124, 0x920008080000818002080800008080000000000000000000000000000000000000000),
  (5164, 0x400000084008040008000004000000000000000000000000000000000000000000000),
  (5181, 0x4008008108204000000008000008000000000000000000000000000000000000000),
  (5184, 0x820208082020800000080120018000000800000080020000000000000000000000000),
  (5186, 0x800888084000000000000000000000000000000000000000000000000000000000000),
  (5197, 0x200200210200200000000000000000000000000000000000000000000000000000000),
  (5216, 0x40800080008000840080008000000000000000000000000000000000000000000000),
  (5243, 0x680008020808080008800a000800000000000000000000000000000000000000000),
  (5267, 0x201200200210200000000000200000000000000000000000000000000000000000000),
  (5292, 0xaa8a00000100000000000000000000000000000000000000000000000000000000000)
]

private def boundary9 : List (Nat × Nat) := [
  (5345, 0x200400000010040000000000000000000000000000000000000000000000000),
  (5349, 0x400100080008048008040004000000000000000000000000000000000000000000000),
  (5354, 0x100008000008000008000008000000004000000008000008000000000000000000000),
  (5385, 0x8408080281a0280800000008000000000000000000000000000000000000000000000),
  (5400, 0x80808000508000028440008000000000000000000000000000000000000000000000),
  (5402, 0x408008408000000000000000000000000000000000000000000000000000000000),
  (5403, 0x48000900080008040004000000000000000000000000000000000000000000000),
  (5431, 0x8408208209200000000000000000000000000000000000000000000000000000000),
  (5448, 0x208008008200008004000000008200008000008000008000000000000000000000),
  (5460, 0x2882482082182080000080000000000000000000000000000000000000000000000000),
  (5462, 0x210200200010000000000000000000000000000000000000000000000000000),
  (5474, 0x2882480280882082082082000000000000000000000000000000000000000000000000),
  (5482, 0x282a08208208288a082082000000000000000000000000000000000000000000000000),
  (5490, 0x48008000048008008008000000000000000000000000000000000000000000000000),
  (5502, 0x8408200208240008080000000000000000000000000000000000000000000000000),
  (5504, 0x2022000002002002010000002002000112002002000000000000000000000000000000),
  (5507, 0x200200200200011010000200000000000000000000000000000000000000000000),
  (5512, 0x80408000800080008008840080800000080000000000000800000000000000000000),
  (5518, 0x4000080000008000000800000080040008000000000000000000000000000),
  (5530, 0x2000000800001200000080000060000008000000000000800000000000000000),
  (5562, 0x40000200090020008000000800000000000000000000000000000000000000000),
  (5563, 0x400000a8aaa28aa880000000000000000000000000000000000000000000000000),
  (5576, 0x8000000000000000000000000000000000000000000000000000000000000020000200402008020000200002000000000200002008000000000000008000000000),
  (5586, 0x40200000000000000200000008010000200000008000000200000000000000000),
  (5603, 0xa02a0a2082a0280802008020080000000000000000000000000000000000000000000),
  (5610, 0x4008200480000804040002000000000000000080000000000000000000000000000),
  (5626, 0x10200000400000000200000000000000000000000000000000000000000000000000),
  (5644, 0x210002000020000000002000020000200002000000000000000000000000000),
  (5655, 0x200200600200000201010000000000000000000000000000000000000000000000),
  (5656, 0xa02a0a2082a0280800802008000000000000000000000000000000000000000000000),
  (5722, 0x400800080008000804000000000004000000000000000000000000000000000000000),
  (5724, 0xa00020000a0002800020000800020000800020000800020000800020000000000000),
  (5725, 0x800000000000000000000000000000000000000000000000000000000000000088000080008800088000800008000080000800008000080000800008000000000000),
  (5726, 0x808080000080008000800080008000800080008000800080008000800080000000000),
  (5727, 0x8000000000000000000000000000000000000000000000000000000000000000088000080008800088000080000800008000080000800008000080000800000000000),
  (5728, 0x88000080008800088000080000800008000080000800008000080000800008000000),
  (5729, 0x800000000000000000000000000000000000000000000000000000000000000200800002002008008020020080080000200000800002000008000020000000000000),
  (5730, 0x200800002002008008020020080080200200800800002000008000000000000000000),
  (5731, 0x88000080008800088000800008000080000800008000080000800008000080000000),
  (5732, 0x80a804000000080000008002000800000000000000000000000000000000000000000),
  (5733, 0x808080008080808080000000000000000000000000000000000000000000000000000),
  (5734, 0x80000008000000800000080000008000000800000080000008000000),
  (5736, 0x88888888888888880000000000000000000000000000000000000000000000),
  (5737, 0x280a888000000480000008002000800200000000000000000000000000000000000000),
  (5738, 0x880880080880080080080080080080080080080000000000000000000000000000000),
  (5739, 0x800800800800800800800800800800800800800800800800000000000000),
  (5740, 0x88000080008800088000880008800088000080000800008000000000000000000000),
  (5741, 0x880880080880880880880800800800000000000000000000000000000000000000000)
]

private def boundary10 : List (Nat × Nat) := [
  (5742, 0x880880080880880880880880080000000000000000000000000000000000000000000),
  (5743, 0x880880080880800800800800800800800800800000000000000000000000000000000),
  (5744, 0x88000080008800088000880008800088000880000800000000000000000000000000),
  (5745, 0x88000080008800088000880008800088000880008000000000000000000000000000),
  (5746, 0x88000080008800088000880000800008000080000800008000080000800000000000),
  (5747, 0x808080008080800080008000800080008000800080008000800080000000000000000),
  (5749, 0x80000008000000800000080000008000000800000080000000000000),
  (5750, 0x88000080008800088000880008000080000800008000080000800008000000000000),
  (5751, 0x880880080800800800800800800800800800800800000000000000000000000000000),
  (5752, 0x80008080808080808080808080808080800000000000000000000000000000000),
  (5753, 0x8080808080808080808080808080808000000000000000000000000000000),
  (5754, 0x800080000080800080800080800080800080800080800080000080000000000000000),
  (5755, 0x880800000800800800800800800800800800800800800800000000000000000000000),
  (5756, 0x800080000080800080800080800080800080800080800000800000800000000000000),
  (5757, 0x200800002002008008020020080080200200800802002000000000000000000000000),
  (5758, 0x880880080080080080080080080080080080080080000000000000000000000000000),
  (5760, 0x89808088000008008008008008000000000000000000000000000000000000000000),
  (5761, 0xa00020000a00028000a00028000a0000800020000800000000000000000000000000),
  (5762, 0xa00020000a00028000a0002000080002000080002000080002000000000000000000),
  (5763, 0xa00020000a00028000a00028000a0002000080002000000000000000000000000000),
  (5764, 0xa00020000a0002800080002000080002000080002000080002000080000000000000),
  (5765, 0xa00020000a00028000a0000800020000800020000800020000800000000000000000),
  (5766, 0xa00020000a00028000a0002800020000800020000800020000000000000000000000),
  (5767, 0xa00020000a00028000a00028000a0002800080000000000000000000000000000000),
  (5768, 0x800000000000000000000000000000000000000000000000000000000000808080000080008000800080008000800080008000800080008000800000000000000),
  (5769, 0x2000000200080020008002000800000000000000000000000000000000000000000),
  (5770, 0x2000000200080020008002000800200000000000000000000000000000000000000),
  (5771, 0x2000000200080020008002000800200080000000000000000000000000000000000),
  (5772, 0x808080008080808080808000000000000000000000000000000000000000000000000),
  (5773, 0x808080008080808080800000000000000000000000000000000000000000000000000),
  (5774, 0x8080008080808080808080808080808080000000000000000000000000000000000),
  (5775, 0x880880080880880880880080080080000000000000000000000000000000000000000),
  (5776, 0x808888080000008080800004000000000000000000000000000000000000000000000),
  (5777, 0x880880080880880880800800800800800000000000000000000000000000000000000),
  (5778, 0x880880000800800800800800800800800800800800800000000000000000000000000),
  (5779, 0x20820820820820820820820800000000000000000000000000000000000000),
  (5780, 0x888888080000000000000000000000000000000000000000000000000000000000000),
  (5781, 0x888888088000000000000000000000000000000000000000000000000000000000000),
  (5782, 0x88808088808008400008008000000000000000000000000000000000000000000000),
  (5783, 0x888888088800000000000000000000000000000000000000000000000000000000000),
  (5784, 0xa00020000a0000800020000800020000800020000800020000800020000800000000),
  (5785, 0x808080008000800080008000800080008000800080008000800080008000000000000),
  (5786, 0x800000000000000000000000000000000000000000000000000000000002000008000002200000880000220000088000022000008800000200000000000000000),
  (5787, 0x888888088880000000000000000000000000000000000000000000000000000000000),
  (5788, 0x89808088200200000000000000000000000000000000000000000000000000000000),
  (5789, 0x800888000000400000400000000000000000000000000000000000000000000000000),
  (5790, 0xa2aaaaaa80000000000000000000000000000000000000000000000000000000),
  (5791, 0x22aaaaaaa0000000000000000000000000000000000000000000000000000000)
]

private def boundary11 : List (Nat × Nat) := [
  (5792, 0x200800002002008008020020080080200200800802000008000000000000000000000),
  (5793, 0x2aaaaaaa8000000000000000000000000000000000000000000000000000000),
  (5794, 0x200800002002008008020020080080200200800002000008000020000000000000000),
  (5795, 0xa00020000a00028000a0002800080002000080002000080000000000000000000000),
  (5796, 0x2aa080000004808090000000000000000000000000000000000000000000000000000),
  (5797, 0x2088200002008020080200802008020080200800000000000000000000000000000000),
  (5798, 0x80880084004000000000000000000000000000000000000000000000000000000000),
  (5799, 0x880880080880880880080080080080080000000000000000000000000000000000000),
  (5800, 0x880880080880880080080080080080080080000000000000000000000000000000000),
  (5801, 0x880880080880880880880880800000000000000000000000000000000000000000000),
  (5802, 0x880880080880880800800800800800800800000000000000000000000000000000000),
  (5803, 0x88000080008800088000880008800088000800008000080000000000000000000000),
  (5804, 0x4008000006000000880000220000088000026000000800000200000080000000000),
  (5805, 0x2000008000002200000880000220000088000022000008800000200000080000000000),
  (5806, 0x80200002008020080200802008020080200802008000000000000000000000000000),
  (5807, 0x2008020080200802008020080200802008020080000000000000000000000),
  (5808, 0x200002008020080200802008020080200802008020000000000000000000000000),
  (5809, 0x2080200002008020080200802008020080200802000000000000000000000000000000),
  (5810, 0x800000800800800800800800800800800800800800800800800000000000000000),
  (5811, 0x800080000080800080800080800080800080800080800080800000000000000000000),
  (5812, 0x88000080008800088000880008800008000080000800008000080000000000000000),
  (5813, 0x800800000800800800800800800800800800800800800800800000000000000000000),
  (5814, 0x88000080008800088000880008800080000800008000080000800000000000000000),
  (5816, 0x2000008000002200000880000220000088000022000008800002200000000000000000),
  (5818, 0x808880084000000000000004000000000000000000000000000000000000000000000),
  (5819, 0x8000080048000088000084008800088000080008000000000000000000000000000),
  (5820, 0x808808000000000000000004000000000000004000400000000000000000000000000),
  (5821, 0xa00020000a00028000a00028000a0002800020000000000000000000000000000000),
  (5822, 0x10000000a8a8a0aa080000000000000000000000000000000000000000000000000),
  (5823, 0x808888008000808080000004000000000000000000000000000000000000000000000),
  (5832, 0x848808008080088801808004088000808008000000000000008000000000000000000),
  (5840, 0x108080008200800000000000000000000000000000000000000000000000000000),
  (5854, 0x408080008240800000000000000000000000000000000000000000000000000000),
  (5898, 0x808482082182080000080000000000000000000000000000000000000000000000000),
  (5950, 0x408080008200800000000000000000000000000000000000000000000000000000),
  (5956, 0x848080908000800000040000000000000000000000000000000000000000000000),
  (5961, 0x848080908080804040000000000000000000000000000000000000000000000000),
  (5984, 0x620822820820820a0082082082000020000200002000000000000000000000000000),
  (5992, 0x480000200100840800200004080000020000008000800000000000000000000000000),
  (5993, 0x44000aaa80a2a8000040000000000000000000000000000000000000),
  (6003, 0x1080002080000400a4800080008000808080008002008000000000000000000000000),
  (6004, 0x8080008200800040000000000000000000000000000000000000000000000000),
  (6009, 0x8000000000000000000000000000000000000000000000000000000000000100000200000008004000000004000000000000000008000000000000008000000000),
  (6022, 0x8000000000000000000000000000000000000000000000000000000000000108040208000048024800000008008800080008000008000000000000008000000000),
  (6024, 0x108842200880200080020009000000800200080020000000000000000000000000000),
  (6026, 0x1888422008a02008800a00088000a0802a00080020000000000000000000000000000),
  (6031, 0x8080048240800000000000000000000000000000000000000000000000000000),
  (6039, 0x600202200200a00000200200080000020000008000000000000000000000000000000)
]

private def boundary12 : List (Nat × Nat) := [
  (6044, 0x8080008200800000000000000000000000000000000000000000000000000000),
  (6046, 0x44208080001008000080800000000000800000000000000000000000000000000000),
  (6051, 0x42000000210080000000002000800000000000000000000000000000000000000000),
  (6060, 0x8000108004000004008000008000000000000000008000000000000000000000),
  (6066, 0x2002200220000006010200120000000200000000000200000000000000000000000000),
  (6069, 0x860208080021000400000000000002000000000000000000000000000000000000000),
  (6082, 0x400080200100008020080000000000000000000000000000000000000000000000000),
  (6104, 0x40008088008200000000000000000000000000000000000000000000000000000000),
  (6119, 0x420828828aa00000000000000000000000000000000000000000000000000000000),
  (6132, 0x80008000840080008000800000000000800000040000000000000000000000000000),
  (6159, 0x80080a008028480400000000400088000000000000000000000000000000000000000),
  (6192, 0x2480808002008000400004808000008000000000080002000000000000000000000000),
  (6210, 0x8088008208000000000000000000000000000000000000000000000000000000),
  (6213, 0x100000008100200008000000008000000008000000000000000000000000000000000),
  (6215, 0x400208088108200000000000000000000000000000000000000000000000000000000),
  (6221, 0x400008088008200000008000000000000000000000000000000000000000000000000),
  (6223, 0x4000000201084000008000000000000000000000000000000000000000000000000),
  (6236, 0x8088208200008008000000000000000000000000000000000000000000000000),
  (6239, 0x108088288200000008000000000000000000000000000000000000000000000000),
  (6240, 0x8088208200000008000000004000000000000000000000000000000000000000),
  (6241, 0x804002008000084004800000020480200002000000000000000000000000000000000),
  (6242, 0x8842000a8280404404008000100000000000000000000000000000000000000000000)
]

private def boundary : List (Nat × Nat) := boundary0 ++ boundary1 ++ boundary2 ++ boundary3 ++ boundary4 ++ boundary5 ++ boundary6 ++ boundary7 ++ boundary8 ++ boundary9 ++ boundary10 ++ boundary11 ++ boundary12

private def PrefixValid (c : Nat → Bool) : Prop :=
  ∀ p ∈ boundary, Satisfied c p.2

private def clauseFor (id : Nat) : Nat :=
  if id ≤ baseCount then
    let code := baseCode id
    if code < 262144 then codeMask code else 1 <<< point (fold ((code - 262144) / 2)) ((code - 262144) % 2 == 1)
  else stepMask id

private def validRef (pos id : Nat) : Bool :=
  if id ≤ baseCount then
    let code := baseCode id
    decide (0 < id) &&
      (if code < 262144 then goodAPCode code else
        decide (code = 262401 ∨ code = 262445))
  else decide (id < pos)

private theorem ref_sat {c : Nat → Bool} {pos id : Nat}
    (ha : Avoid c) (hsymm : NearMirror c) (hl : c 128 = true) (_hr : c 150 = true)
    (hs : ∀ j, baseCount < j → j < pos → Satisfied c (stepMask j))
    (ok : validRef pos id = true) : Satisfied c (clauseFor id) := by
  by_cases hb : id ≤ baseCount
  · simp only [validRef, if_pos hb, Bool.and_eq_true] at ok
    by_cases hc : baseCode id < 262144
    · simp only [clauseFor, if_pos hb, if_pos hc]
      exact ap_code_sat ha hsymm (by simpa only [if_pos hc] using ok.2)
    · simp only [clauseFor, if_pos hb, if_neg hc]
      have hu : baseCode id = 262401 ∨ baseCode id = 262445 := by
        simpa only [if_neg hc, decide_eq_true_eq] using ok.2
      rcases hu with hh | hh
      · rw [hh]
        exact ⟨257, by decide, hl⟩
      · rw [hh]
        exact ⟨257, by decide, hl⟩
  · simp only [validRef, if_neg hb, decide_eq_true_eq] at ok
    simpa only [clauseFor, if_neg hb] using hs id (by omega) ok

private theorem refs_sat {c : Nat → Bool} {pos : Nat}
    (ha : Avoid c) (hsymm : NearMirror c) (hl : c 128 = true) (_hr : c 150 = true)
    (hs : ∀ j, baseCount < j → j < pos → Satisfied c (stepMask j))
    (refs : List Nat) (ok : refs.all (validRef pos) = true) : Valid c (refs.map clauseFor) := by
  induction refs with
  | nil => exact Valid.nil
  | cons r tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    exact Valid.cons (ref_sat ha hsymm hl _hr hs ok.1) (ih ok.2)

private def checkStep (pos : Nat) : Bool :=
  let refs := stepHints pos
  refs.all (validRef pos) && rup (refs.map clauseFor) (stepMask pos)

private theorem soundThrough {c : Nat → Bool}
    (ha : Avoid c) (hsymm : NearMirror c) (hl : c 128 = true) (_hr : c 150 = true)
    {n : Nat} (ok : ∀ j, baseCount < j → j ≤ n → checkStep j = true) :
    ∀ j, baseCount < j → j ≤ n → Satisfied c (stepMask j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hbound
    have hjok := ok j hj hbound
    simp only [checkStep, Bool.and_eq_true] at hjok
    exact rup_sound (refs_sat ha hsymm hl _hr
      (fun k hk hkj => ih k hkj hk (Nat.le_trans (Nat.le_of_lt hkj) hbound)) _ hjok.1) hjok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block3939 : (List.range' 3939 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4003 : (List.range' 4003 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4067 : (List.range' 4067 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4131 : (List.range' 4131 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4195 : (List.range' 4195 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4259 : (List.range' 4259 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4323 : (List.range' 4323 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4387 : (List.range' 4387 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4451 : (List.range' 4451 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4515 : (List.range' 4515 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4579 : (List.range' 4579 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4643 : (List.range' 4643 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4707 : (List.range' 4707 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4771 : (List.range' 4771 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4835 : (List.range' 4835 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4899 : (List.range' 4899 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block4963 : (List.range' 4963 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5027 : (List.range' 5027 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5091 : (List.range' 5091 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5155 : (List.range' 5155 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5219 : (List.range' 5219 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5283 : (List.range' 5283 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5347 : (List.range' 5347 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5411 : (List.range' 5411 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5475 : (List.range' 5475 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5539 : (List.range' 5539 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5603 : (List.range' 5603 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5667 : (List.range' 5667 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5731 : (List.range' 5731 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5795 : (List.range' 5795 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5859 : (List.range' 5859 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5923 : (List.range' 5923 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block5987 : (List.range' 5987 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block6051 : (List.range' 6051 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block6115 : (List.range' 6115 64).all checkStep = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem block6179 : (List.range' 6179 64).all checkStep = true := by decide +kernel

private def Checked (a b : Nat) : Prop :=
  ∀ j, a < j → j ≤ b → checkStep j = true

private theorem oneBlock {a n : Nat} (h : (List.range' (a + 1) n).all checkStep = true) :
    Checked a (a + n) := by
  intro j hj hb
  exact List.all_eq_true.mp h j (List.mem_range'_1.mpr (by omega))

private theorem appendChecked {a b d : Nat} (h₁ : Checked a b) (h₂ : Checked b d) :
    Checked a d := by
  intro j hj hd
  by_cases h : j ≤ b
  · exact h₁ j hj h
  · exact h₂ j (by omega) hd

private theorem checkAll : Checked 3938 6242 :=
  (appendChecked
    (appendChecked
      (appendChecked
        (appendChecked
          (appendChecked
            (oneBlock (a := 3938) (n := 64) block3939)
            (oneBlock (a := 4002) (n := 64) block4003))
          (appendChecked
            (oneBlock (a := 4066) (n := 64) block4067)
            (oneBlock (a := 4130) (n := 64) block4131)))
        (appendChecked
          (appendChecked
            (oneBlock (a := 4194) (n := 64) block4195)
            (oneBlock (a := 4258) (n := 64) block4259))
          (appendChecked
            (oneBlock (a := 4322) (n := 64) block4323)
            (appendChecked
              (oneBlock (a := 4386) (n := 64) block4387)
              (oneBlock (a := 4450) (n := 64) block4451)))))
      (appendChecked
        (appendChecked
          (appendChecked
            (oneBlock (a := 4514) (n := 64) block4515)
            (oneBlock (a := 4578) (n := 64) block4579))
          (appendChecked
            (oneBlock (a := 4642) (n := 64) block4643)
            (oneBlock (a := 4706) (n := 64) block4707)))
        (appendChecked
          (appendChecked
            (oneBlock (a := 4770) (n := 64) block4771)
            (oneBlock (a := 4834) (n := 64) block4835))
          (appendChecked
            (oneBlock (a := 4898) (n := 64) block4899)
            (appendChecked
              (oneBlock (a := 4962) (n := 64) block4963)
              (oneBlock (a := 5026) (n := 64) block5027))))))
    (appendChecked
      (appendChecked
        (appendChecked
          (appendChecked
            (oneBlock (a := 5090) (n := 64) block5091)
            (oneBlock (a := 5154) (n := 64) block5155))
          (appendChecked
            (oneBlock (a := 5218) (n := 64) block5219)
            (oneBlock (a := 5282) (n := 64) block5283)))
        (appendChecked
          (appendChecked
            (oneBlock (a := 5346) (n := 64) block5347)
            (oneBlock (a := 5410) (n := 64) block5411))
          (appendChecked
            (oneBlock (a := 5474) (n := 64) block5475)
            (appendChecked
              (oneBlock (a := 5538) (n := 64) block5539)
              (oneBlock (a := 5602) (n := 64) block5603)))))
      (appendChecked
        (appendChecked
          (appendChecked
            (oneBlock (a := 5666) (n := 64) block5667)
            (oneBlock (a := 5730) (n := 64) block5731))
          (appendChecked
            (oneBlock (a := 5794) (n := 64) block5795)
            (oneBlock (a := 5858) (n := 64) block5859)))
        (appendChecked
          (appendChecked
            (oneBlock (a := 5922) (n := 64) block5923)
            (oneBlock (a := 5986) (n := 64) block5987))
          (appendChecked
            (oneBlock (a := 6050) (n := 64) block6051)
            (appendChecked
              (oneBlock (a := 6114) (n := 64) block6115)
              (oneBlock (a := 6178) (n := 64) block6179)))))))

private def entryOk (p : Nat × Nat) : Bool :=
  decide (baseCount < p.1 ∧ p.1 ≤ 6242 ∧ stepMask p.1 = p.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk0 : boundary0.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk1 : boundary1.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk2 : boundary2.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk3 : boundary3.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk4 : boundary4.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk5 : boundary5.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk6 : boundary6.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk7 : boundary7.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk8 : boundary8.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk9 : boundary9.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk10 : boundary10.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk11 : boundary11.all entryOk = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem boundaryOk12 : boundary12.all entryOk = true := by decide +kernel

private theorem boundaryOk : boundary.all entryOk = true := by
  simp only [boundary, List.all_append, boundaryOk0, boundaryOk1, boundaryOk2, boundaryOk3, boundaryOk4, boundaryOk5, boundaryOk6, boundaryOk7, boundaryOk8, boundaryOk9, boundaryOk10, boundaryOk11, boundaryOk12, Bool.and_self]

theorem provePrefix (c : Nat → Bool) (hl : c 128 = true) (hr : c 150 = true)
    (hs : NearMirror c) (ha : Avoid c) : PrefixValid c := by
  intro p hp
  have h := List.all_eq_true.mp boundaryOk p hp
  simp only [entryOk, decide_eq_true_eq] at h
  rw [← h.2.2]
  exact soundThrough ha hs hl hr checkAll p.1 h.1 h.2.1


end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R2_H1

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R2.H1 := OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R2_H1.provePrefix
