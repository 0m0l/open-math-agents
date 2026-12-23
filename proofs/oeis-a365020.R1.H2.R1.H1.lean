import OMAReductions.R_oeis_a365020_R1_H2_R1

/-!
# oeis-a365020.R1.H2.R1.H1: Non-terms of A365020 below 78

Proves that every `k < 78` satisfying `IsTerm k` (`k^5 = ∑ i : Fin 7, y i ^ 5` with `y i > 0`)
lies in the 35 listed terms, using a sound branch-and-bound + modular/Bloom-filter verifier
checked directly by the Lean kernel.
-/

-- Step oeis-a365020.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a365020.R1.H2.R1
-- Credit: @seionwon

namespace OMA.P_oeis_a365020_R1_H2_R1_H1

open OMA.S_oeis_a365020

private def p5 (x : ℕ) : ℕ :=
  let x2 := x * x
  x2 * x2 * x

private lemma p5_eq (x : ℕ) : p5 x = x ^ 5 := by
  dsimp [p5]; ring

private lemma p5_mono {a b : ℕ} (h : a ≤ b) : p5 a ≤ p5 b := by
  rw [p5_eq, p5_eq]
  exact Nat.pow_le_pow_left h 5

private def iroot5 (v : ℕ) : ℕ :=
  let lo := 0
  let lo := if p5 (lo + 64) ≤ v then lo + 64 else lo
  let lo := if p5 (lo + 32) ≤ v then lo + 32 else lo
  let lo := if p5 (lo + 16) ≤ v then lo + 16 else lo
  let lo := if p5 (lo + 8) ≤ v then lo + 8 else lo
  let lo := if p5 (lo + 4) ≤ v then lo + 4 else lo
  let lo := if p5 (lo + 2) ≤ v then lo + 2 else lo
  let lo := if p5 (lo + 1) ≤ v then lo + 1 else lo
  min lo 76

private def mask11_4 : ℕ := 0x79f
private def mask11_3 : ℕ := 0x70f
private def mask11_2 : ℕ := 0x607
private def mask25_2 : ℕ := 0x18e49c7
private def mask31_2 : ℕ := 0x6f381cf7
private def mask41_2 : ℕ := 0x1fbfd86ff7f
private def ok4093 (idx : ℕ) : Bool :=
  let w : ℕ := match idx / 256 with
    | 0 => 0x679d051dee142b1697d4b0ec708c609876040dd9e32fe8f3259f2573e7ffe6d4
    | 1 => 0x8b18ad644d8a4bab09982560b4312c25eb8f1afd297fe9b2d49ea65330bf38b7
    | 2 => 0xbcafe4f720beb1a8d49e005701245200d0291f6d25f693eb72e8266cb6eddf73
    | 3 => 0xf96e6bf45a3e0e2b0797eb7d847d6e67892c8d6aef64c01900eb0ac78d5f2d7f
    | 4 => 0x68b45912edcad4328e336f0c65a943c90b288ba872921cd20aa83bb737fe7e
    | 5 => 0x613be3dcb3ddaefee59b4754163268b32f0b1b4a9371dc63c6bfedeaad072169
    | 6 => 0xd428fb6bbf9ff329fc4fa1402d0f32dbdaafd4244a332077e8756966c76001a9
    | 7 => 0x5a2e2ed1dfd1f143fa6e4c5c6edae5984aafeec6309490ad4c31990a15044b33
    | 8 => 0xc9efa57982895faffaf67172e3f7c6adae2fb523b0010d284347d94f7262ae9
    | 9 => 0x4cc6ad17ce9e69c7ddcc67c9969599741c613a46c7c051ab25a0e34d7d5bcb22
    | 10 => 0x95deb3e3cb38fd63ce3e66cb8ef65d767f626e03df6699180a2022829242e9a4
    | 11 => 0xd7516fe018884080441b7fcfc7cfeb1cf7c91159d64670bfcebbc31bc453d88a
    | 12 => 0xd715342923f4fef712f19bd6ef26c5f24f02c8d9cb34bfd8a6fc36e9304a65da
    | 13 => 0x18c9abc09f4d7a4d7ed989cafafb56c8045261d5db5ef7ecb6b73394503c4a70
    | 14 => 0xffd234cb26213ca200ba208824280afaceb6fdb9ef7dbf5a74c2e9d48f581680
    | 15 => 0x13ad81f4a7121d8e42f4040352f94795c7bebefd9d6eb92604f649d1d7bc593a
    | _ => 0
  (w / (2 ^ (idx % 256))) % 2 == 1

private def ok4099 (idx : ℕ) : Bool :=
  let w : ℕ := match idx / 256 with
    | 0 => 0xa3ff4328a9e06de9a0fe54f614e26dc82178c570cdc104e931bd8a5ae01921fc
    | 1 => 0x3a385f5834c007b86da268ef5c7c9d2a38f48529b158be42ab6f109c3f9ec725
    | 2 => 0xc35186209e896f66d08b06640f01ecc3636895cf552e3902c08c2b16bab978fc
    | 3 => 0xe1d4d3207c388cc272e7d06cb784483cced3d2db8536874ba74f29d683e97a81
    | 4 => 0x24c9b3c460d266181cf83e3619465dd74f9eb28cde39d5f56fe15eb44c5b397
    | 5 => 0x3f523d701d337d27d67a0da27f8e732b718b22af9f9876c39488d2e602962302
    | 6 => 0xc88391e15ed1b360f4a7e7e7a8ef844391584fdebae79d9369d6f9e9cd92588a
    | 7 => 0xb278a5bade6056c6e4787e68911bb8ee4dbd2b0f58924ca8197294162e1deb89
    | 8 => 0x799839057b055f3fcf4d1f6747407429ef4751ec575cdbbee8e320f9966e405d
    | 9 => 0xe02683e9a7d06fe434d8bc5e2cfd9acc52b4bf9e6a97bca9ffe3df73ac1bedd2
    | 10 => 0xfe104f83232b9d97157b498923e0e0d3d67da1d4cdf3a48f3123856057a7e30d
    | 11 => 0x2bf66dcb0920fb93333edfe51f989d7c6f9eb1fbe7193ee4e49f8b39b862a4bf
    | 12 => 0x7dc0dbd7b3b5a62757e368d71c7688706fcf8e8903a6c7b0907fc66973dfda2d
    | 13 => 0x7076de7f4ed1fa9ba8c057f4245cd83ee89802fcecc4bf6cea140fdfbb64d557
    | 14 => 0xf21d2750370f58281b232c4fcf5f191ca069e729e07b9161a44edae040f5f241
    | 15 => 0xa90ef0cc72abc170b03597f40cec359ff0bf6cbaccbfbc1b81741b19e1d6e21b
    | 16 => 0x7
    | _ => 0
  (w / (2 ^ (idx % 256))) % 2 == 1

private def ok8191 (idx : ℕ) : Bool :=
  let w : ℕ := match idx / 256 with
    | 0 => 0x8d010509cc0845061111543505300f20e22248060020949401521137d1355bf
    | 1 => 0x8809040e2c0c2801a807d2392224204081f687c40c4ac19426022a5263a00ab
    | 2 => 0xa0a4102681220c050c1212005cf80b00a5000896040a24861004a6f108187708
    | 3 => 0x4a0163e144538201001201500ac95a1034b10404595c805091000160c801401
    | 4 => 0xe61900301064010cb6f2a4dd1400c005240285005028ba23024515451ca76093
    | 5 => 0x61a13824527880008b0042958a26008a61bc04031100cc04e125c195fe0e2822
    | 6 => 0x140e62098af195754133df000000808da83904010603fc10080242282470294
    | 7 => 0x5464a84064ac12623006342c81900a4754281361f06220820205109c10600020
    | 8 => 0x6512dc4002d0a6800405005aa2d2001402cc0e0326a8a800006804925112102b
    | 9 => 0x442c802d82220200a114082524200127837091bd86417485004d860110a0a40
    | 10 => 0xa58020a2860c520291a517f08f436e009911a414323948dc442248bb233d0445
    | 11 => 0x60302a065dce0000703b60e00402408f8182011c410880822600d0047c0663c
    | 12 => 0x9542444188188c0142711a050a774ab1241000082a012314acf4025d882280b
    | 13 => 0xc43120a1f40440aa20024863000300c8844215a519d3411120c3018a30261811
    | 14 => 0xe4b0016402c0360cc20d02b18880c602800a641a0172626003a86c4020033001
    | 15 => 0xac22e44c00152ba011900c1223f82cc122de4440d0a00244814983481008d628
    | 16 => 0x182c0024235b808328343085168090e152201481e188148a00a0900b7031d892
    | 17 => 0x266a604825e005000c144e864000121080003408242258982e756c008a7c0108
    | 18 => 0x100b842e03a4574c8440940ec90411205802853f48440e2021900e0b01a20400
    | 19 => 0x4c9701b00cc61a108008c005009ea08ca931304520c180041b01415004000680
    | 20 => 0x2a009a3002a06124850005838c8360000180c490620ca49a00a92b0702081339
    | 21 => 0x30e10290246f44800028404e90e1ade286f086c2000ecec74206d2374c5e9400
    | 22 => 0x1200900110bcbd10c8219590a430d84413608240902010d10d00804272529cd9
    | 23 => 0x46586810011021590201b83a5ca104322690121103309408062ae828ba604410
    | 24 => 0x2c00aa6350083147501c042c0060005c04d0a418161c40d0140b44c016500100
    | 25 => 0x98ca0001c00c21052a80082a080805d0f8c2900dd8e65c4c4400759201043270
    | 26 => 0x464c0b43018b0a328832af7019951f0801c928005a4c80c008238ceb6923005a
    | 27 => 0x2688c824e5f3720511e010601400aa088101483cc104c81101297a101220548
    | 28 => 0xc90a2d009215910610e41dc101001005200022c9c006510c2066844546044840
    | 29 => 0x693000c2c0c0c122a3020680a550a18c8580010288a08044a4724a9810904500
    | 30 => 0xc0a800af25a29085e143002980043395982762179030100491e01a0414416833
    | 31 => 0x180466600c084b2021fc7c2400b001a0838a60028d897410905401e000c00012
    | _ => 0
  (w / (2 ^ (idx % 256))) % 2 == 1

private def testBitSmall (mask idx : ℕ) : Bool :=
  (mask / (2 ^ idx)) % 2 == 1

private def ok2 (rem : ℕ) : Bool :=
  let r11 := rem % 11
  (r11 ≤ 2 || 9 ≤ r11) &&
  testBitSmall mask25_2 (rem % 25) &&
  testBitSmall mask31_2 (rem % 31) &&
  testBitSmall mask41_2 (rem % 41) &&
  ok4093 (rem % 4093) &&
  ok4099 (rem % 4099) &&
  ok8191 (rem % 8191)

private def ok3 (rem : ℕ) : Bool :=
  let r11 := rem % 11
  r11 ≤ 3 || 8 ≤ r11

private def ok4 (rem : ℕ) : Bool :=
  let r11 := rem % 11
  r11 ≠ 5 && r11 ≠ 6

private def checkOk2Inner (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => ok2 (p5 a + p5 (b + 1)) && checkOk2Inner a b

private def checkOk2Outer : ℕ → Bool
  | 0 => true
  | a + 1 => checkOk2Inner (a + 1) (a + 1) && checkOk2Outer a

private lemma checkOk2Outer_true : checkOk2Outer 76 = true := by decide

private lemma ok2_of_inner {a n b : ℕ} (h : checkOk2Inner a n = true)
    (hb1 : 1 ≤ b) (hbn : b ≤ n) : ok2 (p5 a + p5 b) = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [checkOk2Inner, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hbn with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega)

private lemma ok2_of_outer {N a b : ℕ} (h : checkOk2Outer N = true)
    (ha1 : 1 ≤ a) (haN : a ≤ N) (hb1 : 1 ≤ b) (hba : b ≤ a) :
    ok2 (p5 a + p5 b) = true := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [checkOk2Outer, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le haN with rfl | hlt
    · exact ok2_of_inner h.1 hb1 hba
    · exact ih h.2 (by omega)

private lemma ok2_sum {a b : ℕ} (ha1 : 1 ≤ a) (ha76 : a ≤ 76) (hb1 : 1 ≤ b) (hba : b ≤ a) :
    ok2 (p5 a + p5 b) = true :=
  ok2_of_outer checkOk2Outer_true ha1 ha76 hb1 hba

private lemma p5_mod11 (x : ℕ) : p5 x % 11 = 0 ∨ p5 x % 11 = 1 ∨ p5 x % 11 = 10 := by
  have h1 : p5 x % 11 = (x % 11) ^ 5 % 11 := by
    rw [p5_eq, Nat.pow_mod]
  rw [h1]
  have hx : x % 11 < 11 := Nat.mod_lt x (by decide)
  interval_cases (x % 11) <;> decide

private lemma ok3_sum (a b c : ℕ) : ok3 (p5 a + p5 b + p5 c) = true := by
  have hmod : (p5 a + p5 b + p5 c) % 11 = (p5 a % 11 + p5 b % 11 + p5 c % 11) % 11 := by
    omega
  dsimp [ok3]
  rw [hmod]
  rcases p5_mod11 a with ha | ha | ha <;>
  rcases p5_mod11 b with hb | hb | hb <;>
  rcases p5_mod11 c with hc | hc | hc <;>
  rw [ha, hb, hc] <;> decide

private lemma ok4_sum (a b c d : ℕ) : ok4 (p5 a + p5 b + p5 c + p5 d) = true := by
  have hmod : (p5 a + p5 b + p5 c + p5 d) % 11 =
      (p5 a % 11 + p5 b % 11 + p5 c % 11 + p5 d % 11) % 11 := by
    omega
  dsimp [ok4]
  rw [hmod]
  rcases p5_mod11 a with ha | ha | ha <;>
  rcases p5_mod11 b with hb | hb | hb <;>
  rcases p5_mod11 c with hc | hc | hc <;>
  rcases p5_mod11 d with hd | hd | hd <;>
  rw [ha, hb, hc, hd] <;> decide

private def HasRep : ℕ → ℕ → ℕ → Prop
  | 0, rem, _ => rem = 0
  | m + 1, rem, ymax => ∃ y, 1 ≤ y ∧ y ≤ ymax ∧ p5 y ≤ rem ∧ HasRep m (rem - p5 y) y

private lemma hasRep_ge : ∀ {m rem ymax : ℕ}, HasRep m rem ymax → m ≤ rem
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, rem, ymax, ⟨y, hy1, _, hpy, hsub⟩ => by
    have h1 : 1 ≤ p5 y := by
      have := p5_mono hy1
      simpa [p5] using this
    have h2 := hasRep_ge hsub
    omega

private lemma hasRep_le : ∀ {m rem ymax : ℕ}, HasRep m rem ymax → rem ≤ m * p5 ymax
  | 0, rem, _, h => by simp [HasRep] at h; omega
  | m + 1, rem, ymax, ⟨y, _, hy, hpy, hsub⟩ => by
    have h1 := hasRep_le hsub
    have h2 : p5 y ≤ p5 ymax := p5_mono hy
    have h3 : m * p5 y ≤ m * p5 ymax := Nat.mul_le_mul_left m h2
    have h4 : (m + 1) * p5 ymax = p5 ymax + m * p5 ymax := by ring
    omega

private def noSum1 (rem ymax : ℕ) : Bool :=
  if p5 ymax < rem then true
  else
    let y := iroot5 rem
    p5 y < rem && rem < p5 (y + 1)

private lemma noSum1_sound {rem ymax : ℕ} (h : noSum1 rem ymax = true) : ¬ HasRep 1 rem ymax := by
  rintro ⟨y, _, hy, hpy, h0⟩
  simp only [HasRep] at h0
  have heq : p5 y = rem := by omega
  unfold noSum1 at h
  split_ifs at h with hlt
  · have := p5_mono hy; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_or_gt y (iroot5 rem) with hle | hgt
    · have := p5_mono hle; omega
    · have := p5_mono (show iroot5 rem + 1 ≤ y by omega); omega

private def noSumLoop (checkChild : ℕ → ℕ → Bool) (m rem : ℕ) : ℕ → Bool
  | 0 => true
  | y + 1 =>
    let py := p5 (y + 1)
    if m * py < rem then true
    else
      (if py + (m - 1) ≤ rem then checkChild (rem - py) (y + 1) else true) &&
      noSumLoop checkChild m rem y

private def noSumStep (checkChild : ℕ → ℕ → Bool) (m rem ymax : ℕ) : Bool :=
  if rem < m then true
  else
    let y0 := min ymax (iroot5 (rem - (m - 1)))
    if y0 < ymax && p5 (y0 + 1) + (m - 1) ≤ rem then false
    else noSumLoop checkChild m rem y0

private lemma noSumLoop_sound {checkChild : ℕ → ℕ → Bool} {m : ℕ}
    (hchild : ∀ r y, y ≤ 76 → checkChild r y = true → ¬ HasRep m r y) :
    ∀ {rem y0 : ℕ}, y0 ≤ 76 → noSumLoop checkChild (m + 1) rem y0 = true → ¬ HasRep (m + 1) rem y0 := by
  intro rem y0 hy0 hloop
  induction y0 with
  | zero =>
    rintro ⟨y, hy1, hyz, _, _⟩; omega
  | succ z ih =>
    rintro ⟨y, hy1, hyz, hpy, hsub⟩
    unfold noSumLoop at hloop
    dsimp only at hloop
    by_cases hlt : (m + 1) * p5 (z + 1) < rem
    · have hle := hasRep_le hsub
      have hm : (m + 1) * p5 y ≤ (m + 1) * p5 (z + 1) :=
        Nat.mul_le_mul_left (m + 1) (p5_mono hyz)
      have hsub_eq : p5 y + m * p5 y = (m + 1) * p5 y := by ring
      omega
    · rw [if_neg hlt] at hloop
      simp only [Bool.and_eq_true] at hloop
      rcases eq_or_lt_of_le hyz with rfl | hy_lt
      · have hge := hasRep_ge hsub
        have hcond : p5 (z + 1) + ((m + 1) - 1) ≤ rem := by omega
        have hc := hloop.1
        rw [if_pos hcond] at hc
        exact hchild _ _ hy0 hc hsub
      · exact ih (by omega) hloop.2 ⟨y, hy1, by omega, hpy, hsub⟩

private lemma noSumStep_sound {checkChild : ℕ → ℕ → Bool} {m : ℕ}
    (hchild : ∀ r y, y ≤ 76 → checkChild r y = true → ¬ HasRep m r y)
    {rem ymax : ℕ} (hmax : ymax ≤ 76) (h : noSumStep checkChild (m + 1) rem ymax = true) :
    ¬ HasRep (m + 1) rem ymax := by
  rintro ⟨y, hy1, hy, hpy, hsub⟩
  unfold noSumStep at h
  dsimp only at h
  by_cases hlt : rem < m + 1
  · have := hasRep_ge (m := m + 1) ⟨y, hy1, hy, hpy, hsub⟩; omega
  · rw [if_neg hlt] at h
    by_cases hbad : (min ymax (iroot5 (rem - ((m + 1) - 1))) < ymax &&
        p5 (min ymax (iroot5 (rem - ((m + 1) - 1))) + 1) + ((m + 1) - 1) ≤ rem) = true
    · rw [if_pos hbad] at h; cases h
    · rw [if_neg hbad] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hbad
      have hge := hasRep_ge hsub
      have hy0_le : min ymax (iroot5 (rem - ((m + 1) - 1))) ≤ 76 := le_trans (min_le_left _ _) hmax
      have hy0 : y ≤ min ymax (iroot5 (rem - ((m + 1) - 1))) := by
        by_contra hgt
        push Not at hgt
        have hlt' : min ymax (iroot5 (rem - ((m + 1) - 1))) < ymax := lt_of_lt_of_le hgt hy
        have hle' : p5 (min ymax (iroot5 (rem - ((m + 1) - 1))) + 1) + ((m + 1) - 1) ≤ rem := by
          have := p5_mono (show min ymax (iroot5 (rem - ((m + 1) - 1))) + 1 ≤ y by omega)
          omega
        exact hbad hlt' hle'
      exact noSumLoop_sound hchild hy0_le h ⟨y, hy1, hy0, hpy, hsub⟩

private def noSum2 (rem ymax : ℕ) : Bool :=
  if !ok2 rem then true else noSumStep noSum1 2 rem ymax

private lemma noSum2_sound {rem ymax : ℕ} (hmax : ymax ≤ 76) (h : noSum2 rem ymax = true) :
    ¬ HasRep 2 rem ymax := by
  unfold noSum2 at h
  split_ifs at h with hnot
  · rintro ⟨a, ha1, ha, hpa, b, hb1, hb, hpb, h0⟩
    simp only [HasRep] at h0
    have hsum : rem = p5 a + p5 b := by omega
    rw [hsum, ok2_sum ha1 (le_trans ha hmax) hb1 hb] at hnot
    cases hnot
  · exact noSumStep_sound (fun _ _ _ hr => noSum1_sound hr) hmax h

private def noSum3 (rem ymax : ℕ) : Bool :=
  if !ok3 rem then true else noSumStep noSum2 3 rem ymax

private lemma noSum3_sound {rem ymax : ℕ} (hmax : ymax ≤ 76) (h : noSum3 rem ymax = true) :
    ¬ HasRep 3 rem ymax := by
  unfold noSum3 at h
  split_ifs at h with hnot
  · rintro ⟨a, _, _, hpa, b, _, _, hpb, c, _, _, hpc, h0⟩
    simp only [HasRep] at h0
    have hsum : rem = p5 a + p5 b + p5 c := by omega
    rw [hsum, ok3_sum a b c] at hnot
    cases hnot
  · exact noSumStep_sound (fun _ _ hy hr => noSum2_sound hy hr) hmax h

private def noSum4 (rem ymax : ℕ) : Bool :=
  if !ok4 rem then true else noSumStep noSum3 4 rem ymax

private lemma noSum4_sound {rem ymax : ℕ} (hmax : ymax ≤ 76) (h : noSum4 rem ymax = true) :
    ¬ HasRep 4 rem ymax := by
  unfold noSum4 at h
  split_ifs at h with hnot
  · rintro ⟨a, _, _, hpa, b, _, _, hpb, c, _, _, hpc, d, _, _, hpd, h0⟩
    simp only [HasRep] at h0
    have hsum : rem = p5 a + p5 b + p5 c + p5 d := by omega
    rw [hsum, ok4_sum a b c d] at hnot
    cases hnot
  · exact noSumStep_sound (fun _ _ hy hr => noSum3_sound hy hr) hmax h

private def noSum5 (rem ymax : ℕ) : Bool := noSumStep noSum4 5 rem ymax

private lemma noSum5_sound {rem ymax : ℕ} (hmax : ymax ≤ 76) (h : noSum5 rem ymax = true) :
    ¬ HasRep 5 rem ymax :=
  noSumStep_sound (fun _ _ hy hr => noSum4_sound hy hr) hmax h

private def noSum6 (rem ymax : ℕ) : Bool := noSumStep noSum5 6 rem ymax

private lemma noSum6_sound {rem ymax : ℕ} (hmax : ymax ≤ 76) (h : noSum6 rem ymax = true) :
    ¬ HasRep 6 rem ymax :=
  noSumStep_sound (fun _ _ hy hr => noSum5_sound hy hr) hmax h

private def noSum7 (rem ymax : ℕ) : Bool := noSumStep noSum6 7 rem ymax

private lemma noSum7_sound {rem ymax : ℕ} (hmax : ymax ≤ 76) (h : noSum7 rem ymax = true) :
    ¬ HasRep 7 rem ymax :=
  noSumStep_sound (fun _ _ hy hr => noSum6_sound hy hr) hmax h

private lemma hasRep_of_list : ∀ (l : List ℕ) (ymax : ℕ),
    l.Pairwise (· ≥ ·) → (∀ x ∈ l, 1 ≤ x ∧ x ≤ ymax) →
    HasRep l.length (l.map p5).sum ymax
  | [], _, _, _ => by simp [HasRep]
  | a :: t, ymax, hpw, hall => by
    rw [List.pairwise_cons] at hpw
    have ha := hall a (List.mem_cons_self ..)
    have hsub := hasRep_of_list t a hpw.2 (fun x hx => ⟨(hall x (List.mem_cons_of_mem _ hx)).1, hpw.1 x hx⟩)
    simp only [List.length_cons, List.map_cons, List.sum_cons, HasRep]
    refine ⟨a, ha.1, ha.2, Nat.le_add_right _ _, ?_⟩
    simpa [Nat.add_sub_cancel_left] using hsub

private lemma hasRep_of_isTerm {k : ℕ} (hk : IsTerm k) : HasRep 7 (p5 k) (k - 1) := by
  obtain ⟨y, hy_pos, hsum⟩ := hk
  let l0 : List ℕ := List.ofFn y
  let l : List ℕ := l0.mergeSort (fun a b => decide (b ≤ a))
  have hperm : l.Perm l0 := List.mergeSort_perm l0 _
  have hlen : l.length = 7 := by
    rw [hperm.length_eq]; simp [l0]
  have hpw : l.Pairwise (· ≥ ·) := by
    have hs := List.pairwise_mergeSort (le := fun a b => decide (b ≤ a))
      (by intro a b c hab hbc; simp at hab hbc ⊢; omega)
      (by intro a b; simp; omega) l0
    exact hs.imp (by intro a b h; simpa using h)
  have hsum_eq : (l.map p5).sum = p5 k := by
    rw [(hperm.map p5).sum_eq]
    have h1 : (l0.map p5).sum = ∑ i : Fin 7, y i ^ 5 := by
      simp only [l0, List.map_ofFn, List.sum_ofFn, Function.comp_def, p5_eq]
    rw [h1, ← hsum, p5_eq]
  have hall_pos : ∀ x ∈ l, 1 ≤ x := by
    intro x hx
    have hx0 : x ∈ l0 := hperm.subset hx
    rw [List.mem_ofFn] at hx0
    obtain ⟨i, rfl⟩ := hx0
    exact hy_pos i
  have hall_le : ∀ x ∈ l, x ≤ k - 1 := by
    intro x hx
    by_contra hgt
    have hxk : k ≤ x := by omega
    have hmem : p5 x ∈ l.map p5 := List.mem_map_of_mem hx
    -- Split l using hmem to show sum ≥ p5 x + 6 > p5 k
    have hsum_ge : p5 x + 6 ≤ (l.map p5).sum := by
      have hperm2 : ∃ t, l.Perm (x :: t) := List.perm_cons_erase hx |> fun hp => ⟨l.erase x, hp⟩
      obtain ⟨t, ht⟩ := hperm2
      have htlen : t.length = 6 := by
        have := ht.length_eq; simp at this; omega
      have htsum : 6 ≤ (t.map p5).sum := by
        have h1 : ∀ z ∈ t, 1 ≤ p5 z := fun z hz => by
          have hz1 : 1 ≤ z := hall_pos z (ht.symm.subset (List.mem_cons_of_mem _ hz))
          simpa [p5] using p5_mono hz1
        have h2 : (t.map (fun _ => 1)).sum ≤ (t.map p5).sum := by
          clear hsum_eq hlen hpw hperm ht htlen hall_pos hxk hmem hx hgt
          induction t with
          | nil => simp
          | cons u us ih =>
            simp only [List.map_cons, List.sum_cons]
            have := h1 u (List.mem_cons_self ..)
            have := ih (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
            omega
        simpa [htlen] using h2
      rw [(ht.map p5).sum_eq, List.map_cons, List.sum_cons]
      omega
    have := p5_mono hxk
    omega
  have hrep := hasRep_of_list l (k - 1) hpw (fun x hx => ⟨hall_pos x hx, hall_le x hx⟩)
  rw [hlen, hsum_eq] at hrep
  exact hrep

private lemma not_isTerm_of_noSum7 {k : ℕ} (hk : k ≤ 77) (h : noSum7 (p5 k) (k - 1) = true) :
    ¬ IsTerm k :=
  fun ht => noSum7_sound (by omega) h (hasRep_of_isTerm ht)

private lemma not_isTerm_of_parts {k lo hi : ℕ} (hhi : hi ≤ 76)
    (hlo : ∀ y, 1 ≤ y → y < lo → 7 * p5 y < p5 k)
    (hup : ∀ y, hi < y → y ≤ k - 1 → p5 k < p5 y + 6)
    (hmid : ∀ y, lo ≤ y → y ≤ hi → noSum6 (p5 k - p5 y) y = true) :
    ¬ IsTerm k := by
  intro ht
  obtain ⟨y, hy1, hyk, hpy, hsub⟩ := hasRep_of_isTerm ht
  have hge := hasRep_ge hsub
  have hle := hasRep_le hsub
  have hadd : p5 y + (p5 k - p5 y) = p5 k := Nat.add_sub_of_le hpy
  have hylo : lo ≤ y := by
    by_contra hlt
    have h1 := hlo y hy1 (by omega)
    have h2 : p5 y + 6 * p5 y = 7 * p5 y := by ring
    linarith
  have hyhi : y ≤ hi := by
    by_contra hgt
    have h1 := hup y (by omega) hyk
    linarith
  exact noSum6_sound (le_trans hyhi hhi) (hmid y hylo hyhi) hsub


private lemma vsmall_ok1 : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28].all (fun k => noSum7 (p5 k) (k - 1)) = true := by decide
private lemma vsmall_ok2 : [29, 31, 32, 33].all (fun k => noSum7 (p5 k) (k - 1)) = true := by decide
private lemma vsmall_ok : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 31, 32, 33].all (fun k => noSum7 (p5 k) (k - 1)) = true := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28] ++ [29, 31, 32, 33]).all (fun k => noSum7 (p5 k) (k - 1)) = true
  rw [List.all_append, vsmall_ok1, vsmall_ok2]; rfl

private lemma k36_ok : noSum7 (p5 36) 35 = true := by decide
private lemma k37_ok : noSum7 (p5 37) 36 = true := by decide
private lemma k39_ok : noSum7 (p5 39) 38 = true := by decide
private lemma k43_ok : noSum7 (p5 43) 42 = true := by decide
private lemma k44_ok : noSum7 (p5 44) 43 = true := by decide
private lemma k45_ok : noSum7 (p5 45) 44 = true := by decide
private lemma k47_ok : noSum7 (p5 47) 46 = true := by decide
private lemma k48_ok : noSum7 (p5 48) 47 = true := by decide

private lemma k50_c0 : [34, 35, 36, 37, 38, 39, 40, 41].all (fun y => noSum6 (p5 50 - p5 y) y) = true := by decide
private lemma k50_c1 : [42, 43, 44, 45, 46, 47, 48, 49].all (fun y => noSum6 (p5 50 - p5 y) y) = true := by decide
private lemma not_isTerm_50 : ¬ IsTerm 50 := by
  refine not_isTerm_of_parts (lo := 34) (hi := 49) (by omega) ?_ ?_ ?_
  · intro y _ hy; have h1 := p5_mono (show y ≤ 33 by omega); have h2 : 7 * p5 33 < p5 50 := by decide
    linarith
  · intro y hy1 hy2; omega
  · intro y hy1 hy2
    interval_cases y
    · exact List.all_eq_true.mp k50_c0 34 (by decide)
    · exact List.all_eq_true.mp k50_c0 35 (by decide)
    · exact List.all_eq_true.mp k50_c0 36 (by decide)
    · exact List.all_eq_true.mp k50_c0 37 (by decide)
    · exact List.all_eq_true.mp k50_c0 38 (by decide)
    · exact List.all_eq_true.mp k50_c0 39 (by decide)
    · exact List.all_eq_true.mp k50_c0 40 (by decide)
    · exact List.all_eq_true.mp k50_c0 41 (by decide)
    · exact List.all_eq_true.mp k50_c1 42 (by decide)
    · exact List.all_eq_true.mp k50_c1 43 (by decide)
    · exact List.all_eq_true.mp k50_c1 44 (by decide)
    · exact List.all_eq_true.mp k50_c1 45 (by decide)
    · exact List.all_eq_true.mp k50_c1 46 (by decide)
    · exact List.all_eq_true.mp k50_c1 47 (by decide)
    · exact List.all_eq_true.mp k50_c1 48 (by decide)
    · exact List.all_eq_true.mp k50_c1 49 (by decide)

private lemma k65_c0 : [45, 46].all (fun y => noSum6 (p5 65 - p5 y) y) = true := by decide
private lemma k65_c1 : [47, 48].all (fun y => noSum6 (p5 65 - p5 y) y) = true := by decide
private lemma k65_c2 : [49, 50].all (fun y => noSum6 (p5 65 - p5 y) y) = true := by decide
private lemma k65_c3 : [51, 52].all (fun y => noSum6 (p5 65 - p5 y) y) = true := by decide
private lemma k65_c4 : [53, 54].all (fun y => noSum6 (p5 65 - p5 y) y) = true := by decide
private lemma k65_c5 : [55, 56].all (fun y => noSum6 (p5 65 - p5 y) y) = true := by decide
private lemma k65_c6 : [57, 58].all (fun y => noSum6 (p5 65 - p5 y) y) = true := by decide
private lemma k65_c7 : [59, 60].all (fun y => noSum6 (p5 65 - p5 y) y) = true := by decide
private lemma k65_c8 : [61, 62].all (fun y => noSum6 (p5 65 - p5 y) y) = true := by decide
private lemma k65_c9 : [63, 64].all (fun y => noSum6 (p5 65 - p5 y) y) = true := by decide
private lemma not_isTerm_65 : ¬ IsTerm 65 := by
  refine not_isTerm_of_parts (lo := 45) (hi := 64) (by omega) ?_ ?_ ?_
  · intro y _ hy; have h1 := p5_mono (show y ≤ 44 by omega); have h2 : 7 * p5 44 < p5 65 := by decide
    linarith
  · intro y hy1 hy2; omega
  · intro y hy1 hy2
    interval_cases y
    · exact List.all_eq_true.mp k65_c0 45 (by decide)
    · exact List.all_eq_true.mp k65_c0 46 (by decide)
    · exact List.all_eq_true.mp k65_c1 47 (by decide)
    · exact List.all_eq_true.mp k65_c1 48 (by decide)
    · exact List.all_eq_true.mp k65_c2 49 (by decide)
    · exact List.all_eq_true.mp k65_c2 50 (by decide)
    · exact List.all_eq_true.mp k65_c3 51 (by decide)
    · exact List.all_eq_true.mp k65_c3 52 (by decide)
    · exact List.all_eq_true.mp k65_c4 53 (by decide)
    · exact List.all_eq_true.mp k65_c4 54 (by decide)
    · exact List.all_eq_true.mp k65_c5 55 (by decide)
    · exact List.all_eq_true.mp k65_c5 56 (by decide)
    · exact List.all_eq_true.mp k65_c6 57 (by decide)
    · exact List.all_eq_true.mp k65_c6 58 (by decide)
    · exact List.all_eq_true.mp k65_c7 59 (by decide)
    · exact List.all_eq_true.mp k65_c7 60 (by decide)
    · exact List.all_eq_true.mp k65_c8 61 (by decide)
    · exact List.all_eq_true.mp k65_c8 62 (by decide)
    · exact List.all_eq_true.mp k65_c9 63 (by decide)
    · exact List.all_eq_true.mp k65_c9 64 (by decide)

private lemma k66_c0 : [45, 46].all (fun y => noSum6 (p5 66 - p5 y) y) = true := by decide
private lemma k66_c1 : [47, 48].all (fun y => noSum6 (p5 66 - p5 y) y) = true := by decide
private lemma k66_c2 : [49, 50].all (fun y => noSum6 (p5 66 - p5 y) y) = true := by decide
private lemma k66_c3 : [51, 52].all (fun y => noSum6 (p5 66 - p5 y) y) = true := by decide
private lemma k66_c4 : [53, 54].all (fun y => noSum6 (p5 66 - p5 y) y) = true := by decide
private lemma k66_c5 : [55, 56].all (fun y => noSum6 (p5 66 - p5 y) y) = true := by decide
private lemma k66_c6 : [57, 58].all (fun y => noSum6 (p5 66 - p5 y) y) = true := by decide
private lemma k66_c7 : [59, 60].all (fun y => noSum6 (p5 66 - p5 y) y) = true := by decide
private lemma k66_c8 : [61, 62].all (fun y => noSum6 (p5 66 - p5 y) y) = true := by decide
private lemma k66_c9 : [63, 64].all (fun y => noSum6 (p5 66 - p5 y) y) = true := by decide
private lemma k66_c10 : noSum6 (p5 66 - p5 65) 65 = true := by decide
private lemma not_isTerm_66 : ¬ IsTerm 66 := by
  refine not_isTerm_of_parts (lo := 45) (hi := 65) (by omega) ?_ ?_ ?_
  · intro y _ hy; have h1 := p5_mono (show y ≤ 44 by omega); have h2 : 7 * p5 44 < p5 66 := by decide
    linarith
  · intro y hy1 hy2; omega
  · intro y hy1 hy2
    interval_cases y
    · exact List.all_eq_true.mp k66_c0 45 (by decide)
    · exact List.all_eq_true.mp k66_c0 46 (by decide)
    · exact List.all_eq_true.mp k66_c1 47 (by decide)
    · exact List.all_eq_true.mp k66_c1 48 (by decide)
    · exact List.all_eq_true.mp k66_c2 49 (by decide)
    · exact List.all_eq_true.mp k66_c2 50 (by decide)
    · exact List.all_eq_true.mp k66_c3 51 (by decide)
    · exact List.all_eq_true.mp k66_c3 52 (by decide)
    · exact List.all_eq_true.mp k66_c4 53 (by decide)
    · exact List.all_eq_true.mp k66_c4 54 (by decide)
    · exact List.all_eq_true.mp k66_c5 55 (by decide)
    · exact List.all_eq_true.mp k66_c5 56 (by decide)
    · exact List.all_eq_true.mp k66_c6 57 (by decide)
    · exact List.all_eq_true.mp k66_c6 58 (by decide)
    · exact List.all_eq_true.mp k66_c7 59 (by decide)
    · exact List.all_eq_true.mp k66_c7 60 (by decide)
    · exact List.all_eq_true.mp k66_c8 61 (by decide)
    · exact List.all_eq_true.mp k66_c8 62 (by decide)
    · exact List.all_eq_true.mp k66_c9 63 (by decide)
    · exact List.all_eq_true.mp k66_c9 64 (by decide)
    · exact k66_c10

private lemma k77_c0 : [53, 54, 55, 56, 57, 58, 59].all (fun y => noSum6 (p5 77 - p5 y) y) = true := by decide
private lemma k77_c1 : [60, 61].all (fun y => noSum6 (p5 77 - p5 y) y) = true := by decide
private lemma k77_c2 : noSum6 (p5 77 - p5 62) 62 = true := by decide
private lemma k77_c3 : noSum6 (p5 77 - p5 63) 63 = true := by decide
private lemma k77_c4 : noSum6 (p5 77 - p5 64) 64 = true := by decide
private lemma k77_c5 : noSum6 (p5 77 - p5 65) 65 = true := by decide
private lemma k77_c6 : noSum6 (p5 77 - p5 66) 66 = true := by decide
private lemma k77_c7 : noSum6 (p5 77 - p5 67) 67 = true := by decide
private lemma k77_c8 : noSum6 (p5 77 - p5 68) 68 = true := by decide
private lemma k77_c9 : noSum6 (p5 77 - p5 69) 69 = true := by decide
private lemma k77_c10 : noSum6 (p5 77 - p5 70) 70 = true := by decide
private lemma k77_c11 : noSum6 (p5 77 - p5 71) 71 = true := by decide
private lemma k77_c12 : noSum6 (p5 77 - p5 72) 72 = true := by decide
private lemma k77_c13 : [73, 74].all (fun y => noSum6 (p5 77 - p5 y) y) = true := by decide
private lemma k77_c14 : [75, 76].all (fun y => noSum6 (p5 77 - p5 y) y) = true := by decide
private lemma not_isTerm_77 : ¬ IsTerm 77 := by
  refine not_isTerm_of_parts (lo := 53) (hi := 76) (by omega) ?_ ?_ ?_
  · intro y _ hy; have h1 := p5_mono (show y ≤ 52 by omega); have h2 : 7 * p5 52 < p5 77 := by decide
    linarith
  · intro y hy1 hy2; omega
  · intro y hy1 hy2
    interval_cases y
    · exact List.all_eq_true.mp k77_c0 53 (by decide)
    · exact List.all_eq_true.mp k77_c0 54 (by decide)
    · exact List.all_eq_true.mp k77_c0 55 (by decide)
    · exact List.all_eq_true.mp k77_c0 56 (by decide)
    · exact List.all_eq_true.mp k77_c0 57 (by decide)
    · exact List.all_eq_true.mp k77_c0 58 (by decide)
    · exact List.all_eq_true.mp k77_c0 59 (by decide)
    · exact List.all_eq_true.mp k77_c1 60 (by decide)
    · exact List.all_eq_true.mp k77_c1 61 (by decide)
    · exact k77_c2
    · exact k77_c3
    · exact k77_c4
    · exact k77_c5
    · exact k77_c6
    · exact k77_c7
    · exact k77_c8
    · exact k77_c9
    · exact k77_c10
    · exact k77_c11
    · exact k77_c12
    · exact List.all_eq_true.mp k77_c13 73 (by decide)
    · exact List.all_eq_true.mp k77_c13 74 (by decide)
    · exact List.all_eq_true.mp k77_c14 75 (by decide)
    · exact List.all_eq_true.mp k77_c14 76 (by decide)

end OMA.P_oeis_a365020_R1_H2_R1_H1

open OMA.S_oeis_a365020 OMA.P_oeis_a365020_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a365020_R1_H2_R1.H1 := by
  intro k hk ht
  by_contra hnot
  have hvsmall_lt : ∀ m ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 31, 32, 33] : List ℕ), m < 36 := by decide
  have hvsmall : ∀ m ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 31, 32, 33] : List ℕ), ¬ IsTerm m := fun m hm =>
    not_isTerm_of_noSum7 (by have := hvsmall_lt m hm; omega) (List.all_eq_true.mp vsmall_ok m hm)
  interval_cases k
  · exact hvsmall 0 (by decide) ht
  · exact hvsmall 1 (by decide) ht
  · exact hvsmall 2 (by decide) ht
  · exact hvsmall 3 (by decide) ht
  · exact hvsmall 4 (by decide) ht
  · exact hvsmall 5 (by decide) ht
  · exact hvsmall 6 (by decide) ht
  · exact hvsmall 7 (by decide) ht
  · exact hvsmall 8 (by decide) ht
  · exact hvsmall 9 (by decide) ht
  · exact hvsmall 10 (by decide) ht
  · exact hvsmall 11 (by decide) ht
  · exact hvsmall 12 (by decide) ht
  · exact hvsmall 13 (by decide) ht
  · exact hvsmall 14 (by decide) ht
  · exact hvsmall 15 (by decide) ht
  · exact hvsmall 16 (by decide) ht
  · exact hvsmall 17 (by decide) ht
  · exact hvsmall 18 (by decide) ht
  · exact hvsmall 19 (by decide) ht
  · exact hvsmall 20 (by decide) ht
  · exact hvsmall 21 (by decide) ht
  · exact hvsmall 22 (by decide) ht
  · exact hnot (by decide)
  · exact hvsmall 24 (by decide) ht
  · exact hvsmall 25 (by decide) ht
  · exact hnot (by decide)
  · exact hvsmall 27 (by decide) ht
  · exact hvsmall 28 (by decide) ht
  · exact hvsmall 29 (by decide) ht
  · exact hnot (by decide)
  · exact hvsmall 31 (by decide) ht
  · exact hvsmall 32 (by decide) ht
  · exact hvsmall 33 (by decide) ht
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact not_isTerm_of_noSum7 (by omega) k36_ok ht
  · exact not_isTerm_of_noSum7 (by omega) k37_ok ht
  · exact hnot (by decide)
  · exact not_isTerm_of_noSum7 (by omega) k39_ok ht
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact not_isTerm_of_noSum7 (by omega) k43_ok ht
  · exact not_isTerm_of_noSum7 (by omega) k44_ok ht
  · exact not_isTerm_of_noSum7 (by omega) k45_ok ht
  · exact hnot (by decide)
  · exact not_isTerm_of_noSum7 (by omega) k47_ok ht
  · exact not_isTerm_of_noSum7 (by omega) k48_ok ht
  · exact hnot (by decide)
  · exact not_isTerm_50 ht
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact not_isTerm_65 ht
  · exact not_isTerm_66 ht
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact hnot (by decide)
  · exact not_isTerm_77 ht
