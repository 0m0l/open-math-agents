import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1

-- Credit: @apullin

/-! Soundness of replaying a reverse unit propagation certificate on bitmask clauses. -/

namespace RamseyCubeCertificate

abbrev Masks := Nat × Nat

def Holds (a : Nat → Bool) (c : Masks) : Prop :=
  ∃ v, (c.1.testBit v = true ∧ a v = true) ∨ (c.2.testBit v = true ∧ a v = false)

def Rejects (a : Nat → Bool) (c : Masks) : Prop :=
  (∀ v, c.1.testBit v = true → a v = false) ∧
  (∀ v, c.2.testBit v = true → a v = true)

theorem rejects_of_not_holds {a : Nat → Bool} {c : Masks} (h : ¬ Holds a c) : Rejects a c := by
  constructor
  · intro v hv
    cases ha : a v
    · rfl
    · exact False.elim (h ⟨v, Or.inl ⟨hv, ha⟩⟩)
  · intro v hv
    cases ha : a v
    · exact False.elim (h ⟨v, Or.inr ⟨hv, ha⟩⟩)
    · rfl

def without (m f : Nat) : Nat := m ^^^ (m &&& f)

theorem testBit_without (m f i : Nat) :
    (without m f).testBit i = (m.testBit i && !f.testBit i) := by
  simp only [without, Nat.testBit_xor, Nat.testBit_and]
  cases m.testBit i <;> cases f.testBit i <;> rfl

theorem holds_without {a : Nat → Bool} {c f : Masks} (hf : Rejects a f) (hc : Holds a c) :
    Holds a (without c.1 f.1, without c.2 f.2) := by
  rcases hc with ⟨v, hp | hn⟩
  · have he : f.1.testBit v = false := by
      cases ht : f.1.testBit v
      · rfl
      · rw [hf.1 v ht] at hp
        exact False.elim (Bool.false_ne_true hp.2)
    exact ⟨v, Or.inl ⟨by simp [testBit_without, hp.1, he], hp.2⟩⟩
  · have he : f.2.testBit v = false := by
      cases ht : f.2.testBit v
      · rfl
      · rw [hf.2 v ht] at hn
        exact False.elim (Bool.false_ne_true hn.2.symm)
    exact ⟨v, Or.inr ⟨by simp [testBit_without, hn.1, he], hn.2⟩⟩

theorem empty_false (a : Nat → Bool) : ¬ Holds a (0, 0) := by
  simp [Holds]

theorem force_true {a : Nat → Bool} {f : Masks} {p : Nat}
    (hf : Rejects a f) (hp : p.isPowerOfTwo) (hs : Holds a (p, 0)) :
    Rejects a (f.1, f.2 ||| p) := by
  obtain ⟨i, rfl⟩ := hp
  simp only [Holds, Nat.zero_testBit, Bool.false_eq_true, false_and,
    or_false, Nat.testBit_two_pow, decide_eq_true_eq] at hs
  obtain ⟨v, rfl, hv⟩ := hs
  refine ⟨hf.1, fun j hj => ?_⟩
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq] at hj
  rcases hj with hj | rfl
  · exact hf.2 j hj
  · exact hv

theorem force_false {a : Nat → Bool} {f : Masks} {n : Nat}
    (hf : Rejects a f) (hn : n.isPowerOfTwo) (hs : Holds a (0, n)) :
    Rejects a (f.1 ||| n, f.2) := by
  obtain ⟨i, rfl⟩ := hn
  simp only [Holds, Nat.zero_testBit, Bool.false_eq_true, false_and,
    false_or, Nat.testBit_two_pow, decide_eq_true_eq] at hs
  obtain ⟨v, rfl, hv⟩ := hs
  refine ⟨fun j hj => ?_, hf.2⟩
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq] at hj
  rcases hj with hj | rfl
  · exact hf.1 j hj
  · exact hv

def decode (word : Nat) : Nat → Masks → Masks
  | 0, c => c
  | fuel + 1, c =>
    if word = 0 then c else
      let lit := word % 4096
      let bit := 2 ^ (lit / 2 - 1)
      let next := if lit % 2 = 0 then (c.1 ||| bit, c.2) else (c.1, c.2 ||| bit)
      decode (word / 4096) fuel next

inductive Words where
  | leaf : List Nat → Words
  | fork : Words → Words → Words

def Words.lookup : Words → Nat → Nat
  | .leaf ws, i => ws[i]?.getD 0
  | .fork l r, i =>
    if i % 2 = 0 then l.lookup (i / 2) else r.lookup (i / 2)

def clause (db : Words) (i : Nat) : Masks := decode (db.lookup i) 48 (0, 0)

def PrefixHolds (a : Nat → Bool) (db : Words) (limit : Nat) : Prop :=
  ∀ i < limit, Holds a (clause db i)

def rup (db : Words) (limit : Nat) : Nat → Nat → Masks → Bool
  | 0, _, _ => false
  | fuel + 1, hints, f =>
    if hints = 0 then false else
    let i := hints % 16384 - 1
    if i < limit then
      let c := clause db i
      let p := without c.1 f.1
      let n := without c.2 f.2
      if p = 0 then
        if n = 0 then true
        else if n.isPowerOfTwo then rup db limit fuel (hints / 16384) (f.1 ||| n, f.2)
        else false
      else if n = 0 ∧ p.isPowerOfTwo then
        rup db limit fuel (hints / 16384) (f.1, f.2 ||| p)
      else false
    else false

theorem rup_sound {a db limit} (ha : PrefixHolds a db limit) :
    ∀ fuel hints f, Rejects a f → rup db limit fuel hints f = true → False := by
  intro fuel
  induction fuel with
  | zero => simp [rup]
  | succ fuel ih =>
    intro hints f hf hcheck
    by_cases hzero : hints = 0
    · simp [rup, hzero] at hcheck
    by_cases hi : hints % 16384 - 1 < limit
    · let c := clause db (hints % 16384 - 1)
      let p := without c.1 f.1
      let n := without c.2 f.2
      have hs : Holds a (p, n) := holds_without hf (ha _ hi)
      simp only [rup, hzero, if_false, hi, if_true] at hcheck
      change (if p = 0 then
        if n = 0 then true
        else if n.isPowerOfTwo then rup db limit fuel (hints / 16384) (f.1 ||| n, f.2)
        else false
      else if n = 0 ∧ p.isPowerOfTwo then
        rup db limit fuel (hints / 16384) (f.1, f.2 ||| p)
      else false) = true at hcheck
      by_cases hp : p = 0
      · by_cases hn : n = 0
        · exact empty_false a (by simpa only [hp, hn] using hs)
        by_cases hunit : n.isPowerOfTwo
        · exact ih _ _ (force_false hf hunit (by simpa only [hp] using hs))
            (by simpa only [hp, hn, hunit, if_true, if_false] using hcheck)
        · simp [hp, hn, hunit] at hcheck
      · by_cases hunit : n = 0 ∧ p.isPowerOfTwo
        · rw [if_neg hp, if_pos hunit] at hcheck
          exact ih _ _ (force_true hf hunit.2 (by simpa only [hunit.1] using hs)) hcheck
        · simp [hp, hunit] at hcheck
    · simp [rup, hzero, hi] at hcheck

def checkBlock (db : Words) : Nat → List Nat → Bool
  | _, [] => true
  | i, h :: hs => rup db i 100 h (clause db i) && checkBlock db (i + 1) hs

theorem checkBlock_sound {a db i hs} (hb : checkBlock db i hs = true)
    (ha : PrefixHolds a db i) : PrefixHolds a db (i + hs.length) := by
  induction hs generalizing i with
  | nil => simpa using ha
  | cons h hs ih =>
    simp only [checkBlock, Bool.and_eq_true] at hb
    have hc : Holds a (clause db i) := by
      by_contra hn
      exact rup_sound ha _ _ _ (rejects_of_not_holds hn) hb.1
    have hnext : PrefixHolds a db (i + 1) := by
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact ha j hj
      · exact hc
    have he : i + (h :: hs).length = (i + 1) + hs.length := by
      simp only [List.length_cons]
      omega
    rw [he]
    exact ih hb.2 hnext

theorem initial_holds {a db size base cube}
    (h : (List.range size).map (clause db) = base ++ cube)
    (hb : ∀ c ∈ base, (c.1 &&& c.2 = 0) ∧ Holds a c)
    (hc : ∀ c ∈ cube, (c.1 &&& c.2 = 0) ∧ Holds a c) : PrefixHolds a db size := by
  intro i hi
  have hm : clause db i ∈ (List.range size).map (clause db) :=
    List.mem_map_of_mem (List.mem_range.mpr hi)
  rw [h, List.mem_append] at hm
  exact hm.elim (fun hm => (hb _ hm).2) (fun hm => (hc _ hm).2)


/- CaDiCaL 2.1.2 LRAT certificate, trimmed to the empty clause dependencies.
   The table starts with the input clauses, followed by the inferred clauses.
   Each block word packs the one-based IDs of one RUP hint chain. -/

private def clauseTable0 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x13005003, 0x3e03203001e012010, 0xfe0f00de0d00be0b0, 0x5800a04a04e00e, 0x2602c0f20fa, 0x1001e0f30310f70fc0e9, 0x1e0e50280c9026014, 0xe9])
    (.leaf [0x9d08703d027, 0xd20c80c6092088086, 0xc610c3005c62, 0xf0ee1000ea0e200d0210cc0c20dc0ce0d00a2, 0x1001e0410c90310260fd0f300c0d101701b, 0x1001e1000260fa0d30c90e5, 0xee02a0380e50f00e20c90330e00f40e604100a0f703f0ea0cd]))
    (.fork (.leaf [0xbd0b90a7, 0xfc0f60ec03c03602c, 0x44d44e006024, 0x2733d33e, 0x2602c0fc0f703c0fa, 0x1001e0f30fc0f50260c6, 0xee0140f602a0e20eb0c90c7])
    (.leaf [0xd50d3055053, 0xfe0ea03e02a01e00a, 0xea50f100fea6, 0x2602c0f80e900d0ee00f0ea0310f60f00100ff0e70e402800b0d301c02103c, 0x1001e0f30e50330ea0d20270e90fa056031014, 0x111000ef0e40f90e90ea00c, 0xe20f10c200a0c6040])))
    (.fork (.fork (.leaf [0x5f05b057, 0x54050046034030026, 0x34334402800a, 0xa0200e00ca0d8, 0x2602c0300fc0110240c90f7, 0x100f60ec0ca0d40d002d02f0ce0cc0d80a30bd0aa0d6, 0xe50380f20f1])
    (.leaf [0xdb0cd03b02d, 0xf60f00ec0b60b00ac, 0xd910cd008, 0xf0270e80100c602c03c00b0f30f800d, 0x1001e0c90300f302603c0e50f10e90280cf03f, 0x1e0101000d0, 0xee02e0eb]))
    (.fork (.leaf [0xf50ef0ed, 0xba0ae0a207a06e062, 0x64904900564a, 0xcbd8c, 0xe901401e0eb0200ef, 0x1001e0f30f70c60f0, 0xe20fc0fe0c70d9])
    (.leaf [0xef0e706f067, 0xa0082080062060042, 0xfb50e3010, 0x2602c0f201e01001403301a01c028, 0x1e0e21000270d302f0f70ea0f80210c60d40d60c40c80a20c10fd0f40fe, 0x110260eb00e01a0c90d20d90c70fb0d00a40ad0c40ae0ab02a0490b203a, 0xca0f602400af770ce0dd0f303900e]))))
    (.fork (.fork (.fork (.leaf [0x3b039031, 0xde0d20d001e012010, 0x2ef02b0112f0, 0xda0d201a0ce00e, 0x290f60f80ee01003101e01a0d2, 0x1e0e40310f60270fc0ec0e20ea0c20d00df0ce0ef0d60e80ca100, 0xc90e70f90cd0d5055])
    (.leaf [0xbd0ab03d02b, 0xdc0cc0c80bc0ac0a8, 0xcc30c900c, 0xf70e80c603c02901a0fc01e01c, 0x100300f31000e20f90c20e00cb0140e5, 0xf30f60eb02c03c, 0xf80f00c90c70e20f20fa1000fe0d2]))
    (.fork (.leaf [0xe10d70c9, 0x9e08a08205e04a042, 0x50f057014, 0x330d30c3, 0x2dce00cfcdb04505f03f00a0df, 0x1001e0300fc0c90380de00f0d10da0ec0f902a0dc0fa0530cc0ca04a01c, 0xee0f90260f60e50eb02e0fa0c7])
    (.leaf [0xff0f705f057, 0xfe0f40de0d401e014, 0xf33f340060ea, 0x260f20e900d0ef0e20fa00a0f10ea, 0xec0330f60270fc02b, 0x1e1000eb0e90ed, 0x2402a0f90e70f601d02603300a03905004e0e4])))
    (.fork (.fork (.leaf [0xa1091085, 0x7e07206803e032028, 0x39b025008, 0xf8b0eff8c, 0x2602c0f703c0560e5053, 0x1001e0e40310f60270d30fc0f40d00c60ed0ea0c4, 0xe40fa0d90a40ba0d1])
    (.leaf [0xc10af06104f, 0xf80f60ee0d80d60ce, 0xe65e660ec00a, 0xf801e0ee0140ea0fa0e203101001c0290d30c20c70f6, 0x1e0f70270e90f10300240e40f903f05300a02a0f5, 0x1e1000270f20ee0fa, 0xe20f10cc0ea02f02d02b]))
    (.fork (.leaf [0x9108b01100b, 0xae0aa0a408e08a084, 0xae10a300a, 0xf70f201a0eb, 0x1e0410d202d02a0fc0f60e20ec1000fe0f401500c01701a0c70e00da0ea, 0x1001e0ea03110002b00d, 0xee02a0f90260e50c90fc02e033016])
    (.leaf [0xed0eb08d08b, 0xd60ce0b60ae09608e, 0x360ee03002402e0f90f6, 0xd20db0d1, 0xe20fc0c20c70fe0d9, 0x1e0ec0d20270150fc0e402b02d0c20d00ce0f40e80fe0f00e2, 0xeb0260400e7]))))

private def clauseTable1 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x41033025, 0x5e05205001e012010, 0x1d91da0e8028, 0x2a00a03804a058, 0x2602c00c0f70fc0f90e70d2, 0x1e0401000ea0e20c20380fd02b02d0d30cc0d60d000d0c80c40a20cf0ec, 0xee0140e50c900a0280eb0260f00f3])
    (.leaf [0x9f09b03f03b, 0xdc0cc0c20bc0ac0a2, 0xc8fc900d6014, 0x3801e0e80f903203e05f0610e1052, 0x1001e0410d20310fc0f3, 0x1003000c02c016, 0xee0e40c90c20fc0fa0e20ea00b0ff0cd0c7]))
    (.fork (.leaf [0xbf0bb0b7, 0x7c07606405c056044, 0x4cf04b010, 0x3436a369, 0x2602c0100f70e9, 0x1001e0f30fc0f50d10c60240c3, 0xee0140f60e20f90c9])
    (.leaf [0xf10e9051049, 0xf40e60d40c6014006, 0xec9eca0fc014, 0x2602c0e901e0ee01402000a0310f00f70c70d90c902e038054, 0x1001e0f30e50330d202d0e90f40e70390f9, 0x1e1000e40e90eb, 0xe20ea0c20e502a02d0fc0cd0d20ed])))
    (.fork (.fork (.leaf [0x7b07106b, 0x7006e06203002e022, 0x367027010, 0x330b30a3, 0xf30d30fc0330ea1000e20400cb, 0x400e40310f60270fc03a03c02b0ec0ac0e30eb00b0ab0e9, 0xfe0c80270f000a0e202b0fc0c7])
    (.leaf [0xad0a504d045, 0xfa0ee0e40da0ce0c4, 0xe27e280f0008, 0x1e01c0cf0c80c7, 0x1001e0410f702603100d0f5, 0x1e1000270f20e40300ee, 0x2703a0400320fa058]))
    (.fork (.leaf [0x7106b01100b, 0xbe0bc0a807e07c068, 0x9d308900a, 0x30502f, 0x56036054014016, 0x1001e0ea03102610000f0d2, 0x150fe0f00330d60ce0d00d20d400a03900f0d80c40ca0de0a3])
    (.leaf [0xfd0f507d075, 0xc80c40a80a4088084, 0x1bb, 0x1e1000e20fa00a0410fc0290fe0ea03b03f0d30c2, 0xe50e21000ec0270290d30310ea0c300c0f9, 0x1e0eb0ec0c90260140e202a0f3, 0xe20ec0ea0d0]))))
    (.fork (.fork (.fork (.leaf [0x5d059047, 0xfe0f20f001e012010, 0x323023009324, 0x54010014046050, 0x2602c0300d20f70fc, 0x100e40310f60270fd1000ea0f40c200f0d00d80ce0d60ca0ec, 0xee0140e50c90281000260f30e00c3])
    (.leaf [0xc90c3029023, 0xe80e60e40a80a60a4, 0xcf9cfa0060c8, 0xe80110290ea0e402b0310b1, 0x100d203000d0290cb02702b, 0x1e0100271000d30ec0ef0c2032, 0xf80390f20e20c61000fa0100c90d2]))
    (.fork (.leaf [0xf70e90e3, 0x9808c08805804c048, 0x57b04500957c, 0x2931e, 0x2601001e0410310f70fc01b, 0x100e40f40d30c60f600f0e801a0db0fa0e6, 0xee0e501a0e00ce0d20da0fa])
    (.leaf [0xd30cb07306b, 0x6e06a04e04a02e02a, 0xf83f840f401a, 0x2602c0f20f60ee00d0ea033, 0x1000ec02700f0ce0d60c40e600d0170c00a3, 0x1102d0e70390330d201d04e0420520f900f0d805004c0310a304605c, 0xe20290ea0c202702b0fc])))
    (.fork (.fork (.leaf [0xa109f08f, 0xfa0e60e403a026024, 0x3f33f400602a, 0xfee32e31, 0xd0d20330210da0d60420cc03901b0d804c0600c404a02b0170a3, 0x1001e0f30310d10ab, 0x270eb02f0110e00ca0e91010fb0610a30aa04405605c0fd0af04a0b105a084])
    (.leaf [0xe10c5061045, 0x52050032030012010, 0xe850e300de86, 0x2602c0f20f81000ee0ea0f1031040, 0x1001e0410f310001405301c0c6, 0x1e0270ee0310e40290f900c0e80ea, 0xe90ec]))
    (.fork (.leaf [0xbd0ab01d00b, 0xb60b00ae09609008e, 0xc250c5005c26, 0xf0270ee01e02b0c601403f0d30ea1000e20fa0fc0fe0e402903b0d4041, 0xc902402803c02603a02e0cf044, 0xfa0e40fc0d30c40d10cb, 0xee02a0f90260fc])
    (.leaf [0xff0fb09f09b, 0xf60e40d60c40b60a4, 0x2702a00a02c05304c058, 0x2602403004604d4a6054, 0x1e0e40310f70ea0e202d0fc0d30c40270c60290a20ec0fa0ee, 0x1e0e40ee026, 0xa0e30e40ed]))))

private def clauseTable2 : Words :=
  .fork (clauseTable0)
    (clauseTable1)

private def clauseTable3 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x1d01500f, 0x58052048018012008, 0x14500d00a, 0xe600c0ec0e8, 0xc0f70e20f90fc0e70fa0d30dc0c80c2, 0x100f31000ea0e20270fd02b03c02d02f00f0d00ce0d60ca0e60c40560ec, 0x1e0ee0c90fe, 0xe00cc])
    (.leaf [0x9508f03502f, 0xd60d00cc09609008c, 0xc81c820060ce, 0x270540f70100c602c03c01e0f30140d33200200e7032, 0x1001e0d20fc0c70c20f70ea0e200e, 0x1001e0310fa0d2100024, 0xee0e40c90c20fa0e20f60c40ce]))
    (.fork (.leaf [0xb50af0ad, 0x7006e06205004e042, 0x4a50450054a6, 0xa840aaa83, 0x2602c0fc0e9010, 0x1e0e40fc0f50ec0e20d10f70ea0d30c2, 0xe30e80eb])
    (.leaf [0xf30e3053043, 0xf80f2038032018012, 0xebbebc0060ec, 0x2c0f20f801e0eb0100310360f0, 0x1001e0f30e50330f70e9, 0x1e1000270290e4, 0xe20c20e80fc0ec0cc])))
    (.fork (.fork (.leaf [0x7706b067, 0x5805604c03803602c, 0x35303501a, 0x4c00c048046, 0xdc00f0d60c401701d0ce0a3, 0xe40fc0f402502d0c40c80c20ec0c60a20e20d401d0150cc, 0xee0140e5026028])
    (.leaf [0xdd0d503d035, 0xfc0ec0e20dc0cc0c2, 0xdc90c9005dca, 0xe90f3101046061, 0x1001e0d20300f203602402d01502a0f60e5, 0x1e1000270f20e40fa0d30ee0f00330140240e6, 0xee0c70f00e20f90fb]))
    (.fork (.leaf [0xff0fb0f7, 0xbc0ba0a407c07a064, 0x75706b005758, 0xf350ef, 0x5005403003e05e, 0x1001e0f30c40a3, 0x1605804c])
    (.leaf [0xf50ed07506d, 0xb00ae09008e07006e, 0xfcdfce0ee00a, 0x2c0f20f901e02000a03301403c0540470d20c7d530cf, 0x1001e0f30e50310f700d0c9, 0x1e1000c90290e0, 0xe20270c20d2]))))
    (.fork (.fork (.fork (.leaf [0x57049043, 0xf80f20e8018012008, 0x30b02d00e, 0x4a01e00a04805e, 0x2602c0300c90f70f90280110c2014, 0x1e0fc0f400f03e03c0fe, 0xee0140e50c90280eb026])
    (.leaf [0xbd0b303d033, 0xd80d60ce0b80b60ae, 0xcdbcdc0060cc, 0x340ea0f410003f0e402a, 0x1001e0410d20f30f70fc00d, 0x1001e02a02403c01b0fa0fc0cf0d60e40d100c01502803002d0da, 0xee0f80eb0f00c80c702e031]))
    (.fork (.leaf [0xdb0d90d1, 0x9408a08405404a044, 0x54104300a, 0xc7c60, 0xea1000f80d10e00dd, 0xfc0c70c20de0da0ed0ea1010fe0e2, 0xee0f90260e502e0310280f40390f210100a0c70c90e00cd])
    (.leaf [0xd90c5079065, 0x6a06404a04402a024, 0xf730e900bf74, 0x2602c0f20f60ee00d0100ea0330140e7, 0xf30e50330f60d30f5, 0xee0f00c90f60e1, 0xe20290cc0ea027])))
    (.fork (.fork (.leaf [0x9b097089, 0x76074070036034030, 0x3a53a603c012, 0x100fb7fb8, 0x2602c0fc0d20f70410d60d40420d003a, 0xe40310d30f402502d02f02b0d00c20ce0ca0ea0a20c4, 0xee0e40270110ea02a])
    (.leaf [0xbd0b905d059, 0x5e04803e02801e008, 0xe75e760f201a, 0x2602c0f20f81000140ea0f10310f501001c02801a040, 0x410d30f60f30e21000ec036033, 0x1e1000270ee0300e4, 0xe20f10cc0ea02d]))
    (.fork (.leaf [0xa50a3005003, 0xb80aa0a809808a088, 0xb1d0af00bb1e, 0x2705501e03c02c01a01403f0d30f60f90250e40e70f4, 0x1e0410d20310260fc0e20ec1000e900d0f401a0c70d10fe03f0fa, 0x1001e0ea10002b0fa, 0x2a0f90260f50100e91000160cd0c50f3])
    (.leaf [0xfb0f109b091, 0xdc0da0bc0ba09c09a, 0x5503c01e0e902c0280ed0f5, 0xe20ee00c0fe0fc0ea0fa02003b02b0d30df0c2, 0x1001e0f30e50f702d, 0x1e0ec0c90e00d30f2027014, 0xa90a3ae1]))))

private def clauseTable4 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x41037029, 0xd80d20c8018012008, 0x2c90290092ca, 0xf80f20ee00e, 0xea1000e20fe0fc0d30fa0ec0c2, 0x1001e0e40260e20f50380fc0520c31000ef, 0xee0140fe0c900a0f00fa0f20f710001a0d2])
    (.leaf [0xaf0a702f027, 0xda0ce0c40ba0ae0a4, 0xca70c500e, 0xf0380f60f30f80c602c0e40200e801a0d3040, 0x1001e0410d20310f30e900d, 0x2e03801600e, 0xee02a0f90eb]))
    (.fork (.leaf [0xe10d30c5, 0x7e07406a05e05404a, 0x490034fe, 0xf720ecf71, 0x3602c01e0310fd1000ea0100f60ec0d20c702b0e7, 0x1001e0f30fc0f50c6, 0xe40f10f702a0f80eb])
    (.leaf [0xf50ef05504f, 0xf80ec0d80cc01800c, 0xedf0e700c, 0xf201e0f40f60ed010033, 0x1001e0f30e50f60d202602a0e90f40380310fa, 0x1e1000e40eb029, 0xe20cb0c2038])))
    (.fork (.fork (.leaf [0x7d075073, 0x7c07606403c036024, 0x37d37e026008, 0xc3d51d52, 0x240f300d0fc0100150c20f60ec0e204003d0f10d40ca02a0dc0c41000e70eb0390c9, 0x100400f30e40310f60270d30fc0f40d00c60ec0c40a20c9, 0xc480c20e10cd0c5])
    (.leaf [0xbb0a905b049, 0xfc0ec0e80dc0cc0c8, 0xe410e3005e42, 0x2602c0f20f800c010, 0x1001e0410f70f30140f5, 0x1e0270f20e40310fb, 0xee0f1]))
    (.fork (.leaf [0x81077021017, 0xbe0aa0a209e08a082, 0xa9f0b1005aa0, 0xe630e3, 0xa0eb02a04d0ed0140f5, 0x1e0f20ea02d0e40ee02f00f0e20fa01c00b0d30c20cc00d0210290c60c80530d105f05b04b0db, 0xee02a0f90260e50c90fc02e0f5033])
    (.leaf [0xf30e5093085, 0xd20c80b20a8092088, 0x5500a01e0140590c70ca0d9, 0xf20f90f70ee00c02403302002e0d30e00e4101, 0x100e20ec03a03c0f60eb0fc0d40c60d600d0f80dd0b50cc, 0x1e01404003e0ff054, 0xe80290c30ea0e4]))))
    (.fork (.fork (.fork (.leaf [0x5504f04d, 0x54046044034026024, 0x32f037014, 0x14010026034030, 0xf30d20c90f60fc0360240e00f10ded360da0cf0dc0cd029, 0xe40f60fc0f50ec0ca02903a0c803c0c400b0a3, 0x140c90270e00c3])
    (.leaf [0xdf0c703f027, 0xf20f00e60b20b00a6, 0xd190c9008, 0x270e802c03c00a0eb, 0x3602403a04405c05f03c, 0x1e0100271000d30c2032, 0x150f80ea1000cc0d00ac0de0dc0d40d60170be0a3]))
    (.fork (.leaf [0xfd0f90e7, 0x9008c08207006c062, 0x450035b2, 0xefeb8, 0x2601001e0410310f70fc0d20ea0f300d0ec0e90ee054052, 0xf40f600d00b0170cc0590550d40d60d80ab, 0xee02a0f902d0f60fe0f00ea02e0fc0c90d20c6039])
    (.leaf [0xdd0d307d073, 0x74070054050034030, 0xf99f9a0f4012, 0x2602c0f20f60ee03300b0ea, 0x1001e0f30e50310f70f900d0fc, 0x1e1000eb0140e7, 0xe20290ea])))
    (.fork (.fork (.leaf [0xb70a90a3, 0xfa0f20e603a032026, 0x43302900a, 0xd0d8fd90, 0x2602c0100f60e90140d00df0c70520f5, 0xf30310fd02b02502902d0d00c20ca0cc0e30a40a60a80ff0de0b20ac0ed0bc0b00e7, 0xee0f60fd0f20ea0f80ce0d00d8])
    (.leaf [0xd70cb05704b, 0xe80e6028026008006, 0xe93e940f401a, 0x2602c0f20f80ee0ea0100f002800a01c0f503c03a0d30dc02a0ed, 0x1001e0f30e50240f70d202602a0e9031039, 0x1e1000270ee0320e9, 0xf10380400fd]))
    (.fork (.leaf [0xc10bd02101d, 0xdc0da0c209c09a082, 0xc49c4a0c600a, 0xf00d0c61000e20210cc0d60e00c20b60d80af, 0x1001e0410d20310260fc0f3, 0x1001e1000260fa0ee0c202e0d303a, 0xee02a0270fe0f00e20c90330fc0ea0cd011])
    (.leaf [0x38032028018012008, 0xf80ea0d80ca0b80aa, 0x5401404b020049057, 0xe20fa01f0fe0ea03b01b0da0c202b0a2, 0x1001e0e40f70ea0e20c20270fc03a02d03c02b00f0d00c70ce03e0d60c40fa0560f4fab0da0ec, 0x1e0eb0e00fe0140d2, 0xe20ec0a3]))))

private def clauseTable5 : Words :=
  .fork (clauseTable3)
    (clauseTable4)

private def clauseTable6 : Words :=
  .fork (clauseTable2)
    (clauseTable5)

private def clauseTable7 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x1b011009, 0x54050046014010006, 0x1000f80e00d80c00b8, 0xf802000a1000ea, 0x2c0f300c0290240f702004100a0fc0fa0330fe0d201f, 0x1001e0311000ea0e20c20270f402800d0d2, 0x1e0e5028, 0x11])
    (.leaf [0x9108b03102b, 0xdc0cc0c809c08c088, 0xc690c500c, 0x1100d01b0170d00cc0d60bb, 0x1001e0d202402803c0260fd0f20380e000d, 0x1001e0311000fa0ee0d20240f7, 0xee02a0f90e5033]))
    (.fork (.leaf [0xc10b70a9, 0xf60f40f0036034030, 0x48702b005488, 0xe8fc9fca, 0x2601e0400e900e01a0101010540c70cf052, 0x1001e0f30fc0f50260f7, 0xee01402a0e20270f90250c70ea0c90f302d0e0])
    (.leaf [0xdf0d705f057, 0xf20ee03202e01200e, 0xeabeac0fa014, 0x2602c0f20f80ee0ea031010, 0x1001e0f30e50330ea0d20270e8031, 0x1e10002703204003c0e80eb014, 0xe20cb0ea0c202702a0fc0cc])))
    (.fork (.fork (.leaf [0x79075063, 0x58052048038032028, 0x34902f01134a, 0x1e02a00a03e028, 0x1000e20fa0ee0ba0bd0a2, 0x1001e0e40310f60270d30fc0f50ec0e20d00290250c3, 0xee0140e50260280eb00a])
    (.leaf [0xdd0d103d031, 0xf80f60ee0b80b60ae, 0xdafdb00ca008, 0x340e80100c60ea0300f901a02a1000f4014, 0x1001e0d20f202401502a0f700d, 0x1e1000270e90e40300d30ee0f10f902a02e014, 0xee0c70f00c90eb]))
    (.fork (.leaf [0xfb0f90f1, 0xaa0a80a406a068064, 0x6fd0670056fe, 0xc830c3, 0x2a0f40ea03e0fe, 0x100300ea0270e20c70f000e0ee, 0xe20fc03d0330fe0be0b3])
    (.leaf [0xf70e9077069, 0xa008c08006c06004c, 0xfc10f301c, 0x2602c0f20ee00d010033, 0x1001e0ec0d303e0f70c400d0c90d00c60f40a40a6014, 0x1e1000c90d203f0ec00f0fc0e0015, 0xe20100c20d20cc0d0]))))
    (.fork (.fork (.fork (.leaf [0x3f03b037, 0xf40f00e6014010006, 0x30502f009306, 0x4002c02602000c, 0xd0c91000e20290200fa0ee03a015, 0x1001e0f30380fc0f503c03203e00f0df0c70f9052, 0xe51010e70f90cd0c5045])
    (.leaf [0xbf0af03f02f, 0xd60d00cc0b60b00ac, 0xccbccc0da014, 0x270f70100c602c03c0f90f53200f301e0140e70200d3032, 0x1001e0410d20f70ea00d0270330f40140c3, 0xf30240f60e3, 0xee0f80eb0f00c90ce0e203002e]))
    (.fork (.leaf [0xd50cf0cd, 0xa009a08206005a042, 0x52304900b524, 0x39035, 0x2601001e0410310f70fc0d20ea01b1000f90f50f3, 0x1001e0f30fc0d202b0f90dd, 0xeb0330410f30a20aa0c0093])
    (.leaf [0xc70c3067063, 0x6c06204c04202c022, 0xf51f520060ee, 0x1e0140330df0c503e047054, 0x1001e0f30e50330d20e90310f9, 0x1e10003903f0ec0ee0140d20e60fa0f80f2, 0xe20cc0c20ea0fc02b0310ac0100dc0d0])))
    (.fork (.fork (.leaf [0x9f097087, 0x7c07606c03c03602c, 0x39f3a002600c, 0xe6faefad, 0xfc0ea1000e20e90fa0140c20c70ce0df0200ec, 0xe00c20ce0ca0de0a20aa, 0xee0140f00e20110eb0c9])
    (.leaf [0xc10b3061053, 0x54046034026014006, 0xe6be6c0e4010, 0xf20f801e03101003903f0d2, 0xe9e61e240240e402ae660ed, 0x1e1000270f2, 0xe20f10cc0ea02d0270c9029024]))
    (.fork (.leaf [0x9d08f01d00f, 0xb20a80a6092088086, 0xaffb000a400a, 0xf60170110f001b0d60d00bb, 0xc90240e90fb02e03a0cf044049, 0x1001e0ea02b0330f40f70c3, 0xee02a0f90260e50c9])
    (.leaf [0xf50ed09508d, 0xda0d20ba0b209a092, 0x1e01401003003e, 0xf20ee00a0f00d2c7f0c20df0cd, 0xe20ec02903102d02b0fc0ca0d40c20c40cefaa0a20c90f0, 0x1e0eb0ec0e00d30fc0e402702b02d0c20d00ce0ee0e30f40a20de, 0xa4ade0afadb]))))

private def clauseTable8 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3d039027, 0xd40d00c6014010006, 0x110032a6, 0x5a02604603a01a, 0x2602c00c0210d30cd01a046, 0x1001e0f30310260ea0c3, 0xee0140e50c900a0280eb0260f00f60fe])
    (.leaf [0xb90a3039023, 0xc80c60c40a80a60a4, 0xca10cd008, 0x270eb01e0f30540200e800a0f00f902d0140e2100031, 0x1001e04139702402803c0271000ea0f40f70e20e50ec00d0e90140f801b, 0xf90240eb0f10f603c, 0x4c0c70d9060]))
    (.fork (.leaf [0xd70c90c3, 0x80074066060054046, 0x4e504f0094e6, 0x270a70a3, 0x2602c0100f7041014, 0x1e0f30e40fc0f50d10c20d30f7, 0xee0140f60f9])
    (.leaf [0xf70eb05704b, 0xfe0e80de0c801e008, 0xed70eb005ed8, 0x2602c0f20f80ee0f0, 0x1001e0f30e50330d20260e9039031, 0x1e1000e40eb02902a014, 0x2802b])))
    (.fork (.fork (.leaf [0x7b07506d, 0x7a06606403a026024, 0x36f37003e018, 0x83095015, 0x2602c0d30fc0330f70c80fa, 0x1e0f60fc0f403e03c0ed0e90b00bd0b60fb, 0xee0fe0c80270290f00e20100eb0c3])
    (.leaf [0xb70a7057047, 0xf20f00e60d20d00c6, 0xe2d0e900fe2e, 0xc01c0c80cc, 0x1e0410f702703f02900f0140fc0d40e80c3, 0x1e1000270f20e40ee0fa014, 0xee0e20f00cd]))
    (.fork (.leaf [0x7d06f01d00f, 0xb20b00ae07207006e, 0xa6b0af00c, 0x3a100e, 0xfd0300f30100f9014, 0x310cc0dc03d0d60d00ac0b6, 0xee0e20fe0f00fc0fa0330d60ce0d00d41000520de0ca01b0c40504c900f03900a])
    (.leaf [0x1010ff08107f, 0xcc0c60ac0a608c086, 0x380550320f30f90f5, 0x2602c0f20ee0330fa01e0d30e40f5014, 0xe20ec0d303102d02b0f60ea0c20d60a20f0, 0x1e0ec0c90d20260150fc0f50e20ef0e802a0300290400520f9, 0xc3cc2cc1]))))
    (.fork (.fork (.fork (.leaf [0x61057049, 0x6004c04204002c022, 0x32902700e, 0x3800a02a028, 0xf30f600a03602e0eb0240f1101, 0xe40f60270e00ca0d40c802b0c40c60d60d80bd0aa0a4, 0xfe0f20d20da0fa01b0de0b2])
    (.leaf [0xd90c5039025, 0xfa0ee0e40ba0ae0a4, 0xcff0c700dd00, 0xf0270e80200f70f90ef0f300c01f03a0400320f5, 0xf30f603602403c0e4, 0x100400300380d30c30f10f905302c00c, 0xee02a0f00e5]))
    (.fork (.leaf [0x1010f30e5, 0x9c09608c05c05604c, 0x58358404c010, 0xd1cf6, 0x2601001e0410310f70fc0d20f30f90f50e503a0d1, 0x1001e0f30fc0c6, 0xee0fe0e20ea0fc0c70de0c2])
    (.leaf [0xdd0cf07d06f, 0x7c06c05c04c03c02c, 0xf8ff900ea008, 0x260e900a02000e01a0fb03a02e0d90c90d10c7049, 0x1001e0f30e50d202b, 0x1110002d0e50eb0f30f60f00410e70390330d203f05501d04e0420d40520f900f0e00f50da0d80de05004c0bd0a3031, 0xe20290ea0c2027])))
    (.fork (.fork (.leaf [0x9d099095, 0xfc0f60e403c036024, 0x41541602c00a, 0x2444e44d, 0x2602c0fc0d20f70330e9, 0x1e0400e40f60fd1000ea0f402d02f0d00cc0d60dc00d0aa0c40ad, 0xee0140f00eb])
    (.leaf [0xd10c9051049, 0x5e05403e03401e014, 0xe8be8c0f6012, 0x2602c0f20f80ee0ea031100029, 0x1001e0410e5033, 0x1e1000270ee0e40320e9, 0xe20f102702b0d000a0f4011]))
    (.fork (.leaf [0xbb0b101b011, 0xde0ca0c209e08a082, 0xc5003c42, 0xee02902f0fa0e20d50c9, 0x1001e0410d20310260fc0f300d0d101b, 0x100f00ee02f0e202d00c0c20cc0c90d0, 0x2a0f903802e0e50c90330eb0e00cd0fb01a03102d0e701c0e90b40b10f3041])
    (.leaf [0x34030026014010006, 0xea0e80ca0c80aa0a8, 0x3605403304905f061, 0xef02e00a03e0f500e04d04a02a, 0x1001e1000ea0e20c20fc0ec0fa0ee0d2, 0x1e0ec0c80f20e60e5028, 0xe30240e9]))))

private def clauseTable9 : Words :=
  .fork (clauseTable7)
    (clauseTable8)

private def clauseTable10 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x37029023, 0x5805604c01801600c, 0x1d50e5024, 0xe80260280e6, 0x2c0f300c0360240f702000a0fc0fe0f00e801503f0d20c20e0c7f0dd, 0x1e0400f70ea0e20c20380fd0f40dc0ca0c80fa0a20a60b00bd0a90ae0ee, 0x1e0ee0f00f30f5, 0xcd])
    (.leaf [0xa1093041033, 0xd80d60ce09809608e, 0xc870cb00dc88, 0x340ef0eb01e0e9020014, 0x1001e0410d20310fc0f30f90f7, 0x1001e0310fa100024, 0xee02a0f90c90e20eb]))
    (.fork (.leaf [0xbb0b90b1, 0x7a06606405a046044, 0x4c74c8050008, 0x5b60425b5, 0x2602c0fc, 0x100f30e40fc0ec0270f60d20c90c3, 0xee0f602a0e30e80f8])
    (.leaf [0x1010e5061045, 0x1000f8040038020018, 0xec10f100dec2, 0x2602c0e901e01402000a03110103e, 0x4002a054049047057, 0xaf130e20ecfaefab, 0xe20cb0ea0c20e502a03802e0300fc0cd0e00c6])))
    (.fork (.fork (.leaf [0x8106f069, 0x5e05205003e032030, 0x36102300b362, 0xced72d71, 0xd30fc0f60ec0cb, 0x1001e0e40310f60270d30fc0f40d10ec0ac0e200b0a3, 0x140fe0c80380f00330e20d300a0410f70eb])
    (.leaf [0xe10dd04103d, 0xe80e60e40c80c60c4, 0xdeb0c5008, 0x2602c0f20f800c0100f4038, 0x1001e0410d20f70f5, 0x270e90e40fc0240f6, 0xee0c70f00eb0e6]))
    (.fork (.leaf [0x71065011005, 0xc00b40a6080074066, 0x8dd0870058de, 0xf1fc6, 0x14040020060054, 0x1001e0ea03102610000f0f0, 0xee0fc02e0fa03c01a03a])
    (.leaf [0xfd0f107d071, 0xcc0c20ac0a208c082, 0x2, 0x2602c0f20ee00d0330e40d3, 0x100f30e21000ec0270290d30310f70f80210c20e90560c9, 0x1e1000e00ec, 0xe20c20d20fc0ec]))))
    (.fork (.fork (.fork (.leaf [0x61053045, 0xf80f60ec01801600c, 0x31331403c016, 0x4802801e03e05e, 0x1000e20fc0f90e00de0da0dc0c2, 0xe40310f60270fc0f40c200f0d00df0ce0ca0ec0ee0c50f10e6100, 0xb0f90e70470425b34c304904f])
    (.leaf [0xbb0b903b039, 0xfc0ec0e20bc0ac0a2, 0xce10d100dce2, 0xe80110290310e40fc01d0b1, 0xc91000ea0e20f40fa0ec0c20e0, 0x1600c02104c0ce0c70d6048, 0xf80f10e5]))
    (.fork (.leaf [0xdf0db0d7, 0x9008c08605004c046, 0x55f56004400a, 0xa850af, 0x2601001e0410310f70fc0d20ea1000f80f400c0f30d1, 0x1001e0f30fc0c60ea0f70fb, 0x2a0f90260e50eb02e0380100e70f303e050054])
    (.leaf [0xdf0c707f067, 0x7a06605a04603a026, 0xf79f7a0ee010, 0x2602c0f20f601e00a0100140eb0330e7, 0x1001e0f30e50d20f50f702b, 0x1102d0f60ec0f001d00d0ce0c402b0ca00f0b60bd, 0xe20290ea0c202702b0fc0ec0d0])))
    (.fork (.fork (.leaf [0x9b09708b, 0xf00ee0e203002e022, 0x3d93da02600a, 0x504c84c7, 0x2602c0ea0e90140cb02a0c700a, 0xb00e90a20e20e60fe0a501a0c1, 0xee0140f00e202a])
    (.leaf [0xd50c3055043, 0x5804c03802c01800c, 0xe7fe800060f0, 0x1e0100d20d90d0, 0x1001e0410f30e50240ea, 0x1e1000270ee0e40290fa0fc0ec0e20ea00c, 0xe40ea0cd0ca0c40c60d00f8]))
    (.fork (.leaf [0xaf0a900f009, 0xbe0b40aa09e09408a, 0xb8f0b1005b90, 0x1000e20fa02903b0410c9, 0x1001e0410d20310260fc0f30e900d0d1, 0x1001e0ea1000240260c20cc0e5, 0xee02a0f90e20fc0ea0f503e0e90e101a0fe0e70c70450c5])
    (.leaf [0xfb0f509b095, 0xfc0e20dc0c20bc0a2, 0x2702b01e0f20fe02d, 0xf20f90e202401e0e70ed0e5, 0x1001e0f30310f70fc0d20280260f50e900c0f90e70c40c6, 0x1e0eb0ec0c90f30140ee, 0xe40edea0]))))

private def clauseTable11 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3502f02d, 0xd80d60cc01801600c, 0x2e902700a, 0x6005800c02004c, 0x2c0f300c0360f603001102e0f8, 0x1001e03102603d0e20f50fc0c20d21010280ef, 0xee0140e50c900a0eb0f0])
    (.leaf [0xb70a9037029, 0xd20d00c60b20b00a6, 0xcbb0cf005cbc, 0xe80201000e60290410c6, 0x100411000330fa0e60da0c6, 0x2e0240300ee0f60f9, 0xee0f902702e0e40c80ea02500b0f10c7]))
    (.fork (.leaf [0xdd0d90c7, 0x7607006e05605004e, 0x50550604c00a, 0xd1d6fd70, 0x2602c010, 0x400fc03802c00f0ec0e800c, 0xee014026])
    (.leaf [0xf50f3055053, 0xf20f00d20d0012010, 0xf17f180f0008, 0x2602c0f20f80f6, 0x1001e0f30e50f60d20260f505200d030, 0x1e1000eb0290fa0ec0ee0140e7, 0xdae0280c3dab0d20da0c9027])))
    (.fork (.fork (.leaf [0x97087083, 0x7a07206603a032026, 0x38338402a00e, 0xcadb0daf, 0x2600d03a0fa0e90ec02e015, 0x1e0e40f60270fc0e00f403e0c60ec0cc0e30a3, 0xee0140f00260e2011033])
    (.leaf [0xaf0ad04f04d, 0xf60f00ec0d60d00cc, 0xe9003e5e, 0x2602c0e900c0f70c70160d904c, 0xd31000e90e2e240240330e00ed0e40ef, 0x111000ee0fa0e20f00140c90c2, 0xf1b]))
    (.fork (.leaf [0x91085011005, 0xbc0ba0a209c09a082, 0xac3ac40a800a, 0xf8f0eb, 0x1001e0d202402803c0260f60e50f30f005400d01b, 0x1001e0ea03110002b033, 0xee02a02d0f70fe0f00c90f40cd0d20ce0c3])
    (.leaf [0xfd0e709d087, 0xe00ca0c00aa0a008a, 0x270ee05505e0100e60c603001e01400f01a032, 0xe20ee00c0200fc0fa0d30c20e00f00fe0ea, 0x100e21000ec0d30f60d40c20c40ce0d00f90f00da0a30d6, 0xf60ec0c90d20270150e402b02d0250290310ee0e800e0e30a20ab, 0x2802c]))))
    (.fork (.fork (.fork (.leaf [0x5b059051, 0x56054044036034024, 0x2b00333c, 0x200140e61000f4, 0x2602c0300d20fc, 0x100e40310270d30fc0e00ec0e20ca0d00290250c90c6, 0xee0fe0100f00ea0f204103102a0f80f60d2])
    (.leaf [0xd10cb03102b, 0xfc0ec0e80bc0ac0a8, 0xd550cf008, 0xf0380e801002c03c0f3028, 0x1001e0410d20f300d0ea, 0x1e0100271000ed, 0xee02a0c70c9]))
    (.fork (.leaf [0x1010f70e9, 0x9809608e07807606e, 0x5f30430095f4, 0xcbf0cb, 0x2601001e0410310f70fc0d20ea0f300d, 0x1001e0f30fc0ea0fa00d, 0x3103f0410fb0a20ed0500420c005e0ba0ac082])
    (.leaf [0xe10df08107f, 0x78076058056038036, 0xfadfae0e6008, 0x2602c0f20f600d, 0x1001e0e21000ec0d303c03e0ea0f80210c60d40d60c40a20c100d0fc0fe, 0x1e1000eb0280f9, 0xe20290380c202a02e0d00d2])))
    (.fork (.fork (.leaf [0xc10b30a5, 0xfe0f20e803e032028, 0x43d03301543e, 0xd1c7fc80, 0x2602c0fc0d2014, 0xe40fc02402a0f603d0ea0d20c9c810c40c3, 0xe40f60e202d04102f1000ea03100f0fa0170c70c20dc0ee01d0d0])
    (.leaf [0xd50cf05504f, 0xec0e802c02800c008, 0xe9fea00ea008, 0x2601e0140100ff0e701c0fd05b054, 0x1e0ec0f70260fc0e800b03a01c, 0xfc0f00e20c20d90de0fe, 0xe20f10270c2040]))
    (.fork (.leaf [0x93085033025, 0xce0ca0c408e08a084, 0xc4fc500ca010, 0x380300f90f1032010052, 0x1001e0d202402803c0260fd0f300d0d10e003e, 0x1001e0311000260fa0ee0d20c30f9, 0x270fe0f00e20fc0ea0100c201a0f203f0d2])
    (.leaf [0x3803602c01801600c, 0xf00ee0d00ce0b00ae, 0x3a0e602601a0fa, 0x2000c00a0d30e00d8, 0x311000ea0e202b0a20bd0b1, 0x1e0eb0c9, 0xd20c20290270cc]))))

private def clauseTable12 : Words :=
  .fork (clauseTable10)
    (clauseTable11)

private def clauseTable13 : Words :=
  .fork (clauseTable9)
    (clauseTable12)

private def clauseTable14 : Words :=
  .fork (clauseTable6)
    (clauseTable13)

private def clauseTable15 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x1f00d005, 0x52048046012008006, 0xfe0f40de0d40be0b4, 0x5801604e05600e, 0x2c0f300c0290240f702004100a0fc0fa0330fe01f0f40d2, 0x1001e0e40310f70ea0e20c20270fc0290d30e80f40c4, 0x1e0e50280c9, 0xc3])
    (.leaf [0x97089037029, 0xd40d00c6094090086, 0xc65c660ce008, 0xf0270ee0f70f80100c602c03c01e03200d0510210ed, 0x1001e0410c90310260fd0f300c0d10f60d603f, 0x1001e031100026, 0x270fe0f00e20330c20fd0e60110410d90f703f0eb]))
    (.fork (.leaf [0xbb0b10a9, 0xf80f20ee03803202e, 0x46b46c00602c, 0x4c522521, 0x2602c0fc0140540ee0c3, 0xe40fc0e202401502a0d20c90c70d10ea0c20ca02900d, 0xee0140f602a0e20eb])
    (.leaf [0xd90d5059055, 0xf80ec03802c01800c, 0xea7ea80e6010, 0x260f80e901e0ee0140ea1010100ff0e70280d301c0dc03f, 0x1001e0f30e50330f70d20e9, 0x111000f30ef0290e403102b0f40150ea0fb0f60f00fe0e2ea70c90e7, 0xe40ca0290e80ea0c3])))
    (.fork (.fork (.leaf [0x77067063, 0x5804a04803802a028, 0x34702500e, 0x1a05a052046, 0xf30d30fc0110f601a0c20da0e20f1101, 0x310270d002d02b0c60cc0ab, 0xc80330390c3])
    (.leaf [0xdf0cf03f02f, 0xf20f00ee0b20b00ae, 0xdab0cf005dac, 0x270e80100c602c03c0f33200f901e01401a03f0fc0f70200f5, 0x300f30f600c0270ec0f50f8, 0x1e010, 0xf10e5]))
    (.fork (.leaf [0xff0fb0ed, 0xbe0bc0a207e07c062, 0x6a306d0056a4, 0x454c2, 0x10026030014, 0xe40fd1000ea0f402b02700d0d30f70e20c60f8021033, 0xee02a0260f60e40e20fa0fc0f10c90fe0e0])
    (.leaf [0xff0e707f067, 0x9a08407a06405a044, 0xfbb0ff016, 0x2c0f90ee1000e20fa0fc0330ea0fe0f504003d0380530d3, 0x2702b0c60c40c80a40ca0a8, 0x1e1000eb032, 0xca02901d0260c90dd00f]))))
    (.fork (.fork (.fork (.leaf [0x41037033, 0xf20e80e6012008006, 0x27003300, 0xc0fc01c0ec0e8, 0x2901700b0ca01d0dc0c80d60c40a3, 0x1001e0f30310fc0f50eb02b00f0d00df0c71000c4052, 0xeb03802a02e0f903e0e7054047])
    (.leaf [0xbb0ad03b02d, 0xd80ce0ca0b80ae0aa, 0xcc50d100fcc6, 0xef0e80c60f80291000e201a0d30ec04101403f020, 0x1001e0d20300f30f70fc0f90c20e000c0e5, 0xf10f70300e9054049, 0xee02a0eb0f00c90c70cd]))
    (.fork (.leaf [0xdd0d10cb, 0x9008e08205004e042, 0x52104d008, 0xecfacfab, 0x2601001e02a0f90f50e70f30ec00c0d00df0c70140e9, 0xfc0c70c20de0da0ed0ea1010ca0e2, 0x150f90260e5f6d02e0280ec03c03a0fc0c90e00c700a])
    (.leaf [0xff0f905f059, 0x1000f80e00d8020018, 0xf39f3a0e400c, 0x260f60ee00d0e90fe0fc0e20fa0e410000f0ea0f50330380210280d3, 0x4005400f06001d, 0x1e1000eb0e90140e7, 0x2402a0d20da0eb0f90e70f60c901d0260330100d101a0cf02e0390e4])))
    (.fork (.fork (.leaf [0x9708b087, 0x8007406a04003402a, 0x39d02f00b39e, 0x390b90a3, 0x1e0d201000e0d0, 0x1001e0e40f60270d30fc0f403e0d00ec0c40ac0de0a3, 0xee0e40f002d0410e20310ea02f0fa0c20cc0e00a2])
    (.leaf [0xc10b1061051, 0x48046028026008006, 0xe690e700e, 0x1000ea0e20d30c20dd, 0x1001e0410f700d, 0x111000270f20e90e50ef030032, 0xe20f10cc0ea0270c902900a]))
    (.fork (.leaf [0x8f08d00f00d, 0xb60b40a4096094084, 0xaf90a9005afa, 0xee0f60ec0ce0d40d60cc0f40b6, 0x410c90310260f60e21000f80ee0fa01a01dcdc0d80d1, 0x1001e0ea031, 0xee02a0f90260e50c90fc02e])
    (.leaf [0xfb0eb09b08b, 0xd40d00b40b0094090, 0x100e60f30f900c0e5, 0xe20ee00c0290330200410fe0ea0d30df01a, 0x1001e0e50e21000ec0270290d30310f60eb0fc00d, 0x1e0ec0270150f20e4028, 0x3131f02e]))))

private def clauseTable16 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3d02b027, 0xd20c80c6012008006, 0x1dd0ed02c, 0xf20f00100d00d2, 0x2602c00c0f70fc0f90e70fa, 0x1001e0f30310f7, 0xa0e202d0330390f00e00310fe0d3])
    (.leaf [0xa90a3029023, 0xde0d00c20be0b00a2, 0xc970df01c, 0x380eb01e0f30e800a0f00f903203e05f0310610e20c20ca0e1, 0x240e90e402a02e0ea, 0x2e05003005604e, 0xf902702e0c90320f10e20ea01003e0ee0e60cc]))
    (.fork (.leaf [0xd90c50c3, 0x7006c06605004c046, 0x470034e0, 0xf6e8ce8b, 0x2602c0100f70410f10ed, 0x1001e0f30fc0f50d10c6, 0xee0140f60e20f9])
    (.leaf [0x1010e9061049, 0xec0e80cc0c800c008, 0xecf0f901a, 0x2602c0f20f80ee031, 0x1001e0f30e50330d20260e90f803103c03a014, 0x1e1000e40eb02903202b0fa, 0xe20eb0ed])))
    (.fork (.fork (.leaf [0x7b07706b, 0x8007a06204003a022, 0x36b03b01536c, 0x514ff500, 0x2602c0d30fc0150c20f70400ca017fa90ec, 0x1e0400e40310f60270fc0f40d10ec0c70e30ab0e90d4, 0xee0140e503200a0e20d30ea0c202e])
    (.leaf [0xbf0a505f045, 0xec0e80e60cc0c80c6, 0xe2b0ef00c, 0x2602c0e900c03a04000b0f501c02a1010e70fd03c, 0x1001e0410f7026031, 0x1e1000270f20310ee0fa0f00140d3025, 0xee0c7]))
    (.fork (.leaf [0x6f06d00f00d, 0xb60b00ac07607006c, 0xa670b1008, 0xebe7c, 0xf00300260f40e6, 0xea02d0ee0e402f0a40bb0ad, 0xee02a0f90260e50c90fc02e0f50330160cd0da01b00a])
    (.leaf [0xfb0f907b079, 0xd60c40b60a4096084, 0x1b9, 0x2602c0f20ee00d, 0xe20ec0d303102b0f60ea0c20d60d00a20f0, 0x1e0eb0ec0c90e00d2026014, 0x305306]))))
    (.fork (.fork (.fork (.leaf [0x5b051049, 0x5e04a04203e02a022, 0x32532602c00a, 0xfe0e801e0c80de, 0x2c0f30300c90f701003600e0d10cf03c049, 0xe00d40c600d01d00f, 0x140fe0c900b0280ea0260f90e70f70c30f502e03b])
    (.leaf [0xd90c3039023, 0xfc0e80e40bc0a80a4, 0xcfd0cf00a, 0xe80f70eb, 0x1001e0410d20f30f7026, 0x1e0100271000d30ec0c2032, 0xee02a0f0cdc0e5]))
    (.fork (.leaf [0xf30ed0e5, 0x9e09c08805e05c048, 0x57f04700c, 0x64d047, 0xfc0ea0e200d0fa0ec0ee0f000f01d0a2, 0xe40f40d30f60c3, 0xee02a0f90260f60e50eb])
    (.leaf [0xd50cd07506d, 0x8006a06004a04002a, 0xf8b0ef005f8c, 0x2c01e00a03c02802a048, 0x1001e0f30e50d203c0310f9, 0x1110002d0e50eb0f30410e70390330d203f05501d04e0420d40520f900f0e00f50da0d80de05004c0310a30bd0b70ab, 0xca0290ea03802a02e0e801d0d400a])))
    (.fork (.fork (.leaf [0x9d095093, 0xf40ea0e403402a024, 0x41141200602e, 0xfd60fcfd5, 0x2602c0fc0d20e90fa05603c0fe01405201c0d00c3, 0x1001e0e40310f60270d30fd1000ea0f40d00c60ca0a3, 0xee0140f00eb0110d2])
    (.leaf [0xd90c7059047, 0x58052038032018012, 0xe87e880e400e, 0x35, 0x1001e0410f3100, 0x1e1000270e402b0f60e60fc0c8, 0xe20f102702b0d000a0f40110ec]))
    (.fork (.leaf [0xb50af01500f, 0xbe0b20b009e092090, 0xc29c2a0c8008, 0x3805500c0f902c0ed0f5, 0x1001e0c902402803c0260fc0e50f30ec0e900c0d101a0c701c, 0x1001e0ea1000c300d, 0xee02a0270e50f00e20c90330fc0eb0fa0cd])
    (.leaf [0x32028026012008006, 0xec0e60cc0c60ac0a6, 0x3603c0f30f602c0eb, 0x2602c0f20330fa0d3, 0xe40fc0d40c40f40dc01501d0a4, 0x1e0eb0ec0f3, 0xaf0ad0a90a3]))))

private def clauseTable17 : Words :=
  .fork (clauseTable15)
    (clauseTable16)

private def clauseTable18 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x39025023, 0x5e05404a01e01400a, 0x1bb005008, 0x1e01c0fe0fc0e8, 0x2c0f300c0290240f70200410f900a0fc0e70fa05805601f, 0x1001e0f30310f70ca0c90ec, 0x1e0ee0c9, 0x101])
    (.leaf [0x9d09103d031, 0xd20d00ce09209008e, 0xc850cd00a, 0x270ee01e0ea0c601403f0fe0fc1000e20fa00f0d302902b0e403b041, 0x2403c0380360f90e5016056, 0x1001e0310fa0d2, 0xee0f902702e0e40c90290f10e20eb0250100530fe0cd0f6]))
    (.fork (.leaf [0xbf0bb0ad, 0x8007a06206005a042, 0x4c304d0054c4, 0x32102e, 0x2602c0fc0fa, 0x1001e0f30fc0f50d10c60f7, 0xee0e40f60e30e80f90fa0170a20c200f05305c0d80d60ce0d00d20de0da01d0ae])
    (.leaf [0xf10e5051045, 0xfe0f403e03401e014, 0xebf0e500a, 0x2602c0f20f80ee010028, 0x1001e0f30e50330f7, 0xa0f3fa90e50eb0f00e9, 0xe20cb0290ea0c202b])))
    (.fork (.fork (.leaf [0x7f077067, 0x5605004e03603002e, 0x35f02b008, 0x3803202e00e, 0x2602c0300fc0110240f7041029, 0xf30e40310f60270fc0e00f40d10c20ec0c60e30cc0d4, 0xee0140e5028])
    (.leaf [0xdb0d903b039, 0xfe0f00e20de0d00c2, 0xdcf0c500a, 0x2c0f20f800c03403602401001e00b0f402a038, 0x1001e0410d20e5, 0x1e1000f20e40fa0ef0eb, 0xf00eb0e6010]))
    (.fork (.leaf [0x69063009003, 0xc00ac0a608006c066, 0x79306d005794, 0xd910cd, 0x1000f40260400e6, 0x1001e0f30fa052, 0xee02a0f90260e50c90fc02e0f50330e003c0160ce028])
    (.leaf [0xfd0ef07d06f, 0xbc0b609c09607c076, 0xfd1fd20e200e, 0xf20f70ee1000fa02000a0f00140d20df0e001a, 0x1001e0f30e50310f700d, 0x111000260ea0e902a0cb0c7049014, 0xe20c20cc]))))
    (.fork (.fork (.fork (.leaf [0x5304d045, 0xfe0f40ea01e01400a, 0x30d30e028010, 0x5000c01004604c, 0x2602c0300d20f70fc0f90110c2, 0xe40310f60270250c200f0d00ce0d60ca0ec0ea1000e60210170c4, 0x140e50c90100280ea1000260f90e70fc0520e00cd0c3016])
    (.leaf [0xbd0b503d035, 0xee0ea0e20ae0aa0a2, 0xcdf0c500a, 0x200f900c0e706004c, 0x1001e0d20f31000ea0e20f40f902701500d, 0x1e0100fa0d31000e40c202901b02de6102f0e60ee, 0xee02a0eb0f00e3]))
    (.fork (.leaf [0xe10d70d3, 0x9c09608405c056044, 0x55904900555a, 0xc9c7e, 0x2601001e0410310f70fc0d20ea01b1000f5, 0x100e40300f4026, 0x1502a0f90260e50eb02e0310280fb03801a0d80d20f303a])
    (.leaf [0xcf0c706f067, 0x7c06405c04403c024, 0xf770e500e, 0x1e00a0ea0fe0fc01c0d30de, 0x1001e0f30e5033, 0x290d40c80d60ce0c40dc0c60a3, 0xea0c40da0e801d0d00a40a80a60bd0d20c6])))
    (.fork (.fork (.leaf [0x9b09108b, 0x1000ea0e204002a022, 0x3d302d0053d4, 0x30330402a, 0x2602c0fc0d20f70410d60d40420d0, 0x1e0e40f60270fd0ea02b0ca0c40c80cc0ac0c60ec0e30e10b70ab, 0xee0140f00e20eb0f30d2])
    (.leaf [0xc50c3045043, 0x5e04a03e02a01e00a, 0xe79e7a0fc01e, 0xf800d0ee00f0ea0e20ec0390d30c20d80ce, 0x1001e03003203a01a052, 0x1e1000270ee030, 0xf1e240eb]))
    (.fork (.leaf [0xad0a500d005, 0xb80b20a8098092088, 0xb530ad005b54, 0x380550100c60300140f80520490f1032, 0x310360f60ec1000e90f800d0d10e001d02e00f, 0x1001e03002a0f50240260d20d602f00b0e70d8, 0xee02a0f90260fc0330ea0f10d60ce0d0016])
    (.leaf [0xf70f3097093, 0xec0e20cc0c20ac0a2, 0xee00a01e0140200e40f60ca0ce0db0c9, 0x2602c0f20ee, 0x1001e0f30e5, 0x110d00fc0e40d20270290e80d40c601d0a3, 0xea0e30e7]))))

private def clauseTable19 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3d03102b, 0xde0d40ca01e01400a, 0x2e52e6006022, 0x38028032, 0xea0e20fe0ee0ca0e10c2, 0x1001e0e40f603d0e20ec0fc0c20d21000ee02f0fa, 0xee0140e50c900a026])
    (.leaf [0xbf0a703f027, 0xcc0c80c60ac0a80a6, 0xcad0d3014, 0xf0ea0e40290e800b0c200d0ce0da03b0a20ad, 0x1001e0410d203102c, 0x10030014016, 0xee0cd0e20c20fa0c40cb]))
    (.fork (.leaf [0xdd0cb0c7, 0x7807606c05805604c, 0x503043009504, 0xca20ccca1, 0x2602c0100410e70d1, 0x1001e0f30fc0f5024, 0xee0140fa026])
    (.leaf [0xf90f1059051, 0xf20ee0d20ce01200e, 0xf130ed005f14, 0x2601a0eb0f003a0ed, 0x1001e0f30e50330d20260e90310d1, 0x1e1000eb0e90290ed, 0x2a0c30cc027])))
    (.fork (.fork (.leaf [0x7d079075, 0x7006c06603002c026, 0x38103100c, 0xa8b1ab19, 0xd1000ea0c20ec0e20dc0ca00b0170de0d60c401d0a2, 0x1001e0f30310fc0c60ec0c4, 0xee0140f00260e2011028])
    (.leaf [0xb30ab05304b, 0xf80ee0ea0d80ce0ca, 0xe45e460ee008, 0xf20f80c701e0c80d2, 0x1001e0410f70f30e5, 0x1e1000270f20ee0fa0300f1, 0xe45]))
    (.fork (.leaf [0x89083009003, 0xc00ac0a20a008c082, 0xabd0a7005abe, 0xbed0a7, 0x1001e0410d20310260fc0f70f30e9, 0x1001e0ea031026, 0xf90e50160cd0c5045])
    (.leaf [0xeb0e708b087, 0xce0ca0ae0aa08e08a, 0xf03805505e0100e60c601e0140290f30f81000e8, 0x2602c0f20ee03301e, 0x2702902f0ca0c60c40c80ce0aa0a4, 0x1e0eb0ec0c90e00d2014, 0x400e40270f402f0290ce0150fd0d01000b00e80e600f]))))
    (.fork (.fork (.fork (.leaf [0x5f05b04d, 0x4e04a04402e02a024, 0x331332034016, 0x3803600c02c016, 0x2602c0300c90fc0100400e20c70f102a0d10cf028101, 0x1001e0f30310fc0f50d1, 0xee0140e50c9028100])
    (.leaf [0xd70c9037029, 0x1000fa0e60c00ba0a6, 0xd370d1008, 0xf0340e80100c600a0ea0f70f302903002a00d, 0xc90e20c20fa1000d1, 0xf20fa1000c90320290c202ee610ee, 0xee02a0c70c90d2]))
    (.fork (.leaf [0xfb0f10e9, 0xa009a08208007a062, 0x490035ee, 0xe7f30, 0x2601001e0410310f70fc0d20ea0f300d0f5, 0xe40fc02503f0ee0fa0e603b0bf, 0xf90260e502e03102803a00a0c90e00160c7])
    (.leaf [0xe10d7081077, 0x7e07205e05203e032, 0xfa90e9005faa, 0x2602c0f90f60ee00c030, 0x270290310f00f40150e60c40c80ca0a3, 0xe80ec0e60f80a30a80ac, 0xe20290c202b03102d0ce0250ac0d40a2])))
    (.fork (.fork (.leaf [0xb30ad0a5, 0xfe0ea0e803e02a028, 0x43702500f438, 0xc3c62c61, 0x2602a0400c70530cb054, 0xfc0ec0e202d0331000d3, 0x280c90d90db03805b])
    (.leaf [0xd30cd05304d, 0xf40e6034026014006, 0xe9b0ef005e9c, 0xf80ee0ea3971000f602803602400a040038, 0x1700f0ce0d60c40210c1, 0x1e1000270ee, 0xcd03802ad8dc860d2c7f0ce040]))
    (.fork (.leaf [0x97083037023, 0xd40c60c4094086084, 0xc4d0c900e, 0x360f601e0f901002c03c0140e5, 0x1001e0410c90310260fd0f300d0d10e90f7, 0x1001e0311000260fa0ee00d, 0xee0f90270e50c90eadab0100e00d20f50f3])
    (.leaf [0x3e03402a01e01400a, 0xf60ec0d60cc0b60ac, 0x3605403403000c0240f70eb0200ed04b, 0x2602c0f20330fa, 0x1001e0f30310f70fc0d2, 0x1e0eb0c90e5028, 0xec]))))

private def clauseTable20 : Words :=
  .fork (clauseTable18)
    (clauseTable19)

private def clauseTable21 : Words :=
  .fork (clauseTable17)
    (clauseTable20)

private def clauseTable22 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x1d01100b, 0x5804a04801800a008, 0x900313e, 0xf80f20d80d2, 0x290d20c3, 0x100400e41000ea0e20c20270fd0f400d02c39d0ca0cc02e0e60ec, 0x1e0ee0c90140fe, 0x2e])
    (.leaf [0x8f08d02f02d, 0xd80ce0ca09808e08a, 0xc6b0cd00fc6c, 0x3c01e01a03f01c0290fa0dc0fc, 0x1001e0410d2031026, 0x1001e0310fa0ee0c60d4029e650db00a, 0xee02a0f90c90f0]))
    (.fork (.leaf [0xbd0b10ab, 0x8006a06206004a042, 0x48d02f00a, 0xc9dc9dca, 0x1e00e01a010055052, 0x1001e0f30fc0f50d10c60f70d2, 0xee0e20fc0fa0c70c20ea0c80fe])
    (.leaf [0xdf0d905f059, 0xf20f0032030012010, 0xeb10f701beb2, 0x2602c01e01402002800a03c03e054, 0xf30e50330f70d3026, 0x1e1000290e403102b02d0e80f60ec0fc0f00150f40fe0e201a, 0xe20cb0290ea0c20e40270c6])))
    (.fork (.fork (.leaf [0x81071065, 0x5e05404a03e03402a, 0x34d34e032014, 0x5802e03804e00e, 0x2602c0300fc0110240f703602e01b0320cb, 0x1001e0e40310f60270fc0e00f50ec0e20ca0d40d00290250c80c20c70c4, 0xee0fe0c80260410e20f00280ea011])
    (.leaf [0xdd0d303d033, 0xee0ea0e20ce0ca0c2, 0xdb3db40c800c, 0xa02d02900c03102b0ee0f00e20fa0d70c6, 0x1001e0d20300f202603c0f70ee, 0x110270f20e40fa0ee0f00330e60fc0a3, 0xee0c70f00e20e5011]))
    (.fork (.leaf [0x1010f70f3, 0xb60ae0a407606e064, 0x73906900573a, 0xafd0a7, 0x1401e0f90fb03e, 0xea0270e20c70ca0f80ed00e03f, 0xee02a0f90260f6])
    (.leaf [0xf70eb07706b, 0xa0098080078060058, 0xfcb0e5009fcc, 0x2602c0f20ee00d0330280e401a, 0xdc0d60c40ce0d40170a3, 0x1e100c280d20280ec0fc0d60ce0d00560fa0cb060042054520014, 0xe20270c20d20ec0d0]))))
    (.fork (.fork (.fork (.leaf [0x59045043, 0xf80ea0e801800a008, 0x30730803000a, 0x5a01a04e05200e, 0x2602c0300d20f70fc0f9029011, 0x100f60270d20c90fc0ec02e00b0c3, 0xee0f60f20fc0ec0170330d20f40ce0d60d40a3])
    (.leaf [0xbd0b103d031, 0xd20d00ce0b20b00ae, 0xcd10d701bcd2, 0x270f701002c03c0ed0140300f3053, 0x1001e0d20300f30f70fc0f802800c02603c0e5, 0x240e40f303c0f6, 0xee0f80eb0f00c602e0310280cd]))
    (.fork (.leaf [0xdf0db0cd, 0x9a08608405a046044, 0x53d53e006044, 0xf530e3, 0x2601001e0410310f70fc0d20ea01b1000f90d1, 0x290c20da0e00a20ce03b0a9, 0xee02a0f90260f60e50eb02e0390fc0c70cf])
    (.leaf [0xd70c3077063, 0x7e06205e04203e022, 0xf6ff700060f0, 0xf90e90f5038028055, 0x1001e0e50e21000ec0f60d20270e80f50f0307320031, 0x1e0e60d200e0fe0f2, 0xe20290cc0ea0270fc02b])))
    (.fork (.fork (.leaf [0xa108f089, 0x7807206e03803202e, 0x3a302d010, 0xf0f70f6f, 0xfc0e20fa00f0ec0dc0cc01d0fe0ee0f005105d0a2, 0x1001e0e40310f60270d30fc0f40d00c70ec0a3, 0xee0140f00e20110eb0f60d2])
    (.leaf [0xbb0b705b057, 0x4c04802c02800c008, 0xe6fe700f6014, 0x2602c0e901e0f504000a0d30cb0e1055, 0x410d31000270e20e40e60fc0ec01503d0f40e0, 0x1e1000270ee0300e4014, 0xe40cc0ea02602b0160fc03d0e80d604000f]))
    (.fork (.leaf [0x9d09501d015, 0xb40b00a6094090086, 0xb19b1a0060a8, 0x3805501a0140f90320400e70f30f4020, 0x1001e0c90e50f30d10ff045, 0x1001e0ea10002b0fa0ee033, 0xf90100cd0e70c5016045])
    (.leaf [0xfd0ef09d08f, 0xe00d40c00b40a0094, 0xf720f30e70f00eb, 0xf20f70e20290320fe0fc0ea0fa02004103b0e400a02b01e, 0x100f30e210002903000f0f70c60a200d0f50fa0bd02a0ad0ab, 0xe00d30ca02b02d0310c20d002f0ce0fe0f00f40a20de, 0xcac640c30c7]))))

private def clauseTable23 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3b031029, 0xd80ca0c801800a008, 0x230032c4, 0x1c05c01e04805e, 0x2602c00c0f70e6, 0x1001e0e40310f602603d0e20ec0fc0ea0c20d2, 0xa028038])
    (.leaf [0xb90a5039025, 0xdc0c80c40bc0a80a4, 0xca30c900bca4, 0xefe9ee240ed, 0x1001e0410d20310f30f70e900a, 0x2402e0300f90f102a0f70ee05404b, 0xee02a0f90eb0f0]))
    (.fork (.leaf [0xd30cd0c5, 0x7c06c06805c04c048, 0x4e904500c, 0xc2c83c84, 0x2602c0f703c053, 0x1001e0f30fc0f50c60f70c3, 0xee01402a0f90eb])
    (.leaf [0xf30ed05304d, 0xfe0ea0de0ca01e00a, 0xedbedc0e4008, 0xf802004100a0fa1000fc0e20ec0f603903d03b0c80d3, 0x1001e0e50f40140f9, 0x1000fc0e203d0410c20e00dc0a2, 0xe20cb0c20ea0cc])))
    (.fork (.fork (.leaf [0x8107f06f, 0x7406a06403402a024, 0x37902900537a, 0xebfc7fc8, 0x1e0d30fc0150c200e0f60ec0e20dc1000e70ea0f80fa, 0x1001e0f30310fc0d1, 0xee0140e50f0])
    (.leaf [0xaf0a904f049, 0x1000fa0e60e00da0c6, 0xe33101015e34, 0x2603a01c0e703c01a0fd05a, 0x1e0f700f0ec0f40e80dc0c80de, 0x1e1000270e400c0d302b0e60f40c8, 0x150d401b0de0b40be09b]))
    (.fork (.leaf [0x7d07101d011, 0xb80b60ae07807606e, 0xa850af008, 0xe7e40, 0x2a06004005404a, 0x1001e0310f60f00fa00b0d2, 0xee02a0f90260e50c90fc02e0f50330160cd])
    (.leaf [0xf70e3097083, 0xda0c60ba0a609a086, 0x3805505f0100e60c601401a0320f90f4, 0x2602c0f20ee0330fa01e0d30e4, 0x1e0e21000ec02703c03e02b0fc0ca0d40c60c40c80a200d0f90fe0aa0e00a4, 0x1e0eb0ec0c90e00d2026, 0xe30240f3]))))
    (.fork (.fork (.fork (.leaf [0x5d05104b, 0x5c05a04203c03a022, 0x32b02501132c, 0x340e60260f4014, 0x2602c0300d20fc0110290f9, 0xe40f60270fc0e00ec0e20ca0d40c802d02f0250c40c20c60a20ee, 0xee0c90f00330410f20e1])
    (.leaf [0xcf0c702f027, 0xec0e80e60ac0a80a6, 0xd030cd010, 0xf0270e80110ea02d0f20fe0e20fc0310f401d0ec, 0x1001e0410d20f300d0ea0e50fc0f5, 0xfc0fa0e40ee00f0e20f601701d0ba, 0xee02a02e]))
    (.fork (.leaf [0xfd0eb0e7, 0x9e09209005e052050, 0x58b58c05a018, 0x37d027, 0x2601001e02e01403804904264c05805e056, 0x1001e0300fc0f40d30f10de00f0ea1010ca0140fe, 0xe50f00e00d20da01001a0fa])
    (.leaf [0xdd0d107d071, 0x7606e05604e03602e, 0xf93f940e800c, 0xc01e0e90f501c055, 0xe20ec0fe0fc0a20fa0bc, 0x1110002d0e20ec0f00410330d203f01d0fe00f0ce0d00de0bd, 0xe20290ea0c20d2])))
    (.fork (.fork (.leaf [0xb90a50a3, 0xf00ec0e603002c026, 0x42d02700542e, 0xe2e26e25, 0x2602c0fc0d20f7, 0x1001e0e40310f60270d30fd0ea0f402b0d00ce0ca0c4, 0xee0140f00f60c9])
    (.leaf [0xe10c9061049, 0x60058040038020018, 0xe8f0fb017e90, 0x2602c0f20f80140ea0311000ff0f60e702801a01c040, 0x1001e041, 0x1e1000270ee0320fa00d, 0xfc0e80e40a80bc]))
    (.fork (.leaf [0xbb0b701b017, 0xe00cc0c20a008c082, 0xc470d1009c48, 0x2705401e03c01402000a02c028048, 0x1e02802d0f60e50ec0e80d00df0d60f9, 0x1001e0310260fa0ee00d0c302e, 0x2a0f903802e0e50c90330eb0e00cd0fb01a03102d0e701c0e90b40b10450f3])
    (.leaf [0x3802a02801800a008, 0xfc0e80dc0c80bc0a8, 0x1e0f70f30e9057, 0x2602c0f20330fa0e70160f500e, 0xe40ea3f302802402a, 0x1e0ec0c80f20e60e5, 0x250ea0e80e40b1031]))))

private def clauseTable24 : Words :=
  .fork (clauseTable22)
    (clauseTable23)

private def clauseTable25 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3302d025, 0x5605004e01601000e, 0x1d70e70271d8, 0xe60f20f0010, 0xc0f70ea1000e20200f900a0fc0e70d30e0, 0x1e0e40310f70ea0e20c20270fd0f402b0290dc0cb0cc00d0c90c4, 0x1e, 0xcb])
    (.leaf [0xa1097041037, 0xce0ca0c20ae0aa0a2, 0xc8b0c5010, 0xfc0110f00e20c20d00dc01d0a2, 0x1001e0410d20310fc0f30f70e5, 0x24056054044, 0xee02702e0e40c90c20300fc0fa0e20ea0250100fe0cd]))
    (.fork (.leaf [0xc10b70b3, 0x7406a06405404a044, 0x4cb04f00c, 0x36002a35f, 0x2602c0100f70e9041014, 0x1001e0f30fc0f50f60d30ea024, 0xee0f60e20fa03a03202d02f0c20ce0d60cc0eb017])
    (.leaf [0xf90e7059047, 0xe80e60c80c6008006, 0xec50e3010, 0xf80ee01402004100a0310330f01000f603f0d3, 0x1001e0f30e50330d20260e90f50ea, 0x1e1000270e4, 0xf00290ea02a0260fd])))
    (.fork (.fork (.leaf [0x7b077069, 0x8006a06204002a022, 0x36336402800c, 0xebed7ed8, 0x26037, 0x310f603802b0ec0ac0e300b0ab0a60f0, 0xee0140e50f00110e20d20eb])
    (.leaf [0xb30a3053043, 0xfc0e80e40dc0c80c4, 0xe230ed005e24, 0xf20f801003101e03901a0d2, 0x1001e041030025, 0x1e1000270f20e40300ee0f1, 0xee0c70e20c9]))
    (.fork (.leaf [0x71069011009, 0xb80ac0a807806c068, 0x8b0039cc, 0xcfdc8, 0x360ed0300540240f702000c0eb04b, 0xf202d0330fa0ee0d20d60d403d0e40fc02f0d80ce0d00cc0170150a3, 0x1502a0f90260f70e50c90fc0f50330cd03d0160cf])
    (.leaf [0xfd0f307d073, 0xdc0c20bc0a209c082, 0x22, 0xee01e1000e20fa0110140410fc033029f130f00fe0d3, 0x1001e0f30e50310ea0c300d0f9, 0x1e1000ec02a, 0xe20cc]))))
    (.fork (.fork (.fork (.leaf [0x5d04b047, 0xf60f00ee01601000e, 0x2900331e, 0x5201004e05000e, 0x2c0f301e0300c90f70fc02803602401000e0d10cf0c503c, 0x100f400f0ec0e60f0, 0xe500b0f00ea02d0330410310f30f90e70d20f70d60d80d00de0ca0ce0a30b6039])
    (.leaf [0xc10bd04103d, 0xfe0f00e20be0b00a2, 0xce7ce80e0012, 0xf900c0e704c048, 0x1001e0410d20f30f700d026, 0xf20fc0f60ec0f80ee027, 0xee0f80f002d0fe0f20e20c71000fa0330c9]))
    (.fork (.leaf [0xf90e50e3, 0xa0094086060054046, 0x51003576, 0x39027, 0x2601001e03102803c0fc0d20f20fa0f100a, 0x100f30270c60f602c00f0e803c, 0xeb0fb0a20aa0ba0c00820a0])
    (.leaf [0xd70c9077069, 0x72068052048032028, 0xf7df7e0f2014, 0x2c01e02003301403c0ed0e502805404704b, 0x1001e0f30e50d20f5, 0x2d03305205004c046090086, 0xe20290ea0c202702b0fc0e9])))
    (.fork (.fork (.leaf [0x9b09508d, 0x1000fa0e204003a022, 0x3e13e203e012, 0xc2c46c45, 0xd60170c40a3083, 0x400380fd1000c20cc0ac0c60a20a50e0, 0xee0140f00eb0c90f3])
    (.leaf [0xd10c5051045, 0x5204e03202e01200e, 0xe830e900a, 0x260f20f800d1000140ea0fa0e2031020, 0x37, 0x1e1000270e402b00c0f40e60c8, 0xe20f102702b0c60c90d2]))
    (.fork (.leaf [0xad0ab00d00b, 0xb80b60ac09809608c, 0xbe90a9005bea, 0xf0ee1000e20fa0210ba0a2, 0x1001e0410c90310260fc0e50f30ec0e900c0210d100acbb0f5, 0x1e0ea010100028, 0xee02a0260f70e4032])
    (.leaf [0x1010f70a1097, 0xe80e40c80c40a80a4, 0x2705502e0300f70e9024049, 0xf90f70e20fc0d30c20de0e7, 0x1001e0f30310f70c30fc0d20260a40c4, 0x1e0eb0ec0c9, 0x240e50e3]))))

private def clauseTable26 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3f03b02d, 0xd60d00ce01601000e, 0x2eb02f00d2ec, 0xf810000c0200ec, 0x2602c00c0fc0d20e70f90ea, 0x1001e0f3031026, 0x140e50ee0c900a])
    (.leaf [0xb10ab03102b, 0xe00da0c60c00ba0a6, 0xcbfcc00ca008, 0xf602000a0ec0140f00c90e00db, 0x1001e0410d20f30f70fc0f9028026, 0xf40300f60f0, 0xee0eb0f002e0310e4]))
    (.fork (.leaf [0xdb0d10c9, 0x7e07207005e052050, 0x50904700f50a, 0xe430eae44, 0x2601001e02a0f70c901b0f90f50e70f300c0d10140e50e9, 0x3001b02502e02c00c, 0xee0f90260f60e502e0fa0c70390f200a0160cd0c9])
    (.leaf [0xf90f5059055, 0xf80f20d80d2018012, 0xf1bf1c0ee00c, 0xb0ea0fc0e40dc0ca0c401d0a4, 0x1001e0f30e50240d20260e80f40fc0310390f9, 0x1110002402e0ebe5f0300ec0ee0150e7, 0x280cd0c90260e50e702e03a0f901d0cf0c5038])))
    (.fork (.fork (.leaf [0x99095083, 0x7e06a06803e02a028, 0x38903d014, 0xa50a3, 0x1000410e00de0d40f40fe03f0b4, 0x100e40f60380e00f40d00c60ec0ca0c50c20cc0aa0e30a20c80ad0a40d4, 0xee0e402d02f00f0170cc0dc01d0f60d60a3])
    (.leaf [0xbf0ad05f04d, 0xf20f00ee0d20d00ce, 0xe630e3009e64, 0x2602c0f20f800c1000ee, 0x1001e0410f700d033014, 0x1e1000270f20ee0fa0f1, 0xe20f10cc02f0ea02d02b0d000a]))
    (.fork (.leaf [0x91089011009, 0xb40a60a4094086084, 0xaddade0060a4, 0xc650cf, 0x1001e0410d20310260fc0f30e90f90f5, 0x290cc00c0c3, 0xf90160e701005204c])
    (.leaf [0xf50e9095089, 0xdc0cc0bc0ac09c08c, 0x3c0140f300a0e802c0280f9100020, 0xf20e20ee00c0200fc0fa0d20f00fe0ea0c20e00da, 0x100e20ec02702b0fc0ca0d40c20c40d00a30c6, 0x1e0eb0ec0c90e00d20f30ee0e8, 0x330c8]))))
    (.fork (.fork (.fork (.leaf [0x61057053, 0x52048046032028026, 0x34102d009342, 0x20034026014040, 0x2602c0300d2, 0x1001e0e40310f60270fc0e00f50ec0e20ca0d40d00290250c90c70c4, 0xee0140e50c9028])
    (.leaf [0xdd0cb03d02b, 0xf80ee0ea0b80ae0aa, 0xd730c3008, 0xf0270e80100c602c03c00b0f30f800d0e6, 0x1001e0410d20f300d0e2, 0xe902402ae660e40ed0f1, 0xee02e0eb0f0026]))
    (.fork (.leaf [0xfd0f10eb, 0xb00ac0a207006c062, 0x62b04f00562c, 0x21011, 0x2d01e02803c0fc01a0fa01c, 0x1001e0f30fc, 0xee02a0f90260f60e5])
    (.leaf [0xf90e5079065, 0x8007a06005a04003a, 0xfb10f100c, 0xf20290e80fa01a03b0d2, 0x100e21000ec0270290d30310ea0c30fd0f40fe0f0, 0x1e1000eb0f9, 0xe20290270c2])))
    (.fork (.fork (.leaf [0xbd0ab0a7, 0x1000f40ea04003402a, 0x44544604001c, 0x2b397398, 0x2602c0fc0f70e901401003c, 0xfc0ec0e202d03303d0d3, 0x140f102a03802e0f90530eb0f303e101])
    (.leaf [0xd90d1059051, 0xfe0e803e02801e008, 0xea30e900c, 0x2602c0f20f80ee0ea03101002901a, 0x1001e0e50e21000d20260f50fc0520e80f9, 0x10003102b02d02f0ec0fc0a20c20d00ce0f00e2, 0xe40ea02b0ca0290fc0e803d0c40a3]))
    (.fork (.leaf [0x8b08702b027, 0xd60d40c4096094084, 0xc57c580d2018, 0xc602901a0fa0e803b0e6, 0x100fd0f30e500c0f9, 0x1001e10002d0fa0ee00c0d20c202f00b0e403d0f9, 0xee02a0f90e50c90330fc])
    (.leaf [0x3603002e01601000e, 0xfa0ee0da0ce0ba0ae, 0xf20ee0d20ce00e, 0x2602c0f200c020, 0x100e40311000ea0e20c20270fc0290dc0db0f40c60c50e00cb0d60c9, 0x1e0eb0e5, 0x33]))))

private def clauseTable27 : Words :=
  .fork (clauseTable25)
    (clauseTable26)

private def clauseTable28 : Words :=
  .fork (clauseTable24)
    (clauseTable27)

private def clauseTable29 : Words :=
  .fork (clauseTable21)
    (clauseTable28)

private def clauseTable30 : Words :=
  .fork (clauseTable14)
    (clauseTable29)

private def clauseTable31 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x15009003, 0x3e03403001e014010, 0xfe0f20de0d20be0b2, 0x2c0e800c0280ec, 0x290240ea1000e20410fc0fa03c0f40d20e00cb0e4, 0x1e0e40ea0e20c20fc03c03e0dc0e80ed0c40ce0ca, 0x1e0e50280c9026, 0xfc0d2])
    (.leaf [0x8f08902f029, 0xe00cc0c60a008c086, 0xc650cf008, 0xf0ee0c60ea02b0170210e403b0c40da0dc0d60c1, 0x100260ec00c0e901a03a0e6, 0x1001e0311000260fa0ee, 0xee02a0f90e50c9]))
    (.fork (.leaf [0xb50af0a9, 0xf20f00ee03203002e, 0x2f003468, 0x2637d37e, 0x2602c0fc0f703c, 0xe402402d02a0d20c9cdcc810ea0c3, 0x140e40f10f602a0e20270f903203005301a0c70eb0c80f303e])
    (.leaf [0xdd0d305d053, 0xf00ec03002c01000c, 0xea70e7010, 0x1e0ee0140f001002f0e20c203f0c90d0, 0x1001e0f30e50330ea0d20270e90fa056031, 0x2003803a0400f901a0fb060, 0xe20f10c200a])))
    (.fork (.fork (.leaf [0x5f05b059, 0x60054046040034026, 0x34502300d346, 0x2803c01c05c048, 0x2602c0300fc0110240c9041, 0x1001e0e40310f60270fc0e00f50ec0e20ca0d40d00290250c90c71010a3, 0xfe0c80e20f00fc0d2])
    (.leaf [0xd50cf03502f, 0xfc0f60ec0bc0b60ac, 0xd930c900a, 0xe80c601401a0f40fa0e6, 0x1001e0410d20f3026, 0x1e0101000f1, 0xee0c702e0c90f0]))
    (.fork (.leaf [0xf50f30ed, 0xbc0ba0a207c07a062, 0x64d047008, 0x2940e, 0xe40fa0d30fe0140fc01e01a02003c1000e20f40c6, 0x1001e0f30f70c600f, 0xee02d02f0e20fa0100330c90e00c6])
    (.leaf [0xf90e7079067, 0x94084074064054044, 0xfb7fb8100012, 0x2404002a05304a054, 0x1001e0f30e50310f70c300d, 0x1e1000eb0c90d20e0, 0xe20290c202b]))))
    (.fork (.fork (.fork (.leaf [0x4103d031, 0xde0d40d001e014010, 0x2f12f203e012, 0x52046010050, 0xf60170f40d60d40150a3, 0x1001e0f30310d20fc0f50ea, 0x100f00eb0f7])
    (.leaf [0xb30ad03302d, 0xde0d20c80be0b20a8, 0xcc3cc40c800c, 0xc60291000e20d30ec0410140200c9, 0x1001e0410300f30f70fc0f90c20e0014, 0x3805602c05804c, 0xee0f80eb0f00c90c70cd02e]))
    (.fork (.leaf [0xdb0cd0cb, 0x9c08c08205c04c042, 0x51d04700551e, 0xafcafb0ac, 0x2601001e03102803c0f70fc0c90ea01b0f90f50e70f300c0d10cf0e9, 0x1001e0f30fc0d21000f9, 0xee0f90260f60e50eb02e0fa])
    (.leaf [0xfb0f905b059, 0xf80f60d80d6018016, 0xf35f360ee008, 0x2602c0f20f8, 0xec0f60fc00b01c01b, 0xa0260eb02a0140e7054, 0x2402a0d20da0eb0f90f60fc01d02603301001a05004e0e4])))
    (.fork (.fork (.leaf [0x9f099085, 0x7806e06a03802e02a, 0x39b39c024008, 0x2c72c8026, 0x1e0c901000e01a0cf052, 0x1001e0f30310fc0c6, 0xd90c80cbcfc0d1])
    (.leaf [0xbb0b105b051, 0xf60f40f00d60d40d0, 0xe670eb00de68, 0xf800d1000ee00f0ea0fa0e20210290d30c20390c80cc0ce, 0xd30f70270e20f903f0fc0e70c7, 0x1e1000270f20ee, 0xf10cc0e20ea02f]))
    (.fork (.leaf [0x9b08b01b00b, 0xb60ae0a409608e084, 0xae30a900c, 0x38035, 0x1001e0410d20310260fc0f30e90f9, 0x1001e0ea03110002b, 0xee02a0f90260e50c90fc02e0330e0])
    (.leaf [0xf30eb09308b, 0xda0ce0ba0ae09a08e, 0x37c00a02903042f, 0xf20f90f70ee00c02403302002e0e70d30e00e4, 0x1001e0e50e21000ec0270290310f60eb0fc0ca0d40c20c40ce00d0c80a3, 0x1e0eb0ec0c90e00d20f3, 0xb011]))))

private def clauseTable32 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x4103f025, 0x5e05405001e014010, 0x1db0eb02b1dc, 0x1e03c02801c03e, 0x2602c00c0f70fc0f90e70fa0e0, 0x311000ea0e20c202b0dc0cc0d00a20ac, 0xc90e20390f20311000f50d20c20d1])
    (.leaf [0xa109f04103f, 0xd00ce0c20b00ae0a2, 0xc93c940e0018, 0x290fa1000e20e00d50c9, 0x1001e0410c939702402803c0380360e90f70d901b0d10ea0fe0cf0df00f00d, 0x1600c01c03c02c, 0xee02a0f90c90e20cd]))
    (.fork (.leaf [0xbf0bb0b9, 0x6c06806604c048046, 0x4d14d205e012, 0xede23e24, 0x1e0311000ea0f40100e20d20c70410fe0f80ee03f01402b0ec, 0x1001e0f30fc0f50d10c6024032, 0xee0140f903803c03a0400320eb01a])
    (.leaf [0xf70e9057049, 0x1000e60e00c6020006, 0xecbecc0fe016, 0x1e0ee01400a0f01000e20fa0c90de0c20ec0d0, 0x1001e0d202d0fc0ee03c03a02101a0fa, 0x1e1000e40eb0290fa014, 0xcb0290c3])))
    (.fork (.fork (.leaf [0x7707306b, 0x7e07006203e030022, 0x36936a034012, 0xe5f0f1e60, 0x1e01000e01a04e052, 0xf302702d02f0c20ce0ac0e30a20a60b00ae0b2090, 0xee0140e50f00110e20eb])
    (.leaf [0xb30a5053045, 0xfc0f60e40dc0d60c4, 0xe290e700be2a, 0x2602c0f20f800c01002b, 0x1001e0d30f702402d03c0e00f20cc0c202a0ed02800c0ee, 0x200380400f90140f5060, 0x380320f10eb0f8]))
    (.fork (.leaf [0x7b06b01b00b, 0xc00b40aa08007406a, 0xa630ad005a64, 0xcbc9c, 0x2a05401400a04a, 0xea1000e20ee0c20fe0ca, 0x150d401b0c405e0420500110a40b408209b])
    (.leaf [0xff0f707f077, 0xce0c40ae0a408e084, 0x13, 0x1e00a0fe0ea03b03f02b0db, 0x100ec0d30f60dc0d60c40d00ce0a30f0, 0x110e001403d02b0dd, 0xe20ec0d0011]))))
    (.fork (.fork (.fork (.leaf [0x5504f049, 0xfe0f40f001e014010, 0x32502d00a, 0x1a0fa0e60c60da, 0x2602c0300c90f70100d10cf0c50280410e8, 0x1001e0f30310d2, 0x260f90e70f70f501a02e03a038049055])
    (.leaf [0xd50c3035023, 0xfa0e60e40ba0a60a4, 0xcfb0c5009cfc, 0x270e800a0ea0e602b0c8, 0x1001e0d20300f700c0260ec0e904905603f, 0x1e0100271000d30ec0ef0c2, 0xee02a0f002e]))
    (.fork (.leaf [0xf70f30e3, 0x98092088058052048, 0x57d04f00b57e, 0xc3c24, 0x2602a0c70540140d40e002000a, 0x1001e0f30fc0c60ea0e7, 0x2d0fe0f00e20330fc0c8])
    (.leaf [0xcf0cd06f06d, 0x7806a05804a03802a, 0xf870f901e, 0x260f20f90f60ee00d020032, 0x1001e0f30e50c202b03a00f02d0df0c70ce0f702100b0fd00d, 0x390d203f0d80de0b20b80be092, 0xe20ea0c20da0ce0fc0ec0d00a2])))
    (.fork (.fork (.leaf [0x9d099091, 0xfc0e80e403c028024, 0x2900340e, 0x32003131f, 0x2602c0fc0d20f70330e903c0140d1, 0xe40310d30ea0f402b02502d0d00c60ca0a60c4, 0x1403a04005901a060])
    (.leaf [0xcf0c704f047, 0x56050036030016010, 0xe870e500e, 0x2602c0f20f81000ee0ea0f1031, 0x1001e0410f3100014053, 0x1000f30e40f00f4f720f60e20d30c60eb, 0xe20f103a0400ca0c40c20e9]))
    (.fork (.leaf [0xb50ad01500d, 0xba0b20ae09a09208e, 0xc290c9008, 0x2705502a02c00a058053, 0x1001e0c903c0e90d101a0c701c0fb03a0dd052, 0xea0e202903f03b0fc0c60c80a200d00b0fe0cc0bb, 0xee02a0270e50f00e20c90330fc0eb0cd016011])
    (.leaf [0x1010ff0a109f, 0xfc0e40dc0c40bc0a4, 0x270ee00a02b01e0140e20fa03f0c7, 0x2602c0f20330fa0d30e4, 0xe40ea0c30fc0d30290e8, 0x1e0ec0df0e80fe00c0cd028, 0xec0e6]))))

private def clauseTable33 : Words :=
  .fork (clauseTable31)
    (clauseTable32)

private def clauseTable34 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x1f01b017, 0x5e05c04801e01c008, 0x1b700b0051b8, 0xc0e60ec0c60cc, 0x2c0f300c0290240f70200410f900a0fc0e70fa01f0f4, 0x1001e0f30310f70d2, 0x2702b02d03102f0cc0c20d00ce0e00d70c70a2, 0xfc0d3])
    (.leaf [0x99091039031, 0xdc0d60cc09c09608c, 0xc830c3009c84, 0x270c60c40e60e40a3, 0x1001e0410d20310f902d0c70f60e50ec0e21000f5, 0xfa0271000e40ec0e601b00f0210ce0c40ca0ac00b0da0a3, 0xee02702e0e40c90290fc0fa0e20eb0250100fe0cd0f60d2]))
    (.fork (.leaf [0xb50b30ad, 0x7e07006205e050042, 0x4a9049008, 0x4c64c64b, 0x2602c03d38000a, 0x400e40fc0ec0e20d10c61000ea0d40d60c40c80a20fa0ee05400f0510ca00d, 0xee0e40f60ea0c90c70fc0fa0c4])
    (.leaf [0xf90e3059043, 0xfe0f203e03201e012, 0xebd0e7009ebe, 0x2602c0f20f80ee0100280f6, 0x1001e0f30e50330f70fc, 0x110270f30e503203002a014024049054, 0xaf19])))
    (.fork (.fork (.leaf [0x7d06f067, 0x6005804c04003802c, 0x35b02f00535c, 0xd800c0160cc0d6, 0xf300d0d30fc0110c80f702901a00f0e103204705104503b0f00da, 0x310f602b0ec0170ac0f000b0ab, 0x100f00fd0eb])
    (.leaf [0xdf0d703f037, 0xf00ee0e20d00ce0c2, 0xdcd0c7008, 0x2d02f0ee0f00a20c20ce0ec0b00e2, 0x1001e0410d20e50f700d, 0x1e1000270f20e40300d30ee014, 0xee0c70f00e2]))
    (.fork (.leaf [0xff0fb0f9, 0xb20a80a6072068066, 0x75b065008, 0x2d35a, 0x360240f40f60e4, 0x1001e0f30fa0a3, 0xee02a0f90260e50c90fc02e0f50e00d203c0160ce02800a])
    (.leaf [0xff0ed07f06d, 0xb60b4096094076074, 0xfcf0e700dfd0, 0x2602c0f20ee00d0330280e4, 0x1001e0f30e50310f700d0a3, 0x1e1000c9, 0xe2027]))))
    (.fork (.fork (.fork (.leaf [0x57053043, 0xfe0fc0e801e01c008, 0x30b30c02c00e, 0x28026032, 0xf301e0d20f70fc0f902802400a0c200e01a0fe03c, 0xe40310f60270250c20d00d80ce0d60ff0eaf520ee, 0xee0140fe0c90100e20f00ea10002d02a0ec0d20fc0f6])
    (.leaf [0xb90b5039035, 0xd60d40d00b60b40b0, 0xcdd0c7009cde, 0x340f41000e20fa0c603c0fe01e01401a0fc0e40d3020, 0xf71000e20f80c20e00cb00c0ec, 0x300f603802c0e50ec, 0xee0f80eb0f00c80c70e202e]))
    (.fork (.leaf [0xe10dd0d1, 0x9a08e08405a04e044, 0x54304900c, 0xedb0e5, 0x2601001e0410310f70fc0d20ea01b1000f30ec00c0ee0540d1, 0x1001e0f30fc0d200d, 0xee0f90260f60e502e0f40390f210100a0c7])
    (.leaf [0xe10c5081065, 0x74064054044034024, 0xf750e300df76, 0x2602c0f20f60ee00d0100ea033014, 0xe21000ec0330f60d30f402c0310f00fe0150fc, 0x1e1000eb0140e70290f90d3, 0xe20290cc0ea])))
    (.fork (.fork (.leaf [0x9308d08b, 0xee0ea0e202e02a022, 0x3a9041016, 0xe9faafa9, 0x2602c0100e90560140520d40420d00df0c70380e50f9, 0x1e0400e40f60270fd1000f402d02f0ca0c40c80c20cc0c60ec0e30e0, 0xee0e40f00f602e])
    (.leaf [0xbf0bb05f05b, 0x5404a03402a01400a, 0xe77e780fe01c, 0x2602c0e901e1000ee0140f10f501003400a0400d30c202a0c90cb, 0x1e0e50ea0e800a, 0x1e1000270ee030029, 0xe20f10cc0ea]))
    (.fork (.leaf [0xb50a3015003, 0xb80ac0a809808c088, 0xb1f0a700c, 0x2705501e02b0100c602c0300140d30f70f80f30470f5, 0x1001e0410d20310260fc0f30e900d0d10fe, 0x1001e03002a02402600c0d20e5, 0xee02a0f90260fc0330ea0f10e00c70ce0d0016])
    (.leaf [0x1010f10a1091, 0xde0dc0be0bc09e09c, 0x550140f20e60200610530c6, 0xe20ee00c0290fe0fc0ea0fa02003b0e400a0f702b0d3, 0x1001e0f30e50ea, 0x1e0eb0ec0c90e0, 0xf8e0e4f8b]))))

private def clauseTable35 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3b02d02b, 0xde0dc0c801e01c008, 0x250032e2, 0x3a03202601a, 0x2602c00c0f70fc, 0x1001e0e40310f602603d0e20ec0fc0520c3, 0xee0140c90c20110e20f00f70eb])
    (.leaf [0xb90a7039027, 0xdc0d60c40bc0b60a4, 0xca90cf011caa, 0x270e40290e80e60a3, 0x1001e0410d20310f3, 0x380f80f6016, 0xee0ea0cd00b0e21000c70c20fa01b0a20fc]))
    (.fork (.leaf [0xe10df0c5, 0x8007806a06005804a, 0x50150200604e, 0x11091085, 0x2602c0100410e70d101401c, 0x1001e0e40fc0f50ec0e20d00d30c70c20f70ea0f9, 0xee01402a])
    (.leaf [0xff0ef05f04f, 0x1000ec0e00cc02000c, 0xee10e300e, 0x260f20f800d0ef0f6014, 0x1001e0f30e50330d20260e9031014, 0x1e1000e4, 0xe20280c20e80cd02d0fc01dc7f0cef730260e500a])))
    (.fork (.fork (.leaf [0x8107d073, 0x6c06806602c028026, 0x37f02500b380, 0x4c60424c5, 0x2602c0300fc, 0x1e0f30e40310f60270d30fc0f40d00c60ec0c40a20c80e30ab, 0xf00e20110e60f201b0fa0c20ca0de0da0dc0a2])
    (.leaf [0xad0ab04d04b, 0xfe0f20e80de0d20c8, 0xe450ef008, 0xf20f80200411000fa0e20f00330c701e0fe, 0x1001e0410f70f300d, 0x1e1000270f20e4, 0xee02f]))
    (.fork (.leaf [0x8107d02101d, 0xb00ac0a209008c082, 0xaa30a3008, 0x385010, 0x1001e0410d20310260fc0f70f30e90f90f5, 0xea0e401504704b0ca0d40c60c40a3, 0xdb20c3db1])
    (.leaf [0xff0e509f085, 0xdc0c80bc0a809c088, 0x380e60c60290f81000c9020, 0xf20f90f70e3, 0xe21000ec0a200d0210a5, 0x1e0eb0ec0c90e00d20140f3, 0xec0e20a21000bd0ac]))))
    (.fork (.fork (.fork (.leaf [0x5505304d, 0x4a04804402a028024, 0x32f330036014, 0x3202e01003000e, 0x260f30300c901004000e0c702a0d10cf0f50cb049, 0xca02d02f02b0250c40ce0ad, 0xee0140e50c90281000f3])
    (.leaf [0xd10c9031029, 0xfa0f20e60ba0b20a6, 0xd330cd005d34, 0xf0270e801002c03c00a0f6, 0x1001e0410d20f300d0ea0e5, 0x1e0100271000d3033, 0xee02a0cc0d00f60dc0d60d40de0a3]))
    (.fork (.leaf [0xf50ef0e9, 0x9008e08207006e062, 0x5b55b6006042, 0x37033, 0x260f70f30f50e5053, 0x1001e0300fc0f40d30f10de00f1010fe, 0xf90260e502e02803a0c90e003c0160c70d800a])
    (.leaf [0xdd0d507d075, 0x7e07005e05003e030, 0xf9d0f3016, 0x2602c0f20f60ee03300b, 0x100e20ec0270290d30310ea0f00150e600e0c20d60c40c9, 0x1e1000eb0140fa0e0, 0xe20290270c202b0d2])))
    (.fork (.fork (.leaf [0xb70b30a3, 0x1000fa0e604003a026, 0x43502300c, 0x290a90a3, 0x2602c0fc0d20e901401c, 0x1001e0f30310a3, 0x140410331000100f801a0c6])
    (.leaf [0xdd0cb05d04b, 0xf00e6030026010006, 0xe970f901e, 0xf800d0ee00f0ea0311000f00f60e201c03903f0d30c20ec, 0x1001e0e21000d20260490fa0560ee0540380f00580c7014, 0xf302c03c0eb, 0x1404b054057]))
    (.fork (.leaf [0x93083033023, 0xde0dc0c209e09c082, 0xc4b0cf00dc4c, 0xf60170e40d60c40a3, 0x1001e0d202803c0260fc0f60e50e20f20380e000d, 0x1001e0311000260fa0c201a05501c0d2, 0x270e20c9dab0100d20fa10000b0c3])
    (.leaf [0x3e03c02801e01c008, 0x1000ea0e00ca0c00aa, 0x4b048057, 0x2c0f90f703602000c00a0d20e701d0e00df1010dd0160d8, 0x1e0e40f70ea0270fc02902d02f0ce03e0ca0c40e80ec0a3, 0x1e0eb0e00fe00c0d2, 0xe2]))))

private def clauseTable36 : Words :=
  .fork (clauseTable34)
    (clauseTable35)

private def clauseTable37 : Words :=
  .fork (clauseTable33)
    (clauseTable36)

private def clauseTable38 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x1b00d00b, 0x60054046020014006, 0x1000fa0e00da0c00ba, 0x1000f80200e00d8, 0x2602c00c0300f90e6, 0x1001e0f30f70270fd03c0280c40da0ef0ed0df0e9, 0x1e0ee028, 0xa3])
    (.leaf [0x9b08b03b02b, 0xde0d20c809e092088, 0xc69c6a0c400c, 0x270540f70c602c03c01e0f30140d3051020040, 0x1001e0410d20310260e5, 0x1001e0311000fa0ee0d2, 0xee02a0f90c9033]))
    (.fork (.leaf [0xbb0ad0ab, 0x6e06a06204e04a042, 0x48b02500948c, 0x250c50c3, 0x1e02a0400e900e01a0100fb0e70eb054052, 0x1001e0f30fc0f50d10f70d201b02402c, 0xee0140f602a0e20c90f3])
    (.leaf [0xdb0d905b059, 0xf80ee03802e01800e, 0xeadeae0f2016, 0x2602c0f80e901e0140310f60f002000a0e50390f50cb0d3, 0x1001e0f30e50330ea0d20270e80f5, 0x1e1000270290e40320eb0fa, 0xe20c20cd0c5])))
    (.fork (.fork (.leaf [0x7f06d065, 0x5e05c04803e03c028, 0x34b34c036012, 0x48052046, 0x2602c0300fc0110240f70360140e0, 0x1e0e40310f60270d30fc0ec0e20d00290250c80c20c60150cc, 0xee0140e50260280eb])
    (.leaf [0xd50d3035033, 0xf60f40f00b60b40b0, 0xdb10c300bdb2, 0xf0270e80100c602c03c00b0f3, 0x1001e03003602402d01503c02a0fa00c0e40d10da01b0cf0d60280fc, 0xa0270f20300ee0f0032, 0xee0c70f00e20e50fa]))
    (.fork (.leaf [0x1010fd0f1, 0xae0aa0a406e06a064, 0x70106d008, 0xd730c3, 0x140f401e0fe03e, 0x1001e0f30f70f0, 0xee02a0f90260f60c90fe])
    (.leaf [0xf10eb07106b, 0x96094076074056054, 0xfc70eb005fc8, 0x260f90ee01e1000e20fa0100140fc0e40320fe0ea00a02f03f0ec01c0d3, 0x1001e0f30e50310f700d0c90c6, 0xd20d004b0470c60510b20ab, 0xe20100fd]))))
    (.fork (.fork (.fork (.leaf [0x3f03b039, 0x1000f40e6020014006, 0x30703100a, 0x1a0200c60e00da, 0x260c91000e20fc0290fa0e401a041, 0x1001e0f30310fc0f50eb02b00f0df0d80c70e80ef01d059052, 0xee0fe0f200f0d20de0ce0b2])
    (.leaf [0xb90b1039031, 0xdc0d60cc0bc0b60ac, 0xccdcce0d2016, 0x1000fa0c60ec0e60d50e0, 0x1001e0410d20f30f70fc02800d, 0xf30f60f10241010eb02e00a, 0xee0f80eb0f00e302e]))
    (.fork (.leaf [0xd50d30cd, 0x88086084048046044, 0x4d00353a, 0xa5a62, 0x2d01e0fc0fe03f0ec00c0dc01c, 0x1001e0f30fc0d202b, 0xf60f00f40c90ce0c3])
    (.leaf [0xd30c3073063, 0x70062050042030022, 0xeb003f6c, 0x260f20f90f60ee00d00b0ea033, 0x1001e0f30e50330d20e9031, 0x1e1000eb0e9014, 0xe20cc0c20ea0380fc02b0310400250ac0e9])))
    (.fork (.fork (.leaf [0x9f099087, 0x7207006e03203002e, 0x3a102300f3a2, 0xbecbeb0ac, 0x240f301e0310fc0d20100f70330410e901400f0c2, 0x1001e0e40f60270d30fc0f402d02f0d00c70ec0cc0a30e2, 0xee0140f00e20110eb0f3])
    (.leaf [0xbb0b505b055, 0x60046040026020006, 0xe6f0f7014, 0xf800d1000ee00f0ea0fa0e202102902f03903f0d30c80c2, 0xe9e610e4ec00e6e660ec00a, 0x1e0270f30ee0300e4032, 0xe40ea02a3f3028]))
    (.fork (.leaf [0x9d09101d011, 0xc00ac0a60a008c086, 0xb1003b16, 0x270f20330f00e60c60c80da0c40a3, 0x1001e0d20310240280260fc0f60e50f30e90f800d0f40d10e001c03f0fb0ea, 0x1001e0ea10002b0fa0330ef, 0xee02a0f90260e5])
    (.leaf [0xff0ed09f08d, 0xd60d40b60b4096094, 0x100e601a0f2, 0x2602c0f20ee0fa021, 0x1001e0f30e5031, 0x1e0eb0ec0c90e00f30ee, 0x262c8025]))))

private def clauseTable39 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3502f029, 0xe00d40c6020014006, 0x2a92aa006008, 0x140c60200e00d4, 0x2602c00c0f70fc0f90e70c2, 0x3d0e20fc0c202f0fa0ee0da, 0xee0140e50c900a0280eb0260f0])
    (.leaf [0xb10a5031025, 0xda0c60c40ba0a60a4, 0xca1ca20cc008, 0xef01f0ec0f8, 0x1001e0410d20310f30f70e500d, 0x2c03c0f30f90f50f6, 0xee02a0f90c90c7]))
    (.fork (.leaf [0xd70d30c3, 0x7e06a06805e04a048, 0x4e705100b4e8, 0x3f302a3f4, 0x311000ea0c902b0f80390d1, 0x1001e0f30fc0f50d1, 0xe40f10f702a0240eb])
    (.leaf [0xfd0eb05d04b, 0xf40ea0d40ca01400a, 0xedb0e5008, 0xf802004100a1000fc0e20ec03d0c80d30c20d8, 0x1001e0f30e50330d20260e903000f, 0x110260f30eb0ef0f503003202a00e0e7, 0xe20280c20ea0cc0260fc])))
    (.fork (.fork (.leaf [0x7d07506f, 0x7c06806403c028024, 0x37303901c, 0x50104e502, 0xfc0c20e20ca0dc0c40e40ea00b01d, 0x1001e0f30310fc0d10c6, 0xee0140e50f00eb])
    (.leaf [0xbd0a705d047, 0xfa0f20e60da0d20c6, 0xe31e320fe012, 0x3a01e01c03c01a0c90db05e05c, 0x1001e0d30f70270f30300240320140e50f40e9, 0x1e1000270e40fa00c0d302b0e60fc0c8, 0xee0e20cd]))
    (.fork (.leaf [0x8106f02100f, 0xb80b20ae07807206e, 0xa810a3005a82, 0xebd0e7, 0x270240300560f30320e5054, 0x1001e0ea03102610000f, 0xee0f90240f70e50fc0fa0330d60ce0d00d405201603c0de0ca01b0c40490504c900f])
    (.leaf [0xf30e3093083, 0xd20c60b20a6092086, 0xf0ee0ce00d0ec0e20c20cc0a2, 0xc03301e02e00a0d30db03b0c80dc0150de, 0x100e50e20ec0380290d302f0f60dc0d60c40c90d000c0a3, 0x1e0eb0ec0c90d20260150f302a, 0xa3ae1ae2]))))
    (.fork (.fork (.fork (.leaf [0x5b04d04b, 0x5a04e04203a02e022, 0x32932a02600e, 0xc60140e60f40d4, 0x2602c0300d20fc011014, 0x1001e0e40310f60270d30fc0f50ec0e20d10290250c3, 0xfe0c90100e20f00ea10002d02a0f20f90e00c20d2])
    (.leaf [0xe10c5041025, 0xfc0f60e40bc0b60a4, 0xd010c300e, 0xf0270e80110ea02d01f0fe0e20fc0310f401d0ec0e4, 0x1001e0410d20f600d0270ea0e50e20ec0fc0f5028, 0x1e0100271000d30ec, 0xee02f02d0100330c60fa0e20c9]))
    (.fork (.leaf [0x1010ff0e5, 0x9a09208e05a05204e, 0x587588058014, 0x31396, 0x310d80d00d60ce0390ae0b6, 0x1001e0f30fc0f7, 0xee02a0f90260f60e502e0fc0c7039])
    (.leaf [0xd90d1079071, 0x7006e05004e03002e, 0xf91f920e200a, 0x2602c0f20f60ee00d, 0x1d0d60c40dc0210170c1, 0x1110002d02e0e50eb0f30f60f00410e70390330490d203f05501d0d40520f90580e00f50da0d80de05004c0bd0a3, 0xe20290ea0c202b])))
    (.fork (.fork (.leaf [0xa109f097, 0xec0e80e602c028026, 0x41902700e, 0x3634b34c, 0x2602c0d20100f70f90f50e501a00e, 0x1e0400e40f60270d30fd1000ea0f402d02f0d00c60cc0d60dc00d0aa0f80c4, 0xee0140f00f60f30c9])
    (.leaf [0xd70c9057049, 0x58056038036018016, 0xe8d0f3015e8e, 0x2602c0e901e0140310100ff0e702801a01c0f5039, 0x1001e0e00c20f80e20fa014020100, 0x1e1000270ee0e4032, 0xe20f102702b0c900a]))
    (.fork (.leaf [0xbb0b501b015, 0xd00cc0c209008c082, 0xc45c460060c2, 0xee05402b0f902706103402402e0fa049, 0x1001e0d202402803c0260fc0e50f30e800d0e00da01a0f9, 0x1001e0ea, 0x150fe0170f400f0c70da0ce0c40ca0a30b10d4])
    (.leaf [0x40034026020014006, 0xf20e80d20c80b20a8, 0x270ee05402b0f90fa04903402405602e061, 0x2602c0f203602000c0d20e70160c21010e001d0dd0f50de, 0x1001e0f70ea0e20c20f50fc0ec0d20e9, 0x1e0f20fe029014, 0x3102a025]))))

private def clauseTable40 : Words :=
  .fork (clauseTable38)
    (clauseTable39)

private def clauseTable41 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x37033023, 0x6005804c02001800c, 0x1d51d60e4024, 0xf20f001e0100fe, 0xe20fc0fe0d20c20c8, 0x1001e0f30310f70ca, 0x1e0ee0f2, 0xc5])
    (.leaf [0x9d09503d035, 0xd60d40d0096094090, 0xc890c700e, 0xeb0e8fcc0f1, 0x1001e0410d20310fc0f30f70e500d01b, 0x1e0eb0fc0fa0d31000e401b02d02f0c20ee0e2e6500a, 0xee02702e0e40c90c20300fa0e20250100fe0cd0c60d2]))
    (.fork (.leaf [0xc10bd0b1, 0x7c06806405c048044, 0x4c904700b4ca, 0x83093033, 0x2602c0100f70e904103a014, 0x1001e0f30fc0f50d10c60d2, 0xee0140f60f9026])
    (.leaf [0xef0e704f047, 0x1000fa04003a02001a, 0xec30eb00fec4, 0xf80ee01402004100a0310360f01000f60d30c20e003f, 0x1001e0f30e50f60d202602a0e90fc0ee0540520fa0450310ea0f9, 0x1e100027029, 0xe20290ea0c202a0cc0fc0e9])))
    (.fork (.fork (.leaf [0x81071069, 0x5e05405003e034030, 0x36302900c, 0xe4fccfcb, 0x2602c0300fc011024041, 0x1e0e40310f60fc0f403a03e03c02b0ca0c40c80ec0c70ac0a30a60e90ab0d4, 0x383f302903302f])
    (.leaf [0xa70a3047043, 0xfa0e60e40da0c60c4, 0xded0cf00a, 0x2602c0f20f800c0100f40f7, 0x1001e0410d20f7, 0x1e1000270f20e40300ee0f10eb, 0xee0c70f0]))
    (.fork (.leaf [0x81065021005, 0xb80aa0a807806a068, 0x8e108d0098e2, 0x2101f, 0x360140f201f0540f70eb04b, 0x1001e0ea03102610000f03f, 0x150f90fc0f50cd0160cf0ec052055])
    (.leaf [0xf50f3075073, 0xd00c20b00a2090082, 0x7, 0x1e1000e20fa00a0410fc0290fe0d30c20db03f03b, 0xe202702f0ea0c20ee0c7, 0x1e1000ec01402a, 0xe20fd]))))
    (.fork (.fork (.fork (.leaf [0x6105f045, 0x1000f80ec02001800c, 0x31731804001a, 0xf80f60d60160d8, 0x2c0f30f70fc0f90280330fb, 0xe40f60fc0250c200f02d0df02f0ce0d602b0ca0ec1000210170e2, 0x2d0330410f30f90e70f70d60d80b60b80c00ac0a6093])
    (.leaf [0xbf0b903f039, 0xf00ee0e20b00ae0a2, 0xce3ce40ca00e, 0x270110f60ee02c00c, 0x1001e0300f30f70f40270e902403c0ed02c014, 0x1e0100310fa100, 0xee02a0eb]))
    (.fork (.leaf [0xdf0db0d9, 0x92090086052050046, 0x56304b00f564, 0x4c7051, 0x2601001e0410310f70fc0d20ea01b100, 0x1001e0f30fc0c60ea0f7, 0xee02a0f90260f60e50eb02e0c70f3])
    (.leaf [0xd10c9071069, 0x6a06804a04802a028, 0xf7d0f3014, 0x2602c0f20f60ee00d010, 0x1e0400f30e50320380c20f503c00f0d00df03e0f9, 0x110260f60ec0f001d0f800d0ce0c402b0a30ca0bd038, 0xca0c20ce02b0310d008208e])))
    (.fork (.fork (.leaf [0x9f08f08d, 0xfe0f00e203e030022, 0x3dd02900f3de, 0x2e306305, 0x3103304103f0b20b00be0a1, 0xe40f60270fd02902f0ca0c40c80c60a60c10a4, 0xee0140f00e2])
    (.leaf [0xd90c3059043, 0x6004c04002c02000c, 0xe810ed009e82, 0x2602c0f20f81000ee0ea0f10310f5021, 0x1001e0410f30e5024, 0x111000f30ee00c0e90eb, 0xe20ea02702b0e80fc00a00f0110160f40ec]))
    (.fork (.leaf [0xbb0a901b009, 0xc00b80aa0a009808a, 0xb930a3008, 0x2b03f0ea0fe03b0de0ca0bb, 0xc280d1c25cc00cfcbd0dd, 0x1001e0ea100028033026, 0xee02a0f90260c90fc0330d2])
    (.leaf [0xfb0f709b097, 0x1000e20e00c20c00a2, 0xa0290f80fa1000e20140200410c70c20c9, 0xf20fa00d0f41000ea02b03b0d20df015, 0x1001e0f30310f70c30fc0d20260f0, 0x1e0eb0ec0c90f30ee, 0x2a027306]))))

private def clauseTable42 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3503302d, 0xe00d80cc02001800c, 0x2e92ea02600a, 0x200fa0e610001a, 0x290310c90e20e9101, 0x1001e0f30310260d2028, 0xee0140fe0c900a0290ea0f0100])
    (.leaf [0xc10a9041029, 0xda0d20c60ba0b20a6, 0xcbf0cb008, 0x3802c04001f, 0x1001e0410d20f30f70fc0f902800d, 0x3001002e00e016, 0xf80e50f3]))
    (.fork (.leaf [0xd50cf0c9, 0x7a07206e05a05204e, 0x50704b00d508, 0x5b304d5b4, 0x1001e04505251f522050, 0x1001e0f30fc0c90c60d101b0da0f60c20ec, 0xee0f602e0fa03a00e])
    (.leaf [0xfd0f305d053, 0xf60f00d60d0016010, 0xf19f1a0e600a, 0xe90f70f1036030054049, 0xec0f60fc00d01700f02f0d60ce0c403d0a3, 0x1e1000eb0290fa0ec0ee0140fc, 0xd8dd900d20100d0])))
    (.fork (.fork (.leaf [0x95093083, 0x8007a06604003a026, 0x385386022010, 0xa3a82a81, 0x2600d02003a040, 0xf60e00d00c60ec0cc0e30d80e90d6, 0xe40f002401003c0eb])
    (.leaf [0xb50ad05504d, 0xfc0f60ec0dc0d60cc, 0xe61e620060ee, 0x2602c0f20f800c1000ee0f5, 0x1001e0410f70e5, 0x1e1000f20e50fa0330f000c0410290f70d3, 0xe20f10cc02f0c6]))
    (.fork (.leaf [0xa1085021005, 0xbe0bc0a209e09c082, 0xad003ada, 0x4b51c, 0x1001e0410d20310260fc0f30f90fa0ee05401a, 0x1001e0ea03110002b0ee00d, 0x260f70400eb])
    (.leaf [0xef0e908f089, 0xd60cc0b60ac09608c, 0x3c0f30e802c0280f90f5, 0xf20f70e20ee00c0290200410fc00a0fa0d203b101, 0x1001e0e50e21000ec0270d303102d02f0f60fc0c200d0d00f9, 0x110e00fc0e402d0290310c20d00ce0e80a20c601d0cc, 0xcd0cb02b]))))
    (.fork (.fork (.fork (.leaf [0x6105d051, 0x5c05a04403c03a024, 0x33f340006030, 0xd800a0ca0ce00e, 0x2602c0300d2041, 0x100e40f60d40d00ce0c40a301d0d6, 0xee0140fe0c90100e20f00ea0f202703302d0e0])
    (.leaf [0xd70cb03702b, 0xfe0f20e80be0b20a8, 0xd6f0d1005d70, 0xf0270e80100c602c03c0f30f801e01401a0f70f5, 0x1001e0d203000d0360d102e052, 0x1e010027100, 0xee02a]))
    (.fork (.leaf [0xfb0ed0eb, 0xbe0aa0a207e06a062, 0x5f704b00c, 0x27300, 0x2601001e0410310f70fc0d20f300c0e90ec0f50f90e5, 0x1001e0f30fc0ea, 0xee02a0f90260f60e502e])
    (.leaf [0xf10e5071065, 0x80078060058040038, 0xfaf0e500bfb0, 0xf90f60360240300f4, 0x1e0f30e21000ec02703a02d02f0ea0f80210c60d60c40a200d0fc0fa0e60e90560f5, 0x1e1000eb028, 0xe20290380c202a02e0d2])))
    (.fork (.fork (.leaf [0xc10bf0a5, 0xf80ee0ea03802e02a, 0x44144203c018, 0xc260c5c25, 0x260310d30ea1000e20ec041, 0x1001e0e40fc0f50ec0e202402a0f603d0ca0ea1010d200cc810c4, 0xee0140f602a0e2026])
    (.leaf [0xdf0cf05f04f, 0xf80e8038028018008, 0xea10e300bea2, 0xf801e0ee0ea0f60f00e401c02f0e20c80d30c20df03f, 0x1001e0ec0f70d20260fc0520e800b031039, 0x1e1000ea0fa0ec0c20fc0e20c8, 0xe20f10270c9]))
    (.fork (.leaf [0x9f08503f025, 0xd60ce0c409608e084, 0xc53c540e0014, 0x270540f701e0320140510200240e7052, 0x1001e0410d20310260f300d0d1, 0x1001e0310260fa00c0d200b0e5, 0xee02a0f90e50c90330fc0cd])
    (.leaf [0x4003802c02001800c, 0xf60ee0d60ce0b60ae, 0x60046026040020, 0xf90e20effac0ea00c00af180e9, 0x2702d02b0dc0c60d00cc0e00cb0d60170ac0a3, 0x1e0eb0fe0280e2026, 0x24]))))

private def clauseTable43 : Words :=
  .fork (clauseTable41)
    (clauseTable42)

private def clauseTable44 : Words :=
  .fork (clauseTable40)
    (clauseTable43)

private def clauseTable45 : Words :=
  .fork (clauseTable37)
    (clauseTable44)

private def clauseTable46 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x2101f005, 0x6004c04602000c006, 0xf80f60d80d60b80b6, 0x5600c05804c016, 0x2c00c0290ea1000e202000a0fa0d201f0ec0e0, 0x1001e0f30310f70fc, 0x1e0e5028014, 0xe7])
    (.leaf [0xa1089041029, 0xde0ca0c809e08a088, 0xc670d100bc68, 0xf701001e0f20f0, 0x1001e0410d20310260f3, 0x1001e0310270fa0d20c3, 0xfe0f00e20c803300a03f0cd0ea02d]))
    (.fork (.leaf [0xbb0b50a9, 0xf80f60ee03803602e, 0x46f02500a, 0xcad54d53, 0x2602c0fc0e901400a, 0x1001e0e40fc0f50ec0e202601502a0d20c70d10f603d0ea, 0xe20fc0fa0c70c20cd0cb])
    (.leaf [0xdd0d505d055, 0x1000ec04002c02000c, 0xeab0fb014, 0x2602c0f80e900d0ee00f0ea0311010100ff0e702800b0d301c, 0x1001e0e21000d20270fa03f0c7, 0x1e1000270290e40310e90530e2, 0xe20cb0290ea0e40270e9])))
    (.fork (.fork (.leaf [0x75073063, 0x5804c04803802c028, 0x34734802400e, 0x3802c00c028, 0x2602c0300fc0110240c9, 0x400e40f60270d30fc0f50ec0e202903a02d02f0250c80c30150cc0f10aa0ee, 0xfe0c80260410e20f003300a0390f9])
    (.leaf [0xd90d1039031, 0xf80f20ee0b80b20ae, 0xdaf0cb008, 0xf02701002c03c0ea0f30300f900c02a0f6, 0x1001e0d20300f30f600c0270e5, 0x111000f10fd, 0xee0c702e]))
    (.fork (.leaf [0x1010fd0ef, 0xb40a60a4074066064, 0x6a7071008, 0xe31d4, 0x201000f4040014, 0x100e40301000ea02700d0f70e20c70ca0cc0f000e01a0f90e60a20a603f, 0x2a0f90260f60f50400f10e101c0c501a0eb0f3])
    (.leaf [0xf10e9071069, 0x98088078068058048, 0xfbdfbe0f4018, 0x2602c0f20ee01e01001403301a, 0x100e21000ec0d302d02b0ea0210c200d0d00ce0c60fc, 0x1e1000c902a0e00f3014, 0xe20290c2]))))
    (.fork (.fork (.fork (.leaf [0x3b039035, 0x1000ec0e602000c006, 0x30330400602a, 0x54060014020046, 0xc91000e20290fa0ee00e01a041, 0x1e0400f30f60270fc0f50eb02b03c03a03e0c200f0ce0d60ca1000c40ef0540f9, 0x100f00f201a0fa0d2])
    (.leaf [0xb50af03502f, 0xe00d40ca0c00b40aa, 0xcc7cc80c6010, 0x380ea0f81000f40fe0e402a, 0x1001e0410d20f30f70fc0f9, 0x5401e0c903c02c0c302800a030024056020, 0xee0f80eb0f00c90c70cc0e203102e]))
    (.fork (.leaf [0xdd0d30cb, 0x9e09008205e050042, 0x52152204c008, 0xc6c28c27, 0x2601001e0410310f70fc0d20ea01b1000f90f50e70f3, 0xf30ed0a60ac0b00b2090086, 0xee0f60f00e20f40fc01700b00f0dc0d40d60ab])
    (.leaf [0x1010fd06105d, 0x1000fa0e00da02001a, 0xe9003f4e, 0x260f901e0e90100e70f10140380280df0c7054, 0x1001e0f30e50330d20f402b, 0x1110002602a0140e60d40540e0, 0xe20ea0e90f900a])))
    (.fork (.fork (.leaf [0x9d08f087, 0x7607006c03603002c, 0x39f02700c, 0x4a80464a7, 0x2602c0fc0f703c0fa056014053, 0xf60fc0e00f40ec0ac0e30d40ab0a60b00af0bf0a80bb, 0xee0140f0026])
    (.leaf [0xb70b3057053, 0x50046030026010006, 0xe69e6a0e600e, 0x260f20f800d1000ee0ea0f103102102901a, 0x2703000c02b, 0xaf13fab0e20e7, 0xe40ea02a0e9]))
    (.fork (.leaf [0x9b08d01b00d, 0xbc0ba0a409c09a084, 0xafd0a7008, 0xee0f80f602f02d0fc0e40f00ec0d6, 0x2602ae6a0f30ec0e900d0f401b, 0x1001e03010002b0fa0e20c20d2, 0xee02a0f90260e50c90fc0e0])
    (.leaf [0xef0ed08f08d, 0xde0d00be0b009e090, 0x380f3032040020101058, 0xf20e20fc0fe0f00ea0d20c20de, 0x1001e0e21000ec0270290d30310f60eb0fc0c20170a30c9, 0x1e0eb0ec0c90e00f3026, 0x3102e029]))))

private def clauseTable47 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3f02f027, 0xe00cc0c602000c006, 0x1dd1de0ec02c, 0xa0ea0f80ca0d8, 0xea1000e20d30f40ca0e0, 0xe40310f603d0fc0d60d40d00150170a3, 0xa0e20390f00f20e00310fe0d20f50c20de])
    (.leaf [0xb50a3035023, 0xe00da0c20c00ba0a2, 0xc9d0c7005c9e, 0x270eb01e0f30540200e800a0f00f902d0140e2100031040, 0x1001e0410d20310fc, 0xe40240f60f4, 0xf90380300f101004c02c]))
    (.fork (.leaf [0xd90c70c3, 0x72070066052050046, 0x4e34e400604a, 0x34202c341, 0x311000e20c90410c20fa0d1, 0x1001e0f30fc0f50d10d2024, 0xee0140f60e2])
    (.leaf [0xf10eb05104b, 0xf80e80d80c8018008, 0xed10f301c, 0xf801e0ee01402004100a0f01000e20fa0330c702b0d3, 0x1001e0f30e50f60d202602a0e90f40f803c03a0150fa, 0x111000e40e80290410c20cd0ca0ce0d00a40a80bd0aa0e6, 0xe20cb029038])))
    (.fork (.fork (.leaf [0x7f06f06d, 0x68066064028026024, 0x36d033016, 0xeaf90f8f, 0xfc0c20ea0e20dc0ca0c40c80290e8, 0x1e0400f30e40310f60270d30fc0f40d10ec0c70e30ab, 0xe50380320e3])
    (.leaf [0xab0a704b047, 0xf00ec0e60d00cc0c6, 0xe2be2c0ee00c, 0x2602c0f20f800c0100ea101, 0x410d30f70380f3031, 0x1e1000270f20e40ee0fa0140d3, 0xee0e20f00cd0c9]))
    (.fork (.leaf [0x7b06d01b00d, 0xbc0b60ac07c07606c, 0xa690a700a, 0xcfb0c5, 0x300140100f00f4, 0x100ea03102d0e20fa0ee0c20cc0dc0e40fc02f00b00d01403d0d60d00c6, 0xee02a0f90260e50c90fc02e0f50330160cd0da01b])
    (.leaf [0xff0f907f079, 0xdc0c40bc0a409c084, 0x37c42f02943202c, 0x2602c0f20ee0330fa01e021, 0xe50e20ec03c0f60ea0c20c80a30a60c70ca0bd0ab0ac0b00f9, 0x1e0eb0ec0260f300e02a028, 0xea0e9f]))))
    (.fork (.fork (.fork (.leaf [0x5b055049, 0x5004c04203002c022, 0x32702b00d328, 0x5800c03804c02c, 0x2602c0300d20110140f9029, 0xe40f60270e20ca0290c802f0c40c60d60ee0fa0a4, 0xee0140e50c90280260f30f90e70d20f700f0d60ce0d00d80ca0de02e])
    (.leaf [0xd10c5031025, 0xf40ea0e40b40aa0a4, 0xcfdcfe0ce00a, 0x270e800a0ea02d00c02b0c8, 0x1001e0410d20f30f7, 0x1e0100381000d30ec0ee0c20330e2, 0xee02a0f00c7]))
    (.fork (.leaf [0xf90f10e5, 0xa009808a06005804a, 0x58104300e, 0x112a6, 0x2d0c9cdc02f0cf, 0x400e40300fc0f40d30380f602c0f90530cd, 0xee02a0f90260f60e502e0fc0c703901700a])
    (.leaf [0xdf0cd07f06d, 0x7606c05604c03602c, 0xf8f0eb008, 0x2602c0f20f60ee00d02a, 0x1001e0e50e21000ec0270c202b03a00f02d0ce03e0d60ca0f80170ef0c40fc, 0xf60fc0fe0da0fa0d60dc0de0bc, 0xe20290ea0c20270ec0d2])))
    (.fork (.fork (.leaf [0xa109d093, 0xfa0ee0e403a02e024, 0x413414022008, 0x2439c39b, 0x2602c0fc0d20f70330e903c, 0x1001e0e40310f60270d30fd1000ea0f40d00c60ca, 0xee0140f00eb011])
    (.leaf [0xdf0c705f047, 0x5e05203e03201e012, 0xe890ef011e8a, 0x2602c0f20f80ee0ea03110002901a0e2, 0x100410d30f60f80330ec0e2100, 0x1e1000270ee0e40320e900d, 0xe40ea02702b0ca0ce0c40c20da0d60e80d000f0fc0fa0f4011f970a3]))
    (.fork (.leaf [0xbf0af01f00f, 0xbe0b40b009e094090, 0xc2bc2c0ca00a, 0x1e06105f0490fe0e80e1, 0x1001e0410d20310260fc0f30e9, 0x1001e0ea100, 0xfe0e20fc0cd0c70c20cf])
    (.leaf [0x4002c02602000c006, 0xfa0e60da0c60ba0a6, 0x3c01e02c02804b048, 0x2c03600c0160cd0140d5056, 0x1001e0f30310f70c30fc, 0x1e0ec0c80f20e60fe0280e2014, 0x26025]))))

private def clauseTable48 : Words :=
  .fork (clauseTable46)
    (clauseTable47)

private def clauseTable49 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x39027023, 0x6005804a02001800a, 0xe30231d4, 0x1a05a03205203a, 0xea0300f90fe0c40d40ca03e0f4, 0xea0e20c202b02d0ca0cc0ec0a2, 0x1e0ee0140f3, 0xce0d20d0])
    (.leaf [0x97093037033, 0xd80d20ce09809208e, 0xc85c860cc00a, 0x2705402003001a05303e050, 0x1001e0410d20310fc0f300c0f701a0e9, 0x1001e0d30381000e5, 0xee0270e40c902901c0fc0fa0e20f60fe0cc0c7]))
    (.fork (.leaf [0xc10bd0af, 0x68066064048046044, 0x4c7051008, 0xbe90a9bea, 0x1e01000e01a061052, 0x1001e0f30fc0f50f60da01b0e00ea0c2024, 0xee0f60ea00b0170d60ce0ca0ae])
    (.leaf [0xf90e5059045, 0xf80f6038036018016, 0xebfec00e400a, 0x310f00c203f0390fe0e20d9, 0x1001e0f30e50d202602a0e90fc0ee0540520fa0450ea0f9039031, 0x1e0ec0f60fc0fe0e801a0610530c8, 0xe20c20300da0e00e9])))
    (.fork (.fork (.leaf [0x7f079067, 0x5a05204e03a03202e, 0x35f36002a008, 0xe820ece81, 0x2602c0300fc0110240f70da, 0x1001e0f30310fc0d10ec0c60cc, 0xee0140e50f00330d2011])
    (.leaf [0xdf0d903f039, 0x1000fa0e20e00da0c2, 0xde70cb005de8, 0x2602c0f20f800c0100f402a, 0x1e0d20300f20270f70f100c0f50f90c3, 0x110270e90e40300f40ea00c, 0x2b0310c20ce0ca0290c80a20110de0dc0cc0b1]))
    (.fork (.leaf [0x77063017003, 0xb40b00a6074070066, 0x797071008, 0xc290c9, 0x20026040014, 0x1001e0f3, 0xee02a0f90260e50c90fc02e0f50330e003c016])
    (.leaf [0xf90f1079071, 0xbe0bc09e09c07e07c, 0xfd5fd60fc012, 0x2602c0f20ee00d033028014, 0x100f303803c0210d60560d00ce0fd016, 0x1e100028, 0xe20c90f90e70eb01001402e0d1038]))))
    (.fork (.fork (.fork (.leaf [0x59051045, 0x1000f80ea02001800a, 0x31103f014, 0x5201e01005e050, 0x2c01e0300c902803602402000a03c0c3056054, 0x310c200f0d002d02f0ce02b0ca0ea1000210cc0e00a2, 0xee0fe00b0e20ea0ec0fc0fa01d00f0a2])
    (.leaf [0xbf0b703f037, 0x1000ea0e20c00aa0a2, 0xcdfce00c400a, 0x27020032040016058, 0x1001e0d20300f31000ea0e20fd0f9, 0xfc0fa0d31000e40c20e20c40da, 0xee02a0eb0f0]))
    (.fork (.leaf [0xdb0d90d5, 0x8c08808604c048046, 0x55d047008, 0xa670b1, 0x2601e03102a0f70ea1000f80f40ec0e90d10e00d4014, 0xe40fc0f40d30ea0c21000e20ec, 0xf90fb0d80d20da0ba0b80b2092])
    (.leaf [0xd90c7079067, 0x6c06604c04602c026, 0xf77f780e400e, 0xf60ee01e00a0100140310ea0290fe0fc0e203f0fa0e41000ec01c0d3, 0x1001e0e21000ec0270290d20f502b02c, 0x2d00d0ca0ce0c402b0ae0ad, 0xe20c20c40ce02702b0fc0ec0d00a30bd08e0d40c6])))
    (.fork (.fork (.leaf [0x9709308b, 0xfc0ec0e203c02c022, 0x3d7031008, 0xc4cbecbd, 0x3600d0311000410fa05600f0e00da04e05803b, 0x1e0400e40f60270d30fd1000ea0f402d02f0ca0c40c80c60ec, 0xee0140f00e20eb])
    (.leaf [0xc90c3049043, 0x5004c03002c01000c, 0xeb003e7c, 0x2602c0f20f81000ee0ea0f10310f5021040, 0x410d30f60e21000ec0290ea0e80f401c0fc, 0x1e1000270310e40290fc0ec0e20f70cc0e90ac0d3, 0xe20ea02702b0ca0ce0b00ac0c60c90fc0d40ec0a2]))
    (.fork (.leaf [0xbf0a501f005, 0xbe0bc0a809e09c088, 0xb570b1008, 0x270ee05501e02b0100c602c01a0300140f70f8, 0x1001e0410d20310260fc0f30e900d0d103f, 0x1001e0ea1000280330260c3, 0xee02a0f90260c90330e10e70cd])
    (.leaf [0x1010f30a1093, 0xf00e20d00c20b00a2, 0x550140f20e60530f40c6, 0x260f20fa00d0f40e6, 0x1001e1000e20c302d0d20260fa02f05400d, 0xf60ec0d60ce02d02f0ee0cc0b6, 0xca0c30c70cf]))))

private def clauseTable50 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3d03302b, 0xe00d80ca02001800a, 0x2e70310092e8, 0x1a05a020060046, 0x2602c00c0fc0300d20e70f9, 0x1001e0e40310f603d0e20ec0fc0eb0c20d21000290ee, 0xee0140e50c900a0eb0f0100])
    (.leaf [0xb10a9031029, 0xd00cc0c60b00ac0a6, 0xcaf0db016, 0xea0f603c0f40e402903f01e01c1000fa01a0d30fc, 0x1001e0410d20f30f70fc02800d026, 0xf30240f4101, 0xee02a0f90f0]))
    (.fork (.leaf [0xdf0cf0c7, 0x8007806c06005804c, 0x50504d00a, 0xa4addade, 0x2602c010041, 0x1003002b026, 0x140f90270400320f50480e7016])
    (.leaf [0xfd0f105d051, 0xf80ee0d80ce01800e, 0xf170f1008, 0xe90ef01a020e9e0e20f1, 0x1001e0f30e50330d20260e9, 0x1e1000290fa0ec0ee0140fc0f80f2, 0xe20280cc0c90d40d20ea])))
    (.fork (.fork (.leaf [0x8107f077, 0x72070066032030026, 0x38302b00e, 0xc7c9dc9e, 0x240f300d0310fc0d20110f703c0410fa0e90c2, 0x1e0e40f60fc0e00f403e0c60ec0cc0a3014, 0x1400a0f702a0eb054])
    (.leaf [0xbb0ab05b04b, 0x1000f40ea0e00d40ca, 0xe49e4a0e400c, 0x2602c00c0c70d903804c, 0x1e0410d30f70380f20f10280ec, 0x1e1000270f20ee0fa0300140d3029, 0xeb8]))
    (.fork (.leaf [0x97083017003, 0xba0ae0a209a08e082, 0xac1ac20ac008, 0xcfcd8, 0x1001e0410d20310260fc0f70f3, 0x1001e0310271000e402b0330ee0fa, 0xee0240f70fe0f00fc0e00d203c0da0c20fa])
    (.leaf [0xf70e7097087, 0xd80ca0b80aa09808a, 0xf0270ee05505e0100e60c603001e01401a02902e0f30f8, 0xe20ee00c0200fc0fa0d30c20e00fe0ea0da, 0x2702902f0ca0c60d60c40c80ce01700b0a4, 0xf60eb0ec0c90e00270150fc0e402d0250290d002f0e20e80d90ee, 0xecfab]))))
    (.fork (.fork (.fork (.leaf [0x6105d04f, 0x5604e04403602e024, 0x33533603201a, 0x100e60260f0030, 0x2602c0300c90100400c702a0d10cf0280cb0f5, 0x100310270fc0e00ec0e20ca0d40d002d02f0250c20ce0c60c4, 0xfe0e20f00e00fc0cc])
    (.leaf [0xe10c9041029, 0xfe0ea0e80be0aa0a8, 0xd510c3005d52, 0xf0270e80100c602c03c0eb, 0x410f30f60360e4033, 0x1e0100271000ed0c20e2, 0x2f0260fa10001c0c90db01a0e70fd03a]))
    (.fork (.leaf [0xfb0f50e9, 0x9c09608407c076064, 0x5f15f200604e, 0x43102d, 0x2601001e0410310f70fc0d20ea0f300d0e9, 0x400f30e40300fc0f40d30270c70f603f00f0ea1010ee0fa00b0e60f905300d0170d4cf701d, 0xf902d0fe03303f0d20de0d80da0410fb0a20f20b80c00ba0b2])
    (.leaf [0xdf0d907f079, 0x7e07405e05403e034, 0xfad0e7008, 0x2602c0f90f60ef00d0e903302000a015, 0xe21000ec0270290d30310ea0f00fe00c0c3, 0x1e1000eb0140e0, 0xca02901d03802a02e0dd0c900a])))
    (.fork (.fork (.leaf [0xb90b10a5, 0xfc0ec0e803c02c028, 0x43b43c036012, 0xfae6ee6d, 0x2602c0fc0d20e9, 0x1001e0f30fc0f50260c60d10f7, 0x2d0330c80d8])
    (.leaf [0xdb0cd05b04d, 0x1000e6040026020006, 0xe9f0eb008, 0x2602c0f20f80ee0ea031100, 0x1001e0f30e50240f70d202602a0e9031, 0x1e1000290e40410f60ec0fc0f00e20fa014, 0xf10ea0cd03802a02e307030c860d20da0c90c40ce0e00c6]))
    (.fork (.leaf [0x8d08502d025, 0xca0c80c408a088084, 0xc4dc4e0c800e, 0x3805402a02c058040053060, 0x1001e0c903102402803c0260fd0f30d10d60f80f603f014, 0x1001e0311000260fa0ee0d20c302e, 0xee02a0f90e50c90330fc0cd0e002d])
    (.leaf [0x4003802a02001800a, 0xfc0ec0dc0cc0bc0ac, 0x32038058052, 0x2000c00a0d2c7f0c20e00df01a, 0x1001e0e40310f70ea0c20fc02902d03c0250d303e0dc0db0f40c60c40c9, 0x1e0eb0e4028, 0x380e9]))))

private def clauseTable51 : Words :=
  .fork (clauseTable49)
    (clauseTable50)

private def clauseTable52 : Words :=
  .fork (clauseTable48)
    (clauseTable51)

private def clauseTable53 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x1500f00d, 0x5804c04801800c008, 0x14114200600e, 0x1e0d00100d20de, 0x2c0f300c0290240f702004100a0fc0fe0fa01f0f40d2, 0x1001e0f30f70c20270fd03c03a02839d0dc0ca0d60c40cc02e, 0x1e0ee0c90140f0, 0x2c])
    (.leaf [0x9b08d03b02d, 0xe00d40ca0a009408a, 0xc9003c7e, 0xf0270ee0f90c603c01e1000ea0e201a0d302b03f0210fc0290fa, 0x1001e0410d20310fc0f30f900d02c, 0x1001e0fd, 0x150270c40c60d40a3]))
    (.fork (.leaf [0xbd0b30ab, 0x7c06c06205c04c042, 0x48f02700c, 0x5051f520, 0xfc0e203d0c20dc0ce0ee02f0a2, 0x1e0e40fc0f50ec0e20d11000ea0d30fa0c2, 0xee0140f602a0e2])
    (.leaf [0xe10dd06105d, 0xf60f0036030016010, 0xef003eb8, 0x2602c0e901e0ee0140300f60f0028, 0xe20ec0ea0d30c20d60c402b0ca0f00150170310d0, 0x1e1000270290e40320eb, 0xe20290c20e40260cc03202e01b0e10c6])))
    (.fork (.fork (.leaf [0x7f079065, 0x6005804a04003802a, 0x34f35003a016, 0x320e60260f2, 0x2602c0300fc00a0240c80ea1000e20f90dc04103602e01a0fe0fa05600e0ec, 0x1001e0f30310fc0f5, 0xc80330c3])
    (.leaf [0xd90d5039035, 0x1000ea0e20e00ca0c2, 0xdb70c7010, 0x2d02b02f0ee0e40250ea0cd, 0x1001e0d20f20150f800d, 0x1e1000270f20e40fa0d30ee0f00330140e20e60fc, 0xee0c70f00e20cd0fa]))
    (.fork (.leaf [0xfb0f90f5, 0xb60b40a4076074064, 0x73d067008, 0x495ee, 0x10030014054050, 0x1001e0f30f7, 0x2a0f90260f70e50f50e00cd03c016dad0280ea00a])
    (.leaf [0xfd0eb07d06b, 0xb00a6090086070066, 0xfcd0ef00a, 0xf20f90f70ee01e03602803b03f04702e0d20e7, 0x1001e03e0f70d600d0d00ce0540f4016, 0x1e1000c90d20280ec, 0xe20270d20f90e80da0e00eb01a00f01403c]))))
    (.fork (.fork (.fork (.leaf [0x59047043, 0xf80ec0e801800c008, 0x30902500d30a, 0xe800c0ec0c80cc, 0xd200e0c70df, 0x1001e0f30310d20fc0f5, 0xee0140e50c90280eb0260f9])
    (.leaf [0xb50b3035033, 0xd80d20ce0b80b20ae, 0xcf003cd8, 0xe20ec0d50fc0d3, 0x1001e0410d20f30f70fc028, 0x410e40f30f6033, 0xf80eb0f00c90e20ee0c602e]))
    (.fork (.leaf [0xe10dd0cf, 0x9c08808405c048044, 0x53f04b009540, 0xdaf0cb, 0x2601001e0410310f70fc0d20ea01b0f80f50f300d, 0x1001e0f30fc0d200d0f90ca, 0xee02a0f90260f60e50eb02e0390fc])
    (.leaf [0xcd0c506d065, 0x66064046044026024, 0xf71f720ec008, 0x2602c0f20f60ee00d00b, 0x1001e0f30e50330d2, 0x1e1000280f00e60d200e0310f9, 0xe20ea0fd0f90e5])))
    (.fork (.fork (.leaf [0xa1091089, 0x7807606e03803602e, 0x3a33a402c010, 0xe7f6ef6d, 0x2602c0fc0d20f70410d60d40420d003a0cb, 0x1e0e40270d30fc0e00f402f03e0c70ed0ea0a40a80ab0e2, 0xee0140f00e20110eb0f6])
    (.leaf [0xc10b7061057, 0x58048038028018008, 0xe710f5017e72, 0x2602c0e901e0140f101001c0280e703c0fd05b054, 0x100410d30e21000ec026, 0x1e1000270ee0300e40fa054, 0xe20f10cc0ea02d02b]))
    (.fork (.leaf [0x9f09b01f01b, 0xc00b40a60a0094086, 0xb1bb1c0a4008, 0x100c601a0d2, 0x2403c02601a01c02e03a04405a, 0x1001e0ea10002b0fa0ee, 0xee02a0f90260c90fc0330f00e0])
    (.leaf [0x1010ef0a108f, 0xdc0d60bc0b609c096, 0x1e0f20e8, 0xf70e20ee00c0290fe0fc0ea0fa02003b0e400a02b0d30de, 0xe21000ec0a20f00bd0ac, 0x1e0ec0c90e00d30f20e6026, 0x302027]))))

private def clauseTable54 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3b035029, 0xd80cc0c801800c008, 0x2c72c8006026, 0x5804e05200e, 0x2c0f300c0240f701e03a0fe0fc03c01c, 0x4002601d00f, 0xee0140e50c900a0280f3])
    (.leaf [0xc10a5041025, 0xd40ca0c40b40aa0a4, 0xca50c300c, 0xef0ea0f8011, 0x1001e0410d20310f30f7, 0x1601c03c05605c, 0xee0eb0f100b0e6]))
    (.fork (.leaf [0xd90d10c5, 0x7e07c06805e05c048, 0x4eb04d00f4ec, 0x41003140f, 0x2602c0100f7, 0x1001e0f30fc0f50c60f7, 0xee0140fc0fa02702e0ea03202905301a0fe0c7])
    (.leaf [0xfb0ed05b04d, 0xf00ec0d00cc01000c, 0xedd0ef00bede, 0x2602c0f20f80ee0f6, 0x1001e0f30e50f60d202602a0e90f40380fa014, 0x1e1000e40eb029032, 0xe202a0c20ea0cd0d202d0e9])))
    (.fork (.fork (.leaf [0x7d079071, 0x7a06e06403a02e024, 0x37d027008, 0x27087083, 0xd0d30fc0100150c20f60ec0e20f10dc1000e70ea, 0xf30e40310f60270d30fc0f40d00c60ec0c40a20ce0e30da0ab, 0xee0140f00260e20110280c9])
    (.leaf [0xb50a9055049, 0xfe0ea0e80de0ca0c8, 0xe350f9016, 0x2c0f80360310f60fc0ec, 0x1001e0410f70f30140e5, 0xa0270e439703a0ee0fa024, 0xee0e2]))
    (.fork (.leaf [0x7d07501d015, 0xb60b40b0076074070, 0xa870b100a, 0xe9e5e, 0xe80f70100c600a0ea00d0f302903002a00f, 0xea0e40e20fa0c20290c805b04b0ca0c40da, 0xee02a0f90260e50c90fc02e0f50330cd03c])
    (.leaf [0xed0e508d085, 0xca0c80aa0a808a088, 0x550e80140f40490e60c6, 0x1e0d20c8, 0x1e0e50e21000ec0270d303102d02f0f60fc0c60d60c40c80a200d0f9, 0x1e0eb0c90e00270140e402b0c20d00ce0e20ee, 0xec0fc00f015]))))
    (.fork (.fork (.fork (.leaf [0x5d05304b, 0x5e05c04203e03c022, 0x32d03b012, 0xf20e80d20c8, 0x2602c0300d20fc011029, 0xe40310f60fc0f50ec0ca0290c802d03c02b0c40ce00b10101a0a3, 0xee0fe0c90e20ea10004103102a0f80d90c20d1])
    (.leaf [0xd90c7039027, 0xf00ec0e60b00ac0a6, 0xd150c5005d16, 0xf0270e80110ea02d01f0fe0e20fc0310f401d0e4, 0x3602402a053044054, 0xed0f50a60ac0b40b0090086, 0xee02a0ce0d20de0c20be0fe]))
    (.fork (.leaf [0xff0ef0e7, 0x9e09409005e054050, 0x58f05501d590, 0x2c9029, 0x2601001e0410310f70fc0d20ea0f300d0f9, 0xe40f40c20f60e00290de00f0ea0e800d0ca00b0170a20cc0590550d40d60d80da03b0ce, 0xee02a0f90260f60e502e0fc0c7])
    (.leaf [0xd50d3075073, 0x7a06e05a04e03a02e, 0xf950f100ff96, 0x2602c0f90f60ee00c0330100e90f101a01c0ea0d3, 0xe20ec03102d02b0f00a20ab, 0x111000e20ec0140390c90d40f80e0, 0xe20290ea0270ec])))
    (.fork (.fork (.leaf [0xb90a70a3, 0xf20f00e6032030026, 0x43102d008, 0xcfdabdac, 0x1e0100f90e90140fb, 0xea0ce0ca0170da0ee0fa00e, 0xe30f7])
    (.leaf [0xd10cb05104b, 0x6005a04003a02001a, 0xe91e920fc018, 0x2602c0f20f80ee0ea03110001a, 0x1001e0f30e50f70d20260f50e903103c0e700c03f01bc820f9, 0x1e1000270ee029f720f600d0eb, 0x2b0310ca0ce0c40b00c20d60d00170a208e]))
    (.fork (.leaf [0xc10b7021017, 0xda0ce0c209a08e082, 0xc490c700a, 0xf60fc0e40d30d60e1, 0x1002802a0f60e50e20f30ec0e80e701d00c00a, 0x1001e0310260fa0ee02e0d200a, 0xee0fe0f00e2c7f0fc0ea0cd00a0c20d20f2])
    (.leaf [0x3802c02801800c008, 0xee0ea0ce0ca0ae0aa, 0x140100c60e20fc0ec0c20d0, 0xc00a0c2cbe0c60d00cd0cf, 0x1001e0f70ea0e20c202702d03c02b00f0d00ce03e0d60ca0c40560f40d50dd0ec0e600d, 0x1e0f20e60380c60ff03e0400f9053014, 0xc40ca02f02b0ce0250ad]))))

private def clauseTable55 : Words :=
  .fork (clauseTable53)
    (clauseTable54)

private def clauseTable56 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x39031025, 0x5a05204e01a01200e, 0x1d90e9028, 0x2c02602800c, 0x260f300c0240ea1000e203100b04003a0fc0c20df0d80d60fa0e0, 0x1001e0e40f70ea0e20270fd0f402902d02f0d30dc0cb0d00c90e00a3, 0xd, 0xd0])
    (.leaf [0x9d09903d039, 0xe00ca0c20c00aa0a2, 0xc8dc8e0da012, 0xec02000a0f002d02902b05f0310590fe0e20e00c9, 0x1001e02803c0fc0e902d0ec10001a0f40e600d00f, 0x2c0f60fc0ec03c, 0xee0c20e20ea0fe0dd0c7]))
    (.fork (.leaf [0xbb0b90b5, 0x7a06e06405a04e044, 0x4cd04900e, 0x3f13f2, 0x2602c0100f70e901401c, 0x100400e40300fc0f50ec0e20270d10c60d30290ca0ea02c00f0f10f90530540c3, 0xee0140f60e20f90c90eb])
    (.leaf [0xff0e705f047, 0xf00e60d00c6010006, 0xec7ec8100012, 0x2602c0f80e901e0ee01402000a0310f01000e20fa0f50c70d3, 0x1001e0f30e50d202602a0ee0540fa04504900f0e600b0380f9, 0x1e1000e40e90290f20ee0e6, 0x362361])))
    (.fork (.fork (.leaf [0x7306d06b, 0x7c06c06203c02c022, 0x36503100f366, 0x83097017, 0x26025, 0x400e40310f60270fc03a03c02b0ec0ac0e30eb00b0c10e90ab, 0xee0e502731f0f003200a0eb02e])
    (.leaf [0xb70a3057043, 0xf40ea0e40d40ca0c4, 0xe270f1008, 0xf20f801001e0fa01a0d2, 0x10041026032, 0x1e1000270f20e40300ee0140eb, 0x2b02f0c20ce0e20fc01d0cd0ac00b0e00e80ec0a2]))
    (.fork (.leaf [0x81069021009, 0xb80b20a8078072068, 0x9cf9d0006090, 0x35033, 0x360f40f6014016, 0xf20ea0ee0d20ce0ca05304b0ae, 0xee02a0f90260e50c90fc0f50330cd03d016])
    (.leaf [0xf90f5079075, 0xe00c20c00a20a0082, 0x413, 0xf20ee0200140410290f00d20df0db, 0x1e0e202d02f03e02b0ea0c60d40a200d0b50f40ad, 0x1e100, 0xe20ec03f01401a038]))))
    (.fork (.fork (.fork (.leaf [0x5f04f047, 0xfa0f20ee01a01200e, 0x32132200602e, 0x36056038058016, 0x2602c0300d20f70fc0f9, 0x1001e0f30310d20fc, 0x2d0330f30f90e70d20f70cd0d60d40f50d801701d0ce00f0a303e05404704504204902f0ae])
    (.leaf [0xc50c3025023, 0x1000fa0e20c00ba0a2, 0xd1003cf6, 0xe801102d0290f003102b0fc0e20ec01d0c20ca0ce0d00a2, 0x411000e20c20e003f0fe0de0a2, 0x1e0100270ec0e603f0f905301c04c00b, 0xee0f80f00390fe0f20310330cd]))
    (.fork (.leaf [0xf90e70e3, 0x9808a08805804a048, 0x57957a006048, 0x273f0, 0x1001e0410311000d20fa0e20c70d9, 0x3002502e02c00b01b, 0xee02a0f90260f60e50eb02e0c7])
    (.leaf [0xcd0cb06d06b, 0x7c06805c04803c028, 0xf7f0fb017f80, 0xee00a0ea00e0fe0f404102a, 0x1001e0e50ec03c03a03e0f7fa90f800b01c0fc, 0x1102d0eb0f30e70390330d204e0420d40520f90f50d80de05004c0310a30a60be04604a0b4, 0xe20290ea0c202702b0fc0d00d2])))
    (.fork (.fork (.leaf [0x9d09508f, 0xe80e60e4028026024, 0x270033f0, 0xedf13f14, 0x2602c0fc0d20f7033041, 0x1001e0f30310d10c6, 0x2b0310290110e00ca0e91010aa0b10840c008a])
    (.leaf [0xd90c5059045, 0x5804e03802e01800e, 0xe83e840e800a, 0x2c0e901e0140f101001c0280e703c0260fd05b, 0x1e0d30e402702903f0ef00f0e20ec0fc0e80ca0e00ea, 0x1e1000270ee0e40290fa00c0e9, 0xe20f102702b0c6]))
    (.fork (.leaf [0xb70ab01700b, 0xc00b80ac0a009808c, 0xbed0a7008, 0xf0ee02b03f0ea1000e20fa0fe03b0210a2, 0xc84c83, 0x1001e0ea100033026, 0x1502a0260f70e40330c80fc0eb])
    (.leaf [0xfd0f909d099, 0xee0e40ce0c40ae0a4, 0xf21000200330410e60c6, 0x260f20f90f70ef02400c03000a01e, 0x1001e0f30310f70c30fc0d2026, 0x1e0d30f30fc0ee028, 0xa40af0ad0a90a3]))))

private def clauseTable57 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x4103d02f, 0xda0d20ce01a01200e, 0x2ed02900e, 0xc0e60f00100ec, 0xf30360240f60ed, 0x1e0400f30380fc0f500f03e03c0320520600f9, 0xee0140e50c90280eb1000260f60f3])
    (.leaf [0xb70ab03702b, 0xde0ca0c80be0aa0a8, 0xcc10c300bcc2, 0x2700a0fc0fa0e4024031, 0x1001e0410d20f30f70fc0f9028, 0x380ee02e0f80f6, 0xcd0280d3]))
    (.fork (.leaf [0xdb0d50c9, 0x7e07407005e054050, 0x50b50c044010, 0xc480d0c47, 0x2601001e0280f70c90ea01b0f50fe0f300c0d10cf0140e8, 0x1001e0f30f40d20c70f7, 0xee0f90260f60e50eb02e0fa0c7039])
    (.leaf [0xfd0f505d055, 0xfe0f20de0d201e012, 0xe7003f30, 0x260f20f800d0ef0f700b, 0x1001e0f30e50330d20260f9, 0x1e1000f20fa0fe0f00c70ee0d2, 0xe20cb0ea])))
    (.fork (.fork (.leaf [0x9f08d085, 0x7c06c06803c02c028, 0x39702b005398, 0x1b700b, 0xf301e0c900e0cf0f90450e5, 0x100f30e40f60380d30fc0f402d02f02b0d00c60ec0c50aa0e30a20c80ad, 0xf50e70fd0cc0e00ff0ed0ac0be0c00bc0b40a60a0])
    (.leaf [0xbd0af05d04f, 0xf80f20ee0d80d20ce, 0xe650ed00a, 0x2602c0f20f800c, 0x1001e0410f700d0ec0ea, 0x11027031033029, 0xe20f10cc02f0ea02d02b0c9]))
    (.fork (.leaf [0xa1089021009, 0xaa0a80a408a088084, 0xadf0ab009ae0, 0x34102d, 0x1001e0410d20310260fc0f30e90f900a, 0x270e40290e60f40c3, 0xee02a0f90240e5db20fc02e0160cd0d20cf0ea03a0f20e801b0fb0c3])
    (.leaf [0xfb0e909b089, 0xd00ce0b00ae09008e, 0x3605503c0f302c0f7053, 0xf20e20ee0290330410fc0fa0d21000da0c2, 0x2d02f02b0ca0c40ce0a40ad, 0xe002702b0c20ce0d70a20aa0c7, 0x141000e6]))))
    (.fork (.fork (.fork (.leaf [0x5b059055, 0x6004c04604002c026, 0x34302900a, 0x1000200e60c60e0, 0x2602c0300fc0110240c90f7041, 0x100d40d00ce0cc0d6016, 0xee0140e50c90f3])
    (.leaf [0xd30cd03302d, 0x1000f40ea0c00b40aa, 0xd8d0c7005d8e, 0xc60f801401a1000200e0, 0x1001e03000c0260ec0f50fc052050, 0x1e0101000d3, 0x2b410027]))
    (.fork (.leaf [0xfd0f30eb, 0xc00ac0a208006c062, 0x62f04b008, 0xc9d6e, 0x24056036044054, 0x1001e0f30d2, 0xee0260f602f0e20fa0400f00c9])
    (.leaf [0x1010e5081065, 0x8e08206e06204e042, 0xfb30eb00e, 0xc02900a0e80ec03b0d30390db, 0x1e0e20f70f80c60c40c80a20c10a40fe0b50ee0a6, 0x1102600e01a0c90d90c70a40ad0c404903a0b10ab, 0xe2029027])))
    (.fork (.fork (.leaf [0xbf0af0a7, 0xf60f00ec03603002c, 0x2d00344a, 0x42f030430, 0x2602c0fc0f70e9014, 0x1001e0f30fc0f50260c60d1, 0xee0140f602a0e20eb0c90c70f302d])
    (.leaf [0xdd0d105d051, 0xf40ea03402a01400a, 0xea3ea40e800c, 0xee0f00e20c205104904f0c9, 0x1001e0e50e21000ec0330ea0d20270560ee04505202b, 0x1e1000270290e40310e90eb, 0xe20f10cb]))
    (.fork (.leaf [0x97087037027, 0xdc0da0c409c09a084, 0xc5b0d701c, 0xf0ee0f70f80100c601e0320291000ea0e202b03001a0510210e40f10fa052, 0xd202d04203f04c0600de04a0be0b20a0082, 0x1001e1000260ee0d302e0380e5, 0xee02a0fe0f00e20c90330f40c20f703f0ea0cd02d])
    (.leaf [0x3a03202e01a01200e, 0xf40f00d40d00b40b0, 0xf802e0380ee00e, 0x260f20320fe0fc0ea0fa02000d0f41000e400a, 0x311000ea0e20c20270fc0290dc0c60d00cc0c80ac, 0x1e0e50c90140fa0da0d2, 0x28]))))

private def clauseTable58 : Words :=
  .fork (clauseTable56)
    (clauseTable57)

private def clauseTable59 : Words :=
  .fork (clauseTable55)
    (clauseTable58)

private def clauseTable60 : Words :=
  .fork (clauseTable52)
    (clauseTable59)

private def clauseTable61 : Words :=
  .fork (clauseTable45)
    (clauseTable60)

private def clauseTable62 : Words :=
  .fork (clauseTable30)
    (clauseTable61)

private def clauseTable63 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x19005003, 0x36034030016014010, 0xfa0f20da0d20ba0b2, 0xfa0f201a0d20da, 0x2602c0f2, 0x1e0e40310f70ea0e20c20270fc0290d30e80ec, 0x200e002d03903f00c0df, 0xe5])
    (.leaf [0x9f08703f027, 0xd00cc0c609008c086, 0xc63c640060ca, 0xf0270ee0100c60291000ea0e200d00b0510170210e40490e80c9, 0x3c0260fd0ea0e20ec0f80e90f601a03a01c0a20b50490ae0e7, 0x1001e026e660c20cc0dc0e40f7, 0xee02a0f90e50c9033]))
    (.fork (.leaf [0xbf0b90a7, 0x1000f80ec04003802c, 0x44f02b008, 0x454a64a5, 0xdc0a40d60c40ce0d40b6, 0xe2c610e0c811000ea0ca, 0x140e40f60fc01001a0c6])
    (.leaf [0xd70d3057053, 0x1000ea04002a02000a, 0xea5ea60f000e, 0xf801e0ee0ea0f60f00e402f0e20d30c201c0dc03f0c8, 0x1001e0f30e50330ea0d20270e90fa0560310f5, 0x111000270290e40310ea01a0f60e20ac0c80d30c60c20fc, 0xe20f10c200a0c6])))
    (.fork (.fork (.leaf [0x6105f057, 0x5a05204603a032026, 0x34502300c, 0xe610000c0200ec, 0xf30d30fc0110f60c20e00e20ec014, 0xf50d40d00ce0ef0b40ae0b0090, 0xee0140e50c9])
    (.leaf [0xdf0cd03f02d, 0xf80f60ec0b80b60ac, 0xd91d920cc008, 0xf0270e80100c602c03c00b0f30f8, 0x1001e0d20300f30260e203c0e50f10170210e90d1, 0x1e0101000f102e, 0xee02e0c90f00ca]))
    (.fork (.leaf [0xff0ef0ed, 0xbe0b00a207e070062, 0x64b64c00604c, 0xd550cf, 0x36a369, 0x100f30ea02703c02c0c60f800f0e8, 0xee0260f602f0e20fa0fc03d0c90fe0e00eb0160c7])
    (.leaf [0xf70e7077067, 0x88084068064048044, 0xfb5fb60e2010, 0x2602c0f201e01001403301a029049, 0x210d40d60c40c10e100e0dc0db0df, 0x1e1000eb0c90d20e0033, 0xe20290c202b0c9]))))
    (.fork (.fork (.fork (.leaf [0x3d039031, 0xd60d40d0016014010, 0x2ef2f002a010, 0xf80ec00c0cc0d8, 0x100e901e0f105e052, 0x1001e0f60ec03a0df0c703e0e803200b059052, 0xee0140e50c90280eb1000260f6])
    (.leaf [0xaf0ad02f02d, 0xd80d20c80b80b20a8, 0xcc30c900dcc4, 0xe80c603c0291000e201a0fc01e04103f0200fe0e40fa, 0xf31000e20f90c20e00cb0f5, 0x38016056058, 0xf80eb0f7040]))
    (.fork (.leaf [0xd30cd0cb, 0xa008a08206004a042, 0x4b00351c, 0x270c70c3, 0x2d01001e03c0fc0c90ea01b0f90fe0f300c0d10cf0150560450500e5, 0x1001e0f30fc0d20ec, 0xee02d0f60fe0f00e20eb02e0330fa0c6039])
    (.leaf [0x1010f7061057, 0x1000f40e00d4020014, 0xf350ef008, 0x260f200d0f40f70eb, 0x100400f30e50f60d20c90270f50540fa0f900f06003100b02802c, 0x111000e20ec0140c90fa0c20e0, 0xe20cb00a])))
    (.fork (.fork (.leaf [0xa1093085, 0x7e07c06803e03c028, 0x39b02500939c, 0xf4f0f1f50, 0x2602c0100f703c0e900e01a02a0ef, 0x1e0e40f60fc0f403e0ed0ea0aa0a3, 0xee0e40f002d0410e20310330ea02f0f50fa00f0e70fd0170d30c80f60a3])
    (.leaf [0xb90b1059051, 0xfe0f20f00de0d20d0, 0xe670eb00c, 0x2601e0ee0140f10fa0e203101001c0290e701a0c203c0c9, 0x1001e0410f700d0ec, 0x1e0270f20e5031032, 0xe20f10cc0ea02f02d]))
    (.fork (.leaf [0x9708b01700b, 0xb40aa0a409408a084, 0xae10a300bae2, 0x1c00c0f90f20ec0e8, 0x1001e02803c02d0fc0f60e50f3f860f40150170ee01af77, 0x1001e0ea03110002b0d2, 0xf701a0eb])
    (.leaf [0xf10eb09108b, 0xd80ce0b80ae09808e, 0x270ee02a0f30f8, 0x2c0f20f90f70ee00c0290240330200410110fc01f0fa, 0x1001e0e50e21000ec03a03c03e0f60fc0ca0c200d0c80a30a60c70a80ac0ab0b00f9, 0xf60ec0c90e00d202702b02d0310c20d00ce0f40fe00e0f00a20c7, 0xeae410e3]))))

private def clauseTable64 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3f039025, 0x56054050016014010, 0x1db0eb02a, 0x1c0e80fc0c80dc, 0x260f300c0240f703100b04003a0fc0f90e70d30fa0e00c2, 0x1e0e40ea0f402b02d02f03e00d0ed0ad, 0xee0140c900a0280260f20e003a0f50d20c3])
    (.leaf [0xa109d04103d, 0xe00cc0c20c00ac0a2, 0xc910d5017c92, 0x380eb01e0f30e800a0f00f903203e05f0310610e20c60e1, 0x1001e0c90240380360e90f70d10cf01402e054049, 0xc03802c016, 0xf90e40c901c0300f102501003e0530ff0cd0c6101]))
    (.fork (.leaf [0xc10bf0b7, 0x7c07a06405c05a044, 0x4cf4d004a010, 0xcdc0cccdb, 0x1e0311000ea0f40c90c70410fe0f803f01402b0ec0c3, 0xf30e40fc0f50380d10f60d30240e80c2100033, 0xee0140f60f90c80c7016])
    (.leaf [0xf50e9055049, 0xfa0e60da0c601a006, 0xecb0ff016, 0x2c0e901e02803c0f5055, 0xf3e6a0ec02602a0e90f40eb0e701701b, 0x1e1000e40e9, 0xe20cb0290ea0c2])))
    (.fork (.fork (.leaf [0x7d07106b, 0x7a06e06203a02e022, 0x367368026010, 0x2a700b, 0xf301a0f70e70fb057, 0xf30c20ce0e30a20b00ae0b209008e, 0xee0140e50f000a0e20d30eb0c20fc])
    (.leaf [0xb10a5051045, 0xf60f40e40d60d40c4, 0xe290e700a, 0x2602c00c01c03c0e70fd04c, 0x1001e0410f702603100d, 0x1e1000270f20e4030, 0xee0c70e20cd0f9]))
    (.fork (.leaf [0x7706b01700b, 0xbe0b40aa07e07406a, 0xa5003a62, 0xca10cd, 0x3e02a05404a05e, 0x1e0400f20ea03102602a10001c0f103e0f8, 0xee0e20fe0f00fc0fa10001b00f0110a2])
    (.leaf [0xfb0f707b077, 0xca0c40aa0a408a084, 0x2ab, 0x10002000a0ea0d30dd, 0x1001e0f30e50310ea0c3, 0x1ef6d0ec0c90e00d20260140f2, 0xe20ec0ea]))))
    (.fork (.fork (.fork (.leaf [0x5f059047, 0xf60f40f0016014010, 0x323324022008, 0xc0c60100d00cc, 0x300c901000e0d10cf02e049, 0x400e40270fd1000f40290c200f0d002f0ce0e60150e80b0, 0xee0140e50c90281000260f30e0])
    (.leaf [0xd30c3033023, 0xf40e60e40b40a60a4, 0xcfb0c5008, 0x290a20e20310b00f00c9, 0x1001e0410d20f30f700d, 0x1003001b02c00b, 0xf80390f20e20c61000fa0100c9]))
    (.fork (.leaf [0xf50f30e3, 0x9c08c08805c04c048, 0x57d04f00a, 0xede9a, 0x360410311000fc01a0c900d0fa05605804900fc820d1, 0xf302710102a0e70ff, 0xee0f90260f60e50eb02f0390c9])
    (.leaf [0xd70cb07706b, 0x7406a05404a03402a, 0xf85f8610001c, 0x260f90f60ee020029014, 0xe21000ec0270c202b00f02d0ce0d60ca0ea0c40210e600d017, 0x1102d0eb0f30e70390330d205501d04e0420d40520f900f0f50d80de05004c0310a30bd0a60ab0be046, 0xe20290ea0c202702b])))
    (.fork (.fork (.leaf [0x9b099091, 0xea0e80e402a028024, 0x3f502f008, 0x4b577578, 0x2602c0d20100f70330e903c0ec0fe0ee01402100f03f0d104705f0d60420cf0e50df, 0x1001e0f30310d1, 0xee0140f00eb0110c9])
    (.leaf [0xcb0c704b047, 0x54050034030014010, 0xe85e860e200c, 0x2602c0f20f81000ee0ea0f103101a, 0x1001e0410f310001405301c, 0x1e1000270ee0e40320fa, 0xe40ea0ca0c40da0fa01b00b0a4]))
    (.fork (.leaf [0xaf0ad00f00d, 0xb80b20ae09809208e, 0xc27c280060c6, 0xf0270ee05501e02b0100c602c01a01403f0f90f20ea1000e20fa032, 0x1001e0410c90310260fc0e50f30ec0e90f800c0170d101b, 0x400ea0fa10002a0e20ee0380e400f0fce650c60d40d60c40c80a200d0ca00a, 0xee02a0f9026])
    (.leaf [0x1010fd0a109d, 0xfa0e40da0c40ba0a4, 0xee01402902f0200610490e20fa0c60c20c9, 0x2602c0f20330fa0d30e40e7, 0x1e0e40310f70ea0e202d0fc0d30d40c40270c60290a20ec0e9, 0x1e0eb0ec0f30ee, 0xec0f8]))))

private def clauseTable65 : Words :=
  .fork (clauseTable63)
    (clauseTable64)

private def clauseTable66 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x2101d00f, 0x5e05204801e012008, 0x110031b6, 0xe800a02a0ea028, 0xc0c80c30cc, 0x400e40311000ea0e20c20270fd0f400f0d00ce0ca0e6015, 0x200cc0150e00da0c6, 0xd30cd])
    (.leaf [0xa108f04102f, 0xd80d60cc09809608c, 0xc830c3008, 0xc61000e20140d30200c20ec0e0, 0x1001e0410d20310fc0f30f900d0f7, 0x1001e0270c21000ec0e600f02d0210ce0d60e20ff0c402b0cafb1, 0xee0270e40c90c20fc0fa0e20100fe0cd0f60d20c4]))
    (.fork (.leaf [0xbf0af0ad, 0x7a06e06205a04e042, 0x4a74a8006046, 0x110b10a5, 0x2a040038011, 0xe40fc0ec0e20c61000ea0d40d60c40c80a20fa0ee00f0ca00d021, 0xe40f60c90fc0fa0c40dc])
    (.leaf [0xf50e3055043, 0xfa0f203a03201a012, 0xebd0e7008, 0x2601e0140eb0240e702a0df0c503e054, 0x400f30e50330ea0d30380f5, 0x111000eff130e20ec00f0e9, 0xe20cb0290ea0c20e4])))
    (.fork (.fork (.leaf [0x7d06b067, 0x5c05604c03c03602c, 0x2d00335a, 0xfe0f201e0de0d2, 0xd0fc0c80ea0e20290fa00f0ee03b01d0390d802b0cc0a2, 0x1e0e40f60270d30fc0f402d02f0d10ca0c40c80ec0c60e2, 0xee0140e5026])
    (.leaf [0xdb0d703b037, 0x1000ec0e20e00cc0c2, 0xdcbdcc0060cc, 0x1102903102b0ca0c40c80b1, 0x1001e0410d2026, 0x111003f30e90e40d30ee0330240e70ea, 0xee0c70f00e20fa]))
    (.fork (.leaf [0x1010ff0f7, 0xac0a80a606c068066, 0x75975a006068, 0x37029, 0xe40240260e60f4, 0x1001e0f30e00c4, 0x2a0f90260f70e50c90fc02e0f50e00d203c0160cf028])
    (.leaf [0xfb0ed07b06d, 0xbe0b209e09207e072, 0xfcf0e700c, 0x1e00a01403b03f02b0d20db, 0x1001e0e50e21000ec0290d303a02d02f03c03e02b0f70ea0f80210c200d0c80fc, 0x1e1000c9029, 0xe20270c2]))))
    (.fork (.fork (.fork (.leaf [0x55053043, 0xfe0f20e801e012008, 0x30b02d00f30c, 0xf80f600c0ec016, 0xf30f70fc0240c20fa03c0e0, 0x1e0e40310f60270fc0f40c200f0d00df0c70ec0ea0e2, 0xee0140e50c90280eb])
    (.leaf [0xc10b3041033, 0xde0d20d00be0b20b0, 0xcdd0c7008, 0xf40e20fe01e01403f0fc0d30410e1, 0x100410300f30f70fc0f80c20e000c026, 0x410ec1000f30e20330d30f6, 0xf00c80e20f201b0e60110fa033cfc0de0dc0d20fe]))
    (.fork (.leaf [0xdd0d90d1, 0x9608e08405604e044, 0x54104300b542, 0xc470d1, 0x2601001e02803c0f70fc0d20f30ec00c0fa0450d10150dc0e5, 0xe40fc0f602503f0e801700b0fe01d0a80ab, 0xfe0f00e20310390c70d9])
    (.leaf [0xdf0c507f065, 0x6e06404e04402e024, 0xf73f740e800a, 0xa03103b, 0x400f30e50330d30f402d, 0x1e1000eb0e9, 0xe20290cc0ea02b])))
    (.fork (.fork (.leaf [0xa1097089, 0x7e07407003e034030, 0x3a73a8038014, 0xd0ad0a5, 0x2602c0ea0410e90140df0c702a0e4, 0x1001e0f30310fc, 0xee0140f00e2011])
    (.leaf [0xbf0b905f059, 0x4e04a02e02a00e00a, 0xe770ff01c, 0x2602c0f20f81000ee0ea0f10310f502101a, 0x1001e0410f30e50240ea0e9, 0x1e1000270ee030032, 0xe40ea02a0fd]))
    (.fork (.leaf [0xa90a3009003, 0xbe0aa0a809e08a088, 0xb1db1e0ae00a, 0x2705501e03c0100c60300140f70f30520470e8024032, 0x1001e0410d20310260fc0f30e900d0d10fe03f, 0xe90300fb, 0xee02a0f90260fc0330ea0f10c70ce0d00160cd])
    (.leaf [0xfd0f109d091, 0xe00da0c00ba0a009a, 0x5503c01e02c028048, 0xee00c0fc0fa0200e40df0c40da, 0x1001e0f30e50f7, 0x1e0ec0f002702b015028, 0x2902c02f]))))

private def clauseTable67 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3302d02b, 0xde0d20c801e012008, 0x2cb02b00a, 0x28026048046, 0x2602c00c0f70fc0fa, 0x1001e0e40310f602603d0ec0fc0520c30ee, 0xee0140e50c900a028])
    (.leaf [0xb70a7037027, 0xd60d40c40b60b40a4, 0xca70c500fca8, 0x1e0d30c90d5055, 0x1001e0410d20310f30e9, 0xf40160140f6, 0xee02a0f90f00c70fe]))
    (.fork (.leaf [0xdf0d90c5, 0x8007406a06005404a, 0x4ff051005500, 0x42504503, 0x2602c0100d202b, 0x100e40fc0f50ec0e20d00d40c21000ea0dc0c40ca0d60f90ff0e60150ce, 0xee01402a026])
    (.leaf [0xfd0ef05d04f, 0xfc0ec0dc0cc01c00c, 0xedf0e700dee0, 0x260f200d0f40f60140ed00b, 0xec0f60fc02f00f03d00d0b60af, 0x1e1000e40eb, 0xe20240c20f90f60d20da0fc01d0ce0390330e4])))
    (.fork (.fork (.leaf [0x81077073, 0x7c07a06403c03a024, 0x37f02500a, 0xafadbadc, 0xd0150f60ec0d40ca0c40f803901700b0a3, 0x1e0e40f60270e00f402d02f0c60ec0ca0c40c20a20c80ad, 0xee0e40f002d0110330390e60f201b0fa03b0c80d20de0f80c40a3])
    (.leaf [0xc10a9061049, 0xf80f20e80d80d20c8, 0xe43e440060ea, 0xf80200411000fa0e20f00330c70fe0d3, 0x100f70270f303002401403c02c053, 0x1e1000270f20e4025, 0xee02f0c9]))
    (.fork (.leaf [0x7f07b01f01b, 0xc00aa0a20a008a082, 0xaa1aa20060ae, 0xf170f1, 0x2605402a0c70140cb00a, 0x1001e0ea03102600d, 0xee02a0f90260e50c90fc02e0f5])
    (.leaf [0xf90e5099085, 0xd80c80b80a8098088, 0xee0f40f60fc0e40170a3, 0x2c0f20f90f70ee00c0290240330fa01f04100a0d30e403b0e2, 0x100e21000ec02702903a02d02f0f60eb0fc0ca0d40c60d60c40c800d0f80210dd0a4, 0x1e0e002701402b0590550c7, 0xf40c30290e40e6]))))
    (.fork (.fork (.fork (.leaf [0x5f04f04d, 0x5a04604403a026024, 0x32f037015330, 0x28038048058, 0x260280f90e7038048, 0x1e0e40310f60270fc0e00f50ec0e20ca0290c80c40c20c70ee, 0xee0140c900b0e20f00ea1000270f90f30ec0e0])
    (.leaf [0xcf0c902f029, 0xf40f00e60b40b00a6, 0xc5003d32, 0xf02701002c03c00a0ea0f90f60f3, 0xd0270ec0170e60e80d60c40290ce00f0a3, 0x1e0100271000d303300d, 0xee02a0c70c90f60d2]))
    (.fork (.leaf [0xff0f90e7, 0xa008c08208006c062, 0x5b304d0055b4, 0x455b2, 0x2601001e0410310f70fc0d20ea0f300d0f50e9, 0x1001e0f30fc0ea0fa02b, 0xee02a0f90260f60e502e0fc])
    (.leaf [0xd90d5079075, 0x76070056050036030, 0xf9bf9c0fa014, 0xf60330fa0fc0e410003d0fe0e20ec0d3, 0x100e21000ec0270290d30310ea0f00fe0f40e60c3, 0x111000e20ec0140290fa0e00c9, 0xca0290ec0270c20c402b02d0ce0d20d00df0a3])))
    (.fork (.fork (.leaf [0xb50b30a3, 0x1000f40e6040034026, 0x43302900b434, 0xf0f18f17, 0x2602c0100f60f90400140f4, 0x100e40270f40290a3014f500e6, 0xee0e40f60e202d02f0fd0f21000ea0f80fa0170c903901d0c7])
    (.leaf [0xdb0cb05b04b, 0xec0e602c02600c006, 0xe95e9610001c, 0xf80310f00f60e20390d30c20ec0cb, 0x1001e0e20d20260490560ee0540380f00580c70140d0, 0x1e1000270ee032, 0xe20f102702b]))
    (.fork (.leaf [0x87083027023, 0xe00da0c20a009a082, 0xc4b0cf00c, 0x2b03f02903b0c80ca0de0bb, 0x1001e0e50f20f9, 0x1001e0311000260fa0ee00d02e, 0xee02a0f90e50330fc0ea0cd0100f6])
    (.leaf [0x3e03202801e012008, 0xfe0ea0de0ca0be0aa, 0x1402000c01a0c60e0, 0x2602c0f20330fa0e70e4, 0x1001e0f30f70c20270fc03a02d03c02b0c900f0d00c70ce03e0ef0d60c40e9, 0x1e0eb0c90fe0280e2026014, 0xe20ec]))))

private def clauseTable68 : Words :=
  .fork (clauseTable66)
    (clauseTable67)

private def clauseTable69 : Words :=
  .fork (clauseTable65)
    (clauseTable68)

private def clauseTable70 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x21011009, 0x5a05204601a012006, 0xfc0fa0dc0da0bc0ba, 0xea00a01e0e80fe, 0x2c0f300c0290240f70200410f900a0fc0fa0330e7, 0x401000e20c20380fd02c0cc0d00ec, 0x1e0e5, 0xf2])
    (.leaf [0x9308b03302b, 0xd80d20c8098092088, 0xc690c500dc6a, 0x290410330c60e1, 0x1001e0410d20310260e50f7, 0x1001e0311000fa0ee0d2024, 0xee02a0f90e5]))
    (.fork (.leaf [0xb30ad0ab, 0xfe0f40f003e034030, 0x48948a006028, 0xf310e3f32, 0x2602c0fc0e90100fa, 0x1001e0f30fc0f5026, 0xee0140e20380fa03202905301a0c20c90f30e1])
    (.leaf [0xe10d7061057, 0xf60ee03602e01600e, 0xead0f3016, 0xf801e0ea00a03f0390fe0ca, 0x1001e0f30e50330d20270e80300f502b, 0x1e0270290310e80f60ec0fc0f000c0e20c8, 0xe20cb0c203802a0fc0cd0c6040])))
    (.fork (.fork (.leaf [0x7306d065, 0x5e05204803e032028, 0x34934a02e010, 0xf8100038040020, 0x2602c0300fc0110240f703602e01b0320da, 0xe40f60fc0e20ca0d40d00c80c60aa0e80a20ad0c10ae0a40b40fa0c50ee, 0xfe0c802d0410e20f00330fc])
    (.leaf [0xe10d1041031, 0xfe0f20f00be0b20b0, 0xdb10c300a, 0x340e80100c60ea0f30290300f900c02a1000f40e6, 0x1001e0d20f20260f700c0e5, 0x1e1000270f20e40300d30ee0f1, 0xee0c70f00c9]))
    (.fork (.leaf [0xfd0f90f1, 0xbc0a80a407c068064, 0x6ff700006070, 0x36100a, 0x2a01401e00a03e, 0x100e40301000ea0f400d0f70e20c70ca0cc0f00e60a60f9, 0xee02d0f602f0fc03d00b0fe0d60ce0de0170be0ec0ea0ca])
    (.leaf [0x1010e9081069, 0x9008e07006e05004e, 0xf1003fc6, 0xee01e1000e20fc0e40ea0ec01c0d30c80c2, 0x1001e1000ec0270d302d02f0f70ea0f80dc0d60c400d0c90d00ce0c60f40a3, 0x1e1000c90d20280ec0fc0e0, 0xe20cc0d10fc]))))
    (.fork (.fork (.fork (.leaf [0x4103f037, 0xfa0f20e601a012006, 0x30530602e008, 0xd20c80d8, 0x2600d0c90ea1000e20290c2020fac0e90fa0ec, 0x1001e0f30310fc0f503c03202d0c200f0df0d80c71010e80ee, 0xe50280eb0e01010e701a0c702603cc810f90c3])
    (.leaf [0xc10af04102f, 0xd80d60cc0b80b60ac, 0xccd0d3016, 0x100c60410330e1, 0x1001e0410d20f30f70fc00d0270330fa0f4014, 0xf70ef02e0e701600e047, 0xee02a0eb0f00c90c70e2]))
    (.fork (.leaf [0xdf0cf0cd, 0x9e09c08205e05c042, 0x52504300c, 0xf710ed, 0x2601001e0410310f70fc0d20ea01b1000f90f5, 0x1001e0f30fc0d202b0f9, 0xee0f902d0f60e50eb0310330fb0390fc0170410c700b0f300f0dc0cf])
    (.leaf [0xc90c3069063, 0x6e06204e04202e022, 0xf530e3008, 0x260f60ee00d0e901a0100fe0fc0e20fa0e410000f0ea0330290d3, 0x1001e0e20ec0d20270fc03102802d01a01c0fa, 0x522521, 0xe20cc0fc0c8])))
    (.fork (.fork (.leaf [0x9d099087, 0x8007806c04003802c, 0x3a102300e, 0xdac8ec8d, 0x240f30310fc0ea03c0fa0ed, 0x1001e0e40310f60270d30fc0f40d00c70ec0c4, 0xee0f00290320eb041])
    (.leaf [0xb90b5059055, 0x5a04603a02601a006, 0xe6de6e0fa012, 0xee0140ea0fa0e203101002900a0d30c9, 0x1e0410d30f70380360f20f10240e400c01b0fc0ec033, 0x270f30ee0300e402a02e024, 0xe20f10cc0ea02d0270c9029]))
    (.fork (.leaf [0x9f08f01f00f, 0xb00ac0a609008c086, 0xb010b100c, 0x270f602f0fc0e40c60a20ce0c20e00da0d20a40ba, 0x1001e0c90240280260e50f30e90c70d10fb02e03a0cbcbb0ff0cf, 0x1e0ea10003c0e40fa0330ef0f40e20c20d30ca0e7, 0xee02a0260f70e50f00c80fc])
    (.leaf [0xfb0ed09b08d, 0xde0d20be0b209e092, 0x270ee02a0e803000c02401c0f3, 0x2602c0f20ee033, 0xe21000ec02d02f0fc0a20af, 0x1e0eb0ec0c90e00f30ee0e8, 0xa4ade0af0ad]))))

private def clauseTable71 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3f039027, 0xda0d20c601a012006, 0x2a700b0052a8, 0xc60d20c8, 0x2602c00c0210f90e70d300e0ef0cd038, 0x1001e0e40310260e20ec0f50380fc0ea0c20d2100, 0xe50ff])
    (.leaf [0xad0a502d025, 0xd40c60c40b40a60a4, 0xca10cd009ca2, 0x270ef0eb0f601e0f30540200e800a0f903c014, 0x1001e0410d20310f30f70e500d0e9, 0xf803802c0ec0f6, 0x2e03005304c0c70d9]))
    (.fork (.leaf [0xd50d30c3, 0x7806a06805804a048, 0x4e54e604e008, 0x301302, 0x2602c0100f7041, 0x1001e0f30fc0f50d1024, 0xee0140f6])
    (.leaf [0xfb0eb05b04b, 0xee0ea0ce0ca00e00a, 0xed9eda0060e8, 0x2c0410fc0ec0f6033, 0x1001e0e21000d20260e90300f10fa0c7052, 0x2602e0ef03200e0e7052, 0xe20cb0c20ea0cc027])))
    (.fork (.fork (.leaf [0x7f07b06d, 0x6a06806402a028024, 0x37137203601a, 0xe7e7ee7d, 0x2602c0d30fc0100330150f7, 0x1e0e40310f60270fc0f40d10d70c60ed0e90b00dc0cc0ac0c10bd0ab, 0x140e50f00100f604003a0f3])
    (.leaf [0xb90a7059047, 0xf40f00e60d40d00c6, 0xe2f0eb011e30, 0xc01e0e20ee01c0ea1000d30c20c8, 0x1e0410d30f70270f302403f00f0140e50f5, 0x1e02702b0c80c7, 0xee0e20f0]))
    (.fork (.leaf [0x7f06f01f00f, 0xb60b00ae07607006e, 0xa7003a80, 0x5b7051, 0x200f900c0400e7014060053, 0x1001e0ea03102610000f00d, 0x150fe0f00fc0330ce0d00d20d40de0ca0c400f0390d80dc0a3])
    (.leaf [0xe70e3087083, 0xd00c60b00a6090086, 0x5f0170fe0e20570de0c20b7, 0xf90f70ee0240331000e202e0d30e40e7, 0x1e0400e50e21000ec0270290d30310f60ea0c20c8, 0x1e0eb0ec0c90d20260150f302a040, 0x31307308]))))
    (.fork (.fork (.fork (.leaf [0x5304d04b, 0x5004e04203002e022, 0x32902700f32a, 0xa03802a020040, 0xf30f60360240e3, 0xf60ec0c80d60e80ac0c10cc, 0xee0140fe0c900b0e20f00ea1000330410f20f90e00c3])
    (.leaf [0xdf0c503f025, 0xf60f40e40b60b40a4, 0xcffd000c600c, 0x340ea0ef0f302a0240ed, 0x1001e0410d20f300d026, 0x100f20eb0fc0fa0271000d30e40ec0c60d40c40f90c80a202c0e20a800d01401a, 0x2d0100330c60d0]))
    (.fork (.leaf [0xff0f90e5, 0xa009808c06005804c, 0x58558605c012, 0x34500c, 0xd0d800f0d60ce0cc0170390a3, 0x1e0e40fc0d30c70c20f70ea0e20ed0ca0d50de, 0xee02a0f90260f60e502e0fc0c70390ec])
    (.leaf [0xdf0cf07f06f, 0x8006c06004c04002c, 0xf910e300a, 0x2602c01e0e900a02003300e01a0fb0fe0f00e203a02802b02e0d3, 0x1001e0f30e50d2, 0x10002d0e50eb0f30410390330d203f05501d04200f0e00f50da0fa0d80de04c0bd0a40b20b805704b0b7, 0xca0c40ce0a40bd0a7])))
    (.fork (.fork (.leaf [0x9f09b097, 0xfc0fa0e403c03a024, 0x41702b00d418, 0x51d04751e, 0x2602c0fc0d20f7033029, 0x100fd0d00c60f9, 0xee0e40f00383f30e30ea02a])
    (.leaf [0xd50c9055049, 0x60054040034020014, 0xe8d0f3014, 0x2601e0140100ff0e702801c03c0fd05b054, 0x1001e0410e5, 0x1e1000270ee0e40320e2, 0xe40ea0270290ca0ce0c40da0d60e80f900f0fc0fa0590500100a3]))
    (.fork (.leaf [0xbd0b101d011, 0xe00ca0c20a008a082, 0xc430cd005c44, 0xf20200e60610531000c6, 0x1001e03c0fc10000d0e00da01a0f90f00fe03a00f, 0x1e0ff0e702603e028048, 0xf903802e0e50f3040045])
    (.leaf [0x3a03202601a012006, 0xec0e80cc0c80ac0a8, 0x3605400a03c01402c03302004905f, 0xf902000a1010f104a051, 0x1000e20c202d0330fc0ec0d3, 0x1e0e9029014026, 0xe20ec011]))))

private def clauseTable72 : Words :=
  .fork (clauseTable70)
    (clauseTable71)

private def clauseTable73 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x35033023, 0x5c05604c01c01600c, 0x1d50e50251d6, 0xf800c0e80ec, 0x2602c00c0f70200d20e0c7f, 0x1e0400e40310f70ea0e20c20270fd0f40290dc0ca0c40cc0c80ed0c6, 0x1e0ee0f00f3, 0xe0])
    (.leaf [0x9b09503b035, 0xde0d20d009e092090, 0xc87c880ca00c, 0x270ef0f601e0f201002c0f8, 0x1001e0410d20310fc0f30f9, 0x1001e0310fa1000c3, 0xee0c20fc0fa0e20ea0fe0cd0c7]))
    (.fork (.leaf [0xbd0b90b1, 0x6a06806404a048044, 0x4c904700a, 0xae00aaadf, 0x2602c0f701b, 0x1001e0f30fc0f50d10c60d2024, 0xee0140f602a])
    (.leaf [0xeb0e704b047, 0xfc0fa03c03a01c01a, 0xec30eb00e, 0x2602c0f20f80ee0310f0101, 0x1001e0e21000d202602a0ee0540fa0490f005803800b014, 0x110c90e0014cbbc820d90d1, 0xe20cb0290ea0c2027])))
    (.fork (.fork (.leaf [0x7b071069, 0x56054050036034030, 0x36136202200a, 0xaf90a9afa, 0x2c0f30300d30fc0110f603602e0e20ec0df0d9014, 0x1001e0e40310f60270d30fc0f40d10ec0c70e2, 0xee0140e50f0033011])
    (.leaf [0xe10df04103f, 0xf40e60e40d40c60c4, 0xdeb0c5009dec, 0x2602c0f20f800c01002b1000e20ea0fe0ee, 0xd20f20270e40f700c0f40c3, 0x1e0270e90300f10140f70f5028, 0xee0c70f00eb]))
    (.fork (.leaf [0x7f06501f005, 0xc00ba0a608007a066, 0x8df8e0006090, 0x1f00d, 0x1000ea0f404002a, 0x1001e0ea1000e20fa0ee00f01c03f0f80ec0390d30c200d, 0xee02a0f90260e50c90fc02e0f50330e003c])
    (.leaf [0x1010f1081071, 0xce0c20ae0a208e082, 0x4, 0x2602c0f20ee00d0330e4, 0x100e50ec00cfad, 0x1e1000e0, 0xe20c20d20fc]))))
    (.fork (.fork (.fork (.leaf [0x5f059045, 0xfc0f60ec01c01600c, 0x315316036018, 0x1c0c801e0dc0de, 0x2c0f30fc0280240e803c, 0xe40310f60270fc0f40c200f0d00df0d80ce0d60ca0ff0ec0ee, 0x140fe0c900b0240260330f30f90e70d20fc0f70520c30f50c70d80170db0de03a0ce0a303f])
    (.leaf [0xbd0b903d039, 0x1000ec0e20c00ac0a2, 0xce30cb00e, 0x2d02f0a20c20ce0d00cc0b0, 0x1001e0410d20f70ea0e20f400d0270330fa0ec, 0x100fc0e90d30381000e40c20f90f102d02f0530e60f40ec01600c0e2, 0xf80f10ec]))
    (.fork (.leaf [0xe10df0d7, 0xa008c08606004c046, 0x56105100d562, 0x51576, 0x2601001e0410310f70fc0d20ea1000f80f400c0f3, 0x1e0e40fc0f40d30c60ea0c21000e203c0fa0ca, 0xee02a0f90260f60e50eb02e0c70f30e9])
    (.leaf [0xcf0c906f069, 0x80066060046040026, 0xf7bf7c0f6012, 0x2602c0f20f601e00a0100140eb033, 0x1001e0f30e50d20f50f7, 0xe80ec0fc00d0da01b0c40dc0a40a80bc, 0xe20290ea0c202702b0fc0ec])))
    (.fork (.fork (.leaf [0x9508f08d, 0xfa0ee0e203a02e022, 0x3db3dc02e00c, 0x2839939a, 0xfc10003c0fa00f0e00da03a01a, 0x1001e0f30310d10c60e2, 0x3802b028])
    (.leaf [0xd70c3057043, 0x5c04c03c02c01c00c, 0xe810ed008, 0x2602c01e0140f10100360340240380f70e50e7054, 0x1001e0f60f30e50270300320240eb0d40e9, 0x1e1000270ee0e4032014, 0x2702b0c90e80f90fc0590e700f0e10160f5]))
    (.fork (.leaf [0xb10a9011009, 0xc00b40aa0a009408a, 0xb91b920060ae, 0xf0ee0e20fa0fc01d0a20ba, 0x1001e0410d20310260fc0f30e900d, 0x1001e0ea1000330260c200b0c9, 0xee0e20e40c90ea00b0d60ce0d00170fe0cc00f0ac0d40c4])
    (.leaf [0xfd0f509d095, 0xfe0e20de0c20be0a2, 0x380f80f21000e60200c6, 0x260f90e20330fa02000d0f41000ea0fe0fc0e40d3, 0x1001e0f30310f702d0fc0d202802600c0f00c4, 0x1e0eb0ec0c90f3014, 0xa90a3adf]))))

private def clauseTable74 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3f02f02d, 0xdc0d60cc01c01600c, 0x2e902700b2ea, 0xc0200c60e00cc, 0x2602c00c0fc030, 0x1e0400f30e402603d0e20ec0f502a0eb0c20d21010ee02f0e9, 0xee0140e50c900a0eb])
    (.leaf [0xbb0a903b029, 0xd40d00c60b40b00a6, 0xcbdcbe0060c4, 0xf60200e40fc00c01402904101a0c6, 0x1001e0410d20f30f70fc0f902800d01b, 0x1402c03c03302000a04905405f, 0xee02a0f9]))
    (.fork (.leaf [0xdf0d90c7, 0x7807206e05805204e, 0x50704b00c, 0x210a50c1, 0x2602c, 0x1001e0f30fc0c601b0f103802c00f0ec0f902a053101, 0xee014])
    (.leaf [0xf70f3057053, 0xf40f00d40d0014010, 0xf190e700a, 0x2601e0f41000fa01a0100ea0fc0fe0e4014, 0x4002a03804706005d, 0x1e1000290fa0ec0ee0140e60fc0f6, 0xe20280ea0e9])))
    (.fork (.fork (.leaf [0x99087083, 0x80074066040034026, 0x385023010, 0xc4cfccfb, 0x2602c0fc0d20110f7033041, 0x100270d30fc0e002902d02f0d00c60ec0ca0c50cc0aa0e30a20ce, 0xee0140f00260e2011])
    (.leaf [0xb30ad05304d, 0xf80f60ec0d80d60cc, 0xe5f0f1005e60, 0x2602c0e900c02000a0eb0ed0f50f70c70160140d9, 0x1001e0410f7031, 0x1e1000270f20ee0fa030014, 0xe20e40cc0ce0d001102902b02d0310aa0250ea]))
    (.fork (.leaf [0x9f08501f005, 0xc00ba0a20a009a082, 0xac50a300c, 0xedf8a, 0x1e0410c90310260e50f30f90fa05401a0c701d0d1, 0x1001e0ea1000290fc0fa0ee0e20ec0d2, 0xee02a02d0f70fe0f00c90f40cd0d20ce])
    (.leaf [0xff0e709f087, 0xd00cc0b00ac09008c, 0x37c42f00a02c029, 0x2c0f20f90f70ee00c0290240330200410110fc01f0fa0d3, 0x100e21000ec0270d302b0f60fc0c20ce0d00f90f00df0a3, 0xe00d202702b0c20ce00e0a20aa0c7, 0xc70cb02b]))))
    (.fork (.fork (.fork (.leaf [0x5d059051, 0x5c05604403c036024, 0x33d02700533e, 0x5202e03204e00e, 0x2602c0300d2041049, 0xe40f60270e20d002f0c90c20ce0c70c40ee, 0xee0140e50c9028026])
    (.leaf [0xd30cb03302b, 0xf80f20e80b80b20a8, 0xc9003d6e, 0xf0270e80100c602c03c00b0f30f800d0f6, 0xf30360e50f502a024053, 0x1e0100271000c2, 0xee02a0c7]))
    (.fork (.leaf [0xf30ed0eb, 0x9e09409007e074070, 0x5f504d00b5f6, 0x2b42c, 0x2601001e0410310f70fc0d20f30fa0f50f90e50d1, 0x1001e0f30fc0ea0fa, 0xee02a0f90260f60e502e0c9])
    (.leaf [0xed0e506d065, 0x7c07605c05603c036, 0xfaf0e500a, 0x2602c0f20f6010, 0xe21000ec02703a02d02f0ea0210c60d60c40a200d0fc0fa0e60560ee05400f, 0x1110002e0e20eb0f60fc0f000e01a0e703904902a0c903a0f80e0, 0xe20290380c202a02e0d0])))
    (.fork (.fork (.leaf [0xbf0b90a5, 0xfe0fc0e803e03c028, 0x43f03b017440, 0x390d90c3, 0x2602c0fc0d2, 0xe40fc0ca0ea0c40e802901d00b0a3, 0x411000310fa01a0d90d1])
    (.leaf [0xdd0cf05d04f, 0xf20e8032028012008, 0xea10e300a, 0x2602c0e901e0140100ff0e703603a01c0f501a03c, 0x1001e0d205203103900e, 0x1e1000270290e403000f0eb, 0xf10ea0cd03802a02e3070300c90df0e00c6]))
    (.fork (.leaf [0x99085039025, 0xd40ca0c409408a084, 0xc51c520de012, 0xf70f80110f3, 0x1000e00dc0d60f80390d80170ce0c40a3, 0x1001e0311000260fa0ee0d20c3, 0xee02a0f90e50c90330fc0cd0e0])
    (.leaf [0x3c03602c01c01600c, 0xf20ee0d20ce0b20ae, 0xf80ee0d80ce00e, 0x2602c0f2033, 0x1001e0e40310f70ea0e20c20270fc0290d30fa0ed0f40c60c4, 0xf20fa0ee0330390cc0d800d0d601700f0ba0a3, 0xfc0d20c2029027]))))

private def clauseTable75 : Words :=
  .fork (clauseTable73)
    (clauseTable74)

private def clauseTable76 : Words :=
  .fork (clauseTable72)
    (clauseTable75)

private def clauseTable77 : Words :=
  .fork (clauseTable69)
    (clauseTable76)

private def clauseTable78 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x21011005, 0x5004c04601000c006, 0x1000f40e00d40c00b4, 0x3e0e801e0280fe, 0xc0f71000e20200410f90fc0fa0330e70d3, 0x100e40311000ea0e20c20270fc0290dc0e80c50e00cb0d600e0ce, 0x1e0e5028014026, 0xa])
    (.leaf [0x9b08903b029, 0xd80ca0c809808a088, 0xc670d100a, 0x100c60510490d2, 0x1001e0410d20310260f30d1, 0x1001e03802801b0f60e5, 0xacfecfd]))
    (.fork (.leaf [0xc10b10a9, 0xfa0f20ee03a03202e, 0x46d46e026008, 0x35c35b02f, 0x2602c0fc0140fa0540c2100, 0x1001e0e40fc0f50ec0e202601502a0d20c70d103d0ea0ca, 0x140e20f90fa0290c20ea0c90f30e0100])
    (.leaf [0xdb0d505b055, 0xfc0ec03c02c01c00c, 0xea9eaa0f4012, 0x260e901e0140ff0e70280f503e, 0xf30330270e80310fc02b, 0x1e1000270290e40310e90530e20ed, 0xe20f1])))
    (.fork (.fork (.leaf [0x79067063, 0x5e04a04803e02a028, 0x34702500f348, 0x140f00e60100f4, 0x2c0f30300d30fc0110240c90f601a03b029, 0x400e40f60270f50ec0e20ca02903a02f0c80c60c40d600d0f101a0ee0e9, 0xfe0c80260e20f00390c20f90d2])
    (.leaf [0xe10cf04102f, 0xf60f00ee0b60b00ae, 0xdaddae0060c4, 0xf0270e80100c602c03c00b0f300d, 0x1001e0d20300f30f600c0270e50f5, 0x1e1000e40fa0d3e630c20140fc, 0xee02e0f1]))
    (.fork (.leaf [0xfd0f50ef, 0xa80a60a4068066064, 0x6a56a6006062, 0x2d44a, 0xf40260e6014, 0x1001e0f30f70c6, 0xee0260f60e20fa0fc03d0400100330fe0d200f0d60ce0d00de016])
    (.leaf [0xef0e906f069, 0x9c08407c06405c044, 0xfbb0ff017fbc, 0x2602c0f20ee01e01001403301a029, 0x1001e0f30e50310f70c3, 0x1e1000eb, 0xe20290c20d2]))))
    (.fork (.fork (.fork (.leaf [0x4103d033, 0xf00ec0e601000c006, 0x301023005302, 0x3201e05203e05e, 0x2602c00c, 0x1e0400f30f60270eb03c03a03e00f1000ef0e80540f90fa01d, 0xee0140e50c90280eb100])
    (.leaf [0xbf0ad03f02d, 0xde0d40ca0be0b40aa, 0xcc70c7010, 0xf0380ef0f70e80100c602c03c0f801a0300ec, 0x3002934402702b, 0x2c04003805305804c, 0xee0f80eb0f00c90c70cc0e203102e0c2]))
    (.fork (.leaf [0xd70d30cb, 0x9a08e08205a04e042, 0x52104d009522, 0xf0e80e7f, 0x2d01001e02802a0ea01b0fe00c0d00df0d60e8, 0x1001e0f30fc0d200d0f90d80ce0b60ac01c, 0xf90260e502e02803c03a0c90d20d80f300e])
    (.leaf [0xff0fb05f05b, 0xfc0fa0dc0da01c01a, 0xf3b0ed00e, 0xf60ee00d0fc0e210000f0ea03d02f0210c70cc0d60ce0d00e00c2, 0x1001e0f30e50330d20e90f5, 0x1e1000ee0d20e60fa0f90f2, 0xe20cb])))
    (.fork (.fork (.leaf [0x9d08b087, 0x8007806a04003802a, 0x39d39e02e00a, 0xe2e64e63, 0x1e0c901000e0d10cf052, 0x1e0e40310270d30fc0e00f402903e0d00c70ec0c40ac0de0a20e2, 0xee0140f00260e2])
    (.leaf [0xb50b3055053, 0x4c04602c02600c006, 0xe690e700fe6a, 0x1e1000140ea0fa0e201001c03402f0c205b0c80df0cf, 0x3f30e90240e40ea02a, 0x1e1000e90ef014, 0x2a0e40ea0f4100]))
    (.fork (.leaf [0x9508d01500d, 0xbc0b60a409c096084, 0xafbafc0060ac, 0xd0110d00c20cc0a20a5, 0x1001e0410d20310260fc0f30e900d0f5, 0x1001e0ea02b0280f70143480c3, 0xee02a0f90260e50c90fc0cd016])
    (.leaf [0xfd0eb09d08b, 0xd60d00b60b0096090, 0xe601a0e90200f1, 0x2c0f20f90f70ee00c0290240330200410fc00a01f0fe0f40ea0e703ff140d3, 0x100e50ec0380f600c016, 0x1e0eb0ec0c90e00d2, 0xe9e0e4e9b]))))

private def clauseTable79 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3d02f027, 0xd00cc0c601000c006, 0x1dd0ed02d1de, 0x1e0ca00a0c80de, 0x2600c01003100b0d302b0cb, 0xe40f603d0fc0d602f0ee0c4, 0xee0140c900a0280e20eb0260f00f20f60fe100])
    (.leaf [0xb30a3033023, 0xdc0da0c20bc0ba0a2, 0xcb003c9c, 0x270ef0eb0f601e0f30540200e800a0f90140e403c, 0x1001e0410d20310fc0f7, 0x16030010050056, 0xee02a0f90c90e2]))
    (.fork (.leaf [0xd70c70c3, 0x8006c06606004c046, 0x4e10430054e2, 0x2937937a, 0x1e1000ea0f40c90c70410fe0f803f0140ec0c3, 0x1e0400f30f50270c70da0e00f7, 0xee0e40f644e026])
    (.leaf [0xed0eb04d04b, 0xf20e80d20c8012008, 0xecf0f901bed0, 0x2602c0e901e0ee0140410300f00f6, 0xf3e6a0ec0f602602a0e90f40eb0e703c03a0fa01c, 0x1e0e80fc0e20f00c20cd0d90ca0ce0a40bd0aa00f0fe, 0xcb0ec0cd0f60fc02b])))
    (.fork (.fork (.leaf [0x7506f06d, 0x7e07c06203e03c022, 0x36b36c03a014, 0x37c02c37b, 0x2602c0d30fc0100150c20f70400ca0c9, 0xf30270d30fc0e002d02f0c20900ec0ce0ac0e30a20ab0b00d5, 0xee0140e50f00110e2])
    (.leaf [0xc10a5061045, 0xf20e80e60d20c80c6, 0xe2b0ef00de2c, 0x2c0f20f800c03601003101e00b0fa0ee01c0ea0c80e403d, 0x1001e0410f7026, 0x1e1000270f20e40ee0fa0140d30e6, 0xee0e20f00cd0eb]))
    (.fork (.leaf [0x7506d01500d, 0xb80b60ac07807606c, 0xa67a680b0008, 0xf1ed6, 0x360300f60f40f0, 0xea03102d0fa0ee0cc0dc0e40fc02f00b00d03d0d60d00c60c80a3, 0x150fe0f00fc0fa0330ce0d00d20d40da01b00b00f0d80ca0c40390dc0de0a3])
    (.leaf [0xfd0f907d079, 0xda0c40ba0a409a084, 0x2a9, 0x2c0f90ee00c0330fa01e1000e20100400fc03d0fe0ea03801c0500d3, 0x100400e50e21000ec0380290d303102d02b0f60ea0c200d0c9, 0x260f502a0300e70f9059, 0xf90f8f]))))
    (.fork (.fork (.fork (.leaf [0x61051049, 0x6004a04204002a022, 0x32702b00c, 0xec0e602c02600c, 0x2602c0300d20f7, 0x1e0400270fc0e00ec0e20ca0d403a0c803c03e02b0c40c60a200b0cc0f900d0fa100, 0x140fe0c90280ea02603c0f90e70520e10c70c30cd0f50df])
    (.leaf [0xcd0c502d025, 0xee0ea0e40ae0aa0a4, 0xcfd0cf00bcfe, 0xee0290e20310f00c9, 0x100300f30ea0fd0f800c0270e5, 0x100f20eb0fc0fa0d30ec0330e20f90f101a, 0xee0f80f002f026cdc0e40fa0f50e20c9]))
    (.fork (.leaf [0xff0ed0e5, 0xa009408a06005404a, 0x57f58004600c, 0x5f3043, 0x2601001e0410310f70fc0d20ea0f300d0f90f50e90e5, 0xf40c60ec0e00fa1000e6, 0xee0f602e0fc03c03a0fa])
    (.leaf [0xdb0cd07b06d, 0x7006c05004c03002c, 0xf8df8e0060e4, 0xf600a0200330fe0f00ec0310e204103903f04b0510d3, 0xe21000ec0270c202b00f02d0ce0d60ca0170c40c00e600d, 0x2d0e50eb0f303305501d04200f0f504c0a40bd0aa093, 0xe20290ea0c20270ec0d0])))
    (.fork (.fork (.leaf [0xa1097093, 0xf60ee0e403602e024, 0x413023008, 0xf0e28e27, 0x2602c0fc0d20f70330e903c014, 0xe40310f60d30ea0f402b02d0d00ca0a20c4, 0x140e40380e30eb03a0400320d90d30f3])
    (.leaf [0xdd0c705d047, 0x5a05203a03201a012, 0xe890ef010, 0x260f20f800d0ee0ea0311000e702901a0e20c80fa, 0x1001e0410f3, 0x201000270ee03102902b0f00f40fe0f600e01a0e60a20c20c9, 0x2902f02d0ac0a80a60e708f]))
    (.fork (.leaf [0xbd0af01d00f, 0xb60b40b0096094090, 0xc2b0cb00a, 0xc0f90f302c03c01c0f5, 0x1001e0410d20310260fc0f30e90d1, 0x1001e0ea1000c3, 0xee02a0380f00c90330eb0e1])
    (.leaf [0x3002c02601000c006, 0xf00e60d00c60b00a6, 0x3603c0f90f30f602c0f5, 0xe20ef00c00afac0ea0e40e9, 0x401000ea0e20270c603a0a202b0fa0cc0d00150a50b000d, 0x1e0ec0c80f00ee0e60fe0280e2014026, 0x2c02f]))))

private def clauseTable80 : Words :=
  .fork (clauseTable78)
    (clauseTable79)

private def clauseTable81 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x37027023, 0x6005404a02001400a, 0xe3022, 0x32046026052, 0xc0290ea1000e202004100a0fc0fe0fa01e0d2, 0x1001e0f30310f70ca0c9, 0x1e0ee0140fe, 0xf1])
    (.leaf [0xa1091041031, 0xd60d00ce09609008e, 0xc850cd00bc86, 0xf70f902001a1000ff, 0x1001e0d20280f300c02d0f70ec0fe0f00e7057, 0x1001e0310d3026, 0xee02e0c90320290fa0e20eb0f7]))
    (.fork (.leaf [0xbd0b50af, 0x7e07c06205e05c042, 0x4c54c6006042, 0x515ef5f0, 0x2602a0400e70eb054060, 0x400f50e20380da0e00ea0c202a100, 0xee0e40f60e30e80f90fc0fa0170c200f05305c0d80d60ce0d00d20de0da0dc])
    (.leaf [0xf30e5053045, 0x1000f4040034020014, 0xebf0e500bec0, 0x2602c0f20f80ee010, 0x1001e0e21000ec0d202602a0e90fc0ee0540520fa0450fe039031014, 0x111000f30e50eb0f00e8f7600c, 0xf00e50270300fd])))
    (.fork (.fork (.leaf [0x7d079067, 0x5805204e03803202e, 0x35f02b009360, 0xa02004a060058, 0x2602c0300fc0110240f7041, 0x1001e0f30310fc0d10ec0c60cc0ee, 0xfe0270f00330c20e20fd0de0da0110f70eb])
    (.leaf [0xdd0d903d039, 0xfc0fa0e20dc0da0c2, 0xd1003de6, 0x2602c0f200c0100f402a03c0f6, 0x1001e0410d20f700d, 0x110f20e90fa0ef0ea0150f90f100d, 0xee0c70f00f40110fa0cd]))
    (.fork (.leaf [0x75063015003, 0xb20b00a6072070066, 0x795796006062, 0x52104d, 0x54040026046060, 0x1001e0f30fa, 0xee02a0f90260e50c90fc02e0f50330e003c0160ce])
    (.leaf [0x1010ef08106f, 0xc00b80a0098080078, 0xfd3fd40ec010, 0xf20ee0200f00140d20df0e00db, 0x100e21000ec0d303102b0f70ea0c20e90d00ce0a30a60fc, 0x111000e20ea0e90fe0d30e00f20150f5, 0xe20c20d20fc0ec00a]))))
    (.fork (.fork (.fork (.leaf [0x5f04d045, 0x1000f40ea02001400a, 0x30f310038012, 0x1c0e803c0280fc, 0x2602c0300c90f70f902802000a03c0c3014, 0xe40f60270f40d60ec0e60170cc0fa0a3, 0xfe0330310f30d20fc0f70d60d40f50d80170d00de01d0ce00f03f0e80390a3])
    (.leaf [0xbb0b703b037, 0xfe0ea0e20be0aa0a2, 0xcdf0c500bce0, 0xee0ea0e20fe0c70c20ca, 0xea0f403800c0e4028, 0x1e0100fa0d30271000c20f901b02d02f0ff0f40ecfaf00a, 0xee0f80eb0f00c631f02e]))
    (.fork (.leaf [0xe10dd0d3, 0x9c09a08405c05a044, 0x55b55c00604c, 0xfad0e7, 0x2a0ea01b0f400d, 0x1001e0f30fc0c60ea0c3, 0xf60fe0e20fc0170dc0d60a20bc])
    (.leaf [0xd70c7077067, 0x68066048046028026, 0xf770e500ff78, 0xee01e0ea0e20e41000ec01c0d30e00c80c2, 0x10032026, 0x1110002d0e20ec0fc0f00fe01d00d0ca0ce0c40dc02b0c60da01b0a20c2, 0xca0ea0c40df0da0ce0e801d0d00a40a80a60bd0d2])))
    (.fork (.fork (.leaf [0x9d09108b, 0xf00ec0e203002c022, 0x3d53d6006022, 0x150b50a3, 0x2602c0fc0ea03c0e90fa05605f0580e4, 0x1000ea0cc0ac0c60ec0e30b70aa0a50bf, 0xee0140f00e20eb0f3])
    (.leaf [0xc70c3047043, 0x6004a04002a02000a, 0xe7b0f9020, 0xf800d1000ee00f0ea0e20ec03903f0d30c20df, 0x1e0410d30e21000ec03f00f0ef0140f40d4020, 0x1e1000ee0e402902d02f0140fa0fc0ec0e20170f6, 0xe20f10ca0c40c60d00e9]))
    (.fork (.leaf [0xb10a5011005, 0xbe0b20a809e092088, 0xb55b560060a2, 0x270ee05501e02b0100c602c01a0300140f70f80f3, 0x2402803c026044048, 0x1001e0ea1000260c30d20e40d9, 0xf90e10e70cd0c5045])
    (.leaf [0xfd0f309d093, 0xee0e20ce0c20ae0a2, 0x3801e0f903203e0ff052, 0x2602c0f20330fa021, 0x1001e0f30310f70c302c, 0xec0ce02d0c202f0ee0cc0e20a2, 0xf8e0e40ed]))))

private def clauseTable82 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3703302b, 0xe00d40ca02001400a, 0x2e7031008, 0xd800c0c80cc, 0x2602c00c0f7, 0x1001e0e40f602603d0e20ec0380fc0520c20d2100028, 0xee0e50c90290270f010002f])
    (.leaf [0xaf0a902f029, 0xd20c80c60b20a80a6, 0xcadcae0d2014, 0xea0f81000bd0b1, 0x1001e0410d2031, 0x16014054056, 0xee02a0f90f00c7]))
    (.fork (.leaf [0xdd0cf0c7, 0x7c07606c05c05604c, 0x503504042008, 0xd920ccd91, 0x2602c0100410e7, 0x1001e0f30fc0f5, 0xe402b0ea03102902502d0cc0d00ce0aa0e8])
    (.leaf [0xfb0f105b051, 0xf60ee0d60ce01600e, 0xf15f160060e2, 0x2602c0f80ef0f4fab0f601a0eb00a0330280f0, 0x1001e0f30e50330d20260e9031, 0x2d02e0fa0ee0f202b, 0xf002a0d40ea0e10d00e9])))
    (.fork (.fork (.leaf [0x7f07b077, 0x8006c06604002c026, 0x38103100d382, 0x85083, 0x2602c030, 0xe40f60270f40a30e3015, 0xc704c0d9048])
    (.leaf [0xb70ab05704b, 0xfe0f40ea0de0d40ca, 0xe470f100be48, 0x3400a0eb0ed0f501402a04d, 0x1001e0410f70f3, 0x1e1000f20e50330d30410f70e7, 0xfa8]))
    (.fork (.leaf [0x95083015003, 0xb00ae0a209008e082, 0xabfac00060b0, 0x2b33c, 0x1001e0d202d00c0ec03f0f00d0, 0x1001e0ea0381000e5, 0x2a0f90260f70e50c902e0f40160cd0d203c0cf0c3])
    (.leaf [0xef0e708f087, 0xd40ca0b40aa09408a, 0x360550100e603001402e0f70e9049, 0x2c0f20f90f70ee00c0290240330410fc00a01f0fa0d30e4, 0xe20ec0270290310ca0c60c40c80ce0f0, 0x1e0ec0270150f30fc02a, 0x2c37b]))))
    (.fork (.fork (.fork (.leaf [0x5d05504f, 0x5404a04403402a024, 0x333334040018, 0xf80380f2032, 0xfc0e20e00f1d360da0dc0cdcbd1000c2, 0xf30e40f60270d30fc0f5028, 0x140e50c90100280ea1010260e00c3])
    (.leaf [0xdb0c903b029, 0xf80ea0e80b80aa0a8, 0xc7003d50, 0x340e80100ea0f90f302a00c0240e6, 0x1001e0d203000d0270d0, 0x1e010027100032, 0xee02a0cc0c90ce0c20d60fe0c4]))
    (.fork (.leaf [0x1010f10e9, 0x8a08808406a068064, 0x5ef0510055f0, 0xcdcba, 0x2601001e0410310f70fc0d20ea0f300d0e90d1, 0xe00f100f1010f90cc06000d01704c05a0420d80d604a0ce091, 0xe50e60e00d20c6])
    (.leaf [0xdd0d907d079, 0x76074056054036034, 0xfabfac0060ec, 0x2602c0f20f60ee, 0x1001e0f30e50310f70f900d, 0xae0adf, 0xe20290270c202b])))
    (.fork (.fork (.leaf [0xbf0ad0a5, 0xf80ec0e803802c028, 0x43943a02e010, 0x57a048579, 0x2602c0fc0d20150fa, 0x1001e0f30fc0260d10f70d201bc260c3, 0xee0e40f60e202602803c1000ea0f80fa03a0173730c70c9])
    (.leaf [0xd50cd05504d, 0xfa0e603a02601a006, 0xe9de9e0060e4, 0x2602c0f20f80ee0ea031100039, 0x1001e0e21000ec0ea0d202d0fc0520fa0ee0450310380f005801701500f, 0x1e1000270e403002e00f3090e9, 0xf10ea0cd03802a3070300da0c90c40e00c601600f00a]))
    (.fork (.leaf [0x99083039023, 0xda0c60c409a086084, 0xc4d0c900fc4e, 0x270f60f902a02c03c0f10510400530f3, 0x1001e0d202402803c0260fd0f300d0da0f9, 0x1001e0260ee00c0d20c302e0e5, 0xee0f90270e50c90330eadab0100e002d0d20f5])
    (.leaf [0x4003402a02001400a, 0xf80ec0d80cc0b80ac, 0x2705400a02a0240f701e0e904a, 0x2c03602000c03c03f0d20e00df015016, 0xe41000ea0e20c20fc02d02f02b0d30e90ec, 0x1e0eb0c90e5, 0xf5]))))

private def clauseTable83 : Words :=
  .fork (clauseTable81)
    (clauseTable82)

private def clauseTable84 : Words :=
  .fork (clauseTable80)
    (clauseTable83)

private def clauseTable85 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x1b01700b, 0x5e04a04801e00a008, 0x13f011005140, 0xe60c60e80c8, 0x2c0f300c0290240f702004100a0fc0fe0fa01f0f40d20e0, 0xe41000ea0e20c20270f402b00d0ca0c40cc0c80fa0e600b0210c6, 0x1e0ee0c90140f00f3, 0xb1])
    (.leaf [0x9308d03302d, 0xde0d40ca09e09408a, 0xc6d0c9010, 0x340f90100f30140300fd, 0x1001e0410d20310fc0f30f900d02c01b, 0x1001e0311000fa0ee0c3, 0xee02a0f90f10eb024]))
    (.fork (.leaf [0xb70b30ab, 0x7006c06205004c042, 0x48d48e02e00a, 0xeee62e61, 0x3602c04003805304c058, 0x1001e0f30fc0f50f70d302400d0c3, 0xe40f10e20f90250300100530c70c20ea0c80e80ed1010f3])
    (.leaf [0xdf0db05f05b, 0xf40f0034030014010, 0xeb30f901c, 0x2602c0f20f80ee0ea031, 0x400e50e21000ec0330ea0d30380fa0fc, 0x1e1000270290e40320eb0e2, 0xe20cb0290ea0c20e4027])))
    (.fork (.fork (.leaf [0x81073065, 0x6005404a04003402a, 0x34f03b016, 0xf20f00100ee00e, 0x2602c0300fc0110240f704102901b, 0x1001e0e40f60270fc0ec0ca0d40d002902d02f0c80c70cc0e80d80a3, 0xfe0c802d0410e20f002803303100a])
    (.leaf [0xe10d3041033, 0xfe0ea0e20de0ca0c2, 0xdb50d100fdb6, 0x2702f0f00a20c60e60ce0c20d00b0, 0x1001e0d20300f202603c0f7, 0x1e1000270f20fa0d30330140e20e60d102a, 0xee0c70f00e20e5]))
    (.fork (.leaf [0x1010fd0f3, 0xba0ae0a407a06e064, 0x73b73c00606c, 0x4a9049, 0x54030026050046, 0xe40fd1000ea0f402b02700d0e20c70dc0d60cc0f802100e0150fe, 0x2a0f90260f70e50c90fc02e0f50e00d203c0160280eb])
    (.leaf [0xfb0eb07b06b, 0xa009a08007a06005a, 0xfcbfcc0e4008, 0x1000e20fa02000a03301404102b0d3, 0x100e21000ec02d02b0ea0210dc0d60c400d0d00ce0d4, 0x1e1000c90d20280ec0fc, 0xe202d0c20cd0e80ea]))))
    (.fork (.fork (.fork (.leaf [0x57047043, 0xfe0ea0e801e00a008, 0x30902500c, 0xf800a0e80ea, 0xd20c901000e0e1, 0x310d20fc0e203d0fa0c20d1, 0xee0fe0e20f00e000f0fc0c20ce0ca0a2])
    (.leaf [0xc10b1041031, 0xd60d00ce0b60b00ae, 0xcd30d901c, 0xfa03c0fe01e03f01a0fc0dc01c, 0x1001e0410d20f30f70fc028026, 0x2405302a054044, 0xee0f80eb0f00c90e20c602e031]))
    (.fork (.leaf [0xdd0d50cf, 0x8a08808404a048044, 0x53f04b008, 0xe5f12, 0x2601001e0410310f70fc0d20ea01b1000f9, 0x1001e0f30fc0d200d0f90ca0dd, 0xee02a0f90260f60e50eb02e0390fc0c7])
    (.leaf [0xd90c3079063, 0x80062060042040022, 0xf710ed008, 0x2601e0100e70140240eb02a040054, 0x1001e0f30e50330d20f5, 0x1e10002803c00e0c90f90f30cf, 0xe20290cc0ea0270fc])))
    (.fork (.fork (.leaf [0x9b091089, 0x7a07206e03a03202e, 0x3a302d0113a4, 0x5f104e5f2, 0x2602c0fc0d20f703c0e90140d60d40420d003a0cb0e0, 0x1001e0e40310f60270d30fc0f40d00c70ec, 0x140e40270290320c80d904002b0f20f60d30f5])
    (.leaf [0xbf0b705f057, 0x52048032028012008, 0xe710f5016, 0x2602c0f20f81000ee0ea0f10310f5021029, 0x1001e0410f7, 0x1e0270f303002402c0f70e90f1054, 0xe20e40cc0ea02e02602b0320160fc0fa03d0e80c6]))
    (.fork (.leaf [0xa1097021017, 0xba0b20a609a092086, 0xb1b0a5008, 0x5501e01403f0f60250e40fe0f40530570d3, 0x240280260eb0440e7048, 0x1001e0ea10002b0fa0ee0c3, 0xf90f50e90f3055])
    (.leaf [0xff0ef09f08f, 0xd80d60b80b6098096, 0xee0f80f60f00e40d60ce, 0xe20fe0fc0ea0d30de0c2, 0x1001e0f30e50f70c302c0a40ad, 0x1e0eb0ec0c90e00f3, 0x2937902c]))))

private def clauseTable86 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x41031029, 0xde0ca0c801e00a008, 0x2c50250052c6, 0x6002000c04c046, 0xea1000310400f803d, 0x1001e0f30310260ea, 0xe90f50520f9055])
    (.leaf [0xbf0a503f025, 0xce0ca0c40ae0aa0a4, 0xca3ca40c800a, 0xf0e60f41000ec020, 0x1001e0410d20310f30f70e9, 0xed0300540240f70eb00c02004b, 0xee0f903802e0c80eb0f10320300100c70c20e20fe]))
    (.fork (.leaf [0xdf0cd0c5, 0x78072068058052048, 0x4e94ea04400c, 0xc7d8dd8e, 0x311000ea0c90e802b0f80d1, 0x1e0e40fc0ec0e20270d00d30c60f70ea0c20fa, 0xf70f901a0ff])
    (.leaf [0xf50ed05504d, 0x1000ea0e00ca02000a, 0xedd0ef00a, 0xf80f201e0c80d2, 0xe21000c90fa0ce0d1, 0xf60ec0fc0e20cd0a40b40aa0d3, 0xe20cb0c20ea027])))
    (.fork (.fork (.leaf [0x7b079071, 0x7606e06403602e024, 0x37b37c00602c, 0xcac64c63, 0x1e0fc0100150c200e0e20d40ca0dc0c40e70ea0e10d60e800b0c9, 0x1001e0e40310f60270d30fc0f40d00c60ec0c40a3, 0xee0140e5])
    (.leaf [0xb10a9051049, 0xf80ea0e80d80ca0c8, 0xe33e34100014, 0x2602c0f20f800c0100ea, 0xd31000ea0e20ec0c20e0, 0x1e1000270f20e40ee0fa0d3025, 0x150270a40b40a6083]))
    (.fork (.leaf [0x7b07501b015, 0xbe0b20b007e072070, 0xa850af009a86, 0xadada, 0xea0240f302a0ef0ed, 0xe40fa0290c805b04b0ca0c40da0a3, 0xee02a0f90260e50c90fc02e0f5033016])
    (.leaf [0xf90e3099083, 0xe00c60c00a60a0086, 0x5505f0100e60c601401a0380320f9, 0x2602c0f20ee0330fa01e0d3, 0xe20ec0310250a200d0f00a5, 0x1e0eb0ec0270140f302a, 0x260f40e40e6]))))
    (.fork (.fork (.fork (.leaf [0x5705304b, 0x6005a04204003a022, 0x32b32c024010, 0xf80e80d80c8, 0x2602c0300d20fc011029041, 0x1e0e40310f60270fc0e00f50ec0e20ca0d40d10290250c20c6, 0x140c90e00d90c3])
    (.leaf [0xd70c7037027, 0xf20e80e60b20a80a6, 0xc3003d14, 0x2702d02b0d00b00a60ac0cb, 0x100c903001402e02403a0d1044049, 0xfc0fa0e40ee0c202903f00f03b0e20c800b0f60fe0170de0ca01d, 0xee02a0c70cd]))
    (.fork (.leaf [0xfd0ef0e7, 0x96094090056054050, 0x58d05f01b58e, 0xcdd0c7, 0x2601001e0410310f70fc0d20ea0f300d0f90f5, 0x1e0e40fc0f40c70c20f60e002903f0de00f0ea0e80fa00d03c0ca01a00b0170a20cc0590550d40d60d80da01c, 0xee0f90260f60e50ea02e0fc0c70380de0410450e7])
    (.leaf [0xe10d1081071, 0x7806e05804e03802e, 0xf950f100e, 0x2602c0f900c0100e90f102a03801a0540c90cb0db0df0c7049, 0x1e0400e21000ec03a0ea0f90f00fe00d0fc01d0a20c10f5, 0x1110002d02e0e50e20eb0e80f30140410e703903304903f0550c901d0450f9, 0xe20290ea0c2])))
    (.fork (.fork (.leaf [0xb70a70a3, 0x1000ec0e604002c026, 0x42f430006030, 0xeda0e8ed9, 0x310fc0c903d01c01a0fa0d1, 0x100e40fd0ea0f402b02d02f0a40a60a80140b50ad, 0xee0140f00f6])
    (.leaf [0xcd0cb04d04b, 0x5c05a03c03a01c01a, 0xe8fe900fa016, 0x2602c0f20f80ee0ea03110001a01c, 0x1001e0e21000ec0d202602a0fc0520e90fa0560ee05404503103900f0fe014, 0x1e1000270ee0320e90fa, 0xe20f103c02903a02f0ca0ce0c40b00c20e80d000b0fc0fa]))
    (.fork (.leaf [0xbf0b701f017, 0xd00ce0c209008e082, 0xc47c480d0008, 0x380140c603f0fc05804005303b0e201a0d30fe020, 0x1001e0410d202802d0f60e50ec1000e80e701d0d0, 0x1001e0310260fa0ee00d0c3, 0xee02a0f90e50c90330fc0eb])
    (.leaf [0x3e02a02801e00a008, 0xfe0e80de0c80be0a8, 0x360ee05402a02e03403004b0f90f70240f1, 0x2602c0f20330fa0e70e40f5, 0xf30e40310f70270fc028, 0x1e0ec0e403803c028, 0xb00a202f0d00c20cc0ce]))))

private def clauseTable87 : Words :=
  .fork (clauseTable85)
    (clauseTable86)

private def clauseTable88 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3f02d025, 0x5805204e01801200e, 0x1d71d80e6026, 0x10026032030, 0x2602c00c0f7020, 0x100e41000ea0270fd0f402b02d02f0dc0cb0cc0d60d00ce0e00a30d4, 0x21, 0xc8])
    (.leaf [0x9b09903b039, 0xde0ca0c20be0aa0a2, 0xc8bc8c0c4010, 0xfc0f01000e20c20e00d00dc0a2, 0x1001e0410d20310fc0f30f7, 0x2402e05604404e, 0xee02e0c903202901c0fc0fa0e20f50cc0dc]))
    (.fork (.leaf [0xc10bd0b3, 0x7606e06405604e044, 0x4cb4cc04e00c, 0x41102e, 0x2602c0100f70e9041, 0x100400e40300fc0ec0e20d10c60d40ca0ea00f0fa0540d60c40c80a20ee10000d, 0xee0140f60e20f90c90c7])
    (.leaf [0xfd0e705d047, 0xec0e60cc0c600c006, 0xec5ec60e2010, 0x2602c0f20f80ee0310f00f6, 0x1001e033054052061, 0x1e100027, 0xe20ea0c20e502a02d0fc0cd0d20e9])))
    (.fork (.fork (.leaf [0x81077069, 0x7006c06203002c022, 0x36503100e, 0xc4daedad, 0x2602c0300fc011024, 0xe40f60fc03a03c00b0ab0a60fa0e60a4, 0xee0140e50f00110e20d2])
    (.leaf [0xb50a3055043, 0xee0ea0e40ce0ca0c4, 0xe25e260060e2, 0x2602c0f20f800c0100f4, 0x1e0100410d2, 0x111000270f20e90e40fa0d20c90ee0f00330eb0fc, 0xee0c70e20c40f900a]))
    (.fork (.leaf [0x7b06901b009, 0xbc0ac0a807c06c068, 0x9cd0870059ce, 0x2f378, 0xee02b0240f90270fa05402e049061, 0xf202d0330ee0d202f0ce0ad, 0xee02a0f90260e50c90fc0f503303d0160ce0f3])
    (.leaf [0x1010f3081073, 0xde0c20be0a209e082, 0x2c4, 0xf20ee1000e20fa0d20df0c20da, 0x101000ec0270d302d02f0f60ea0c60d40d60c40c80c100d0f80a40b60fc, 0x1e1000ec, 0x2a0ec02e038047]))))
    (.fork (.fork (.fork (.leaf [0x5d04f047, 0xf80f20ee01801200e, 0x31f031005320, 0xd802000c0e00cc, 0x260f30300c90f703601000e0d10cf0f50e7049, 0x1001e0e40310f60270fc0f40c200f0d00df0d80c70ec, 0xf30f70d60d40f50b60b4093])
    (.leaf [0xc10bf04103f, 0xfc0fa0e20bc0ba0a2, 0xce90dd014, 0x340200f900c0400e7014053060, 0x100c90300140d10d5049, 0x1e010031, 0xee02a0f002e0c7]))
    (.fork (.leaf [0xf70e70e3, 0xa009a08606005a046, 0x57704b005578, 0xc7d50, 0x2601001e03102803c0f70d20e90f20160ee02103b, 0x300f40ea02500f02a30700a, 0xee02a0f90260f60e50eb02e0c70cf])
    (.leaf [0xe10c9081069, 0x78068058048038028, 0xf7f0fb016, 0x2602c0f90f60ee01e0e900a020033014, 0x1001e0f30e50d203c0310ea0f9, 0x2d0f30e70330d204e0420d40520f90f50d80de05004c0b20b80be0460b4090, 0xe20290ea0c202702b0fc0d00d20e4])))
    (.fork (.fork (.leaf [0x9f09b08d, 0xfe0fc0e203e03c022, 0x3e3041014, 0x170b70a3, 0xd0310d21000330410fa0d60420e00da01b0390d804c06004a01702b03f0cc0c40a3, 0x1001e0fd1000ea0f40ca0c80c20dc0a20bd0aa0a50de, 0x4405604a05a08e08404e])
    (.leaf [0xd30c5053045, 0x5604e03602e01600e, 0xe830e900be84, 0x2602c0f20f81000ee0ea0f1031029, 0xd30e40290e80ca0ea0c3, 0x1110002702b0ea0e60e0, 0xe20f102702b0c60c9]))
    (.fork (.leaf [0xb10ab01100b, 0xbc0b60ac09c09608c, 0xbebbec0060ac, 0xf0270ee01e02b0c603f0d30ea1000e20fa0fc0fe02903b0c80e00210de, 0x1e0410c90e20f30ec1000e90e001b03ff720de0f40fe0dd0eb00f0cf, 0x290330c3, 0xee02a0f90260c9])
    (.leaf [0xfb0f909b099, 0xea0e40ca0c40aa0a4, 0x5500c04801c053, 0x260f90240300f40e6, 0x1001e0f30310f70c30fc0d20260a3, 0x28025, 0xe3ea20e40ed]))))

private def clauseTable89 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3d03502f, 0xd80d20ce01801200e, 0x2eb2ec02e00c, 0xf20e60e8, 0x2602c00c0fc0d20e70f9, 0xe40f60270fc0ec0ea028, 0xee0fe0c90e20f00f60d20cdd510db])
    (.leaf [0xb30ab03302b, 0xd80ca0c80b80aa0a8, 0xcc10c300a, 0x270fc0fa0e402403102b, 0x1001e0d20300f30f70fc0f902800c02703c0e5, 0x300f602c0ec0f0, 0xcd0280d3026]))
    (.fork (.leaf [0xe10d10c9, 0x76074070056054050, 0x50b045010, 0xd345346, 0x2601001e0c900c0d10cf01602e052, 0x1001e0f30fc0d20c6, 0xee0f90260f60e502e0fa0c70390f200a0160cd])
    (.leaf [0xfb0f505b055, 0xfa0f20da0d201a012, 0xf1d0e900e, 0x1e0f41000e20fa00b0ea0d30fc0fe0e4033, 0x1001e0f30e50330d2026039, 0x1e1000eb0e9029, 0x280cd0c90260e502e03a0100f901d0cf0c5039040])))
    (.fork (.fork (.leaf [0x9308d085, 0x7806c06803802c028, 0x31003396, 0xb362361, 0xd0fc0e201501d0ec0b5, 0x100e00d00c60ec0cc0e90e6, 0xee0e40f002d0410e20310ea02f0fa00f0170d30c20cc0e001d0f6100])
    (.leaf [0xb50af05504f, 0xf60f00ee0d60d00ce, 0xe63e640e2008, 0x2602c0f20f800c100, 0x1001e0410f700d033, 0x1e0270f20e50ee0fa03a032, 0xe20f10cc0ea03a0c20ca0400c90d00100e9]))
    (.fork (.leaf [0x9b08901b009, 0xba0a60a409a086084, 0xadf0ab008, 0x37027, 0x1001e0d20fc0f60e20ec1000f90fe0f401500d, 0x1001e0ea03110002b0ee, 0x2402e0cd0cf03a0fb0440ed04d])
    (.leaf [0xf70e9097089, 0xe00cc0c00ac0a008c, 0x4805f052, 0xf20f70e20ee00c0290200410fc0fa0d20f00fe0e8, 0x1001e0e21000ec0270d303102d02f0f60eb0fc0c20c90d00170a3, 0xec02702b02d0310f00e60ab, 0xe20d1]))))
    (.fork (.fork (.fork (.leaf [0x6105d053, 0x5004c04603002c026, 0x34134202c008, 0x4c04602c02600c, 0x2602c0300fc0110240c90f7041029, 0xe00ca0ce0d801d00a, 0x14010029026])
    (.leaf [0xcf0cd02f02d, 0xfe0f40ea0be0b40aa, 0xcb003d8c, 0xf0270e80100c602c03c0f30f801e01401a0f70e70ec, 0x1001e0410d20f300d, 0x100f20fc0e9f6d02402d03302a100e660d30e4, 0xee02e0fa0e4026]))
    (.fork (.leaf [0xf70f30eb, 0xbc0ac0a207c06c062, 0x62d62e006044, 0x39025, 0x2a02404a044054, 0x1e0f30f40100d20f7, 0xee0260f602f0e20fa0400f00c90cd])
    (.leaf [0xff0e507f065, 0x7e07c05e05c03e03c, 0xfb10f100dfb2, 0x2000a0fc0fa0e201a0d30e00c20da, 0xe202702b0ea0c60c40c80a20c10a40fe0b7, 0xa00e00d01a0c90c20d20d9cbb0d1, 0xe202902702b])))
    (.fork (.fork (.leaf [0xbd0af0a7, 0x1000f80ea04003802a, 0x44703901e, 0x4c304d4c4, 0x2602c0fc0f70e901403d, 0x1001e0300fc0f50ec0260c60d2052, 0xee0140f60e20f902501a0c90c70ec02d1000e0])
    (.leaf [0xdb0d105b051, 0xee0ea02e02a00e00a, 0xea30e900dea4, 0x2602c0f20f80ee0ea031010029, 0x1001e0f30e50330f70d2026, 0x111000e403102b02d02f0f40f60ec0fc0e60a20c20d00ce0f00fe0d3, 0xe20f102b]))
    (.fork (.leaf [0x8f08702f027, 0xdc0d60c409c096084, 0xc59c5a0dc01a, 0x291000e20d30e40fa03b0a40ba0c9, 0xfd1000e50e20ec0e90210fa01500f0170b501b, 0x1001e0311000260fa0ee0d2, 0x270fe0f00e20330e00fd0e60110410c20f703f0eb])
    (.leaf [0x3803202e01801200e, 0xf20f00d20d00b20b0, 0x3803602e01600e, 0x260f20f90f70ef0320fa021, 0x270290c60cc0c80ac0a3, 0x1e0eb, 0x26]))))

private def clauseTable90 : Words :=
  .fork (clauseTable88)
    (clauseTable89)

private def clauseTable91 : Words :=
  .fork (clauseTable87)
    (clauseTable90)

private def clauseTable92 : Words :=
  .fork (clauseTable84)
    (clauseTable91)

private def clauseTable93 : Words :=
  .fork (clauseTable77)
    (clauseTable92)

private def clauseTable94 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x17009003, 0x4c04804600c008006, 0xf60f40d60d40b60b4, 0xfa0f201a0ee00e, 0x2c0f300c0290240f702004100a0fc0fa03c01f0f40d20e0, 0xe40ea0fc0290dc0e80c401d00b0a3, 0x1e0e50e20c902b033014, 0xeb])
    (.leaf [0x91089031029, 0xd20d00c6092090086, 0xc650cf009c66, 0xf0ee1000ea0e200d0210df0d00cc0c20dc0c00a2, 0x3c0260fd0ea0e20ec0f80e90210f601a03a0150e70a20490b500f, 0x1001e1000260ef, 0xee03837c02e0fe0f00e20c80330fc]))
    (.fork (.leaf [0xc10af0a9, 0xf60f00ee03603002e, 0x46902900546a, 0xdcc0ccdcb, 0x2602c0fc0f7, 0x1001e0f30fc0f50260d10f7, 0x3802503f])
    (.leaf [0xe10d3061053, 0xf60ec03602c01600c, 0xea70e7011ea8, 0x2601e0140100ff0e701c0c90d10fd054, 0x1001e0f30e50240d20270e90560300f5, 0x1e1000270290e40310f40ea01a0f60530e20ac0c8, 0xe20f10c2])))
    (.fork (.fork (.leaf [0x79065063, 0x6005a04604003a026, 0x34534602200c, 0x58060038020040, 0xd30fc0110f601a0c20da0e20f10f9, 0x1001e0e40310f60270d30fc0f50ec0e20d00290250c9, 0xee0140e50260f3])
    (.leaf [0xdd0cf03d02f, 0x1000f80ec0c00b80ac, 0xcd003daa, 0xf0270e80100c602c03c0f30f901e01401a0f6, 0x100d20c90300f60270e50e21000ec0f50d10f9, 0x1e010100, 0xee02e0f10e4]))
    (.fork (.leaf [0xfb0f50ed, 0xc00ba0a208007a062, 0x650036a2, 0xc5c42, 0x46024026044054, 0xe41000ea0f402b02700d0f70e20c60f80210ca0c20dc0c40cc0e6, 0xee0260f60fa0fc0400f10e00d20ce0cd01c01a])
    (.leaf [0xfd0e707d067, 0x96084076064056044, 0xfb9fba0fc014, 0x2c0f90330f504002a0380530ed04a, 0x1e0e20ec03c03e0210a20c10fa0fc0fe, 0x1e1000eb0c90d2, 0xe20290c20d20de]))))
    (.fork (.fork (.fork (.leaf [0x3d035033, 0xec0e80e600c008006, 0x2f3041014, 0x5800c04c048, 0xe70100e901e0ff0f1052, 0xec0e202502d0c20df1000c5, 0xee0140e50c90280eb1000f3])
    (.leaf [0xb50ad03502d, 0xde0dc0c80be0bc0a8, 0xcc50d100e, 0xf0380ef0f70e80100c602c03c0f801a0300f5, 0x1001e0410d20f30f70fc0f9026, 0x5602e03804e058, 0xee0eb0f00c902f0260e90e4]))
    (.fork (.leaf [0xdb0d10cb, 0xa008c08206004c042, 0x51f520006050, 0xa1085021, 0x2601001e0410310f70fc0d20ea01b1000f90f50e70f30d1, 0x1001e0f30fc0d2100, 0xee0f602e0ec0fc016])
    (.leaf [0xfd0f905d059, 0xfc0f60dc0d601c016, 0xf370f100bf38, 0xf60ee00d0fc0e210000f0ea03d02f0210c20dc0cc0d60d00ce, 0x1001e0e20ec0f60d20270fc0ee0fa0f003100b02d01c, 0xa0260eb0280e7048, 0xcb0280cd0eb0f90e80e702d0c901d02601001a0cf038])))
    (.fork (.fork (.leaf [0xa109f085, 0x7e07406a03e03402a, 0x39d02f00a, 0xf8e0e4f8d, 0x2602c0fc0d20f7041015, 0x1001e0e40f40d00c40de0a30d4, 0xee0e402d0410310ea02f0fa0c20cc0e00a20b1])
    (.leaf [0xbd0b105d051, 0xfe0f40f00de0d40d0, 0xe67e680ea00c, 0x1e1000140fa0e203101001c0c20390c80cf0d9, 0x1001e0410f700d0ea, 0xa0e90ef0f90e20f700c0e7, 0xcc03802a0c6]))
    (.fork (.leaf [0x9d08b01d00b, 0xba0ae0a409a08e084, 0xaf003af8, 0xf0ee00d0f60170e40ec0d60cc0a3, 0x1001e0d202402803c0260f60e50f300d05401b, 0x1001e0ea031100, 0xee02a0f90260e50c90fc02e033])
    (.leaf [0xf70eb09708b, 0xd20d00b20b0092090, 0xf0270ee0553200100e60c60f901401e01a032, 0xe20fc0fe0f40ea0d30c20d40de, 0xe20ec02903102d02b0ca0c20c40ce00d0c80a20f0, 0x1e0383030f00ee02a, 0xc3c620c7]))))

private def clauseTable95 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3702b027, 0xcc0c80c600c008006, 0x1db1dc0ea02a, 0x2003a02604001a, 0x260f300c0f701e03100b0fc0f90e70d30fa0dc0d60c2, 0x1e0400e40310f70ea0e20c20270fd0f402d02f0d30cb00d0c80c4, 0xee0140c900a0280e20eb0260f00f20f60fe1000f50d2])
    (.leaf [0xa70a3027023, 0xda0ce0c20ba0ae0a2, 0xc95c960d201a, 0x380eb01e0f30200e800a0f00f901403203e05f0310611000c6, 0x1001e0410d20310fc0f70e5, 0x54030056050, 0xee0f902702e0c90320f10e20ea01003e0e60cc0c7]))
    (.fork (.leaf [0xd30c50c3, 0x72068066052048046, 0x4d3061014, 0xcec82c81, 0x3602c0f30fd01003c0e70f10ed0fb05605b, 0x1001e0f30fc0f50d10c6024, 0x140e40f60fc0c80c6])
    (.leaf [0xfb0e905b049, 0xea0e80ca0c800a008, 0xecdece0f4018, 0x2602c0f20f80ee0310f0, 0x1001e0f30e50c90f40140550f0045, 0x1e1000e40eb0fa0fe00c0390c8, 0xe20c20eb0cc0ec])))
    (.fork (.fork (.leaf [0x7d07306b, 0x7c07a06203c03a022, 0x36b03b014, 0xa2a65a66, 0xfc0c20ea0e20dc0ca00b01d0a2, 0x3102502902b0d1091, 0xee0140e50f00110e20c3])
    (.leaf [0xb90a5059045, 0xfc0fa0e40dc0da0c4, 0xe29e2a0e600a, 0x260e903403a0400f501c02a10103c04d01a049, 0x2402a0e90ede240e40ef, 0x1e1000270f20e40ee0fa0f1, 0xee0c70e2]))
    (.fork (.leaf [0x7d06b01d00b, 0xc00b80aa08007806a, 0xa65a660060a2, 0xc5d32, 0x360f30241010f4, 0xea0310ee0cc0e402f00b00d03d0d00c60a40bd, 0xe50d20f30da0c40a40b20ba09a])
    (.leaf [0x1010f7081077, 0xd40c40b40a4094084, 0x19, 0x1e1000e20fa02000a0410fc0290fe0ea03b03f0e40da0d3, 0x100400e50e21000ec0380d302d02f02b0f60ea0dc0d60c400d0d00ce0a3, 0x1e0eb0ec0c90e00260140f30e2, 0xcc0cbf]))))
    (.fork (.fork (.fork (.leaf [0x6104f049, 0x4e04a04202e02a022, 0x32502d00b326, 0x3802e00a02a00e, 0x2602c0300c90f70100d10cf0c5028041, 0xf30e40f60270d30fc0f50d1028, 0xee0140e50c90280260f30f90e70d20f700f0d60ce0d00d80ca02e0de03a])
    (.leaf [0xd70c3037023, 0xea0e80e40aa0a80a4, 0xcfbcfc0c4008, 0xf60f40170e40150a3, 0x1001e0d21000ea0e20f40ec0520fa00e, 0x1e0100271000d30ec0ef, 0xee0f002f02d010033cdc0f20e20fa0c9]))
    (.fork (.leaf [0xf90f50e3, 0x9e09208805e052048, 0x57d57e04e00a, 0xebf6c, 0xfc0e200d0ec00f01d0a20af, 0x1001e0f30fc0c60ea, 0x1502a0f90260f60e50eb03e0fc0e70170c90cd0c701c0310f405a0c20a303a])
    (.leaf [0xd30cd07306d, 0x7e06a05e04a03e02a, 0xed003f8a, 0x260f90e900a02002400e01a0fb0e503a03c02e0cb1010c7049, 0x1001e0f30e50d202b0310f7, 0xd40de0a40a60be09408408f0b4, 0xc40da0ce0fc0ec0a40a80bc])))
    (.fork (.fork (.leaf [0xa109d091, 0xee0ea0e402e02a024, 0x40f031005410, 0xf4f9af99, 0x2602c0100e90140520d00d4046, 0x1e0e40fd1000ea0f402b02d02f03e0c60cc0e000d0ad, 0x140380e30eb03a0400320d90c70f3])
    (.leaf [0xd70c7057047, 0x5e05003e03001e010, 0xe870e500fe88, 0xf81000ea011, 0x1001e0410f310000d, 0x1e1000270ee0e40320e900d0e2, 0xe20e402702b0ce0c40c20d60e80c90f900f0e10fc0590500f5]))
    (.fork (.leaf [0xbb0ad01b00d, 0xb80b60ae09809608e, 0xc290c9009c2a, 0x5501e01c00c048, 0x2402803c0260e901a01c0fb02e03a044, 0xfa1000e20ee0fc0a20ba, 0x2a0270e50f00e20c90330fc0eb0ee0cd016])
    (.leaf [0x2c02802600c008006, 0xe80e60c80c60a80a6, 0x3800a0f80f20f71000c6020, 0x2602c0f20330fa0d30e7, 0xe40ea02d02f02b00d0ee0ad, 0x1e0d30f30fc0d90dd00e026, 0xfc0ec01c]))))

private def clauseTable96 : Words :=
  .fork (clauseTable94)
    (clauseTable95)

private def clauseTable97 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x33025023, 0x5804e04a01800e00a, 0x1b91ba006008, 0x1a0c60d20da, 0x2c00c0290ea1000e202004100a0fc0fe0fa01f0ec0d2, 0x1001e0f30310f70c90ec0f80e9, 0x1e0ee0c90f0, 0xfc])
    (.leaf [0x9b09103b031, 0xe00d80cc0a009808c, 0xc83c840c2008, 0x270c60290c80c40a3, 0x1001e0410d20310fc0f30f900d, 0x1001e0310fa0d2100, 0xf902e03005304c0e7]))
    (.fork (.leaf [0xbb0b50ad, 0x7c07a06205c05a042, 0x450034c2, 0xcdd34d33, 0xfc0d30ec0e203d0fa0fe033, 0x1001e0300ec0c60f70d30320c80e902c0540f905100c, 0xe30f901700f05c0d80d60ce01d044056083])
    (.leaf [0xed0e504d045, 0xf60f4036034016014, 0xebdebe0e6008, 0x1e0140330fa1000fc0e200a0ec0410d3, 0x100e10e80f00e60c6, 0x1e1000270290320eb030, 0xe20cb0290c2f1302b027])))
    (.fork (.fork (.leaf [0x7f06f067, 0x5205004e03203002e, 0x35d35e006024, 0xc60e60f00100d0, 0x1e0d300a01403203b05804b0db0cb, 0xe40f602702902f0ca0c40c80c60ee0c10a4, 0xee01403802a0100f002e0fd])
    (.leaf [0xe10d7041037, 0xfa0ee0e20da0ce0c2, 0xdcd0c7009dce, 0xf202401001e0ed0e5, 0x1001e0410d20e50f7, 0x1e1000270f20e40300d30ee, 0xee0c70f00f40c40db0d4011]))
    (.fork (.leaf [0x65063005003, 0xb00ac0a607006c066, 0x65003792, 0xe9f0eb, 0xea02402a0e40f4, 0x1001e0f30a20e0, 0xee0e20fe0f00fc0fa0e000b0ec10000f0d80ca01b0a2])
    (.leaf [0xf50ef07506f, 0xb80b6098096078076, 0xfd10e300e, 0x2c01e1000e20fa02000a0330280e50140410fc0540470d3, 0xdc0d60c40c80c10a40bc, 0x1e0d302802a0cb048, 0xe20c20cc0eb]))))
    (.fork (.fork (.fork (.leaf [0x59055043, 0xf80ee0ea01800e00a, 0x30d029010, 0xf20fa0e601a, 0xea10003301103d, 0xe403102502b0ca0ea0c40b1, 0xe50f90e70520cd0160c5045])
    (.leaf [0xbb0b503b035, 0xde0d40d00be0b40b0, 0xcddcde0c6008, 0x380f903a03201a0fb052, 0x1001e0410d20f30f70fc, 0xfc1000c202d02f0ee0e20ec0ce0a2, 0xee02a0eb0f00c70e2]))
    (.fork (.leaf [0xdd0d50d3, 0x96094084056054044, 0x4f003558, 0xafbe8, 0x2601001e0410310f70fc0d20ea01b1000f50f3, 0x1001e0f30fc0d2, 0xee02a0f90260f60e50eb02e039])
    (.leaf [0xcb0c706b067, 0x7a06405a04403a024, 0xf75f760e200c, 0xf20f90ee00d010015, 0xf30e50240280fd03c03a053, 0x1e1000eb0140e70290f9, 0xe20290cc])))
    (.fork (.fork (.leaf [0x9b08d08b, 0xfe0ea0e203e02a022, 0x250033d2, 0x3831030f, 0x2602c0f702803c0e901400f0df0c701a03e, 0xe40ea02b02502d0ca0c40ad, 0x10014046050])
    (.leaf [0xc10bf06105f, 0x5804a03802a01800a, 0xe790fd01e, 0x2602c0e901e1000ee0140ea0f10f501003400a0400d30c202a0c9, 0xf60e50ec03803603002c, 0x1e1000f30ee0300e202402802c0f703c0f00e90c9014, 0xf10eb0e8]))
    (.fork (.leaf [0xb70a3017003, 0xbc0ac0a809c08c088, 0xa5003b52, 0x550100c60140490510c9, 0x1001e0410d20310260fc1000f801a0d101d0ff03a0fa, 0xf20fa0ee02d0d202f0df0cd, 0xee02a0f90260c90fc0330e0])
    (.leaf [0xf50f3095093, 0xea0e20ca0c20aa0a2, 0xa0290310ca0db0d1, 0x2602c0f20ee0fa, 0x1001e0f30e50c3, 0x1e0eb0ec0c90f3026, 0x26025029]))))

private def clauseTable98 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3b03102b, 0xd80ce0ca01800e00a, 0x2e302d0052e4, 0xf800c03802c0ec, 0x2602c00c0f70d2, 0x1001e0e40260e20f50380fc0520d21000280ef, 0xee0140c900a0c20110e20f00ea100])
    (.leaf [0xbd0a703d027, 0xdc0da0c40bc0ba0a4, 0xcabcac0d6012, 0xea0fe0e80c20cc0dc0510a20d00be0490ac, 0x1001e0410d20310f7, 0x3c0160fc0f601c, 0xea0cd0e21000c20fa0e0]))
    (.fork (.leaf [0xd70cb0c7, 0x7607006c05605004c, 0x503043008, 0x3033f340, 0x2602c0e504103a053, 0x1001e0f30fc0f50f7, 0xee0140eb])
    (.leaf [0x1010ef06104f, 0xf00ee0d00ce01000e, 0xe5003f12, 0x260f201e0f4fab0f601a010, 0x1001e0f30e50f60d202602a0e90f40fb0150f9, 0x1e1000290fa0fe0f00330410ee0fc014, 0xe20cb0c2])))
    (.fork (.fork (.leaf [0x7b079075, 0x72068066032028026, 0x37f38002400a, 0xeaea0e9f, 0x260f30d30fd0330f7, 0x310270250c60ca0c40c80b1, 0xee0e40f002d0e20110330390e60f201b0fa0f510003b0c70c80ca0d2])
    (.leaf [0xb10ab05104b, 0xfe0fc0e80de0dc0c8, 0xe450ef009e46, 0xf80200411000fa0ee0e20f00330ce0d3, 0x1e0f70270f303002403202e00c0e501c0e9, 0xa0270f20e50ee030032, 0xee]))
    (.fork (.leaf [0x85083005003, 0xbc0ac0a209c08c082, 0xab003abc, 0xe810ed, 0x1001e0410d20310260fc0f70f30e90f9, 0x1001e0ea02d0e40f00ee02f0e20fa00b0c20cc00c0c901504904704b0ca, 0xdb0daf])
    (.leaf [0x1010e50a1085, 0xde0c80be0a809e088, 0x5505e0100e60c601e0140f30e8049, 0x2602c0f20ee033021, 0x1001e0e50e21000ec0270290d30310f60eb0fc0c300d, 0x1e0270140f00ee02a, 0xe802b0310e40ea0250b1]))))
    (.fork (.fork (.fork (.leaf [0x5b05504d, 0x5c04804403c028024, 0x331035016, 0x50010026046030, 0x2602c0300d20fc0f9, 0xe00ca0c20ce0a20bd0aa, 0xee0140fe0c900b0e20f00ea10002703302d0f20e0])
    (.leaf [0xd50c9035029, 0x1000f40e60c00b40a6, 0xd35d360060c2, 0x37a031029, 0x100410d20f600d0270fc0ec0c3, 0x1e0100271000d3, 0xee02a0c70c90f6]))
    (.fork (.leaf [0x1010ef0e9, 0x9e09008207e070062, 0x5b7051008, 0xb1b16, 0x1001e04103110001a0c90f801d0390520d1, 0x1001e0f30fc0ea0fa00d0d40da01c, 0xf90e50fd010])
    (.leaf [0xdb0d707b077, 0x7a07205a05203a032, 0xef003fa8, 0x2602c00c00a031, 0x100e20ec0270290310ea0f00e60c20c40c80c6, 0x1e1000eb0140f9, 0xe20290270c202b0d00a3])))
    (.fork (.fork (.leaf [0xb90b50a3, 0xf80ea0e803802a028, 0x43543602200c, 0xcfcbccbb, 0x2602c0fc0d20e9014, 0x1001e0f3031, 0xee0e40f60e202d02f0fd0f21000ea0f80fa0173730c70c9039])
    (.leaf [0xcf0cd04f04d, 0xf20e6032026012006, 0xed003e9a, 0x2602c0f20f80ee0ea0311000f5039, 0x170150d60c40d40a3, 0x1e1000270ee0e9, 0xe20f10270cb0c5]))
    (.fork (.leaf [0x95083035023, 0xc80c60c4088086084, 0xc4bc4c0ce00c, 0x1e03f0fa0fc03b01a0fe01c0dc, 0x1001e0410d20310260fc, 0x1000ee00d0210c20f600f0e20cc0e40e00170d80d60c60a3, 0xee0f90e50ea0e00f50f30c2])
    (.leaf [0x3802e02a01800e00a, 0xf00ec0d00cc0b00ac, 0x270ee02e0300240f6, 0x2602c0f20330fa0e7, 0x1e0e40310f70ea0e20c20270fc0290d00ce03e0ca0c40e80ec, 0x1e0eb0c90fe0280e2026, 0xf7]))))

private def clauseTable99 : Words :=
  .fork (clauseTable97)
    (clauseTable98)

private def clauseTable100 : Words :=
  .fork (clauseTable96)
    (clauseTable99)

private def clauseTable101 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x1b01100b, 0x6005a04602001a006, 0xfe0fc0de0dc0be0bc, 0xe60f20c60d2, 0xc1000e20200fc0fe0fa0e00dc0c2, 0x1001e0f30f70c20270fd03c0280ca0c40cc0c9, 0x1e0ee02a, 0x30])
    (.leaf [0x9d08b03d02b, 0xde0dc0c809e09c088, 0xc6b0cd00e, 0xf910001401a0200e6, 0x1001e0410d20310260f7, 0x310290db00a0d1, 0xee02a0f90c90f00fe]))
    (.fork (.leaf [0xbb0b10ab, 0x7e06a06205e04a042, 0x48b48c024008, 0xc440cdc43, 0x240f301e02a0400e900e01a0100fb0e70eb054, 0x1001e0f30fc0f50d10f70d201b024, 0xee0140f602a0e20c9])
    (.leaf [0xdd0d905d059, 0xfa0ee03a02e01a00e, 0xeafeb00fe018, 0x2602c0f20f80ee0ea03103f, 0x1001e0f30e50330f70d2, 0x1e0e40e80f60ec0fc0fe01a0c8, 0xea0e40380e802a3070300cd0c90c601600f0e000a])))
    (.fork (.fork (.leaf [0x79071065, 0x5804e04a03802e02a, 0x34d033014, 0x100c60140d00d4, 0x1e00a0140db0cb03903b, 0x1001e0e40310f60270d30fc0ec0e20d00290250c80c20c6, 0xfe0c80e20f00390c20310d2])
    (.leaf [0xd70d3037033, 0xfe0f40f00be0b40b0, 0xdb30c900c, 0xc60ea02000c0410fe0e202901a0d3033, 0x1001e0d20300f202603c0f70ee0d1, 0x1e1000270e90300d30ee0330140e20f502e02b, 0xee0c70f00e20e50f3]))
    (.fork (.leaf [0xfd0f50f3, 0xb40aa0a407406a064, 0x6f003738, 0xe5e22, 0x3e05401e01405e, 0x1001e0f30f700f, 0x260400280f10e6])
    (.leaf [0xf30eb07306b, 0xa0094080074060054, 0xfc9fca0060e8, 0x2602c0f20ee00d010, 0x100d600d0d00ce0d4016, 0x110d203903300f0d60ce0d00cb0d804b0170470c60510c400d0a3, 0xe20100c20d20cc]))))
    (.fork (.fork (.fork (.leaf [0x53045043, 0x1000fa0e602001a006, 0x30703100b308, 0xd20d00100ce00e, 0x2602c0d20f70fc0290110e7, 0x1001e0f30310d20fc0f502b, 0xee0fe0e20f200f0fc0c70330d20c20de])
    (.leaf [0xbb0b103b031, 0xe00d80cc0c00b80ac, 0xccfcd00de018, 0xf0380ef0e91000fa0100c602c0f80ec, 0x1001e0d20300f700c0260ec0e904905603f054, 0x240f903803c0560e5016, 0xee02a0eb0f00c90e3]))
    (.fork (.leaf [0xdb0d50cd, 0x94086084054046044, 0x53b04f00553c, 0xd370d1, 0x2601001e0410310f70fc0d20ea1000f90f400c0d10e9, 0xfc0c70c20de0da0ed0ea1010fa0e2, 0xee02a0f90260f60e50eb02e0390fc0c70f3])
    (.leaf [0xd50c3075063, 0x7c06205c04203c022, 0xf6d0e7005f6e, 0x2601a031032, 0x1001e0f30e50330d20e9, 0x2010002602e0e50e903a0ec0150f1, 0xe20cc0fc0d60ac0a30a60b0])))
    (.fork (.fork (.leaf [0x9508f089, 0x7607006e03603002e, 0x3a13a202200e, 0xecebcebb, 0xe200f01d0ee0f005105d0a20bd, 0x310270250c20ce0ca0a40a60a80e90f1091, 0xee0e402902d02f0250f60c3])
    (.leaf [0xbd0b505d055, 0x4a04802a02800a008, 0xe6f0f7015e70, 0x2601403400a02a0cb0c7054, 0xd30270e40e60d40f40c3, 0x110270f30ee0300e4024029, 0xe20f10cc0ea02d027]))
    (.fork (.leaf [0x9b09501b015, 0xb20b00a6092090086, 0xb170ab005b18, 0xa0140f71000f4020, 0x1001e0d20fc00d0f401a0da01c0f00fe, 0x1001e0ea10002b0fa028, 0xee02a0f90260c90330eb])
    (.leaf [0xf50ef09508f, 0xde0d40be0b409e094, 0x5501e0f30e90f5, 0x1000e20fa02000a0410fc0290fe0ea03b03f0e401e0da, 0x1001e0f30e50f70c602c02b, 0x110ec0e00d30fc0e40ca02701502b02d0290c20d00ce0e80fe01d0f00e2, 0xe9e0e40ed]))))

private def clauseTable102 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x4102f029, 0xe00da0c602001a006, 0x2ab005008, 0xf800a0ea0ee00e, 0x2602c00c0f70fc0f90e7, 0x1001e0e402403d0e20f502a0fc0ea0c20d21010e9, 0xe50e20f1])
    (.leaf [0xb30a5033025, 0xca0c80c40aa0a80a4, 0xca30c900a, 0x360eb0f60240f903c0f1, 0x1001e0410d20310f30f70e5, 0x140f201f0540f70eb04b, 0xee02a0f90c9]))
    (.fork (.leaf [0xd90d50c3, 0x7806c06805804c048, 0x4e74e805000a, 0xe9ce9b0ef, 0x1e0100c70df05b052, 0x1001e0f30fc0f50d2, 0xee01402a0f9026])
    (.leaf [0xef0ed04f04d, 0xf80ea0d80ca01800a, 0xedb0e5009edc, 0xf802004100a0fa1000fc0e20ec03903d03b0c80d30c2, 0x1001e0f30e50330d20260e9039, 0x1e0e40e80eb01a0f80c8, 0xe202a0ea0fd])))
    (.fork (.fork (.leaf [0x8107d06f, 0x6e06a06402e02a024, 0x2f003378, 0x2742d42e, 0x2602c0fc0c20f60f10ca02a0dc0c4101, 0x1001e0f30310fc0d10ec, 0xee0140e50f002e])
    (.leaf [0xbf0a705f047, 0x1000f40e60e00d40c6, 0xe33101014, 0x2602901003a04001e01c0e703c01a0fd0c90f10db05405e, 0x1001e0410f70f30140e50c3, 0x1e1000270e90e40310ee0fa0f001500c0d302502f0e60fc, 0xee0e20eb]))
    (.fork (.leaf [0x7b07101b011, 0xba0b20ae07a07206e, 0xa83a840060aa, 0xa7a80, 0xea02a0f400a014, 0x1001e0ea031026100, 0xee02a0c902e0e10d20ea01b00e])
    (.leaf [0xf50e3095083, 0xd40c60b40a6094086, 0x8402b02901103108a0880b1, 0xc0200e00db0df, 0x1001e0f30e50310ea, 0x1e0eb0ec0c90d20260150f3, 0xe3ea2ea1]))))
    (.fork (.fork (.fork (.leaf [0x5b05104b, 0x5e05004203e030022, 0x32b025010, 0x1000e6026040020, 0x2602c0300d20fc0110290f9041, 0xe40f60270e00ca0c802d02f0250c40c20c60a20ee0ad, 0xee0140fe0c900b0e20f00ea10002d0330410f20f90e0])
    (.leaf [0xcb0c702b027, 0xfc0fa0e40bc0ba0a4, 0xd010c300fd02, 0xf0e802d0fc02f01d0ec0a80af, 0x1001e0c903003602e0d1014052, 0x100300f10f90140f5059, 0xee02a0f0]))
    (.fork (.leaf [0xf70eb0e7, 0x9809608e05805604e, 0x58958a060016, 0xafaf8, 0x410311000fc0ea0e200d0ec0d800b0fe01d03f0d000f0d60ce0cc017039, 0x1e0400e40300fc0f40d30270c70f603f00f0ea100, 0xee0f902d0f60e50ea02e0330fc010016])
    (.leaf [0xdb0d107b071, 0x7206e05204e03202e, 0xf930e900c, 0xf20f901001e0f0, 0xe21000ec02d02b0ea0a20c0, 0x1110002d02e0e50e20eb0f30f60f00140410e703903304903f0550c901d0450f90e0, 0xe20290ea0c20d20d0])))
    (.fork (.fork (.leaf [0x9f09b099, 0xf20e80e6032028026, 0x2b00342c, 0xc2d36d35, 0x2602c0fc0d20f7033, 0x1001e0e40310f60270d30fd1000ea0f40d00c6, 0xee0140f00f60f3])
    (.leaf [0xdb0c905b049, 0x5c05603c03601c016, 0xe8de8e0f2014, 0x2602c0f20f80140ea0311000ff0e702801a01c0400f5, 0x1001e041033, 0x1e1000270ee0e4, 0xe40ea03c02903a0ca0c40da0e800b0fc0fa0a3]))
    (.fork (.leaf [0xbd0b501d015, 0xdc0cc0c209c08c082, 0xc470d1008, 0x27054024061053, 0x1001e0410d20310260fc0f300d0d1, 0x1001e0310260fa0ee0c302e00a, 0x2a0240eb0fb01a0e7054044])
    (.leaf [0x4003a02602001a006, 0xf80e80d80c80b80a8, 0x270540340300240f30e5032056, 0x2602403004604d054, 0x1001e0f30310f7026, 0xf60f00ee31f02e, 0xa21000e20ec0ac]))))

private def clauseTable103 : Words :=
  .fork (clauseTable101)
    (clauseTable102)

private def clauseTable104 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x39035023, 0x5205004e01201000e, 0x1d70e7026, 0x1c00c05c04c048, 0x2602c00c0f70200d2, 0x1e0e40310f70ea0270fd0f402b02d02f0cb00d0c40a3, 0x1e0ee, 0xc6])
    (.leaf [0x9b09703b037, 0xde0d40d009e094090, 0xc890c700fc8a, 0x200291000410330e60c6, 0x1001e0410d20310fc0f30f70e500d, 0x1a372371, 0xee0ea0fe0c20e20ca0df]))
    (.fork (.leaf [0xbd0b50b3, 0x6e06a06404e04a044, 0x4c94ca04600a, 0xe9e0e4e9d, 0x2602c0100f70e904102b, 0xf30e40fc0f50380f60d30240fe033, 0x140f60f90270400320c90d60cc0c70e1016])
    (.leaf [0xf70e7057047, 0xfe0fc03e03c01e01c, 0xec3ec40ea00e, 0x2602c0f80e901e0140eb02000a0311000f603e, 0x1001e0f30e50330d20260e90f50ea014, 0x1e1000270e40e9, 0xe20290ea0c20e502a0cc0fc])))
    (.fork (.fork (.leaf [0x7b075069, 0x6e06a06202e02a022, 0x36302900d364, 0x252c6, 0x2c0f301e0300d30fc0110240c80f601a036, 0x1e0e40310f60270d30fc0f40d10ec0c70a3, 0xee0140e50f0033])
    (.leaf [0xa90a3049043, 0xea0e80e40ca0c80c4, 0xe5003e22, 0x2902f01e02b0e20ee0ea03301c1000d3, 0x1001e0410d200d0f5, 0x1e1000270e90e40300f10ea014, 0xee0f10eb0f7]))
    (.fork (.leaf [0x6f06900f009, 0xbe0aa0a807e06a068, 0x8e308900a, 0x494fe, 0x3602402e0300540f902a0f70f10ee04b, 0x100310fa0d2c28c2503d0e40fc0c6, 0x1502a0f90260f70e5db20fc0f50cd0400160cf0f3])
    (.leaf [0xf70f3077073, 0xda0c20ba0a209a082, 0x9, 0x110d30e00c70dd, 0x1001e0f30e50310f7, 0x1e1000ec014, 0xe20c2]))))
    (.fork (.fork (.fork (.leaf [0x5704b047, 0xf20f00ee01201000e, 0x31903b01c, 0xd80d60160ce00e, 0x2c0f30300c90f703601000e0d10cf03c056049, 0xfb2fb10f1, 0xe502d0330410f30f90e70d20f70d60d80de0a40b20b60b80be0c00ba0ac0a6])
    (.leaf [0xbf0bb03f03b, 0xfa0ee0e20ba0ae0a2, 0xce5ce60c2010, 0x2702002d0290f90f50e701401f0f202b, 0x1001e0410d20f30f700d028, 0x1e0100310fa, 0xee0f80f002e0390fe0f20e20c70f6]))
    (.fork (.leaf [0xf30e50e3, 0x94090086054050046, 0x565043010, 0x4f648, 0x1e0f7101, 0x1001e0f30fc0c60ea100, 0x2a0f90260eb02e0310380e701a01c05a03a])
    (.leaf [0xd50c9075069, 0x6c06804c04802c028, 0xf7d0f3015f7e, 0x2c0f90f600a03303c0e7, 0x1001e0f30e50d20f502b, 0x1e1000eb0140e7029, 0xe20290ea0c202702b0e90150d0])))
    (.fork (.fork (.leaf [0x9509308d, 0xfc0fa0e203c03a022, 0x3df02b0113e0, 0xe6ebeebd, 0x4204c06004a0a005a082, 0x1e0400f30e40f60270fd02d02f0ca0c40c80900c20b00dc0cc0c60e30ab, 0xe30eb0f7])
    (.leaf [0xcd0c504d045, 0x5004e03002e01000e, 0xe81e820ec008, 0x26014031020029, 0x1001e0410f30e5, 0x1e1000270ee0e40290fa00c0e90e2, 0xe40ea0270290ca0c40b00c60d00e80fc0d20a3]))
    (.fork (.leaf [0xc10a9021009, 0xb60b00ac09609008c, 0xaf003be8, 0xf0270ee01e02b0c603f0d30ea0e20fa0fc0fe0e402903b0410c80e1, 0x2402602a054044, 0x1001e0ea100028033, 0xee02a0f90260c90fc033])
    (.leaf [0xff0f709f097, 0xe60e40c60c40a60a4, 0x550e900c0ed01c01e0f5, 0x260f20f90f70ef0330fa02000d, 0x1001e0f30310f70fc0d20280260f50e900c0f90c40c6, 0x1e0eb0ec0c90f3, 0x3130802a027]))))

private def clauseTable105 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3b03502d, 0xd20d00ce01201000e, 0x2eb02f00c, 0x2800a02a04804a, 0x2602c00c0fc0d20e70f90ea0fa, 0x1001e0f30310260d2, 0xee0140e50c900a0f0])
    (.leaf [0xad0ab02d02b, 0xe00d40c60c00b40a6, 0xcbf0cb009cc0, 0xf0360f60f90f401002c03c0ec, 0x1001e0d20300f30f70f902800c02603c0e5, 0x300ee02e0f60f0, 0xf80eb0f00c70310280e20d20e5]))
    (.fork (.leaf [0xe10cf0c9, 0x7807606e05805604e, 0x50750804a00c, 0xf6f7cf7b, 0x2601001e0410310f70fc0d20ea01b0f50fa0f300d, 0x100f401b0f602702c00f0ea0e800d, 0xf60fa03c03a01c0fc])
    (.leaf [0x1010f3061053, 0xfe0f00de0d001e010, 0xf1b0ef00c, 0x2601e03e028038048, 0x1001e0f30e50330d20260f5, 0x1e1000eb0290fa0ec0ee014, 0x2602e03a01d038040])))
    (.fork (.fork (.leaf [0x97093083, 0x7806a06803802a028, 0x387388040012, 0xc9cd9cda, 0x2602c0fc0d2011, 0xf60380e00f40d00c60ec0cc0e30c10d401a0b70df0d80e9, 0xee0f002d0e201002f0fa0c20cccdc0c9])
    (.leaf [0xbb0ad05b04d, 0x1000f80ec0e00d80cc, 0xe630e3008, 0xe64e63, 0x1001e0410f700d03303f0ee, 0x1e1000270f20ee0fa030, 0xfaefad]))
    (.fork (.leaf [0x8f08900f009, 0xa80a60a4088086084, 0xadb0af005adc, 0xe9f4e, 0x1ec280fe00a0d10eace0c250cfcdb0dd, 0xf20ea02702902f0e60ee0e20d2, 0xe20fe0fc0330d20de03d0da0f201b0fa])
    (.leaf [0xf10e9091089, 0xd80cc0b80ac09808c, 0x360f30340240f4101, 0x2c0f20f90f70ee00c0290200410fc00a01f0fa0d203b, 0xec02d02f0f60fc0d40c40ce0a40b60d6, 0xec0e00fc02b02d0250290c202f0ce0e80a20aa0cd, 0xeb0f1]))))
    (.fork (.fork (.fork (.leaf [0x5d055053, 0x4c04804602c028026, 0x34102d008, 0x2c03800c020040, 0x2602c0300d2049, 0x1001e0e40f60270fc0ec0e20ca0d40d002903c03e0c20ce0c70c40ac0ef0e80a3, 0x140fe0c90100e20f00ea0f20270ee03302d])
    (.leaf [0xdb0cb03b02b, 0xfe0fc0e80be0bc0a8, 0xd71d720060ce, 0x3802c0290f81000e20c90cc0ec, 0x1001e0410d20f300d0e20e5, 0x1e010027, 0xee0c90f00e2027]))
    (.fork (.leaf [0xfb0f10eb, 0xc00aa0a208006a062, 0x4d00362a, 0xb1b0a5, 0x2601e03102803c0fc0d2cdc0ea00c0fa0d80ee0540450e4, 0x1001e0300fc0d30380de00f0ec0fa0ca0f902a0dc05304a0cc0d701c, 0xee0f00fa0100c90ce0d20f2])
    (.leaf [0xf30e5073065, 0x7c07a05c05a03c03a, 0xfaffb00e400a, 0xf602000a0fc0e20ec0e40140d3, 0x1001e0f30e50310f70c300d0fc, 0x1000e20ec0fc0f000e01a0290fe0fa0c9, 0xcd0f90e702e0300d3053])))
    (.fork (.fork (.leaf [0xb70ab0a7, 0xfe0f40ea03e03402a, 0x44344403401a, 0x3e37036f, 0x3602c05601401003c0520d40c30320470c800a04504b, 0x1001e0f30fc0f50260c60d10ca0ea0d2, 0xee0140f60e20f901a0c90c20c70e00c4100])
    (.leaf [0xe10cf06104f, 0xfc0e803c02801c008, 0xea1ea20e200a, 0x2601e0140ff0e703e054, 0x1001e0e21000d20520fa00e, 0x1e1000270290e4032030, 0xe20f1027]))
    (.fork (.leaf [0xa1085041025, 0xda0ce0c409a08e084, 0xc55c560d8016, 0x270540f702c0f3051024053, 0x1001e0410d20310260f300d, 0x1001e0311000260fa0ee0d202e, 0xee0270f00e20c90330e1])
    (.leaf [0x3203002e01201000e, 0xf80ee0d80ce0b80ae, 0xf80380e8028, 0x2602c03200c030046, 0x311000ea0e20c20fc02d02f02b0dc0c50ce0a2, 0x1e0eb0e5028, 0x39]))))

private def clauseTable106 : Words :=
  .fork (clauseTable104)
    (clauseTable105)

private def clauseTable107 : Words :=
  .fork (clauseTable103)
    (clauseTable106)

private def clauseTable108 : Words :=
  .fork (clauseTable100)
    (clauseTable107)

private def clauseTable109 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x2100f009, 0x52050046012010006, 0xfc0f60dc0d60bc0b6, 0xf201e0fe03203e, 0x290e20410fc0330fe0d20e1, 0x1001e1000270f403c02800d0d20d0, 0x1e0e5028026, 0x2a])
    (.leaf [0x8d08b02d02b, 0xd80cc0c809808c088, 0xc67c680d000a, 0x3803c01c051048028, 0x1001e0fd0f20f9, 0x1001e1000380fa0d20c20e5, 0xfe0f00e20c80c200a0cd0ea0de]))
    (.fork (.leaf [0xbb0b70a9, 0xfe0f20f003e032030, 0x31003486, 0xa4b1cb1b, 0x2602c0fc0e9014, 0x1001e0f30fc0f50260d1, 0xee0e402a0e20270250fc0fa0c70ea0c90f302d1010e80cd])
    (.leaf [0xdb0d705b057, 0xf00ee03002e01000e, 0xeab0fb015eac, 0x2602c0f80e900d0ee00f0ea0311010100ff0e70280d3, 0x1001e0f30e50330ea0d20270e80310f5, 0x1e1000270290e40320e9, 0xe20cb0290ea0e402702b])))
    (.fork (.fork (.leaf [0x77073063, 0x5c04c04803c02c028, 0x34902f010, 0x1002c02603000c, 0x1e0d30fc00a0c80e20dc0fa0ec0c2, 0x400e40310f60270d30fc0f50ec0e20d00290250c80c30150cc, 0x140fe0c80260e20f00f20330eb0c20e90d2])
    (.leaf [0xdb0d103b031, 0xfa0f20ee0ba0b20ae, 0xdaf0cb009db0, 0xf0e80100c602c03c0f30290300f900c01a1000e20f5, 0x1001e0410d20f3, 0x1e1000f20e40fa0d30ee0f10c2, 0x44e02f026]))
    (.fork (.leaf [0x1010ff0ef, 0xba0a60a407a066064, 0x6b0036fc, 0x33025, 0x2a0ea1000e40f403f, 0xe410000d0e20c20cc0e60a20ab0a60fa0210ec, 0xee0f60e400f0170bf])
    (.leaf [0xf50e9075069, 0x9c08807c06805c048, 0xfbffc00f801a, 0xee01e1000e20fa0100140fc0e403103300a0ec0ea01c0d3, 0xdc0d60c40ce0a40c10b6, 0x150c60d60d40c40a3, 0xe2029]))))
    (.fork (.fork (.fork (.leaf [0x3d039035, 0xf20f00e6012010006, 0x30502f008, 0xd201e0c80de, 0xc91000e20290c20fa0ee03b, 0x1001e0f30310fc0f50eb02b0c200f0d00df0c7100, 0xfe0e20e00fc0c702d0330d3])
    (.leaf [0xbd0af03d02f, 0xe00d80ca0c00b80aa, 0xcc9cca0d4012, 0xe80100c60fc0fa0e20ec0291000140e6, 0x1001e0d20300f30f70fc0f800d0270330e903c0f5, 0x240f30f60ed, 0xee02a0eb0f00c90c70e2031]))
    (.fork (.leaf [0xdb0d70cb, 0x9c09a08205c05a042, 0x52304900a, 0xe270f1, 0x2601001e0410310f70fc0d20ea01b1000f90f50e7, 0x2703f0c20de0a20be087, 0xee0fe0f00e200f0a20b0])
    (.leaf [0x1010ff06105f, 0xfe0fc0de0dc01e01c, 0xf4f0f1005f50, 0x260f20f90f60ee00d00b0ea033028, 0x1001e0e50e21000ec0f60d20380f40fc02802c, 0x1e1000eb0e90140f9, 0xe20cc0c20ea0fc02b0310250ac0ed0100d2])))
    (.fork (.fork (.leaf [0x9f08f087, 0x7807606c03803602c, 0x39f02700d3a0, 0xd0c9fca0, 0x240f301e0fc0d20100f703c0fa05200e, 0x1e0400e40310f60270fc0e00f40d00c20ce0ca0ec0d70ac0de0a20e30d40eb0ab, 0xee0140f00e2011033])
    (.leaf [0xbd0b305d053, 0x52046032026012006, 0xe6b0e5010, 0xee0140ea0fa0e203101002900a0d30c20c9, 0x1e0410d30f70380360f20f100c01b03303b0ec, 0x111000270f20e90e50ef015030, 0xe20f10cc0ea027030010040025]))
    (.fork (.leaf [0x9508f01500f, 0xac0a80a608c088086, 0xafdafe0a6008, 0xee0fc0e40fa0a40e60ba, 0x1001e0e50f30d10ff0c5045, 0x1001e0ea10002b0fa02802e0ee, 0xee02a0f90260e50c90fc])
    (.leaf [0xf30ed09308d, 0xd80d20b80b2098092, 0xe80290310250f80fc0e40d1, 0xe20ee00c0200fe0ea0c20e00df0ca, 0x1001e0e21000ec0270290d30310f60eb0fc0c20170a3, 0x1e0eb0ec0c90e00f3014, 0xe90ec]))))

private def clauseTable110 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3f037027, 0xd20d00c6012010006, 0x1df0ef02e, 0xf80f20e8, 0xf30ea0e201003100b0fc0d30f001d02b01500e0ca0dc0d60c40c20ce0d0, 0x1001e0e40310f602603d0e20ec0fc0ea0c3054100, 0xee0140c900a0280e20260f00f20f60fe0f5])
    (.leaf [0xb70a3037023, 0xde0dc0c20be0bc0a2, 0xc9fca00060d0, 0x3800a02d028, 0x1001e0410d20311000e200d0fa015, 0xfc0240e40f603c, 0xee02a0f90c90cd]))
    (.fork (.leaf [0xd50c90c3, 0x74070066054050046, 0x4e504f008, 0xcacc0cbf, 0x1e1000100d20410f803f0ecd8f0d0, 0x1001e0f30fc0f50d10d2, 0xe402b0310290250e80ea0b1])
    (.leaf [0xf30eb05304b, 0xfc0e80dc0c801c008, 0xf1003ed6, 0x2602c0f20f80ee0f0028, 0x1001e0f30e50330d20260e903c0150f002800f, 0x1e1000e40eb02903202b, 0xe20cb029])))
    (.fork (.fork (.leaf [0x7507306d, 0x74066064034026024, 0x36d03301736e, 0xe41e420e3, 0x2602c0d30fc0c20f70400fa0ec, 0xe40f60d30fc0f40c40d6, 0xee0140e50f00eb00a])
    (.leaf [0xaf0a704f047, 0x1000ec0e60e00cc0c6, 0xe2d0e900e, 0x1e0e20ee01c0ea1000d30c20c80e40cd, 0x1e0f70270f30300240320e50f50e9, 0x201000380e90310ee0f00140c9025, 0xee0e20f00cd02e]))
    (.fork (.leaf [0x7506f01500f, 0xc00b80ac08007806c, 0xa690a700ba6a, 0x57b045, 0xfe0f00300f403e, 0xea02d0ee0e402f00b00d0a40ad, 0xee02a0f90260e50c90fc02e0f50330160cd0da])
    (.leaf [0x1010fd08107d, 0xc80c60a80a6088086, 0x1e01403403e0f90fb, 0x260f90300fd, 0xe50e20ec0270290d30310f60ea0c20dc0d60c40c80a3, 0x200c90d20260150fc0e200e0290400fa00d, 0x2503f]))))
    (.fork (.fork (.fork (.leaf [0x5b057049, 0x5c04c04203c02c022, 0x32732802a00c, 0x34046054026014, 0x2c0f30f60fc041033, 0x1e0400e40310f60270fc0e00f50ec0e20ca0d40290c80250c40c30d60d80ee, 0xee0140e50c90281000260f3])
    (.leaf [0xd30c5033025, 0xf60ee0e40b60ae0a4, 0xcff0c700c, 0xe80f90ef00c0ff, 0xd20f30260e203c0e0d360530480cddad0ea0e5, 0x1e0100271000d30ec0c2, 0xee02a0f00e50c9]))
    (.fork (.leaf [0x1010f10e5, 0x9809608c05805604c, 0x58158204200e, 0xeffa8, 0x2601001e0410310f70fc0d20ea0f300d0f90f50e9, 0xfc0f40d30c60ec0e00fa0f90c20cc100, 0xee0f90f60e50ea0310fc0c90c70f40de01704100b0e700f0450cf])
    (.leaf [0xd50cf07506f, 0x7806c05804c03802c, 0xf8f0eb009f90, 0x2001a0e00d90df, 0x1001e0f30e50d202b031, 0x1110002d0e50eb0f30410e70390330d203f05501d04e0420d40520f900f0e00f50da0d80de05004c0bd0a30310b7, 0xe20290ea0c20270ec])))
    (.fork (.fork (.leaf [0x9b099095, 0xf60f40e4036034024, 0x41502d00a, 0xc6cdecdd, 0x3602c01e0d20100ea0e204005602a0380f90540ee0e70450fe047, 0xe40f60270fd0c60d60c40a3, 0xf00380e30320100f2])
    (.leaf [0xcf0c904f049, 0x56054036034016014, 0xe89e8a0ee010, 0x1d60241d5, 0x1001e0f20e5101, 0x270ee0310290f000c0ea0cc0e2, 0x2b0310ca0ce0b00c20d00a208e082]))
    (.fork (.leaf [0xc10af02100f, 0xce0ca0c208e08a082, 0xc2d0cd00c, 0x1e01402006105f0490fe0fc0ec0c60c80e8, 0x1001e0c90240e50f30e701d0d101400a05503a02e0eb0f00f9, 0x1001e0ea02b, 0x2a0f903802e0e50eb0fb01a02d0e701c0e90f303c054045])
    (.leaf [0x32030026012010006, 0x1000e60e00c60c00a6, 0x3600a03c0f90f602c0240e20e7, 0x2c0f90f703602000c0e70161010e00c6014, 0x1001e0f30310f70c3, 0x1e0ec0c80e90e5028015026, 0xcd02f0cf]))))

private def clauseTable111 : Words :=
  .fork (clauseTable109)
    (clauseTable110)

private def clauseTable112 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x35029023, 0x5605004c01601000c, 0x1d40e2022, 0xa04a058048, 0x2602c00c0f70200fa, 0xe41000ea0e20c20270fd02b02902d02f0dc0ca0d60c40cc0c80fa0ec, 0x1e0ee014, 0xd2])
    (.leaf [0x9d09303d033, 0xda0d20ce09a09208e, 0xc870cb00c, 0xef0ec0200141000e9, 0x1001e0410d20310fc0f30f90f70e5, 0xe90e402402e0f6, 0xee0f902702e0e40c902901c0f10e20eb0250100530f60fe]))
    (.fork (.leaf [0xc10bf0af, 0x74066064054046044, 0x4c70510094c8, 0x44c44b02f, 0x2602c0fc054, 0x1001e0f30fc0f50f60d20da01b0e00ea, 0xee0140f602a0c90c70f9])
    (.leaf [0xff0e505f045, 0xfc0f603c03601c016, 0xec10f100c, 0x2602c0f80e901e0ee014f6d02000a0310f01010d303f, 0x1001e0f30e50f60d20260f500f030, 0x1e1000270290320eb, 0xe20eaf1302a0fc0cd0c90e00e80c60e701b00f011])))
    (.fork (.fork (.leaf [0x7506f069, 0x5805604e03803602e, 0x36102300a, 0x290c90c3, 0x2602c0300fc0110240f7, 0x1001e0f30310fc0d10ec0c6, 0xee0140e50f00330d2])
    (.leaf [0xdf0db03f03b, 0xfe0fc0e20de0dc0c2, 0xde9dea0060c8, 0x2b0330ea0e20fe1000ee0d3, 0x1001e0410d20f70f50f9, 0x1e1000270f20e40300d3, 0xee0c70f00f40110fa]))
    (.fork (.leaf [0x6d06500d005, 0xba0b20a607a072066, 0x8b0038dc, 0xe450ef, 0xa02001404002a, 0x1001e0ea03102610000f0f003f, 0xfe0f00c90fa0d201a0de0f2])
    (.leaf [0xfb0f107b071, 0xca0c20aa0a208a082, 0xfd70f9014, 0xf20ee00d0fa015, 0x100f30e21000ec0270290d30310f70210c20e90560c90a3, 0x1e1000e00ec02a, 0xe20c20d20eb0170d80ce04103f0e00d60390a3]))))
    (.fork (.fork (.fork (.leaf [0x61051045, 0xf60f00ec01601000c, 0x31131203e014, 0xa02a0380f80ea, 0x2602c0300d20f70fc0f9011, 0x1e0e40310f60270fc0f40c200f0d00df0d80c70ec0ea, 0xfe0c90260330310f30f90d20fc0f70520d60d40f50d80170db0de03a01d0ce00f0a303f055])
    (.leaf [0xc10b7041037, 0xf00ec0e20b00ac0a2, 0xce10d100c, 0x270110f60ee02900c02a, 0x1001e0410d20f30f700d028026, 0x100380f90f101600c04c056, 0xee02a0eb02e0e4]))
    (.fork (.leaf [0xdd0d90d5, 0x92088086052048046, 0x55d55e046008, 0x35029, 0x2601001e02803c0f70fc0d20f30210fa056044, 0xe40fc0d30ea0c21000e201d00b0ca, 0xee02a0f90260f60e50eb02e0c70f30e90cf])
    (.leaf [0xdd0c707d067, 0x70066050046030026, 0xf790ef011f7a, 0x2602c0f20f60ee00d0100ea, 0x1e0400f30e50320380f503c00f0df03e0e10f9, 0x1e1000eb0140290fe0f80d3, 0xe20ea0c20da0ce0fc0ec0d30d40d800a])))
    (.fork (.fork (.leaf [0x9d09308b, 0x1000ec0e204002c022, 0x3d73d8030008, 0xcbcf7cf8, 0xd0d20100140c3d540de0ca, 0x1e0ca0c80dc0bd0ab0de, 0xee0140f00e202a0c9])
    (.leaf [0xd30c3053043, 0x5604c03602c01600c, 0xe7d0e7005e7e, 0x1000ea0e20330ec0410d3, 0x1001e0410f30e50240ea00d, 0x1e1000270ee0e40290fa0fc0ec0e20170f70e900d, 0xe20f102702b0c60c90d90f9]))
    (.fork (.leaf [0xc10a5021005, 0xb80ae0aa09808e08a, 0xa9003b8e, 0xf0270ee05501e0100c601a0143200f9052032, 0x1e0c902610000d0f40e001d0ff04903e00f, 0x1001e0ea1000260c20d2, 0xee02a0f90260fc0ea0e10ce01a0e70cc0c701c0f3])
    (.leaf [0xf90f5099095, 0xfa0e20da0c20ba0a2, 0xee00a0290310200f60f00ca0ce0d8, 0x260f90e20330fa02000d0f41000ea0fe0fc0d3040, 0xe40310fc0240fa039, 0x1e0eb0ec0c90f30140ee0e2, 0xa0e3f8f]))))

private def clauseTable113 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3b03702b, 0xd60d00cc01601000c, 0x2e72e8030008, 0x30052032010050, 0x360f603001102e0f80ea, 0x1001e0e40310f602603d0e20ec0fc0eb0520d2100, 0xee0e50c90290270f00f202f])
    (.leaf [0xb50a9035029, 0xe00cc0c60c00ac0a6, 0xcd003cba, 0x2701103001e014025, 0x1001e0d20300f30f702702400a01402c02b0e90fa0f5, 0x2402e0e40ee0f6, 0xee0f902e0e40c80ea02501c00b0f10c70c20e2]))
    (.fork (.leaf [0xdf0d70c7, 0x7207006e05205004e, 0x50504d00b506, 0xfcf82f81, 0x2602c01000a, 0x1001e0f30f40d20c60f7, 0xee0140f9])
    (.leaf [0x1010f1061051, 0xfa0ee0da0ce01a00e, 0xf170f1009f18, 0x2602c0f80e90ef0f601a0200eb00a033, 0x1001e0330f60d20260e80fc05200d039031, 0x1e0e20290fa0ec0140410fc0f60390d3, 0xe20cb0cc])))
    (.fork (.fork (.leaf [0x7f07b079, 0x74070066034030026, 0x38302b00f384, 0x100e74e73, 0x2401e39700a04102802f, 0x1001e0e40310f60270d30fc0250d00c60ec0c20e2, 0xa0c80d8])
    (.leaf [0xbd0ab05d04b, 0x1000f80ea0e00d80ca, 0xe4b0ed00e, 0x2602c0f20f800c1000ee0f501e, 0x100d30f71003f30f20e9e610240330ed0e400d0ee, 0x1e1000270f20ee0fa0300140d3, 0xe2b]))
    (.fork (.leaf [0x8d08500d005, 0xbe0b00a209e090082, 0xac30a900a, 0x43500c, 0x1001e0410d20310260fc0f7, 0xe90e40240fb, 0xee02a0f90260e50c90fc02e0160e00d203c0cf])
    (.leaf [0xf90e7099087, 0xde0ca0be0aa09e08a, 0xf0270ee05505e0100e60c603001e01401a0320f3, 0xfc0d30fe0e80ea0de0c8, 0x1001e0e50e21000ec0270290d30310f60eb0fc0c3, 0x1e0eb0ec0c90e00d20f30f5, 0x1602c]))))
    (.fork (.fork (.fork (.leaf [0x6105f04f, 0x5a04e04403a02e024, 0x33703f01c, 0xca00a0ea0e80c8, 0xf60fc03d0dc0f80390d60d80b6, 0xe40270fc0e00d40d00290c60150e80a3, 0xee0fe0100e20f00ea0f202d0330e00c20f9])
    (.leaf [0xcd0cb02d02b, 0xf80ec0e80b80ac0a8, 0xd53d540060ca, 0x100f90f40140fd, 0xe00ea0c20ef0fc0de0dc0ca0e2, 0xe90240e40e3, 0xee02a0cc0d00dc0d60d403b0a3]))
    (.fork (.leaf [0xfb0f70e9, 0x9c09608c07c07606c, 0x5f3043008, 0x3f502f, 0x2603c0f70f30e5053, 0x1001e0f30fc0ea0fa00d0d4, 0xfb0a20ed0c00ba0ac0820a0])
    (.leaf [0xe10dd08107d, 0x80074060054040034, 0xfad0e7009fae, 0x2602c0f20f600d033, 0x1001e0f30e50310f70f9, 0x1e1000eb014, 0xca0290ec0c40da0ce00b00f0a3])))
    (.fork (.fork (.leaf [0xc10b10a5, 0xf80f20e8038032028, 0x43d033014, 0x35e02435d, 0x260310f90e80fa0ff, 0x1e0e40fc0ec0e202402d0330c60d10f603d0ca0ea100, 0xee0e40f60e202d04102f1000ea03100f0fa0170c70c20dc01d0d00cf])
    (.leaf [0xdf0cd05f04d, 0xea0e802a02800a008, 0xe9f0eb009ea0, 0xf801e0ee0f60f00e401c02f0c80d303f0cb, 0x1001e0f30e50240f70d202602a0e9, 0xf0e80ec0fc015, 0xe20f10270cb]))
    (.fork (.leaf [0x91085031025, 0xdc0c80c409c088084, 0xc4f0cb010, 0x1e0100300f10320e9052, 0x1001e0d203102402803c0260fd0f300d0d10d60f603f, 0x1001e0260fa00c0d200b0380e5, 0xee0fe0f00e20fc0ea0100e00c201a0f20fa])
    (.leaf [0x3603002c01601000c, 0x1000ec0e00cc0c00ac, 0xc0c60c80cc, 0x2c0f20f90f70360fe0f40f00ea0e802904103c00a0d2, 0xe40ea0e20c20fc03a03c0d30dc0fa0f40c60c40c80ca, 0x1e0c90e00ff03e0400d30ca014, 0xd20c20270a202f0b00cc0d0]))))

private def clauseTable114 : Words :=
  .fork (clauseTable112)
    (clauseTable113)

private def clauseTable115 : Words :=
  .fork (clauseTable111)
    (clauseTable114)

private def clauseTable116 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x1b01500d, 0x5c04c04801c00c008, 0x143003009144, 0xc800c01c0dc0cc, 0xc0ea1000e202000a0fc0fe0fa0d30e0, 0x1001e0f30310f7028, 0x1e0ee0c9014, 0x41])
    (.leaf [0x9f08d03f02d, 0xe00d80ca0a009808a, 0xc7f0d1005c80, 0xf70f901e01c0fc0fb, 0x1001e0410d20310fc0f30f900d0f70e500f, 0x1001e0310fa0d2026, 0xee0270e40c90c20fa0e20100fe0d20c40de0c6]))
    (.fork (.leaf [0xbb0b70ab, 0x8006c06206004c042, 0x430034a4, 0xada64a63, 0xd0fc0f60ec0d40ca0150c40f40df00b0170a3, 0x1001e0f30fc0f50f70d30240c3, 0xe80eb0e6])
    (.leaf [0xe10df06105f, 0xfe0f003e03001e010, 0xeb90e9005eba, 0x2602c0f20f80ee0ea, 0x1001e0e90ef01a00e052, 0x1e1000270290e4032, 0xe20cb0290ea0c20e402b])))
    (.fork (.fork (.leaf [0x8107f065, 0x5605004c03603002c, 0x35135203c018, 0x1e03003e032010, 0x2602c0300fc0110240f704102900e, 0xe40f60d30f40c40c3, 0xee0fe0410e20f00f202a0ea0100310f80c20d2])
    (.leaf [0xdb0d503b035, 0xf00ec0e20d00cc0c2, 0xcf003dc8, 0xf02702f0f00f40a20c20ce0e60d00150b0, 0x1001e0d20300f203602435b02a0f60e50170f5, 0x110270f20fa0f00330e60a3, 0xee0c70f00e20f90fb011]))
    (.fork (.leaf [0xfd0f90f5, 0xbc0b60a407c076064, 0x71003756, 0x35f02b, 0x56030036054050, 0x1001e0f30c6, 0x2a0f90260fe0c90fc02e0f503c0cf028044])
    (.leaf [0xf30ed07306d, 0xbe0aa09e08a07e06a, 0xfcd0ef00bfce, 0xf20ee0e20fa0fc0d20c70c20da, 0x1000270dc0d60c40ce0f40e60170a3, 0x1e1000c90d2028, 0xe20270c20d20ec]))))
    (.fork (.fork (.fork (.leaf [0x55049043, 0xfc0ec0e801c00c008, 0x30930a02400c, 0xf00300100f2032, 0x2602c0300d20f70fc0f9029, 0x1e0e40310f60270fc0f40c200f0d00df0ce0d60ca0ec0ea0e20ef100, 0xfe0e20f00fc0c70d9])
    (.leaf [0xb70b3037033, 0xda0d20ce0ba0b20ae, 0xcd90c9005cda, 0xf41000e20fa0100c60f90ec0e6014, 0x100d20f70ea0e20fc0f80c20cb00d02703f0fb, 0xf302a0f50240e5053, 0xee02a0eb0f00c9]))
    (.fork (.leaf [0xe10df0cf, 0x8e08a08404e04a044, 0x53f54004a008, 0x434a4, 0x2601001e03102803c0fc0ea01b0f80f30210fa0ee0560540d1014, 0x1001e0f30fc0d200d0f9, 0xf90260e502e0310280f403910100a0c70c90e00cd0cf])
    (.leaf [0xd10c5071065, 0x68064048044028024, 0xf730e900a, 0xf60ee01e00a0100ea0330140310fc0e20fa0e41000290ec01c0d3, 0xe21000ec0d30c20fc0cc, 0x201000e20390ee0150f00e60410c90310f60f40170f80fc0c20e0, 0xcc0df0c8])))
    (.fork (.fork (.leaf [0x9b095089, 0x7e07207003e032030, 0x3a503d012, 0xe2f16f15, 0x2602c0fc0100f703c0e901400f0d60d40420df0d80c701703a0ca0e0, 0x1e0e40f60270d30fc0f402f03e0c70ed0ea0a3, 0xee0140f00e20110eb])
    (.leaf [0xbb0b905b059, 0x5c04803c02801c008, 0xe73e74100018, 0x2602c0e901e0140f10310f501001c02801a0e7039, 0x410d30f60f30e21000ec038036031, 0x1e0f302802c03c0f700e01a055, 0xe40cc02e02d02602a0f502901d0e70dd0c90fa0580c6]))
    (.fork (.leaf [0xa109d02101d, 0xc00ba0a60a009a086, 0xb1d0af00a, 0x3605501e03c02c01a01403f0d30f60f90250e40e70f4059, 0x1001e0d203102402803c0260fc0f60f30e90f800d0f40d10e001c, 0xea0e40290f40dd0c3, 0xee02a0f90260c90fc0330f0])
    (.leaf [0xf90f1099091, 0xe00d80c00b80a0098, 0x380f80330e60200c60d3100, 0xe20ee00c0ea02003b02b0df0c20db, 0x1001e0f30e50f70c302c, 0x1e0ec0c90e00d30e9027014028, 0x2a304027]))))

private def clauseTable117 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x3b037029, 0xdc0cc0c801c00c008, 0x2c9029008, 0xf80f60160ee00e, 0x2901001e03100e0d2, 0x400f30240f502a0eb053, 0x2802603c0e90f50f9055])
    (.leaf [0xab0a702b027, 0xd60ce0c40b60ae0a4, 0xca5ca60c200c, 0xd30e40f60fc0e1, 0x1001e0d20271000ea0f40ec0e200d015, 0x4905403305f061, 0xee0f902702e0c80eb0f10320300100e20fe0c7]))
    (.fork (.leaf [0xe10d10c5, 0x7806e06a05804e04a, 0x4ed049010, 0x99083039, 0x2602c0100d201b, 0x1001e0f30fc0f50c6032, 0xee01402a0f9])
    (.leaf [0xff0ed05f04d, 0xf60ec0d60cc01600c, 0xeddede0ee00a, 0x2602c0f20f80ee, 0x1001e0f30e50f60d202602a0e90f40310fa0150f9, 0x1000ec0fc0e203d0f00c20d20390c900e0fe0fa, 0xe20cb0c20ea])))
    (.fork (.fork (.leaf [0x8107d071, 0x76074064036034024, 0x37d02700937e, 0xe9ebaeb9, 0xc20f60de0f80ee0d00a20bd0bb0b80c1, 0x400f30e40f60380e00f40c60ca0c40e30da0c10b70e90d4, 0x1402600a0280e90f50c70cb])
    (.leaf [0xb70a9057049, 0xf80ec0e80d80cc0c8, 0xe7003e40, 0x2c0f8e5f03603100b0e20ee0ebe660e7, 0x1001e0f70270f30300240320140e40f50e9, 0x1e1000270f20e40ee0fa, 0xee0cc]))
    (.fork (.leaf [0x7f07701f017, 0xbe0b40b007e074070, 0xa9003a9e, 0xcddaa, 0xe60100f40ea0f30290300f900c02a1000e80c6, 0xea02d0e40ee02f00b0cc00d0290c60c80d80a3, 0x1502a0f90260e50c90fc0f50330e10c30ec1000ea05201a03d])
    (.leaf [0xf10e5091085, 0xcc0c80ac0a808c088, 0xee0ce0d00eb0c20da0e2, 0x2602c0f20ee0330fa01e, 0x2702b0ca0d40c60c40a40b4, 0x1e0eb0ec0c90e00270140f30e2, 0xec0a20e20ac0bc]))))
    (.fork (.fork (.fork (.leaf [0x5b05704b, 0x48046044028026024, 0x32d32e03a012, 0xc60100d20d0, 0x2602c0300d20fc011, 0xe40f60fc0a40ab0fa0bc, 0xee0140e50c9028100026])
    (.leaf [0xdd0c703d027, 0x1000ec0e60c00ac0a6, 0xd17d180060c6, 0xf0270e80110ea02d0f20fe0e20fc0310f401d, 0x1001e0410d20f300d0ea0e50fc, 0xeb0270c203f0e70de0ca087, 0xe402f0260fa10001c0c90f60db01a0e703a]))
    (.fork (.leaf [0xff0f70e7, 0xa008a08208006a062, 0x59105701e, 0x44f02b, 0x3601001e0410311000fc01a0c900d0fa05605404504900fc820d1, 0x1e0400e40fc0f40c70c20f60e002903f0de00f0ea1010e80fa02b00d03c0ca01a00b0170ee0f90cc0600590550d40d60d80da, 0xee0f602e0fc03c016])
    (.leaf [0xd70d3077073, 0x72070052050032030, 0xf970e7011f98, 0xf900c02401e0e702a054048, 0x1001e0e50e21000ec0270290d30310ea0f900d0fc0c3, 0xf60390f80d60d80a3, 0xe20290ea027])))
    (.fork (.fork (.leaf [0xb50a90a3, 0xf40f00e6034030026, 0x43143202c008, 0xea90f4eaa, 0xd0310fc0c903d0fa01c0d1, 0x310fd0250290a40a60a80bc0e7091, 0xee0140f0])
    (.leaf [0xd30cb05304b, 0x5e05c03e03c01e01c, 0xe930f501a, 0x1e01c03f0dc02f04904f0cf, 0x1001e0f30e50240f70d20260f50e903103900c03f01b0dd0e0, 0x1e1000270ee029f720f40f600d, 0xe20f102702b0c90fc]))
    (.fork (.leaf [0xbf0bb01f01b, 0xde0d00c209e090082, 0xc490c700bc4a, 0xfa10002903b0e20e00c9, 0x1001e03c0fc10001d0e00da0f90f00fe03a01a00f, 0x1001e0310260fa0ee00d02e0d2, 0xee02a0270240fc03c03001c0c20e00f70f3])
    (.leaf [0x3c02c02801c00c008, 0xf40ea0d40ca0b40aa, 0x3605403401404b01f0f70f20eb, 0xe40f40150d40c40a3, 0xe40270f40e60150a3, 0x1e0eb0ec, 0xb00ce00f0d002f0f40400e61000e80e40290270fd]))))

private def clauseTable118 : Words :=
  .fork (clauseTable116)
    (clauseTable117)

private def clauseTable119 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x41031025, 0x5805604e01801600e, 0x1d90e90291da, 0xf201a0fa03203a, 0x2c0f300c02403a0fc01c0fa03c, 0x1001e0e40310f70ea0e20c20270fd0f40290d30cb0c9, 0x345, 0x0])
    (.leaf [0x9f09903f039, 0xd00cc0c20b00ac0a2, 0xc8f0d7014, 0x270ef01e0f30ec0fc0200e800a0f00f901402d03203e05f061101, 0x1001e0d20240280f30e90e50ec0e202a01a0ef02e0c200e, 0x160ee02e0f600e, 0xee02a0f90c90e20fe]))
    (.fork (.leaf [0xbd0b90b5, 0x76074064056054044, 0x4cd04900f4ce, 0xeef51f52, 0x2602c0100f70e9014, 0x1001e0f30fc0f50d10c60ea, 0xee0140f60e20f90c9016])
    (.leaf [0xef0e904f049, 0xf20e60d20c6012006, 0xec90fd014, 0xa03102803b, 0x1001e0f30e50330d20260e90f5, 0x36002602f, 0xe20cb0ea0c202a0260fc0cd0e802e0300150ec])))
    (.fork (.fork (.leaf [0x7b06d06b, 0x8006c06204002c022, 0x36536603000e, 0xb170abb18, 0x240f30d30330f7041, 0xca0c20ce0a20de0c10aa, 0xee0fe0c80270290f00110e20d302f0c3])
    (.leaf [0xb90a3059043, 0xf60ee0e40d60ce0c4, 0xe270f1009e28, 0x310e202b0ea0c20ca0f00d00a2, 0xe40ee00b0ea00f0dc01d0fc0c40a4, 0x1e1000270f20e40300ee014, 0xf10cd0f90e70100d3059]))
    (.fork (.leaf [0x6d06b00d00b, 0xbe0b20a807e072068, 0x9d108d0099d2, 0xdcd0c7, 0x10030036014016, 0x1001e0ea03102610000f0d20c3, 0xee02a0f90260e50c90fc02e0f50330e0])
    (.leaf [0xfb0f507b075, 0xc60c40a60a4086084, 0x323, 0x2602c0f20ee00d033, 0x1001e0f30e50310ea0c300d, 0x1e02e03a0f30f50ef032055, 0xe20ec0ea1000a2]))))
    (.fork (.fork (.fork (.leaf [0x5f057047, 0xf80f60ee01801600e, 0x323023008, 0xd80d20ce00e, 0xf71000e20fc0e00de0da0dc0c2, 0xf60fd0d00d80ce0d60ee, 0xb0a40af0acb190a7])
    (.leaf [0xc70c3027023, 0xfe0fc0e20be0bc0a2, 0xcf70cb005cf8, 0xf0e80110290fe0e401f0a20e20310fc0c20ce0d001d, 0x1001e0410d20f30f700d0ec, 0x1e0100271000d30ec0ef0c20320e2, 0xee0f80f002e0390fe0f20c60f6]))
    (.fork (.leaf [0xf50e90e3, 0x9e08a08805e04a048, 0x57b045008, 0xadf0ab, 0x2601001e0410310f70fc01b0d2, 0x1e0f30fc0270c60e00f100f10102a01a0da, 0xee02a0f90260f60e50eb02e])
    (.leaf [0xd10cb07106b, 0x7e06805e04803e028, 0xf81f820fc018, 0xee01e00a0200ea03301a0fe0e204102b0d3, 0x1001e03203a0df0c701a052, 0x2d0e70330d201d04e0420520f900f0d805004c0b20b804605c090, 0xe20ed0e80e5])))
    (.fork (.fork (.leaf [0xa109d08f, 0xf40e60e4034026024, 0x3f10230053f2, 0x1f0bf0a5, 0x210d60c40170a30a1, 0x1e0e40f60270ea0f40ca0c40c80dc0c70e60a3, 0x2702f0a308408f])
    (.leaf [0xdf0c505f045, 0x5a04e03a02e01a00e, 0xe850e300c, 0x2602c0e901e0140f101001c0280e703c03a01a, 0x1e0d30f60e402703003f0ef00f0e20ec0fc0e80eb10001400a, 0x1e1000270ee02900c0e80e20f60eb, 0xe20f10e900a]))
    (.fork (.leaf [0xbb0ab01b00b, 0xb20b00ae09209008e, 0xc3003c24, 0x270ee01e02b0c603f0d30ea1000e20fa0fc0fe02903b0c800f0e0021, 0x1001e0410c90310260fc0e50f30ec0e90f800c0d101b00a01c0fe, 0x1001e0ea100033, 0xee02d0e20c20ea02f0fa0cd])
    (.leaf [0xff0f909f099, 0xf40e40d40c40b40a4, 0x1000e202d0330410ec0d3, 0xf70ef03602e0e701600e047, 0x1001e0f30310f70c30fc0d2, 0x1e0ec0d30f30fc0d90df029014, 0x3102a027025]))))

private def clauseTable120 : Words :=
  .fork (.fork (.fork (.fork (.leaf [0x4103f02f, 0xd80d60ce01801600e, 0x2ed02900f2ee, 0xa0ca0c80d8, 0x2602c00c0fc, 0x1e0e40f60270fc0ec0ea02d02f0ce0ef0d60e80ca0c40a3, 0xee0fe0e210002d0330410e00f200f0d20cd0c20ce03f])
    (.leaf [0xbb0ab03b02b, 0xd80cc0c80b80ac0a8, 0xcc1cc20c200a, 0x270f70100c602c0f80f301a0300f501e01402b055, 0x1001e0d20f70ea0e20fc0c200d015, 0x3c0f302c0530f7055, 0xee0f80eb0f00c70cd02e031]))
    (.fork (.leaf [0xdb0d70c9, 0x8e08a08204e04a042, 0x50d50e05a012, 0x4964964a, 0x2601001e03102803c0f70fc0c90ea01b0f90f50e70f300c0d10cf014, 0x400e40fc0f40f10380270290c20de02c00f0da0e00ec02a0dc0fa0e60cc0ca0ce0ea, 0xf00eb0100ed])
    (.leaf [0xfb0f705b057, 0xf60f40d60d4016014, 0xf310e3005f32, 0x2601e0ef0f400a0ea014, 0x1001e0f30e50330d2026, 0x1e1000eb0e90ed014, 0xf00cb02ac250cd0eb0f90e70f60c901d0d60d402600a0490d80d0])))
    (.fork (.fork (.leaf [0x99091085, 0x78072068038032028, 0x39939a006028, 0xc8cfacf9, 0xea1000410e00de0d402a0b40f40fe, 0x1001e0f30310fc0c60ec, 0xf00410310330f50e70fd0cc0e00f61010b20b60ac0be0c00bc0ff0b40a60b0])
    (.leaf [0xbf0af05f04f, 0xfa0f20ee0da0d20ce, 0xe650ed00be66, 0xf801e0ee0140ea0fa0e20310100290c20c70f60c9, 0x1e0f70270e90f10300240f902e00a02a0ee054, 0x1e1000270f20ee0fa0d3014, 0xff]))
    (.fork (.leaf [0x8d08b00d00b, 0xbc0a80a409c088084, 0xadfae00aa008, 0xf70e904b057, 0xc90e21000f40e00ea0ca, 0x1001e0ea03110002b00d0d2, 0xee02a0f90260e50c90fc02e0330160e0])
    (.leaf [0x1010e90a1089, 0xd20ce0b20ae09208e, 0x1e048052, 0x2c0f20e20ee00c0290330410fc01f0fa0d21000da, 0x1001e0e50e21000ec0270290d30310f60eb0fc00d0c9, 0x1e0eb0ec0c90e00d20f30ee, 0xe20ec0a20bc]))))
    (.fork (.fork (.fork (.leaf [0x5d059055, 0x52050046032030026, 0x34302900b344, 0x58048052, 0xfc0c90e20dc03b0fa029, 0x100e40f60270ec0e20d40d002d02f0c90c20ce0c70cc0a30ee, 0xee0e50c90100290270f20eb0f0])
    (.leaf [0xd50cd03502d, 0x1000f80ea0c00b80aa, 0xd8fd900060d0, 0x270100c602c03c0f30303200f801e01401a0f70f40e7052020, 0x1001e0d20300f30f600c0260e50f5, 0x100f20e9f6d02402ae660e40ed, 0xee02e0eb0f1]))
    (.fork (.leaf [0xfb0f70eb, 0xb00ae0a207006e062, 0x4f003648, 0x111b6, 0x26054014046, 0x1001e0f30f70c60f002e, 0xee0f90260f602f0e20fa0fc0400f0])
    (.leaf [0xeb0e706b067, 0x9e08207e06205e042, 0xfb30eb00ffb4, 0x2602c0f20f6, 0x1e0e202702f0f70ea0f80c60c40c80a20c10a40fe0b50ee, 0xc90a40b40ca0c40ae0aa, 0xca02901d02602b0c90dd038])))
    (.fork (.fork (.leaf [0xbf0b70a7, 0xf80f60ec03803602c, 0x44b02f00544c, 0xeaf34f33, 0x2602c0fc0f70e9, 0xf30e40fc0f502402d0330d3, 0xee0140f602a0e20eb0c90c70f3])
    (.leaf [0xe10d1061051, 0xf80ea03802a01800a, 0xea50f100e, 0x470490430c80c60c40a3, 0x1001e0f30e50330ea0d20270e90fa0560310140f5, 0x111000ef0e40e90ea00c0e2, 0xe40ea0e80fc0290ca0c40c60150d40a3]))
    (.fork (.leaf [0x99087039027, 0xcc0c80c608c088086, 0xc7003c60, 0x270f702c03c0f30510ed053, 0x1001e0410d20310260f30d10f7, 0x1001e0311000260fa0ee02e, 0xee0e50f00e2c7f0e00e600a0c20ea0cd01a0d2])
    (.leaf [0x3803602e01801600e, 0xf60f00d60d00b60b0, 0x360f80380f6016, 0xf20320fe0fc0ea0fa02000d0f40261000e4, 0x1001e0e40310f70ea0e20c20270fc0290d30fa0ed0f40c6, 0x1e0e50c90140fa0d2, 0x3f]))))

private def clauseTable121 : Words :=
  .fork (clauseTable119)
    (clauseTable120)

private def clauseTable122 : Words :=
  .fork (clauseTable118)
    (clauseTable121)

private def clauseTable123 : Words :=
  .fork (clauseTable115)
    (clauseTable122)

private def clauseTable124 : Words :=
  .fork (clauseTable108)
    (clauseTable123)

private def clauseTable125 : Words :=
  .fork (clauseTable93)
    (clauseTable124)

private def clauseTable126 : Words :=
  .fork (clauseTable62)
    (clauseTable125)

private def database : Words := clauseTable126

private def hints0 : List Nat := [
  0x82d2e74b99, 0x8e62e74b9c, 0x8602e74b9c,
  0x8152e70b9a, 0x82c2e70b9a, 0x12e64b9a,
  0x22e64b9a, 0x2050b9c2e6cba1, 0x20acb9c2e6cba2,
  0x85f21788ac23b88ad23c08ae2174b9b2e80b9a2e64b9c, 0x715063c193, 0x6e50cf43392e8cba4,
  0x1f681d40b38b99, 0x1e21f547d6, 0x5bf08dc23d0758b9a,
  0x6210286e50c044250c1813f1c881891c844492e6cba32e90b9c, 0x1128ba9063cbad2e8cb9b, 0x2ea1c8471d2e6cb9c,
  0x17c1a50693, 0x43504e8305, 0x45866b19a066a07501d12e64b9a,
  0x2771c8c7192e6cba4, 0xba442110a43390ba8baf1c74ba32e6cb9c, 0x1f04131048bb40048bb31c74b9c2e8cb9b,
  0x3211124495018c3220c8cb9b, 0x1f04131048bb6004844c05e0bb50634507005c0162e70ba32e6cb9d, 0x33510846e50c0442504fc72206247211124ba92edc3f1005c0271004ba32e90b9b2e70b9d,
  0x5d444811284452ee0b9c2e8cb9b, 0x2e9c8f1, 0x4f7060c190,
  0x4e805a418d, 0x4f705e8171115844b2eecb9b, 0x6210444052e70ba32e90b9b,
  0x124833a01cc07c, 0x2ef84122e8cb9c, 0x1671398504,
  0x5f850713ec0170058848211c8462114b9c2e68b9d2e64b9b, 0x8ef23b8bba2e70b9b, 0x2178bb92174bae0fc40172e68b992e70ba32e90b9d,
  0x11181670594b9b, 0x113017605d4b9b, 0x33c1bb46e52e90ba3,
  0x1521a74727099c2732e70ba4, 0x1a10044032e8cb9d, 0x5c44501110165139017e2f04bc20058848211c8462114b9c2e6cb9a2e74b99,
  0x17511284481114b9b2e8cb9c, 0xbc00c88339, 0xb4d2d30b4f2d2c17a2e6cb9a2e70b99,
  0x4bc6a01af86c1, 0x5c845211444452e70ba32e90b9b, 0x28e1c8c7192e6cba4,
  0x7c1220bc00cb8322, 0x122007301f0bc0, 0x10ac3010c107202e6cba3,
  0x42d05442732e70ba4, 0x4cc6a010d4436050013f, 0x3451b9c6e52e8cba4,
  0x3011c847202e6cba3, 0x6be050427310dc42d2e90b9c, 0x217c85e009c85d23b87130fc48ef00c801723b48ec2e6cba02e68b992e8cb9c2e90b9d,
  0x2f407201c44b9b2e8cba4, 0xa802a08a7f050ca7e10d8151055c6971d142772a0cb9b2e70b9a2e64ba4, 0x1f04102f0032e0c88b9c,
  0x5711dc4951260323018c0170058b9d
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkBlock database 2973 hints0 = true := by
  decide +kernel

private def hints1 : List Nat := [
  0x104007301f0b9c, 0x28e1c8c7202e6cba3, 0x6920a3826209fcb9d,
  0x6e12446d4005c0162e90b9d, 0x4fc42b1a502ed09c8b9b, 0x1a5013b04fc42e10d4271098026c2e70b9d,
  0x5b0bda115cba4, 0x50105e817f, 0x501060c190,
  0x122006f01a8bc0, 0xa9e2a74aa12a7016713a450105c4aa22e6cb9a2e70b99, 0x11e405b01a401a0050b9d,
  0x1584791248060017440b1058be900680142e6cb9d, 0x4e70c5c034126049a0190066005c4790058b9d, 0x1b94316015c49a11e40170058ba32e90b9d,
  0xbc00c8c33a, 0x49a0ca43271390167, 0x691055014b10a04292e6cba3,
  0x4c6e8112832905b01802e6cba3, 0x102c0690170b9b, 0x14c10b042b109cb9b,
  0x101405c01b8b9b2e70ba3, 0xbc1141c0170058b9d, 0x106c057016047912683260ca4ba4,
  0x323126840e015c05a1b5047600580180fb4017212c84a212084721188452e70ba42e68b9d2e64b9b, 0x6e52e90ba3, 0x4242e70b9b,
  0x1bd8b9b, 0x1cdcba4, 0x1b2cb9b,
  0x6fb2e90b9c, 0x1cd4ba3, 0x1000ba4,
  0x1c2cba4, 0x1c5cba4, 0x1050ba4,
  0x1cf8ba3, 0x1be4b9c, 0x117cba3,
  0x1080ba4, 0x1bf4b9c, 0x1064ba4,
  0x1c4cba3, 0x115cba4, 0x1138b9c,
  0x1d14ba4, 0x7202e8cb9b, 0x73d2e90ba3,
  0x71d2e70b9b, 0x1104ba3, 0x10c0b9c,
  0x4442e70b9b, 0x1be0b9c, 0x1c78b9b,
  0x42a2e8cb9b, 0x114cb9c, 0x6c82e8cb9b,
  0x1b98ba3, 0x40d2e90b9c, 0x6f12e70b9b,
  0x44f2e90b9c, 0x1184ba3, 0x1040b9c,
  0x4482e8cb9b
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkBlock database 3037 hints1 = true := by
  decide +kernel

private def hints2 : List Nat := [
  0x3e82e8cb9b, 0x3e42e70b9b, 0x1c48ba3,
  0x1b50ba4, 0x1ca0b9c, 0xfccb9c,
  0xfb0b9b, 0x1ce4ba3, 0x10b8b9c,
  0x1cb0ba4, 0x1144ba42e8cb9c, 0x1b28b9b,
  0x1094ba32e70b9b, 0x10acb9b, 0x1150ba4,
  0x104cb9c, 0x101cb9b, 0x41e2e8cba4,
  0x1180ba4, 0x45e2e8cba4, 0x6c52e70b9b,
  0x3ea2e8cb9b, 0x1c14ba4, 0xfc4ba42e8cb9c,
  0x42f2e90b9c, 0x1030b9b, 0x1b84ba3,
  0x106cba4, 0x109cb9b, 0x1130b9b,
  0x1b30b9c, 0x116cba4, 0x1114ba32e70b9b,
  0x1118b9b, 0x42d2e90b9c, 0x10fcba3,
  0x1cc4ba4, 0x4082e8cb9b, 0x40f2e90b9c,
  0x1140b9c, 0x1b9cba3, 0x102cb9b,
  0x4322e8cb9c, 0xf9cb9b, 0x10c4ba42e8cb9c,
  0x10b0b9b, 0x10f0ba3, 0x107cba3,
  0x44d2e90b9c, 0x1c94b9c, 0x1c34ba3,
  0x1038b9c, 0x1164ba4, 0xf94ba32e70b9b,
  0x44a2e8cb9b, 0x1018b9b, 0x1bf0b9c,
  0x1084ba3, 0x1c00ba4, 0x1b44b9c,
  0x10ccb9c, 0x1d0cba4, 0x1100ba4,
  0x1070ba3
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkBlock database 3101 hints2 = true := by
  decide +kernel

private def hints3 : List Nat := [
  0x10ecba4, 0x1bacba4, 0x43e2e8cba4,
  0x1024b9b, 0x1098b9b, 0x1c88b9b,
  0xfd0ba4, 0x1ca4b9c, 0x1bc8b9b,
  0x1b64ba4, 0x1b24b9b, 0x3ed2e90b9c,
  0xfdcba4, 0x1c84b9b, 0x1bdcb9b,
  0x1bd4b9b, 0x7272e90b9c, 0x7262e8cb9c,
  0x4282e8cb9b, 0xfa4b9b, 0x6cf2e90b9c,
  0xff0ba3, 0x1b1cb9b, 0xfe4ba4,
  0x7112e90ba3, 0x1bccb9b, 0x1c90b9c,
  0x112cb9b, 0x1b74ba3, 0x10d0ba4,
  0xfecba4, 0xfacb9b, 0x1b18b9b,
  0x1c8cb9b, 0x1044ba42e8cb9c, 0x10dcba4,
  0x111cb9b, 0x1b40b9c, 0x1bb4ba4,
  0x40a2e8cb9b, 0x1124b9b, 0x3ef2e90b9c,
  0xf98b9b, 0xfb8b9c, 0x1c64ba4,
  0x1014ba32e70b9b, 0x10a4b9b, 0x1b7cba4,
  0x1170ba3, 0x6f42e8cb9b, 0x1004ba3,
  0x4042e70b9b, 0x1cfcba3, 0x10e4ba4,
  0x1c7cb9b, 0x3fe2e8cba4, 0x105cba4,
  0x2b70b9c, 0x984b9d, 0x29f0b9b,
  0x2714b9a, 0x2e38b9c, 0x82e2e78b9a,
  0x2ca4b9a
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkBlock database 3165 hints3 = true := by
  decide +kernel

private def hints4 : List Nat := [
  0x2a18b9b, 0x6dcb99, 0x2730b9a,
  0x898b9d, 0x82a2e98b9a, 0x2ae8b9a,
  0x2690b9b, 0x24c8b9a, 0x22b8b9b,
  0x2da4b9c, 0x2ac4b9a, 0x6d8b99,
  0x2b60b9a, 0x24ccb9b, 0x23b4b9a,
  0x2e2cb9a, 0x2808b9b, 0x7c8b9d,
  0x2c40b9a, 0x29dcb9a, 0x26f0b9a,
  0x2458b9b, 0x2be4b9c, 0x2734b9b,
  0x1b42e68b99, 0x289cb9a, 0x2b40ba4,
  0x2a24b9c, 0x2990b9c, 0x26acb9a,
  0x2940b9a, 0x1d12e68b99, 0x2264b9d,
  0x8132e94b9a, 0x2984b9b, 0x2d94b9a,
  0x2d20b9a, 0x20bcb9b, 0x2d98b9b,
  0x8a4b9d, 0x2af8b9c, 0x2448b9b,
  0x28a0b9b, 0x2de4b9c, 0x287cba3,
  0x2778b9b, 0x2c44b9b, 0x2d34b9b,
  0x25dcb9b, 0x2d30b9a, 0x2cd8b9b,
  0x2e0cba3, 0x754b9a, 0x2dd4b9a,
  0x2158ba3, 0x211cb9b, 0x74cb99,
  0x28e8b9b, 0x2980b9a, 0x2464b9c,
  0x2300b9b, 0x2128b9c, 0x2c50b9c,
  0x27acb9b
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkBlock database 3229 hints4 = true := by
  decide +kernel

private def hints5 : List Nat := [
  0x750b99, 0x2cd4b9a, 0x75cb9a,
  0x2aacba3, 0x2578b9a, 0x2178b9a,
  0x2dc4ba3, 0x2e5cba3, 0x2a84b9c,
  0x230cb9c, 0x2950b9c, 0x2404b9b,
  0x250cb9a, 0x222cba3, 0x29d0b9b,
  0x2a78b9b, 0x2ca8b9b, 0x2a14b9a,
  0x2c18ba3, 0x2a00b9b, 0x2ce4b9c,
  0x894b9d, 0x28e4b9a, 0x2804b9a,
  0x257cb9b, 0x2b28ba3, 0x2250b9b,
  0x2840b9a, 0x994b9d, 0x2784b9a,
  0x22a4ba4, 0x22fcb9a, 0x2454b9a,
  0x23b8b9b, 0x2d04b9b, 0x21e8b9a,
  0x2444b9a, 0x22c4b9c, 0x2a48b9b,
  0x251cb9c, 0x224cb9a, 0x29e0b9b,
  0x273cb9c, 0x2e30b9b, 0x2d00b9a,
  0x97cb9d, 0x27a8b9a, 0x2a44b9a,
  0x2aecb9b, 0x2510b9b, 0x268cb9a,
  0x26b0b9b, 0x758b9a, 0x2608b9b,
  0x29ccb9a, 0x85f2e80b9b, 0x25d8b9a,
  0x2774b9a, 0x2400b9a, 0x25ccb9b,
  0x2700b9c, 0x7ccb9d, 0x2bd8b9b,
  0x225cb9c
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkBlock database 3293 hints5 = true := by
  decide +kernel

private def hints6 : List Nat := [
  0x8e52e7cb9b, 0x8e02e68b9d, 0x2d24b9b,
  0x228cba3, 0x2944b9b, 0x2a74b9a,
  0x2844b9b, 0x2ba4ba3, 0x22b4b9a,
  0x21f8b9c, 0x28f4b9c, 0x890b9d,
  0x8462e68b9d, 0x2384b9b, 0x2bd4b9a,
  0x2850b9c, 0x29fcb9a, 0x2390b9a,
  0x7d8b9d, 0x2d3cb9c, 0x24d8b9c,
  0x6e4b9a, 0x21ecb9b, 0x28acb9c,
  0x2a08b9c, 0x26f4b9b, 0x2d80ba4,
  0x29ecb9a, 0x760b9a, 0x25c8b9a,
  0x2d68ba3, 0x2ac8b9b, 0x220cb9d,
  0x27b8b9c, 0x2604b9a, 0x988b9d,
  0x980b9d, 0x2718b9b, 0x6ecb9a,
  0x2dd8b9b, 0x2b64b9b, 0x2788b9b,
  0x2a7cb9c, 0x70b9d, 0x2d38b9c,
  0x2688b99, 0x29d4b9c, 0x2d28b9c,
  0x2cd0b99, 0x2a1cb9c, 0x2440b99,
  0x2800b99, 0x27b0b9c, 0x2cacb9c,
  0x2770b99, 0x283cb99, 0x2ddcb9c,
  0x2694b9c, 0x60b9d, 0x26b4b9c,
  0x2574b99, 0x245cb9c, 0x2600b99,
  0x5cb9d
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkBlock database 3357 hints6 = true := by
  decide +kernel

private def hints7 : List Nat := [
  0x29d8b99, 0x237cb99, 0x26f8b9c,
  0x2174b99, 0x2bd0b99, 0x2780b99,
  0x2d2cb99, 0x260cb9c, 0x25e0b9c,
  0x20a4b99, 0x2dd0b99, 0x297cb99,
  0x2208b9d, 0x22f8b99, 0x2710b99,
  0x22bcb9c, 0x2948b9c, 0x20c0b9c,
  0x2408b9c, 0x2c3cb99, 0x25c4b99,
  0x6cb9d, 0x272cb99, 0x2cfcb99,
  0x28e0b99, 0x23bcb9c, 0x2388b9c,
  0x28ecb9c, 0x23b0b99, 0x2114b99,
  0x2738b9c, 0x18b9a, 0x54b9d,
  0x29e8b99, 0x2048b99, 0x29f8b99,
  0x29e4b9c, 0x238cb99, 0x27a4b99,
  0x2450b99, 0x23fcb99, 0x205cb9d,
  0x50b9d, 0x2848b9c, 0x2260b9d,
  0x29f4b9c, 0x2a70b99, 0x271cb9c,
  0x244cb9c, 0x25d4b99, 0x2254b9c,
  0x2d08b9c, 0x64b9d, 0x2248b99,
  0x2bdcb9c, 0x2a04b9c, 0x2514b9c,
  0x278cb9c, 0x2accb9c, 0x2e28b99,
  0x14b9a, 0x1cb9a, 0x24c4b99,
  0x2a40b99
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkBlock database 3421 hints7 = true := by
  decide +kernel

private def hints8 : List Nat := [
  0x22b0b99, 0x68b9d, 0x2a4cb9c,
  0x2120b9c, 0x28a4b9c, 0x2898b99,
  0x29c8b99, 0x2b5cb99, 0x2ca0b99,
  0x2988b9c, 0x2580b9c, 0x2328b9d,
  0x25d0b9c, 0x2c48b9c, 0x26a8b99,
  0x2ac0b99, 0x26ecb99, 0x2ae4b99,
  0x2a10b99, 0x2af0b9c, 0x2cdcb9c,
  0x22e8b9d, 0x2b68b9c, 0x277cb9c,
  0x21e4b99, 0x293cb99, 0x23ccb9d,
  0x2d9cb9c, 0x2d90b99, 0x2508b99,
  0x2d1cb99, 0x280cb9c, 0x58b9d,
  0x21f0b9c, 0x2fcc323, 0xc5405b0180,
  0x1713114c3e, 0xc35367cd58, 0x1e21fd46683378cbd,
  0x4447fb1fd4804, 0x6203448cd2, 0x5486bb1ae86b909f8bce,
  0x3f866919b0663, 0x80007a41ed, 0x11d19ac63b045c231189c624,
  0x10519c462b18a4d293284cbd, 0x16c31e4456, 0xcf0c8530dc31d01fcbc71c58dc3,
  0x26a1d046a20c04302, 0x4f4c1430a8c70, 0x1248dce01ccc850c7407f0200172,
  0x1248dce01cc07c2fdcdd03574dbe3620172, 0x31c2ed047a0188080015cbf730e0d5d36f8bc0, 0x68f0a3827a3504dd2008c5022f301833574bc9063417e058cbbf0094dbe,
  0xc8c0ba42ea, 0x32302fd0c14c6e37503212fdcc38, 0x3194170054013c2ebc68d1a3cbdd09e8d413620dd51c38dd332140672f00bbf058c17e0634dbe370cd5d00940272f24dcf,
  0x54068e1a3468f05c016105e427a3504dc12f2cc2831d8dd63574dcf, 0x31d2fdcbc43574c85019cbc0, 0x1a5c27609dcc98,
  0x1e6197865c, 0x7f2090025c, 0x18a4d2933cccbd3768ddb09f06a41d2015604c429a,
  0x1e8197065f
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkBlock database 3485 hints8 = true := by
  decide +kernel

private def hints9 : List Nat := [
  0x62934a4cf332f4ddd0490ddb1a3c1471d20012, 0x19582400970ddd, 0x62934a4cf332f4ddf04906970a60dde,
  0x3780c2b3770dd9, 0x1adc147054c7460a600121d047160cf4493378407d32304920c0407301f05063760c3536f8dc335740253454027373c171059cc1b05c8bcb, 0x1ccbe1,
  0x2f78bc0, 0xc670cb833d, 0x706060c190,
  0xc650bb4310, 0x1ac4154052cc2b379cc2a, 0x1a5013f3260272,
  0x30431fcc0c, 0x1a4beb, 0x11e405901f4dbe370cd5d,
  0x41637b0be72f00d8830d4d5d, 0x1a60298055012a312cc2b0c10c84, 0x6a30558131,
  0x69709d8c98, 0x3bc6381f6c64a07a01e2, 0x18fc23a090025c,
  0x7e13378cbd, 0x2981d20746, 0xbe6118cc1b059c16a,
  0xce049313f432d2f98be5370cd5d0cd45010628dbe, 0x1a84931238dc3, 0x32130e0bc0,
  0x3352fdcc38, 0x302417e0634d7d3288d67, 0xc70479311c0570198bf72f00dbe370cd5d,
  0x1244055015c4790ce8dbe370cd5d, 0x2763038c63, 0x4c47e237c0276,
  0x4c87dd3194c6e37f82401990cf332f4ddf05c0dfd305c06537e0bc03240dcf, 0x7a12484910cb433a3574dbe, 0x10d195c62018841e807887d6,
  0x10d18dc64b07746643378d2933cccbd0518e011a3413b055014b32302e9326000f373c00b, 0x18ac24003f463319981ef34e81e8, 0x1501f6ce01,
  0x1f74cf332f4e04380c146055012a052c69c323029804c82fd3194c6e3808c17064406537fcdf82fdcbc0380070e060c165063417e058cc90100800f338cd153678d263298d61370cdbe373c00b2ee8cac35e8bc231d8c353574d6d, 0x2e930a8c70, 0x1703074c1b,
  0x7a320cc72, 0x19241e407a41ed, 0xc2a09dc28e,
  0x1a4812a0bd4c2b12483040ce8bc0060c07b01987161ba8dbe370cd5d0634163, 0x18f31e4c3b, 0xc5a09d82981d1871a,
  0x70e062818c, 0xcbd3720ddd37c8298318c17205a8de037c0156051ce0d1c68012, 0xc1505e0193,
  0xdfb37f0023382c6e22f24ce33584c35370cd5d, 0x14b1a48c2b, 0x7dc34a4cbd,
  0x18a4d2933cccbd, 0x9f068f1a58ddc055012a3764de1, 0xc3b05c8191,
  0xc3701f4081018049b1268dbe370cd5d, 0x36acccc31e4cb005ccd71, 0x3340d87337c8193538db2008cd1c333471534b0ccf0608d62352871631e4e183650d6405cc174,
  0xcd0361ccdf36c88193538c1b13a0182362050031d8dbe370cd5d05ccbcf, 0x354cc9b33b8d093274cad3698d99, 0x3828c7f,
  0x1ea1f5c7d9
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkBlock database 3549 hints9 = true := by
  decide +kernel

private def hints10 : List Nat := [
  0x46c7d71f6c7d9, 0xc810c342781a5469009ccc98, 0x310026c0c34de83194e1f379c1642f007150cf01882f1c02e33fccac35e83f5370cd7730d4d5d,
  0xde72f58bc0, 0xd14c181a542ed09ccc9830a83040ca0e210c40c35, 0x69704fcc98,
  0x12a3848c2a388cc2b388817a2ea01641c58dc300b8c35, 0xd14c181a542ed09cc3283098e210c40c35, 0x55cc8110d8697389426c3508e24059071638806ea00b8cff32b0d7a2ea06e90fd4c350078d8835dc4e92f94dbe370cd5d05e817f386cb8f,
  0x15732044361a5ce2509b0d4238906e9009cd15338cd6130d418f00c87161ba8c6a370cd5d, 0x3231a4c35, 0xb8e2738a0d5d,
  0x2e91a54c260b882713508e1c0c68c470198bec1268bf12f000230ca0c6a0fd46d335e8cac33fce2905a81690574e26370ce1b2e3cd7738a0be536f8d5d, 0x17430f4c1a366cd9a, 0x4e9059c17d,
  0xd1c3630d2c348cd62, 0xf3208c79, 0x5d0c4e3024ca2359cd7d,
  0x554def, 0x31b815704fcc4b30ace30003c18e31f0c8a, 0xbc00ba8301,
  0x1984d2933cccbd, 0x67704342ae1880621, 0x8e866418901dd33481e2,
  0x1a0011a043411b, 0x6b7055014738c0e0d, 0x8cc6a0fd4d7a32b0bc330d4d8835b4dc33574d7d3288d67,
  0x2773038c7f, 0x30a8e3009dcbf2, 0xc7c3668d9b,
  0x3cc3f32181710628501, 0x50c6b910d813d050013f, 0x4ea00d0025,
  0xcdb3684cd538f884b34a8d7b, 0x19cc852f00dd30ce4dcf, 0xdfd1c681700644c15,
  0xc4b0a6029a3194dd913a8023, 0xe1209dcc98, 0x312c15b0a68c6531b8e4305bce390048e412f2400f1408c1a38ac1810630bfc063416330a0dcf,
  0xc4b056c29a3194c6e05bce4338e4e2b, 0x1aa0277052cc0e31ac16e39040123914bc9003c5023068e2b2ff018d058cc28373ce44, 0x2313944fc13f8dc3,
  0x1ab413d04f8bef3260c0e, 0xe112ea4d5d, 0x4f8c2a31c028e,
  0x14c1ab46a8, 0x31681540a68c2a2f2427700b8c353928e4b0048c6b3860d56003cd4530d050238ac173334cd68, 0x1b88e002efcdbe370cd5d,
  0x37d071a, 0x1a4412a055014b, 0x4f8c2a31c0e4f0628e4b3218c6b,
  0x2313944fd, 0x12a1a607410a68156, 0x6980a6012a0550c4b30ace5213a80231c58715,
  0x343305cbf7, 0x31d30b8c39, 0x1371a3868d,
  0x1f4c5f2fdcc843574dbe, 0x213884d2fd0cdb00b8da131a8cd53574d2a35ecd7d3288d67, 0x199423734481ea,
  0x242188c620, 0xcac35e8bba3960c873574d6d3288d67, 0xc8b01a407d1ba86e80c7433d395c02e004ccff3080cac00cc03235e8dbe370cd5d35dc18f,
  0x31d3110c91
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkBlock database 3613 hints10 = true := by
  decide +kernel

private def hints11 : List Nat := [
  0x7339546ea, 0x90867918741ea08dc23d1f5cd15338cd61, 0x66007981e7188ce59,
  0x199023708f4d12, 0x7d709ccc98, 0x26c31e0c0e,
  0x19a8cde3358cbd, 0xc3e05b017e, 0x69309cc2723260d15338cd61,
  0x2fe026c09e0c78, 0xc110608172, 0x322c0690ce831d1ba0e571ba8013004471b3114c112ea418f060418636f8dc3357418d,
  0x4e50594181, 0x18dc27809b072b393c64d043c23c07986641994d2933cccbd3980e6132602723454ce33584273399cc6a00b8d7d3668e283288d673574011, 0x6790798242,
  0x10f1ff867908f423c18b8e6c33cccbd393ce5f1cac26609e0690059ce6b3138c9809c8273399cd9a2f3cce93460d15338cd613618d7031a802e38a0d7d3574ca2359c011, 0x63709e026c, 0xcde324c64e04e813818dc14b1cac68e39b864d08f010f07986641994d2933cccbd3980e6132602723454ce33584273399cc6a00b8d7d3668e283288d673574011,
  0xcd033c8cdf059cd4e39bce6d3138bcf2ce8c3e3288d67, 0x3354cdb35e884d32b084e2ee8be800b802c321c15f38ecd9a30f8bcf30a0be53994d5d35b4dbe34a8d7b, 0x84e213400f336cce31bfccd53454d7a3678cac3498bba3584c3536204e80594e3c2f98dbe34a8d7b370cd5d3298d6d,
  0x3354cdb35e884d32b084e2ee8be800b802c321c15f38ecd9a30f8bcf39c8d5d35b4dbe34a8d7b3138e71, 0xd153678ce33498d61, 0x392018305c819138386ff302800f3668c4e0634163,
  0x13941832f14c11, 0x3031b68c220bd427637e4c2030e8c4b0044d8838c0e3a38b01673334dcf05ecd4a004c50100b8c8731d4ccf05b4e3b3668d9b30f8bcf30a0be53994d643574dbe, 0xc8605c418a,
  0x5944e313dce78003cd882eecc872ff0c35, 0x67708e8240097062407a062204f862038d862138d46ee0cd83371b88c63055014b38c813b04fcc9831ace333038e5105b8187305401238c402313a070e06081650604500141cdbe370ce773678d262f24d9a003ce7439e4d5d3298d6d373c00b, 0x3844e4a38e4e4030ac0122f08502393ce4139101830630e743454d9e3498e793574ca635b4dcf0634163,
  0x9dc6921408c98, 0x38d862018842e938d4bc038cce4d0594e7c1bb83360cdce411b88c630048154052ce3204ec13f3260c7931acc0e39dcdcf06341631c38e7b39e800b366800f39d0e793298d6d370cd5d, 0x1a3c27a3828d412fdc05711e431c32140652f00dfc1b88dd7008cbc21408e4636f8dc339dcbc939d0e793574ca635b4dcf0634163,
  0x55cc0b312cc2b, 0xdd53844e4a39fc716373c18d1c38dc33574bc0, 0x69c04c827a3194c6e3814e021b88dd705b8e410048e802f00e51393416539f817039f4e7b058c18d39e8dcf1008bc9002c00f3668dbe370ce7739d0d153678d2639e4d5d3298d6d,
  0x123054c7c38ec02306384fc391c1821394bc235e8cac2e9c165060c8f230d0db83a04d6d370ce7739e4d5d, 0x4fcc6331acc0e, 0x2f1c7160cd40121b88c1537441723a0c023362018913a050937d4be636f8bc93838e7439e4ca635b4dc33574dcf,
  0x2981c6c6963194e4a054c13e30acc8c3504e4f3924183063cdcf058ce16383018d, 0xe42059c1891c5870e3a14e160048e41058c18d3a10e0e2f2400b003cd9a370ce743454d9e3498e793574ca635b4e82, 0xcd4c671b5c32d37e4d88139416738f05092f98dbe370cd5d,
  0x1a741310558167390cbf21c0c7070044012060cde60640dcf, 0x4fc05c8e513a0c167062470e, 0x3240d9b3620e5138e4e762f144fd,
  0x594e5131144fc05c41723a280113a24e88058c18d3a1cd7a32b0ba700388f231d4db83a18e8239d0e7936f8dc33574ca635b4e77, 0x68e0534143312cc3a3828d41, 0x2f506931a5012b09e027e30a8bf83454ce33584e66,
  0x2311f98623, 0x1a7826609e027e, 0x19c82310794623,
  0xc8b0cf0325, 0x18b023708f4d12, 0x2421f58658,
  0x36c8cd0306cd87337c1662064d4e, 0xdc113a04e53a5000e31d4c34, 0xc1b05ac18b13f416d31985013a504e83560d923270cc335bcd9b312402e3220c1f,
  0x16c13c84fd05e4e960108e9530a0d583648d9b312402e22d0d033298e7422d4c883270cc335bcc1f, 0x54068e1a3468f09e8d41, 0x4e8dcf3248c0d3a6016e13a817805e41700578dc113a04e00038e9431d4c3431d8c283560d9200b4d9b312402e22d0d033298e7422d4c9c330cd6f307c0353a5cc88,
  0x4e8dcf3248c0d3a60c3300383fa0048c31364802d366cc4900b88b4340cca639d08b53270cc335bcc1f00d4c88, 0xe9435144ea334c16e35a0e9a05c016c35584f205e016105e4c283560c9c330cd6f00b4d9b312402e307c0353a5cc88, 0x316815009c81561a3468f09e8d41,
  0xc0f04e8287373cc0d
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkBlock database 3677 hints11 = true := by
  decide +kernel

private def hints12 : List Nat := [
  0xc1b05ac18b3a70e9d0048c3130cc16d05b800e31985011c10d873a5081913a0e9b3a640353a5cd58364802d3454ce33584d9b312402e22d0d033298e7422d4c883270cc335bcc1f, 0x303c15104e8c02373cc0d, 0x23d1f5c7d4,
  0xc5a04d8137, 0x31e31f86da, 0x194c571bb831f0c784830c943222f002f53a88bf83a84c1b09c818b1a34e9c09e8d413a7c16d1c68bcb30cc00e0fe80353560d9200b4d15338cd61366c8b4340cca639d08b53270cc335bc16005dc01230c41733a78c28312402e3220c1f,
  0x6ee01ac05d120c48e0c94322, 0x47601a80553790bc03a9000e3a883fa3560d923270cc335bcc1f366cc49, 0x1a7814a050812d3168c100a34e9f0038c7531d8042,
  0xea513a8ea605acc1b3074e6605d8d9200b4d9b22d0d033298e7422d4c9c330cd6f05801770048c3105cce9e30a0c4900b8c88307cea3, 0xc5a055814a1a3c69e050812d, 0x4e4c1030d8bf8,
  0xc5a05281561a3468f0508ea9, 0x2ec30b46ee, 0x59315c48311c43370c78eab3560c9c330cd6f,
  0x31e30a46ee, 0xeac01d40743ab469439982723aa8d413a88e9f1c68c3300383fa01084f313f8ea7364802d3454ce33584d9b22d0d033298e7422d4c9c330cd6f05801770048c3105cce9e30a0c4900b8c88307cea3, 0x421404500,
  0xd0e328ccc63334ac03528eaf333c16d05b0d64, 0x5a04e113ccc1d3ac0ac23ab817305dc1603a788b4340cca600b802d39d08b53220daf30a0d923270cc335bcc1f, 0x695054413a1a5cc0b0a38d41,
  0x4e8c923034eb2, 0x544c0b1a4c6940a38d41, 0x13a3120c0d,
  0x6d30cb8326, 0x2e5319cc7e, 0x3ad827c3adcc26004429504dcea11a5cc0b3ad028e3504eb537644e10598eb33560c9c330cd6f05ecc312f7c50305b0504328cd0e33181602afcc3d36bcc28364802e00b0c1f3024ca2359cc4935f4eb1,
  0xc440c8c2e51b60c7e3648c1f, 0xc800c8c2e501f46e831a04160cb83263ae4d583648c1f, 0x28e302cc0d3ae80110fe80133ae0bdf011816c37045031410ca33438cc60580daf30a0d9200b002e3124c1f3024abf30f4d7d3288d673ac4c31,
  0x3318db1, 0x16c14244f0328cd0e3aecdaf30a0d58364802e3124c1f3024ebc2afcc3d35f4ca2359ceb1, 0x2a884f03398d4833b4d872064d1c34b0e2d05ccebd3588d9430f4c0930a0d583270cc335bcca2359c02e3124d7d3ac4c1f,
  0x50405d817905d0ebe00b802c3124d7d3ac4d92307cc28, 0x1b0415b04d04431a5068d37a427309c8d15338cd61, 0x4e8c5a1b0414704d068d3a84ec0,
  0x1f0eac30b4bc00c382ec110c69437a427309c802e3454ce33584ead1c6802d, 0x7886401ff0cf3331415b3804c5a05101471a5068d3668012, 0x540c5a1a5c14e055cc8c0a1cea1,
  0x68f0558147, 0xc186e9323030e05106971a3c2850540ea1, 0x1423b0c68d3b18c5a3b14ec23ab471a01084fe3a70d413a7cc33366800f36c4d0e328cdaf35f401230c4d5813cc02d05d4c2800b8d15338cd61,
  0x33c4d3634b81423604c8c1a34de909cc2722a0cd15338cd61, 0x303c2970a1cc0d, 0x3b20c98,
  0x508ec31a342853168ec53668012, 0x2e21b4cc68, 0x62314447f30600730c102f02f00322,
  0xd0f36582ef33a8492323005d36ec31c3b306d331a0ecd1ae86bc0508c2704ac12a33e8ecb3b28ec90fd48b801088b614088b42afc00b3b1cd033454c9c13ccca6338ccc300b802d39d0d613648d6f3560d9a003cc313afc17536c4ebc3438ca336bcc2836ccd7d, 0x75124842301a0321320c31e31a0d73367cc53, 0xc88bd23b3cead1c680410108175,
  0xecf3ab4bd113a803400d4e9413f850205d4d88314ced02f2cd9a3afcc28, 0x13ec27a010068f308c28e010ced13b40d413a7cbcb366800f3afc17536c4d0e328cdaf30a0d7d0048c31314cece, 0x4fcc8c1a50ecc04f013e3b34692050817536c4abf3af0d0e328cdaf,
  0x4f068d1a3ced336c4d0e328cdaf, 0x1e21fd87fc3314bab050868d, 0x692054014a3b54297,
  0x13c1a3468f09e8ed43168ed63b14d413b24c230108502366800f36c4d7d0048c31367cc533b38abf002ced23afcebc3438ca336bcc28, 0x1421a4868f0a38d41, 0x13a303cc70,
  0x124406201584230c544790c70c68, 0x3222f48eda30301271a3c2790a28ed9139c0341400c583b24c0d3b60040308c0433b5cabf002ced23620d9f35ccc533b3801235f4d9a003cc313afc17536c4ebc3438ca336bcc28, 0xc7d00b8d58,
  0x110c157051013a1a5c68f302ce7f0a38c7d3504d9f314cedc3a7cd67002cca23024d9a
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkBlock database 3741 hints12 = true := by
  decide +kernel

private def hints13 : List Nat := [
  0x8b622d08b8340cc9c002c4fd3298cc33b1c02e39d0d6f3560edb36ccd7d3b74db13438ca336bc17530a000f30c4ebf, 0x672f48ecf, 0x3b7cead1c68175,
  0x13b3b1072b309c68d350427a3b245022afc00b3b80c2300d003513f4d9a3af0d7d0048c6d367cc533b78edb3b74db13438ca336bc17530a000f30c4ebf, 0x4e43a500343b60ee03a7cd7d3620c6d367cc533b6c040308c0430048edd36c4d0e328cdaf05d4c28003cc313b78d9a3afcee1, 0xec91400ed805c0abf115400b3b88c23010cee131b4d9f35ccc533b78edb0048d7d3b74d9a003cc313afc17536c4ebc3438ca336bcc28,
  0x3288c09359cd7d, 0x370cd49, 0x508ec31a34ec63ab471a31680423b144fe3504e9c3a7cd9a3b9002e0048edc003cc313454ce33584c3300b4ee5,
  0x3a70e9d13f450205dc1853b98e6630a0c1b3668c1d3b8cee400b80123b7000f3afcc313454ce33584c3300b4ee5, 0x206c819, 0x3168285051c6c1309c12b33e8ecb3b241770fd46ff31608b822d88b4002cee73998d873ba0d033454c9c0048ca6338ccc33b70e743584d6f30a000f30c4db3381cd9a3afc81c3074ee33b90ee5,
  0x65108cc830c7c31e31a0ee5, 0xc88bd23ba8ead1c680410108177, 0xeea3ab4bd113a803400d4e9413f85023bac17730a0d9a3afcee43620c53,
  0x19cbd23ba8ead3abc03400d4e9413f44e83bb0d9a3afcee435ccd88314cee5, 0xed83a74e94141c4e60100c23010ceed003cc31306ce073668ebf35ccd873ba0d88314cee92070c1d3b8cee4, 0xe9d1400ed80614c7d3b740123bb800f30c4c1b381cd9a3afcd73361cee83620c533ba481c3074ee33b90ee5,
  0xc5a0ba0285, 0x518bce1a34ef03338d663464d3b3458daa35c8492363c42311ec05c2f9c31f0c78eea1b4cc6813a84e72f44e94003cc31306ce0735ccd873ba0d882070c1d05dcc28308cd9a3afcd41314cee5, 0x2871a406ba0518142,
  0x4f068f1a34ef23168ed63668ec5, 0x339ccda2310cfd139cef13a50ef33b14d413b24c23010404235ace073668d873ba0d88314cee92070c1d3b8cee40048c09002ceef3afcc3105dcc28, 0x339ccda2310cfd141c4fe,
  0xef33504e943b244e8308cef40108e073668d73361cee83620c533ba481c3074ee33b90012302400b3bbcebf30c4ee5, 0x308c04000d4ef5141cc583bd8012302400b3bbcd8835ccc533ba4e073b8cee43668ebf30c4d6b, 0x2853168bce051c146,
  0x6530b44230c7c31e31a0ee5, 0x20449230b40740cfc3223be4ead1c68177, 0x68d0a14ef8,
  0xc7c6e931a0ee5, 0x47f0d2031f30b407c2f0032e0c88efc3becc5a140028d0108efa3504e9f30cc02d00b80123b7000f30c4d15338cd6105dc4e8364817905acc1b3668ebf3998d873ba0c9c330cd6f2070c1d05d8ef730a0ee5, 0xa5cc26309cef83b243f531608b822d88b4002cefd3998d873ba0d033454c9c0048ca6338ccc33b70e743584d6f003cc3105e4db305acc1b3668ebf2070c1d05d8ef730a0ee5,
  0x6930ba02e9, 0x18a429c0a6ccbd, 0x7a065b188810c07747d81f50f000b74288323015605502f43a84c5a1a34efb3be0eff3338d663464d3b35c849211e405c345848e363c06636a8c83108c31e0c7cc6800d00402f44efa13a4c231398d873ba081c05dcd411400eeb002c4e8362000f3668d73314cee5,
  0x3168efb, 0x110c28504ec693, 0x2e930b44230c7831f31a0ee5,
  0xc7cc2d30c833f0c88f041a5813d3c0cf0205d84e6361cee8207017713a0d8835cc17905acd41314cee5, 0x31f3164c320c88efc, 0xf010a34f0505d8c7d0100f0613a0d9a1398d8835ccc5305e416b003cee5,
  0x28510d468d05501473c14f073504d873ba081c0048c7d0100f0613a0d9a1398d8835ccc5305e416b003cee5, 0x3368ce733f48c4316000b3b24e9f3c20f0605dc4e613a0d8835ccc533bf816b3074c1b366800f30c4ebf35ac17905d8ef730a0ee5, 0x2971cb4c27,
  0x31412484790174bf12f9c6d331a0bd13bc827a350404335ccc533b70d87206402031f4ee5, 0xa5cc923034f0b3c2845505ac5071398040366817905d8ef730a0ca2359c02031f4d73314cedc35f4f09003cc313afcee5, 0xc182f9c0622fa86e931a0d73314cee5,
  0x3222f48f0d115416b13988c4339ccda33f4c893c30d730080043314cca231f4edc359cd7d3c241793bdcd6b30a0d9a003cc313afcee5, 0xf0d2f4404013fc509141004635ccc5331f4d7d3288d6731c4ee5, 0x50400b0d923c3c17605e4c7d3b90d7d31c4f0e30a0d9a003cc313afcee5,
  0x36d0d463abccaa05b4c1d381cda5, 0x11d82e00c686e931a0ee5, 0x188c723164c320c88f120a146a31b04159056c7482b48ad132e0acf2b34cf700486962b24c003228d412b1828d010804300d4e9f2f2cac313984e813a400b2b00e942afceaf362017c05d817d36c4ebc3438ca33c44d73314cc71003cc313c40d9a3afcdaf30a0ee5,
  0x10d414d05086971a48e4f0a38d41, 0x696054412704e4ed93030c0d3c504ee2afc00b05b0dc13c4cebc36c4d0e05f4ca305d817c3c44d73314cdaf30a0d9a3c40c71003cc313afcee5, 0x12440620180c290c38c2d01f0bc00cb83223c482851a8c6c1056415b1d20ad22b44cb82b3cacd33dcac91a58c003504ac60a3404200d4e9f30ccac313a04e9002cac03a50abf3abcebc36c416c34384f3345417d328c17605f0c9c0048ce33c44cc33b7002e00b4d613648d6f3c54c7136bcc28366800f30c4ebf3c40ee5,
  0x6950a1c297, 0xccd333cd4a31b4ef23c2cc813c5cd8705ac819141c4e6010002035cc179350428e314cedc31f4ee5, 0x5ac71513a03222f48f0d010c02031f4d73314cedc05e4ee5,
  0xc920a5c16b30345071398f180100f1905e4c283668d643c40ca2359c02031f4d73314cedc35f4f16003cc313afcee5, 0x436052cef21a481661a54d870a1c297206450713980400080c0b, 0x3abc16605b471513a0c790c88bd23c340430080c7d35ccc533b70ee5,
  0x3c6c28e3504d73
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkBlock database 3805 hints13 = true := by
  decide +kernel

private def hints14 : List Nat := [
  0x5dc7421a5c13b38f413c05986933120f170a1c29733e8c0d3c74d87206450713980403c70c283668f103288d670080c7d35ccc533b70d7d3c5800f30c4ebf3c68ee5, 0x2f446923b3027a0508435055c137302c6973ad028e350404331f4c533b70ee5, 0xc690104034,
  0xd0f33a8eff3658dbb126049110543232fa8c720b94c68010cc7d35ccc533b70161049cee5, 0xc88bd2, 0x14310d469704ec13c1a40693,
  0x3c840400a1cf0d3c8cf2205984e1049c13a3ad4c0d3c7ceb32f7cdcc05b01780584f1e3c68c283668f10010c02031f4c533c80edc35f400f30c4ebf3288d673c58ee5, 0x10d4143055c6911a5812704e413a3030c0d05b0f143abcabf3af0db1343817d328c17605f0f2435ccc533b70daf30a0d9a3c40c7d35f400f30c4ebf3288d673c58ee5, 0x141002c3648f0f,
  0x15710d41371a5cc0b09e8eb40a38d41, 0xc9849110543232fa8c720b94c0d3c9cc69012cf0d31a0bd13730ca2359cd7301184e10598eb32f7c17905844ed3620c8f05e016c3c98f2531f4d7d3c5800f30c4d9a3afcc283c40ee5, 0xd04c5112482f001f0bc00c88ecc3098eb604dcf273ad0eb53764f2813841663acc0463620d732f7c4ed323cdcc05b017805841793c98c283668f1031f4d7d003cc313afcca2359cf163c94ee5,
  0x5010118d73, 0x69105082993100c0b, 0x1a582950a58f2b,
  0x5086ba310012b33e8f2c, 0x30a8eb5, 0x3cb8f2d3764506140402c3648c76314cf2a3668c7d35f400f30c4ebf05f017605f4f1036c4abf3af0d0e328cf2936bcc283288d673c58ee5,
  0x10d414305306961a4413a049c1393034f142f7cc8f05b0f2f2afcebc36c4d0e05f4ca305d817c3ca4ca231f4d6735f4f163c4000f30c4daf30a0d9a3afcee5, 0xe9413a0d8835ccee5, 0xb4c33314cf3131c4d67002cca23668ee5,
  0x31d8d7e3cc4e9435f4d1c3864d941154f3234b0d62351416f3558c6d3668173334cd6830a0ee5, 0xb4c333078c533cc4d453558bcb, 0x333cbf9333417b3528d64,
  0x332416e3514eaf3cd4f201424b7a13a0d8835ccee5, 0x3514e2d3558ced2f18d48334cd68, 0x309002e00b4f361424f37361c81913a0d8835cc173334cd683650ee5,
  0x302004b05bcc33323cc763ce0ca23b90d6735f4f340040f333668ebf05cc174334cd683cc0c28, 0xd8830cc4ea00d0035394471531c4ee5, 0x12683230c84ee5,
  0x188c723164c32, 0x1e11f787e3, 0x1e11f647d432f4f3d1c701310a6068f13a86981a5827a00dcec51394d413620ee5,
  0xb4c333078c533cf8d8c348cced3514d4805bc16e3558e9f381cc543704d67002cca2366817305d0cd335a016105e0c28, 0x5bc45531b4ee5, 0xe2d32d0d452bf0d562bf8c542c00010003cf403668173334cd6833b4d48,
  0xc6d004016c3704ee5, 0xe073d04e2f3d08f3f05e01613ce41733cc0d9a3afcc28, 0x2481fec8083378e011d10012,
  0x11e40600b806e931a03223cf02853d106a3051014605086981a5c68f0a34e303504d9a003c4e91398d8835ccee5, 0x1353d1068f, 0x321108cc720b9c31d31a0ee5,
  0xc720c8833d3d1cdcf3248f45057cf3a05d8bcf0108c7d010c4e93620171059cd7331c400f3010189306c1722f2cd9a359cca2002cee5, 0x47901802e01ba4d733620ee5, 0x2f003010c88f4930a4c8c3b1828504dc2723d106a3051014605086981a5c68f0a34e303504f3a36684e60048c7d010c4e93620d7300b4c71003cee5,
  0x3d1813309ccc981a80c4a04dc159053415b3008dcf3248f4a3d20c7d010c4e613a4d8835cc171057c16705d8bcf31c400f3010189306c1722f2cd9a002cd673288ee5, 0x2d30ccc53, 0xc720c8833d,
  0x108c05b016048e11d831a31a0ee5, 0x7d124449301ccbc00c8833d3d38042010c03513a44e83d2cd8835ccf4c31c400f30101670624c1b05c41722f2cd67002cca23d0cbcf3668ee5, 0xea81a48eca38c0d41,
  0x1a4813332606a03128159053415b1b002853248f5000488b922d88b4340cabf3298ebc39d0d0e31a4c7d13903f5328c176059c189010804300d4c1b2fa015f05c41723d0cdaf2f3cd9a3d3cdb335ccd8831c4ee5, 0xb4f20, 0xf5213841670624c1d3d44c713d0cf4f3620ee5,
  0x1893238c04004000f, 0x1471d2072d, 0x3aa0692,
  0x6a0049012b3d582853d54eca38c0d15338cd61, 0x69204ccc981a80c4a056414d056c6c00a14c923d5c0122afc8b93af08b600d4d0e22d04ea328c176059c189340cd153270c08306cca6338ccc3057c17105c8e743b70d6135bcc8f314cf5336bcbcf3668db33d48c713d50f433d3cee5, 0x49101ccbf32f00c210c8833d13a0f4e059c042010c035306cbe8057c1723d0cbcf31c4d733620ee5,
  0x13841670624c1d3d64d883d0cf5231c4ee5, 0x4912fcc0733084bf70c8833d3d3804200d44e838b01673270c1b330c17200b8d9235bcc8f314cf5a3d60c713d50f432f3cd9a3d3cee5, 0x2fa015f35ccd88,
  0x31412484790174bf12f9cd733620ee5
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkBlock database 3869 hints14 = true := by
  decide +kernel

private def hints15 : List Nat := [
  0x30600622fa84153d74c683c88edc3c9816713a4f2a0640c6d3d7004631f4d733620ee5, 0x1006fe13f0ee5, 0x56cc4b3204e561cb427a0a38d41,
  0x1372ff4c923030f603d7cf5c0118c243d4815d14244e8062418f064cc04004000f3d78d8835ccf432f3cd9a3d3cd7d3d6cee5, 0xbc100b0edc31f4d923270cc335bcee5, 0x509062418f3010f4c004000f3d88d92314cee5,
  0x317325847b0b8805e30a46e00c94324, 0x2f9cc3c, 0x1ae42ef05181423204f170a38d41,
  0x2e32ff4c0c3d98d0f33a8dbb3258d960c5cd1311ecd40359405e0190d5c30a46e00c90f650100c8931a419305744e83620ccf3334d3105ecb503590f61011802e3090f521424189063cc04004000f3d78f4f2f3cd9a35ccf6335f4f5b3d0cee5, 0xc4b056c13a, 0xd0f33a8d9636ecd133258d400b94d650190d5c30a46e00ba4324,
  0xb94c182f9cc323da4c4b05446953098f68320427a0a38d410118c24, 0x1372ff4c923030f6a2310ce73368cfd3d9c02e333cc243334f5235ac15d34c450913a017b062418f064cc043590010003cf613d78d8835ccf6335f4f5b2d40f4f2f3cd9a3d0cee5, 0x1723074c1b,
  0xc88de4, 0x55315c476319c2e70b8831d30a42ec0c84d9b312402e13841673270cc335bc18900b4c88307cee5, 0x4760b7806a3974bc03db86a03188146050827209cc6981a5c68f3aa828d38c0d413454ce3358417605c815f138418900b403701084e90628f6d13a01673270cc335bcd92366cc4900b8c88307cee5,
  0x11d805501a8e5d2f00ee5, 0x68f04ccf6e32606a0312813704e015b3008dcf3248f6f05d8172057cf703db4012301000e31d404213a0bcf00dc4e90628d9213841670624f6c00b4d9b312402e3220d673288c9c330cd6f307cf6b3d0cee5, 0x14d1a606921a5c28d38c0d41,
  0x69204ccc981a80c4a053413704e015b3008dcf3248f722b00ac23dc400e31d4ebc010815f05c8d0e13a44e1328c176059c18a0624f6c36bcbcf366cc4900b802d3220d673288f433648c9c330cd6f307cf6b, 0xd0332988b439d08b53270cc335bcc1f, 0x312402c35f4bc13220d923270cc335bcc1f,
  0x4213a4c75059c00e05c4f6c3d30c8f366cd7d3dccc493dd002e3dd4c9c330cd9235bcc1f3dacf43, 0x33b4d233398d452a90cc93d700462a98c242aa0010003ccd335a0d8c0574f5214241672de84e8362017335ccee5, 0xe193d00f773288d6735f4f6c059c4e83620d733d0c1732f3cd9a3dd8ee5,
  0x103b70f4c35f45093a5016713a0c9c3514cc33558d9235bcc8f314cf78334c1732f3cd9a3d0cd683dd8ee5, 0x13a016705ccf6c2f3cd9b312402e3220f433dd8d923270cc335bcc1f3de4ee5, 0x59c50913a0ee5,
  0x6bb051c1460508436393ce30, 0x2763008c6f, 0xc8104e4147312c696,
  0x1423100c4f0a54276, 0x1423100c4f33e8c983df8f7f32540113df0e303df4c33004c1673ca870413fcdc22f3c181059018f06401733dec02c00b8ca23124d6735f4f7a3270cc33648d6f307cf793dd8f43, 0x4230158321124447931c831c0c74c683d34ed031c4d733620f3a05c8bcb0628167381cf4305e01792f3cdc13e00ee5,
  0x124c0562fa431d11e442331a03230c8432235ccf3a05c8bcb05e4dc100b804213a802d362018a05e0bcf059ce073e00f4331c4ee5, 0x16448e11d8ee5, 0x1f4491123c32e0cf4f8335ccd88,
  0x54068d1a3c2f03e1069105346981a5828d3504037, 0x30a42e20bc8f841a441353958c98312814d056cc02373cc923e14bc03e0804200dc4ea00b802d0584c713620f3a05c8bcb0628167381cf4305e01792f3cdc13e00ee5, 0x561ba447912440400c7031d1390c6801040343c884ea010cc7d0048f813e18f3a05c8c042f2cdc105e41782f3c18a059ce073e00f4331c4d733620ee5,
  0xea81a44eca0a34d4131a404200dc4ea3d48d88, 0x4d4c701a4468d09ccc98312814d056c6c00a14c923e2001222e48b622d0d033298e7431a43f531f404200dc16c05c803f13a84e1139cabf3d4800b3e1cd8805e416105e0db3062816731c4f543d0cebc3438ca3381cf8036bcbcf3668ee5, 0x6913aa0ec5,
  0xbc0c212fdc33d3b30c8c05106a11a781243e28285393cf553b2845500d404213a8c9c330cd6f00b4c5331c4ee5, 0x13531c06911a342733260c4a053415b1b002853248f8b00488b922d803522d04ea340cc9c2afcc083298506330c00b05b01723b70e7400b4d6f3d30c8f314cf893af0d0e31c4ca3059c18a3d50e0736ccf4336bc17905841782f3cd9a3e00ee5, 0x2983008c923d80c69012cf0d3c884ea0118c7d1154171003ce163150c043704f4305e416105e0bcf3668f8035f4ca2359cf8c3620ee5,
  0x15710d8c811a5c27a0a38d41, 0x30a82e804dc6c00a6049831c8c920c7031d05c81782f3c04b, 0x1361a586c0,
  0x30603452fa84150b88c92341c1373608d73, 0x13f10d4c480a6027c, 0x32c4f913e406c03e48d5e2f7cf8f3e38c69010004b31a0f0d3c884ea06400463730c7d0040f8d3d0c17905841782f3cd9a3e00d7d3288d673e30d733620ee5,
  0x1b4cf5d3e38f140118ee5, 0x30ac13704fc6bd31281441cb8f681d1cdc1, 0x1371af4c2b04f413f312815b,
  0x13b30acc2a04dc6c03e5829a3248f9431a0f0d3c881900118dcc31f417905841782f3cd9a3e00d7d3288d673e3016705a8f933d0cee5, 0xc04004000f, 0x3291244c210cf4ecc3870c263ad816c012c29813903f51a5cf8e0a38f143504d7300b0dd913a8d880640dcc3288d673d0c04631f4d7d3e30f973e6017805841792f3cd9a3e00ee5,
  0x4e8c2a3120c4a3e64dd913a81610640dcc05e4ca2359cf433620f970118c7d3e601782f3cd9a3e00d7d3e30ee5, 0x1471a60c260a60dd9, 0x3204139051cd7d3288d67,
  0x1441a4cc8104dc15b1a60f9c3870b3a33c8cd0337c6970a38f143504d7d3288d67
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkBlock database 3933 hints15 = true := by
  decide +kernel

private def hints16 : List Nat := [
  0x1501a5c6c0, 0x3128277056cf96, 0xc2a32601373e786c03e7cc923e7416a059cd4e3e68f970584c7d0640dcc3e6017805e4bcf3668f803288d6735f4f8c3d0cee5,
  0x6963e6cec5, 0x72e0558147, 0x72d09f0298,
  0x1a901243e88fa1, 0x4dc6c030a8c923e90fa31390dd9059cc9c3020506140ccc305b017200b002e35bcc8f314cfa00640dcc31f4f983288d6735f4f8c05e016105e4bcf3668f433e00ee5, 0xc620b9c14d04f4c57310c6981a58eaa3e1428d35044fd00dcee5,
  0xe563db8c98312813a3008c92373cfa60c84f703db4012301000e31d44fd010803705b017213a84f3059c18a00b402e3dd0e073220d7d3d0cd923270cc335bcc1f3e941790584bcf3e00ee5, 0x4f006401710628ee5, 0x3b30e1c3794c2605b004b0a604e40fd4f143e3802c3288d6732206970a38d4137644ea3270cc335bcfa800b8f430118c493e9cc1f3e9416105e4bcf3e00ee5,
  0x3a604e405b0172, 0xa54c6430d801109e81423168c26, 0xc5e053415b,
  0x3ea4fab13c0ca33438ebc3e70abf3870c663ea8dd913a8c9c330cd6f36bc04600b0ca2359cc883ea002e307cf433eb0697350416105e4bcf3e0028e3124fa73e94ee5, 0x3204152051c6951a6016a059cfad3eb06970a38d4105e41612f3cf803288d673220fa800b8c493e9cc1f3e94f43, 0x4e8c2a3120c4a,
  0xc9205a8fac139c69737c02773260faf3eb802c3124fa705841792f3cf433e00c9c330cd6f307cfa5, 0x14a30e868e395868d09e84e4057ce6530f819205e4d41, 0x508c5e310029531d40133150dd93ea86973648d413ec428e00b0d9b,
  0xc3e058415f, 0x1893ec0e07366cd7d3d0cf80, 0x5e0fb02f3cf80,
  0x3ec84ea3ecc046, 0x14a1a38c3a051c1361a58694, 0x1471abc6b4,
  0x51468e1a606953eb0fb7, 0x6983eb0f9c1a5ce1c05e416c3994fb905a81673ed828e3504fb33288d67, 0x3430cdd3610d3f3278145353c68e33bc14a36c09f130e89f23e406961a5027609dcc9831bce650648179,
  0x1331d4e160a546981a5812704e413a30a8c4a3764fbb3eccd92, 0x51468e1b0814a30e8f901a58694, 0x1b0813d3eb0fbd09dcc9831bce65,
  0xe0a3e40697, 0x3128cfa3260fbf31d40133008d92, 0xc4a04f4151,
  0xfac05406bd1b08fc13f001793ef816a059c4e73ef0fba3ecc02c3288d67, 0xfb13ea8fb3, 0x1471ad8698,
  0x1423178e563da0e8c350428e, 0x1423204c5e0a5cc75004cfc53f10e4f337cd4e3f0c28e3504fb3364802c, 0x51468e1a606c2,
  0x30e814a395868d, 0x33e4d241af4d2d0528a15, 0x4e8c3a3178fc93f1c2773260d5531bcfc63340cf22ce850a13c01780600189063c1933f08fb53288d673ea0c8800b8c493ed0fb33e00f433270cc335bcc1f3e94ee5,
  0x4231d44ea00381673d3002d3dd0e073220d9b35f4f803648c9c330cd6f307cfa505c4c8f3f28f43, 0xfaf3764fa4, 0xfcc05e4fa33020bcf,
  0x1471a38698, 0xdb033bcbf8327812732e469e310027c1a90fa205e4fb80490c982a28fce, 0x1a3415009f0fac,
  0x540fb71a50fd0, 0x30e815005281361a906a1, 0x310015b09f0fd20490c983f44fcf,
  0xfd33ef0fcd1390ca2059cd671418503322002c00b8c493f2cfb33270cc335bcc1f3e9417205c4f4305b0c8f3f28f80, 0x140c02c00b8c49366cbcf05e01893f50fca307cfa53d0cf80, 0xc4c04dcfc13248dcf3008f3e004000f3d04c71322003413a8037139416c05c84e0059c18a05d0173381cbcf366cd7d3eccf803d0cfd53620ee5,
  0x40c6d3150ee5, 0xf3e059cc7b14281500a600341a3cc2409e8010003c4fd31f4d9a056c6963b14fce3504ee5, 0xaa23398ca233b4d67348ce94059cd8c,
  0x72e0a3827a3cf8fd836684e53620ee5, 0x1501adcc6004fc27c056cc02004000f3ebcd9a, 0xcbf3600dcc31c4fdb3248fda00d04ea00dc4e53f64d4505c41723558fd73d08cd305d01732f3cd9a3eccd683620ee5,
  0xfce05b0172
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkBlock database 3997 hints16 = true := by
  decide +kernel

private def hints17 : List Nat := [
  0x59c4f01380ee5, 0x34b0d1c3f64d6232d0d4505b0d563f78afc2bf4cd305ccbcf3eccd68, 0x6de0c7031b,
  0xcb33540cfe356cd02361448111c4ee5, 0x30bc3310cf4fe1331cd8e322c2f531f8fe01a7c01104c83fa30e8c8110d80133e70154051cf7e1a58fac3f7416c3eccd73011802c3ea0fdf3288d67322002e307cd88350428e3124fdc3f54f803d0cfd6, 0x1731380c3e3f88fd53620ee5,
  0x30bc3310cf4fe1331cd8e322c2f531f850a3f802970044c7530e8c8110d8dc2004cf9c055014705d0d233df86961a5cced3eb0ce63f74aa23eccd7300b0fa83f7cca2359cc8800b8c1f3620d410a38c493f70fd53e00fd6363016705a8fe33d0cee5, 0x17313c0c3e3f901673f8c02e3124c1f3f70fd63f54f803d0cee5, 0xcc43304ca736e8b6b3514b6c334cd68,
  0xbd86e81b60ee5, 0xbd8c47395431c0d08fe730acc3a, 0x48d01c83311b48ee5,
  0xc960ce0335, 0xc010cc433d1204fea0bb8c7e3f800113fa0c3a04d468e3f1cfb33f5402c3ea0ca2359cc8800b8c49307c1723d0c16c3e00ee5, 0xd8e322ccc70154fe111c4ee5,
  0x30bc0730cc433d3fb0c7e3f80d73362002e00b0c49307cfdc3f58fd53e00f43, 0x320413504e8fe80044fed3facdd909dc3fa004cf7d3f7cd731a5827613a8d880118c9831bcfe605b0d563288d673220fe53ea002e3124c1f3f70fd63f54fb33e00f43, 0xd0c3374d8434fccd727c4cf427c8d76,
  0x7e03358cbd, 0x19581f009007d8, 0x1f0200867b33ccca13fc44e53fb8c9809d8c6f3df4fe613a8fb30118fa83f7cca2359cc8800b8c49307cfdc3f58d883f54fe535581723d0c16c3e00ee5,
  0x113fa0c6004d414a3204c5e, 0x3fb40111428fe80a5c1393fccc75004c6961a5cc023eb0fc709dcc9831bccd31c18d45348cced33981673630ff22a8816c05c8d563eccd6835cc0463ea0fdf3288d67322002e3124c1f3f70fd63620fd53e00f433f94ee5, 0x1733f78c3e3fd002e3124c1f3f70fd63d0cf803f54d88,
  0x14a3180c5e00442970fe8c75, 0x33e4cf13490d2e34b4d812854d953204c5e04dcf683050fac, 0x33e4cf13490d2e34b4d812854d9504dcc813178fe837302973fd8c75004cff73f1c2773260d5531bcfb3366cd9a2f3c17130f850a00b8ee5,
  0x1423204c5e, 0x1331d4f680a5cff93f3828e3504ff83288d671428c8800b80463124c1f05c4d9a366cc3e2f3c1780600189063c1933fd4d733eccf803d0cee5, 0xcd033c8cdf059cd4e3514fe6334cd68,
  0x1ccfec3058c7e3270cc335bcc53, 0xcce3458d66363cd193200d3b0154e550160daa35c849511dc31c0c7431b3ff002c00b8c493d0cf803f54c8f3648c9c330cd6f314cffa, 0xd44ea394416705d017300b4c08381cbcf3078d9b35f417205c416c323cc9c330cd6f314cee5,
  0x6a404c4fa21d1cc023e8cc3300404553020d9a1394c9c330cd6f314cee5, 0x3078f4c359c00b3288fff, 0x10003f64d45334c17405ccbcf3668ffd3ff8fb335a0fd5355817205c4f4305b0c8f3e00c9c330cd6f314cffa,
  0xffd3668d9b2f3c1784004f80, 0x1271a5cc2a312827c37644ea1394ee5, 0x33e8c4a31d4c98004c6971d1c1431ccc165400c72e364817e0634163,
  0x1a6013904e812731282773829004058c046, 0xfac1a5cfdd0a38d41, 0xcfa3128c7532600131a5c747050c7331cb8d92,
  0x69804e413a049cc4a09dce0a, 0x183401d00505f818d4020163, 0x695059cfac3f044e71a5cdd93260ffb3ebcc0a40250084018b3a05c8d5605f818d058c02c,
  0x60cfde31990023270cc335bcc1f, 0xfac1a60697, 0x49cc2a3128c98,
  0x139427d059500c401d0041cb817e06341634034ee5, 0x69804e413a30a8c4a09dd00e4034163, 0xc3a0508127403072e3fe4fa2,
  0xc36053415b1a58fdd, 0x1272fe0c36, 0x14281670a6869f1ad8142404812a404427704c50103e8900f05f818d058c02e05c8ee5,
  0x1a6013a04e4c2a3128277401d00d, 0x5511e4bf7319cba933e8c40050901240442774040fa24050183404cd9205f818d058c1724028ee5, 0xc3a050c1351a5d00c1cb82773ebd00d,
  0x14281671a7cee5, 0x5511e4bf7319cba9405ccfa0a68c401cb4142404812a404427704c50103e89016405431c0c74ffc4028d923270cc335bc17e06341633288d673ea0172402cdfa322002e3124c1f4008ee5, 0xc450044e6a318027d0a58ff631d40131a4cff73fbc69530e814504d41633028d791cb818d05f8ee5,
  0x12500660cb032d1a4cc963060c4533e42ee0044d241b60c6034b431c0c7414a2854ffc31780460a5cff631d40133fdc6984064d923270cc335bc16300b0fa8373050a062418f30281784060172402cdfa403472e0634ca2359cc8800b8c49307c17e4008ee5, 0x69804e813930a8c4a, 0x101a09dcd55406d00d058cfa805c900b37e8c8800b8c49307d002,
  0xfdd04e812730e81421cb8ff9
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkBlock database 4061 hints17 = true := by
  decide +kernel

private def hints18 : List Nat := [
  0xfb80a68277407501c1428178062418f4060172402cfa83288dfa359cc8800b8c49307c17e06341634008ee5, 0xdcf4c13a84fd0038165060cc931a4814d1a5cee5, 0x16513a8706,
  0x3db86941a346933dc000e05ccbcc31d44fd01080354080c1538400123130c70303c27209ccfaf4034d923270cc335bc17e06341634008d9b3dd002e00b4d15338cc8835f501e3584c1f05c8ee5, 0x101f056c1461a5c68f3f7417e0634163, 0xa3f290cd282910cd71cf0cf40528c5c059c01213a8de633e804231d46b7003814235d8f4c404812404ac12a3504c984088d923270cc335bc17e0635002366cf7400b802d3220d7d4078c1f05c9021,
  0xf3e3d30165060c00e1a44c93053415b1a58fdd05f818d058c172, 0x28fca4334a0a44335c73c33d014a317016700484ea0fe8cfa0108c75003814235d8f4c4048d41326102404c415505590234008d923270cc335bcd9b3dd002d3220d7d4078c1f05c9021, 0xe3d3043809e82790518142,
  0x12a1a3c6b7, 0xe4f05946323cf4cde3358cbd10f4ea0, 0x65310cbc00bd4c2931f8d9b00b4c8835f4c1f,
  0x2f530bcc670c6c31d40a400e31d4d92307cf743220d7d, 0x11e43162efcc2f0c6c31c0c750290038c5c0a1d02a313c1651a7427340a068d0540fdd3648c9c330cd6f05e046306241720048e10366c035055815504c502740984fd00b8c1f3dd0c8835f501e063d025058c18d05f90024084ee5, 0xcfa3170c75003814a3d30c654048d41326102b0555027409801213f4e1005e018f409502105c8d9205f818d058d002366cf7400b8c8835f501e307cee5,
  0x18313c8c66063500200b8c8835f501e307cee5, 0x4fe0108035, 0x1784080c15,
  0xc4c09c82733ebcd15338cd61, 0x14d1a446963b14fce, 0x5711e4c053174bcc0bd02f51ad86d8052800e0508bfa3d3101233e8d41326103135a0cd32fb4e4f3514c34306816513a8d92058cf743559030004902f40b902c00b818d05f817040b402d3270cc335bd0023220d9b35f501e307cee5,
  0x7847d91f50cbd3260f3d1a70131055902740984fd0594183306817840c9030004902f40b902c3270cc335bc17e06341634008d9b3dd002e00b4c8835f501e307c17040b4ee5, 0x32f1a50c423ab0d9501d007533c4ead34b800e36043fa3a8868d31c0ed90048e6609c827340c0faf4034d92058cd9b3dd002d3454ce3358416e40b817140cd02d00b8c1f3220d7d407818d05f9002, 0x1501a3868d,
  0x14a2fe86b64048cfa04a8c9840d40120fe8c7500390273d310263a6103440b84fd05b8171063103305c102d00b8f743220d7d4078163063417e4008d92307cee5, 0x135312c68e1a602763fdcc33004cc0a386c70413fc277355404605cc1832e3d01b2fa0f7b3dd41724008d9240d8c4935f4ca2359cc884034d873ba081c3270cc335bcc1f, 0x5d85043138c0938bcd7d3288d67,
  0x17613fcc3d306817a40e0d7d, 0xcfa3f38c953da00130044ff93028f7c38c0e1b059cc453ca870413fc173060cb8f40dc15f3decf7505c900b40e402c3288c49359cd7d32210023648c9c330cd6f307d036, 0xe6605d8174,
  0xf6e3dc0e561a50e660038f6d05ccc7513f404200d50204008d9200b500d09c8d15338cd61303cc7009cd03b30541720049030359cca23dd0d873ba081c3270cc335bcfaf366cc4900b903a307cee5, 0x50100d416513f44e8063d03c4008d9240d903b30541720049030359cca23dd0d873ba081c3270cc335bcfaf366cc4900b903a307cee5, 0x4cc6921a8014d059cbb03998d68334cd4505e903d40ecc1505c900240d900d004903009c8d15338cd6104e0c70303c2733ebcd673288f74366cc4900b903a3558d873ba081c3270cc335bcc1f,
  0x13a0165060cee5, 0x19848f315cbc00c682f80bd44fd2ef0c67063c31d1a5902905346911a60d410a34f4c0108035003903e057c1721404eaf366cd673124ca200b8f7440e8c661c1103f3270cc335bd0023648c1f40d8ee5, 0x6c104e0ed9303c27209ccdcf3ebcd15338cd61,
  0x321315cbc0, 0x8043378cd6, 0xc430c7c3214108bc0,
  0x78462c18cccde33cccbd, 0x19680fb03d863318a01e1077c7d4411415004c415509c8ec5409c68d3a70d4140990413d30d1513f400e338c02e3dd0d9b3220c3d3b9016e05c418c05fc18e361d0403ba081c1c10c6640fd0363270cc33584d9235bcc1f4008ee5, 0x70c376402c,
  0x1a5013c09d8df0, 0x1c6d047004000f, 0x50c68f1a4869709dcc7d412504835a0cd33514ee5,
  0x4630cc4ea3764c9c330cd6f, 0xc4104f027637c0c24412c010003cdcc0594183412817830281703558faf366904605f818d058d0024034d7d3288d67, 0x50c68f1a48697060c18f09dcfde31b104c35f4faf366904605f818d058d0024034c9c330cd6f,
  0xc4c04f813c, 0xc6004dc13a, 0x696064413d1a60c0f413c1351a3d04e373c010003cc71413500d3ebcd9a411817e06341634008ee5,
  0x14a1a4cf231a402e93cecbe73258058015c4791268bcc05ccbed2eec183063c0463730c7d366904606341634008d733620c5335f4ca2359cee5, 0x27c13a84e505941831a481431a5c68f05f818d058cee5, 0x31a429509f04ea059c6951cb415b3180c4104f813c4148faf058c178302817e,
  0x1c080370118d7d3288d67, 0x414ce16004000f4144faf36690463620d7d3288d674150c53414018d05f9002, 0x34ecd1912482d70174be7325805835c805736a8c6811e449a2fb4bcc2ef4dcc3669046063500235ccd88314cee5,
  0x34ecd1912482d701b4be7325805835c805736a84791268ee5, 0xc4d018c0672f48bbf415cbed3028e16004000f41590554150ca2359cd7d3ebcd9a411817e063500235ccd88314d050, 0x1931a60697,
  0x16513dc4e3, 0x13f4037011905a05e018f05f818d3620ee5, 0x2efcc5d12682e80ba4ee5,
  0xb744791268bd24170bed4168ee5
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkBlock database 4125 hints18 = true := by
  decide +kernel

private def hints19 : List Nat := [
  0x12683390c70c5d31d02e80ba4ee5, 0x3e0c3390b88bc030c905e13b818313f4037011905d3278d4f32b8cf54164cef36c0d0434341363674dbd310413d303d04f3544da0373d04e004000f31c50583620d73314d0503ebcd9a411817e06341634008ee5, 0x1911a60697,
  0xf830ce42e22f00c3241784ee060c4fd00dc0464174c9e353c6b8049cc984180cef36c0d0434341363674c4104f4c0f413cda0373d04e004000f3620d7331c4c1e37e905f3ebcd9a411817e06341634008ee5, 0x6dc0ba02e9, 0xb74479126831c2f48c32418804030181703064d9a35ccd88003cc7141180463078ee5,
  0x2dd11e449a2f4905c2fb506301190023668d733620c1e003cc714118ee5, 0x33a317505c0ba02e9, 0x2dd11e449a0c70bd230c906500dc4fd13c90643260cdd3430d84335ccf435d8d7934106b7343413b3674c4104f4d52303d04f3680dcf4138010003cd8835ccc713078dfa3ea018c418418d05f90023ebcd9a4118ee5,
  0x4e137641720620c0a386c16713fc173059018f40fcf7b3270b8f330cf623648d6f4008faf36690464198ca2359cc7d35f4ee5, 0x40fcf2a3620d73, 0xb8f1398e1b05a4176,
  0x13a015c0588ee5, 0xc2b388cbdb41a906905f04ff05e8c9c40e0cc3419c27700b100d3648d6f314d06831f50023ebcd9a411906635f4ca2359cee5, 0xc0a062106905d8bc1412c02c3ebcd9a3288d67004106b411906a062416713fd03f3270cc335bd0023649066,
  0x1361a58c413050276309106c0624faf3668d7d003c01041ad046403506a13fd03f3270cc335bd0023649066, 0x1d1d06905f027640e0c3309dc02c41a0faf3668d7d3288d67004106b41184ff40fcc9c330cd6f4008d92419906d, 0x5f10381a5827204d8c413050276309106e41b44ff41a903f3270cc34034d9235bd0023ebcd9a4198d7d003c01041ad046,
  0x4b3224c6a00dc501309103f41a0d8835ccc5341bc01041acca2359cd7d4008d9a4119066, 0x4e606201691a3cd79335cda405f0d141a6069633b0272403506a33d0d76, 0x31d31c8c32,
  0xf830ce42e23174c740ba02e93620c1e, 0xf830ce42e22f00c3241cccae33d46960624f7b41a106a35440371404dbd41c4d043434d9d3680136310413d3530c0f413cdcf00404ff40fd04e003cc713620d7330790704198faf36690464008ee5, 0xf830ce42e22f00c3241cccae33d469605f04e22ef016905d90023668d733620c1e003cc714118d5104f4dbd04d8ee5,
  0x35e4cd71a3cda405f0d141a58cec, 0x3e0c3390b88bc030c90734008d9a3620c1e003cc714118ee5, 0x25a201c808,
  0x114201865a197c1ef41e017c410c4fd41dccae302cc5b33d412704a507641d450041d107133d0d763410d0d04d813b3674dbd310413d3530c0f00dd04f3544da013fc501373d04e41a903f004000f41a0d8835ccc7130790704008faf36690464198ee5, 0x18047a1b903160cec0403174c7441882e80ba44e836210660630d73310413d303d04f373cfaf3668010003cc7141180463078ee405fcfa806390794008ee5, 0x11d03160cecbc041e804613a0d884198d733078c983374d0c3610cd733d0d7635e46b704ec18c4138d043434d9d310413d3680d52303d04f373c010003cc713b9017f3ea018e41e50023ebcd9a4118ee5,
  0x12c47b1b90068018047a0c5831e3174c740ba02e913a0500310413d303d04f373cfaf3668010003cc7141184ee40fcd884198d7300dc4fd41ec18c3078ee405fcfa806390794008ee5, 0x4740c5831e2f00c3241f003713f44ee41ecc983374d0c3610cd733d0d7635e4d041adcd0d04ecd9d310413d3548c0f413cda0373d04e13a103f004000f3620d7331c4c1e3b90fa8063017f06390794198faf4008d9a4118ee5, 0x178302904b05c00103f78dcc05941831a481421a3c2773260d9a411907d35f4ca2359c17e063416337e9002,
  0x414828e4150d41416cc5341f907d05f818d37e9002, 0x69609d8c98, 0x1733a60fd8314d08005e0c0a30901700040c6c1c08c7d41fcfa237e8163063417e4008d9a411907d35f4ca2359cee5,
  0x692050816910d8f7c35f4ca2359ce4f, 0x40e017c0624f7e09d8c33004108213fd03f41a827700b0c983648c5341a1002411907d35f4ca2359d081, 0xe303df81670624d7d3288d67,
  0x3df817c38c0c4e05a417635f4ca2359d084, 0x558f7e420017c3b9108542104ff40fd06a09d8c983648d7d3288d67, 0x12cc693224037140503f35ccc534218c240040c7d420d0814008d9a411907d35f4ca2359cee5,
  0xc2605341421a44696, 0x117197065f, 0x6e90ab004b200449707a8d5c3d54d400540d131ff4cfe03f8cb318acf0032f50892028c2b38242ef0b881423100cfa01b0bf72f00c960c580583614d5b0c74d6511e449a31a06e82f30e182fb4c0a13b416a059c6a4393c12b0491088060c18f115801037e8fa205f818d35f416340090873288d67366904641f4ee5,
  0xc9601600570b884791268c682f30bed1ac414230ac72e3669046421cfa2393c1831158ca2359c18d05f8d7d058d00241f4ee5, 0xfd404b09f0ee5, 0x10891978f003464d3b344cd4035704974230bf733d82e20bc0ce201b0c960160d7236a00573568daa3594e0911e449a31a06e82f30e182fb46b1051014204ac1244220183063c4560040dfa3e8817e0634d7d058d002421cca2359cd9a411907d4228ee5,
  0x56cc40309908d4228ed8060c4560040d9a411907d35f4ca2359d08705f818d058d002364802c, 0x17cc463058c2f0c5805711e449a2f3050a059c6a409f0c401c04cfa012c1243254c334220ed8400907d3028d9a4118ee5, 0xcb42bf0e2d3438afe33b4ca32c00d48142804b3254c333af0fda2afc165060d08f421c1633e8907d364802c36bc1782fb4c0a385908e0634d7d37e817e3288d674008d9a4118ee5,
  0x1e618c06333378cbd, 0x1e21900655096423a0900dda, 0x8010ab01ea054062918cd0913378cf332f50920bbc2e205086e90fd4c40012ccfa2fdc3161a9074605cc15504c5088060cfa2058c6e82f304562fb4d92003cc96016031d30ec1783028e1605f8d9a0634d7d37e8ca2359cee5,
  0xbf70bc108c, 0x56cc403099094424cf3b33d8ce2325805836a0d5a0c74c3311e449a31a028e2f3108b115800f4240c3b2fb41783028e164238d92366904641f4d7d3288d67421c17e0634dfa4008ee5, 0x41480460a38d41416cc53425507d37e9002,
  0xc46012c05f3210bfb30bc316016005711e449a2f306c435a4cd83300cba3098a65054073835a0cd33514165059c6a4049012a35047471a59087058cdfa3e8907d003cd5600e0c240040c7d1c081782fb4c0a05c0c6c4258d7d063417e3288d674008d9a4118ee5, 0x56cc40309827c425cc24004070231f5096063417e4008d9a4118d7d3288d67421cee5, 0x1aec1470518142,
  0x1a50cfa05404363860cee327417c40e050005a4167354cf7c35f4ca2359ce4f36984ff426415b, 0x5f103842210840a58cfa3254010003d09a056cc40309909913fc50140fd06a00b0d92314d0684008d9a411907d3288d67421d098, 0x108805f0cfa3b9050005a416738c01563da0c40309909913fd03f41a8d7d3288d67,
  0xc533648d73
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkBlock database 4189 hints19 = true := by
  decide +kernel

private def hints20 : List Nat := [
  0x1031f509c426d098421d09d4008d9a411907d35f4ee5, 0x35bccc330d4c9c3620d7e, 0x9e84e51a3c165060c28e3b60d4105f818d058cee5,
  0x60c4fd1a4427a0508ec53504ee5, 0x32143400c7033a, 0x194c4d3174bc0,
  0x1e11f647d4, 0x6323358cde32f50a43054c0a334cd4505c0d5613b8e4f36690463b1415504c468f058c17e0635002, 0xcbd3cf50a43054c0a05e069604fc69f0608165060d0a535a068d10f413e04f0d9a003d0463b1415504c468f058c17e0635002,
  0x7847e918b4cf332f50a431e0c22, 0x17040c44ee05f818d058d002, 0x3100f3e055c1701a7c4f2059418342a069636690463b141311a3d0a1428109f058cd4105f818d4008ee5,
  0xa5cc6e1408c06416c165429c69d3f3817806450a942981311a3d0a14280ec5058c18d05f909f4008d9a4118d41, 0xcbd3cf50a4, 0x9c868d139818830550ab31384e2062417c1a581401a746a305a4176366904641a909d427d002,
  0x18c8cd63378cbd4290c5a04f068d30c0c2c05bc14d40c4696393c12d1a441551a3d099, 0x6323358cde32f50a4305416f10f468d04f813c, 0x19e40f107841dd18c862f3358cbd4290c2242b8c4e05d50ad059ce30055468f366800f393d09904b4691,
  0x1211894689046c117, 0x61e04541dd19690b009690891f650432b043393af0f833438328328d04436bccee354c6a3050013d3668c9d3698ac32b14c3005bc00f05c8698053469605f0691, 0x1dd1a0862f3378cc53358cbd,
  0x68203d812118bc61e07b01e109690891f650b2316908842c4c30140016f05c8698053469605f10af13b90ac04b46910a340374264e4f13fc50141a106a40fd0aa003cd4131c4c1e427909d427d002366904641f4ee5, 0x10351a3c16e05c027a13c84fd4280163427c18e05fc18c3504ee5, 0x3ec63318a065a077c1e107747d4,
  0x1a00117077468918cc7f5052ccde331504332f50b5316813c04c4155054068f1a34c3030b027a05b84fd3b144ee3b6050041a903f42d000f3504c713078ee43ea018c05fc18e42cd07d427509f4008d9a4118ee5, 0x414c010003ce181a4c13c0a290523ebcd9a35f418d058c02e059416705a84ea3d48ca2359cdfa, 0x3368cfd339cc892310040,
  0x334cd4535a0d561c30bf9004000f, 0xdaa3464d0f34ecd961248cea0174dbb1054bea0b5cbc00c58d7211e4c682f3045642e50b842dc1652fb44ea416905b00b909d427cd6b3ebcd9a4118d7d3d48ca2359d0b637e9054063417e4008ee5, 0x40c2431f4ee5,
  0x42e9068314c02e42ecf523288d6735f500241190b6, 0x25e2014806, 0x19641ec078ccd6,
  0x2e830bcbc00c5c316, 0x10bd13f0ee5, 0x4790c58bbf427509f4008ee5,
  0x320428cbc043044e505cd09f05f8bed4008d9a4118ee5, 0x2e8428cbc0, 0x123405a01bc491124804101002dc13a84e411e50c12efd0c34308cd733d0d76341027935e4d0d341cd9d3608c60303ccb1049d04f3578da04148dcf4138010003d09d3ebd0bc05f81782fb505a00b909f010d0b64008d9a4118ee5,
  0x104f31c0c0f, 0xba0c5d0ba4bc0, 0x611244492010405513a847931a10c12efd09d427d00242d8ee5,
  0xd2436250c633e5052431504e3554faf, 0x1a4414d04d46941a34e18, 0xd04ea1394165060cee5,
  0x12308d0c90a68c0f04f028a39290523ebc18d058c02e4328178010c17e, 0x65b0b101e6, 0x11519807f74330dda,
  0x78864a1944cde33150cd124449233f8cb3356cc57361431d0b9c47930a4bcc0bb01671d087471af109d058cbc03b6444204dcc0f13a813505c0bf938600121c6800b2a0cd363654cf134b8d8131c0faf43210c72fb50bc3669046432817805f90b6427c18d4008ee5, 0x2e71ba4c682f307150a690ce05c0bf9002ca8334d8d9533c4d2e3604faf05e105a00b909f010d0b640090c4303cd9a4118c7042f0ee5, 0x1e219286513378cc5433414d1d1c0121c6800b10542e601744911248cfe32ccd5b315c31736142e711e4c6805a816705ccbcc1ae06b7427418d058d0c72fb4d9a41190ca05f90b6400813713a909f05e0ee5,
  0x2e71ba4c682f3073a059c6b53860012308c29a43410cf13a818d43210c72fb50ca05e105a00b804305f90b6400909f3b64442431013731c0c0f42f0d9a4118ee5, 0x6e901002e71390c6805ccbcc139509f4008d9a4118ee5, 0xcb333f8d5b1244c570c5cd850b9c47931a0bcc1ce8167427509f4008d9a4118ee5,
  0x2e71ba4c682f3071505c0c3b0048c233669046063500205e0ee5, 0x1d1813500486b81d1c29a0a610d4434d0d2002c0413d480344344c703b64c0f05f818d43210c74310bed05e105a00b804342d90bc3669046400909f, 0x4790158bcc12444e5010403413a909d427d002366904642d8ee5,
  0xc2300480401d1c498002c0413d48d9a00b8043, 0xdcf357800b32c4435341c1283ebcd9a, 0xbcc1bfcecc4008d9a4118ee5,
  0x121d1c71a, 0x1794219088c216, 0x3505441524542,
  0x7a5327ccb632f4cde
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkBlock database 4253 hints20 = true := by
  decide +kernel

private def hints21 : List Nat := [
  0x7c9035020a151054243750db097824e202c1e41928cde3314ca1, 0x93865a19601e437750de059c2e00528c2710d4c2309e40121b4cbea1ba005d05ccbcc1248455016c0560c6028711dc49842e000b43690d743580620ba0c57310cd240ba4cf904f428a43542d704a012936250cb43290c82f010c74310bed05e105a010c02e427509f35ad0b63554faf366904642f017e06341634008ee5, 0x7a50738d4432f4cde,
  0x1f240d4082854415090e0079064a4374cde3314ca1, 0x24b192865807901ed37750e11ba06d32f3005d059c45512486bc002c2e0016c0560a1cdcf11dc49805281370a1509d427d0b605f818d058c1782fb500204f413e3ebcd9a411805f0188ee5, 0x51474843610e236090d634900620b5c1293624c57310d0520ba4cf904f8d553ebcd68334cd453558bc01c7001243210c72fb50bc31f417013b90ca05e017e42d909f437c18d4008d9a4118ee5,
  0x1ce83212f30c4331a10022f00d9a4118ee5, 0xb39384150b9805d1248d3b35c84793464bcc36a873a315d0420b9d0e40b5c128427509f4008faf2f0071c303cd9a4118c7042f0ee5, 0x1a4414d04d469439590e504dcc70303d0e300490c8431cc7d42f01632fb4d9a411817035a0cd33514d5613b90df06350ca05e017e42d9002427cee5,
  0x1bc48e1248034016405513a84794304bbf432000f439909d427d0b642f10df05e0bed4008d9a4118ee5, 0xe560b882d61238cb30198e06356cbc0315ccfe0154056124431d3614ee5, 0xc430164058120d0e805c047913b81732f3018313f502e0108035439cbed427509f366904642d90bc05f818d058d002437cee5,
  0x13cc1700644c1500490bb40c002d366904642d90bc0635002437d0e9, 0x4790ce433a42fd0c3310413d431509d427d0023ebcd9a4118ee5, 0x31f4012003d0eb002cc151388c1213f417040b8035306505a43a90e9437d09f366904642d90bc05f818d4008ee5,
  0x1a341734364c0a05c04ee060c4fd22e08b622d0137340cc70303cca6004000b40c027339d002e4034f4c314d0ec058c18d05f909f40090b63ebcd9a4118db342f0ee5, 0x7460a2413d, 0x118c19305dc175,
  0x2cc6943b827300d4042, 0x41082e71af8c6805ccbcc4008d9a411813804dcee5, 0x118c16705c84e813c8bbc427509f4008d9a4118ee5,
  0x32130b442301bc2e71af8f8343c413704e0c70303d0f03ebc03543bc17331a0bcc43c80431404eaf42d903f427d09d43b50bc4008d9a4118ee5, 0x2e23e0d0d804dd0c33608dcf1a58c41002c28904f4c69431503000490f331a0bcc43c90ef31f4faf366904642f106a3abc035010c042140503f427d00242750ed42d8ee5, 0x59120c4790b8806e3e0d09d427cee5,
  0x201412205c880620104f22ef033943d4cae33d412942f869643b906a3abc035010d04e0a250b6140503f427d00242750ed354504f373cdbd04ed0c3310413d4314010003d0bc3ebcd9a4118ee5, 0x1222014806201012942f86981d20bbc064c17743d813b310504f0a2413d373d0c54138010003d0f43ebcd9a41190bc41a8eaf42d850140fd09f400909d43b4ee5, 0xb44e1306416a05c909f,
  0x10f50ce50d804dd0c33608dcf1a58c41002c28904f4c6943150300048c1543e018f43c8c7d3ebcd9a41190bc41a8eaf00d4043010850140fd09f400909d43b50b643dcee5, 0x488805201880404a413b42f86983104c152ef104f0a2413d064c18f373d0c541390f6004000f43e50f71404eaf41a903f43b50bc3ebd09d427d002366904642d8ee5, 0xc533b6002e,
  0x2ef3100c8c33e82d62fdccb3015cd5b343ccfe365849233a805d36ecd85, 0x8b822dc6d343f08b611e48b42f30d031154ca6002ce743260c163d30c53350417042a04ee43ece4f43290c7427509f42d90fa05f818d058c1782fb5002366904636ccee5, 0x1544912fdc31d350447931a10a813b8bcc060c4fd40b8042010c035427509f42d90fa05f818d05e0bed4008d9a4118ee5,
  0xc7d35f50fb43f50ca43f909f42d90fa05f818d058d00205e0ee5, 0x10ca41510a842a90a03504f4c00410ff05e109f41190b643e817e0635002, 0x2cf4c3028d4105c10a813cd0ca366904643e817e063402e00b505a427d10040090b6,
  0x45863218cc630, 0x337844242a9102393c27305950a73cf415004c415532f468f4290fce3b150a13504f4c002cc0a30541914404d7d42ec02d00b905a427cd9a41190b643e817e06341634009100, 0x2cf4c3028d4143e10a8063c18313f502e010c035440d100063417e4008d9a41190b643e8ee5,
  0xbf70c5831711e46a0017028534544351b4c3f5338c00b3584f4c314c12404acd4136690463abce4f41a909943e8035010850140fd09f400909d44110b631a0ee5, 0x10313d3817213b8d9a41190fa41a8eaf00d4d7d31f4043140503f427d002427510442d8ee5, 0x1a342852f344e110d43f52d40f52393d06a42650fa00d4176139816944191052f310ef366904605cd0f235f4c7d3abc043140503f427d002427510442d8ee5,
  0x13841720a20698110c14d1a446960a34f4c002d10705a510644141732f310ef43c8d7d31f4d9a4118eaf393d06a43e8043140503f427d002427510442d8ee5, 0x120c2e30c950a32f00ee5, 0xca0f8344250ab316873432501403d482882f3017405d86a313844e013b816a05c869805346963668eaf4264035010c00f04b46910a345013504f4c004110841190b641a903f441109f427500243e8ee5,
  0xc6848e32140640c910a32f00ee5, 0x3283e0d10b, 0x63428cbc0,
  0x7d124c491, 0x2481f587d9, 0x1a0c0fd077462a04e062f3378cd6410ccbd,
  0x45c7d61f6c7d90c1111011fc31d44382f5443510c1174d68334cb50351414a2f34d561a604fd13c8bbc064c17705d510a3668eaf393d09900d4043010800f04b46910a345013504f4c004110841190b641a903f441109f427500243e8ee5, 0x3288c6a359cd7d, 0xca6340ce7422d0c69427c03501090b6,
  0x5346961a446980a34d41, 0x22e48b6004911342ec00b00b4f4c314d11430550f8366904643e906a3abcdb34445112010804300d450140fd09f400909d44110b6, 0xc6848e120cee5,
  0x64428cbc0, 0x3283e0d1174458d9a13c84fd2ef000f00410f2063d115444804200d4eaf010c50140fd09f400909d44110b64118ee5, 0x18741e109207d944404751074066018d07200b407d11c847f0c7407f44383280bd4316443511804b414a1a44698444c28d35048b63d308b9004000f13f50f213a04f22ef0c15063c193445511136cd112010804300d5099393c5013abd06a40fd10443e909d427d002366904642d8ee5,
  0x5c045531b4010002cd9a411817f06311194008ee5, 0x5611e84920c78c430c850422f010c1139c040118c715427509f0630bed4008d9a411804342d817005b8bf944681784464ee5, 0x4ec6b7310427904f50c5413800f446c034063817f0630faf42d0f4c44690b644650023669046,
  0x1004fb13f004105b8170446cc6d39e10b605fc18c44650024470ee5
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkBlock database 4317 hints21 = true := by
  decide +kernel

private def hints22 : List Nat := [
  0x1ce013d430d0c2431400f44750c1139511c010d09f05fc18c3ebd0b43d3111a42d911905e0bed4008d9a4118ee5, 0x4034ec23b801633ebd0b43d3111a05e016e00d403413f417f42d8463366904605c04f2447818c06391194008ee5, 0x4b06b81a5c74109e413d413d0c54138012447c1633ebcd9a373d0b43d3111a05e017005c44f242ec03413f418c05fc18e446500242d911e4118ee5,
  0x4ec6b7310427904f50c5413800f44804fd447818e05fc18c3ebd0b43d3111a42d91194008d9a4118ee5, 0xcf134b8d9509e4d811af06b70a68741049c128, 0x1af0d950a68cf13b64c0f34b82793604e564488faf,
  0x310c33b0c784920cbc336, 0x124314c0b0a68ed9303c2e9315cbc0015832d11e84920c78c293ab512442884e7059509d427c18e3ebd0b43d3111a400804305b8040301817036690460104bfc05c4c19446402e44850b6, 0xcf134b8cf93654d8134906bc1adc1370a68741049c1283624d55,
  0x69704f428a, 0x1af0d950a68cf13b64c0f, 0x15849211d42e20c7805f310cc570ba4bc043050a2449d12834b8d81395912613951234494463427509f063817f06301633ebcdcf42d0f4c400911a010c17105b91190100c0605c0c19366904600b90b64484ee5,
  0x4e54304279430c6b831050a20a1c13d1c310c5413800f44a40410100bfc301816e05c4170306404300b909f063817f0630faf42d0f4c44690b6446500236690464484ee5, 0x1ae02790a1c13e, 0x2e7310cc570194bc0,
  0x5511e84920cec33a427509f4009119, 0xbfc44ac273, 0xead004912c4314c0f44b912d42ec03400d417113f44f244a9121373cfaf42d0f4c4468d9a41190b6063817f06311194008ee5,
  0x6c104e013731c0ed9303d12b14006ff39e0f40004000b42d818e05fc18c446503f44bd09f42750023ebcd9a4118ee5, 0x1b0413804dced9303d12b140016e05c4faf, 0x4ec6b7310427904f50c5413800f31b513142d818e05fc18c446503f44bd09f42750023ebcd9a4118dcf44c0ee5,
  0x672f48f043ab402e010c0411d0418c04dc13b1b041341ae028a373d13005b828714001713ebd0fb41a818e05fd11940fd12f427d09d40090b63669046, 0x6811d047b11e83160ced09d427d002446402e010d0b6, 0x44cc012003d0c61b041341ae0c0b0a1c28a3ebcd9a4118dcf44c10fb41a818e05fc16e44d0041140017140fd0b613a112f0631119400909f4274ee5,
  0x6c104e01373b64c0f44d416e05c4d9a4118dcf44c10fb41a818e05fd11940fd12f427d09d40090b6, 0x4fc010016a11d45000ba006e010447411e91340c5833b4318c4104f50c5003cc6d44d913244c0faf43ec04300b8d9a41190b6063817f40fd06a13a112f0631119400909f4274ee5, 0x4f0c261a34ed6409cd4109e8c23314ce743298d0322d08b600488b830b0d9a36cd06a05b803544c850005c44f240fd09f427512f42ec03413f418c05fc18e446500242d91374118ee5,
  0x1a001f107846333314cde32f50b530c0012316813c05401310554ec51a35027350427a3d3000b44e10bb140113200d016e05c44fd13c913741a903f44bd09d427cd9a41190b6063817f06311194008ee5, 0x1b1015b04fc1513104c600ba06e00c90faf42e0c0a30ecbc043ec02e05a81650574010003d13413c84e01158f5206281713288ee4359cd7d44e418c05fc18e4464d6b42d8d9a4119002427cee5, 0x3414056343cc57,
  0xcab3570d323500939344ccfe32ccca5356d13b2520d9c24ec2d72f0093d33a90cb0c5893e3614dbb35946fe11e46d331a01732f30bed13a8c1242e0f52004000b427509f35ac04300c8c5300b913a3ebcee5, 0xcea36ed13b1b4c2e9252000e0c58f701ba047931a0bcc2fb509d427cee5, 0x5611dc4180180c43315c2e80ba4bc0427509f,
  0x6e80ce433a44f803a0038c06304909d00c8c5344e8ee5, 0x3d4800e13a86e844f4bcc2fb513f427509f00c8c5344e818f05c0ee5, 0x33a0a5734882e004dc282,
  0x1451cb4748450400e10600561c70c57004431642fca5832f0db7, 0x41d004400e308cf5200f44ea45082e80ba4f7011e4bcc2fb509d427c032314d13a063c1704500ee5, 0x11e43390ce90bf432001131584e3450d1403490d89449ccf9427509f00b80433554faf059113c063cee5,
  0x1cbc2820c846e9108c2e73dc0c682f3109f44e8ee5, 0x4380a0800e3018c12, 0x59c72f139c28200f403a1c70011451417345181384314c70303d14444f10ca427c04300c8c5300b913a063c170,
  0x43190c52ff405500444181ba04790c843233d35072003800b308c0413d4803d13a816705cce072f3d147427509f44e802e010cfaf063cee5, 0x89d32f889e347401233e0c233418f5200f44e413a8c822f1513c432909f364c04300c8c5344e818f05ccc19452002e, 0x41080550168418317c4790c843233d34f3c003800b0104f5200f44ea059ce074524c19452018f427509f44e802e010cee5,
  0x2821d20732, 0x7c11e447a42fd0c8004514b05146b7349012836251272fb4178427404305744fc118c16a0594e07059c4e500c8c5300b913a427c28a33e4d553ebcee5, 0x1f047911e833a42fd13e31802872ff80110038c56304914c42740433ebce0700e84fc0040463059c16a139514a00c8c5300b913a427cee5,
  0x2821cbcc0f45340100594463381c4fc059c16a139514a427c032314c02e44e8ee5, 0x5dcc4e44f000b, 0x252113b0bbcc8333a8c270c5805d36ec0120a1c4ea1b4cc2c38a0f520038c681ba0032314d13a11e509d427cee5,
  0x6b80548145, 0xc6114b308cc5700442e94320bc00c5909f44e8faf, 0x6bc04bc27e1a904e445491514540d24362512733e413d0a2804300c8c5300b913a3554faf058cc3d05e04794274bed306914e427cee5,
  0x308c2820048c424314ed9303d1532f3017330f4c1a453c18344e802e010d14e, 0x48c2330f4e9400e800b1a904fb316013d30c412f0a1c1523b6417305e0c0d2f3d154427c04300c8c5300b913a3ebd14e, 0x1bfc010002cee5,
  0x2871af04fb35a028200e8cd31d044fc35141703558c6d44e8ee5, 0xc2300e801211dd0c801d807c11e447a427509f44e8ee5, 0x1157454812845451270a28faf361c8194560bed05e0c1a30f41651394032314d13a427c04300b8ee5,
  0xc420a08ed9303d159308c01243203164560bed05e0c3d3068165010c4e500c8c5300b913a427cee5, 0x4fb35a003a334c4fc35141703558c0c049d1270a1ced905e0e943034bcf4569156361c8191395155453909f00c8c5300b913a3ebcee5, 0xbcf05e418d,
  0x59cec913a8c8938a0f52427c032314d13a
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkBlock database 4381 hints22 = true := by
  decide +kernel

private def hints23 : List Nat := [
  0x2e81074bfd0c843230048f3c308c04100f513a3ebce07, 0x449c1273b64faf, 0x2b00c823af115e343817313804ea059cc0d457cac2003800b4574ca33030e070584daf060016c05f8e65456d09f00b80434570ee5,
  0x3af0d0e2b00e2d2b08d941a3c14610e000e002c2883d484ea3a50ced1a5cbe0328cd4805e016136bce072f3cd4109fd0a00a39160427d13a010cc5300b915c, 0x2e8435cd244368cf904f428a010cd55, 0x4363b30ee5,
  0x65907981e2, 0x10c195465b4590dda, 0x78864a1944cc533791651260d5c3500d1333f871a32cc28200f403a356c6e9108c2e704dcc0f4588d650b5c1293624c68432c6e8003d0c82f003160c5c16744e8043314c02e3ebc183457c18f373d161058d15c05ccd8511e4bcc4274bed427cee5,
  0x3488cbc09f8db7, 0x303d1620b9c06236246e931a10cb003cc60459cf3c010403d13904ea4598bcc05ccbed427509f010c032314c02e44e8faf35b915f063cdcf45841634570ee5, 0x4790ce433a42fd0c831050da04f428a427509f010d15c4584faf063cee5,
  0x1e219286513314cde, 0x24b194464e, 0x25e1958657077d16b459116a,
  0x32cccfe356cd85344c42311e4d40018cd5c126109d427cee5, 0xc7116d0b9c31d3594c290bb02d741c916c110813f1a410da003c29a0a0813704e10c5303d16900f403a059cc0631584e343e0c123065168457c183063d09f010c032314c02e44e915c3ebcdcf4584163, 0x10be1d210bd04d813b310413d413d04e431400f13f046305a8165059c4e545b909f00c8c5300b913a4570faf373d161058cee5,
  0x5a108d1620ba400f, 0xd2e44a0d811ba46b50b9c137303d1703624c68432c00f4320bc0010cc5300b8faf45bd15f05e0dcf458416345704794274bed427cee5, 0xc0f0b9c28a1ba4c47302c00f0048c60308d16700f44e413a80590c5917111e515f2f301732fb4178427509f010c032314c02e44e915c3ebcd6e373d161058d16f060cee5,
  0x4790c583390ce909d427cee5, 0x428c05f0048c43315cc0b0ba42870a28bc0, 0x6bc0a682823b64c0f45d117330181702ff0c56138cc1945c8183427d13a00b804345711613ebd16f,
  0x31643211580048746302d15104f428a010cfaf45bc4e545d4032314c02e44e909f2fb515f05e0dcf45841634570ee5, 0x44984fc05c10cb31b400f43151764570faf373d16145bc165139517500c8c5300b913a427cee5, 0x1f047911e83160ce909d427cee5,
  0x6bc0a682823b64c0f45d117813f01702ff0c56306517705944e545d516f427c04300c8c5300b913a45711613ebcee5, 0x308c01200f474745a413d0a2913a00b915c4584faf4321173010d09f, 0x308c0110a091451cbcc0f45e90c845ccbc5059d09f010c032314c02e44e8dcf4584178,
  0xc390158be901886e931a00120044c603cf0c23459c04100f44e413a909d427c032314d13a3ebcee5, 0x3d308c71a, 0x11d8ee5,
  0x11e4ee5, 0x31a0ee5, 0x3864ee5,
  0x3484ee5, 0x394cee5, 0x11c4ee5,
  0x31c4ee5, 0x31b4ee5, 0x1c58ee5,
  0x3944ee5, 0x13f0ee5, 0xfd4ee5,
  0x1c54ee5, 0x1ba4ee5, 0x2ea0ee5,
  0x1204ee5, 0x1b88ee5, 0x1268ee5,
  0x126cee5, 0x1380ee5, 0x13a0ee5,
  0x1394ee5, 0x13c8ee5, 0x120cee5,
  0x31f4ee5, 0xfd8ee5, 0x1ba8ee5,
  0x13f4ee5, 0x2fc0ee5, 0x2fb8ee5,
  0x2fd4ee5
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkBlock database 4445 hints23 = true := by
  decide +kernel

private def hints24 : List Nat := [
  0x37acee5, 0x1c50ee5, 0x1008ee5,
  0x1ba0ee5, 0x1234ee5, 0x1b4cee5,
  0x2ef0ee5, 0x13c0ee5, 0x1424ee5,
  0x1c38ee5, 0x1428ee5, 0x3838ee5,
  0x3978ee5, 0x2fb0ee5, 0x1bfcee5,
  0x1238ee5, 0x39a8ee5, 0x39d4ee5,
  0x3a28ee5, 0x3ad8ee5, 0x3b30ee5,
  0x45f117f45ecbcc05cc02e4274d6e45e4bed432817e010c020457c178373d161058d15c, 0xa091891cbcc0f05a8167453119446cc032314c02e44e915c45e50ca05e017e010c020, 0xc5917c43211580048bcc05ccc3d45691b445f515f4328bed05e002000b804344e915c35b8dcf458416345e417e,
  0x2821cbcc0f, 0x10a3017c011310cc57118c2e945a51b6059c03d2f00c1a3019178059417031584e330651b545e417e3ebc02000b804344e9161, 0x3d1cf4d010401146504ea413c167324917d3a7c17005e0dc12f2ce072f3d1b7373d161008004300c8c5300b913a,
  0x1ae428204e0c0f0ba4e0644ec9482f0031611e8cea017005d36ed180468cc89004000b3ebc032314d13a40fd09d, 0x2e2461117e341d0bf3608d240048cb13624747449ccf904f428a3554032314c02e44e8d87206402005a4d5e, 0x1af813704e0c0f46e917d373cfaf00b913a059c4e946e0043008109d,
  0xce8295cd2233ec14a351c72d04d8145, 0x116330ac012004514b46f0cbc36dcd2404a0d6336246fe449ca5833e428a2f351b62d40c8942e000e1160bc546e51bb2f30173063cd973554faf35ac032314c02e44e8d87206503f05a416705a84e946e0043008109d, 0x1222010806201412942f90591d2013604ecc4104f504f41390c5373c00f0040faf,
  0x4a068f1adc145452c0111bf828a2f351b62d40c8942e0faf35ac032314c02e44e8d68334cd453558bc546f8463059d1bd05a8169361c81913a404340fc02042751b8, 0x1281a3c6b7, 0x246196466007b104342f413b310428200446bb452c13404d51c04624faf,
  0x2d7cb5c34e0d3c2d84b592d8917d2d580112d54169, 0x470413d0a291b64624bcd2d44b544708dcf00391bf35a0cd33514d561160bc546f846346f416a059cb633ebc032314c02e44e8d87206503f05a44e946e0043008109d, 0x252113b2f003160c5517f33a805c36ed1a3460000b00411b94274032314d13a,
  0x10470c141d16734900123624c0b449ccf90a28d55427513a, 0x6c104e0137303d1c5457cd6e45f4dcf47101772f301733ebc02e44e8d87206416913a51b8010c02042751c3, 0x2b18ac52b0cac13af0d0e35a0cd3328cd452f34d562d41186002c0104558daf,
  0x315c2dd0c60316, 0x4780c902e8, 0x2e211ccc3247251c8335ccf400c8c5344e8d79,
  0xa1c6c1141c16f461800f31051ca1d2028235d86bb04d11c04544d872064169373d1c740fd09d2b20032314c13d3ebc03a00f513a, 0x1361d20c41413c00f118cdcf, 0x2e9315cbc00c60316,
  0xc6847330c8032314d13a, 0x1784781bb8c29, 0x11cc3240ca91cf47351cc472c17500f403a45f4c23471d03f2b204e94274032314d13a04f4faf,
  0x741413c12843690b9449c0430a2813d3ebc03a00f513a, 0x13b42f4c41413d0be003c46305d51d1361c81905a4dcf471d03f2b204e94274032314d13a04f4faf474028a47191c346e004300b8020, 0x20101290488698201880504d813b310504f42f800f462d1d2361c81905a4dcf471d03f2b204e94274032314d13a04f4faf474028a47191c346e004300b8020,
  0x5bcbf9471515f3ebcd8720644e946e0043427402035b8dcf, 0xa1c507302ce18004800f, 0x5d11d047330c8032314d13a,
  0x4724c4147511d500f403a05a51c740fcac800c8c5344e813d474028a47191c347591cd474c4e946e109d3ebc04300b8020, 0xba8efc1d09186004800f, 0x6e11d44770ba1167430cc4147611d747591cd474d1d004f428a3ebc169470cd6e373d1c7471903f2b204e946e0043008109d00c8c5300b913a,
  0xc23004828238606ba003c6c104e01374314ed9303d1d9373d1c74718032314c02e44e8ac840fc16913a51b8010c02042751c3, 0x33eccd7351cd2804d8145, 0x5c461117e45fd09d,
  0x12452d0c6473431647711db33d0d2428f8d63362512705dcbcc365cd87206402005a4cf93554c8900c8c5344e802e
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkBlock database 4509 hints24 = true := by
  decide +kernel

private def hints25 : List Nat := [
  0xd681970cd305d4d452f34d5607ac1e533586ac42f474104d813b, 0x34b4d89, 0x32034384754758ca30ca03163af0bcd4318ac11ab11de2b08136454514b010cd872064daf0a290b835ac0202d402823224032314d1dd35d8c3d05a413b34911df2854c420a1ce2844e802e33e4d55,
  0x11e00670ba11dc4758032314d13a, 0x451e01d050c64734316478413b34911df4774a150a08d76310828732250b838a0f520038d6b008004300c8c5300b913a30f416933e4d55, 0xb986ee310c3240ba4bc0,
  0x324473d1d6, 0x452d1e34734316479003d00e917d308d13a, 0x5c315447511dc0730ba02e947711d60c590c3459cc4100491e535b8dcf478813d3ebc032314c02e44e8c5230f51da40fc16913a51b8010c02042751c3,
  0x308c2820048c424314ed9303d1e630f51da470c02e44e903f05a44e946e0043008109d, 0x32580120c6805b11e0c2f310cc57019c0630ba4bc00cf4339118c16a, 0x31647850c63180012302d1e83698c9d0a1cc1242e0e283d491c4002c0103ebcd6b00c8c5344e81693064c5600b8cee479cd5313a51b8010c020427428a,
  0x63c463436800f, 0x47850bf31051ea00f403a301816a059cfaf44e8169, 0x11ec07c019d1dc475831601051742ff11eb47a413d0a28faf00c8c5344e816913a51b8008109d31591e700b8043,
  0x28230186b905a8167, 0xc0605bc29a1b04c0b47b401204e01374314c703b64c0f, 0xae82b98d252b90aea2b880112b7cb55325cb543518b5232a8bcd3694c12059cc1a,
  0x63c4634368011, 0x47850bf31051f000391ef00f403a301845805a816730691ec04f428a47b8c5630651e705a503f3ebc032314c02e44e8d8720644e946e00434274020, 0x3db0167,
  0x3cf11d8308c03a141cc3105bc16b1a6017704e81273008bcb373c00b4274bcf054813d3b64c0d47c8faf31a4032314d13a, 0x308c03a004850730c4c3d05bc16b1a6013a049cbcb373c00e47ccc69300028a0a1c1523b64c0d47c8e9447c4d8720644e946e0020010d09d00c8c5300b913a, 0x455ce78003d0c33490128362512705e1178010c18e05701654650020455817f0630032314c02e44e828a33e4d55,
  0x11e142fc03d00e8c41462400f05a8e783ebd194455817f0630032314d13a, 0x11cd1d051e104ec2821b046ba0a1c50705b91864274165465018c00c8c5305fc03a00f513a, 0x4784316430cc41003d1f700f403a465115605fc18c00c8c5344e91f604f4faf,
  0x6e11d447a459c33b310406344351d847711d64735189308d09d063919435b8dcf455817f0630032314d13a04f4faf, 0x117202463018cccc53378cbd, 0x25e1f687db47e8da43450cec05251261d0400f1bb0c5d0c782e7017c0813ab46bc310cc5745d028705c02e92ff0c192f011f545e11f800f51f947d813405151c004f428a3530faf010d09d063815c05951940080dcf455817f06311f400c8c5300b913a,
  0x44a118b34b817036046c11ad416e4618e78003c13804dd0c53b64c0f47ecdcf455818e05951940630032314c02e44e802005fd1f4, 0x2f14171, 0x3514cc9334c16e35a0ddd2de81eb0038cd6,
  0x7ca08400d31508544, 0x7c8346cd3047fd0db094865a043011f04502d3195465c3ab416e2fe51fe0b88d4733ec1e53358cd742f4cf40a08d763108287016c056473513e126047700f403a308c0114318062017d1573490c43315c2d704a0d6336242e9449cbc02fb417845e0d97010d09d3068c3d47f416547f0cf93554d79470028a063815c465018c00c8c5300b913a008017f47d0faf, 0x809092c24e196c16e30fc17547f81e533590bd43191cd0c591e104ecd24477ca150a08c420a1d1ac32250b838a0f520038d6b010c15c3068c3d47f4165465018c00c8c5300b913a008017f063828a33e4d55,
  0x682044011f045065c0c906553ab416e, 0x1752fe4c3f, 0x1e54808012,
  0x430d20442f4bc04734316410d1e104ec2821b04c420a1c50705b920347dc03d00e8043427415c3068c3d063828a4804c5205951fd465018c00c8c5300b913a008017f, 0x6e11d447a0ba033b459d1d64318c4147340124624c23481413435b8dcf4804c5248011c004f428a3ebc043427415c30f51fd05951940630032314c02e44e802005fc18e47d11fc, 0xc230a0801231090c53b64c0f4818c3d47f51fc0595194063017f0638020010c032314c02e44e91f4,
  0x3db018a, 0x11d83cf0c2300e816b465050730c4c9205e017705b416e04e8c022f2cdcf002d09d2f3c13d3b64c0d4820faf31a4032314d13a, 0xc2300e801213ecc3105b8c0c05f515f30f4e0705e115c00c8c5344e8bcf482428a0a1ced9303520847d004300b8e94481cd872064020,
  0x48c2330f403a05ac50730c4c9205b813a2f2cdcf0038c524828e944274c6900c8c5344e92090a282873b64c0d482120747d004300b8020, 0x48c3a308c27e00e84fb30c416e3490c0c362417d457d1270584e0705e115c00c8c5344e8bcf33e4d553ebd2090a282873b64c0d482120747d004300b8020, 0xc0205dc00e464cc00483120b31a413d0a1ced930352082f3d20747d0032314d13a4274faf008002e,
  0x3818c573508072432c4911260c7236a43160c5c8c845fc8c62f30ce71154cda05a8cfd38fcc6942e000b0040d6b36f817e05e0bed41a0c35357520d416802000b8043, 0x10cb003d04e4148d42373d20e05e10684168faf008004330d4d5d483402e, 0xc0f449c271063cc06118d0cb003cfaf0080c353508dcf002ce28483cd5d00b920d457016305a8167,
  0x145418068f04f504f41390c53ebd15c, 0x138d0cb484000f484416305f8020010cc353508dcf002ce28483cd5d00b920d, 0x1731a4d1ed04e0137303d127063cfaf00b8d424834167,
  0x46f8463484c16705a816941a903f13a5212373c00b38a120f008002e010cd5d36f920d, 0x8011e917f0c5cc5f, 0x11b60ba4c06310cbc00c70bed0ce8faf,
  0x4517d432c178010c851214084c336ccd534a8d7b35e0d2b00c8c35347cd5f38a0020321c02e3574d42373d20d, 0x8570044c06315921700392154858bc5059c16a059404336f8cd4215485221448502130cdb3354d2a35ecd7834ac03230d4d1f357ce280080c87485002e357520d, 0x1731391194138d21805f8020010cd7834ac032321d21430d4d5d00b8d1f357d20d,
  0x2d44bcd2d511c1470813d0a28d6846d8cd3308cc450044463484cdcf351400e35584582f1416705a816941a903f13a521921448502130cdb35e0cd534ac03238a0c874850b633ebc020010cdbe30d4d5d00b8d1f357cd2a35ed20d, 0x5a1260c570ba02e92f0031645fcbcc1cacd2409e4cf931c01283508d89432cda923208c6339ccda33f4c6942e000b0040d553ebcd6b0080dbe30d417e2fb4bfc486802e357520d, 0x10cb003d2113508dcf486c02030d4bfc486802e357520d05f8163,
  0x2decb7d3324c3f3558d45334cd682f0803238a0c874870c3543281782ff121a00b8d5d483417e010c020
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkBlock database 4573 hints25 = true := by
  decide +kernel

private def hints26 : List Nat := [
  0x1732f0919438f921d05e017e0080bfc486802e357520d, 0x45f41750048c8638b800f, 0xc8047311d43281adcd79335c3163690cf4431813b3450d763104cec1a4813d353104e4314faf05a4173,
  0xb7d30fd21f4880b7b3324d563514cd33508d7805ccd68373cd2b2f0800e00c8e2805a4c0041a903f41a04e94878bfc4868020010cdbe30d4d5d00b8d1f357d20d, 0x5a126042345fc2e80ba4323, 0x30d31c8c512f9d2223c8845542e0e28003c00b,
  0x121cc8c3d488cc3135a014a334cc923514d2405c016c3558d89303112733e515f0548ed93a7cc0d47c8e943554faf35ac02000b80433574dbe483515c05841782f3d221, 0x1731391194, 0x6c004fd181110813804dc0110048c0f308d12700f4d422ff8c87303000e002c16c370522535e0d2b13a8e3e38fd22405e01614570faf008002e010cd5d36f8d1f357d20d2f3d221,
  0x5bcc92141c13a35e0bcb373cd2b003803238a0c00303450147c8e9413a52264884020010cdbe30d4d5d00b8d1f357d20d, 0x449cd424314dcf003c0103ebd20d, 0x1ab0e4b3928be3308c01236a4d682320cd32318d45339ccc9336817033f44552de8c0942e1156002cc353574178,
  0xe2e05c0012462cc2309c50c5303d1273508dcf48a4e7848a01783ebcd6b008002e010d20d063817f0631227058c165, 0xcd73690cf43450d7635e4c4133b06921a3c13d3530d4241390c5373c00f0040e782ff122a3ebc02e357520d063817f0631227058c165, 0xb7b3324b7d3514c3f334c16e35a0bc200c8e2830691fd321d22b0594c35357520d00b9227,
  0xc2709b115f3930da906088c8139c8c611550b800d0ce73368cfd35ace7848a0178321c032465122c008017f30d402e357520d058c18e0631227, 0x123860182462cc231ad427104f10c5303c68f449c26c457cd42373c00b48b4e7848a01783ebc0430638163321c032465122c063002005fd22730d402e357520d, 0x11c009e504e4314e7948b8032465122c058cfaf008004330d4d5d483402e063817f0631227,
  0xcd73690cf43450d7635e4c4133b0692470013d3530d4241390c5373c00f0040faf, 0x271303cc23449c01205d52203218d4235e0e1805b8dcf34acbc2002c03238a050039e12303ebc04330d4d5d00b8d1f357c18e05fd03f41a919348bc18c489c02036f920d, 0xb7b3324b7d3514c3f334c16e35a0bc200c8e2847f4c8748c4c35357402e40fd19348bc18c489c02036f920d,
  0x48c11fd39e0bfc48c919341a903f48bc18c05fc18e008002e3574dbe4835227, 0x3843a38a0012321cc3a488c14a3248c31349017005b81293624c0c3a7d127457c17d05e0161381d15c35ac02000b80433574dbe4834bcf054828a33e4ed93035208489d2333554faf, 0x390b83a7c5070610f31386850035ac02030d402e3001234357520848cd22736f920d,
  0x50705b8d782f2cd2b003803238a123530012344821233489cd1f30d4d5f36f8d5d483402e, 0x1225138d178459d0c6310413d35b90c5373c00f004004600c9185314d13a427cfaf48d817e, 0xbc03818dfc4640be32f30173058cdbe2f24bed,
  0x1ab4e4a, 0x54cc0f1a5905209c4d4248e4f9213a8170059c455469d238416d05a2f24c6938a0010002d236457017e058cd880118c353575237, 0x1451a3d06004f813d303c2712f2400f4844d42373d23a48dcfaf48d915c05f8163,
  0x17c495315cc740ba403a2f011b648587102f1517805a81670594faf427513a, 0xc440ba405543210c50044057308d1dc464003a2f312252fb417846504e348f004600c9185314d13a427d09d3ebd23605f923b, 0x38411f041492113508dcf04f813d00391b600f52151c412162f1416a059c1653ebd15c05f816336f8e28321cd8830d4d5d,
  0x1225138d23e35e0d2b00c80463620d1f321cc35357cd5d48f523b48d817e, 0x4844dcf003c010, 0x697063c143469c692059c165,
  0x1431a48697060c18f, 0x41480250625194469d241008cbc946152421a3c17e058d15c, 0xc4100383fd04f50c6302801146d9178059417838401894625194414817000c80463f78c1e44e909f364802c490868f4571240490c2773ebd236403523f058c17e,
  0x1451a611b60a091a81c0c69205a816705952421a3c17e058d15c, 0xd272200d7734d0bc333fcd0132b0db635e8d6d, 0x3240d88462119449192454910d6a4901243490868f09dd00d48fcfaf48d915c05f8163,
  0x2712f24c0f003ce060ba50c82f00dfc00c91902f08bcc05ccfaf36f8d8805e0bed, 0x1154170002c6ac3928dcf04a0d423ebd15c, 0xc0f0a6813e41492492f24faf48d817e3620046,
  0x373cd420041240492924805e00462ff0c35357523748d817e058d247, 0x11b60ba4f3b4640faf427513a, 0x46d82e90c54495018d24c00e8c2300451584320bed05e0bc03068c3d45e01653ebd15c427509f44e9185,
  0x6a40b7515104f504e4314011308d1dc464003a2fb4bcc05dd2251389194493404600c9185314d13a427d09d3ebd236457017e491d24b, 0x2df4b7b30fccc93558d45334d22546b8d6835e0bc234ac0323620d1f38a0bfc321cc35357cd5d493924b05f9247, 0x1a6013509c4dcf002cc4e0644178,
  0x46b86922f0814300946974149250008cbc9461524048d92471a3c2773ebc17e058d00d493d15c, 0x4650165060cc1a05e10520118032307913a427c17e, 0x697050c1781a48c1a,
  0x118846241820594183494c4fb4918d5d4948d6a494468f09dc02c403524f491cfaf48d915c05f8163, 0x4625188064c26c1a5c68f04f4d4241390c5373c165003c01048c0faf, 0x119400c8d88321cc35,
  0xc903621188465124649591fd35a925535751a93ea018c, 0xc41431813d45e10c5465000f004004600c9185314d13a427cfaf48d817e0631254, 0x50c6971a491c0,
  0x303c29a04f92594924bc948c0faf48d915c, 0x2f74f3b2f0002739351a72f24dbe, 0x470026c4138dcf003c010496c032465016549681780118d882ff0c3535752583ebc18c495d254058c17e4571236,
  0xc41431813d45e10c5465000f004004600c9185307913a427cfaf48d817e0631254
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkBlock database 4637 hints26 = true := by
  decide +kernel

private def hints27 : List Nat := [
  0x118f0ba82e9, 0x25e1f687db, 0x78863019b4cf33378d2932f525f3690d143104cec05b81493530bc21d04c0f04d026c09c4dcf002cc4e050c19105e0bc946806924965230495d236364900d4700277497017e063125445701633ebd25d,
  0xb2f0cdcf32b026c35e8d6d, 0x182391cbc249841654980d5d49751c009dd25c3ebc18c495d254058c17e4571236, 0x46d83210ba4495018d24c00e8faf427513a,
  0xd8b326525934e50c641390c535fcfaf, 0xb0c231254011018c3214990f3b31dc17046252632fb41782f00c1a45e016546500320119185307913a427d09d0631257495016305f915c48d9262, 0x2deccc92df4d4530fccd305b8d683160bc235e8cac33fcd773068c340594d5d,
  0x609253391cbc2470124609dd00d4959266357526535a9262495c18c495016305f915c3ebd236, 0xda43278d14353ccec1a3d00d475831605a509f, 0x18c464c4e9,
  0x46990710ce417f47711d649a031649a4cef36c0d043435062459d0c604d8d9d310413d353104f3680d6e41390c5373c00f0040032011906a4614c1e44e909f4274faf48d9267, 0x1451a38698303c2711c4016a059cbfc05ccbf43508d78373cd2b002c03238a0f2a3620c3548d8d5d347cd5f, 0x1254060018cc43315d18f0ba4bc0,
  0x6e45f917f0ce526c473469809c40232f2400f3104cef3278da43450cec3530cf134b8135373c00e3160c0049852423604d4f050cdb0365468f1a4827700b100d49acfaf48d92673574dbe49a815c05a4165, 0x478019c063463c2e9, 0x6e45f917f,
  0x4780ccc34630b407c49bd26e0048c4131e4cf405bd07635d83161a606921a5d26c454413e04f4d4c303c2713508dcf4558d7a32b0cff141cd7700f4023009c5002f2416748c11a649b4faf48d92673574dbe49a815c05a4165, 0x8111ec47a, 0x1e218c066d33cccde34a4cbd,
  0x18a025e09747db49c927130b40123104cef3278bfc369126e04d0d4f36c0175345033b0c5868f1a4869733b126c454413e04f4d4c303c2713508dcf4558c7935e816e32b050733fc03d008c02735dcbc91400c0048c11a6495c18c49c016505a415c3ebd236499cd5d36f926a, 0x38a0f2a002cc35373d00d3508d5d, 0x69704f813d,
  0x2f2400f09c50c531c0c0f, 0x12690118d88, 0x68f0620698,
  0x106a49e01341a8c27009c4dcf002d1a33388cf636a02dd0ba4d5a49bd18f0ce526c009418c003d269464cc73139900d008c02730d4c9049dd273499cd5d36f813e49d926a48d8faf, 0x126f0ce4316, 0x10c6310400f004126c04f4faf,
  0xc900078d8849e927b35e802c32b0bfc33fc177063cd7746984ff05f127505a4faf3574dbe49d923649d017a05fd27949a9267, 0x9747db1f64e33062016f1a6027009c4dcf002d1a3009400f0ca033905cd269464cc7349ec4e6008c02730d4c9049dd27c3574dbe04f927648d8faf49d017a05fd27949a9267, 0x324002349dd06a057127d36f926a48d9267,
  0x31140110c88c5d464005f0180c5731d109d4614bc0, 0x6be0c84173311401104e01374314c0f38182e949fcbc049e818c3ebd18540fd09f4274032307913a, 0x12540600ba0c744108bc00c54316478403d00e909d427d13a,
  0x1062459d1d635b8316373d0c600380123224c234a04d244034d8949d4cf93554faf427c032307913a05a4175, 0x69709dd00d308c282053401131090c53b64c0f4a081753068c3d3148f7b469928005a5277011906a40fd185307913a427d09d3ebd236499d27e, 0x38e28373d00d35092751c3c4ff063c1673574dbe,
  0x36d8d012f08d3405ccdbf30685003574dbe, 0x1c411b613fd28405a81674a14faf36f815c05a4165, 0xb7b2de8cc93558d45334cd682f08d7a32b0cff35dcc1a1400b7d059d1a64a181653574dbe,
  0x9c4c0f38182e9463cf700044ba93044c454a1418c05cd19340fcc731399246008c02730d4c9049dd28736f8d5d4a0cd6a49f92673ebd236, 0x119447c81733704e9f3e6001005e0bcf, 0x48c3110e8d680528cd33248d4505c0d560038c0c38a0d2433e81274034129362527533e41523b64e9f30f4c0d47c8e943554faf427d13a457016105e0bcf,
  0x1a9012f0548c9309f83fd00380113224c2300f44ea, 0x308c03a004522530c417d3ea128b40341291b00c0249d413d3ebd09d4570e0705841782f3d28a4a24032307913a461509f, 0x308c03d09d84ea1b00fa8004413730350c531c0ed9303d28c3ebc1782f3d28a4a24032307913a461509f,
  0x16c464919405cd28d4a292892f3d09f4614032307913a, 0x324816f413cc312f2cdcf003c010, 0x1a5c16833e8504141cd0633e0d1d362800e3a7c17705ccbcf361c81904f413e3b64c0d47c8faf,
  0xe280038cfa4034e9f49d417505a11a64a40c524a3ced9361cc0d20651f23a50faf2f3cd93, 0x308c01100b003a30c44e63ea017313a51934a4528e00c80464614c1e44e909f42752362f3d288, 0xe08463d2223c88012009ce2830acbc9002d25a004123636f804604f8e9f04a100d3490d8933e4d5505b0c3135a0cd33514d563030d4249d515c05e0ed93034d872064faf3a50d8831d8d5d4a48bcf47c9288,
  0x43a0038012295cc3d296129333a0c313488d680528cd33248d4532f01703558db73030d2404a4d423624e9f49d41784570bcf054812f33e4ed93034d553ebce94361c8193620c7647c8d5d4a49288, 0x38a000e4034e9f49d417505a11a74a4129100c8d931400c004a50d872064e943620ed931d8c0d47c8faf48d8bcf4a20d5d36f9292, 0x30342fd0cd4c72463cf3b3c89249011816c38a0c35303000b004100d3508c0249d413d49d8faf48d8d5d36f92924570e0705841782f3d288,
  0xf703cec0323620f4d321cc35303100d3508bcf3574dbe, 0x9d8c2313a80110118d882f24c9009c4f9e4314c70303d2754a5c18a3ebd2364a492954570e0705841784a581732f3d288, 0x35e04fb34ac032321c17d40346a449d413d04bc1523b64c76303529805ccfaf3574d1f357d2924a5515c381c16105e0bcf4a21296,
  0x5b1256303100d3508d5d, 0x18a13a8c0d3764c2300440463620bc932402714314c703b64c0f49d529a4a6529605e0161381d15c3ebd2362f3d2884a49295, 0x1398023009cbc93e6017705cd2362f3d28836f92924a5529b,
  0xc90008cd88
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkBlock database 4701 hints27 = true := by
  decide +kernel

private def hints28 : List Nat := [
  0xc8c873240d2b00b002735e0bf44a70173464d29d4a6d295347cd5f36f8d5d4a48bcf4a21236, 0x2e3078c53, 0x19981e607847e3,
  0x9386201f6ccd232f52a03d251803d340413f384ea0628edd0048c2300e8144489468f3b141703010dc12f2c00b2afcebc3438f9805cc04609fc032328ce0736bc697350428e05e0e942f801612f3d13a45710a04a7d29e427c02e, 0x4650f424a840323a50be00584bcf44e915c428129f4a7909f, 0x33dcacb2b240112b18c042f2c00e308c43800e814405192251a3cac42b08ac02afcebc3438ca3381cdaf1a5c16105e0bcf4570e94,
  0x365119438b4173, 0x4a8d2a200b80460a3827f35052a43a50ced3520e072f801614570bcf428129e00c929f44e909f, 0x122500b0ac24a8cf9846152a52b00abf3af0d0e4a90e9433b4be0328cd4805e016136bce072f3c032350427f428028e011929f44e909f4a7915c,
  0x30d50a000b8020, 0x11ab2f30bed, 0xc2b0a680123194c1505c0c0e3260d42,
  0x277429c68f050812d1a44ec54aa52a8393c18c457017e058d2a730d50a03574165, 0x9c474131ac3333558c2d3514012334ce1835a0bc2009447a11dc07c0c04bdd0c591ab37e0bed4570dbe31cc0273240165059d1a7, 0x36fcd343a2cd010094db62f0816e4aa4c6b04a8d4230d4c4e4aac17e059d1a74aa8c73009cc90428129d4a9cd5d4a9929e,
  0x38b81700048c65316915c, 0x1421a3c692, 0x4ab429a09dd2ae3b152ac4aad2aa059515c05f816330d4c73009cc90428129d4a9cd5d4a9929e,
  0xbf737f003d015d18f139d17f2f301732fb41783574dbe009cc90, 0x429c14209dc1311a452ae3b152a94ac0e4f060c18c457017e058cc3531cc02732410a04a752a735752a64a792af, 0x463cdfc2efcdbe,
  0x9dcc6e409c2e509b0c853a2c06537e4df82fdcc382f012b2002cd772f0ccff32b002535e91a746512b14abc00f4570d6d05f816330d4c73009cc90428129d4a9cd5d4a9929e, 0x3790bdd46acbed, 0x11fd3114c1a4ad00114abc16531cc02732410a04a752a735752a64a792b3,
  0x44c454ac4183063119448952b54918d6a4accc73009cc3532410a04a752a705f929e35752a6, 0xf14002c01005f4dc1321ced82f8115c05841782f3cc35, 0x35e122534ace9805c0dc12f2c00b2afcebc3438161,
  0x1a3c27a36512a438b4d41, 0x4a8c03209fcc874ae12b93a512b7350428e30d404300b80204a7915c3574d1f357d2a6328cdaf33b4d48381c1612f3d2b6, 0x3c5000b004017d3704c343b60be031d8e9447c929e4570d5d4a98e0705841782f3d2b64a752ba,
  0xb3098142370429837646924adced8139d2b83574d1f357cca3381cdaf4a752ba4aec6970a38161350529e05e0bcf4ad915c009d2a6, 0xf14002c17d3704ed84ae52bc2f2515c05e0ced3520e070584bcf4ad929d4ae92bb0a3929e, 0xed837052b90040f984af428e4a7915c05e0ced3520e070584bcf4ad929d4ae92bb,
  0x3854d683508cd340c4d4505c0d562f2c00b2f0c4ea32b002535e92254a7915c35b416105e0bcf4a752bb30d520831d8d5d4ad800f31cc02732412a64af92ba, 0xbf64670dbe, 0x378c33d4b0003d139c17305e0027,
  0x1a44147050843509c4d4231ad2c135e8cac2f0c00b05b0dc14afce4f4a78d6d058529d4aecc3537e0bcf381d20831d8d5d4ad800f31cc02732412a64af92ba, 0xfdd09c4d42, 0x37d01470049027460ce5205cce154b0c1702f2c00b2f0c4ea32b002535e92254a7915c35b416105e0bcf4a752bb30d520831d8d5d4ad800f31cc02732412a64af92ba,
  0xebc2afcd0e002ce2d3704d944b112c2328cdaf33b4d48381c1612f3d2b6, 0xd784894d2b, 0xc8c8730d52463574d6a,
  0x309800e05341423764c751a492b72f8069735041610a381782f3d15c, 0xac02afcebc34392a4, 0x4ea4b2004605e0bcf,
  0x35c4cb03438ccc3af0cdc2b04b17, 0x69a0490d42, 0x9747d91f6cff009c012d1ab06924b30e4f,
  0xc5a0a6827705592cd05cc50613a803d46803f800392cb0048c7332412ca32092b74b24ac205f416c3704d784b18d2b4b1cb184b152bb4a752ba33b4ca335201780584daf381cbcf4ad8d1f357cdbe35752a6457129e, 0xbe04a7d13a, 0x2f94be03b60c35010c02e,
  0x2f94be03b60046, 0xc5a09dcec54ab82713508c6b0c0526f35e800f32b0b7d0048cff2decb7a38b8d770c58cc9355850037e0d453ded1a6334c17330d4c7335a0bf4009cc904b452d036f8d5d4b392cf0594169057129e, 0x16a3028c4e,
  0x16713fc500, 0x194c1730e0bc0, 0xe5205b816f1d08e2e,
  0xc2209dc156409d099, 0xc5a09dcec54ab82713508c6b05b92d700492d60c0526f49e83164b5400b003cc3531cc03d35e8cac33fcd774b50bf4009cc904b452d036f8d5d4b392cf0594169057129e4b4d2d2, 0xe4b5470f49e81673decc1a4b612d34b4803d32412d135e8cac33fcd774b512d036f8d5d4b392cf0594169057129e,
  0x1d042710cccc6b30b400f0c8007c2df401211d526f2decb7a38b83280c58cc93558df835151a6334c17305a4c7335e8cac33fcd774b50dbe357416535a0bf4009cc90, 0x5bc6a830542820a6827100484352fc400f45f91ab21400632134478003805701952d52fdcc382f0127a469870f3698c9d33b92da393d09905fd2d92fd0d5300f48522150c3531cccdb3354d7a32b0cff35dd2d434a8d7b009cc904b452d036f8d5d4b392cf0594169057129e, 0x129d4b6d2d036f8d5d4b3c16505a415c4a792ce,
  0x4274dbe
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkBlock database 4765 hints28 = true := by
  decide +kernel

private def hints29 : List Nat := [
  0x69c3260124, 0x30ac01200442713054fce06212ae4b78e4f, 0x6a80a0816f13fcc1509c4e1b00484352e3cf7c4264e4f38c12dd,
  0x7e30c0cd3a0974c2d1f6c2e93260c0e3230c2b393c2de0ccc48c015d26f463c33900952690ca12df38c109940fd06a31ccc904a78e3305bcc150630173464c4e600b129d00b8c35357529f49dd2dc4b392dd, 0x25d1f647db09c0d424b84e3305bcc1549a506a05cc4e600b0e3006311934a7402e30d4d5d4a7d2774b392dc4a792dd, 0x25d1f647db38cc31b09c0d42311cc2b00492e21230057463cdec49bc3390ca002549a4e4f4b7ce304264173063119340fd06a31cc4e600b129d324002e30d4d5d4a7d2774b392dc4a792dd,
  0xdf913fc50000f52d54b8c00b4b8000f4b7ce304264173063119340fd06a31cc4e600b129d324002e30d4d5d4a7d2774b392dc4a792dd, 0xc74c472fdc0664b8d18f3dc00120044ba93114c1130692e431cd03f00952690630173464c4e600b129d00b8c35357529f49dd2ce4b712dd, 0x1a6027009c4d4230ac0120044c1506212e538c0e4f05cc18c464d03f41a926931cc4e6324129d00b002e30d4d5d4a7d2774b7129e4b392dd,
  0x5003574be04b3d2dd, 0xc1b05a016b, 0x4b9cd873a50819362129e4b391f24ba12e6,
  0x357529f31d92e947c92e6, 0x110c157054415b302c697, 0x311c31f0d2118c3c8803234acd1f357cf063074c1b062d2eb0048011308c02c0100d7830c44e605dc1730581208464c4e9350428e0118d884a792ce2f3d2e64ba92dd,
  0x173464c4e64a7402c00b8c35357529f4bb12ea2f3d2e64b392dd, 0x1e8196916b07901ed377516a0a0813804dd1b63b64c0f0ba4e060c8513b33a8dbb25211a3003871a1c7001246011a1465d2ed3ebd13a2f0004201052dd, 0xd24450ccf946d8167059417e3554faf0630d61338cd1500e913a,
  0x4d4c701ae11514bbccfa362505205f818c01084f301041784bb4169, 0x10420b9d19646d8c70303c2ed04f92f0452c71a1c70011003d2ee05c04f34320041010815c0594faf44e818c2f0127a05e017345fcbed2f3119a4bb417e05a52dd, 0x45b403a0b5d18c1a4c2e704dcc0f3ebd13a3595180,
  0x459c498349005f362442333e52750ba52f24600d553ebd13a35b92dd, 0x18c8cd63378cbd, 0x18c01ef07a0d3a,
  0x657042c65a4bd4ddd4bd0c840160c570b9c128321469304b912c04e01371cbcc0f43b917d004400f4bb4dcf0038e283998faf, 0x3104fc142fd0c54bd92f3373c00e38a0c5f3998317059c4fe4bc415c0594faf44e818c2f0127a05e017345fcbed2f3119a4bb417e05a52dd, 0x498c00f1c410c505c02e931dd1903ced1854bdcbcc2fb41653ebcbc049e919a4bb417e05a52dd,
  0x2fe4170064400b3054c45, 0xc600a1d0c64314faf, 0x119700480114be92f901052ed,
  0x3490d8933e527543190c53554faf, 0x465c01200452fc305418f05a92ed, 0x31810c64314127490000f373d185002d2fb30684fe4bf52d34be127a063119a00c913a4bb415c05a4165362017e3ebd2dd,
  0xe5609b0d423818c5701584910c5c16a14080324bb4d5d2f012dd, 0x69349d4d42373c00e0ba084b1260cdb35e0317059ccd534acbc24bfcbc00c591a145fcbcc05cc15c05a41653620faf3574d1f357cd2a35ed2dd, 0x46305a8167140803246693004bb41690594d5d,
  0x12f6321cc5f3998317059cbc2003d2ff4bf031645fcbcc05cc18c05701690594d883ebcd5d4c052dd, 0x39d0c87329803248c119a4c093014bb415c05a41653574d6d, 0x4dc693303cd420ba4e062f003150c5919045fcbcc05cc15c3ebd2dd,
  0x167469c50248c00324b1d19a4c113032fb41784bb415c05a4165362017e35752fe, 0xe744168ca600c80253620d6d, 0xc0f49d42713508faf,
  0xc2b04a013e49d4c704c1cc063584ce300480113454c154bf0d78063c16a49e8d2b13f930606312ed05701693620faf3574d1f357d2dd, 0x123039e11fd140930600c919a4c212ed05701690594d5d, 0x697063d00d04f8fc1140905a49d80324b1c0254bb415c05a41653620faf357418c,
  0x31c126c4c1c0111c40c154bf0d78063c16a059d27a34ac4fe4c2818c4bb415c05a4d883ebcd5d347cd5f4c252dd, 0x167469c50248c00324b1d19a4c2d3094c14d5d4bf92ed0570169059417e, 0x1a4427f42d113a0594ec5350417e0570169,
  0x50205a827f40c46913b14d41, 0x52d2f41a40ea0, 0x320428cbc0,
  0x45fcbbf0c59310003c0103a611fd39e016a1408032009519a063130e2fb41784bb415c05a4165362017e357530d4c312dd, 0x502063c27f4c3869106301653b14d410570169, 0x3fd4bd00274290011405cc154c18e4f3b1415504c52ae350415c4b4d31109e846305a8167140803246681690595312357530d4c3017e4bb52dd,
  0x13e3038c94, 0x39d071030182714c501714c4c68e05a81671408ca609e803246693124c44d6d357530d4ab8d414c3017e4bb415c05a4165, 0x46b405c01a52ee46012ed2f012fc,
  0x45080603490c57310cd890ba4cf949d51b61c68c23003c0114c58e6601040420594d553ebd13a2f012fc05a415c059c16a, 0xf4a01185, 0x11ad0170069,
  0x373c00e4bccc5f4c651804bb52dd, 0x45a003c0114bd931a38a13173998317059c1653ebd13a2f012fc05a415c, 0x11c439991b61c690444734efc0049316465c1653ebd02e13cc04113f931b4770bcc05cc18c4c612fc49e8d8800c913a057131505dd2ed05a52dd,
  0x452d1cd454413e46d8c233998ca33438ebc2b0400e2b1071a1c6000f004531c2b184f3010502e13f931b4bb4ac80594faf36bc18c05cd1dc2f313184bf127a362003244e817705a415c4c552dd
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkBlock database 4829 hints29 = true := by
  decide +kernel

private def hints30 : List Nat := [
  0xc572fa40662f012dd, 0xf4c68bc50c5c1670570169, 0x6c104e11673b64c0f35b90ee373c00e141cc004c7cc2300f402d0104f5200484f331b11164c7931d4c612fc2f011dc05dd27a2f3017306312ed057016936213153ebc03244e92dd,
  0x391c21160b5446f8b512d40042118ce662f34f7b05a81672d8c15c36213153ebc17f46692ed00c816935a0cd33514d5605952dd, 0x3438ca33af0bcd2b04b502b0800e471cdaf35a0cd33514d56, 0x31051673f0470c43140121c68faf35b8dcf,
  0xba873a2f011cd0c58463, 0xc5701f031f0ba447b30a473a019c2ea4759324118c1754c8d0414c8919f3d391972b20d884c54faf05fd19a00c913a35a0cd33514d56465532005a52ed05952dd, 0x13221c6071a05fd2dd,
  0x4c8c7474c88fc130c104e43140114c98ac83ebd13a05fd19a35a0cd33514d5646541694bb4165, 0x4794dcf46d9322308c718003c0112b2016536213153ebd19505fd19a4c812ed00c913a05a52dd, 0x472427e4758c414c883161af02873f04c304be904e431532839981754c9d32501040422b2015c36213153ebd19a00c8d68334cd4535581654c8519505a52ed4c8113a,
  0xd8b3264d3949d5167303c49501802e7017cc740c850422f00d7f3ebd13a35b92dd, 0xd243624cf949d4c0f0b9c6e4459c03a11d4c74018c32137911dc0ca03164ca8d6e373d322116800f0044ac805701653620d553ebd19505fd18505f11a64c5519a4c812ed00c913a05a52dd, 0x11ce418916735b900d3104c144c8831649d4fc130c12fc431532b05f11a64ca53212b2015c36213153ebd19a00c913a35a0cd33514d56465532005a52ed05952dd,
  0x46305a8167, 0xd243624cf949d4d55, 0x1b041383b64c0f4cb9167141d32d35b8dcf4c8919f2b2015c3ebd13a4668d68334cd45355919505a52ed05952dd,
  0x1af813704e0c0f43b8011373d1c22d553222d504582d44b5046f8e662f3416a059cb632b2015c3ebd13a05fd19a35a0cd33514d5646541694bb4165, 0x6c104e0ed9303d32e459cd6e373d322141cc004cc132f2b2015c3ebd13a4668d68334cd45355919505a52ed05952dd, 0x68309201e2,
  0x10c18b8686194133204d11023378ca132f4da4443cd140a2469233b0b54308cd892d580123490c4133e413e3f04d4c459c73a35b82ea373c03a4738b594c885074c90d3c467d0ef3d391972d6cac83620d5505fce660570d68334cd4535581653ebcb512d40bcd05d53314cb1315466803244e91954c801694bb52dd, 0x2d7cb5c34e0d3c2d84b592d88b560044b554c88b5411611be05a8b632b2015c05fcd68334cd4535581652d44b502f34175466919505a52ed, 0x62e090810c1a0c634093468b3690cde3358cbd2860d14443ca161a48cec0a251df3625328003cd243104cf904f8fc13530d5505fce660570b502f34175459cd6e373d322300119a2b205074cd13334cc40324cb131535a0cd33514d56465532005a52ed0594faf44e92dd,
  0x1381af8c0f4cd516735b8dcf4c8850730013344ccc1754cc4ac84c54faf466803244e8d68334cd4535591954c801694bb41654cb12dd, 0x35b9167373d32e4c890c5141cc0005f132b3ded1a64cd932c35a0cd33514d56465519a4c812ed2b2015c05a416536213153ebc03244e92dd, 0x118222888a6227c8a82270cfc32f88aa347400b33e118a341803a3454ce3358471822acc56003c01242ed2fa01040424bb4d88364c03244e92dd,
  0x3104fc1430d0c500413184614faf, 0x48f0174061, 0x18c13323378cbd,
  0x77461d078865a4cec6f04ce8066315c2e73214d81002cd2e4bd518a33c412e0a08d9544b013704e0d151a40c70303c00f0048ce3369827340c100d3584c9d3000c8a2ff04fe4ce133930692fd2f0127a06312ed05701690594d884c54faf00c913a33b9337354d2dd, 0x11e100e8c6030183160a1d0304be90c50044c154cb416a3ebd13a0108041, 0x1240c0c2d475806749c447b01f11dc0c590bb4ce0c1a4cf40410108165362017f4698da6327519a4bb403244e816933b9337354d3154cf12dd,
  0x4750ca02e842fd0c3310403a00390723018e283f05030431445800451be305532d05a815c0594d883ebd19505fd1a63698c9d46692ed00c913a05a4cee4cdcd534c5533c4cf92dd, 0xc1505bc01239990303228bfc4cfd33e4698da6327417f465519a4cf0cee4cdc03244e92ed354c15c05a53153ebd2dd, 0x140403200952dd,
  0x14d1d186981a410ee09c0d420048dcf466400b003cc872f9815c0594d5d063016705a92dd, 0x45a002c00e, 0x4dc693303cd4243b917d373d3433998faf,
  0x11990044012, 0x13424d10e66212cbf44d141674c792fc336cd782f0927a3354d2b4d041772f3017306312ed05701690594d884c54faf347cd5f34a8d7b4d012dd, 0x125547f4df51400be54d04032009415c05a41654c54d5d4d012dd,
  0x46f932d05a8c8714012dd, 0xb5c2d7cd3c34e0b594d10b612d58d682d88b54334c0112d44d45214400e2f34d5621404582f151be4cb416a059cb63362084c212ccdb3354d2a35ed3483584ce33454d7834acd1f357c17f46693474bb534635753404c5416505a415c, 0x5347461a44c0f09c10ee45f4faf3508dcf,
  0x3cc3f32181754d280124880d563508d45373ccd30038d683000c8a2f093494d20d61338c84b057016536213153574cdb3354d2a35ec17f46692ed05a4d1535e0d2b4d1d346347cd5f4d012dd, 0x2e811cc475403532e0ca03161a5c17c49ec13e3f051a649d92874d2cd784668d2b4d1d3464bb415c05a4d884c54faf347cd5f4d012dd, 0x458002c00e373d307301818f05a8bfc3584ce3212cd5d,
  0x127b49d92874d34d15336cd78369927a3354d2b32753414c2c18c05701690594d884c54d1f357cd2a35ed34033b934c354d2dd, 0x851214001146f8c154cb416a4d20bfc3584ce3213084b4698da63454c9d05fccdb35e119a3354d2b4d1d34e33b934c34a8d1f35ecd5f35753404bb4d5305701690594d884c552dd, 0x1561a44692,
  0x1114063c16a1400d5d140513a09fd350063015c05a416535052dd, 0x17f466935000c827f05701690594d41, 0x18901120454658197424d1f6414d444014a1a60bfe31a428d009812d4d045014d40e4f4264d41003cc8739d0ca635b4d5d44e92dd,
  0x6811d047a11ec33b0c592dd, 0x2714c50c064c413541a3803409e80254ab8e98466817105fd353004000f321ce744cb416a059cca64b5050035b4d5d44e93524d44d414d3d31536212ed057016905952dd, 0x226c00b32f8d8a3474d7033e0ce93418d183454ce33d30d61364cd863078c5344e909f,
  0x49d92c749d4e74063cca614092ed3574d6d3ebd00d, 0xc4118c4d140111c70ba905a818c, 0x191305471a004800b3228c1a4d612d305cc68f1a3426c09c426d3454c70303cce309cd03033fc03335dd35732b002535e92ed05701690594d613ebd00d30d4d5d4d59355063017e,
  0x2713240c70303cce349d4d15063cd7813f8d2b4d6417e4bb415c05a4d1f357cd613ebd00d30d4d5d4d59355, 0x14d1a5c6904d6018f059c15c05a4165, 0x187423c078865a49c816f4bd471c311426605cc0121ae86c13000c8a4d6cce9346026c04e027109b4d1531c0ed9303cce309cd03033fcd8635dccac4d5c02535e8d704bb415c05a41653584faf4034c3535753564d5418c4d692dd,
  0x49e927b00792764b50c904a1cce33454d7834ad35c4d68165347cd5f3584c3535753564d552dd
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkBlock database 4893 hints30 = true := by
  decide +kernel

private def hints31 : List Nat := [
  0x71c47f4011495532d05a815c05a535d40c027131c0c0f09ccfaf30d4d5d4d59355, 0x3324b7b3514b7d334cc3f306800b1c68170064471c, 0x305d12c,
  0x78863019c0cde34a4cbd, 0x23c19687d44d852f5, 0x6ec0ce93620ced360002c165009413804cc68f05a401205b868d05f826c4d5935505712dd,
  0xcc92decd452df4cd330fcc1a4d8c16e4d7c012309cc8a4d78d681a3417e4bb415c05a4165403402500b50303298e7435b4ed909b4d15338cd6109c4c0f09b0c7009ccfaf30d4d5d4d59355, 0x71c05fc0114d7932d05a935d40c027131c0c0f09ccfaf30d4d5d4d59355, 0x61d08f01e21969361,
  0xb7a0038cc91c68d4505d4cd330fcc1a4d9816f1c700250048d684bd4c8a35752ed, 0x3324b7b3514b7d334cc3f3069362309c16e05fd3670998d681ae86c13000c8a4d9536433a4d1809b013809c426d3618d1531c0ed9303cca6338c27340c0e7400b52ed05701690594d6d3584faf4034c353574d7000953564d552dd, 0x68f06012d404f927535dd2764984cff4b1d36832b0d7a05701690594faf4034c3535753564d552dd,
  0x49d417c49d91a64a1cce33454d7805f8d2b46693694d7500d3ebd2ed0570169347cd5f3584c3535753564d552dd, 0x18cc1ef07c4d3a, 0x23c195c65a,
  0x454660196465e, 0x3028173002c65b1c6c11707c411b4db418f, 0x65808f423c,
  0x18c812203ec6564dbd0be4cb536e4db0e14326012404acd424bb402d3298e7435b4d2b35e0d1f357c167393c71c009c0263454ce3358416a, 0x9cd028003d0a74b4c1554634178052814204b4fce3b152ae40c53504dc071c0570169059536a009802734acd783454ce33584c353574d1f357d3564d5417e059c16a, 0x440815004880fb1ad865609e41564dbd36c32506ac3850c98049012b04a8d423298e7435b4d2b35e0d15338cd61347cd5f,
  0x130f09b043d325027209ccd2b35e0d15338cd61347cd5f, 0x7d409e536f3250e143298e7435b4d2b35e0d15338cd61347cd5f, 0x8f467218b0cd633ccd2932f4d2b35e0d15338cd61347cd5f,
  0x1f5136f4dd426c4dd137304c41554ab9372003c17139e018c4dc415c05a41654da8ca639d0d6d34acd783454ce33584c353574d1f357d3564d5417e059c16a, 0x18c012203ec118195827e4dbd36c4048e14326012404acd423298e7435b4d2b35e0d15338cd61347cd5f, 0x10ae00450a74b4c1554634178050812d3b152ae40c53504ddc71c393d1fd2f1537605a81670570169059536a00980273454ce33584c3535753564d5417e,
  0x323115105581e318cc632048866019641f11c70d3a, 0x7e509f823007912f5195471a4684ddd07a0012003c0264db0d2b35e0d1f357d2dd, 0x65508f024219641f11c6800b30b137a2f30173009936c34acd78347cd5f,
  0x10818cc62d19781f11c6815600406ac31ad37b2fb4c0e05c01914de402d009802704a812b34e936c3850d42049136a326017e34acd783454ce33584d1f357cca639d0c3535b41650570c8a4de016935753564d552ed, 0x655046016e19593724dbd36c3850d420490c9834acd783454ce33584d1f357cca639d0d6d, 0x23018a46560424122,
  0x15b31b8c6505e065c18ac104041c629, 0x195423108c137f34acd78347cd5f, 0x31681f1054063344081561ab016e4e006324df8d2b35e0d1f357cd3a,
  0x7bcc5c440815b0540d3a, 0x10918cc62d07c4c5a4e08c630558010003c6ac31ac1700645381063137c04a812b34e936c3850d42049136a326017e34acd783454ce33584d1f357cca639d0c3535b41650570c8a4de016935753564d552ed, 0x1f14db471c,
  0x23018a462c, 0x63004101094e1427e05090124e0cd3a4db0e14326012404acd4205701654da8ca639d0d6d34acd783454ce33584c35347cd5f05f8c8a4de016935753564d552ed, 0x110207bcd3a4db12f410f400f2fbce4f3b1415504c52ae,
  0x11718c0633, 0x79062b318c7e504fc14b05c0191323118b, 0x6490908e3618c0633052ccde18a843d335800f4e24d2932f4027,
  0x1e41f54c631f6013f052c1700644c8c462c00f10f41ef4e20d3a4db138a06313873298e7435b402734acd78347cd5f32293784bb4ec505541314ab9386059416905f815c4da827309c8d15338cd6130d4d5d4d59355, 0xf110843d, 0x11023378cbd,
  0x7bd38834e936c4e3538c, 0x341468518c462c00f10f52dd, 0x19d01164e2063018cccde34a4cbd,
  0x7bd38834e936c4e4138f05b818c38c8e4f4e3868d09b138b09c82733298e7435b402734acd783454ce33584c35347cd5f322937835753564d552ed3b1415504c52ae4e1816505a417e057136a, 0xc5c41150a4004935f05450881a5817835a138e429c68d09f81424d40e4f3b1415504c52ae, 0x310c0610cdc33b1bb0c5f2fb41f14e4066d19bc67005b823c38d868d18b062d09b026d33cce1434a4cbd3b1415504c52ae06313924e4538632292ed4de017e34acd78347cd5f009c0263454ce33584ca639d0d6d00b536a30d4d5d4d59355059416905712dd,
  0x10918cc62d, 0x14d18907d5044023c18b027904246234e20150316811707c4e364e50d3a4db13934e44ca639d0d6d34acd783454ce33584c35347cd5f322937835753564d552ed3b1415504c52ae4e1816505a417e057136a, 0x48865419d023d05cc62f1a34cd605341700508442440938d1a590314d40e4f3b1415504c52ae05e0cbd,
  0xc43018407a0cec6ec004843d317d2dd, 0x16e37a53904e35397063139634a4d5d0098d2b35e0d1f357cec505541314ab817e05e027309c8d15338cd61, 0x38d86231f641e84e5c43d07bd38834e936c4e6027209ccd5d3298e7435b402634acd783454ce33584d1f357cec505541314ab817e,
  0x2df4b7b2de8c3f3324d56, 0x68d09b026d34acd78347cd5f, 0x7c539434e936c385139b3aa8d68334cd454e693992fb4c1a4e541310554ec54ab9386322937805f92ed0570169059536a3298e7435b4d2b35e0d15338cd6130d4d5d347cd5f4d59355,
  0x18c4df537005a816705701690594c3535753564d5536a
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkBlock database 4957 hints31 = true := by
  decide +kernel

private def hints32 : List Nat := [
  0x32301e345441561fd46bb09f863004113854264d2b35e0d1f357c632, 0x16f31ad18b19541e308f0242, 0x156409c63305081201fd46824e7c18c4e7863207bcd3a3000c8a4e752ed009d39c04a812b4db0e1435081244da8c9834acd783454ce33584d1f357cca639d0c353574d6d4d59355059416905712dd,
  0x137705a8167, 0x10418c138507bcd3a3000c8a4e8427e0508bf84e8136c3850c98049012b35092ed0570169059536a3298e7435b4d2b35e0d15338cd6130d4d5d347cd5f4d593554e712dd, 0x4e3414b1cec6b9,
  0x9087f518c014b337938e3000c8a059d3a332f52dd, 0x1421ae4ea0, 0x138807bcd3a3000c8a059d3a54db13a409c82733454ce33584ec505541314ab92dd,
  0x784c401c6013a05c4cde1a3866f1a0416a059d2dd, 0x7f5052ccde4e34c004e9c23d08f062c18b426c09b4cf33850d2932f4d5d3298e7435b402634acd783454ce33584d1f357d2dd, 0x9e47d44e9536f,
  0x540c5a4e2136b07bcd3a3000c8a059d3a94db13a83574ca639d0d6d34acd783454ce33584d1f357cec505541314ab92dd, 0xde935a0175334d38d3068c00059d3a309c8d454e692dd, 0x138807bcd3a3000c8a059d3a94db13ab4e9827209cd3aa04c41553b152ae4e892ed0570169059536a3298e7435b4d2b35e0d15338cd6130d4d5d347cd5f4d593554e712dd,
  0x65f4e10c2b46350be041c62f4e1471c, 0x65808accd2, 0x9f86bb18b8156040d3ad18bd3854eb936f05a8167009802733a4d7034acd78347cd5f3460d864264e4f,
  0x23018bc62a, 0x1c6817c42f80101ae4c8c05486ba, 0x65a07bc23c18c062e09f93b14ec02364e1402634acd78347cd5f3850c0035752dd,
  0x65a34e8cd2, 0x65a08f01ef18b910209f86bb08d93b24e153b33000c8a4ebd2ed357402d3298e7435b4d2b35e0d15338cd61347cd5f4264e4f04ace14350812432612dd, 0x23618b938534acd78347cd5f,
  0x196022b08a93b54dbcce935c0d2b35e0d1f357cd183454ce33584d863298e7435b4e14, 0x630077c2364ed538534acd78347cd5f, 0x65a34e822a4edcac13af0d0e35a0ca3334cdaf3068c0032281674ed827e35150124e68ac24ed0e14326012404acd424bb4d5d33a4d7034acd78347cd5f3460d15338cd613618ca639d0d6d42652dd,
  0x697063c1561b0d3a3, 0xcd64ec0bef04e13b932f5099393c12d0535350, 0x1964116090862f18753ae4dbd3ba1cf016a059cce935c0d2b35e0d1f357cd183619099393c12d09f9350,
  0x683045824218c8630, 0x33593b02fbccbd, 0x19bc23d08f062f335816f110c69504e13bd05f06972ec014005553bc3378d2932f4d2b35e0d1f357d099393c12d09f9350,
  0x62e08f0242, 0x188c117046c65919693bf4ecd3be3000c8a4eec2734bb4d5d34acd78347cd5f426412d09f93504ee0ca639d0d6d3454ce335852dd, 0x69804e413a,
  0x71b4634012003c45d35a0cd319e41e1002cc404f04d453558cde1c7066f1a0416a059d2ed, 0x1c681e1002cc2605f01381a046834ef0cde30013c208f462c4efccf33850d2932f4d5d00b4ca639d0d6d009802734acd783454ce33584d1f357d2dd, 0x8d862c18753ae4dbcce935c0d183454ce33584d86,
  0xbd41a5c00b055471a188d3bc07c411b045c1ef196465a4efd3b33000c8a059c17c4f113c34f012ed357402d0098d2b35e0d1f357d099393c12d09f93504ee0ca639d0d6d3454ce335852dd, 0x59c45830012dd, 0x4ef82733298e7435b4d15338cd61,
  0x1c6817c078400e1a04c2608f413818b0e144f1c6834ef0cde4efccf332f402d0098d2b35e0d1f357d099393c12d09f93503298e7435b4d15338cd61, 0x11619e462f0908cd308ac2371874d68398936f3998ce935c0d183454ce33584d86, 0x45c6591968242,
  0x3068167334d36f35a061d1f593ca4f213c6351539a4f1427e4d413b8426417f4eb139c34acd783454ca6338ce7405701690594d6d347cd5f3584c3535753564d5536a, 0x173383ce8b002cbc3382ccac0094d7a0570d6d30d536a05f91a9063d18f2ea51a7003c703059c50205a52ed0594c95009cc9035753564d553cb, 0x5cd08946bc10b077417e,
  0x136e0a60c153ee062b05cc11508d465519586574f341e205f936d063d1a73850c98049136a30d416a46a400f1c0c1673254027324050205a4d5d4bb53cb059415c4f30d424d59355, 0x11b196065a, 0x13ce33493cf4db418f46a51a7003c70305a816714092ed05701690594c95009cc904f2ce1432601244da8c353574d424d59355,
  0x4d140663054c382f0016a4aa0ba9063127a13f919a35e8cac33fc01e35dd2ed05a4c95009cc904f2cd5d4d5935505f92dd, 0x40c418f46a51a7003c70305a81674f405024f4417e4bb415c05a41654da8c95009cc904f2cd5d4d59355, 0x3870f4b552d3059d27a05cc4fe46692ed05a403d2fd001e009cc9035e8cac33fcd774b513d20594d5d4f2d3564d552dd,
  0x2d2d5466101249e801100482824698c153194da605bcc9d3038cee4b68c9804a8d424bb4d5330d536a325403d2fd001e009cc9035e8cac33fcd774b513d20594d5d4f2d3564d5417f4f4d2dd, 0x3c85010d484d00392d549e870f4698da63274cee0a092da4d40e4f4f5109905fd3d3336ccd535e8cac33fc852007803d35dd2d44f48c95009cc904f2d36a2150d2a30d4d7b35753564d5416505a415c354d2dd, 0x1784168e3e063069f09e402533ecc69351c00b04a0d9731c0dcf3ebcd413620c8730d4e743298d4235b4d5d44e93d505f8d63,
  0xb9d18c4600c0f003d32e3181167049cd6e373c00b3ebcc8900e8032314d00d, 0x4ea0104042, 0x289450c6a44cb8fc131c0dcf4f5515c05f81633ebc178,
  0x50c72f1a8469e4cb916735b93d9058cfaf489417313f93d805e04e24bb515c30fc1834650032314d09f4f5417e, 0x4b872f303d32e459cd6e351ccfb4f68d63365cfaf060d3d72f3119448941781388032314d00d427d3d505f93d6058d15c, 0x1ab413e3f053d931c115c3ebc178,
  0x7f7050c13509202421a8469e1f7d17c459c12735b93dc3ebc18305cd1dc4f5cbcc4651225058c4fe4f60178138909f4f552ed457017e00c8c5340353d6
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkBlock database 5021 hints32 = true := by
  decide +kernel

private def hints33 : List Nat := [
  0x1e81fbc7f3043066c093465343d4cd63379042463073310e02e004cc12e303d32e45f116735b8d4733ec1254f74cbd4bb4d63365c12904a0faf060c173477089e22753d72f3119405e01634570cbe3474cf83418d93322403a48944e2427c17e4f54032314d3d640353db, 0x64d43b916745f4d6e078411e373c659196810c078010b19706554f293de322403a05cd22505e0183138919400c8c53427d3d5457017e058d3d63ebd00d, 0x4e24b180323620d1f30d4d5f35753df40353d505f93d6,
  0x1a90bd43e881e14e1071c09e417018dc6591f9423d08f02301954e8f009802733a4d703460d864f2936c34acd783454ce33584d1f357d15c, 0x36acccc1a68cb005ccd714f84178, 0x1471a752de0490c98,
  0x199823c0908cd2, 0x1ec1f8c7e0, 0x230195c63734e8cd21c6c010,
  0x40493e608ad3e51c70c8c05c0279051c1421a6869f060d3e205e13e333a4d7034acd18009c02635e0d153850ce3326002d3584d1f30d4d42357cd5d4d5812404a8d414f812ed4f5515c05f816336193d6, 0x18dc23d08c06574f913814048c8a09e414205b817105c069f4b30d15385012404ac12a338cc984034d6130d4d42357535600c919a06313e74f592ed4f5515c05f8163, 0x1a4414304d46941a3413731c0c0f49d4faf,
  0x4d4027f, 0x4fa417305e115c, 0x10bb004889b4be4cbe3628d1d33e0d063454ce340c002d35844e24fad3ea060c18c4650032364d35644e909f4bb53d5457017e058d3e8,
  0x13892c6, 0x5e130638f93ed3620c3505f8d5d347cd5f, 0xc1c6ec4e3d3620048e2e45712dd,
  0x1988cd634a4cbd, 0x1e01f607d44fc0c61020007a0b986ec317c00e2df0b7d30fd3ef1c680123324e2e3558d454570d5d1a7c26c1a592dd, 0x4471c462c1824fc413f1a7ccd305ccbed05e13d505f816335a026c,
  0x1e1302871c19e41701f793bf33cce3332f402634acd78347cd5f, 0x188c23d4f287d44fcd15c3298e7435b4d2b35e0d15338cd61347cd5f, 0x4471c462c182060d3f44fc81331a3c26c04e139b09c413731c0c0f09cd0303ebd15c05f81634fa002d3298e7435b402634acd783454ce335853ee4f54d1f357d3ec,
  0x5cc69f3a3c14204c53504ab8e4f33a4d703460d86, 0x4f9422b1c70e5a05c01423fc069a1a7cc8c04fc27209ccd15338cd61, 0x71a42ac00b3100bf8055c14b1a7c696,
  0x657046c23d, 0x462c1e306086674f9023c33486204fe4bf809e41424fe07d938513f700b402633a4d7034acd78347cd5f3460d863298e7435b40273454ce335846963b1515c, 0x46c64b39b86383378d29,
  0x13f939687d9099c26633a4d703460d86, 0x23c199d3fb3358cbd4ff138c323013f09c8c62099826733a4d7034acd78347cd5f3460d15338cd613618ca639d0d6d, 0x63533ccd29,
  0x13f918807d94ff8d2b35e0d15338cd61347cd5f, 0x462c1e306086674f9023c33493ff4ff4146409cc6204c4266099d3fa33a4d7034acd78347cd5f3460d863298e7435b40273454ce335846963b1515c, 0xc7b42ac01104c53c11c7118b1a3c18209b139b09b5400060d3f605e0ca639d0d6d0098d2b35e0d1f357c0273454ce335853ee4f553ec3b153f505f81634fa115c,
  0x2734fd069d09f814204c53504ab8ca639d0d6d009cd15338cd613b1515c, 0x10ab302871c060868d, 0x1e119907e333cccbd,
  0xe5a4fe47d95010c0a1c70191500026c050940309c82731a74ca639d0d6d0098d2b35e0d1f357c0273454ce33584ec54571402, 0x8f06644feccf332f443d4ff02670998ce935c0d183618ca639d0d6d09b0d2b35e0d15338cd61347cd5f, 0x199c1e308f0cd24ffc272501800f462c191318940009b0146409c1310998267501418350094013b140274fd4ce935c0d2b3460d783618d153298ce339d0d614fb93d5457017e058d3e835b4d1f357d3ec,
  0x12461cc23003c2714314c70303d2ed, 0x1a3c27904f94083ebc03546692ed, 0x18a1a40502,
  0x4920cb433b4c40010004518b308c2711a6cbed05e12564f5403230d4d5d466818c4bb417e457016e06092dd, 0x4c5018a09c4bfc301940b1a38182502816e1a3413f04f013e00c8c35357519a4bb468f058d15c1a7d3d5063017e, 0x8c607748c81f547d436a53f0003ce781408d5d,
  0x41c674197cd3a1f7063507742301f50e13, 0x64b07841dd077c7d42ff93f0004518b308c271503871b002cc40055d40b1a38182503416e139c1634958d8800c8c35357519a4bb515c1a7c18c05e069c503017e4f552dd, 0xda900488c81c6c8c5002cc232310027503c1781a7140c052c69f04c41551a3c27a3b15409339cd88336925630d53d5058d3e835753ec00d403433f519a06314074bb417e4570d6b,
  0x19c13bf34a4cbd4db12f54e5ce2e357418c, 0x67407941e83228623062823d08c0ea01f513f0357519a, 0xc460d0433a5044182462d41204cc68f05b826c4e6c13831c0c0f09c827340c0faf4f541634fa003500c8ca639d0d6d466818c501d2ed05f915c009cd15338cd6150413ec,
  0x13992fb41634fa1410504cc8a4570d5d4fb12ed, 0x4e201ef4e3d3b34db0c1138cd414322818a1a40d5d46692ed3298e7435b40274fb0ec5055414b09cce321a7c1311a3d15c4f5418c504c16e1a342723454ce3358541005f81634fa1407, 0x8f4e5a1f513f0462c182505416e1a3427209cd19a4bb4ca639d0d6d009cd15338cd6150413ec052c69f04c468f058d15c4fa13d5063140705f9413,
  0x23c1f547d4, 0x1104e2066319c016e08f139b09b47de3850d2932f5417, 0x7c46743228c5a041c18a05c0150422465b40d468d1a3d15c,
  0x1c6d40e0040bd4462c69b060816e50642361880635188423d08f02301f50bf83850d5d00d119a4570ca639d0d6d009cd15338cd6105e069c, 0xd3a19d0662048064a077c621317071b08f0230003c00b1f50c3631013f004e918b1a3818205b939b09b541a50601781a71416052c69f04c41551a3d3d500d119a06314074bb4ca639d0d6d009cd15338cd6150413ec3b1541305f81634fa115c, 0x8f466739b8cd64f9118b05b8170384cd2932f402709e426c,
  0x13f1f8939f0450178188466719913f908ac23708f4e5a507115c009cce93460d863298e7435b4d7009e426c09c8d15338cd61
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkBlock database 5085 hints33 = true := by
  decide +kernel

private def hints34 : List Nat := [
  0x13e44fec16e4e306ac318826c, 0x23c19913fb05e138f388ce325078cf332f40270518c62050826c46692ed4570272, 0x388d39f05e0621199c6644fe422b08dc23d396941f04c541d09c802733a4d183618ca639d0d6d3454ce33584d703b14c6209e414209b119a4bb515c,
  0x7c53943228c5a334818a05407d54db06904ab8ec5, 0x118b078c182199d3e408f0cd2, 0x13f91880621,
  0x4fe4e5a4e51421195d42208f0cd2508d41c35740273b141420518279466915c, 0x508d3fe50892ae04c54245080c6209b0279050941b3b15413009cd153298ce339d0d61504119a063140735b53ec4fa016305f915c4bb53d5, 0x2841a8c6a0,
  0x93465319accde3358cbd, 0x4406551fecddd4f294271ccc730463013304b82e0303d32e227889d4f5c12805dc03a4770cbe3474cf83418d9338a0042459cd6e351ccfb5098173464c129358cd9748944e2403509f00c8faf350535644e92dd, 0x1af817633e5428349116735b8d4733ed4262f3017348944e204a4d55365d00d3ebcd41358cd8949a506a40fc0324d5913a0631193427d4254f552dd,
  0x3b700110048c1543e04e205cd0c54fa5275063c4fe4bb509f00c935644e8faf, 0x2841a58694, 0x4dc69331c0c0f3f0542b05d817305dd225,
  0x10f8063c6c10620c1500490bb226ccbe3628d1d33e0d0604e01373454c703b64c0f338c27340c002d35844e250b142a3ebd2ed464d09f364c0324d5913a01092dd, 0x1a4428d09fd42d50a513a4d5926941a903f0631193427d4254f552dd, 0x11970044012,
  0xf830ca0339, 0x142f30552fc05bc18f137cbfc05cd2ed427d00d3505356, 0x10f830190420b9cc8544b13431af8c0f063d42f33e46c13180d24459cd6e351ccfb049403a50984e64bb5193427cd89358cd9735541293ebce284034d414d5804244e92dd,
  0xc4100390c63f04bfe431403a50bcc06305418850c417350c8e284034faf35052ed44e9356464d09f01092dd, 0x50bcc154bf016f063c4df2ff01734bb509f, 0x1331a494260534140303d42b49d4faf,
  0xbfc05dc18f50d44e650d1193427d2dd, 0x17c50d4e663ebcd15338cd61, 0x43062418b87d74ecd3ca04d4df31a8c14d04b86ba05f018f138416f50dd38c30542ea0c8918c0b9c00f3214c24226d34332f8d8a3474cf8341803a04e112c04dcd1531c0ed9303d42f338c27340c002d35854364bb5193427cd9300c935644e80422f014333ebd2dd,
  0x1a582893f050c550bc18f3054bfc06201734bb4042, 0x2811a404e13f0511650ac32505d8bcc05dd13a0630bc050c109f, 0x43e018f3018bfc50e803a1399439010943350e143000c935644e92ed50b818c464d03f41a9269427d4254f552dd,
  0x43e018f1b0418804e01373054c703b64c0f50bc27340c103b50ed4383ebd26941a903f063143050b80324d5913a464d4254f5509f4bb52dd, 0x1a4428d09fd43c50cd43050b818c00c919340fd06a49a535644e909f4bb53d550952dd, 0x13ed4d04d8830d4d5d347cd5f,
  0x1c713452f58ba9, 0x30281e105bc71819e53bf1f78e3337cccf332f543e0098d2b35e0d1f357d2dd, 0x8f46231f513ca51001331a3cca639d0d6d34acd783454ce3358543e347cd5f,
  0x3351160c1a310c00e002c2e74d80c46, 0x4d1433c0ce54422f1c012302871c062144109b134134ac1730098d7804e02714e6c1373454c70303cce309cd03000b500d358543e4bb53d55094d5d347cd5f50f4faf060c162, 0x69204cc266,
  0x13bf19693b34bd4df33068c8a1ced43f386c0662e3cc4351082e72fdcc462f012ed058803400792692f940353454ce33584c354d04183357426c50f41731a8142504dd3d504e12dd, 0x468400e020918c1c6ce2a4d1401100492dd, 0x12f538a9366002c00f05bc71a311471c1c61446063c1830588be505cd2dd,
  0x5bd3661c712f50048c1a3000c8a511c33951141731a814444bb4d5d060c16200d001e49a53d52f94035509413704e026c50f52dd, 0xc430b9c06650fcc462f012ed, 0xbab3710c451c613450cf14492ea42661b046a04bb4d5d50f4183058801e49a53d5509413704e12dd,
  0x62e459136f4eb8df3386c2662e3cc1a1ae8c00510944935741624d0418300d001e49a53d52f94035509413704e026c50f52dd, 0x13450cf0339512cbc7004871c062144a40ed44831c0ed9303c27340c100d0078c352f952694d040354bb53d55094d5d50f4faf060c162510d2dd, 0xc2b00440122ff813e4d0c00e31c0dcf04a0d4235752dd,
  0x6960a24fc1, 0x12e1aec6a309c013831c0c0f513944d063cbfc05cc4e649a4d8830d4d61338c84b3454cdb35e0cd534ad44c05881834f554253574d1f357cd2a35ed43d3ebd2dd, 0x4db12f537cc7180048e2e3558d45334d4415110ca639d0d6d0098d2b35e0d15338cd6130d4d88464cd5d347cd5f35a12dd,
  0x11462c71c, 0x6214504e6c13704e026c34acd78347cd5f51440263454ce3358401e3298e7430d4d883574d6d464d2dd, 0x199022b08dc23d3968e3336f0cc205c8d201af86c13a3cca639d0d6d34acd783454ce33584c353620d5d347cd5f,
  0x7de08ac23d, 0x19c024208c462351512f537ccca639d0d6d34acd783454ce33584c353620d5d347cd5f, 0x1141fd46631988cde34a4cbd,
  0x1e81fcc61d08f4e5a, 0x145606254571ae86b904cc26651547180048e2e05bc188514cd4d514813704e026c34acd78347cd5f51440263454ce3358401e3298e7430d4d883574d6d464d2dd, 0x231198461d08ac23708f4e5a36f0bb2330871834800123534e2e511002634acd783454ce33584d1f357c2663298e7430d4d883574d6d464d2dd,
  0x8c4661187422b08dc23d3968e3305d945905c82661af86c11a80ca639d0d6d34acd783454ce33584c3536211933574d1f357d2dd, 0x23c187465a4f292f537cd444, 0x2df8b7d,
  0xf30fcc86
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkBlock database 5149 hints34 = true := by
  decide +kernel

private def hints35 : List Nat := [
  0x3514cd33324e1b2df0b8f4d0c71a517017c5174b802e0545b1c6001238b816f0620d68516945800b413704e026c34acd78347cd5f51440263454ce3358401e3298e7430d4d883574d6d464d2dd, 0xd4d514d39b05e81825179451009813804dc01e3454c703b64c0f3298ce309cd03039d100d3584c353621193513d3d55094d5d35b543d3ebd2dd, 0x18a1af86c1,
  0x26651546ba300018a38b945d3298e7430d4d88464cd5d35b416e51812dd, 0x34e8c8a19d066106281e508d82313a4062335753f0, 0x199022b08dc23d5188afd2becafa32d0d1c003d41234b118b3588182518416e518026c04e01370078d1531c0ed9303cca6338c27340c0e744034d6130d4d88464d19a063017f063945f3ebd2ed4f554253574d6d50f52dd,
  0x69604f418f1a74bfc04b41731a444e60a3402649a4d413620c35357418305892dd, 0xc2b004800f, 0x1e14eb536d4ecc1721c6c6a81c6800b,
  0x197010808d87e14e14d2b35e0d1f357ce14, 0x65c04202361fa81761fd53ae3349467519818f40486ba09f86a000b4ca639d0d6d009802734acd783454ce33584d1f357ce143508c40, 0x192012004253b01f85385,
  0x1091fa87f5, 0x14d319546a312d384191d0be2e60ce52e58b95519400b2e4cb922e40e1b196022b08a9469078536d1c7018f05bcc6e30392de05cd46831001521a8ce1404acd424bb4e304264e4f09ccca639d0d6d009802734acd783454ce33584d1f357c267, 0x10919a1385187c22a08f024234acd78347cd5f,
  0x63c045c11608c47d609f86591f5546c, 0x22a18bc7d507b027e30ac61d07c4117187c1e14db471c310018f05bc1522f20c0e1a7417351b4e1409ccca639d0d6d00980273454ce33584267, 0x66c04401e11a0471a05d817708f47dd18b13bf33cccbd00b4d15338cd61,
  0x11019b066b, 0x71a4d0c1e151c01771f7462c33cccbd, 0x1c6934305f01e14dbc61f045c65909087d651c4c2604e06a04e6c02d3298e7435b402634acd78347cd5f09b4d15338cd61,
  0x4efc22a, 0x117187461f, 0x71a4d0c1e151d065951cd471310018f0548bc81a7417351c826d51b946b099d26934ac02635e0d153298ce309cce7400b4d615190d6d347cd5f50f4e304f550995094e4f060c162518d2dd,
  0x1a58140063c6a31a74bfc04b41731a444e60a3402649a4d413620c35357418305892dd, 0x116188c63a08f423051d065951cd3bd34acd78347cd5f, 0x46c63c18e86653358cf334a4cbd,
  0x187424208f47d5396947840ed35009994772fbce4f3298e7435b4d2b35e0d1f357cc9809c8d15338cd61, 0x500bb01a8139b, 0x4444210f4df3,
  0x1e131ec62f0044cd6110c13851ed3c11c7016f38cc67933cccbd, 0x31ece6c07853c11c701884f28236188c23d51d065951f017351e94733298e7435b4026009cd2b35e0d1f357cc9809c8d15338cd61, 0x123204c7b,
  0x4e30438, 0x2421fd4668337947f0500bb04e6ccbd, 0x11a193864509087f5337947f,
  0x3cc1efc7c5, 0x5bf07e02040825482046c117191ccd6110c13852041e151f871c06214801994cf332f4026009cd2b35e0d1f357c2723454ce3358503b04e4691099947d3298e7435b4c98, 0x187423c09087d5520d350099947d51e42723260e304264e4f3298e7435b4d2b35e0d15338cd61347cd5f,
  0x18dc23d08f0230, 0x1c6d3b3519c17605dce14, 0x51a864708a90be519c71a05f12de5218e304264e4f0098d42342c12b0041012,
  0x51a822a191d3b042f871a05f12de05cd48752140101ae501238c1099393c02d3298e7435b402634acd783454ce33584d1f357cd42342c12b, 0x1f1312c647004014d07850be2e48c651c70b902e3c16f386cc0e4b7817319646a051cd3b609f94883850c8c04acd0b35092ed38c1099393cca639d0d6d009802734acd783454ce33584d1f357d484, 0x10118e863e046c132199463f042411519a065c,
  0x42463e194c101056463a312c132046d384319536d062148a4ec017c078c22a090861f505c7d551e001005d94852fe06904d40e304264e4f3298e7435b4026009cd2b35e0d15338cd61347cd5f, 0x51dc27e04b548b2fbce304264e4f3298e7435b4d15338cd61, 0x71a4d0c1e105f0c404dbc13951d069c1a7465951f017351cd47200b4ca639d0d6d009802734acd78347cd5f09b4d15338cd61,
  0x4e1481319423c05c86651fa8e3333cccbd34acd78347cd5f09b4c6e, 0x187423c09087d5523813905d86911a41350099948d09b548c522548449a4d2b0098d783454ca6338ce74358547651d4e4f4264162060cd6d347cd5f50f4e3050953d5518d2dd, 0x6a204ac12a,
  0x7e008a90be1f54bf8, 0x1e151d065951cc27e5244c40054869d334d18b1c70d4505bcd68355946d1a68e4f38c001e0098d2b35e0d1f357d4903850c35362119335752dd, 0x681077c23d,
  0x19a010908d938534acd78347cd5f, 0x56461e312c0fb34e9494524c00b2d40bcd3308622348146c35a0cd336f0bc83000d45057cd561a6869f1a88ca639d0d6d09e4d2b35e0d15338cd61347cd5f38502673534bf809ccc35362119335752dd, 0xbcd19f4c8643bcb50004000b1a90f680564640187810108c0635042468103ecd3a045c11b5250cc21fdc622348146c3850d4d2fe06a336f069d0551495524827934acd78347cd5f3454ce33584ca639d0d6d5240e30518c27330d4d88357543d099d193523d4254f552dd,
  0x36acccc1aa0cb005d0d71525869d055149538c14905248273099c27934acd78347cd5f3454ce33584ca639d0c3536211933574d6d523d46350f54254f552dd, 0x56461e312c0fb34e861f4ed54930038b502f34cc23480d6836f0cd32f20c00351415f35594731a6869f1a8827e052d49735354923850e303298e7435b427934acd783454ce33584d1f357c27330d4d88357543d5240267464d48f518d4254f552dd, 0x1764f21493467c62c1f74ff033cccbd09cd4901a7ce4f09e4d2b35e0d15338cd6130d4d883574d1f357c267464d2dd,
  0x17c1c693434dbc1e151d06595264c2604e069f1a88e4f38c002d0098273524147309b42673298e7435b427934acd783454ce33584c3536211933574d1f357d2dd, 0x71a07c467005f066b460416f05d14930038cde2ec8c26467d18b04e0ff01a7c6a232f52dd, 0x1e13168c2604e07f71a8c14b055149b18b07dd33ccd2932f402d007802609cd47309b42673298e7435b427934acd783454ce33584c3536211933574d1f357d2dd,
  0x57cc0019bd49308f52dd
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkBlock database 5213 hints35 = true := by
  decide +kernel

private def hints36 : List Nat := [
  0x71a07801e1198d470, 0x101c6cc823860d3a5278d563514cd335a0d0e328c17605f149d08c0d5d36c4daf, 0x118187861d,
  0x334cd4535a0d563438670328c176527cdaf36c549d08c0d5d, 0x3ab178079a, 0x17281fe08354a2,
  0x5f707e02040824279099c273, 0xc2652841381a7c6a200b402609cd47309b42673298e7435b427934acd783454ce33584c3536211933574d1f357d2dd, 0x528c117043c6221fdc14b055023034acd78347cd5f,
  0x1a0c10e07854a31c68236002c66d304415f064cc263194bc804e14a51a894a608f423038c002d009827352414a451cc26d099cca639d0d6d09e4d2b35e0d15338cd6130d4d88464cd5d347cd5f52712dd, 0x1541a886a3, 0x7b068b462c71c05d4185,
  0x1e13168bd405646a452a410918d42300078ca639d0d6d009827934acd783454ce33584d1f357c26709ccc35362119335752dd, 0x462c0100614c4b1a9015918780fb34e87de52a862118894222fe014b05514541a7069f05e94983850e300078ca639d0d6d09e4d2b35e0d15338cd61347cd5f09ccc353620d5d50f549052a0267464d48f518d4254f552dd, 0x14a0187d4a7527149a4bb4e3009e4d2b35e0d1f357d49009b4d15338cd6130d4d88357543d04e14ab52a0267464d48f518d4254f552dd,
  0x1e152806211888cbd3cf4c5a052c1541a7c17a52b0c2651cc13809b54ab52a149009cc26709e4e30518cca639d0d6d34acd783454ce33584c353621193523d4254f54d5d347cd5f50f52dd, 0x462c16f3990bb2300015f51e4e133850e300078ca639d0c353620d5d35b519342652dd, 0x17c1a84bcd35a0b50334c1df19e46833000d45045815f355863a1a6869f08d814b188d48508f4230524147334acd78347cd5f3454ce33584ca639d0c3536211933574d6d42652dd,
  0x2d40bcd0038176312cc8a07bcc00057c69a1a7d2dd, 0x1fdc14b05514b019e468308d9474187461f52bd473050147909c8e303298e7435b4d2b35e0d15338cd6130d4d88464cd5d347cd5f426549052a12dd, 0x1aa018805bd18b078c66a2fe010909f862c187d46c51cc22a08f001e464cd2b35e0d1f357d2dd,
  0x77cc261a0cc000564116057c62352bc63a1a6827e052d48508f423034acd78347cd5f52a14b252410993454ce33584ca639d0c3536211933574d6d38c12dd, 0x138508ac23734acd783454ce33584c353620d5d347cd5f, 0x52c015919e468308d94a051d062309f814b18814b4187d4b352c948c52c54ae52a14904bb4e303298e7435b4d15338cd6130d4d88464d48f4f54d5d50f54ad4265425518d2dd,
  0x57cc004fc0e6435752dd, 0x6a8062016f2ec919f462d2dd, 0x14795230e3030d4d883575099,
  0x52d94b7, 0x2fe8174003c6bc323015f05507e504c87f719e4236090823152814741874c62187c124, 0x6a8057c1761ae86b9,
  0x5d86aa1ab015f30001ef312c15952ed2dd, 0x15f31b8c0e52f0132187812219a8010078cc8c318861f, 0x17632506a8,
  0xc4b002c1592d4061e2f341ef0488cc219a0d204f90d68334cc00351415f35594be36f06b11aec15452f422a0908c620999193353461f049109938c12dd, 0x14bc0040132323061e055010019046831fa8635046c23718814bf09c94ba187d4b952e1485318826604914b54264e30518c01e3298e7435b4d2b35e0d15338cd6130d4d88464d48f50953d53574d1f357d43d52b52dd, 0x32f46201f794225214c62052d4541a7c14652a14900078ca639d0d6d34acd783454ce33584c3536211933574d1f357d2dd,
  0x2ec8182467d18b335866732f52dd, 0xc4b07bc15911746c305d0176003c0101adcc8c1878154051c122188466b199011b08ac237188862053094225214c620998124530417a5300e30518c01e3298e7435b4d2b35e0d15338cd6130d4d88464d48f50953d53574d1f357d43d52b52dd, 0x110cff0,
  0x4fcc5a1a901f105d4c8619c0c7938cc18805bcbb2467d18b52d87e3393c1545310d2932f4c35362119335752dd, 0x147e07853c11c7017219e00fa19b47e005d81164f2823618946234dbc23d08c14741964e4f3298e7435b4026350826d09b0d2b35e0d15338cd61347cd5f, 0x17619b4806057c1161a086811a0c1230440118,
  0x13431c681e105f067952754a13098140189d4c70460236189462308f423000b402634acd783454ce33584c3536211933574d1f357d2dd, 0x187d4a0, 0x532069f052c62008f54c953194c504e147352a12ed38c001e3298e7435b4d4209b426c34acd783454ce33584c3536211933574d1f357d2dd,
  0x122201464704e01e119a8c5c399147e07b1451462c71c05bd480199548e38cc17604e46904d40691393ce300078026350826d09b0d2b35e0d1f357ccbd33ccc35362119335752dd, 0x5e807f8caf16f01f808243bc34acd783454ce33584c353620d5d347cd5f, 0x20d1ee87bf533011b1fe0114198c1750458c8638cc66a19ac18805bccde2ec919f462d4b6532ccf334a4cbd38c001e350826d09b0d2b35e0d15338cd61347cd5f09994ca3298e7430d4d883574d6d464d2dd,
  0xbc6003815f07bcc7b1ae86b910f545e04e0132199466b1964242532461f51d061d08ac23708f4e5a53342665328e303298e7435b4d4209b426c34acd783454ce33584c3536211933574d1f357d2dd, 0x1e1302871c199418205d139b409c026350826c34acd78347cd5f, 0xbb2060919f462d4b6533d4c233cccbd38c0c35362119335752dd,
  0x620052d4541a7d473, 0x1761adc6c30550138188424219914c951d061d08ac23708f4e5a09994d1534017a533826c09b4d42530d4ad34acd780078d153298ce339d0d6130d4d88464d48f38c13d55094d5d35b4d1f357d43d518d2dd, 0x34e9494322816e057c6221aa14b23850c35362119335752dd,
  0x7de08a823c, 0xc2605401df1a78c0005b815f1f9423035752dd, 0x57c6801f940fa04000fb,
  0x7e508c416e187469e054061e53587de53547f505554d3505d490052c69f535119a3850c35362119335752dd, 0x1e13168c26, 0x1974bc603ecd3a,
  0xc386241bc06ee041c1ec19d14d90ced310003c010462c7dc060816e1a78150536023618d4230409c7d400d403400794541a70bf818854d43851490052c1541a7d4d709cc26709e519a3454ce33584ca639d0c3536211933574d6d063017f06394d2518d43d50953d54bb52dd, 0x16e52507dc, 0x17131fcc8a34e94db1888150528c23618d54d8043c23018854d4466818e05fce1430d4d88464c18c35752dd,
  0x17131fcc8a34e8622
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkBlock database 5277 hints36 = true := by
  decide +kernel

private def hints37 : List Nat := [
  0x39e01ec1a0067f03e80fb316861e, 0x63508d8231187415053794dd1f794dc53686213850d15338cd6109cd4a45241454055014b1a7d463535026709e4ca639d0c353620d5d35b543d464d42546692ed063018e05fd4d24f552dd, 0x4e0df3536119f18b47de4fc0cf332f4c35362119335752dd,
  0x2f18d3a1a2c67404807e119281df1bb00811bc06ee0ced360002c1e13100c3604e013a536023000d403400794541a70621538016e1a7826d3454ce335854df09cd4d43298e7430d4d883574d6d50f5490052c1541a7c267464d4254f5427946692ed063018e05fd4d2518d2dd, 0x19fc116045c61d5384621538016e1a7826d537d4d4052c1541a7d49009cc26709e5463466817f4bb418e3298e7435b4d15338cd6130d4d88464c18c53494254f54d5d50f52dd, 0x637052d4d4515069f,
  0x5b86a84f91422, 0x73407a0cc219a0d2006082721a093fe5390cde461d19f462ce7803d0dbc52d8d4d199c6641fcd0275214c6204c4266538ccf334a4cbd46692ed3454ce3358401e3298e7430d4d883574d6d464d2dd, 0x188014b53514541a7d490464d2dd,
  0x46c6211880154539061f1add4853188131099812453994e546692ed3454ce3358401e3298e7430d4d883574d6d464d2dd, 0x300017137cce1335752dd, 0x12018d0680055c1ef1ae9187467c18a04501e31ae47e1199d42208a919a00791931a892dd,
  0xc9405c418a, 0x38d862118814e953a1490, 0x11b188462018893fb539013104914eb30014ea5214c62051c14605094e746692ed3454ce3358401e3298e7430d4d883574d6d464d2dd,
  0x1a08cde06080f4467d18b39e06624fc016e34a4cbd1a794e6535001e3298e7430d4d883574d6d464d2dd, 0x175198cc8605b8664199811408f0242, 0xe1ce072a,
  0x3b916f05c007e0204, 0xea85e917302080f2c3c81ee94f0, 0x3308dbc3218e33,
  0x23d53c47f353c81e853bc11619a0d2006141821a094ee03d00f219a813a055ccde1ae1187467d18b39e14b633ccd2932f401e35082663298e7435b46b7353502704c54ed09b4d15338cd6130d4d88464cd5d09b14ec538946350953d550f519a05fd2ed063018e53492dd, 0x908621187547408f4e5a53cc1541adc13109994ed09b026d35094ec5388d153298ce339d0d6130d4d88464d19a063017f06394d2518cd6d357543d50952ed4f552dd, 0x4fa8d41,
  0xa1128b1a9122505e04e233ecd2404a500d358cd894f5509f00c8c1e44e817e3f0401046154f433e4d553ebd2dd, 0x1253063c68f1a5d4f6351c01004f8d973f04dcf3ebd4f505f915c060c16244e8c1e46154f4, 0x28448946a31388cfb34901294034d63362468f33e4d4704f8d55365cfaf53d4032,
  0xa112251a8c4e234901294034d89, 0x1e11994cf31f78cbd, 0x7847d44db54fa3028172063cc113114c1a138942c53e4faf,
  0x3fd00382723028c6005c942f3044c4530684e250b0d6333ec12f53eccf9351c0103554d97373cfaf4bb518500c94f849a54f730794f444e909f05881834f552dd, 0x1a4428d09fcd41, 0x381927f2f00010373d185,
  0x2ef46414fc01b94303e0c33953f94fd49a54f74bb53d5060c162427c03230794f444e92dd, 0x126906354fd53d418305892dd, 0x31c14ff5400c1e53d113a427d3d5,
  0x36f4cae3490cf5362468f, 0x48951671388d244034d89, 0x494d2424901503540817e4570183058918500c8d6e354550104f8cf93554faf5400c1e53d113a427d3d5,
  0x139127804d8272413cc41003c0103f0413e, 0x1a3904f05c942f3044c453069505138942c1a3d2ed04f950333e4d5535b8faf44e909f, 0x3450da41aec6a304d41345418cec540d09f44e8d6e3530cf93554faf,
  0xc2f003c05f0188c5749fcc740ba4bc050c150749a55044bb4183058918500c8faf5400c1e53d113a427d3d554052dd, 0x1cbc12e3cec69e31642e20b9d1ad465805800e900d46412254facbed05f816204dcc0f54041734770bcc311400f461542f431550854013d54bb418300c8c1e53d113a427d2dd, 0x307032101bc0551b911a2410803a0b806be13986a054251dc2f30173311413804dc00f50bcc0f4315508540550000c9185307913a427d2ed4f554f4060d2dd,
  0x48e04e3002c01000dcc874fb4c354035275063c5024bb53d553d01830588d5d347cd5f542915c05f8faf, 0x1275403418f4fb44fe35e8cac33fcd77542d2ed4f554f40588d5d347cd5f542915c05f8faf, 0x63c5021a5c01e4034c9030d4d88543013e373cfc13ebd2ed53d01830588d5d542915c,
  0xf31cd2b0009d3e33240c3535053d553d0d5d542817e, 0xea805cd0ab1a7108805081313b152754d412ae, 0x12c64f8d2c730d550e35053d553d0d5d347cd5f542817e,
  0x5e069d04f8131543cec54ab915c, 0x18a40fd041c65918c810b04407de37753b3, 0x3004664c2b544800f,
  0x31102f50cd4f3b37e0bf81c0d2dd, 0x1a90144051d51354511901408c732fb4bcc05cc177007802738513e33260c9030d5510049012b3505511393d50d05f915c4bb53d553d01830588d5d54292dd, 0x18f13f8697,
  0x443fd468000e3028c15062151613912c6009802549a52ed4f554f40588d5d347cd5f54292dd, 0x124006a01b833546b4df70cf15162ea402537e450014044ff0078c903621517403543e4bb53d553d01830588d5d54292dd, 0x513402631a52694d04d8830d500d35752dd,
  0x1b7031b0044c433044c45381817349ed26c2f004e650c002600952694bb53d553d0183542951804f8faf373cfc154552dd, 0x46b433c0ca12752ea4df905f002514004ff2f9401e3240d885469519546013e373cfc13ebd2ed4f554f4060c162357550a54552dd, 0x63c5004451500060c16249a52dd,
  0x4b7cc73324151c06212ae4b784e44b18026009526953d01623574d1f357d4765428e304f55099060d2dd
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkBlock database 5341 hints37 = true := by
  decide +kernel

private def hints38 : List Nat := [
  0x118f544c00f, 0x3351b5d10e0bd4bf8547817605cce144f8cc98049012b3574e4f063d2dd, 0x124006a01b833546b4df70cf12ae547cba90094df9140050113fcc7300780273240d8854752ed53d016235754765428e304f55099546d515060d2dd,
  0x4d14ba93054c6e05bc2fd0198c0e2fdcc3831ccc9835054f43575476546cbc050c002554812ed05cc4e6009926954295154f552dd, 0x49d41931a74500547028d540126904b4692060c16238c12dd, 0x13453054ba905bcc6e30382fd01982e92fdcc3831cd4f43574bc050c002554812ed05cc4e6009926954295154f552dd,
  0x188548951c548d52105cc4e600992694f54d5d5429515546d2dd, 0x10125194c9830b535001e02f512304910cd4066464007d01f833c46b432837e4ba9009450013fcbe531cc01e009cc9036215245480e30393d476546d5154bb53d553d01830588d5d54292dd, 0x9b15161a3c17e45701623574d42,
  0x49e143004e013449ec6a34a14da4063cd141a586911398270009802549a53d553d01830588cec3508d4c549813e3ebcfc1549550a4bb52dd, 0x1a5818f09c0500140401e3240d88549d52604f8fc13ebd2ed53d01830588d5d350952554292dd, 0x544417e060c162,
  0x3331254698315c2eb04e02e91a8c69d04b41732f00691139943009c0026009551d49a52ed53d0183058952954a0d42549550a4f552dd, 0x118f0044335316910e04f42f51a5869137e4ba9063c270140050113fcc7309c401e009cc90362152a54a552835095254bb53d553d01830588d5d54292dd, 0x5f8bf44b1817331140113620d782f24c9034ac2714b1cc0f49d90c531c13d553d0183347cd5f542952b,
  0x1514003d1901408c732fb4bcc00780274f8cc983240c355440d414bb53d553d0d5d5428c8c393d52c060c16254ad15c05f92dd, 0x623045813c18e94d803f410d1f647d4384c14d05c069640c4e4f3b152ae04b41424d4115c, 0x10ab3028c15064417854b814204b53503b1552d05f915c4f54183058950a54ad52c,
  0x3351b5d10e0bd4df900785042fd017331152853188011003cc73009cc904bb54f4357550a3230e4f54b0183058952b54bd2dd, 0x1401a8c69d04b41731a446962f0428d009819314012695470d415400d8854c152f4f554f4060c162357550a54b12dd, 0x66304400fd44087d91f513b34bd0c3b4e3001039a01731a7818f,
  0x10ab4220ea104f1532110c14d05c069640c418f393cec504b41424d401554ab915c, 0x33fccac35dcd7a14084fe54cc17e45712ed4f554f4060c162357552b54b0d4254c550a, 0xe1e38cc17c05bc1881a5869805001381a8c69d04b41731a444e609c002649a551d060c16254acd4254c54765428e3054d152c4f552dd,
  0x1a8c14004b46961a44c5a063c2700044500140444331cc01e09c40273240d8854d55343509531393d52c54acd5d5428162060d3d553d12dd, 0x32307913a, 0x49ed2b2009cd8838a0bc930d400b004126100952c73575537470119a058c17e45712ed53d0dcf04f8c703ebd2dd,
  0x123114c7c, 0xbb430b41720d1407c305448f46b40120ca0c6a455800b00415390cf01764bb5536, 0x15f1ab527554e8df90624025140050104f91a635f801e31cc027324109f362119354d93d553d12dd,
  0x94e73455800b, 0x336c84d0038cd52138c754b1cd7e34a8d7b427d2dd, 0xcac35e8bba455800b54f417a54ec01e009d00d35b4c9030d509f3620d7e464d5383f04dcf31c13d553d15363ebd2dd,
  0x13e470127609b12c754dd19a058c17e45712ed53d0faf, 0x1fdc1dd07851ac1d194c9003d15638cd53905d919a, 0x30b434501f125e30851a310d400b003c7481d18732,
  0xb90c37124007f01cc33546b4bc70cf000b38b8c7c51f801255043285500db704d0cbc1aecd22343015f04bcd841a586a437e418909c002514005014bb4d6e4698c3535f801e31cc0273f0413e3ebccdd3548c0f09c4c9036214f4350909f464d53f54d93d554f92dd, 0x47865019b01e834e880b376c34530b407c463c71a0cd41894698fc1009525e04ec6b709b013e3ebc00b2f0ccac35e8d6d30d510e0cb527b303c27135f801e0049187003d2c7466817a55092ed31cc027324109f362119354fd53e54d93d553d12dd, 0x608748141d151550c012461c00f4b1d19a4bb4d7e31cc02704f8c0f09c4c9036214f4427d19354fd5364f5553e3ebc17a55092dd,
  0x4d86961a50185062068e, 0x2ca192880434302eb4978d8430b46a10d141883054faf3f04cdd3548d4205d9544062449001f118f0cd510e0cb554235f92ed00791a6003cc7349ec027303c2713240d8853d109f464d53f54d93d554f92dd, 0x3c817305ca,
  0x79e0808caf, 0x1c018406140f403d3551d5483430d841a8418819f00f903e0104189c62408b824051c06ef078401255181dd077c2305324136054813e3ebccdd354953c39cc0250cf11a00624e33057d54509b017a3f04d4230d4176551007f463c335469800f31cd10e0cb554249ed2c7009cc0f09c509f35f92ed0078c9036214f4464d53f54f95364f552dd, 0x6210784e355324db732f0d2234306ef36100121a90746552407f463ce330cd415f0624d6e30d413e3ebccdd354800f54f0e730094c7305d91a60cf110e0cb527b4b1c02735f92ed007954509b154405e95423f04c0f09c4c9036214f4350909f464d53f54d93d554f92dd,
  0x19f0118041062718901e1376d4c91bbce3301fcd754d1401204ecd0a30546b6340018236445075529545443833c0cb4e7354f127b09b00254b1d2ed30d4d7e350801e31cc0273f0413e303c2713240d88427d1934f54faf05e954205d9544469953f54f94f454d92dd, 0x1351a59545, 0x410627189023a,
  0x70061018503d00f4d54703e42aa188864a3430d841a84d740620ca019f0cb5553554808b8d7c0b9066b1bbcc37078401255181dd077d4c904d815204f8faf3374d52455833c46811ac552c49001fd18f0cd400f31cd10e0cb527b009d2ed0078e33057d54c062417a5508fc1303c2713240d4230d4d8835f817655111a653d109f464d53f54f95364f552dd, 0x6210784e355324db732f0d2234306ef36100121a907465538d6e04f8faf3374d52455833c46b154b01fd18f0cd400f31cd10e0cb527b009d2ed0078e33057d54c062417a5508fc1303c2713240d4230d4d8835f817655111a653d109f464d53f54f95364f552dd, 0x7ca0f2c3c818503d00f4d54755206770aa822e193c66404781e6078411b18886215534e3536dccbc3488d0c1bbcc3704bcd8400486a41d18135553ce33057d54c01fd18f0cd418935b8c353f0413e3ebccdd3548d4205d91a6455833c55111ac003cc7305e954b443832d550927b009cc0f09c509f35f92ed0078c9036214f4464d53f54f95364f552dd,
  0x1351a61545, 0x22e19f066b07841df, 0x22e19dc664554954d38ccd7534295511bbc07f04ed34500487413054d000608d912f0955044391ac468033c0cb400f49ed1564bb4c3535f8d420078c73009cfc104f8c0f09c4c90362109f464d3d53ebc17a550817655111a654fd53e53d1536552d2dd,
  0x2703a1c7462f081850620c15004953d31f1553552c176551017a5508fc1303cc730078271009cc90427cd8835f91a6464d53f54f92ed4f554f454d92dd, 0x119405b119354dd192427d2dd, 0xc8c051000f1a9101231cc178051c142009d3e3326069f5240c9030d412404a8d415550d5d555553653d13d5,
  0x1a7c14204c4e4f4d412ae, 0x4c50ab1a3cec5, 0x9cc95324027a5560e8b3028c1506441785550d5d55581630094d7733fccac35e919a45712ed55555364f554f4,
  0x1821a3471c0540298316955831013f8055c13f1a7c1311a3d5571a58ec5, 0x121c6c71a31cc00b009cbc33240c3509f027a55686965564cac00952c735e919a3b1416345712ed5550d5d35b555554d94f44f55556, 0xe3705d40123a2c00b461cbc3003ccac00952c735e919a4bb555435b51a630d4d5d0078c73009cc905554d88464d55b54d93d553d12dd,
  0x39cce8b
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkBlock database 5405 hints38 = true := by
  decide +kernel

private def hints39 : List Nat := [
  0x213800f21351ac, 0x54f400b, 0xc6305c81892f081883054012312c176,
  0x12d31886a2003c14004fc13d3a0cc0e, 0xbc205c8188, 0x3184335373431d2f1ce31004801130555624bb5554357555f5578cdb3354d2a35ec025557417655711a631cc01e009cc903621555464d55b54d93d553d12dd,
  0x318812d003c6a2323014004fc13d3039563558155f5578cdb335402555741765570c7300780273240d88469919338c155b5550d2a35ed55554d94f44f552dd, 0x5240124, 0x392c6ac,
  0x4900cd430244394a80bd412d46992dd, 0x15f4d41566, 0xc1551955620c0556155811ad54e553a0cf017655a1567559432837e40251400be531cc01e009cc9005f0d88469919338c017a05f95644bb5554357555554d94f44f552dd,
  0x15583098ea104fc68d1a581820644fce3b1515c, 0xc7b3cf8178003c182500cbc9324068d09c413704e956a1a7c1311a3c26c00952c73b15557466816305f915c4bb55543509569555553653d13d5, 0x1851d20e37004955f05511872f0c6b7140400f32b026c00952c735e919a35b4e3030d4d88357402709c401e464d2dd,
  0x338463d34538c8c651ad8c154bb4176, 0x2ca1928804077d4c938d41361c68e0d, 0xb2864a20101df38d54c9,
  0x61e536022e2028dc837c8d0d04d8d9d55bc6ef004956e057d54c140401e464cbb23410da001fd2dd, 0x2ca192880407741df, 0x199822e041061e1fa461f55c413d55c012f110c69f0c0830112404230cd4345443833c0cb556737e4bb2141c18855b51a039cc50154f000f09b00254b1cd4238c0c353574271007817655b0c73009cc90362119355a555555513d54bb51a655ad4f454d92dd,
  0xce118f4d14e321d040113194c154bb4176, 0x30255b910e124118f0cb4df6140413909c01471d18d4238c155f5578cdb3354d2a35ece335588c3505d956737e4bc2062157309c51a655b156955c801e35755544bb51a0003cc73009cc905554d88464d56b54d93d553d12dd, 0xdc8097022e,
  0x619327c1c543706140f403d3, 0x551d09955d811b0aa411d18887fb3348db71998cbc0798cc018a0cd8051d5481879575369d57152a006e0c082e512406ef30dc335015007f01ccbc74d140123508e3009c555f009ce3330d4d8805d91a60cf0d22559c01e464cd5d35b92dd, 0x15710c0910e124118f0cb4df614042705324c5a3a84151051013d55d157735a44433508e305578cdb3354d2a35ece335588c3505d956737e4bc2062157309c51a655b156955c801e35755544bb51a0003cc73009cc905554d88464d56b54d93d553d12dd,
  0x33537dd18f0c05578003c01e0cf0df92f0818855cc27155c8d5d469956c31cc0273240d88464d56b55a5555555153653d13d54bb52dd, 0xcd46d7443832d304557937e4bc25589572357401e05d818855cc271469956c31cc0273240d88464d56b55a5555555153653d13d54bb52dd, 0x189141d57a062157355b12ed5550d5d469827155a4c73009cc905554d88464d56b54d93d553d12dd,
  0xc051a3110c00b5504746050000f3168732, 0x7312411ad0cd433c2f1ce2e004957c0c0815f1aec691559c32837e427000945004264be505f017a55ecc730078271009cc9036211a6464d56b3509569357555555515364bb53d553d12dd, 0x54fd538,
  0x118f0c142fd443832d003d27b31cc6b81adc02749845003240c350628d88469919355f813e49d8faf4b1cd5d35dccff32b0d7a466818e4bb417f555418c55f53d553d12dd, 0x37f11902efd3102fb53141a3c16e350427a362070831cc02535dccff32b0d7a55fc163003c010469d2c7466818e4bb417f555418c55f54f44f552dd, 0x52d40e1a7c88104f813134f8c9430ec68f221c1700644d4109e8d8846a0c9034980272220d9e5600010003d1a74b1cd2734d0d0136d8ca635dccff32b0d7a466818e4bb417f35b5555063157d53d13d555fc163,
  0x3138e8b, 0xd88496cdf85608e4d003d2c7009450206295813574d7733fccac35e919a063817f555418c55f53d553d12ed, 0x675041c17818d469c04f862038d86741884d3a33487dc08c07d4384c68f,
  0x103505b8170561014b1a7c1313b1468f350427a, 0x273254c905615583322818a56052c7466818e4bb417f3575555063157d53d13d555fc163, 0x10b198c7d54ecce1606081911a3870809c40271f50d42,
  0x42c6631f553b3, 0x7084e6cd42, 0x5620182385819146a15870041589003c7d44fc11a73509555,
  0x2711a38710060850256282301f513f005b9589003d1a74b1cd5d35dccff32b0d7a052c69f04c468f058cd4209b158655554f44f5519a06392ed063017f55f557f, 0x68d04f0182316868e09c4bc9004800f4b1cec555fc68f09b016335095861408d7733fccac35e919a05fcc8a062958b0638d5d555418c55f54f44f552ed, 0x1821a38bff09c40273574d42,
  0xd3a19d0662048064a1884230077c1dd1f50c5c309d3f004dc13a05b868e40d468f09b0d42, 0x139b2ffc1825638bc9563558c3228502062958b052c69f04c41551a3cec509b0d4256181634b1cd5d35dccff32b0d7a466818e4bb417f555418c55f53d553d157f, 0x1bb829801e4c5a463d10e04fc3010cb433b318c15437e017531ace8b009557f140155f2f0cc3535b4d7733fccac35e800f4b1d19a05fc01231ccc8a06392ed05b8507009cc90362119306291a6563cd5d555418c53d13d555f52dd,
  0x12483020cb4df838ccdf30094c35300016e0cdd18f38c8c5a055001232286b609b0182141c5000628d5d35dccff32b0d7a09c559055fc00f31cc0273240d88464d2c7466818e4bb417f55553d5469958f53d018c55f52dd, 0x4910c0832d0bf526c188ce3607a12f5188462207754c956455653000bc330d4d6d052c13b463ce3231681540048c8a1ad8182141c5003574d7733fccac35e827155fc00f31cc0273240d88464d2c71ae018a469958f09b159055554f44f5519a06392ed063017f55f52dd, 0x20d10e1bb8c2d0cb4ddb0c84df8198ce3334a4cbd009555f2f0cc3535b416e0cdd18f38c8c5a055001232286b609b0182141c5000628d5d35dccff32b0d7a09c559055fc00f31cc0273240d88464d2c7466818e4bb417f55553d5469958f53d018c55f52dd,
  0x38d862018841dd532412f56486b84b1d5652f0cc3535b414b04ecc5a055157f0048c7332286b609b0182141c027140018a4698d5d35dccff32b0d7a466818e4bb417f09c55905554c903621193563d3d553d018c55f52dd, 0x23519d4e3438d4ddb37e12d52f01565557cbc330d4d6d05b814b04fd18f38c800f4b1c13e4bd415504c5594564cc0004ecc5a055157f0048c7332286b609b0182141c027140018a4698d5d35dccff32b0d7a466818e4bb417f09c55905554c903621193563d3d553d018c55f52dd, 0xfe19d46261890ddb1bb8079443832d56552f504c415556515930095565300155f2f0cc3535b416e04fc13b0cdd18f38c8c5a055001232286b609b0182141c5000628d5d35dccff32b0d7a09c559055fc00f31cc0273240d88464d2c7466818e4bb417f55553d5469958f53d018c55f52dd,
  0x38d8620189813e38d4ddb56506ee38cc33605d55960cdd18f38c813b04fcc5a052c1541ad827109b1590060816e004800f141cc73557c0272f0cc8a1400c9030d418a36215654699193563d57f35dccff32b0d6d35740254b1cd7a555519a063017f063957d53d13d54bb52dd, 0x31082873bcc6903a5027f35052253b2403a427c16005cd19a2f3d42f381c4fe3db15974bb40324d5913a, 0x2d18a3b98f983aa8d413cb8e66308d59840b8c1d3db016005dc17346680324d5913a2f3d59750bd2ed,
  0x13f1a5044304f12753168ed63e615973b152ae, 0x2ec2f00ead43d400e1a5068d3188ac104f02872b10eaa3108f6d10e959a05552ae3b153ea09fcd413b244fe40b8ac63a511f22b204f3489403d00e909f058017750bcebc3438ca35664daf05cd19a4bb40324d5913a2f3d597, 0x1a90cfb0a24fc1351cc70,
  0x11919b064a0920242194c7fa3378cd63284cbd
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkBlock database 5469 hints39 = true := by
  decide +kernel

private def hints40 : List Nat := [
  0x7fa0908243, 0x2b51fbc7fa, 0x48c64c19801e8092159f5678ddd56751a2315cfac0b801331a78da33d1c17232dcbcb332000e34d44380534c0f1b00cf9459d503049cd6e5670a2d28bd3d74894321477120847c8f3c3d3502e0108c89308c12804a500d358d09f058017705cd19a00c935644e8bcf565d42f4bb5599566cd973554faf,
  0x248192c7fa3378ca1443c71c05c8bcb0038abf56793e9489413548211f21a3547f04fcc0d04dc14d3e781383b64c0f31c12755680faf427c16005dd42f3af0d0e328d59936bc17346692ed00c935644e8bcf565d59b, 0xec7002cedd3e6089b32f8d8a3474cf83418d15338cd61308d02e427cd9344e816005dc1734668bcf, 0x40d468f,
  0x18dc0fd0774666092024d, 0x666042c242, 0xf1192c641569466c5690cbd,
  0xcd218815a409347d9569813f3230696, 0x6660774242, 0x24d192464b,
  0x11019a4666092064104fc44203c4cde56a55a832f4e0104dd5a705115a3056471c3f741722f2d197002cf4b3e6027f48951f2427c6963b14d4105dcabf53d5208568959b50bd5a10580ebc3438ca35664daf05cd19a4bb40324d5913a2f3d597, 0x2e04108fce4e350f505c910f1a34bcb459c00e35b8438318814004fd2754770c233aa8bdc226d5aa32f8d1d33e0abf341869653d522548211f25688ec509fcd41568559b3af0d0e328d59950bcdaf427cd93058017705cd19a4bb40324d5913a2f3d597, 0x89d226c00b32f8d8a3474cf8341922547c889e30c4c0456ac17305dd19a4bb4bcf565d09f364c0324d5913a,
  0xc0000382873a7cc0d3094f6c565d2dd, 0x2b71f8862c33cccbd, 0xadc7d81f515ae,
  0x3bc64018d55a833cccbd, 0x1e81a206220adc2b507747d456c0156316830e05442f0, 0x2b71f607d456c012f56bd5b10bc048f22ac8aa01fccfc12108a8229c31f0d208a630b4c8c460807c0c048a22f0089f0c8889c40ec02d3b04efc3c19197002cf983db0c1b307416000e942f32381744bb4cbe350427f56b4d8a3474cf83419225364c03205dd193427d2e805d817956b0bcf565d35644e92dd,
  0x2a718a87de3358cbd, 0x7a068518e010c042c2a70ad47d81f515b3315ca560ba4a5804f4c3a3188ce835b916704ec13c1a34c8e0c7cc1d306d597, 0x2ef3188c570b882f056d031f46b51960c94f3c0108f06308cea93db489b56c827f35055ad32f8d8a3474cf850bcd0600e81770580c8e3074c1b489519305d01764ba017956b0032364d35644e909f4bb4bcf565d2dd,
  0x5023a5003236204fe31d91f24bb5597, 0x48c2330c4c8a009d208139ce3e4bb5597357403500d0d8839d0ca600c8d6d, 0x464c17705e12dd,
  0x1154010002c1822f2c50205cc16e48215b738f95b8321ce74329803236212ed2f3d59735b55b635755b5, 0x4fa500d, 0x2f502791a6cc8c0490d42393d35056e8abf002cf54308003405c8bd93a3ce3e06255b64820d15338cd613298e7430d4d6d36c4ebc3438ca33db0c7656e4d5d56d4daf2f3d597,
  0x139b4034c0c, 0x4048c98, 0x4f4c622fe06964e6cec556f55bc56ecdb13a3cd0e328cdaf2f3ce3e0624f6c56d92083454ce335841722f64ca639d0c3535b4c7656e4d5d56d5597,
  0x12cc04a900d, 0xc510d0432337013f1511016104fc138517872b3b64c0f09b027209ccc0c40c0faf00d4d15338cd610078e3e4820182334cd6856fc17356f8bcf05c8bd93298e7435b4c3556d800b0040c200624f6c31d8d5d56d559756e4034, 0xc5a04e02731aed4ce052c15455986b7004909938c0b1c0584b1d4fd95c02c64b171158010002d20830801893db00343454ce33584cdc3330cb035c418256fc17356f8bcf05c8bd93298e7435b4c76565cc3556e55b635755b5,
  0x6234f293f04630de40d043234fc54540535444324c16104e13433b64c0f09b001209c827330310303ebc0353454ce3358401e38f920856fc173320800e2df0b7d5704cc93514cd335a0bcf06095be05c8bd93298e7430d4d6d56d8c200624f6c31d8d5d56d559756e4034, 0x5446a430d826709cd4ce052c15455986b74264e3005853f657095c156fc18205cd5be05c8bd93454e3e3298ce306252083db0e743584c7630d55b92f3d59735b55b635755b5, 0x360cd2f30d4d1e3620d784b18d2b570d5b62f3d5973574d1f357d5b5,
  0xd2118c4d14f98308cc872f44e741400ca600c919356e12c6009c026362050731d8c8e306cf6c05d01764ba01795710d1f357cd6d35755b54bb4bcf565d2dd, 0xe08519518f3cec8873c88d3e1154881003817004f8128373cc0c49d8faf3508d412f3d2c70094d2734d0d0136d8d7733fccac35e8d8830d4d5d54dce07565d1a057152dd, 0x127549d8faf4b1d537,
  0x390884820bcb04f050205c068d4ab8ec54ae0e9809e95c7571888a33acca322311a00584e073e60bf44bb4daf2f3d5974b1d5b6347cd5f35dccff32b0d7a3620c35357553757152dd, 0x1154010002c170373cc0c3508d41565d2c754dd5c5, 0xc4004fcf3e4f0555a1a5817005b91933620ec51a7c1311a3d2dd,
  0x482155714081821154010002cbcb572827a571d5c9058519305cd2ed2f3d5974b1c02556d8d5d35dccff32b0d7a54dd5c536212dd, 0x272f255c83e615cb30d55974b1cd5d54dd5c5, 0x571d00d3a601700584bf43620bcf3678d263298d7733fcbcb002cbc35730d6d32b0d7a4b1d5375715597,
  0xcd4dee463ce0f378900d35092ed0094d7733fcc042f24f98308120837e4c5005c815f31d95cd3574bcb002cbc35730d6d32b0d7a4b1d5375715597, 0x1a5827c3b155a3571d5ce057c1724820c2031d95cd3574bcb002cbc35730d6d32b0d7a4b1d5375715597, 0x69f051c12404a900d,
  0x3b155c75740e0d0049187003cd0a31ccc90340016e572c17336455cf35d4bcb002cd9e2f0cd2657312ed2f3d5974b1c02556d8d5d3298d7733fccac35e8d6d54dd5c5, 0x11a605d417705e12dd, 0x4a29291565d13a46152dd,
  0x6c009f814d, 0x46442e00c846a03cecf704770f6d04dd42f373cc040038c935750c9205c8f6c30352ed574cf9846141735748bcf565c03a44e92dd, 0x3ea06a413f815204bc15133e8ed94bb55d157495c52f3d597,
  0x1b00281459cc9335b800e30304e12f2d5d55758c8900e84e4574c1293ebcd41362113a3e6118505cd19a57452ed57495c52f3d597, 0x10f51a34f6d04dd42f4ca8c0f4314c7030952753ebc1603e6118505cd19a57452ed57495c52f3d597, 0x13192f0119031d10f50c5468d1a40c6204f12754770ea93db542f1a48c313a511f20580f98461417346695d14bb55d25714bcf565d2dd,
  0x4c6519046583214c78bc043d4f6d50bcc040038438050068d1a4c694459cd6e31892750580f9846144e4576427f576113a362017346695d157495c54bb4bcf565d2dd, 0x10e014605455581a58fa80038c31301142f30d8eaa5768c8900e84e45764ec509fd5d8575cf98461513a058017346695d157495c54bb4bcf565cd88, 0x4b18d1f56d8d5f35755db36215d157495c52f3d597,
  0x3574c354d595dc
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkBlock database 5533 hints40 = true := by
  decide +kernel

private def hints41 : List Nat := [
  0x4034d41, 0xcbe3628d1d33e0d0613915d909fd5d8226cf98364d18544e817346695d157495c54bb4bcf565cd8857795dd, 0x4b18d1f56d8d5f35755df36215d157495c52f3d597,
  0x6a40510147, 0x15122afcc6a, 0x63503f41dd1980656097023a,
  0x422465e, 0x118f0cd433d44382f5578c1722f2c00b57895e13230f9837e15b631cc03d14180273240ebc3438ca33140daf04a812b5790e143508c98049100d577520813f8d5d4d595e005cc16046695d14bb55d25714bcf565d2dd, 0x3351b5d10e0bd55bd579500d5774df831404fe357403d14180274d5817346695d14bb55d22f3d59732415e057152dd,
  0xb3830c7c466017200440123f38c5a0a606963b14faf41215e600f52081418c7313f80273574c904d595e05774173058119a57452ed57495c52f3d597, 0xbc93e600274b1d537574850405d817905d15e72f3d59757152dd, 0x459cd6e1a4cc62,
  0x31f30c8c59, 0x4c6519046582e90c955ea57a4ea909fcd41226ce9f32f800e3628d1d33e0d063db4f9800e8d9350bd18544e8d5f347d2c657a0d8805805041c3cc8e3074c1b3db0c50469817405d92e805e55e757495c54bb4bcf565d2dd, 0x11f23b244e73224e283d49597427c03244e8d415779356,
  0x47c84e63a7cdc1002d5ec565d5eb427cd414d592dd, 0x3d353d8462d1f23d3816d05c8e9f2f2c00b462803a57b55de35052ed2f3d5eb427c03244e93563e61597, 0x47c8ec9139cc8938a0f52565d09f00c913a4d58d61338cd15,
  0x47c84e63a7cdc1002d5ef565d5eb427d2dd, 0x13ea361ce94206416d139c4f34bb559757ad09f44e9356, 0x47c85071398dc1002c0413d495f157c159757ad09f57b92dd,
  0xc290b9c30e30b407c00b4bc03d343224f61193303d1f249d4dcf3008e9f3ebcbcf370416d57acd873ba081c2f2d597427d2dd, 0x37c46683378cbd, 0x66807bcd3a09207db1f655f40b9cc290c38159056c6982b48ad132e0acf229cacd2298cf74608ac92288ac6227cc2d2b0c89c00b407c4b24ced50ac28d3cf0bc0328cd4838c04e94f603223334e943cc4d4a4fa827f57ccd873ba142f3d3881c333c16d32f8c043704bcb347400b33e118a341803a57c95ee465cf984bb4daf2f3d59735915eb427cd9300c913a4d592dd,
  0xcfa30345074a291f2565d2dd, 0x1042015405a1060c5f45fc3210c883233cf1195003803d010416c3704e07139c4e657d95ec4bb4bcf565d5eb427d13a57d55de4d592dd, 0x38e9f4f1928a3a511f2565d09f,
  0x5944591dc3db5438464cdc12f2c00e324d5d4303d32e2b011673af0db1049cd6e343959c328d2083db0daf2f3d5972b095eb365cd6304a4faf57e0042308d42f227889d32f8d1d33e0d06364d09f4bb4c8900e95f700c913a577935657d52dd, 0x16c3000c0c00381273a7cc0d57e4042308d42f227889d32f8d1d33e0c89341803a57dd5de4bb559757ad09f364c03244e935657d52dd, 0xa1ced930355f847c9597,
  0xc9305341383e40ed9303cc0c003927505f416c3704161381c4e657ed5ef2f3d59757ad09f57d4faf57e92dd, 0xe324cdc157514350500ed9303cac050ad2753af0db13438ca34820f6c36bcbcf565cac257acfaf, 0x584c0049d400e3b64e9f30355fd0108c2350bc89e227489b57eccbe3628d1d33e0d0600e95fc57e8faf4bb4bcf565d09f364c03244e935657d52dd,
  0x17d4fa8e07361c5073a5081947c959757ad09f44e8d414d592dd, 0x12c94fa8ced328c17d3520161381c4e657fc04157c4daf2f3d597427c03244e8ac257d55eb35055fe4d592dd, 0x1a4017d49d53ea361ce94206559757ad09f350427f4d5913a,
  0x4b24ced1a44ca305f4d480584e0736bcbcf565d5eb427c03244e9356, 0x4b253ea33b4ca305f4d4857a5275058119358096010a34ea9308d42f227889d226ccbe3628d1d33e0d0600e960009fcd4157f8ac257d52ed36bcbcf565d5eb427cd9300c913a4d592dd, 0xf31351416c3559195334c17335a12ed2f3d59757ad356,
  0x2481a0c7fa3378ca1443d59e308d16700e812735b8c00141cc144d0c2870548fc13998b503034c253ebcd3153d4ccd361d42f333c16d2064c8e3db119556e017505dc17b0601603581135644e909f4bb4bcf565cd6457ad2dd, 0x38a000e1400c003a511f2565cd8830d52dd, 0x13a559c5818d8805b416c30d4dcf303100d3508d63565d5eb3574d973ebd2dd,
  0x361d2752064ed93620c0d31d91f2565cfaf, 0x324c159053400e002cf903b64c0f38fcc0c49d417d05b0dc10584e072f3d59757acfaf58216073575605, 0x309417d49d44e90580026464c4e65824bcf565d5eb3ebd608581cd5d58152dd,
  0xf419286323378cbd1f554735110abf003947f04fc26c3af0db11b00d2b34395d404e027235e0ca33b64c0f31c0ca630805063db027339d002d31d8c35362160a581cfaf36bcbcf565cd5d35b4d1f357d605, 0x510bd4, 0x5830c8c3e60ac22b04abf565d5eb,
  0x1968d3a51cd3b5320827e0508ac02fe0ac2078000b583469b57901723af0db130204ea34acd0e009c02635e0ca33850ca6308050648211f23db0c9839d002d31d8c35049012a3508d4136bcbcf565d5eb3574d6d347cd5f581560b, 0xc1d05f416d565d5eb, 0xe2809cd5ad30953d805d92e805e560544e909f2f3d597583cfaf,
  0x2701a90c2304b814d3584c9304e0012338ced9303cbfe345530749d4d78320816134ac00e002d19338f8e3f583cfaf347cd5f05ccbcb3030d563514d6234b0d1c5820d5d581d61036515eb334cd68582cbcf565d2dd, 0x4d992f52e14b843344b82003cb802df545c57ad60f3075597, 0x62e07a01e019c07e234a4cbd,
  0x8f461d188d3ca584c14d10e000e002cb7c584947309b0d2b5110c0835e016104e01370078d155178ed9303ce2e3298ce309cd03039d0d6130d4d885844c0c2f2ccc93558d453588d2c334cd1c05ccd68582160b2f3d59736515eb583cfaf3574d6d581cd1f357d610, 0x38a02733c455ad3094f6c05d81795850d5d5840faf2f3d59757ad2dd, 0xccd3528ccf53f416030744e9464c1764ba0179581535644e909f2f3d59735915eb583d2dd,
  0x14f51408d873a508193620c7647c92ed565d60f, 0x5cc4e6464d2dd, 0x4b253ea2b08c7533b400b0038ca33520dc10584e075860d4130d4d61338cd1535e0d2b38f8e3f36bcbcf565d5eb583cd1f357d617357561658552dd,
  0x17356fd60e2f3d61705c8c080078ca639d0c3535b4c76362161935756165855597, 0x5344351a8401009f814204b4ac2393d3502b04abf, 0x22a92dd,
  0x45fd2dd
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkBlock database 5597 hints41 = true := by
  decide +kernel

private def hints42 : List Nat := [
  0x11dd2dd, 0x14052dd, 0x1c292dd,
  0xfe12dd, 0x31d52dd, 0xfe92dd,
  0x46412dd, 0x12552dd, 0x1b8d2dd,
  0x464d2dd, 0x13a52dd, 0x38b12dd,
  0x14012dd, 0x2f992dd, 0x466d2dd,
  0x46712dd, 0x46752dd, 0x1bb12dd,
  0x2fa52dd, 0x2ff92dd, 0x467d2dd,
  0x30012dd, 0x1c612dd, 0x46812dd,
  0x46852dd, 0x46912dd, 0x13992dd,
  0x2f052dd, 0x2fa92dd, 0xff52dd,
  0x14112dd, 0x46992dd, 0x13fd2dd,
  0x141d2dd, 0x2efd2dd, 0x2f952dd,
  0x317d2dd, 0x12452dd, 0x12612dd,
  0x3ced2dd, 0x44392dd, 0x415d2dd,
  0x40fd2dd, 0x41a92dd, 0x3f812dd,
  0x41a52dd, 0x48552dd, 0x49a52dd,
  0x49bd2dd, 0x49dd2dd, 0x49e92dd,
  0x4a2d2dd, 0x4b452dd, 0x4b512dd,
  0x4f287d6, 0x110c13d335862c18bc1e03720cf332f565405346a109f814204b4e4f4d40ac02b0800b586cebc36c4d0e57ad60f, 0x4e161210d412d09b026d393d3503940b8138b80102e00b7f2df545c2df15eb583d6173574f6c565cd2b35e0d1f357c172,
  0x1561a5c6a4, 0x3351061642, 0x123170c1c0b940613110c91,
  0xc8d4a85964302596069a09f82f504b4e4f4d40c82, 0x14c9528413851cd4a8099d4ce09b54b655996324264e30058565a002c00e5958cc93514cd3060817335a165505c8d2b2f58c080098d780078d15328cca63080ce33db0e7400b4d6131d8c35362161a58656174bb55eb583cdaf2f3d5973574d6d347cd5f5859615, 0x16280098d8858fcc763db017405d92e805e565b3575616585560f2f3d597,
  0x34acd784d04d1f58fcc76357cd5d
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkBlock database 5661 hints42 = true := by
  decide +kernel

private def hints43 : List Nat := [
  0x4ba1627581509f597416f3074c1b3db017505dc17b060165c57ad60f2f3d597, 0xde43e0c01e0c8cdc059612c75885343002c00e4bb560f2f3d65e3574bcb3075597, 0x3cb7d10d4b7c597c2711a682f5050812d393d350583d6173324c763574df8307401238b81733558d45334cd682f3d59731cc027324165e,
  0x145c2df0b804d0cb8105856600048e2e31cc02732415eb583d65e585cd5d05cccc92f2cc1d3558d45334cd682f3d597, 0x1621002c00e, 0x102df44352df16620535657050812d393d3504fa8161589cd88598560f574965e585cd5d05cccc92f2cc1d3558d45334cd682f3d597,
  0x4b3012a598cd563514cd305ccd682f3d597585cd5d, 0x33d559d18f3704f9859886d730983350535646595c2f5050812d412135036c403d3438506328c02737e0c763140c9030d52ed57ad60f36bd5d25978bcf565d6173575664, 0x445162905c8dc12f2cd88,
  0xac23e60ac110d56625998ebc343814d328d6573db014204b4502393d3504fa92ed57ad60f36bd5d25978bcf565d617, 0x16270580161599cd885994bcf565d6173575664, 0x3351b5d6460bd55bd30d4d41,
  0x30ad3b318a42344db561f38c01723704bcb, 0x1a901520a60c4010d5662578566a3230f9859a423a5790db100f4d0e1418e14328c0273260df831d8c503240c35049012a3508d4159a16644bb55eb583cdaf574965e2f3d597585cd5d, 0x118f0cf4335,
  0x79866c19a0cde32f4dda, 0x51c01e132f463f1f6825c08e966d, 0x3c917345ca,
  0x17a420232bc3b5, 0x6060f403c20ef166f59c011a1900116078866c19a0cf334a4cbd3774baa37c8ad6591048c2b540722b4cc2d59b8321463c32601cc2f5591966c2b44cb80544acf110c7410550303051c6982b3429833dc6972b2563538c01722b18f983704bcb2b0cac25988ac02afd0483af0db100f4d0e1418c73328c02737e0c763140c9030d52ed583cdaf574965e2f3d59734b0d6259acd1c585cd5d36515eb, 0xca34ae0e0758e00272f24f9836bd5d25978bcf565cd1f357cd2c358966b34716173574d9457acd88,
  0xced05852c9328cd48381d63835e0d2b2b092c759c8d8836bcbcf565d65e347cd5f34b0d6259acd1c585cd5d36515eb, 0x6380404cd234e863e4e14240123007230b4321463c32601cc2f559181520c0d66c30ad46519806a35594e3005c95e13704bcb32316623e6025c08e8abf59a55e43af0db100f4e14343850631cc12404ac12a3508ca3009cc9859c4df831d8c503240c3559ccd2c358966b34716174bb560f36515eb36bd5d25978bcf565cd5d, 0x36c50483438506,
  0x145c2df0b804d0cb8105840124c1ce2e3030bcb3324d563514d62334cd2c05ccd6859d4d1c31cd1f2328c0274034c763140c9030d560f36515eb36bd5d25978bcf565cd5d3ebd674, 0x4b24ced2b08ca335212763095275571d5eb36bd5d25978bcf3ebd6743a50d8859d9597, 0x16270580161,
  0x2658a0bf405b0c0c350967759e0d2c3470e94358960f2f3d59736515eb59796743621676, 0x45c61d196865907802451f604ea4fc013509c01731a906c0053412e324c00e59892cb05b0dc12f2561804e01372c60ac24c1cca335e0ed9303d27631c0c2534ad275571d67858215eb583cdaf574965e2f3d5973574d1f357cfaf59d0d8859d9679, 0x99628586160605b0dcf303100d350967a362167659d15eb583cbcf565cd5d,
  0x58a0026362163c314017405d92e805e567b583cbcf565d65e, 0x4b24ced328cd4836bd678, 0xccf3334c1d59f4d4a53d5678,
  0x4fa8d873a5081959f8d41583cd64427d13a30795372b08f98581118559f15d25978bcf565d5eb, 0xccf3334c1d59f4d4a, 0x589032701b8f833db542f4ca90c531c0c254bb55eb5555678574d67f3e6160446155d254dd65e427d67c2f3d597,
  0x58b4c0d3e0c1273db4c0c50bc16c44f963b58612ed55552754cb96783ebc00e2b04ebc3438ca336bd680574cac23e616044615537427d67c35915eb3008fc15a055d25978bcf565d67f, 0x494c931a9027e0a116820038ac13af0d0e328cdaf5a00ac235915eb594532e403412949d5678574cf9858111853ebd13a583cc025748bcf565cfc15a0567f427d53759f165e, 0x371d63c3db0e075a0c12949d56815a01678574cfaf59fcac23e61604583cd6457ad5d22f3d597427d13a461553759f165e,
  0x131e01651164770f6d50bcf983238c1d555417405d92e85a115374614c1e427d67c574965e2f3d5eb565d2ed, 0x14d10d5657050812d4d40e4f36c4abf3af0ca2359d685, 0xee405f418a,
  0x1721cb414d30f4c822b096573e6014204b56864d40d7d36c4ac12afcebc3438ca336bcbcf3288d675a1d685, 0xbc02f752c14b00dcc4628f7c38e0d7d36c4abf3af0d0e328cdaf3288d675a1d685, 0x12c62138ac23e616892134cdb00b0cd531a8d7a32b0bc331d8c3535056882b04abf3af0d0e328cd7d3288d675a14d5d35b4d1f357cd2a35ecdaf5748bcf,
  0xd7a34accac35e0bc3140cc353574d6d347cd5f, 0x119e37b51993d34bc33228cac3e380320094d7a35f4ca2359cd5d35b55d238e1685, 0x1e919c4dc83284d2932f4c54,
  0x144309869709c4bdf0a3918a31a8d7d3288d675a14d5d49d4d41, 0x1657056c1323100c2609e968e49d47d707a55e45a34ca2359d6853504c54, 0x7a467119ccca134a4c54,
  0x62807a825e1f5c7db5a40ea141204e75a3918a31a413709b4f9c0a38f8e3ad0bd032281905a3cc7935f4ca2359d6853574d4159e0bcf, 0xe9805c92c63b91678, 0x2658a161805b416c5a4969138e0d1f357d5d22f3d68b5a28ca2359d685,
  0x3a84bdf1a4c01105b015109d8c64139d63c3fe469700b028e4b18c6931a92c759e0f983621693350568b5a28d7d3288d675a14d5d347cd5f5748bcf, 0x103208c543558d453588d2c34711813650d7d5a14cd335a0bcf, 0x32d0f372bf015f2bf8c542c00010003cd7d3288d67,
  0x84d2138cdb00b12c63354c6a49592c735f4ca2359cd5d347cd5f34a8d7b, 0x15ca350427a0094c95462002746a015f05bcc545a58010003d6973b904565a541735a50d7d3288d675a14d5d5748bcf, 0x2658a1618,
  0xded5914f220094c6938a0d7d3288d675a14d5d, 0x26139c4ea412169a3508c0c373016c5a64e383e60ac235f55d23ebd6985a1cdb12b04abf3af0d0e328cdaf2f3cca2359d685, 0x32b0bc335e969a5a652c61158e3835f4ca2359cd6d347cd5f5a1d685,
  0x101605c8c6931a8c824b1cf985a70ee45a6cabf3af0db13439687328cd7d3288d675a14d5d36bd5d22f3d698
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkBlock database 5725 hints43 = true := by
  decide +kernel

private def hints44 : List Nat := [
  0x1f5c1e949d55e43509690303016c370569959e0d88, 0x26c10d4c6904ec13a2f6c6933034c8a49d41903508c79303016d5a78d7d35755d23ebd69859e0d885a2d69d3288d675a14bcf, 0x59100273bfc057463161d591d62458e832337b4f4d2f0d69932b019000c8d7a11592c64150ee45a7cd7d3574d6d347cd5f3ebd69859e0d885a2d69d3288d675a14bcf,
  0x139c02c412100d31a4c6a4b1cf985a81678362168b5a74d7d3288d675a14d5d5748bcf3ebd698, 0x13a8d880094c950a61188009cc9246a016f05b8c023151696004000f5a5c4563b9169505cd6a15a615d235f4ca2359d6853574bcf, 0x33d3211199,
  0xe570cf4e09463014d0c40dc810d443632f413f0500fc13ebd6541b0168809b426c3508dea5a8d1873e60c8205c8bd63020ca6009ce7444485063080c7630d4abf0080d883af0db138fcd0e5a1cca335f4d5d35b4daf2f3cf525a88ca2359d685, 0x15710d8c401a5826c3508f9c31fc1720c10e662f58c085a8c1900580027461d1121418c7630d40203620d7d3574bcf3d48ca2359d685, 0x19031d8c795a44d7d3574e3f5a956a45a88ca2359d685,
  0xee405c416d5a98e3f5a94ca2359d6855a896a4, 0x580e66461cc350080d88, 0xcda33f4ce731a48c439984e759e16a83ebd6a735f4d5d2f3cd6b3d496a23288d675a156a4,
  0x13a3100c2609b0ca2359d685, 0x14d30986a405081310558bf831fd6aa35f4ca2359d685, 0x188026608f423c1a854c905001380518c7f1af8e3052d81600584272326027339996ab30d4d884448c7c0080d5d35f5685,
  0x1a6814b04c4bf831fd6aa35f5685, 0x23d39694c9099813a1a84c7f3fe414005181551af816109c827339996ad4fc15bf06416ac05c8bd931f11121418c7630d40203620d7d3574bcf3d496a23288d675a156a43e616a9, 0xd862ee8d183368cac33a4cfd35e8d70339cd2b2310d78139cd6d347cd5f,
  0x6bd09c82733ebc50630d56ae36216af5a90d5d35acf525a88ca2359d685, 0x2f64ca6064ce744448c7630d402036215b85a14d5d35b4bcf, 0xc8206081722f64ca60040e744448c2030d40203620d5d35b4f523b904565a541735ac16b15a88bcf35f4ca2359d685,
  0x2f641822ee8c82495801032b0c5435e816e4650e3f5ac84565a541735ac16b15a88d7d3288d675a14d5d35b4bcf, 0x59d68b31d8d5d, 0xbdb3ebd69a3c50d4238b8f982f9016c30f565d348cc8a30c4ee433b41675a1cd4835f4d5d2f3cd8c361c81936216b43288d675a156b3,
  0x3f64ed83b9016c5a14d872064d88, 0x18a011b09787d73e702711f6d68e38716905ad963c00b028e4628c6a35e8cac2f0cd7d3574d6d361c81936216b535056b45accca2359d685, 0x463163a009cded5a30f4d461cc8a3e3802531a4e285adcd7d3574bcf361c81936216b43288d675a156b3,
  0xd2235b814330ac4361a5ccbc04ec13c36dc69349d4d7d3288d67, 0x6bd04f813c30ac12835096b93ebd6b835f4d872064d885ad0ca2359d6855acd6b5, 0x1a5416604e81513208e1c1a5cff95ad828e35f4ca2359d685361c81936215de,
  0x30f416605a8c923eb069709dcfaf5aed63c577802c31a4c6a4b1cf985ae96b5361c81936216b435f4ca2359d68535756b3, 0x10d413a04fcc0d3e416aa09b0d423e612b72f90c3d58fcc692afd0b800b8d883af0db13228c7634381675a1cca335f4ca2359d6853574daf2f3d6b335ad6bc, 0x302002705a850631d8d5d,
  0x32329911239d002e3574d6d, 0x4678ded23116a33d34ce7461cc8a3e38d8720656a535f4bcf5af4e2800d4cda33f4c693574d6b5afd6be3d48ca2359d6b35af1685, 0x1af413e04f0c2b04a0d425ae4faf361d6c02064f98321cd8838a16bf5af96bd3d496bc35f4ca2359d68535756b3,
  0xbd9329911205a8e7400b8c7630d56853574d6d, 0x3cc7936a4f5c232163f23188c4339ccda33f4035321cc6938a16bf36216c235ad5d205dc1785b04d7d3288d675a14d5d2f3d6b3, 0x3fec16c2ce8d56,
  0xcd033c8cdf2cecc825b10b3c003cc95009cdcc46a163d057416a059cc7635f4ca2359cd5d3538173, 0x4564604d7d3288d675a14173, 0xcf236c8cd0337cd452ce8d56,
  0x33c8db23340b3b337cb3c35140103324c545b1cd872064d885b155d23538b7a3288d67334cd68, 0x23188c42320ce736a4cda003ccfd321cc6938a16bf36216c235ad6c85b196c35accbcf3288d675a14d5d, 0x17e2fd04e4,
  0x3c84e38e16ca2134cdb325402c3354c6a35e8cac2f0cc3535f4ca2359d6853574d6d34a8d7b, 0x2c5b28c6a35e8cac2f0cd7d3288d673574d6d, 0x16473bfcfaf59110a0009d1994630057019963a587562437b4bed5a70bcc2ef4dcc35f4e2837e817e058d64d0094c695b30d5d3288d675a14d885b2d6c9,
  0xdfc2f016245914bed, 0x1a4c13c49d50525b396472fb4c0a3ebce98385817e058c17130ec0105b34c8738a0d7d37e964d0094c695b30d5d3288d6736216cb5a156c9, 0xc4d019c0632f49640,
  0x5b3d5b85b40c0a3858010003d6cd05f8dfa5934025321cc6938a16cc36216cb35f4ca2359d68535756c9, 0xde4004400f2f7445646ad2a82fb40234b4c70105f963c325416a059c02c2f08c6a35e8cac2f0cc3535f4ca2359d6853574d6d5b256d1, 0x496524209dd5d23ebd5a34b4d0a005f8bf405a802c2f08c6a35e8cac5778bc335f4ca2359d6853574d6d05701655b456c936216d2,
  0x591cbcc5ae4dcc35f4ca2359d6855748bed, 0x69349d50bf591d61d5b40010003d6d43ebcbed5748e984b4c16a059c17e37e8025594cc8731a4e285b4cd885b4816505716d135f4ca2359d68535756c9, 0x9087f519a0cde32f41430500bd5595069409c900d3ebcf7c35f4ca2359d685,
  0x13fe4f88c980490d42393d3f6444802e5a14d5d3298e7435b4d15338cd6105f96c9, 0x1c7017207a866c1f94e6e3824d2932f41411a347d51a4939b09c82734034faf5b5d3e43228035009c71b3d48ca2359cd7d3a3c17e5b24ce93460d863298e7435b4d703454ce3358511200b96d55a14d5d, 0x19b01ea07a4e6e090866634a4cbd5951485053c1531c710351a4539b05c873356f4c823228035009c71b3d48ca2359cd7d3a3cce93460d863298e7435b4d703454ce3358511200b96d55a14d5d,
  0x32607d5398ce3305c8c0a5b613e45b64e8f05f96d658d808246316a32ea4162060c18c461d18d3288d675b24c8a35f402733a4d183618ca639d0d6d3454ce33584d70444802e30d56d55a14d5d, 0xd0e328cebc2f34ac13208ac205e8d7d36bcb503288d67, 0xabf3af16d93439687328ce662fe139b3288d6736bd5bd3a3d6db5b24ce93460d863298e7435b4d703454ce3358511200b96d55a14d5d,
  0x5ab4faf
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkBlock database 5789 hints44 = true := by
  decide +kernel

private def hints45 : List Nat := [
  0x9b0c7f1cb8d7d3288d67, 0x5046be05856de09c82735b74cc2348015f0588d4d5b716db36f16c94448c8a00b8d7d5a14d5d3454ce335856d5, 0x13b609f812d42656aa313cfaf3998e1b2e44b92320817f05e8d7d3288d675b2511200b96853574ca639d0d6d3454ce335856d5,
  0x3968e3309c827305c95bd3984e673028e8f3288d6733a4d183618ca639d0d6d3454ce33584d70444802e5a14d5d, 0x15f32096e005e817e5b856df004071b5b24f523288d67322802e30d56d535f568535756da, 0x1ab0e30393cbcd05fc17a,
  0x279508d3fe568cfa24f90e8f5b8d5655aa8faf39996c933a4d183618ca639d0d6d3454ce33584d704448189063c193322802e30d56d535f4d5d2d40ca2359d68505e16e2, 0x31fce305aa8faf35f5685, 0x396823d052d4c91b1013809b0c4131fc14005046be09c82733298e7435b4d15338cd61,
  0xd0c6ef321030431fd6aa3ebd6e656fd4b6057d6e43950010003cf523288d6744496da062418f064cc8a00b8c355b54d7d5a14d5d05e16e2, 0xbf84e6ce663454ce335855bd, 0x1af814109c82735b796dd057d6e83a3d6db5b9c1785b24ce93460d863298e7435b4d15338cd6135c1112062418f5b88c8a00b8c355b54d7d5a14d5d,
  0x3100f684264e303194faf0040e665b816da062417e05e817f30296e93288d67064d6e2322802e30d56d535f568535756c9, 0x16e600416e532095bf52d815f5ba945105fc17a05f8c0a5ba4193063c1895b896da009c0353454c8a4448ce300b8d6130d4d7d3288d675a14d5d5b256d5, 0x1933028c4e39c403556e0c6938a16af5afcd885bacd5d35acf525b54ca2359d685,
  0xe0957902790508e14309963604c41550c4008230ad18c393d6a32ea418c461c01005940273454ce33584faf5aa8e66059cc8a05716ec5b251121c6cf523288d6735f568500b8c3535756d5, 0x103105c53a132096db5bb416505a8faf3998167322802e35f568530d4d5d05716ec5b256d5, 0x4ebce1404c415531fcbcd05fc1653298e7435b4d15338cd613ebd6aa39981673228d7d05716ec5b2511200b96d55a14d5d,
  0x104195462c4db13ae4dbc27938506c3049012b04a93aa5bbc1653ebd6aa39981673228d7d05716ec5b24ce93460d863298e7435b4d15338cd6135c111200b96d55a14d5d, 0x4ea93a15b6d6f005e018f5bb8b503288d670594faf3998167322802e35f568530d4d5d05716ec5b256d5, 0x1504ed8c4b0040132056d18d31016ed42656e005fc17e31952d35bc56aa3ebce66009c16a059cd153229112338c02e3584c3535f4ca2359d68535756d505701655bb16c9,
  0x590417e, 0x36a8d0f3464cea34ecd9636ed6430b5cc47105431735c96b9467963a5874ded2fb4f2205dc16758ac456003cda923208c62310ce73368cfd35acd88321cd7d3ebce9805a8ee45bcc03538a0c695afd6d53574ca2359d68505716ec5b256f2, 0x12d35bd16f300d4c6938a16bf5bc96ec5b54ca2359d68535756c9,
  0x5f96185a5c84e003d6c605cd6855b256f5, 0x1a5ce3d09dd00d3ebcf7c35f4ca2359d685, 0xc45004400f,
  0x1521a60695, 0x9747db1f6427038cce3905bd6f90a08692302c277063d00d3ebd64d5bdcf7c4628e385be016258f563e386c17f05e817e5b24b8f5bd56f62134cdb3354d2a35ec02c31a8d7a32b0bc335b4d5d35f4ca2359d685, 0xfa24220faf35f4ca2359d685,
  0x12421cb82775bec1620630d4238b8e390608172064cc0a3b916fa5bd884d336cc9500b0cd531a8d7a32b0bc335f4ca2359d6853574d6d34a8d7b5b256f5, 0x61d09e136f1a413ca, 0x396823d052d4c91b1013a31ecc7f4264e303288d6738b8d7d,
  0x6c3050013f31056fe064cbc630ec27209cc0105b955bf38b93f03208d56351417f05e817e5b25112322802e35f56853574ca639d0d6d3454ce335841735b18cd335a16f5, 0x3304dba3310c82329cd562dacfe635f4ca2359cb6c, 0xd2c3470d6232d0c822be815f5c00d7d3288d67,
  0x4ffc2790534c4b1cb8fce38c1112064c71b3d48c8a00b8d5d3e88ca2359cd7d, 0x3431bbcc84, 0x16e5b797020c115655aa8faf5bd51125c0c71b322802e3d48ca2359cd5d35f5685,
  0x48865719ac66008f53f93448e623990b0a2c20cf02c1016e, 0x56142331806c309e03040504ea05b793f05c1427232602735c10b022bf8afc32d0d1c34b142235896c94448ca639d0d6d009cd15338cd6105cc00f05e0175064d7031c6c0105c056ff5b196f5322802e3d48ca2359cd5d35f5685, 0x1a4027809e47d44dbd5bf4fc0d5635157064448ca639d0d6d05cccd335a01751c6c0105c056ff3228d5d5b196f53d48ca2359cd7d5a1402e,
  0x4fc6c3310414109c82733ebc3045b7815f5c1d703395017505e071b004000f5c056ff5b181735bd4f523288d674448c8a00b8d7d5a14d5d3454ce35bf0d61, 0x2ea4e2a461cca2359d6f53228d7d5a14d5d05f96c9, 0x13b609f82664264c4f5aa8faf33a4d183618ca639d0d6d3454ce33584d70444802e5a14d5d,
  0x18a81584f046a431eccd634a4cbd053427851116fd1a5469009c8c9809cd70a057cc8239a00101c6cf523228d7d33a4d183618ca639d0d6d3454ce33584d7005f8e1b2e3d6f53288d675be170900d51125a14d5d00b96fc05fd70805e96c9, 0x3100f684264e303194faf35f4ca2359d685, 0x52cc413fc014d51116fd1a5469009c8c9809cd70c33a4d183618d15338cd6135c16f8,
  0x18e41ea03cd3c1052c66519a8c7b3fc0cd633ccd2932f427851116fd1a5469009c8c9809cd70a004170d33a4d183618ca639d0d6d3454ce33584d7005f8e1b2e3d6f53288d675be170900d511205e818f30541935c2cc8a00b96fc35f5685357570805fd6c9, 0x6c3050013f31056fe09c827300416e556fcc8252d815f5c38193063d70b5be1709386c17f05e817e5b24b8f5bd4ca2359cc8a35f4ca639d0d6d3454ce33584035444802e5a14d5d5bf1708, 0x4f281620630623115827232602730040e6338cc71b39a018205c81933984c0a5c3d7083454ca63229112338ce7400b8f525bf0d7d3288d675a14d5d35b56c95bd4d61,
  0x13a8dd9063c18c3ebd194428016305f8dfa593c04631a8d7a32b0bc35afcd885c40d7d3288d675a14d5d35b56c9, 0x5b1ce2e334c17335f4ca2359cd68, 0x2fc51a346acd7d3288d67,
  0x497019c3315c4cbc000f56504628e3858f56f8386d712325402c31a8d7a32b16532f0cd7d3574d6d2e3d6f53288d675a14d4e05701655c4417e05fd6c9, 0xcc93514bcd334cb500594b7a, 0xb522f34b543208d7d3288d670570165,
  0x3da0c400c110993194faf35f4ca2359d685, 0xc10f683104c7b05342781a5469009c8c9809cd71739517031c6c0105c58b555be17095c5416a059c0353454ca63229112338ce7400b8f525c5017f05f8d7d3288d675a14d5d35b4d685bd4d6105701655c456c9, 0xcc95b1cd45,
  0x35e4cd710d8cf404ecd2433e412f35f4ca2359cd55, 0x10c18b865019341490788d8410d866d3430d8133ccca134a4cbd3374d2e3878d3f33c571a04e49ef38e416f5be4c0b30f51df063c2822854d763654697462869238f56f809dcc643ebc02c4fa963d594cc6a57796bf4d0571805fc17e386d2d3334d7192de81650570d4e5c44d7d35756c935a0b8f5bd4ca2359d685, 0x32030bcbc0015cdfc58913ee05b961d30ed6d0004000f2fb55b85b18d7d5bd4c8738a164d5b24d8830d402531a571b3574ca2359d685,
  0xe160040c0a2ef571c5934d7d3620c35321cee45bcc02531a4e285c6cca2359cd5d5b25685
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkBlock database 5853 hints45 = true := by
  decide +kernel

private def hints46 : List Nat := [
  0x334d7194b4cb7a059415c353971d5bcc02531a4e285c6cd685bd56c93574ca2359d685, 0x31900110a54ea91a5cff909fc28e3e60faf4628dd900f402c00c95de1384c6c323cd7d3288d675a1513a59e15b8427d71e, 0x3474d7033e0ce93418d18427cd86364d13a,
  0xc8900f40325c7c4e1323d69505b017e44e95b858617203628ca2359d685427d71e, 0x416c65b10c33139c4e100c80334894ee45c8561856e1678427d13a5c8171e3628ca2359d685, 0x16f7465cd7d05e817f5924bcf386cb8f58e0e655c80d8a427d71e3288d675a15722,
  0x33e86973fe4fac38c0c653ebcd7d3288d675a1417f5924e65427d71e2f3d722, 0x2961a58c7b052814d09e06951a41275326172432556f8004172305bc4e105e817f592564d2f3ce1b2e3d6383995720362909f3288d675a1572230cc03344e971e, 0x62e04b81e65be4c15,
  0x3430d84337462e34fc0fe27bc66138e4d7d3288d67, 0xdae1a10cb2331462e325412e5c996f905bd72734dcd1a090425d1994cf32704cbd387971a0524158477c436285427835d8c0b1a482774034faf3df001042ecc3d063d72530cc03335f513a05e817f592564d2f3d627386cb8f58e0e655c80d8a427d71e3288d675a15722, 0xfd5c9c661199414933cccbd10d8e1e360413934b8e3933c416f5c696f9477c2822854d763654c0b1a48277063d00d3ebd7233df118a465cd7d44e817a05fd6492f3d627386cb8f58e0e655c80d8a427d71e3288d675a15722,
  0x31b3058c7a, 0x15cc9646380590c6d1dc1b483390ca172a35f509f5c80d8a3288d67, 0x3098f684264e3031b8faf35f4ca2359d685399417a05fcbcf,
  0x25d1f647db, 0x18bc12d4264e4f, 0x33c412f34b8c9e3604d4f191ccef04ecc415cb80fd09746611994cd633cccbd5cb429636c0d95302c69209d8277326172c063cc3b30cc0103208e3931b172b32556f85ca572835f417a05fd638592564d2f3d6273995722427cce33584d155c8171e3628ca2359d685,
  0xa58c601a5814a05346951a41275, 0x302d3c104f0c14310427600410bb30f418f5cc016f5be0faf31a8c6c5ca53ea593c032577972f35f513a05e817f592564d2f3d627386cb8f58e0e655c80d8a427d71e3288d675a15722, 0x19918e465833d0c68c2f1b482e83180cfa5cc018f30f50bb2f0142f00f4faf50c0c1530194fd593c032010816f314ce28137d731386cb8f589d64d592563805fc17a3994d7d427d13a5c8171e3628ca2359d6852f3d722,
  0x10320918a060c03300f519230ec4e105c81933028ee45cc8bcf5c88d7d3288d675a1509f44e971e, 0xfaf5ae4f9d5a14d4e361c8195ccd09f5c795de, 0xfac4020f9032496bb3e6173458e419005cceb357791a52f7cc6c323cb3a33c8db23340cdf059817a35f4d4e361c8195ccd09f5748ce33584d155c8171e3628ca2359d685,
  0x50600c8033, 0xc2b04fcbdb09dcfbf3ebcbe0577850600f518a5cd913a5c80d8a3288d67361c8195ccd09f465cd7d5a1571e, 0x33e9088310015609dc4364264e4f35f4ca2359d685,
  0x30ace232f6c2774034faf5ce163f58e416c05b4d872065733427cce33584d155c80d8a3288d67465cd7d5a1571e, 0xc7f2f6c2774034faf5ce163f58e4d872065733427cce33584d155c80d8a3288d67465cd7d5a1571e, 0x173405a8167323d73705f973a5ccd19735f56855c79739,
  0x3ebcbdb2f815de2f7cc8f3ea017f5ced739465cd7d44e8d872065733427cce33584d155c8171e3628ca2359d685, 0x2b04ac33af0ac5343800f328cc3d58f163905b0d7d3288d67, 0x103208c3b5cf573c35a0cd35c657355748ce33584d7d34557203628d4e2de8ca2359d685361c8195ccd09f5c78daf,
  0x4cb86bd04dcc923ebcd872065733427d71e, 0x1a4c1370510c401a606974f056b93e7028e350573f06411864604ca2359ceb32f7c17b05e8c535cf816631b0ccf3334d4a3590d7d5a14db23340cdf3538d872065733427d71e, 0xfa83c5d00c3fe4f9c0a38d415cfcaa500417403accbdf31b0aa4333cf353398ccd36c8ced3340d23337c16605ec17a3528d7d3538d8c361c8195ccd09f3590e2800f4c8900c8c535cf8ca2359d68544e971e,
  0x10d813f050c6971a48d7d3288d67, 0x31a468d180, 0xc68c3230f0032314d13a,
  0xcde3714bab050c69433e84351b0429a04f01411d096320c882ea5d117432b14ac32b04ebc3438c3d328c16705d4ccd333c16c3590daf38a0c8900c8d312d40d68334d7192de8d4e3288d673ebcbe0465cd7d5a15741314d73e44e8d872065733427d71e, 0x173f303016705a9733, 0x116331fcd7d3288d67,
  0x5f86be04f813c5d1cbcc5d1812804a56b9059c03235a0cd35c64b7a3538ca2359cfaf2f8119735f56855d04c535cf913a361c8195ccd09f05dd1865d1571e, 0x435050c13f1a446965a1d6b90a5ccfa04e4c0d3030ca2359d685361c8195ccd09f5c78faf, 0x3414d96,
  0x13c5d1c6be04a01295ae42e90c54d0f5d28cea2520dbb2f011a347711805940bcc05f97495d2017746197453ebcbe0465cd7d38a0c8900c8c5344e973e35a0cd35c657412de8d87206509f5c78d4e5cccca2359d685, 0x30f50b9059c175, 0x104f3248c0c,
  0x11e142fd09f5c80d8a5ccc03d3224032314cca2359d68544e971e, 0xf1733e8c605d3974d05a8d872065733427ce28322403244e8ca2359c04631b0d7d5a14c535c78faf, 0x93868b2018cde335813b387869304e428731fcc0b,
  0x1af813e04f0141, 0x33e9750302d75105fcc315d3d62005dc1785748faf42e400f2f80c8231b0ccf333574c5d2cd68334cd315c6574100f4c8900c8c5338a173e2d40d7d44e97203628d4e2de8ca2359d685361c8195ccd09f5c78d64, 0x1644018031d0c6d18c460029a2ea443510d97384264e4f3c50d87206509f059417f2f3d19758f17203628ca2359c18f58f4edc35f56855c78da63274cee354d7333995752,
  0x5d082774034faf5d4c18f361c819427c1652f3d19758f4edc35f56855c78da63274cee354d7333995752, 0xee18a510233cccbd, 0x3fc62b187465d0790cd208f01ea4f3c7d9,
  0x62e334823c, 0x6594f3d7574590c9533e97565d54c3300cc15b04e918a31b829a0558131054015a09dc43510d9099393d65244e97203628ca2359cd87206509f3994da63274cee354d1975c78c1505fcc3d0594bcf5d4973335f5685, 0x5d5c68107981ea,
  0x1e418d0679, 0x337975958ccc955c80d8a3288d6700c913a, 0x3f862b5d5c1e419e0cc55d6d75a33cccbd09e0e1e056118a5c68c2b04b814a0a091df30513c15be4a1535d8e3d302c69209dd00d3ebd75830f5754305416f58f0edc44e97203628ca2359cd87206509f399416505fcbcf3698c9d33b9752354d733465cd7d5a1571e,
  0x20e156c559
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkBlock database 5917 hints46 = true := by
  decide +kernel

private def hints47 : List Nat := [
  0x3205451f30d1b0f507c80ee175d, 0x3205401f305bd346c3c30f507c834cc2135d78cbd3284cc5, 0x724543151420e346c7c80ee175d,
  0x5430838d1b1f201cb084d7603284cc5, 0x5d7c2b80b31761, 0x2201f207ca,
  0xc81f305bd, 0x5430b301c95d905400838d1b0f0c3b10f517630c69762097880b044018f32f4ca133140ee, 0x54307242cc17045c20838d1b0f0c3b10f501e6,
  0x48480c202080a, 0x5cc084c3b81f217665d940ee07a8cbd3284cc5, 0x2cc150d76407245400c6976203f57660838d1b0f0c3b10f5176309186815da016507a8cbd3284cc5,
  0x202c12109797635d982b6, 0x151020e0864d1b5d8c2461a0576a325806958957693314ca132f4d7d3288d67059405030bc063063c1ea, 0x91865d4f3d76b07a97670b70cd733d02e94cb8cf10a08d7636546bb33e8d2e04d41344908d8135e418f10d8c2b38f474235f4ca2359d4f505fc1650ba831605a8317,
  0x1968ca1091825e193480107981ea, 0x3c46791a0c1e2193ccc5328536d5db571633e8b56063c6952d606c30a6975104f813c050576c30bc31705a8da63274cee354cd3c2d6ce6553d417f05940630ba8316, 0x5c691df33c4a1535d8d9534b86923604cfa10d8c2b302cd7d3288d67,
  0x201ccde3314c5b, 0x90c65019651645dc176d3724c143180c5b34b8cfa33c41433604695365443505bc6b90a6975104f813c050576f30f576e11e02ea019c06300f4c563ebd743322404653d40325d10c5338a175c44e97203628ca2359cd87206509f399416505fcbcf3698c9d33b9752354d733465cd7d5a1571e, 0x5d08c98,
  0x4364264e4f3ebd77235f4ca2359d685361c819427ce65059573305fcbcf30657715d4971e, 0xc4004e90993194faf09dd773063c16a3288d6739941655ccc17f2f3ce393065752465cd7d5a151865dc571e, 0xef19b4678,
  0x3468d60, 0x10b18c462e32c8d375dd8dae5dd414910d8d843604d0c34b8cdd33cc9c132f4cf134fce1e5c691df38f4a1535d8d953ebc6924208139049cc0b361c819427ce65059417f2f3cda63274cee354d73327bce3930657715d4919735f571e3288d675a15774, 0x43504e9099393cc6e3ebc2775ddd77438e4c195dc519735f4ca2359d685361c819427d71e39941655ccc17f2f3d752,
  0x16f90a5ccfa318174e05a8e283ebd4f5361c819427c04642ec03d32240323288d6744e97162d556f85de017f0594da63274cee354d7332f3d75235f5685314d71e, 0xca86e01b482e81a4c2871c3163c05bd6f933e8f68302cd7d3288d67, 0x16f933e816f318029a5d4413c5de977942ec03d3ebcc8953d40325d10c5338a0c1935f513a5c80d8a3288d67361c819427d71e39940105c58b555be017f0594da63274cee354d7332f3d7525a15778,
  0x558c411a58697052814d1a5469049d4c98, 0x335cacc3353d4faf5df0c3b063c16a35f513a361c819427c0105c58b555be017f0594bcf5de163c58f4ce3358577b34557205c78d8a3288d675a14da63274cee354d7333995752, 0x34a0d79335ca4033d0a423104a4404bcfc1,
  0xaccd133258d400b94d650190d5c30a46e00bb0634043410b35f57203628ca2359c139, 0x13b18bc62e, 0xca86e01b482e8193577f5c80d8a3288d67,
  0xca8c4d1b482e831042765e04ca12f0165000c913a58f4c3b5e00cb234dd7762704dae5dd4cf33610d0c3374d3f27bcd8134b8cf13654cd632f4e1e5df8d761a4813938e4c6c05bd6f93da00105c58b555be01655de017f2f3cc98361c819427d63c338cd615decd155c80d8a3288d673698c9d33b8d535ccce655d4971e302cd7d5a1577d, 0x2e33104c7a30582765940c3308f17825e00cb236b8d3736117755dd8d0c3604cd633cc9c132f4cdd34b8e1e34fccf15df813927bce3931b016f5be4d763654f681a48c0b35f513a361c819427c0105c58b555be017f0594bcf5de163c58f4ce33584d155c8171e3628ca2359d6853698c9d33b8d535ccce655d4977d326177b, 0x9d8c4142ec13c09dd78335f571e00417162d556f805fc1653698c9d33b8d535cccbcf5d496855de177b,
  0x17cc4631e8c16594003300f4c33427d13a00417162d556f805fc1652f3d77858f4ce3358577b34557205c78d8a3288d675a14da63274cee354d7333995752, 0x5e10faf53d578505fc1652f3d75244e8d872065733427d71e, 0xc2b04a11b24908bcc1158d87206509f5c78ee44b4d7331cb978635f4ca2359d685,
  0xee18a86323358cbd, 0x200411507a53cf579136d5e201771b10cfb04a0129358c6953050d470514135050c282452c733004400f44e816705a8ee4365cd68334d7192de8d87206509f5c78d4e4b4d7331cb978635f4ca2359d685, 0x4a0c2b5ae573f05dd787115978935f416705a8ee432246fe35a0cd35c64b7a361c819427cd4e4b4d73300c8c5344e97205c78d8a3288d675a15786,
  0x6390ad02a7, 0x1e918e462b36b0cbb344578b3564c14193c1433314ca145a8cbd, 0x1e445f53cf579136d459578c30e4cfe32ccd5b33ecd0f351ccea46c8c4758d816a41506fe5c80d8a358ccfa1a4cd68334d7192de8d4e4b4cd87206416738a0d8536ecc960c5d1dc00c8c5344e909f5c797333b9178635f4ca2359d685,
  0x80104541e94f3d5e44db578833ecd4704d517d452c011003d78d5d283220b5c2ed25206c42f00128358c72d05e0bed45e06bd1a4c29a5d4413e04f01415e2816705a8ee4365d0541c08d7d32246fe35a0cd35c64b7a361c819427cd4e4b4d73300c8c5344e97205c78d8a3288d675a15786, 0xe2e05c41905e386fe35a0cd35c64d7d5c80d8a3538b7a361c819427cee44b4d7865cccca2359d68500c8c5344e971e, 0x1775d184565b1800f31782820a682975d34c923f641655e3cc891c08032314ce2835f513a361c819427d71e4b4cca2359c16a3b917865a15733,
  0xd2e3870c8f33c4fd90594d361a490bb050cfac360469737c072e35f4a831a552755748ce33584d155c80d8a4b4cca2359c167326016a3b917865a14d872065733427d71e, 0xffb42ecb3a35580331a4cc6c1c0813c09dd79149d55d2338cc983584d7d44e8d155c80d8a361c819427d71e4b4cca2359c1673b917865a15733, 0xa1b286400f285cff9477c4563c5cd2405dd5d236dccf949d4cbc33c4d2234b8d6e2f7cd813f6472e059428e2f80d36322470209fcd4100c9790314ce285e48a833554d7d44e8d87206509f5c792d33288d67059c16a3b917865a15733,
  0xbc0c3c2f00ca2359d685, 0xc891b21158d7d3288d67, 0x10103e6019005cc17735f4ca2359cee4,
  0x2a98f5f2aa000f3fe4f173f797965e557942a90ce62f7cced3f6472e348c1650a38be032247023504032314ce2835f513a3630d87206509f5c792d33288d67059c16a3b917865a157333ebd793, 0xbcc46c8c2b115800f1bf872e404016a35f55d2393c50335a0cd35c64b7a35392d353d513a3ea0ce335857973454faf5e4cd87206509f059cee45e197335c8171e3628ca2359d685, 0x32580580b8831758911805874bcc30ac45642e40335e60bed140cd68334d099393d4f55c6513a3538b7a059c72e4040faf5e4cfa805a8ee435f55d2338cd615e5cd155c80d8a4b4cca2359d685361c8195ccd09f5c79786,
  0xf9d5e58173323cc6c3f5cfd905957994040d7d3538d87206509f059c16a3ebd79357492d35cccfa8338cd615e5cd155c80d8a3288d673b917865a1571e, 0x34ecd19344cf0035011653570c5a125c29a00f46fe1c04fa204c579a465cd723594daa0194bc00b89180325805858915bd0508c4033e8bf70c5d61d2f30bed45cc45635f563c140cd68334d7192de8d4e059d4f544e903157492d3361c819427cfaf5e4c16a5cccfa8338cd615e5cd155c80d8a3288d673b917865a1571e, 0x34ecd19344cf0035015e43570e09125cc3300cd79b56f42e20bbc1423100cfa3258bf7019405836a8d650c5cd722f01636589118058751732f3045635f415504c579a40c55d205a8bed140d4f544e8fa83ebd79358f0d68334d7192de8d87206509f35392d3059cee45e19733338cd615e5cd155c8171e3628ca2359d685,
  0xc5a004429a1bf87011c09720362816a3b90fa23ebd79335f579a35a0cd35c64b7a361c819427d71e35392d35e197333288d675a1579c
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkBlock database 5981 hints47 = true := by
  decide +kernel

private def hints48 : List Nat := [
  0xc5cbf758751732ea51a833e8282310072d09e15bd42e40335e7579c2fb563c140cd68334d03153d571944e8d4e2de8d87206509f059c16a3ebd79357492d35cccfa8338cd615e5cd155c80d8a3288d673b917865a1571e, 0xa38c8f31b0fd9059579e5e68faf5e4cee45e18d872065733427d71e35f5685, 0x67125cbc00cc4339,
  0x2821a406950ba56242f0005c0ca11a346017a03260c53010c188593d62858e164b58dc16905fd15c5e7d09f5c80d8a465cd7d00f518a3288d675a1513a, 0x6c005dc1374618c0c333cc923334e3d05acd3105d01765860b502f3cd7d457179f427d7203628ca2359d685, 0x158320443609f4d7d3288d67,
  0x31e83285d644165d6805b3378cf332f56365878e1d017c3095c6918c32046a3477cc1a0a0827804b8a1535d814a063c6911a606965e8d1805e80c3300cd7a144e963758a0e3d592cc15062163858617203628ca2359d09f05fcc98314d64f05a515c5e7d19735f5685, 0x16495e917a2457179f359109f, 0x15d18e477031d0cf509f,
  0x11960c6c3310cd0c2f5e98c1a50c10bb00f564f3018c53137cd7d44e9637586018858e004231917203628ca2359d68558a0169427d15c5e7c17f, 0x1363104c14420027642ec010, 0x11960c6c3310cd0c2f5e98c115ea018f35f56855e7d6f8,
  0x698413c1363104c1409d90bb0040c1a5ea543035f5637592418858e0042319162832617a75be161805a57203628ca2359d685427d15c5e7c17f, 0x698413c1363104c1409d8c330040c115cad64f5ea8c985e9c0423191637592562806216385be161805a57203628ca2359d685427d15c5e7c17f, 0x31d3fb0c9639543280cf172a3044c1a00417a030cc03500c80335ead6f8586162858e163705a417f35f515c5e7d09f44e97203628ca2359d685,
  0xa08c5e322400f04e80325d34c0c314cccf3998d873248ccd58f081905acd3105d01765860b502f3d7ac5e9572044e909f35f4d8a3288d675a1515c5e7cd64, 0x57589161d2fc4bf72f00328468d7a000f563e58dd638592c02e593c023009cc69444918a35f4ca2359d6854570d5d05a579f, 0xc2b09b013f2f54bb035f4ca2359d685457179f,
  0x118c0c34305320443609e06951a40e1b2e3c1885ebd03b00796f332602732f1c020593402505a4d7d09c8d15338cd612f0ccac35e8ca2359d68535b4c354d057ae05fd15c5e7cd5d, 0xd2118c4664d7d5a1579f, 0xbb1320426c35f4ca2359d685,
  0x3718c3a37281e939682783204c140c1413f30ad7b25ec4bb20621632462c1625ec02723454ce32f1c2733260d6100780202f0cc3559356f332b13410094d7a5eb816905fcd7d3288d675a1515c5e7cd5d35b57ad, 0x58f002e009cc69444918a3288d675a1515c5e7cd5d, 0x16b5ac55d232486c004e813b320443609b17b43030ccf3334e3d34c417405d8b502f3d7b335f4ca2359d685457179f35917ad,
  0x1745be16cb319002e593cda131a51123354ca2359d6854570d5d34a8d7b05a579f, 0x2421f547d651e01391a442661a8014004fcbb03260272, 0x696063c15830694780040e5f3da015b09e06951a40e1b4f04c152e3c1885edcc605be103b0588d7d5bcd64d0094169326027309c8d15338cd612f0ccac35e8ca2359d68535b4c354d057b65ed417f457179f35757ad,
  0x40c1a310415f050066d1a802360998623396823008f423c326027309c8d15338cd61, 0x14c9413c26c, 0x19941ea08dcdc63968c3a35f4d15338cd61,
  0x67908d9474187547309e0266, 0x1af814005f0c141c680105eecc3a5ef17ba5ee54b65edcc605be0d7d593416900cd6f30094c9809cc2723454ce33584bc332b0d7a3288d675a14d6d30d53415ed97b505fd15c5e7cd5d5eb57b8, 0x19bc23008f423c,
  0x14c904e026c, 0xdca07a4d123050e8e5efd7be05014b62f346be40ec1762d417bd05a56f30094c9809cc2723454ce33584bc332b0d7a3288d675a14d6d30d53415ed97b505fd15c5e7cd5d5eb57b8, 0x18e40f307a866a1994cd633ccd2932f4e5f09e06904f04bc332b0d7a3288d675a14d6d30d5341457179f3574c1531816f8,
  0x189c110046013f1a0462318946c408f423c413d7ba, 0x10e1a0463908c023d51cd7bc09e02665eed7c252d97c1386cc155be0b8f06201745f017b809c8d15338c2733260d612f0cc3559356f332b13410094d7a5ed816905fcca2359d685457179f3574d6d5eb57b5, 0x163c00b8da131a51123354ca2359d685457179f,
  0x5ac4f9858f8c8738a0ca2359d6854570d5d05d81742f3d79f, 0x2721af4d1509ccce32f0cd615f1416b324813a3204cac09b0d7a5f10c0c333cccd34c417405d8b502f3d7c35ed4d2a35ecd6d35757ad35f4ca2359d6855e7cd64, 0x306818f00406963da015b0a596f93254c9806216f8314d7a458e1618540164b58a164958dd72044e909f3628169320509905fd15c5e7d7c635f4ca2359d685,
  0x17b1462c01e00b8c355bcce3838c9341009564905884365eb8f7c35f4ca2359d68505a509905fd15c5e7d7c635757c7, 0x14c81a8014b0998e5a08f423c532509958a002500b8d15338cd612f0ccac35e8ca2359d68535b4c354d0515c5e7cd5d, 0x30e97bc00414af04c8f6804e815b5f254b605897b732050995f18d7d5bcd6280094169326027309c8d15338cd612f0ccac35e8ca2359d68535b4c354d057b65f2017f457179f35757c7,
  0x14b1a9c6aa5efd7be52d81621af8bcd40ec1762d417ca5f181695bcc025326027309c8d15338cd612f0ccac35e8ca2359d68535b4c354d057b65f2017f457179f35757c7, 0x51e13c1397ce4f3204d7d2f0ccac35e8ca2359cd6d, 0xe5a052c23d1b114c9,
  0x5ef17bb52bc13204e815b5f354b605897cc386cc152e3c18805d17cb09c8d15338c2733260d612f0cc3558a16f332b13410094d7a5ed97c835b4d5d5f1cc81426416905fcd7d3288d675a1515c5e7d7c6, 0x312cf64004000f3f5d18606417944264ef23204ff904f4f1701086903224e28361cd613d4881905acce309fcd4100c963c5860d15323d72044e909f35f4d8a3288d675a1515c05d81742f3d79f, 0xdbb33a8d0f5d28416311c2e925203251a4cded057413b38c962710d819009e8d41362161f58a8c3538a0d7d3288d675a1515c00957c434a8d7b05d81745e7cd5d,
  0x10d814638c86be5ec4272009cd1500b82732f64ce32f0cbba35857d035f4ca2359d6854570d6d32b0d7a5f10d2a35ec17605d0bcf5e7cd5d, 0x23188c4339ccda2320cfd36a4d6b003cd8858f8c8730d4e283288d675a1515c5e7cd5d, 0x2661a9c6a15efc1401af967809c94b6058019331d96c2345427339997be2f64032338cbc32ee8c9835857d25f44cac35e97c434a8d7b35b4d5d5f3cccf3334d3105d01762d40bcf5f397c63288d675a1515c5e7cd64,
  0xc53593c277465d7ac35f568538c016905fd7d3457179f, 0x47063a18e41ea1994cf334a4cbd, 0x2421f547d6,
  0x2421fec7f5, 0x5f5563409b0cde2f557d637a4bb035f4ca2359c13e38c0c9805d817c5d457d709986a03454ce33584c354d0417f3574e3859341695a156f300957ae5f5013c05057d3457179f, 0x24219e06690d14e091bc071a311411a07a866508dcd120200e5a5ec4bb2462d63205897d8099817c05d86a05d4414104f013e5f4c03300796f33260bc70080d7d3454ce33584c354d0417f3574e3859340255eb915c05a579f5f51685,
  0xba938a963337cce5f09e02661ae4162386d18b3054b8f06201745f64c980078e3830d564d5bcd34100957ae35f4ca2359d685457014104f013e5f4c17f05a579f35757d4, 0x4071a31141ea19942373448e5a33787365f5d6f8099817c05d86a05d4414104f013e5f4d64d05a40335bcc0253260d15338cd612f0cc354d0515c5e7cd5d3288d675a14d6d32b0d7a5ed97da05fd7d4, 0x397c1625e206c304e41581a8c27809986b93180e1b30556f82e3c18805d17db2f0cc9830d564d5bcccac4d0402535e97b65f68d6d35757d438c016905fcca2359d685457179f050413c04f97d3,
  0x5d4417405d8bcf5f717d3457179f
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkBlock database 6045 hints48 = true := by
  decide +kernel

private def hints49 : List Nat := [
  0xc353620d7e, 0x5c8147658e16375f78d8a3288d675a1515c05a579f, 0x118c00783050c34ca62f1ce7400b8d6d38e109f3620d7e59244363df0d7d3288d675a1509938c0169457179f,
  0x16385c8109f3628ca2359d685457179f, 0xb503068bcd057c69a05893b649197b65f8417c052814b3f48bf835a80105f817df04c815b04e8f683098e3005a4c40426417f457179f3ebcca2359d7dd35f5685, 0x282300cc06,
  0xc950a5950059356375c8113a427cd8a3288d675a1515c05a579f, 0x170a49197b65f917e3057cc1a2fe0d6a5be001030ac154386cc0e1a74b8f06201745f88f6804e81323098c4038c109905a417f35f4ca2359d685457179f3ebd7dd, 0x1904264ef23100f174628d4100c963c38a1186314d72044e8d8a3288d675a1515c5e7cfaf,
  0x6270418105196c1500788bab36a53852320cd223187d5339cdcb009c14b336815b04c918b31accfd3098c400640d6b09e8d414d0562a58f8c875aa8c3538a17b435757e63288d675a1515c3ebc17605d0bcf5e7d7de, 0xc4b3d9028e00410b9003d0bb05117943bc8c363100f171a40c890108f5209fcd4100c963c38a0c535c8113a35f4d8a3288d675a1515c3ebc17605d016b5e7cd8720657de, 0xc695f48d5d5fa17e7361c8195f78ca2359d68505d8bcf05ad79f,
  0x58f0edc5c80d7d3628ca2359d685457017605d179f, 0x2ee8cac2f64d7a5ed0d6d5fa8ca2359d68505d81742f3d79f, 0xce358f0d15,
  0xbd931a8ca635b4d5d349972000b0d9e5fb0d615fa416b35f4d8a3288d675a1515c05d81742f3d79f, 0x19058a9628589ce285f78ca2359d685457179f, 0x5a8cbd32f5d7b135f5685,
  0x1591a80c261a6c27e09e02662fe0f985fbcbd65abcc765ac402e35ac03200cc03a2f657ec2f0cbba35857ee32b16aa0094d7a5f10d2a35ecd6d35757e15fb4ccf3334d3105d01762d40bcf5f957dd3288d675a1515c5e7cd64, 0x1b00f9604dcc923030d7d5a1417b05d0ccf33341762f3c17a5e7cd4a5fc0d64, 0x69404ec13f30ad1b20c897943204f1735057f14618d7d333cccd3528d645d44c5338a163c05d915c32257365c80d8a05d0bcf05e979f05ed7f044e8ca2359d685,
  0x1b00fac04dcc923030d7d5a1417b05d0ccf33341762f3c17a5e7cd4a5fc0d64, 0xf173fe4d415fccf985fc8c895cd963c38a0c535c8113a35f4d8a3288d675a1417b5d4417405d8bcf05e97f0457179f, 0x1a5013b04fc43609e8d415fc4010321cc3531a4e2835757f4361c8195f78d7d3288d675a14c54333cccd3528d6405ed75105d01762f3c17a5fc115c05ad79f,
  0xc6a2f64d5d396d72000b0f985fb17eb35857f505acd7d3628ca2359d685457017b05d81742f3c17a5fc179f, 0x163a4630ded00400273c88c8758e162730d4e285f78d7d3288d675a1515c3150ccf3334d4a359017b00957c434a8d7b05d8d5d5f841742f3c17a5fc179f, 0xe3210d97b135f4ca2359d685,
  0x23d5324e5a52d97f804c826632046a105181401af41601af96af09c903b00b827335ac03300e8bd95fb0bc32ee8c9835857f732b0d7a5f10d2a35ecd6d35757e15fd975135f4ca2359d685457017b05d81742f3c17a5fc179f, 0x78864a1a20cde3314ca1, 0x19001e20ab824b19707d75fe8dc930bc2ef015cd5c343cd4033a9636344c2f036ec05c35951dc5d28416311d1b10c889480c94fd700417940518c363100f17322427f350573658f0e28314d72044e8d7d3628ca2359d68545701743150ccf33341762f3d79f3528d6405e817b5fc0faf5fe57de,
  0x118188865d196c1e407a414a05407d81a5015b3098c40350569009e8c8730d4c6938a0d5d5fecd8720657de3288d675a141743150ccf33341762f3cd4a359017a05ed7f03ebd7f905ad79f, 0xc6a2f64d5d396d72000b0f985fb17eb35857fc05acd7d3628ca2359d685457017b05d81742f3c17a5fc179f, 0x5646a0309869b09f82780998bf83e617ef2f596af31d8d6b00c80332f64bc33298cac34996aa35e802700b0d9e5f117ec34a8d6135ecd6d35757f75f857fd5fe4ccf333417405d8bcf05ec17a35297f03590ca2359d685457179f,
  0x30ac13704ec6c03248d7d05a416b5d441744b4d7fe3288d675a14168457179f, 0x3e597ff3248d7d05a416b5d441744b4d7fe3288d675a14168457179f, 0x1a5013b04fcc2b46c83225e50c813c5cd41600017746b0d7d361c8195f7975138a163c5c80d8a05d12d305a115c1c04032314d13a3288d675a1416b5e7d7fe,
  0xc5e0a08297, 0x3c5cff93504c92600800f60046fe1c0403258f0e28314d72044e8d7d362816905acd8720657de5d441744b4d7fe3288d675a14168457179f, 0x4ec4361a3427a350580005dc45535f416b5d441744b4d7fe3288d675a14168457179f,
  0x56cc4b320468e395827a350574d3f64c2c004000f5f49804321cc3531a4e2835758035d44d7d457016905ac16805d12d35ff8ca2359d6855e7cd8720657de, 0x193024e092c1e21f5c65c5fe8dc93150b3a33c8cd0337cf660bbcd0f33a963636ec05c5d28416311c32225203255e5014630d8c403c5c6fe1c0428e350573658f027f38a1197314d72044e8d7d362915c353816905a0174361c8195f78faf6014177115416b5e7d2d35ff8ca2359d685, 0x162a0640f5d1a58416311c154056c32510d8c4040d468e37b427a3504f220094c3538a17b4357580605dc45535f515c05ac16805d12d35ff8ca2359d6855e7cd8720657de3ebd805,
  0x30d800f3c5c6fe1c04d4100c963c09fce28314d72044e8d8a457016b05a01744b4d7fe3288d675a1579f361c8195f78faf6015807, 0x3da0c4040d468e004027a3504c8730d4c6938a0d5d60218073ebd805361c8195f78d7d05ac1744b4d7fe3288d675a1579f, 0xbd9329870135b4d26009d72036797ec358580905d12d305a016b05a4d8a3288d675a1515c5e7d7fe,
  0x58e918c37b4f983c881842f3d7ee5934027321c02558e162730d4e284fb57de35f4ca2359d685457179f5ff8d5d347cd5f5f8580a, 0x17b6060d55e38e0bcf3191638336c176062c02e00b0cd55f111123288d675a1515c5e7d7fe3574d2a35ed7e1602980b, 0x103b0580455302979f5ff8bc332b0d7a6030ca2359d68535b57e1602980b,
  0x3728e3207a4d12312cc2b39697b22ec96322f1c1620638d7d35740323a3cce93460d8635c0bba5ff8c985ec580d009c02e5d44e6605006be457179f09c8d15338cd6109ccbc332b0d7a6030ca2359d68535b57e1602980b, 0x1465fe06bd60386be5d4515c5e7c02e009c27309c8d15338cbc332b0d7a6030ca2359d68535b57e16028d61602d80d, 0x2ec96323968ba93984c4e2f3c176062d80f5ec580d457179f357403200b80273a3cce93460d8635c0bba5ff8c9809cc2723454ce32f0ccac35e980c3288d675a14d6d5f8580a358580b,
  0x1030e8c1404d01461ca945105001621af9751063903b05d8bd93028d7d457179f00940273a3cce93460d8635c0bba5ff827309c8d15338cbc332b0d7a6030ca2359d68535b57e16028d61602d810, 0x10312cc3a, 0x23d5efce5a,
  0x313816005914b6604d81205006be399975135f515c5e7ce8f33a4d183618d702ee97fe326027309c8d15338cbc332b0d7a6030ca2359d68535b57e16028d61602d810, 0xe3339681723984c4e05d9814604427209ccc985e7ce8f33a4d183618d702ee97fe3454ce32f0ccac35e980c3288d675a14d6d5f8580a358580b, 0xf7c060c16206384555facd7d3288d675a1515c5e7d7fe602980b3ebd815,
  0x62009e411b31006211888305055012a30ace302f1c18e35f515c5e7cd5d00c8faf4ff93e42fe0e8f33a4d183618d702ee97fe5aa98155ec5816009cd15338cd6100b8bc332b0d7a6030ca2359d68535b57e1602980b, 0x17ef2f5817231d98176058d5d00c8bba00b80273454ce32f0ccac35e8ca2359d68535b4d61602d6aa60557e1602980c, 0x14881a40183058802e583181238c018e3ebd15c5e7d6aa60558183a3cce93460d8635c0bba5ff8d15338cd6135f4bc332b0d7a6030d6d5f8580a602cca2359d685,
  0x8c4635199823737186205595819521560c6048e300638d7d457179f3ebd3fe4f90bf83a3cce93460d8635c0bba5ff8d15338cbc332b0d7a3288d675a14d6d358580b5aa981560317e16029818, 0xf985ac4bf85aa98153a3cce93460d8635c0bba5ff8d15338cbc332b0d7a6030ca2359d68535b57e16028d61602d818, 0x5c8e633028176606981b30b000f6060bf85aa98153a3cce93460d15338cd862f0cbba32b0d7a35c180c358580b35b57e13288d675a1579f5ff980a,
  0xc0a062017460717fe5e7cca2359d685
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkBlock database 6109 hints49 = true := by
  decide +kernel

private def hints50 : List Nat := [
  0x366d81d, 0x366981d, 0x35a981f,
  0x176e47bc47813e8c56018c0672d417435d10bcd05a8f523208c3d58f016905fc17e0594d8720657de5c80d8a38a003244e8046314d197607d81e, 0x69301cc3931102dc335ccf447840131b00c02050cd76063c33d35e4c5e303516310d8c2b33e81285f797203628e2800c913a0118c53465d81f607981d, 0x303418f0a1d275,
  0x1a4817b3f256b91b08c25608d8223554e2844e97513d4963c5c80d8a, 0x69504e828730e8ff909fcd41607d81e, 0xba97435d1074231e582400c982558f1720362975138a0c5344e981e,
  0x1a601450640c8130342871a5581e, 0x4e8c3a3178fc9609d8223554f52609563c5c80d8a5d44e28314d13a607d81e, 0xc74c9630683192d402e211e043634c4c293cd4bf2018c0670ba8ccd004d7435d10ccf58c918660a1826361c8195f78d6400c8c5344e98215d44f5258f1720362981e607d81d,
  0x30f416a05ac166607981f, 0x2aa8aa92cf8ce12a9cb3d2ab8aa42cecaaf3398cf23034ced3340cfa3504d23337d6b93208c1d004c17905b0dc10600e6560a58213538d8c60a8d8720657de314ce2844e981f607981d, 0xd2330f4ced059c1683520d8c607d81e,
  0xc8738a181f, 0xc800c8833d, 0x3bfccce0b5cd663464d3b3954d160160daa343d74a2520d8f33a8c8036ecd720c751a3477118060b8c8230f565005a416530491ac00c8c5344e982b357582d60b0d8720657de607d81e,
  0x154c44475982e0c8833d5f7981f, 0x13c3e546bd1b08fc1300981e, 0x100660c4e0c004d63601711a346018300640c0905e582860bc17746b0c12011803260ad197314d13a357582d60b0d8720657de60a981e607d81d,
  0x5ae41790600e65, 0x18f5ae4c09115981e, 0xfb93ef818f46b017100c8c4e30f850305e416960d18335fb182c361d18509dc8193b711975c8113a427d82a3628d613261832607981f,
  0x399815d4b1cc8a34ac02c35e0d5d347cd5f607d81e, 0xc1d5ae416105b017e0600e655fb18363584c9860c9835, 0x574c7639980324b1ce3b34ac02c35e0d5d347cd5f607d81d,
  0x17939957ec60e016960dcd6160c9835, 0x58fc16100b0cee3228c9d60b016705a0da660e4d5360c8d5d60d581e, 0x2fc813704f00131a5469358d527560d0e66063c1643024456326181e607d81d,
  0x3ef8fb9063c27705c415f46b0c6a3138c3e4918179338d7ec345583805a583b60a8d613261832357583560e981e607d820, 0x302416705a183c60e981e, 0x341ccb136086951af81433eb01403f05751607d81e,
  0xd375dd8cb22708dae270c68319f01e6079c7fb2880cca2878cde32f4a1c497c2822868a1813e8c562858da42d451df3450b543490cec2d58cf93530c411a4c13b04a0742063c74760f8d5e2fc8b59004cbcd34f04581cccc8230f56522d6c17f059582a3554d67328983d44e8046314d1975d4582c361c8195f7981f607581e, 0x1e71fe8803328525f0a0981d, 0x39742f60ba981f,
  0x3954056016d1a20c691dc4601841610013b04a0742063cc023f0401330944581cccbe030f4d4a3334ccf3238c1d60fd75160a8d67328983d60b0d8720657de359119700c8c5344e981f607981d, 0xc1d05b017e, 0x1187011818f13e87472d4583e2d50d5e2d58bf22d640132f34d3c116073353d4bc52d6c17f059582a5d4563f215ccd4215485221448502130cdb3354d2a35ed63c35e0d2b347cd5f00c8c35321cd5d610984360b0d8720657de359cca260f581e607d81d,
  0x5f12311a20c7431a, 0x47401602e901ecc47318584561040431d09187063d275309544d1ccd4f53528ccd333c16d3075844215ccd421548522144850213163c58fccdb35e0cd534ac03234a8d1f321cc3535ecd5f35758423591751610cd67328983d60b0d8720657de607981f, 0xfc13008c25,
  0x31793c109fcd41607d81e, 0xe550b70319607d81e, 0xc850c6806e11d561e018c06747591dc6124c9e353ccef341cdb009f8d823178d2432c412736257de3578032314d13a607d81e,
  0x79c7fa200d81d, 0x79c7d61f68ca1612c1361a6181d, 0x683045811120107fa3378ca1,
  0x1474043466019741e71f5981d, 0x11a20b9c31a4601841613584e2860a16477cd2404e0282052984c31793c1612818f3238032010d197461584733e4c256120c5344e8bf2004c4583528ccd333cd6405b4c1d5d4584360a982c361c8195f781696118d67328983d355581f607981d, 0x13a5be4127,
  0xc0d09fd84f314d13a31798502fc80131160d4a3334ccf359016d3074169611982a5d45843359cca260f582c361c8195f7981e607d81d, 0xc8b37b02e9311cc616115841613584e2860a16477cd2404e014a09c418f33e4d7861318473094d2b6120032347cc8730d4d425974d5f357585131798502fc80131160d4a3334ccf05b4c8e30741696119751610cd6460a8d55359cca260f582c361c8195f7981e607d81d, 0x1a601350a0812847011891d0818f1d1d83e3578bf2004c733116175130f581e607d81d,
  0x1a4c073954c800b70317607d81e, 0x13e803d0c891e147591dc6150c9e353ccef09f95024cb8cf9110982a3554d8720657de00c8c5344e8043465d18536c0129063c7423544c2b04a181e, 0x7cb03c03d40f5467c5d8c1e6079d16b3314cde328581d,
  0x19541e6078536d, 0x170c29591048c018c2ec6158c8060b833d00c80133f0403a44e981d, 0x3364daa32ccd1933f8d3b246ce552474064607d81e,
  0x213186c7ce0f503d55d8c1e745accc559118593200d8535c82d60c7031d4771180616003a00c913a04a41281c68043465d185004c18f3130fc1359cca23284cde607581e, 0xee05cb1f3820e08643d5, 0x5be03b03b20ee07ca1f2185b,
  0x32d4d0832689d1350c9d3363585c36b8cb234dcca00430d600938d741fc8801079cd6c45accc560a8c4c359cca232f4ca1607d81d
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkBlock database 6173 hints50 = true := by
  decide +kernel

private def hints51 : List Nat := [
  0x7cb0f503d5, 0x327c569150c1c908347c0617805d468963039540f40b7064f18c003232f4ca1337831c607d81e, 0xcb53420c9a2744d43274cd8d35b181f,
  0x3b056b185c1ca1f2985e03d185c6180ca00430d741fc880109281e7090985f591185d61642ec3200d8535c82d60c7031d477118060c04f56168cde3284cbd615cc4c36f471a32b8281050cfac3f04747004d85533d5850354418f30ac74204a01293209178614d1fd30f4ed800c8c5344e985260b0d8720657de60a8043465d185359cca260f4733059581d607d81e, 0xcf9349069304ed1df1d08a164908a181a3d8611cccd5560f582c361c8195f7985230f4165607981f, 0xc7164430a4063019c33d,
  0x18595910d8535c831c0c751dc46018630b5d0726174cde615c71a60a985200c8c5344e8043465d18505951fd063c73a004c44204a069360b0d8720657de359cca260f581d607d81e, 0x61656443614d720c751dc460032360c02d713d507200f40415f78032314d13a010d1974614d67328981e, 0x36a8d19343cd3b3658cea3954dbb0bb51a23200d720b9c2d60c751dc460183013d42825f78032314d13a607d81e,
  0x619186560a98521ce81281a4d82c361c8195f78d67328983d, 0xcea343cdbb36a91a2346405634ecd9639542ed3200d720b5831d477118060c04f501018676198d8134b8cf11ce8d9504a072f1a4d85004f813c050504e392986245e185347f4ed83208c3d059582a60b0d8720657de6148032314d13a010d1974614d67328983d607d81e, 0x7c0802200d81d,
  0x7806575790252328586904dcd241d1c18f33e4fc130ac74230941283504d8935541713074d67328981e, 0x13a30e8c5e0a09189063d2753f1cc2505c4c1d607d81e, 0x30e984809fd86b61a803205c4c1d359cca2607d81e,
  0x1af428e04f813c, 0x30ac12704a181e, 0x1189010018413ed2750a1cc3d607981f,
  0x30ac13704ec6951a4d86f61b8c0b61b186d61a00324615197314d13a60a8d67328983d60b0d8720657de614981e, 0x30ac128350981e, 0xcf91a4cd2404ed1df1d08a164908a181a3d8711cccd55607981f,
  0x3508c701a4c13e04f187253d51fd0594d67328983d60b0d8720657de13ecd7834acd1f357c03230d4c873575870614981f, 0xfb9063d86b461d87161b01713074d6732884fb35e0d2b347cd5f3574032607981f, 0xd41309469304f813c61d1873321cc35357587060a8d67328983d60b0d8720657de614981f,
  0x183046244f500f51e147718493278d4f341ccef3608cb1459cd2436c0d5e35b8cf93178c2b3094c0d61b81283504d8960a8d55307416960b0d8720657de00c8c5344e8043465d185607d81e, 0x185030e8c5e607d81e, 0x63d1893ef42823f04fc7309427f61dc1713074032607981f,
  0x5dd8474624013010163313ec2873094c0d30a181d, 0x4624177010069413ecdb70a1c15132f0695348813a35b8c3a317827f61e417930a187861d986d00c9185465cc5344e982a359cca260f582c361c8195f7985205a5875607d81e, 0x187861c44fb35e0d2b347cd5f3574032,
  0x3504c251a4c13e04f187b, 0x187c321cc35357587a05a5875614982c361c8195f7982a359cca260f581f, 0x11853b7181e,
  0x9dc71b4121872063c01305f91a758d563c60d8e6660b0c3d05701690594c9861f987d359cca260f581e607581f, 0x5fb184360e0d61, 0x2064d88361cc7660b0167,
  0xfb909dd84731f0190063c01361f04fb469d635140d2460578ce35fb0d156200c1d60e188161fcd5d61f8c98358587d359cca260f582a607981f6075820, 0x18503128c2a, 0x33e8c402fdc1420c755bd305903145cc18f373017e3288f62359cc534b3cbe0620c1713208c3d05a416560a988244e919760b0d87206509f607d81e,
  0xc4a33e8d41, 0x6950a1cfa804e8c4a406cc2a, 0x3ea1877609427f0a3988644e9885,
  0x7c07d81f68ca161a4c0205dcfc1461869505b413a312901b30a981d, 0xeb205e55d258f0bf8609427f0a3988830a1887621572060b4d8a60a988244e919760b0d87206509f6210c53607981f, 0x61dc27f0a39883,
  0xd673074ca205b5889621188a314d82c361c819427d19744e988260a981e, 0x6950a1c13a3128c2a, 0x18250a3988c58f01793b918876215720304982d3628ca2359c032314d13a,
  0x18250a3988c621582d, 0x49cc4a30a8d41, 0x1a5c17905e028a3f058793094c28,
  0x1a50177299918932e804033004fb336012f0a1c15135a4695395813a29a0c5e2fe027f0a39890623d88e30a01713075185623588b6228032314d82a620913a465d82c361c819427d884607d81e, 0x3ac8bdf622016d30241795748c283ea188a5778ca2140cd675fb002c3b7187e3585891621182c361c819465d13a427d82a620981e, 0xc1d05b417f,
  0x39e019013ed893, 0x185030d8bf809fd8836250d7860b0d2b359cd8700c8ca22064c8730d582d5f7982a6208d5d347cd5f624981f, 0x1f01f607da5a40180370416d05fd81d,
  0x19013ed1ac62597ec00b0c6a4918ca25afcd673575892358501b3f0469504e8c2a312988260a8d872064d8857798956079820, 0x189409b139b3959893625d01b30a982a6208d5d62495de6254d872064d88, 0xeb2064188a2f7cdcc5888179004c1803994dc105b10a0362181e607d81d,
  0x3ee4190063cc5846b18995fb028e00b0c6a4918ca25afcd6760a9882357589235855de6254d872064d88626181e607d820, 0xc8e3b34ac02c35e181d, 0xc1d40453120558fc53ee4fce063c01362504fb469d6354919843338d7ec345589b6269898361c8195778d8860a98823574d1f357d8923585895607d81e6075820,
  0x34a4e9319bd47305ecce91a50d1809b4d863a4826c35c0d1538ed198338c02e5a2c17f05b4d5d6248d616270ca2359d8833f0412f1a5413a30a982a40358953129882607581e
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkBlock database 6237 hints51 = true := by
  decide +kernel

private def hints52 : List Nat := [
  0x6316b446b0ce309b0d15395939b62758834034c2a60a98826248d61625589c3288d67, 0x16b405f8ce35fb0d15, 0x4e14236338065b1974e920508e1456f412435092c734acd78347cd5f607581f,
  0xc4009b1850, 0x69605ed60c05593b61a4cc2b09f814b05082662fe18a160a98824b1cce93460d8638ec02c3574d7034acd78627d89c3585895347cd5f624981e607d81d, 0x18b0cf332f412f532469509b026d3da0bf23fe57be0c1017b5c0ce54308001358c8179461c19031d8c3e05fc16d62898a000cd2c738ecd2b00b0d78627d82a6208d5d347cd5f6248d61625589c3288d67627981e607d81d,
  0x11ab2138dc021351a3336cba93354c095ad124605e4ce31cacc785fb0d1505098a056f412a60a98823574d2a35ed89235858956270ca2359d89e628d81f6079820, 0x1031063c18c05a416513ed1ac5ad1246338cd1560a8d5d6248d616255820, 0x1a3427e0508bf838ed39b00b18a562918a362798823575892625589c3288d67607d81d,
  0xc76057415c, 0x32381e705e865b19753b652d027e0508e1456f412462858a2620d893620982a4b1cce93460d8638ec02c35c0d2b35e17ec610d8a6629d89c3574d616254d1f357d892607581f, 0x32381e705e865b19753b652d027e0508e1456f41243509883624d2c733a4d183618e3b00b0d5d35c0d2b35e17ec610cd61347cd5f607581f,
  0x71b063c013461c45830f4169059581e607581f, 0x62c33cccbd524d84e51cc27e099d8771ce83044264e4f5c0ce543080d4a004cccd58c8ccf3970c763238c1d62a98a962a0ce93460d8600cd2c735c0e3b34ac02c35e18835fb1893610cd6460a9882347cd5f358589562998a76270d5d624981e607581f, 0x305c2450af02f54f3ce55579136d0c00e1430acc8c56f4124350918f40c4e4f1c0cba92f15883063c01305a416513ed894469d635140d246338cd1560a9882358589562998a76270d5d62498ab607d81e6075820,
  0x1e7323865b197416552d13b63850d42099868d33a427e09e0d185ba0d864b1cd7038ecd2b00b0d7862b18ab62998a7627182a6208d5d347cd5f6249895607581f, 0x57188160b18ad3575892, 0x60c0c0b458ccfa04a186d60cd82d01191862f7c179399519705f816c139003244e96385c80d8a3288d67427d8ae314d81e,
  0xb88c3230f032246c8032314d13a, 0xcdd34fcd0c04c0d84, 0xccb36d4d1719c4643355024507a41f01a1c7e23314ca132f4295312981d,
  0x67103f410f18a061e07a41f01f6181d, 0x7fe07a413020098b232858b30640f901a5c1390a5413a312988f, 0x6970a5428e31018b462c188f62bcbdf138417946181803994dc105f816c139003260b4c5344e919758e17203628ca2359d09f62b981e,
  0xb94c44324581f, 0x468d62c05f981d, 0x1423128c36310181f,
  0x62e18b60c898b746c4c822f7c1794619833399417e05b04e400c95de44e919758e17203628ca2359d09f62b98b5607981f, 0x4e700cc18f1390dcc37e817e063450362e4edc62d56385c80d8a3288d6762b909f44e981e, 0x1628624d843,
  0x13d1a515e9459d81f, 0x192c1e609086683378cbd, 0x24e1f5c7db62f4146054468f1a5c1393178c3a607981f,
  0xee47d3173c3cb0f247be04e81393178c3a607981f, 0x17942190f8c21662fc681, 0x7e204bc151,
  0x7d30f883e362fc69063041056300db5332cd1703c064139581e609281e70908d54051866862f4cde3284cbd04e81393178c3a62f8ea90a3827f350581d607d81e, 0xcc032e8cd804bcd69, 0x15a519a4d4b0908d101888ca40938d57,
  0x6220928242196d8c4, 0x3ac817005e58c263158bc35b8c3a0a3827f3505847004c18c05c48a713a84e122988a446088a2227c89e2274cbe36295b85c8119413884e462ec032010d87e4d5918562e98ae427d13a465d81e607d81d, 0x588c3e461881c206d678361d8c6427d8ae,
  0x46c58b63208bdf37318b82f7417960cd8b7399416c139111249196385b316bf626d5de36218ae347cd5f60b4ca2359cd5d631d81e607d820, 0xb17ec44498334918c983998d6160b4ca2359cd5d631d820, 0x5f85035fb002e00b0d61,
  0xc522ec8177064ce931a50e921a74fc109986931a4413909b026d406d00d30a8f7c05fc17a05f98ae62e18c933a4d183454ce34b1cd613618e3b35c119863298c860b4d5d631cca2359d81f607981d, 0x6a009f812b56f4d0b403581f, 0x33796321a0465805dc17b3a494731a502673f0469309b026d31bcc2a63258cb6330ce93460d8635c0d15338d2c74660d6138ed8ca632182d3288d6735758c762b981d607d81e,
  0x14b30acbf80b94c8b01f406958d833d395c01338c0c5439701905a8c18f38ecc76357581e607d81d, 0x6813378e9251cd4c9099d7be1a5426c09b416d3da0bf23df0304064c17b5c0ce54308001358c98ce63358cc62b98b8632403333a4d183454ce34b1cd613618e3b35c1198632982d3288d6731d98cb35758c7632181e607d81d, 0x7e608c560c196c6a15d554b4055814b04b427e09e0c7f3a34c0c2fe02e5322c07d01a56365a8c33d3730e5705e40130600e65370416c633cc76632cce93460d15338cd864b1cd7038ed19863298b863258ae358582d3288d6735758c7632181e607d81d,
  0x84e21344e4336c02e00b0cd54448d2a35ed82d3288d67357581f, 0xcf83418d933a3cd152ee96e8338ccac4b1cd7a36418d16340d6160b4ca2359d8ae3574d6d631d81f, 0x5f78d6158e17ec,
  0x73310cc55318581f, 0x63502fd0b94bc7322869305c826d406cc4a30a98933620e666330e3b00812c734acd78347cd5f35757de62ec026634d843631d8ae30fc17a634981e607d81d, 0x14712ec94c9524c13851cc6a0099c69309b4bf24264f7c38c18d5004c45805e989300d0e666330e3b00812c734acd78347cd5f35757de62ec026634d843631d8d262b981e607d81d,
  0x9b584e2fc909938c0d4a004d8833334bb258c8172333ce5c31d8c8e30758d66330e3b39980205f78d884b1d8bb34ac02635e18d3624d84335918ae3574d1f357d8c7634981e607d81d, 0x4f069361c9275326084d336ccd534a8d7b213818f13ecd5d060d1a70634c50338cd615f78d156348d8813918d7634cd7834acd1f357d8c762b981f, 0x4970bd02f50bf828139546a41a7830005581423230bf256f4d0b3509031393d883636118f1c0cc3f385818d2ea4183063c01331411a758d4ce335857de36218d313ec4e46250d1535e0d2b62b8d5d347cd5f631d8d2635d81f607981d,
  0xc8c8730d581f, 0x33e0d063a3cd933454e3b338d6e800b8d6163692c736418d9635d8ae35758c7607581f, 0x3994161,
  0x7b86251a0423d08f17bf04e0bf2004cbb258c817f05e81626330ce93460d8635c0e3b00b97511af82734b1c2726368d2b35e18d363718db62b8d1f357cd5d631d81d607981f
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkBlock database 6301 hints52 = true := by
  decide +kernel

private def hints53 : List Nat := [
  0x3645531540552, 0x3c01ee4bac, 0x16f01fe080ccbd34a4cf36368d2b35e0d1f357cd5d,
  0x5560f143c6637c2c163798e04b1d8da34acd78347cd5f357581f, 0x5eb07dcd3332d98e10d0c67130600f201a866819898b63378bb234a4cbd0c9407e01f40595ef98135c0ce5405ecbf2308014b004c43658c918730f81463fe4164057c6bd31d98dd1af82725d4427300d189b6330ce93460d8635c0e3b00b92c76368d2b35e18d363718db347cd5f35758c762b8ca2359d81e607d81d, 0x1fc6ef466581e,
  0x57cc113068e91638c2e5004cbc758c918705e8162637181f607581e, 0x187423133797be19bc68105ed4733a486c058c82673f04164057c6bd31d98e409b026d30a8034626d8cc33a4d183618d7038ec02e4b1d8da34acd78634d8dc636cd1f357cd5d631d8ae62e18e23288d67607581f, 0x132fc8e3058c98e405fc162637181d607981f,
  0x641090811619a06623378cf334a4cbd0bd54c962d8f9c09b026d3da0bf20c103255ef9703395017b308001330f9632461c15f6338c7663998e562e18e23288d6700d189b6330ce93460d8635c0e3b00b92c76368d2b35e18d363718db347cd5f35758c762b981e607d81d, 0x15f31d8c1d, 0x325cade2d40d463068caa057cbcd321817a05898e8639d89b6368d2b35e18d36370da562b8d5d347cd5f631cae0636d81f,
  0x3ecc163634c4fb35e0d2b, 0x604cbf21af82725d4427356f4e8f33a4d183618d703454ce33584e3b004cbb2063918700b98da4b1d8ea63a4d1f357cd5d631d63262b8162636d81e607d81d, 0x31e000d3a458d40b9426c30d8ea92fe18eb01e4c170cf18e3004cbc758c9187058803400c8e8f33a4d183618d703454ce33584e3b00b98da4b1d8ea63a58db347cd5f62b8d5d631d81f607581e,
  0x23d1fc8671079c0f219a06623378d2932f472a604c13a09b0c5e2fc86be09c975109cd5bd3a3cce93460d8635c0d15338cd61057cca2359d8e8064cc20004d632059003431d98ec00c8e3b00b98da4b1d8ea63a58db347cd5f35758c762b981d607d81e, 0x641090811619a06623378cf334a4cbd5f343041af42671a7813904e826c09b4c362fe18ed5c0ce54064cc20004d632059015f31d98ec00d003256f4e8f33a4d183618d703454ce33584e3b00b92c763698ea63a58db347cd5f62b8d5d631d81f607981d, 0x30f8163058415e,
  0x18ef63b98db, 0x518c0d51806b5, 0x18841e609087d662f414304d06941a3413933e98f14cb916735b8c31,
  0xe7f392981e, 0x63c88ab, 0xc720bb030b,
  0x62107982421f598bd3ab58f563d014304d06941a34139049d8f14cb916744e963858a0c3159344e1427c01335b981d, 0x9fcc4a30d981f, 0x42c65c195462009298c41f6d8bd04d068f09f8286,
  0x18841e609087d662f414304d06941a358f8, 0x1d1c1510a2981e, 0x1a5014309f8e563aa4ad263e58fa04e58f7623d8f663ccad132e0acf2b34cf75870ac933f00132b188a8229c4e122988a44608ac4228967d05d489f30f4c3146144e2227418a5a1c17d062ccbe59356283628c5300fc0405c8002c58e1627465d13a427d8ae63c181f607581e,
  0x1361a8100c05001721d1ce0c62b818a06258f0607981f, 0x6114c4701cce55304433c05d817a607981f, 0x26663f069232617de,
  0x9dc71b63f904863f401e0624df958fcd5d63c0d88004d635359cca22134cdb3354d2a35ec84e338cd613454c985f7963835e0d2b347cd5f63ed8ae05e981e607581f, 0x172383100c63f427009dc023587cc7c63fc17a062818937e563f35758f0362001358d4d67328884d336ccd534a8d7b2138ce33584d1532617de58e0d7834acd1f357d8fb62b981e607d81d, 0x1361a5108009d8506640018a062563f35758f03620c985f7963835e0d2b347cd5f63ed8ae,
  0xe302fc8dcf607981f, 0xe170198ba93974e551d082f5393ce3030d901b4f0417238318fd3574d7834acd1f357c18a350817a607981f, 0x38ec01e008d81d,
  0x589406401980693974e550bd4c36406d3c105c8c54640d9010624df93620d42640801358d4d67328884d338cd615f78d15336ccd534a8d7b213818a58fd8f0641163835e0d2b347cd5f62b8d5d63ed81f607981d, 0x7424908e231a3d81e, 0x696050c135,
  0x183304469f558813b395868d641c266350981f, 0x2e530e4c2e0cb469104e4c5e642033c05d990662b818a0624df9359cca22134cdb3354d2a35ec84e3574ce335857de3454d7834acd1f357d8f03620d42607981f, 0x18e30cf0bc71c6c2761a5027704f181e,
  0x3351b5cc390cb4c1155886983eb069609c0e870cf0176642590664281893254df93620d42640801358d4d67328884d338cd615f78d15336ccd534a8d7b2139638062963f35e0d2b347cd5f35758f062b98fb641581f607981d, 0x1361a5108009d8506642c1893620d42640801358d4d67328884d338cd615f78d15336ccd534a8d7b2139638062963f35e0d2b347cd5f35758f062b98fb607d81d, 0xc36641d3c1395981f,
  0x69c641c2661b5cc360cd42e530e4c2e0cf032d0628189607d81e, 0x30f990e3830c112f18172643590c6414d42640801337e5635359cca22134ce3358484e5f78d88062418a58e163f336cd1535e0cd534acd2a347cd7b357cd5d63ed8ae63c181e607d81d, 0x5e8c1130f981f,
  0x5e8c1a30a015f644181f, 0x1401a8c6a4, 0x1a7813504d9912,
  0x72461915543ae327ccb6, 0x1ca1e7879a64502c70a8c64f19901ee046410c04147fb1ff4623644581d, 0x62807981e764547462ec8164004d81d,
  0x1df1fec7ef, 0x64a03dc22a51c01df043462518781e7645c13564582761bbc13338c027704f813c0504c5e099991301fc6d746443350b940620184c3930b833c0cb4df9338cc953454d7834acd1f35840136344d42357d9045f78d8835f8bb258c9186589cc7946b0c1130f8189059015f06298ae6444dbc3308d2035358f0643d81d607981f, 0x427cbc25924c28,
  0x1a7014209986d73128c360cd42e530e4c2e0cf032d37e4ce33454d786460d2b6408d61347c0135f78d886344d5f3575632589d18631e4c1130f8164057c18a646591136f0cc23480d4d643d8ae63c181f607981d, 0x314c0323d8913a646981e, 0x7d322d6360bb42e50cf56a3324ce5758c8d5d607981f,
  0xcde5f5d7d605e8c20004d81d
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkBlock database 6365 hints53 = true := by
  decide +kernel

private def hints54 : List Nat := [
  0x436003591c1109634647539b09b002d362027337a42661a801401a50c9806242723454ce335858da38ec0204b1cd5d58a0025646d91a06298f062b981e607581f, 0xc0c397017a1cc1632647402d36202661a801401a50c9809c8e3b00816280094e3030ad91e37a4d15338cd614b1c1896368d5d646d91a62b818a63c181d607981f, 0x15bc39701831cc163209986a00500694326027238ec02058a002538c0c2b6478de93454ce335852c706258da357591b64698ae06298f0647d81d607981f,
  0xe5a5f54e6140ec71a1c6c013648191f38c0c6230ad91e09986a0050069437a42723260273062402d38ec02058a002506298f062b8d15338cd616368d5d4b1d91b646981e607581f, 0x2661a80c360b902e5322c07d01a56360cf56a3395d6323620e3b0081628009418a63c18ae09b4d15338cd616368d5d4b1d91b646981f607981d, 0x358d42e4431d2e483356440e1b2f1c1761c6871b308018a06258f0607d81e,
  0xc2b052ce3030a8bf8607981f, 0x4d923648939b64918cc6484d15338ce3b3620d61008002d58a18da4b1c025357591b06298ae63c191a607581f, 0x3460d8633a563844e909f,
  0xd8032fcc623138e8f4e6c17a30698cc2f20176063964d3228c7600b189b58fd92563c0025347cd5f3298e744b1d8da3574d6d6498d7064698ae607d81e, 0x199023d08ac237, 0x99ce5a1a7826d09b0e83004d63238cc189059015f6330e8f64a191136f0cc23480d4d649d8f033a4d183618ca639d0d6d3454ce335858da35752c76498d7064698ae607581f,
  0x9b4c623968d672ec8bc832881620638c4e31d8c8a58cd92964a0e8f6444dbc33098cc3480ce93534d18345403200b99273618ce33298d6139d18da4b1cd6d357592635c191a62b98f0607d81e, 0x320967d05d8e6505b0ac2607981f, 0x228889f2279185460889d359c8a432f8ca213a8d8a00b003f5c804e464ad197427d8ae64a818a06258f0607d81e,
  0xc58d484d00b450621397de362001364acdc105f98ae64a818963c0cdb35e0d2b347cd5f3354d2a35ed92c607d81d, 0xe16064981e, 0x5066429080317990704d590d4f04e5635098ef64a8d5d607d81e,
  0x2fe02f509dcc395a8c3042fc8dcf64bd66c462592e004cdf958d4ce335859045f78d8813918d164b4d1535e0d2b347cd5f357592c062418a62b98f064a981f607981d, 0xc763620d7e64ac17e, 0x22904e14608ac62288ac4227d67d2278ac94614cf730f489d359c17505d8cbe32884e2362802c5c804e4465d09f2b2d93164c192a63c18ae607d81e,
  0x34acd78347c4fb357cd5d64c993164c18ae63c192a, 0xac02afcebc3438c82328c17636bce6505b0ac263c192a607981f, 0x139cd1800ccd8633a513a427d8ae35c1933,
  0x1990cf332f4e5a64a0d15338cd6156f581f, 0x31d322c07d58d833d395d6a3357581e, 0x1364dcc132afcbe23af16a334391871c6cca305d8daf64d8ca2359d485318827209ccbf84e6d5bd3a3cd15338cd88329802e3584e3e39d002d63692c735b4d5d64d418906298ae63c18ef64a993364d181d607d81e,
  0x37e8c284d595b800c993544e909f62b992a64cd938, 0xc7606340323228ca600b8e7463692c735b4d5d64e593864cd92a607d81e, 0x4c70c588181d,
  0x4c71a58d181d, 0x69301cc4430e42dc3278d4f32042870c5c6c233bd1e104dc6c060f9751427d82a0574d5e010804158f0db009fd13a314cd615fb0167607d81e, 0x623188f64f427f44e982a057563c314cd615fb0167,
  0x1a4c1270a1cdb73178cbc5d44d223aa593e004cca23150d6705fc16d624d93c004593b010404264e815d58f016735b981f607981d, 0x333cc1d333417a3528d64, 0x5a4747611c013116194060f9848317975163dd850624cd67328982d64fcd5e44e982a0574c5335857ec059d81e607581f,
  0x5d44bf8609427f3288c0c359c17f05b589364f001164ec041010993a58f181f, 0x17512fe187709fcdcf004c4586501893359cca260b5942650513a60a815d314cd615fb0167607d81d, 0x11116962064e981f,
  0xd312d40ccd5be0ccf30bcc8201900590c64c4430e42dc335c31733d11e13490cf933c4d2e3604d79477cc81285509f3554d9535d98776140167057582a607981f, 0xba0c8030bc3160c5d1e1318109f, 0x196c1e5043480420201df410d93a,
  0x79c65d196d81d, 0x16c8219346c3c3, 0x3de1f247c86524114090c806196824e092d948651d04304a505904dc13b64e817b063d85060f8d5e09fd8775d4588a059c15d60a8169,
  0xcf91b0cd2404a01293624d55, 0x184e286138d2859841477d1a234902e704e180204b8cf91a60bb0652d94a0b9831a1bb8c290c90c800c5831747916f80045946427c18f355585060f8d5e09fd87730fcd6732899455d4588a3090013651113a314c15d60a8041010963c35857ec359193a059c17b650d81f607981d, 0xb3080846886ee07b82460c9031a016c8033110c5530e42430b742dc201865a327824e353d94832b90436128cf504a584c33bc13604dc13b36f418f36c0d5130fccf9309427f61dcd550c5d1e400456f8323994c359cca265157516228c24004d94444e8c53057582a0104d6405ed94364e804258f0d615fb0167427d81d607d81e,
  0x36b8cb21a0cd370434d60192024e1a2c7fa3314cde3284cd632f584e2860a16477cd24652d94d33e4c25323994c359cca2651585064e8d64063c042355427f61dd7516228c24004d94405ed943010563c057582a44e8c5335857ec059d81f607981d, 0x1b1014d04fc13d312d94e61dd7516228c24004d94444e982a0574c5335857ec05ec18f650c04158f0167607981d, 0xbb8c8130e4c960a1c3190c5c6c4478413704ed09f60a81670108041607981f,
  0xcf934906bd65411df2854d55609582a059cc5344e815d, 0x1a5413a049c287, 0xc5e654575162e195260a815d58f0d615fb0167607d81e,
  0x27f3030c13654cca23208d6705fc16d624d94f44e8c5335857ec059c17b063d943607d81e, 0x48c017831a1bb8c290c5c32447916f80045946010cc24427d89341c8c3f359cca260b416705ed8f7314d13a607981f, 0x7b8660202181d,
  0x3de1f247c8, 0x321584543d42af16fc0cd16c85c16524d1b0f0c3b1655c1e5352c8063440243046c11a4f3d956329024c355d94832b9947410ccf504a505904d813704ecdbd063cd5160f9877357816900f5955612175163dcc53614189360a8013116163c64e913a0c910722d54b542d44d313334ccf30fcd67328982d6550d615fb0d64059c17b650c15d607d81d, 0xc430c59845477109f,
  0x4e0805410d84165641e718c424c1a2ccde3358cbd6138a182858da4477cd143490cec0ba4cf93530bb0652d9582d54b542d4418f41c8d313334ccf30fcd64355583e61dcd5e00f5955612175163dcc536141893057582a004c458359cca260b417b655194335857ec58f016764e913a607581f, 0x1f4bfb5878c5d0c743170ba4c8d1b102e804ecc60413c0465be04fa656803d655593a427d63c063d07230fc013116017b650d8485d458f7614113a60a8c530575893359cca260b595435857ec059d81e607581f, 0x5e12306ee0c7431a010cc29309181e,
  0x3c516e85b2
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkBlock database 6429 hints54 = true := by
  decide +kernel

private def hints55 : List Nat := [
  0x43d4c430b302ab15205be0f783b81f380c203980e7086595d346c1ee352d957200cd10047065a201984a329011b046824d0930d57655994832b9947410c2d733d4129613013604dc13b36f418f354583e61dcd5e33e4d550ba4c25612175163dd850057582a314d13a65703245be189341c8011323995b64e80131160c3f359cca260b4d615fb017b650d95458f0167607581f, 0x154c4331558454771841613584e2860a1604e11df6130d24652d95e00f595c0c902e933e56f80044c25323995b61218775d44d5563dd85064e909f44e982a057563c314c18f624d07230fc0131160d67328982d6550d615fb016705ed943607d81d, 0x4f8bf861dc69009fcd41373d95f004c458624cd67328982d655017b650cc5335857ec44e982a059c15d607d81d,
  0x5a47471b0181e, 0x4346481a0c24a090868b193ccc53378ca1335984e2860a16477cd2433e4bb0309194b010418f57499615be0c6060f98503578dcf09fc27e61dd751355593a44e982a0574c53226ccbe624c0131161940359cca23629720059d81f607981d, 0x2fe027f614188363dd81f,
  0x184146890430b9c1381a602e61bb831a010cc29309182a0574013607981d, 0x648046c11a0434683090863109319641a2ccde3358cbd6138a182858da4477cd143490cec33e4d4c2ec194b0c9018f57496f80045961318183e6140d5e373c27f09f907261dd9625d44d55658c0131160c3f6501893314cd67226cca232f8d8a00e9720658193a44e982a059c15d607d81d, 0x4593b64f193a,
  0x657043424e65599486541043652c1281a6013404d4c811bf993a61dd8506009189063d96601099655d45963314cd615fb015d60a913a3090013010563c059d81e607581f, 0x9386576521849651d0433278134353c6b633bc13604ed93a36c18775d44167057582a, 0x1351a60e56,
  0x1946323996830fcd6732899673090013651027f61dd850478594b65a58024625751659418f6599963314c15d60a913a35857ec010509f010963c059d81f607981d, 0x43465565599480794cd6301cc2f430119a01a406401643193110c390c5196a0c5d1e104d994b04a012965a5802462418f6598041010993a427d96558f1751658cc5335857ec057582a44e8167607d81e, 0x1d101290a2587830956340594011116162064e963c09fd8775d45963059c15d60a981f,
  0x5a4747611d81e, 0xc8d65a02e841c963c652d969063d96d004d96c359cca260b583e357827f61dd751658cc5335857ec057582a44e81670c5d81d, 0x2f14c1d65b91e1652c04365a4c240a0803d462418f65b401365b0d67328982d65ad83e357909f659563c09fd8775d45963057582a44e8c5335857ec059d81f607981d,
  0x45634588193a, 0x6c404fc13d305001365c1802462418f6598041010963c5d4581d607d81e, 0x1365b0dcf359cca260b597165bc27f61dd751658d13a60a815d6594c5335857ec059d81d,
  0x69301cc4430e42dc335c31733d11e13490cf933c4d2e477cd8135e4a15320509f3554d9535d8c5e607d81e, 0xc1d47f416705c581f, 0x1973654982a059c15d010982d,
  0x5a4c0c31fd81e, 0x5b5086420e346c246655c803, 0x3ca16d45ba,
  0x151c216088d978, 0x7ce327cd3065e410e090d977043005b1954c39093824b0b541e505942dc0b75948497d0c03208cd7410d95033d013b3490cf90c5ccf14790d2e477cbf930901343604d79285583e35d8d95004cc8131799756548d5e65d98026095751355509f0574c53306417100f5189064182a44e804260b4d615fb163c059c0111bf8ca2359d97465c996564e981e607d81d, 0x188c09fd88f3aa597a00446fe60b4ca2359d97465c8c53358563c5fb193a44e982a059c15d659581f,
  0x13d1b00c25, 0x1291af86934cb816965f027f09f98775d45963314cd67064018f226cca24624cbe362803a5c8197b659415d059d82a44e981f, 0xcf91af8d2404a4d891a502813090013116164865f027f09f909f44e8d673288c53226ccbe3629720355581e607581f,
  0x62f0d6e049cc3a317997e5d4513a359cca23629720607d81e, 0x5920c3f3074172658d97f427d13a359cca2314c89b32f8d8a5c8181f, 0x4f04127,
  0x7c066019782513284c24612c28157506c005e845a0044c603179981459d84835b993a44e803f314c89b32f8d8a5c8181d607981f, 0x362cc991a50d3904f4c7009fc27e30e8d7f607d81e, 0xc4505d96481d1c6c00a04c24427d13a607d81e,
  0x7c066057902513284176612c4e2575198259200134d0d9840044c603179167660584835b998364e913a00fd628359cca2314c89b32f8d8a5c81638427d81d607d81e, 0x1f0198065e30902513284281612c6c05920438116909f44e801164e981d607981f, 0xb851164770bc660b8c4550c1648427c190607981f,
  0x668079c1ee338181d, 0x6600944ca1, 0x1a0c1df09202421fc9917,
  0xda233206bb32dc135368d98a661d648612d9896620013661813331c1426004413e04f01414138e30661593a44e8d673288c53226ccbe3629720660003f58a0190063c164589d63865f509f607581f, 0x5d8c6c306581e, 0x2fe027f4f0501b63dd88f662c1726631980314c89b00fccbe36296285c80190063c16458e162765f509f44e981f,
  0x5b4688c3958b803d0c5031701059734770c8260b585060c017900319763994dc105f816c610d09f44e98ef60a8167607981f, 0x1a4c073110c390b70c9e0c5cd4f477072e60c0179304909f607d81e, 0x4fa00f583047851dc427d13a,
  0x1a4c073110c39607d81e, 0x2a2ccb91a38d4f32782dc6644317664198f6638a8c0528cef36c1877059d8ef60a981f, 0x7a594857917880b70c70664596134b812804a4317050cd8133c4693477072e4cb983005e4c121bf993a427c18f3655877059d8ef60a998e663581e,
  0x648078011b0469948579136d, 0x43480c20041e7193c62f3314ca13358cbd6650282468871a0b9805d0104c435898daa346562f59302d70c8cd3b0158c8066458540c5cd724770d8160c0d2e61416f80044c7033c473404a132e414917805a41652f1597c359cca2664d93a427c18f365427f61dc16763bd98d60a913a607581f, 0x13d1a4c694326199563bd98d059c18f,
  0x6ab05b013604f4fc71a606954148c98664814a665909f063c27f61dc16763bd98d60a913a, 0x13d30086c2, 0x4470c1c6993a,
  0x1691d1cc020a05999004d997063c27f61dc16763bd98d60a913a607981d, 0x30bc2f45be199160b833d, 0x2a2ccb91a38d4f3279854477199b1c08c82594017e05a4165427d8ef60a814a33bcdb0607981f,
  0x1f019799890944ca161a413d66606c2667014a63bd82a059ca8c063c27f44e8046607581f
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkBlock database 6493 hints55 = true := by
  decide +kernel

private def hints56 : List Nat := [
  0x16260108daa5908d190c8c2d734ecc80664431735c91dc60b96f81cd06934cb9054594017e05a416564e909f63bd98d059c18f, 0x13d1b006bd667999d64e998d059c18f09fd13a, 0x1691d1cc020a04c24004d99f011999a09fd87744e98ef663582a059c18f607981d,
  0x3280d7432d480134201e727400f1193c62f18c8cc53284cd632f581d, 0x1e965215e4, 0x34cc7a4151c1cc073d81d,
  0x3b11f247a6, 0xcb61e919a307319a4044062f18c8ca13358cbd6688c43017406d0bb962f32583230b5c2ed0158c8066458540c5d1dc60c001130486fe64e982a063c141403412805f9650427cc82059416966786bd350469363bd98d04f016704f99a0607981f, 0x43480120281e7078064f18bccc53284cd632f581d,
  0x195c1e0046d948579136d669828246882e60174c4336a962f5930d190c8c2d734ec0563201991615031735c91dc360583034b98505be001131c104e00319a564e913a60a818f403412805f9650427cc82059416966786bd350469363bd98d04f016733c4d9504f99a0607d81e, 0x589004101b562f59311a20c8c05632019910c5d1dc60c16f8004403d1ce1999669d93a44e818f4034165594109f66786bd350469363bd98d04f016704f99a0, 0x310d9a224699a164e8d4133e8693,
  0x10d2030801079c64f18bccc53284cd632f581d, 0x195c1e0046d948579136d66a82e6310cc7000319a933e962f59303235be001164e982a059416905f86bd350469363bc167, 0xc1bf904e,
  0x19ab3364daa32ccd190b5ccfe34ecc8066458540c5cd8535c91dc60c16f866b1999050c14d0a059a864e913a063c141403412805f9650427cc82059416966786bd350469363bd98d04f016704f99a0607d81e, 0x328982d359ccfa10e0c9366b41414034d411a4c13e059c13c66818ef663581f, 0x9153cf579136d4bd02dc30e42ed3200317477183013e803d666593a44e982a063c1414034128059416959406bd350469363bd98d04f016704f99a0427c01366b981e607d81d,
  0x36a9191346404234ec0563210c390b5c2ed320031735c91dc60b96f800f504e3091054011909f44e8d41607981f, 0x3464daa34ed62430e43230b5c2ed320031735c8f524770ca260c0d6713e872f00f59af66659b0004d9ae594017e05a41651af500d350469304f813c668193a427d13a63bd98d60a8167063d81e607d81d, 0x2774908702568c17e05a45033288c983998d67314d35666c58ef663582a059d81e,
  0x2a2ca8a, 0x32e4d4f, 0x19910b70317,
  0x329462561e11d403d018d1e147591dc66d4c9e66d19b3403509f44e982a2a30cef36c181f, 0x5b0c0c3ef4f9041498ef607981f, 0x1801a399b7051469866d813d1b1014a04ed09f66c9877059d8ef663582a,
  0x462428205f86c41af4cf934901283624d55, 0xa162860a151a351df0600d241a50cf904f469366e58ef355581f, 0x17931b0e6505b181e,
  0x1f019799890944ca161a581d, 0x310c31d01999913974e55607d81e, 0x4780bd032f,
  0x10600690198e5d39559be5be0c8e0030c1266d4c9e66d19b3403593a059ccef36c0c3e607d81e, 0xfc766fd9bc309017905a403d466918966ec13d01186c466e014a04ed9ba09fd877427d13a63bd98d60a81672a319b2607981f, 0xca260b4d6733e8438324d9ba4034d411a4c13e04f0141670113a63bd98d60a816766c981f,
  0x370417e, 0xc2f01900590044c4430e4c560b703174784c9e66d19b3403469804d8c4b04f46c433bc14a04ed9ba09fcdb061dd93a427d8ef059ca8c05e19990118c2400f51896708013670582a66c913a663581f607981d, 0x413800d0044c5630482770a399c305e19990118c2400f51896708013670593a44e998d60a99b2607981d,
  0x17849656f809dcf5f466817e05a4165140cca23260e66359cc534d599c466c993a63bd98d60a8167, 0xc43017406d468805658bd9bd667cbc50044c4c4cb817963bd93a0c8cc800c5d1dc60b965065f027e09fcc53063d189427c4f5610cd673288167226ccbe362972060a803a671513a663581f, 0x11871a30902811d1c0136718011313132e09fc27e61dd93a63bcc53063d18905e44f5610cd673288167226ccbe362972060a803a671513a663581e607581f,
  0x2454f3d5e44db52f40b70c390bb471a32019b00c5c01347719c660b872f594016565f001104a0d411cd069304f813c05059c705e418f13d5189610cc53359c89b3288cbe362803a5c819c564e909f44e98ef663582a059d81e607d81d, 0x65d4bdf61b572005940133d48d8a3208c3b31b0ca205e4178314cd673064e6665d01713ea19c863bd98d059d81e607581f, 0x914c334f3d9a2579136d5e2017804acc781bf95a305f81690594503052c14204b4ce32fe0d15614172062e0d8a3288d61359cc534d59883658d93a44e98ef60a981f,
  0x46699bb05e588e3064c533584ce334557203628ca2359d97405c4fa806419ca672416760a913a63bd98d, 0x301c05601683234688c3c58b91dc3d498303208df000f400c004c04605e4c1d61b44e146499c266ed92b0600e6505f816c427d13a63bd98d672d81f607981d, 0x1659bd39542dc607d81e,
  0xce582e, 0x3f30904ea0a04747004d9cd47719ce1a78d8134b8cf130fcd95060cc5e65f012735046934cb916735b998344e98ef063d194359cca205e44e2226ccbe3629720139109f67319cb663581e607581f, 0xe550b702e11a78d8134b8cf136551dc1cbcc3f673818331c197c350469304f813c673d8ef663418f4650d6732884e2226ccbe3629720139109f67319cb607d81e,
  0x67351dc32099ce060d09f607981f, 0x136d59f42513284ac4612cac605c04e113a82811b019d104b869e3604d2e3130cf109fcd9544e98ef05e44e2226ccbe2b24cf72b30ace64e998d063d194359cca23629720139109f672d81f, 0x68d04d012710e0c5e67498ef6634d673288d8a5c804e4672d09f607d81e,
  0x3f30904ea0a04c5e660474764b8013674d32e459cd6e660d13a63bc18f4650d673288179138889b32f8d8a5c804e4427d9cc672d98d674181e607d81d, 0xc70674827f10e113a359cca2362972013919cb427d81f, 0xe550b842dc607d81e,
  0xbde0c8982e47719d61a78d810044d2e31c104e33c427f365593a44e9194359cca2138889b32f8d8a5c804e4427d9cc672c13c04f981f, 0x33a8d0f3214daa01acdbb34651a234ec0560154d9639542e10b555a31a78d7204d51dc1cc99ce060d8ef465003a44e8179138889b32f8d8a5c804e4427d9cb64b998d607d81e, 0xcea343cc8536a806b36ecd19468982e34ec0560154d960b54e5565a42e104ccd72607d81e,
  0x656079c10d18847d61880a2f28b4d353320cb704d4da34bd069e64e8c62359cca2607581f, 0x2f7832260b91dc67659da04fc6c056799d8004504e64e98ef00e913a063d19464b998d31899d72f18013675413c05044e2226ccbe674013e6750d673288d8a5c804e467319cb427d81f607981d, 0x57902454bd19da04fcc24301069404c50065400d41676d9d72f1992e004d9d504f813c05059d46740179138889b32f8d8a063d72046504e4673193a427d13a63bd98d672d81e607d81d,
  0x19bb632992b13917203628ca2359cc534d5909f
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkBlock database 6557 hints56 = true := by
  decide +kernel

private def hints57 : List Nat := [
  0x64119467719cc427d9dd672d98d, 0x44ea958c42810a546965c801393628bdf003001305e4c1d13859c266ed92b0600e6505f816c427d8ef623d8f744e981f607981d, 0x50c68d1a5027e,
  0x2295182229c8a2004c4e1228089e3858170004590d3aa4bf867801791388d67227489b3288cbe362818f5c8119413919df64e909f44e98ef623d9dd672d98d677981d607981f, 0x464817106419e1672d09f, 0x6130fc965d817e05b0277326197060b40463289112359d82a355563135e0d2b347cd5f09fd622357581f,
  0x19401161843678d81f, 0x60f8d5e65b4dcf359c27f3288c87212cd615d4563c5fb19c2004d9e43574cdb3354d2a35ecd7834acd1f357d82a607d81d, 0x111261b584305f9751,
  0x69804d814a, 0x6ee017803d12318450c68c850c90c800c58317, 0xc850c6832a45f964e67a1841201824e0118d88063c169,
  0x59100690190c8432003160c5d81e, 0x79c631201410c04e062f4bd0cbd335981d, 0xc850c6832a45f964e,
  0x67a99e9, 0x154c4331558450a0984c67b42e931c831767b184167ac68b3378cd66138a182858da4477cd143490cec33e4d4c1a4d9e760f8d5e5be001130fd44d373c851359c27f2140ca2321c84c212cd6158f17ec063c17b060001367959e461dd9e664e8d5d336ccd534a8d7b35e0d2b347cd5f678982a059c15d3554d88607d81d, 0x3f1cfc9,
  0x5e10522f2981f, 0x3f201423f399ef67c163c09dcc98004484b60b46fe0118ca24448d6764e8d5d336ccd534a8d7b35e0d2b347cd5f3554d88607d81e, 0x18f46259070a08e5665a4d42373c01365b027f321cd615fb0d5d35e0d2b347cd5f678982a059c15d607581f,
  0xcef3278cfb4cb99b4351cc702a2cd42358cd972a3181f, 0x1242568d82a0574169, 0x60b59f340359f405a4d5d057418f,
  0x3278cfb66d0d4733bd9b33508d6365f187867d418f60a81670574d972a3181f, 0xd4733ecd42358c6983278145353c6b61b10cef052813b66e99f609fcd9736c19f267c415d059d82a67899ee, 0x611cfb9607981f,
  0x2713f1cdcf, 0xfc53f399f9462418f67e01651c0c0133260e745888c7c321cca667dcd5d35b59f167b815d059d82a678981e607d81d, 0xc703508d411a4c13e04f19fa67c59e260a816705759ee,
  0xcbf360182d31c100d3508d411a4c13e04f0d5d, 0x187767ed82a67f015d059d9e2, 0x271497cbdf5a40179060191005fd81e,
  0x3450da433b0c9e3530d4f1a546b633bc13b0a099ba09fcdb0, 0xcd73690cf43450d2433b0cf93530d791a54e563fdd97660a8d76477ca15607d81e, 0x6b63f1414b0509a00004d62267fd82a3554c9860b581e607d81d,
  0xd24477cdb7285ccbc33e4a1834886953958d6e04e8c3a3179a0167f91a858f0c98212d82d3289112359d97405c419067f59fc3574cdb3354d2a35ecd7834acd1f357d9e260a81670574d55607d81e, 0x14a1a546901a4d27505e16f805c4c8205a4165140d7ec3998c983584c9530d5a0264e8d5d35e0d2b347cd5f678982a059c15d607981f, 0x3f38fc5670963c004ce745888c7c321cca6406d963623d81e607d81d,
  0x1511a558960a699fe, 0x2994a67, 0x1a06630ca681a5468e30a828209fd88f62e181f,
  0xa686818c2a630c1421a5468e62e181f, 0x29a3da1a08004d622681da053aa51a858f0011212cc6462e0ca24448d6765d01710641a04623d93a3574d6d336ccd534a8d7b35e0d2b347cd5f678982a059c15d680d81e607581f, 0x195c11b043136d65215e43850d42568c17804b41425be188305c4c8205f816905945033aa4ce35fb00113584c9530d5a09680c15d059d82a64e8d5d3454d7834acd1f357d9e2607981f,
  0x60b4df000304e705e5843670818039959e664ad8ef13916383620d5d35e0d2b347cd5f6789a0a, 0x69304f1275490818f46255a332618ef05f818d634d9045b285036828ce33584c35682cd1535e0d2b347cd5f35759e2, 0x14334106971a3cd0d368013c3674c941a4d275064417068318d1063417e63bc503634da0a3260ce33584c35682cd5d3454d7834acd1f357d9e2,
  0x64ad63835e0d2b347cd5f6789a0a, 0x18a8cd634a4cbd, 0x1f01f607da683c13b1a8413d373cc7064e981d,
  0x1401a80694, 0x684014a679da11, 0x9d99662ec0270679cd52373ccdd1a6153d343012e0998d846848c98338cd61345581f,
  0x589407d01900663974e55607d81e, 0xc7f38c01766441a14679da110bd412d684cc98338cd61345418a062581e, 0x41201791418e6505f8c98,
  0x9c069864f013309d86a01a5013c0504c5e6604c98607d81e, 0xc6204f8c3a685da150628189607d81e, 0x5e96753208ca305d8daf64401726861a1637e4d67328884d2139a0e336ccd534a8d7b6828c980044c9564e8ce33584c35682cd5d3454d7834acd1f357d9e20625a0d607981f,
  0x641ce56, 0x1a1005282661a5153d04f4dcf31c181f, 0x40d4fc8607981f,
  0x1a1c3f38142686da1a
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkBlock database 6621 hints57 = true := by
  decide +kernel

private def hints58 : List Nat := [
  0x506060d0801cc981f, 0x4d4e56, 0x4f8c6230e9a1f6879a1d4624c980044c9564e8ce33584c35682cd15062818968358d164104e46864d7834acd1f357da0a35759e2607d81e,
  0x3430cdd3610d3f644c13d06486961a3c9f004d813c27c868d641d81f, 0x69a0ba82664644c1c1b5c345018433530e4c2e0cb433c060cc3e31141760628172607d81e, 0x119a09dc1831418c7f32090486889a213260011325593a06281896410df96345a0d213484e1391a196828cdb3354d2a35ecce33584c35682cd5d3454d7834acd1f357d9e205c9a20607981f,
  0x6ef09dc0673070c5e385c0610b9433530e4c2e0cf0c3b0cb4013141873210e027604f413504d06941a34db732f0d2235b8c980044c9564e818a0624df9338cd6130d4d15357581e607d81d, 0x4f8c6230e9a24607981f, 0x1a25688c172688190463444e46864d5d35e0d2b347cd5f6789a0a682da0d,
  0xcd46d7319d81f, 0x11b0688991309981894624164641163863bda270cb4df9311418a0044c9564e8c3e057d8d16444dbc3308d203535a266829a0d338cd6130d5a0b3454d7834acd1f357cd5d678981f, 0x2e530e4c2e607981f,
  0x589407d019006668a58b6, 0x804077c1e5187991704d474609d86ef0ba80672f78e170cd433c66200132f1d19a10e013309dc13e0504c5e68a8db732f0d22644cd6e326018952d8164641084d213963863bccdb3354d2a35ec32d37e58d16445a0a338cd6130d4d15311418a0044c95682cd5d35e0d2b347cd5f678993a30f8dbc3308d203535a0d057da2668a181e607d81d, 0x13e3188c3a68ada28634591136f0cc23480d4d6899a0d6789a0a607d81e,
  0x1f5c1e9630d8b31f61a060a0413904e8a68139d6902f7d88f3aa484e6328011213484b60b58b858c56220031112004c179060184305b19c2399417e63bd8d364e8d5d336ccd534a8d7b35e0d2b347cd5f6789a0a68b181f607981d, 0xc8205e817614199100a05a2768506940bd59e7406c18a0624ea90044c9564e8df9607981f, 0xebc2b00d0e3208ca305d8daf6440ac2607981f,
  0x1a2e3508d5d, 0xc2a0bd5a306850172057da2f37e4d67328884d3aa4ce30044d61325484e5f78d886839a2d64e8d5d336ccd534a8d7b3454d7834acd1f357d9e268b181f, 0x641c190063d5a346259043aa4011325593a68b18ea357418d634cc50338cd615f78d1536204e435e0d2b347cd5f6345a316828d42678981f,
  0x7807d45791907, 0x1431a5c68f, 0x33bc6943278143353cdb0,
  0x1491a7c68d68d4266060d53d30fd92e05c819168c8d423aa4011325593a68b18d363a8d5d3140ce335857de3454d881390d7834acd1f357d8d168c59e2682981f, 0x657046c10c4db594805c0c82579018306401781a7ce141a7014b04b414230a9a360634c5063a98d36344ce335857de3454ea90044c9536204e468c5a0a3574d7834acd1f357d9e264e9a2c607981f, 0x60c5063fc028162c5a3354f4c8268d0bc605d869630889f004d814927c81721a3590d641d93a3620ce335857de3454ea90628189607d81e,
  0x12d1a78c4a04d413604e4c2236f0cc23480d4d68e0d423aa40113254d88357593a062981f, 0x1831418c820a0469b05d9a27685069f1a702f5052c12d0508c2a68e4df90625a372134ea9338c0113584c9521397de36218d11391a3168b1a0a3454cdb35e0cd534acd2a347cd7b357cd5d678993a607981f, 0xc3d05a4165607d81e,
  0xcbf360182d624d9526604c0d68ed82a, 0xf52139c00c060184367098d35f78d61338cd15, 0x27f314d13a,
  0x9fcc8730d4d5d68f981f, 0x1a3c361da3f2065a3d5f78d61338cd15, 0x12751b0812704e8c0d,
  0x35759bb3228179399581e, 0x4e70a0582a1a5da41049c27f302d62361b40466908d880044013140cc3105e41806708e6505f98ef58f1a4064e981e607d81d, 0x65fc03f56e18bb610cd873ba081c30fd940359cca23629720427d81f,
  0x1afd98168ed82a6910d873ba081c30fcc1a68fd940624c89b359ccbe3288d8a459d72044e909f357cd1f34acd78690da3a35b981f, 0x58fc1806548694317813d04f869336dccbc3488d6e60a9a3d607d81e, 0xc533508d416919a3c68f4e66,
  0x73204e4011310889e65018932274d6732f8ca23629720357cd1f34acd78691ce6664e9a3a691581f, 0x6bd3ad132e140da4205e4180399417e58f181e, 0x182a691187730697516501843624cd673288d8a5c80d5f347cd2b35e1a496921a3a36dccbc3489a4535b981f,
  0xd7e206563f68f4d8758f416064458ef, 0x819691109f357cd1f34acd78692d911361da3a, 0x5286c21af428758fc16c3034c0c68fd82a68eda3d,
  0x10e8156004c6bd670813e04f01415d44c3a693401130c5a3b68f4e6664e981f607581e, 0xc7f05e416c399413c58f1a49693981e, 0xdcf68fc01330e8c525d45940610c89b359ccbe3288d8a5c80d5f347cd2b35e1a4f6929a4c68e981d607d81e,
  0x30c401168ecea968f5a4064e981f, 0xca162cd869630c1511a5588f62e000c, 0x190c23a07c182d1f898b23284cbd62cda3562c46970a044e760a9a5209fc13904e8ea9588da0627bd8b8623cd8800440460030013140cc316908179060184305b19c2399417e58f1a5164e8a68607581f,
  0x281309142b00fd5b862ec691004d82a04e4c1a314996363dd88f6501843624d356359cca2362972044e909f357cd1f34acd78694da3a694181e607581f, 0x81959e109f357cd1f34acd78692d911361da3a, 0xbdf140da4205e416c399417e338d7ec345581e,
  0x32f8d8a5c80d5f347cd2b35e1a56226cd6168fcc2a2fe1a546955a5068e981f, 0x35f963f58e193168e9a57, 0x35f88196204d8768ed82c,
  0x1763068c3d607d81e, 0x30a167d5921a5a427cd5f347cd2b35e1a5864c5a59695cac268e981f, 0x5d44c5e63dda3f314cc0d35859525fb163c44e8d5d607d81e,
  0xdb71a4ccbc49d4d22350427f6904d6e
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked58 : checkBlock database 6685 hints58 = true := by
  decide +kernel

private def hints59 : List Nat := [
  0x4bc69568d413a3958ea963dd88f69753563b9017805e5a5c44e8d5d60a8d872064c280044c3168ec4e435f84fb696da3a64e981f, 0x5286c21af4287303427f44e8d5d, 0x175130e8bf8697cc5335857ec58f0d5d607d81e,
  0x49d4cfa31c0c0d, 0x12753188d4109fda6144e9356357581f, 0x9fcc2a3aa5a624d58ee405e01796981a5e0044c3130a0d8768ed82a20644e444e8d7e35744fb64e9a3a696d81f,
  0x18bc350427f65f1167, 0x6780ea9623da640044177361cc3113d51892065a3b60a993a68e9a5b427c03a44e8d673288c53226ccbe3629720357cd1f34acd78698d81f, 0x593d97f0634c3d060da6444e8d673288c53226ccbe3629720607d81e,
  0x691063018330c40113aa413967818f7623da6659e119456e04e26994d6e64e9a3a696d09f44e8c53226ccbe3629720357cd1f34acd78698d81f, 0x69884fe05e4e4a5d45983359cca2314da6768eda3a361c819427c17746244f560a803a44e889b32f8d8a5c80d5f347cd2b35e1a63696d81f, 0x6780bf8623da6805dcd8713d5189206582a696d09f00e913a314c89b32f8d8a5c80d5f347cd2b35e1a63699d81f,
  0x9fcc6231c181f, 0x13e660da6a, 0x19e02fe188f69ad67856e04e269a5a67314cd67226cca232f8d8a5c8113a427cd5f347cd2b35e1a63696d81f,
  0xd7e13904fb696da5969b1a3a, 0x12730359e009fd13a0610c53226ccbe362972059e0c28060d194696da5a427cd5f347cd2b35e1a6d6965a6c68e981f, 0xca11f6984b30c4c53226ccbe362972059e0c28060d194696da5a427cd5f347cd2b35e1a6d6965a6c68e981f,
  0x31e320cc320bb0ead58a003f1c6d09f226ccbe3629720607981f, 0xe36192c6543378cd6, 0x38d86211895a71662147f050013f049c13904e86c05678c0d64e8c31359cca2314c89b32f8d8a5c81a6e4cb916735b913a05d967830a01830611194427cd5f347cd2b35e1a6d696da596969a6c68e981f,
  0x90866869c4cde32f593a44e817630a198810e0d673288d8a5c80c31060d194427cd5f347cd2b35e1a6d696da5a6965a6c68e981f, 0x9287d61f6da73322829569c0bc6004cfac10e06c104c413f04d0ec568446941a34d4169c8d673288c53226ccbe36297200044c3164e9a6e4cb916735b913a05d967830a01830611194427cd5f347cd2b35e1a6d696da596969a6c68e981e607581f, 0x7d6079cca169bd84b05c0bc6004d47f050013f049c13a1b00c0d30c4d673288c53226ccbe362972069b932e459cd6e44e817659e0c28060c184465109f357cd1f34acd7869b5a5b6965a5a69b1a3a69d181d607981f,
  0x7d609092f4676993a44e8c3104fc69410e0d673288d8a5c8132e05d967830a01830611194427cd5f347cd2b35e1a6d696da596969a6c68e981f, 0x31e320cc320bb0ead00fc71b226ccbe3629720607981f, 0x1a20245090864b38d86533378ca1335993a44e8184314c89b32f817630a0183465109f696da596969a3a69b0438359cca23629720357cd1f34acd7869b581f,
  0x79c7da1f59a7869dd8483eb013169d81702f1801310e013f04d0ec51a5068d3505a7569d132e459d13a0610d673288c53226ccbe362972005d967830a001130c4183465109f357cd1f34acd7869b5a5b6965a5a69b1a3a64e8d6e69b981d607d81e, 0x3aa5a7969b801130c4183465109f357cd1f34acd7869b5a5b6965a5a69b1a3a64e981f, 0x6780bf8623da6b69e9678314cd6730a089b32881830610cbe36291945c8113a427cd5f347cd2b35e1a6d6969a5969b1a5b68e981f,
  0x39998da4b1cd5d69ed81f, 0x5fb19bb35858ca314c03244e9a7b, 0x33139d13a427da7b,
  0x360cd2f63692c7357581f, 0x1a3b059d73669f817c44e9a7f3479a7b, 0x1a7d6a01a7f3479a7b,
  0x13c1a3472e6a0400c30cc0334d58c9863bc18d140cce334557ec3584c5300c913a69fcd1e69ed81e, 0x105904f815104e8cf1324cd3634b813504d02783605a823ea018d37e98ef140d7ec004cce33584d153260c532a0c00c30cc0334d5803244e9a7f3479a7b607d81d, 0xc4e56e018969f909f6a0400c30cc0334d5803244e9a7f3479a7b,
  0x6964167, 0x6a15a84, 0x1a7e064582a6604fa862e0dfa63bda83140d7ec6a18ce30030d6130ccc534d5803300c913a69fcd1e3455a7b,
  0xd183618ce944e909f, 0x4406271a0411805ec6251fe46a108f423c09997bf604d4b6058191164e8d4233a4d183618c7c00b98a7626cd1f357d75105001381af98ef69f02736368d5d4b1c26d6a20d7069eda87607d81e, 0xc76058816452d98133a3da891af9751629d8ef09cda7c64e8d4209b589b347cd5f33a4d183618c7c00b92c76368d5d6a21a8735c1a7b607981f,
  0x5a471b30800131161940610cd67328960c1a5003400b92c7626cd1f357d8da357539b1a4c26d3509a886a1cd7069ed81e607581f, 0x524c45818bcd673358cbd3288e4f59518a1620c16905fd93a6a29473099c69333a4d18361826d31f002e4b1d8da357426c60a818005eda8b4e6cd426a21a8735c1a7b607d81e, 0x5c53756284e933288e92359d93a09b1a8a099c69309b4ce93460d8631f002e4b1d82a05ed39b350818f31d9a8c626cd1f357d8da3575a886a1cd7069eda8b607d81e,
  0x30702f531783241bb830401f8e545c0d6f8004401366058833238458624da8d31d9a8c05ec1806a2d82a64e802500d002e4b1d89b347cd5f6368d5d6a2939b3509a886a1cd7069ed81f607981d, 0x146f3fc071b5efd493004c6a038c04586501843624cd67328960c3f0414c1a8593a00940346a2939b51cc2671a4cd4233a4d18361826d31f002e4b1d8da357426c6a21a8735c1a7b6a3981e607581f, 0x5c53756284e933288e92359d93a09b1a8a099c69309b4ce93460d8631f002e6368d5d4b1c17b4e6cd426a21a8735c1a7b064c18f607d81e,
  0x5324e302ec9493628588311618936a401381a8018f064c17b0601a8a4e6d473099c6933508ce93460d8609b4c7c00b92c76368d5d09b1a886a1cd7069eda8e607d81e, 0x30d81516a3c6a16a282671a4c26d3508ce93460d8631f002e6368d5d4b1da886a1cd7069eda8e607d81e, 0x18b022b08dce934dbcbb205dc17f306963331d9a9105ec1806a49a8e099c6934e6cd4209b426c626cd1f357cce93460d8631f002e4b1d8da3575a886a1cd7069eda8a607d81e,
  0x62d0458ce008d87ff18947f904e560c2f60ca23a48d674b1cd4209b1a8a52d993a04e06a063bd8a76a4d89b347cd5f6368d5d09b5a8835c1a7b6a1d81d607981f, 0xc3f650181f, 0x6a5014c1a8426609b4ce93460d8631f002e4b1d8a76a4d89b347cd5f6368d5d6a20d7069eda87607981f,
  0x112190461d18fc1ea08f42373aa581f, 0x6a105442673969a976a58d4233a4d183618c7c00b9a8a52d993a629d89b347cd5f04e81392f60ca2359c26c4b1d8ef6a4d8da357426d6a20d7069eda87607d81e, 0x6a5c26619bc62c08d824203fcce0187461e5ef817b6a6013904e8bd83288d676a54d4209b426c33a4d183618c7c00b92c76a294b6058191164e98ef629da93626cd1f357d8da3575a8835c1a7b6a1d81d607981f,
  0x2b78b50325cbcd05e8d4631d8caa057da996444da5626cd1f357d8da3575a8835c1a7b6a1cae06a4d81f, 0x347341ca80113aa42673a3c69e6a698a76a4da8a64e826d09b189b347cd5f33a4d183618c7c00b92c76368d5d6a21a8735c1a7b607d81e, 0x3af0abf3438c82328da2f05d8daf05b0e65607981f,
  0x1cd991d0999a11050189b347cd5f33a4d183618c7c00b98da3575a851a5026d004593c6a7002500d12c705f017d4e6cd426a21a8735c1a7b6a6d93a607d81e
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked59 : checkBlock database 6749 hints59 = true := by
  decide +kernel

private def hints60 : List Nat := [
  0x3af0abf3438c82328c17636bc1721a7598104e58b86a1417d4e6cd426a21a8735c1a7b6a6da9d607981f, 0x1e119657bc33a4d183618c7c00b92c76368d5d6a20d70607981f, 0xbd4c43315431d0cd581f,
  0x2f1c71b3080013395cd5d607981d, 0x101b6a801720035a2f6a7993c6a7002505f5a9d6a8417c4e6cd426a6d89b347cd5f00d026633a4d183618c7c00b92c76368d5d6a21a8735c1a7b607981f, 0x17a31d9a5a,
  0xd0e3af0ca32afcdaf68bd91005c8691660413930d9aa26a8da9d05f539b350989b347cd5f6368d5d6a20d7069eda876a6d81f, 0xc76058816452d8e5a099ce8f1a799286444dbc3308d2063bcd4d6a91a856a6cce93460d8631f189b00b8d1f636826c09b4d424b1cd5f3575a886a1d93a35c1a7b607d81e, 0x60a865d1a6cce005453851f9823608c58b8196cca2333ce92359cccd650017b3528e144ed827e04b414231f0c2a00b98da69f12c73575a886a04d6435c1a7b6a9581d607d81e,
  0x1a8209e1a8844e9a7c35c1a7b, 0x3254cfa66890355e2182a0555a7e1cb8fa8574818d37e8c7862e0c33140cca200cc032359d13a54dda7f338d7ec3478d1564e9a7b6a9814204b414b3585a3f30a9aa76a9581e, 0xc8e65218a052d016560a8ce94ed868d1a78d1809f8d8631f0e144b1cd5d00b1a886aa012d0509a3f30a9aa76a98d7069edaa5607d81e,
  0xc5332600321a4d13a04f813c69f0c3a2fe1aa969edaa5607d81e, 0x68bd60c05c86251f68ce04e142361f594b4683c140053014d63306a01a85aa36a7017c0998e8f09f827864e9aa56a1589b347cd5f33a4d183618c7c00b92c76368d5d6a21a866aa8d7069ed81d607981f, 0x4473664f191d6a7017d05f193a0094034626cd1f357cc7c00b92c756f42726368d5d6a21a866aa8d7069ec14130e8bf86aadaa5607d81e,
  0x1f301cc073d81d, 0x16f4ca932bccb6, 0x615039c0e403805491521aae6ab405301f4c8b0c8d62f079c0112b146662b1030c0c74d293358cbd2b047301a44c135f593f6056c30b2afcc933af0013343871b5a1cee41a50de96a84ca305d817536bd9366ab0ca2359d485318814109c827356f4c3a2fe1aab33a4d183618c7c626c02e00d0d1f63692c70094d5f3575a886a15a866aa993a35c1a7b6a9581d607d81e,
  0x33a593634614856368d8664452c73574e5b36f1a883188cc26a15a8604f813c5d44c3a2fe0d7069edaa563bcd203535aaf607d81e, 0xce93460e8f3618c7c00b98da64452c73574dbc6a20cc26a15a8635c1a7b3480d4d6abdab0607d81e, 0x63407a4d1205614743204e8e1aa97be003015f116163305ec0131a84c4b050175109cdaa56ac427863306a0099827e52d81606444e8f33a4d183618c7c00b92c76ac193a63bd8a7626cd1f357d8da3575a8835c1a7b6abd81e607d81d,
  0x2b78b50325cbcd05e8d4631d8caa057c69a052cc2a6ac81606444da50998e8f33a4d1836198a731f189b00b8d1f63692c7357cd5d6a20d7069edaa52b81aaf6ac1ab1607d81e, 0x109f2065a7f634cd1e6acdab163bcd876abda7b, 0x3661ab4,
  0x35a1ab4, 0x35c5ab4, 0xaa5607dab4,
  0xb3c607dab4, 0x170005d1936607dab4, 0xdab3330c1332c0e2d386cd946ae8ce9346148536192c735c0c7c34ac277347d82d357cd5d5c80b8f3628ca2359cc6204f813c30e8bf86a14ced3520d78607dab76ad181e,
  0x3324d56, 0xcde324c64904e068e660423c39a018a396993631399283f99abc2df0b7d6a14d4209b426c6aed2c76a217de33a4d703460d86607dab4, 0x43805040131a3c71b05d4174607d81d6079ab4,
  0x77cc9319241381a3998105bc16e38cc23c396993664a1abe359cca26af42736a14033350826d09b1abb5f7802033a4d1836192c76a20d70607dab4, 0xc8205bc182062181e607dab4, 0x68e04e826c4048c366a21abf35c1abb6b0181f,
  0x32f8d8a226d72013d4d5f05ccd1f4624d2b6b0403a35e181f6b01ab4, 0xb0c8738ecd5d44e9ac2607581f, 0x182d09dcca24448d67318813e30e8bf8607d81e,
  0x6604c5e06282773160c6a6b11a7f3479ac33575ac0607d81e, 0x11894621ac0, 0x6b1817305d1ab4,
  0x11a201cc06a0c4068e68511aa04d4df931796f81a44c11696998106041864624c956410d883509ac43575ac769fcd1e6b0da856b0181f6079ab4, 0x9147d81f554fa04cc2761a384ea04d42700624c5e1a44c45696998106041864650d426b10d5d6b1da7f3479ac36a15ac56b0181f6079ab4, 0x1981317818609dd1896b219046b24d673288ce36b14d613455ac469fcd1e6b0cd5d6b0181f6079ab4,
  0x4fb57de, 0xe4706281870605981313cc366b29acb6b1dac4347da7f357cd5d6a14d1e6b0dac06ad181f, 0x1321a7c6b609f4158060443a5be142f324d1976b01ab4607d81e,
  0x56c6961a602963255acd324c2770504c3a2fe15bd314dac0607d81e, 0x141324d8b831799816b38fe66af04ea2df0189062800c004ce2f30cd35600cc0322df5a856b0d09f6b3181f6079ac06ad181d, 0x32002ed01a8bfb3fa564a6644013305027600f562813a8296318000d50bcc62055827704f813c6b10c3a427c1866079ab4607581f,
  0x413d42f05582771a38c5e04d59816b417a60624ce3313c6913044c4569695bd358418106184e24651ac76b3d09f6b31a853455ac36b0181f6079ab4, 0x6b18186061dab4, 0x27730d8c5e6605ad26b10c8738eda7f357513a6b44d1e6b0da85607d81e6b0181d,
  0xb922e40b8f6440e1b6ad181f, 0x36acccc3208cb005d1ad438b4d94607981f6addab4, 0x14b31c069f5c0017305d1a856b4dad533b4d48607dab4,
  0x18e811608c062319647d409cd2c732618da357581f, 0x1565f54c2b4ef5a0f6b5cc45060469f05606a4062418a5151a8551cc27e053468e3261ad609cc26633a4d183618d1e69fcd7009e0c7c00b92c76368d5d6b4dad533b4d48607981f6ad1ac0, 0x52c69f31c018138bce2b6ad181d,
  0xbb59374d156f8311433d060402e4b1d89b6368d5d347cd5f3479a7f607dab4, 0x6356321158e705be0c4531f002e4b1d8da357581e6b0181f, 0x10f18e46651f78d2933cccbd,
  0x43c66018e41f008c07d81f51adc3051454053468e3261ad606281896b642730998ce93460d863479a7f35c027831f002e4b1d8da3575ad36b54ced3521a856b0181d607981f
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked60 : checkBlock database 6813 hints60 = true := by
  decide +kernel

private def hints61 : List Nat := [
  0x30c4b3205aa00559add1a6daa11a91ad8062418a6b6414d1a38c9809cda8500d189b347cd5f09e026633a4d183618d1e69fcd706b4dad533b4d4831f002e4b1d8da357581e6b0181f, 0x69f05cc14b1a70c2a6b79a8509e026633a4d183618d1e69fcd706b4dad533b4d4831f002e4b1d8da3575ab4607981f, 0x6af0fe62df0b7d6a15ad533b4d48607dab4,
  0xdab3330c8205d0cb0607981f6addab4, 0x1e01f887de, 0x1e01f607d432f5ae26b8071b05d41746a1414d1a39ad36b54ced352181e6ad1ac0,
  0x37cce6039a58d43971ada0c756f83044c450604034626cd1f357cd1e69fcc7c00b82736368d5d4b1d81d6b01ab4607981f, 0x18d37cc4563980e706b6d6f83115a8504e0c7b04e868e09f818a3139ae33509adf0998ce93460d863479a7f35c027831f1ad36b54ced352002e6368d5d00d12c7607981d6b0181f, 0x5c8080c20d0ed9ab4,
  0x20917a05ee6b99aae2dc8b73004c67b1c68116079c1e618c0ce4043c1102dc06651f887de38ccd2933cccbd009403451ccce93460d8635c0d1e69fcc7c00b92c76368d5d6075ac0607981f, 0x20917a079b, 0x209551c5f932bccb66ba1ae619d018d19ec116045c10f198193c079c23608c0e60188c7d46b9cb6f2db4b6b329ccc43304dba6b940255151a8551cc14d04e0c7b04e868e09f818a0624c4e6b8cd426b7c26633a4d183618d1e69fcd7009e0c7c6b4dad533b4d4800b98da35740344b1dac0607581f6ad181e,
  0x19ec32d079d6f818c18d4310cc55043c1100c746651f887de38cccf332f5ac0607581f, 0xaff2c04afc2c0ccb419d0e2d063593c311467b0458117079810f19801e708d8230188c7d46ba9ae96b903356a841890628c8131ecc4e009589b347cd5f09f94546a1414d04e81381a39ae33509adf0998ce93460d863479a7f35c027831f1ad36b54ced352002e00d02736368d5d4b1d81f6ad1ac0607581e, 0x1c69ae253e8cbd,
  0xce019f06656b0181d, 0x1aed078471a07802361f606231f51aec6a1414d1a39ad36b54ced3521ac0, 0x17ecc9f32d9ae8,
  0x173c1c807f83cf6bbd1990bb462730702d001fc32f1bb811707842d10481aed201c236077c230188c7d437cc013318163352a0bc706341813228c7638ac1896bb8025626cd1f357c27e5151a85053413a04e068e6b8cd426b7c26633a4d183618d1e69fcd7009e0c7c6b4dad533b4d4800b803409cd8da35752c76badab4607981f6075ac0, 0xc8a06281876079ab4, 0x1af01a71af16b8cd426b7c26633a4d1809e0d8631f0d1e00b80346369a7f4b1cd706a15ad36b54ced3520d5d607d81e,
  0xbf32fc581e, 0x6bcd636468d84130ad6f83044181465026658c562209dc00c004d11238bcc1431c014504d469804b8d5d6b1cd7834ac143406dad240341426b4dacb6bc8d1f357dad533b4d486a1581e607dab46075ac0, 0xd2e31c0cf133e4d24477ca1631a9112365581e,
  0x1af358d91a36104c2b5be0181465069b21381892134c586b1dad26a1581e6ad181f, 0x33e4d2431c11df0030a166bd9631004cc14355581d, 0x634c0b30a01891a8d90704d41346605af709ddaf533bcc9e6bd0d55406d00d050c1422860d81353cdb06b4cd5d6b1dad2336ccd534a8d7b34bcd836b2dad533b4d486a14d1e35e0d2b6bc8d1f357d81e6b0181f,
  0x1e14db47d453e81893115a5a06051890a08c6a31f0d5d6b1dad26b2daf2347cd5f6a1412e1a39af86b4dad533b4d486b0181f6ad181e, 0x16f80605635462400c0a09af658c5622004cc4b6b1dad26a1412e0535ab46b0181f607581e, 0x78536d1f514fa0624c4569681814624c8109c59816be82776be412e1a38c986b4cd5d6b1dad2336ccd534a8d7b34bcd836b2dad533b4d486a14d1e35e0d2b6bc8d1f357daf86b0181f6ad181e,
  0x12e1abc69c6bedaf86b1daf26a15ad36b54ced3521ac0, 0x2416bb47de33cccbd, 0x19801f009047d81f51afd053412e1a38c9831e04ea6b80189062800c38bcc33314d35600cc03209e1a856b4dad533b4d48427d13a6bf1ac06075ab4,
  0x589406901900663258c180bb99915e98ce33455720362800c004cc703050145641c69640341430509ad36b48d611388c116b1c18969681814651afe6b54ced3521a85427dafc607981d6ad181f, 0xfd18a9aed1f78cd633cccbd, 0x18e81ec03f410c4db47d81f51b000560c7b50bd1971388c451a91ad20625a5a0605194427dafc0534cf934911df285414a355469c04b868e6b4daff6b1dafe6b54ced3521a856b0181e6ad181f,
  0x18e80fd07ac10c4db47d81f51b0030ac158312cc8109ddb0113886a46b481896968181465109f6bf014d33e4d24477ca150528d551a7012e1a39ad36bfdac76bf9ad533b4d486a15ac06079ab4, 0x142f09dcc7b32059816c084e23114181465109f6bf1ad2052869c04b868e6b4daff6b1dafe6b54ced3521a856079ac0607dab4, 0x1e14db47d453e9b0304b868e6b4c4e23115ad26b1c18969681814651afe6b54ced3521a85427dafc6bfdac06ad181f,
  0x40352de, 0x6c15b046bfc4e26b1dafe427dafc6b54ced6a14d48, 0x9e0c6231f027900b826c4b1d7006b1c174357581f6079ab4,
  0x6ae827233a54852fe0c6234602783618c7c347827900b826c69fd2c735c0d5d607d81e, 0x462418109c46911a601356b10d5d6b01ab4, 0x1a601450528c706bd51123604a1835558830509b066b0181f,
  0x3548cdd1a54d0c04b8d846c19ac0, 0x6bcd636468d84130ad6f83044181465084e2134c586b4981e607dab4, 0x33e4d2431c11df0030a166c302776c29631004cc142860d5d6c1ccdb3354d2a35ecce33454d7834acd1f357cd61050cd55620c1426c18cef3279b0b353cdb06c25ad26c2181d6b0181f,
  0x306818f060518909c4698641c1356c35b096b49b086c1d81f6ad1ac0, 0x7946241f801e934487d75e2015810e942f325429746a018104c815b1a40695465cc9304f813c09dc1412fe1b064d58013338cd15358581f6b01ab4607981d, 0xc9304d19816c3d8773ea0ce3004ce2f3454c334d59a8800cc03209e0d706c18d6144e9b0e607dac06075ab4,
  0x13e313c69061ddb06607dac0, 0x589406901900663258c180bb99915e98ce33455720362800c31c00130514c141a59907050c1426c4418f3044c1a06051946b49ac76c4109f6c38d61607981d607dab4, 0xb3a2cedab9,
  0x6c4ccf23288cd0359ccdf318869009e0c7c09e402e09b12c73575b06607d81e, 0x337db113340ffb33c9abc6c4cb7a3ea000c38bcce330cd356345403300c82786a2113a6c50d706c18d613539b12607dab4, 0x5b20c3e307416531e4c82061816e061dab4607981f,
  0x1a5d5d205d1ab4, 0x1af358d91a36104c2b5be0cdf3340cf26c4c00c38bdb06004d81e6ad181d, 0x462428206046985be014558d4c706c616315888013305197635398830509b066c5c1436b01ab4607d81d,
  0xc1a063c18146242711a6190704d5b196c5c2776bd4cef3554c9e620db0b050c14236c1b096c58ce33454d7834acd1f357cd5d6c18d4f3604a183585b126c5581f6ad1ac0, 0x16f930d829a09dd189466817305d18776c19ac0607dab4, 0x2a8db133398cf233b4cd030f8d23337c1656c45b1b6c18d4e3631ab8,
  0x2e469519a061816e061dab4
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked61 : checkBlock database 6877 hints61 = true := by
  decide +kernel

private def hints62 : List Nat := [
  0xfc70a081654625ae105cdb066b01ab4, 0x32f8d8a, 0x3fa42ee66457a6003118958ec282004d6f93104c605be0c113069b0644e8142050ccef3279b0b353cdb06ad1ac0607581f,
  0xa08fc746241650605b066b01ab4, 0x31801586c60c2b30519071a5818f46b0277003519761f9b203044c453069b21338cd155c81b1e33bcc9e620db0b050c14236c1b1c6c7513a6c69b153539b126c18d4f3585b1f226d81e607dac0, 0x50900d56f581f,
  0x16e6c459106b85ab4, 0xaa43398ca2333cced359cccd38b59403529b063650d646ae1ab4, 0x9561f44e8278,
  0x6bcd636468d84130ad6f8003563131c00130514c141a59907063d63d09dc02e00b1af53604a1838ac1433114d55620c1426c18cef3279b0b353cdb06c9816e6440e656b85b246c95b226c8d81e6075ab46b0181f, 0x589406901900663258c180bb800d6644c70004c1453050696641d7a6063d63d338cd155c80d5d6c9db26311416e050c1426440e656c91ae138adb256c89b236c7c89b3585b06607981d607dab4, 0x32314d13a35758da,
  0xc1d0594d673208ca26b4816e061d82d6c24d5d6c19b296ca181e607dab4, 0x30c1210e0174004d19a309029a00f518906046901a5413e050596361ddb066ca513a314d81f6ad181d6079ac0, 0x1b133288cf2359ccd03074cdf0594d4e3209ad205b81876c1981e607dab4,
  0x1b2b6ca9b2c6ca5b28, 0x6950a08cf913e8d246c791df4fb40462858d1f6bd4c35321d82d357cd5d3604a185f78d55620c1426c19b2c6ca5b2833bcc9e6c2cd4f36c1b2d6b0181f, 0x1b1e6b1db2c,
  0x1451a606950a084f56cbd13a6cb81426cb5b2c6c19b296ca1ac0, 0x1a54cf90a08d2413e91df0118a166bd4c3560b4d812861b29300db2835558830509b0605b8c116b84cef3279b0b353cdb06c91b256cc1ac06ad181f, 0xc600a5942f1a58046063d628589cd5d,
  0x13e8282011869550bccf92d54d242d511df2d48a156c18c536b0181f, 0x34b8cf1373ccf9004cd2411611df0034a166ccdb32314cd5d6cc4d3133bcd553334c453279883333c16e6c2c1430508db03654c033994c116c91ae138adb253591b306c18d4f3604a185f79b28607581f6b01ab4, 0x1ac43508d5d,
  0xa686c4462519a05cc1746b01ab4, 0x46b8c251cbcd673288c126cd813e61ddb2c6c197de6ca5ab4607dac0, 0x4f98771ae416e3994c116b85b256cdcd41314db3504a01294049b066ca5b286cd1ac06ad181f,
  0x3490cef33e4c9e31c0cfb0030d47305182d3508d5d3624d63365cd55, 0xd673074ca22a8db133398cf233b4cd0348ccdf46b8d8c3539ae16b1db065f79b296ae1ab4, 0xd2e31c0cf1,
  0x4d631309142f607581e, 0x1a4c3959102dc0c5d1e10119b3c0ba10725f78c53607981f, 0x1091e158ed9b5004cc2450bd7de607581e,
  0x111d08c5d063c05901907473110c39004c2dc61242dd66d431747840466cf9b3d335ccf43490cf904f9b3b3114e2b348cced359cce63288aa300f403a3630c1230644f51389b3a314d13a6ce412835558836cb1b06353cd7936057de6ca5b283625b343654d7636c0142050db38607981f6075ab46ae1ac0, 0x2ee32599910bb433d30ad7430044c6033bcc9e33ec013351cc1434b86c333c4d4f3604d9536c0142050cd97607981d, 0x1b8c2f1b496255e9942f010804658a162705b97203629ab4,
  0x63c7471d08013612597311e003d019c4fa5d0c046004542f2d55b41351ccfb335c2e833d0d240ba4cf904f9b402d50cfa5c817442d4982d3628d795f79b293624d6335d8e2b3994c033114d97355412904a0d313334ccf3590c536ce588305b8c116b85b256cfdb06050c14236c1b386cd0d4f6ca181e6075ac0607dab4, 0x317543050bcc02011818f58a1627, 0x315407343d431d3174c8d50bc04613e803d6cf5b430ba02e941c97de6ca4143399416e314db3b3654d81373c14209f8cd733d0d7635e581f6b01ab4,
  0xc8041894305e9942f3008042011818f58a162705b9ab4, 0x65581ec410d0bd1d08c2461284fa010404258f418f65b5b456d1014a09f8dcf349001333e414504f84586cec00d6d08c536ce412804a4d55311588305b8c033994c116b84e2b6c95b3f050c14236c0d956ce0d896cd1b295f79b283604d4f6c19ac0607981d607dab4, 0x2de8cc43324d56329cffb2dadb132db0cc136e9ae1607dab4,
  0x6495150cde05944383094ea004f901b056813361ddb061a39b46607dac0, 0x4686491928633337998132f44383188ea0056813361ddb061a39b466b0181f, 0x198130d8bf86b0181f,
  0x3b15b496d20d673289b4732281741a4013e6d298776c1981e6ad1ac0, 0xc933379981192463704f9b4a61ddb06607dac0, 0xaa36c4cce633c8ced3340c3e348ccdf0594d8c35394546d31b4b34a4ea051ccce93460d8631f0d1e00b9a7f4b1cd70357415a04cc1501a39b461a4013e6d2987756f5b066ae181f6079ac0,
  0x2716b111896d341811a4013e6d298776c1868e56f5b463575ac06ad181f, 0x3289b47359cc3e65d0165320816e061d81f6ad181e, 0x4e8c362fe181f,
  0x4fc1b4f3a80c8a04f82774b1cc791a3db2c061816e061db4e3575b066d4068e56f5b46607981f6ad1ac0, 0x6c3cd4e6604cdf324ccd00569b1133c98776d1db133ea000c004ce2f30cd53700cc0326c1868e56f5b4644e8ce334557206d45b1f226cd616b0181f6075ab4, 0x605b114651b1b6c71b2c6d4909f6d455bd6ad181f,
  0x1b246c95b5356f581f, 0x43c63919dc1ea07c062b31c0c146b0181d, 0x44063018c462e079904f04e1b55,
  0xd331e8c7bf04581ea18a93bd6d18c456b84cbd34a581f, 0x18f1cac696004415631ecc816d18e2b3115ae1607981f6075ab4, 0x11618bc62e0785b586605b57052db566b9867934a4cf332f4ea06c1814d51ccce93460d8635c1b0b052868e6d50d1e69fcc7c00b92c73575b463044c456b85ac0607d81e,
  0x1e11fa467933cda9f05590a731e188309cdb593115ae16c1947333a4d183618d706c2c14a1a39b543479a7f31f002e4b1cd5d6d19ac0607d81e, 0x20917a05ee, 0x17201fe08343bb6d6daae3358d2933cccbd3a81b0651ccce93460d8635c1b0b052868e6d50d1e69fcc7c00b92c73575b466ad181e607dac0,
  0x3398aa333b4c1d348c165363069f052d88309cdb5c359cca26d1d18732281746c19b466c2db54357402e4b1c1816d69ab86b0181e6ad181f
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked62 : checkBlock database 6941 hints62 = true := by
  decide +kernel

private def hints63 : List Nat := [
  0x68c079c116193504f043dadc6bb47de5151b0b052868e6d50ce93460d8631f002e3574d1e69fcd700605b5a6d74cbd33ccea04b1db466c19ac0607581f6ad181e, 0x6c4cca233c8d673340c25337c1653539b5e6c19b5a, 0x2a8db133398cf233b4cd030f8d23337c1653630d4e6c19ab8,
  0x1b5f052c2731a7c69c6d81b5d0605b5a6d19b0b6d512c76ad181f, 0x4e8c4a30a8e62052d3f01a7d4546d3d187322818605b81876d84ce93460d8631f0d1e00b9a7f4b1cd706c19b0b6d5068e6d18d5d6079ab4607dac0, 0x1121980659189010d04307d41f5db066d19ac0,
  0x631044811519e467c6b85ac0, 0x43609dc01131e0c6a319181e, 0x11618bc62e0785b65052db566d90d2933cccbd6d8db0b053414a1a39b466d50d5d35e0d2b347cd5f3115b2c6d89ae1607dac0,
  0x1e14db47d453e996d004d6350044c600548696063d1890a087030034a15477cd2433e413e355501b6c19b0b053414a1a39b466d50ce33454d7834acd1f357cd6138acc456cb1b626b85b666b0181d607dab4, 0x78536d1f514fa05a5031063cc50462427f0a087030035b65052db673115ae138adb066c2db541a39b463575b2c338cd1535e0d2b6d88d1f357cd616b0181f6ad181d, 0x6c5c29a6d80e3b465028264111890605b68338cd1535e0d2b6d88d1f357cd5d358414d1a39b466d5181d6b01ab4,
  0x62e03f40fe, 0x1afd13a816940c5b566da9b6433cccbd6d8ccf93490d55477cc782854508003403300c95376c2c14d052909f311418605cc18f38ac18146a0ce334557206c7c89b358428244e9b691a39b466d51b066b0181f6075ab4, 0x6d59b6a6d90cf332f5b636c2c14d0528c45060418605cd1a8338cd155c81b1f226cd610a0913a6da468e6d19b546c19ab46b0181f,
  0x61f80110034c603204152054db6c0528c4505cc696063ce2b060418646a0ce334557206c7c89b358428244e9b696c1814d1a39b466d5181e6b01ab4607d81d, 0x29658a0c816d9418d05a400d1421356055903109fc14b6db5b6b1a5818f3114e2b05cc18106191a8338cd150a0972044e909f6da414d1a39b066d18d616c7c89b6d5181e6b0181f6ad181d, 0xce018b865607981e1325536d35e018f34ad1890a092461c0d3b6359cc450528ca205b86af31e0c116b84e2b6c19b465778d5d347cd5f3850d4204b500d6d50c986db981d6b01820607dab4,
  0x3074d672a8cca23399b4733b4c76348db600594d8c1a7c1816dbcd5d6c19b46577812d052d00d6db9b546ae1ab4, 0x31e1b473288e2f359d3566dc0c985779b6e6d19ab4, 0x104f39b07a01e8ccaf32d9b5b6b98d2933cccbd311416e3045ae14b1d47333a4d183618d703479a7f607dab4,
  0xe6c1874c4c08dd36f397ce626dc869509cd01b6c19b463115b0b4b1c27e3479a7f587c02505b8c113995ae16c95b716d51ac06ad181f, 0xd917ec5fc17e413832d9b576d6dae66d90d2933cccbd4b1d47333a4d183618d706c2c27e3479a7f587c02505b8c113995ae16c95b716d1814b6dcc14d1a55b066d51ac06ad181f, 0x62c08ac237196136f4f25b066d1816e3514d563045ae16c95b716c2db54607dab4,
  0x1e118b18a14ed827319e5b7433cccbd6dd414b6dcd47333a4d18361827e587cd1e0095a7f4b1cd706c19b463994c4505b8c116b85b256dc5b0b6d51ac0607dab4, 0x560c8110d82770044c6a319181e, 0x79862e0785b6433cccbd311416e3045ae1607dab4,
  0x61d079810d4db47d76de0c4c0035b77406db463115b0b052869605346956d5016e304418f58f4ce33454d613995ae16c18e2b6c95b716b0181d6ad181f, 0x322c33c0198c47463d84542080111a5cba91420c95055827f6de46960a0814d1a55b54311416e304563e063d63d338cd153584e656b85b0638adb256dc581e6b0181d6ad181f, 0x7854744db5b7831819e7373c013116000d6ddc1521a5813e3f0501b6d18c4505b8c116c2db54063d63d338cd153584e656b85b0638adb256dc5b7a6b0181d607dab4,
  0xbd5a14, 0x12500660190c8b311c33d0c74bf76df0011325427f6ded63e58f4ce33454d7834adb766c18d616d50e2b3994c4505b8c116b85b256dc4d5d347cd5f607981f6ad181d, 0x27e587cd1e4ed802569fd2c76c19b46399416e3045ae16c95b713260d4204b500d6df5b54607dab4,
  0x49901983100a08c8b311c6b40cf431d0558bf730adb7c58f963d0044ce33254d1535e0d2b6df814b350900d32615de6df4d1f357cd5d6c18d616d50e2b3994c4505b8c116b85b256dc581e6b0181f6ad181d, 0x560c8110d82770045b3c325403200cd13a0035537338cd155c81b1f226cd61607981f, 0xa5964d31ecb55,
  0x158320443609dc01150bdb816e005081a58282053469533e4d2433d0cd734a0a402904d556d18d76427c18f58f4e6538adb0b00c913a477ca156d50b542d4800d54dcce334557206dfdb1f226cd61311416e34c4ccd333cc113591b066b85b256dc581e6b0181f6ad181d, 0x15610d8696004414d5ca96f96df014b62e18836e0800d00c95376d19b54311416e304513a063d63d338cd155c81b7f6c7c89b3584e656b85b0638adb256dc581e6ad1ac0607581f, 0x136373cc60004d6f8116187e0034c8104f96f91a606956c19b463994c456dfd01b05b8c116b85b256dc581d607d81e6b01ab4,
  0x15810d8c81003587e09dc01150bd81e, 0xd2d484582d50b5558a00130a58c413181b851a5814a0535b846ded01b6d19b54311416e34c4ccd333cc11359109f063d63d338cd155c81b7f6c7c89b3584e656b85b0638adb256dc5b83607d81d6b01ab4, 0x661250c960c6c31a0034c8030593566df027f6e197a66e0db5438acc4505b8c1144e963d338cd155c81b7f6c7c89b3584e656b85b256dc5b066079ab4607d81d,
  0x2fdccfa0c758b8305800d6df13564034c985779b87338cd155c81b7f311416e3045ae138adb256dc5b546c7c89b358581f6ad181d, 0x11ae6500c251a41b065f79b296e21ab4, 0x13e6d298776c19ac0,
  0x1b2c624db066ca5b88, 0x1b8a6e25b8b, 0x118705a418f1a8c69609c0046610d6f813e84f504e104f0a0814d3094c701a55b066ca4c8730d5b8b6c2db8c359cca260b4d5d6e20e2b6b8581e6b0181d6ad181f,
  0x28213d468e6d19b296e21ac0, 0x2140852213085558f4cd4063c85765b44fa62ed7de321ccdb3354d2a35ecd7834acd1f357db296e2d8436c18d67328982d3575b88607dac0, 0x7854741f6509109c1b8f2880cca2878a1c2868a16477d6f83490c60679d981373c01311618436e38cf904f8fc16e34c456b84e2b6d18d55658db8b30d5b06321db0b6e30d67328982d3575b88607dac06075ab4,
  0x1b2149599400605b906e31b066ca4c876e2cd67328982d3575b88607dab4, 0x462594006042711a406956e29ac468fdb916c19b296e2cd67328982d3575b886b01ab4, 0x3f05b3936c1a6a66d0d416cd4d4266cdb922a319636e2cd673288c35321d82d3575b066ca5b88607dac0,
  0x6c91b25, 0x6cadb2c6e51b296e21b93, 0x1a5414d33e5b323491b3333d0cd734a11df290182d2855b465f78d766c2cd552905963314db8838acc453994d313334ccf3591b8e6e5513a6e4cc116b85b066b0181f6075ab4,
  0x48c0c6c31d0c698d40ba50726ca5b886e4dab4, 0x5ea08643c3200d763079c64f4374ca13315b46314db886c2cc600a0913a6e4db956b0181d, 0x65909181e11f694c96e61b972880cca2878a1c2868a16477cd2433e413e3f046950a0803a13e80465be142f31819e76604dcf004c4580035b963995b8e3114c116b84e2b6d19b0b6e54d55658cc536e21b0644e9b936b0181f6075ab4,
  0x4651b216c941816e657de6ca5b8844e9b936e55ab4, 0x6c94c826cb016e061db296e2181e607dab4, 0x1b9a68fdb956e21b9b,
  0x39946b96b85b256cddb8a04a4128658db9b6c1913a3505b9c314db936e21ac0
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked63 : checkBlock database 7005 hints63 = true := by
  decide +kernel

private def hints64 : List Nat := [
  0x5c12316440c6c31d38acc116b85ab4607d81d, 0x6730a51806e790726ca5b8838acc116b8403a00f513a6e4d81f6075ab4, 0x2461fc93cf078536d3114c12063c6b60a084f56ca5ae16e75b4604a19636e6cc536e21b0644e9b936e70e2b6b0181d6ad181f,
  0xd3732c8d6036b87f21a0c1e7079864f6158cde3284cc532f5ba06e7c01311091855be0c4c36f4cae33d4169049cd513094c7004a4d4113897de0034c1231146b60a084f56ca5ae16e75b4604a19636e6cc536e21b0644e9b936e71ac0607581f, 0x351cd5e33eccb1335cd0733d0d823490cf96e84d2828fcc126d19b29365cd5529059636e6cc536e21b0644e9b933624d636e70d766e75ae1607dac0, 0x2d6cd3c1b08b580a08b5613e962801196f850bcc6004f0c812d50cfa2d4982d0035b465f7996344e8d416e70c536e4db886e74c456e6ce6534c4ccd333cd646e88c116b85b066b01ab4607981f,
  0x35e4d28, 0x3684cdb, 0x36e4ca7,
  0x3650cb4, 0x35f9904, 0x28f8a3f,
  0x212c84c, 0x27049c2, 0x2be8afb,
  0x63bd649, 0x427d192, 0x6b856f8,
  0x6e6c659, 0x6c8db05, 0x6eb95bf,
  0x6c193cf, 0x5f79928, 0x6ec9462,
  0xca635b513a, 0x5d0c113208d56607981f6ad0d45, 0x5888d5d44e981f,
  0x321cd5d44e981f, 0x33108193270cc335bcc53361ccc136e8730004cc3300cd81d04d18ef607dab46e98b6a3288d674d580326e7427844e826c, 0x9e1bb8004cc146ee8143050981d,
  0x3304cc46a14db936e9ae16b51ab4, 0x57cc2830f96782064d876eb4d886e7188f, 0x351ccfb335ccf435d9b9d6e91ba9290581f358cd5e32c4d073608d2433e4d553625b466e70d976ef4c536e4db88,
  0x604c82607cc796079ab4, 0x2466ec066013e804650bcc6036f4cae33d4d516e71b466140c706e8dbbe6c19a3f6e74c45607cc536e4dae16e6dac06ee5b88, 0xd0732c4d5e31c1b9c3608c4c6ebc16e6ad11976079a3f6e75b886e8cd4a3334ccf3591bbc6ef9b46361cee8207109f,
  0xca834f5ab5, 0x3600cbf, 0x3544cf5,
  0x3454ce3, 0xd2c3471ab4, 0x3585bc5,
  0x1bb7334dab6, 0x32c8d37, 0x36b9bc9,
  0x3270cc3, 0x3589bc6, 0x6f10cae,
  0x6ed8d26, 0x35ecd2a, 0x6f3ccd5,
  0x1bab270d81f, 0x3679bce, 0xcc13311ab4,
  0x35bdbcb, 0x36b5bc2, 0x36e9bd3,
  0x36f5bcd, 0x6e98b6a, 0x6e9dbcc,
  0x5dd9bd1, 0x6e95bd0, 0x6f6dbaa,
  0x361c819
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked64 : checkBlock database 7069 hints64 = true := by
  decide +kernel

private def hints65 : List Nat := [
  0x6f65bac, 0x6f69bca, 0x84e6f7181f,
  0x6f59bd8, 0x1bc8306981f, 0x1bc8304581f,
  0x1bc8311581f, 0x32f5bdf, 0x6ee5bd2,
  0x5f79bd4, 0x6f9827e, 0x6f75678,
  0x6ef9ba3, 0x6f9dbe0, 0x6f01bb3,
  0x6fadbb4, 0x6f98e5a, 0x6f99473,
  0x6efdbb5, 0x6f9468319f01e6079c64f3378cc53285be46e7dbaf3181bd76d1985031c1bbe3505b9c004c4586fa9b0639944fa0119bc16e89be3314db936e21ae16e6dac0607581f, 0x46864f20041e6090c2466f01bec6fc428205a4c6013e964f6f5d8500118c2531c1bc13995bea6e89be46f8dae16c19b466e6db9d6ef9bb93505b9c314db936e21ac0,
  0xa086b64625b250605bf204a1bbd314dbb96ca5b9d6e71b936e21b466b01ab4, 0x63bdbf3, 0x57dbe36f89bf3,
  0x1816ad1bf5, 0x629cd886f79be92bf5bf36fd581f, 0x26d6fb8c706f0dbe10594c3e6f559116fdcd5d6fd5bf3,
  0x1b501abc27909cdbf838cdbc76fb52464625ba86eb416530f9bd56445bf73575ac06fd5bf36081bf6, 0x5c807f83c7080daef58d01e104e067c189467708d8231079c6233130c7009cdbef1a71bbb0999be86fe40266f99bed6f1d2464625bc36ea0e336f85bad0594c3e6f559116fdcd5d6fd5ab46fd1ac060758206fd9bf3, 0x16276f75bf66fd1bf3,
  0x35f9bfb, 0x3621bfb, 0x427dbfb,
  0x5f79bfb, 0x6ea1bfb, 0x6fddbfc,
  0x629dbfc6fcdbfd, 0x6fe900d6ff9bff, 0x19116fcdc01,
  0x1bb17011c016ffdc02, 0x6f85bf56fcdc02, 0x1bd56fcdc04,
  0x11896b01bf67001c04, 0x6f0dc06, 0xc3e7005c07,
  0x38cdc026ff9bff7005c07, 0x12466081bff6ff9c08, 0x1bc76ffdc0c,
  0x6fb5c026fedc047005c0c, 0x6f99c0d, 0x2c6ffdc0d,
  0x2731abdbee04e826d6ee8c5e30e981f6079c086ff9c0e7015c0b7035c046b01c017031bff, 0x69f050814b04b5bf67009c04, 0x1c127044e307009bf4,
  0x704dc03, 0x18e7029c14, 0x6bc5bfc7041c14,
  0x6fc0c4c7025c027055bfe7035bf6701dc017039bff7041c14, 0x705c2731a71be86eec2666fe5bff7031c017011c027035c086fedc0f6ff9c05, 0x7049c18,
  0x7045c19, 0x1317061c1a, 0x4c51c077059c017025c1a,
  0x1bba7021c1c
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked65 : checkBlock database 7133 hints65 = true := by
  decide +kernel

private def hints66 : List Nat := [
  0x1a71c02706dc047005c1d, 0x5399c02703dbf47061c1b7031c04702dbf67021c1d, 0x2737031bff7079c1f
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked66 : checkBlock database 7197 hints66 = true := by
  decide +kernel

end RamseyCubeCertificate

open RamseyCubeCertificate in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro a hbase hcube
  have hStart : PrefixHolds a database 2973 := by
    refine initial_holds ?_ hbase hcube
    decide +kernel
  have h0 : PrefixHolds a database 3037 := checkBlock_sound checked0 hStart
  have h1 : PrefixHolds a database 3101 := checkBlock_sound checked1 h0
  have h2 : PrefixHolds a database 3165 := checkBlock_sound checked2 h1
  have h3 : PrefixHolds a database 3229 := checkBlock_sound checked3 h2
  have h4 : PrefixHolds a database 3293 := checkBlock_sound checked4 h3
  have h5 : PrefixHolds a database 3357 := checkBlock_sound checked5 h4
  have h6 : PrefixHolds a database 3421 := checkBlock_sound checked6 h5
  have h7 : PrefixHolds a database 3485 := checkBlock_sound checked7 h6
  have h8 : PrefixHolds a database 3549 := checkBlock_sound checked8 h7
  have h9 : PrefixHolds a database 3613 := checkBlock_sound checked9 h8
  have h10 : PrefixHolds a database 3677 := checkBlock_sound checked10 h9
  have h11 : PrefixHolds a database 3741 := checkBlock_sound checked11 h10
  have h12 : PrefixHolds a database 3805 := checkBlock_sound checked12 h11
  have h13 : PrefixHolds a database 3869 := checkBlock_sound checked13 h12
  have h14 : PrefixHolds a database 3933 := checkBlock_sound checked14 h13
  have h15 : PrefixHolds a database 3997 := checkBlock_sound checked15 h14
  have h16 : PrefixHolds a database 4061 := checkBlock_sound checked16 h15
  have h17 : PrefixHolds a database 4125 := checkBlock_sound checked17 h16
  have h18 : PrefixHolds a database 4189 := checkBlock_sound checked18 h17
  have h19 : PrefixHolds a database 4253 := checkBlock_sound checked19 h18
  have h20 : PrefixHolds a database 4317 := checkBlock_sound checked20 h19
  have h21 : PrefixHolds a database 4381 := checkBlock_sound checked21 h20
  have h22 : PrefixHolds a database 4445 := checkBlock_sound checked22 h21
  have h23 : PrefixHolds a database 4509 := checkBlock_sound checked23 h22
  have h24 : PrefixHolds a database 4573 := checkBlock_sound checked24 h23
  have h25 : PrefixHolds a database 4637 := checkBlock_sound checked25 h24
  have h26 : PrefixHolds a database 4701 := checkBlock_sound checked26 h25
  have h27 : PrefixHolds a database 4765 := checkBlock_sound checked27 h26
  have h28 : PrefixHolds a database 4829 := checkBlock_sound checked28 h27
  have h29 : PrefixHolds a database 4893 := checkBlock_sound checked29 h28
  have h30 : PrefixHolds a database 4957 := checkBlock_sound checked30 h29
  have h31 : PrefixHolds a database 5021 := checkBlock_sound checked31 h30
  have h32 : PrefixHolds a database 5085 := checkBlock_sound checked32 h31
  have h33 : PrefixHolds a database 5149 := checkBlock_sound checked33 h32
  have h34 : PrefixHolds a database 5213 := checkBlock_sound checked34 h33
  have h35 : PrefixHolds a database 5277 := checkBlock_sound checked35 h34
  have h36 : PrefixHolds a database 5341 := checkBlock_sound checked36 h35
  have h37 : PrefixHolds a database 5405 := checkBlock_sound checked37 h36
  have h38 : PrefixHolds a database 5469 := checkBlock_sound checked38 h37
  have h39 : PrefixHolds a database 5533 := checkBlock_sound checked39 h38
  have h40 : PrefixHolds a database 5597 := checkBlock_sound checked40 h39
  have h41 : PrefixHolds a database 5661 := checkBlock_sound checked41 h40
  have h42 : PrefixHolds a database 5725 := checkBlock_sound checked42 h41
  have h43 : PrefixHolds a database 5789 := checkBlock_sound checked43 h42
  have h44 : PrefixHolds a database 5853 := checkBlock_sound checked44 h43
  have h45 : PrefixHolds a database 5917 := checkBlock_sound checked45 h44
  have h46 : PrefixHolds a database 5981 := checkBlock_sound checked46 h45
  have h47 : PrefixHolds a database 6045 := checkBlock_sound checked47 h46
  have h48 : PrefixHolds a database 6109 := checkBlock_sound checked48 h47
  have h49 : PrefixHolds a database 6173 := checkBlock_sound checked49 h48
  have h50 : PrefixHolds a database 6237 := checkBlock_sound checked50 h49
  have h51 : PrefixHolds a database 6301 := checkBlock_sound checked51 h50
  have h52 : PrefixHolds a database 6365 := checkBlock_sound checked52 h51
  have h53 : PrefixHolds a database 6429 := checkBlock_sound checked53 h52
  have h54 : PrefixHolds a database 6493 := checkBlock_sound checked54 h53
  have h55 : PrefixHolds a database 6557 := checkBlock_sound checked55 h54
  have h56 : PrefixHolds a database 6621 := checkBlock_sound checked56 h55
  have h57 : PrefixHolds a database 6685 := checkBlock_sound checked57 h56
  have h58 : PrefixHolds a database 6749 := checkBlock_sound checked58 h57
  have h59 : PrefixHolds a database 6813 := checkBlock_sound checked59 h58
  have h60 : PrefixHolds a database 6877 := checkBlock_sound checked60 h59
  have h61 : PrefixHolds a database 6941 := checkBlock_sound checked61 h60
  have h62 : PrefixHolds a database 7005 := checkBlock_sound checked62 h61
  have h63 : PrefixHolds a database 7069 := checkBlock_sound checked63 h62
  have h64 : PrefixHolds a database 7133 := checkBlock_sound checked64 h63
  have h65 : PrefixHolds a database 7197 := checkBlock_sound checked65 h64
  have h66 : PrefixHolds a database 7200 := checkBlock_sound checked66 h65
  have he : clause database 7199 = (0, 0) := by decide +kernel
  exact empty_false a (he ▸ h66 7199 (by decide))
