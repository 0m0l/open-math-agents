import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1

/-!
Shorter proof: 53340 -> 21854 counted characters (tools/prooflen.py).
Earlier submission: https://lefttosolve.com/r/87374

The 16 roots of this H4 case are already in the public parent by astandrik.
Use that parent's step with an impossible conclusion and the existing certified frontier.
The idea of reusing the state declarations comes from para1lel, PR 269997.
The parent uses the SharpCheck and FastSharp results by AmitPinchasi.
-/

open Finset
open scoped BigOperators

open private H4FourCases.initial H4FourCases.State H4FourCases.Leads
  H4FourCases.MatchesPrefix H4FourCases.step H4FourCases.publishedCount
  H4FourCases.leafTable H4FourCases.state1 H4FourCases.state22
  H4FourCases.state215 H4FourCases.state238 H4FourCases.state1035
  H4FourCases.state1037 H4FourCases.state1038 H4FourCases.state1039
  H4FourCases.state1164 H4FourCases.state1167 H4FourCases.state1171
  H4FourCases.state1275 H4FourCases.state1496 H4FourCases.state1553
  H4FourCases.state1560 H4FourCases.state1885
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1

namespace H4Without23
noncomputable section

private abbrev State := H4FourCases.State
private abbrev initial := H4FourCases.initial
private abbrev Dead := H4FourCases.Leads (fun _ ↦ False)
private abbrev checkedCount := H4FourCases.publishedCount H4FourCases.leafTable

private abbrev choose {α : Type} (c : Bool) (yes no : α) : α :=
  Bool.rec (motive := fun _ ↦ α) no yes c

private theorem choose_cond {α : Type} (c : Bool) (yes no : α) :
    choose c yes no = cond c yes no := by cases c <;> rfl

private inductive Packed where
  | block (base width bits : Nat)
  | fork (pivot : Nat) (left right : Packed)

private def getPacked (data : Packed) (i : Nat) : Nat :=
  Packed.rec (motive := fun _ ↦ Nat → Nat)
    (fun base width bits j ↦
      Nat.add base (Nat.land (Nat.shiftRight bits (Nat.mul width (Nat.mod j 32))) (Nat.sub (Nat.pow 2 width) 1)))
    (fun pivot _ _ left right j ↦ choose (Nat.blt j pivot) (left j) (right j)) data i

private def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ ↦ α) (k 0) (fun t _ ↦ k (Nat.add t 1)) n

private def forceLabels {α : Type} (xs : List Nat) (k : List Nat → α) : α :=
  List.rec (motive := fun _ ↦ (List Nat → α) → α) (fun f ↦ f [])
    (fun x _ rest f ↦ forceNat x (fun t ↦ rest (fun ts ↦ f (t :: ts)))) xs k

private def forceState {α : Type} (s : State) (k : State → α) : α :=
  forceNat s.1 fun n ↦ forceNat s.2.1 fun d ↦ forceLabels s.2.2.1 fun ts ↦
    forceNat s.2.2.2.1 fun h ↦ forceNat s.2.2.2.2 fun sp ↦ k (n,d,ts,h,sp)

private theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

private theorem forceLabels_eq {α : Type} (xs : List Nat) (k : List Nat → α) :
    forceLabels xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    change forceNat x (fun t ↦ forceLabels xs (fun ts ↦ k (t :: ts))) = _
    rw [forceNat_eq, ih]

private theorem forceState_eq {α : Type} (s : State) (k : State → α) : forceState s k = k s := by
  rcases s with ⟨n,d,ts,h,sp⟩
  simp only [forceState, forceLabels_eq, forceNat_eq]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def parents : Packed :=
  (.fork 384
  (.fork 192
  (.fork 96
  (.fork 32
  (.block 0 4 0x111117111111b8111131111111311110)
  (.fork 64
  (.block 1 6 0x100000000800001c30000000000000008c5000000007000)
  (.block 1 5 0x36d0800930000000000000a01c030000000040)))
  (.fork 128
  (.block 1 7 0x200000000004a00019802a4c2800008000002c2010000000000c000)
  (.fork 160
  (.block 1 7 0x6000000400000003420000000000010000000000608000000002983)
  (.block 1 8 0x3000000000000860029000002000000140600040201000000000009))))
  (.fork 288
  (.fork 224
  (.block 1 8 0x4000000000806040000000000000000070200000000000099000096000a08)
  (.fork 256
  (.block 1 5 0xa8412818a40080040c0000040001e50004002040)
  (.block 1 7 0x992a485040000001080407cf59b200c0f9e0e182030000000)))
  (.fork 320
  (.block 1 7 0x60000018142000000005000000000000040400000a808000)
  (.fork 352
  (.block 1 8 0x8f39001311100d00000000000702000000000000000000231d1b1a00170900)
  (.block 1 9 0x1801000000a00018000000000000000000000000004f40200000000003000000000)))))
  (.fork 576
  (.fork 480
  (.fork 416
  (.block 1 9 0x800000000000005ac0000000000000b18000000000000000000000018000480200)
  (.fork 448
  (.block 1 4 0x4000000b80000200000b0000300000)
  (.block 1 5 0x6080600006100000c5840048800000b10000)))
  (.fork 512
  (.block 1 5 0xcc9400000508040018830000028002001e701440)
  (.fork 544
  (.block 1 6 0x1430800000c000030a20708000008000002210000001c040)
  (.block 1 7 0x980000800000000000c002020200002000000082741810000017))))
  (.fork 672
  (.fork 608
  (.block 1 8 0x8908000000030000000000006d0000000300000000222000001d1b0000000002)
  (.fork 640
  (.block 1 8 0xc0000090000050000000000000b0300000000000400020000948f0200008b00)
  (.block 1 8 0x3000000c20100bf1d001b0200000009020000000000000000)))
  (.fork 736
  (.fork 704
  (.block 1 8 0xeb00040201000000e30000df00dd050200000000d5110000000d0700)
  (.block 1 9 0x1350080000009245c0000000000000050200000000000601))
  (.fork 768
  (.block 1 10 0xbd4080000000800000000000000000000005441100c00000000240001800)
  (.block 1 1 0x0))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def steps : Packed :=
  (.fork 384
  (.fork 192
  (.fork 96
  (.fork 32
  (.block 0 17 0x20082004001a080140038100400260011200380035000e200502010801e001a00110200c800c08020401a001000348008008720008040c4002400100c08021020040000)
  (.fork 64
  (.block 7 18 0x211000000fe8000c0002a7ffc03ff8000a200000006041f0000a07ff8000a080040ffe00019007e0fff00080001fc000007fe887fa00fe81ffa47fec10000001803fa03ff8000a)
  (.block 13 19 0x2ffec01fd007fc0000600fe81ffe800032fff78ffe847fd403fd003f603ff007fe801fa0000603ff0000100ffc2fff507ff6081e001fa01ff88ffe80001803fa80004100f23ffe8000000ff8)))
  (.fork 128
  (.block 13 19 0x8000203fe000030000401fea1ffe8000000475100f25ffd001fa03ffb2ffe800010bffb803f40000c9ffdc00031fffe0000807fec00034000100fe800018bffb807f500008021d0000300004)
  (.fork 160
  (.block 13 20 0x7f803ffa00ff84000100006000060bff700ff5007f400ff82fff70fffa03ff880001000060000403ffb00ff508003003f400006007f40fffa00000003f400ffa00006000040000027ff40007e17ff7)
  (.block 13 19 0xfe85ffdc1ffc0000403ff607fe000020047401ff001fd0000013ff400fea00fd17ffb8000407ff65ffdc01fa4fff601feb0000403fa07ffa00fe83fffc3ffd00ff80000c000100ffa97ff4))))
  (.fork 288
  (.fork 224
  (.block 13 19 0x1000000214400400012100013ffe8000301ffe03ffc03fd807fa0400000ff000fd85ffb800040fff001fd53ffb000045ffec0000003fa807f6040ea1ffdc000007ff8100ea041e003fa0807a)
  (.fork 256
  (.block 1025 19 0x808030101e0600c0a009001f2361e0313c04000013f02802013fc8f078187f0481e08000008f81600008060247c0b0381407028000003c0a008041f030060207c0c038149f014060200c04)
  (.block 13 19 0x803fe003fb80000100ee27fdc01fd007fa007e81000003fa000060bfee01fe8000307ffe4fff417fd4803f0107a03ffc27fd6803d04ff4300f3801f27fff5fffe8fffe03fd8083a04000)))
  (.fork 320
  (.block 13 18 0x7fe07ffe00fd0000600fd003f8000181ff901fe00ff8800001ff801fd01ffa000183ffa00fd81ff83fff800063fff80004000000ff60000000041ffe8fffa041da7ff700fd01ff8)
  (.fork 352
  (.block 13 19 0x4ffe8001f89ffa0bff4007e8bffd8bffa17ff400fec01fe10000000064000007fe407fc1ffff800084000007fc0000607ff40001003fa07ffa000000ffe83fff00ff74000007fe5000007fff)
  (.block 13 18 0x100ff40ffd807f43ffec0006bffdc000607fe07ffa000187ffa0001003f403fd0fffa0000003f403fd100770ffe003f5bffdc03f407fe0000407fe00ff50ffe8000400fd00000)))))
  (.fork 576
  (.fork 480
  (.fork 416
  (.block 13 18 0x41d403f401fd4000007fdc0ff5081d43ff6001e8407403fe403f403fdc0000201d8407507fd81ff8000101ff41ffd80ff43ffe8000003fd0fffa041d807f4bffd407f4000180ff8)
  (.fork 448
  (.block 13 19 0x807fd807fa003f401ff0000107ffd00000000fc01fd007fa400010000c0001007fa803f401fee01fd0000000ff4020ea03fdc0ffc0000400fe807fe003fa0000401fe81ffe80000007f4)
  (.block 13 20 0x1ffc00ffa00004007f6003f5000040047407ffa000060bff601ff801ff80000417ff500ff400ff400000007f407ffa00ff501ff800ff417ff4000061fffe0000400ff503ff880001003f403ffa00006)))
  (.fork 512
  (.block 17 19 0x100f00ffd03ffb003f207fe80ffd81ffb003f09ffe21ffd87ffb03ff67fffa0000801f803ff607fe80ffd83ffb01ff41fff41ffd800010107100004801e4000000ff4007e007fd003fa01ff8)
  (.fork 544
  (.block 19 18 0xfffec3ff41ffd07ff601fb807ee000003ff40000007ee07fc807ee0ffd07ff400fca07ee07fd807f000fb80ff2fffec00000ffc83ff207fc8fff401fbbfffb000004070000001ff2)
  (.block 19 19 0xffe801fb83ffa01ff28ffea03fc807f92000000fe007fc01ff901ff007fe803fc003f70106e07fe407fc03ffa007ee1ffe8fffec000001ff203fe40000001f70007f00fdcfffec0000003ee))))
  (.fork 672
  (.fork 608
  (.block 19 18 0x401de00783ffd0fff407fb8fff40ffb9fff4001fc0feefffec000003fc8fff43ffd00fee3ffd01fee7ffd0007ffffec000000fb87ff401fb9fffb401e03ff21ffc83ff001fb87ff4)
  (.fork 640
  (.block 17 18 0x3ffe8000207fd0107101fc0000207fd03ffa01fc803f0000083ff4801e40000ffff43ffa0ffd803f000008000001fc80000081d40ff42ffc80ff0101e01ff40ffd03ff41ffe81ff4)
  (.block 17 19 0x7ff001fc801f80000207fe80ffd00000007f207fe800000203a8bff000fe400000803b0807827fe407fd1fffe807f000fe0000080ffa0207800fe90ffdc01f901ff400fe400fc0000103ff4)))
  (.fork 736
  (.fork 704
  (.block 17 17 0x20392ffc01fe01ff403f807fc81fe040710238201d87fe80ff03ffb101d81fe01ff41ffa5ffc480ec3ff40ffa01fc40000207401f8101d0ffe87ff4803c8000200f23ff8)
  (.block 13 20 0x7ffa80001000060000400ff401ff403ff801ff40fffa000000007e003f403ff80fffa00ff4000000007e007f4003f40000607ff80000403ff600ff40bff40807a10ff6003f80000401ff600ff401074))
  (.fork 768
  (.block 7 15 0x1ff6fff03fd00803ff60000ffd1ffa02f41fe8fff000a3ff400280031ffa3ff67ff0ffe83fa1ff681efffe8ffa1ff4fff80057ffbfffe0029ffd9ffe)
  (.block 13 12 0xff8000))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def jobs : Packed :=
  (.fork 224
  (.fork 96
  (.fork 32
  (.block 4 7 0xa519fc78b0a1bc66d9cb458c16af083cb1e488119b3a44a871c34400)
  (.fork 64
  (.block 66 6 0x2806f5c5cca8c1daafb2eae18a79a57cb31a59960e54f493)
  (.block 63 7 0xc9af4ead19f359b982edfb73e852ad4eacc9b3a4468eedebe8301f80)))
  (.fork 160
  (.fork 128
  (.block 46 8 0xb2adafaaa5a9a89b9f9e9697100086075389948a928e918c5a8485697f838074)
  (.block 223 6 0xa278629a58e47de71438c6d769565858f4d2346247205002))
  (.fork 192
  (.block 208 7 0xaf5a6d0a5465408524048871e3417e240be24e8cbd1c29e3b5e69cb8)
  (.block 298 6 0xc2f821ba9b2d8a49e599c6c068d1995d15163d030b282105))))
  (.fork 352
  (.fork 288
  (.fork 256
  (.block 45 9 0xbbdbec9689e802b161a1d5aa953a352a8f4fa752e92a2773da65379d4f277367dcc2372f)
  (.block 417 7 0x80fdd396cdd9b22eb562b4660e284a9cf224084d8b283c6931c00308))
  (.fork 320
  (.block 477 6 0xd71cb4cef9aaa648cf8556e061c7da65751348c34a1401c6)
  (.block 521 6 0xda4a2abafcf0a679a588074c7196da3515925544cf04b284)))
  (.fork 416
  (.fork 384
  (.block 470 8 0x8903008e8c8d8a297d2c103215517f888187835279767c787372676f5456686e)
  (.block 476 8 0x8f968bb4a397b2b3ada4b1b0a6a9acaba29d9f999c90919592948e8c89090085))
  (.fork 448
  (.block 466 8 0xeeede3e7e8e6e5e4dee0ddbfc2000394dbd6dad9d4c6d1d3cfc8cacec4c5c1c0)
  (.block 413 9 0x164acd4aad58aa8026f4ba352a9345a050c33369acc434338f47e412e984a64b28)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets : Packed :=
  (.fork 224
  (.fork 96
  (.fork 32
  (.block 0 5 0xbda94a4e73946317bdce520c420c621042000000)
  (.fork 64
  (.block 23 5 0xf735acd6b2946107bdee5ad6b5a8e7294a318820)
  (.block 54 5 0xa52739ce717bdce7356a5252839ce63146108420)))
  (.fork 160
  (.fork 128
  (.block 79 6 0x8a186182081e79e75d61755340d34c30b2cb1030c2041040)
  (.block 113 5 0x9ce0f7bdce739c941ce6314a528c631884108400))
  (.fork 192
  (.block 132 6 0xaaaa279e79e692482079e79e79751445028a2071c7100000)
  (.block 174 5 0xce6d5ad2739420f7bdeb5a0a5290631084210400))))
  (.fork 352
  (.fork 288
  (.fork 256
  (.block 199 6 0xb2caeba2286179e79e69961861861348c2891c71c70c3000)
  (.block 243 5 0xa52949ce73842107358c5ad29421052906318400))
  (.fork 320
  (.block 263 5 0x9c610841ef7bdec620e7290842108420c6310000)
  (.block 282 5 0xcdab4946318c6318bdec6294a498c5294a508420)))
  (.fork 416
  (.fork 384
  (.block 307 6 0xa2696592492285f7995934103cf3c92071c71c7145101000)
  (.block 348 6 0x91f79e71a6595d65965534d34d249145038e34d34d345080))
  (.fork 448
  (.block 385 6 0x82075c71c71c6db6d95533082061861840c30c2041000000)
  (.block 417 6 0xb2cb2aa69a637df75d75d71c596596489206081041000)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def edges : Packed :=
  (.fork 224
  (.fork 96
  (.fork 32
  (.block 1 4 0x10101000112020010cab07040100002)
  (.fork 64
  (.block 1 6 0x410a751f80108124108308310a0c0001080004)
  (.block 1 5 0x38c2218354310620016100c85004040002000021)))
  (.fork 160
  (.fork 128
  (.block 1 7 0x81840a1840a0608080020008002040006ccda356578182b361325)
  (.block 1 6 0x105187231cb0a249454521461c89669c310530d38f001082))
  (.fork 192
  (.block 1 4 0x10d3126239780000001172356781023)
  (.block 1 6 0xf2cf4d76b6ba892061c40000014524d00c1082001100000))))
  (.fork 352
  (.fork 288
  (.fork 256
  (.block 1 8 0x300000100010200010102000000010403b3868788898a000301020203000103)
  (.block 1 4 0x2812310111cab7012223002320345328))
  (.fork 320
  (.block 1 4 0x78941143f345178950101ef564016123)
  (.block 1 7 0xbd7c1840b830e1010610578f68244a851237cfe0060e141010004286)))
  (.fork 416
  (.fork 384
  (.block 1 7 0x1c0410308601841a2c00202080010000000000405b122858c1a387dd)
  (.block 1 8 0x304000012130f09070898992d2e2f303132332a101112010002030000000014))
  (.fork 448
  (.block 1 8 0x100000f1004050203b4b3b1b212181913141516171000010003050602000002)
  (.block 1 8 0x20000d3cd090a080004050100)))))

private def splitLabels (labels : List Nat) (mask : Nat) : Nat × List Nat :=
  List.rec (motive := fun _ ↦ Nat → Nat × List Nat) (fun _ ↦ (1, []))
    (fun t _ rest m ↦ (fun p ↦ choose (Nat.testBit m 0) (Nat.mul t p.1, p.2) (p.1, t :: p.2))
      (rest (Nat.shiftRight m 1))) labels mask

private def nextState (s : State) (code : Nat) : State :=
  let ternary := Nat.land (Nat.shiftRight code 7) 7
  let parts := splitLabels s.2.2.1 (Nat.shiftRight code 10)
  let w := Nat.shiftLeft (Nat.mul (Nat.pow 3 ternary) parts.1) (Nat.land code 127)
  let q := Nat.sub w 1
  (Nat.mul s.1 w, Nat.mul s.2.1 q, q :: parts.2, q, Nat.add s.2.2.2.2 ternary)

private def pathAux (fuel i : Nat) : State :=
  Nat.rec (motive := fun _ ↦ Nat → State) (fun _ ↦ initial)
    (fun _ rest j ↦ choose (Nat.beq j 0) initial
      (nextState (rest (Nat.sub j (getPacked parents j))) (getPacked steps j))) fuel i

private def stateAt (i : Nat) : State := pathAux 64 (getPacked jobs i)

private def children (i : Nat) : List Nat :=
  let start := getPacked offsets i
  (List.range (Nat.sub (getPacked offsets (Nat.add i 1)) start)).map
    (fun k ↦ Nat.sub i (getPacked edges (Nat.add start k)))

private def orderedChildren (i : Nat) : Bool :=
  (children i).all (fun child ↦ Nat.blt child i)

private def frontier (i : Nat) : List State := (children i).map stateAt

private def forceFrontier {α : Type} (xs : List State) (k : List State → α) : α :=
  List.rec (motive := fun _ ↦ (List State → α) → α) (fun f ↦ f [])
    (fun x _ rest f ↦ forceState x (fun t ↦ rest (fun ts ↦ f (t :: ts)))) xs k

private theorem forceFrontier_eq {α : Type} (xs : List State) (k : List State → α) :
    forceFrontier xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    change forceState x (fun t ↦ forceFrontier xs (fun ts ↦ k (t :: ts))) = _
    rw [forceState_eq, ih]

private abbrev evaluated (i : Nat) : Nat :=
  forceFrontier (frontier i) fun states ↦ forceState (stateAt i) fun s ↦ checkedCount states s

private theorem evaluated_eq (i : Nat) : evaluated i = checkedCount (frontier i) (stateAt i) := by
  rw [evaluated, forceFrontier_eq, forceState_eq]

private abbrev Valid (i : Nat) : Prop := evaluated i ≠ 0

private def CheckedRange (start size : Nat) : Prop :=
  Nat.rec (motive := fun _ ↦ Nat → Prop) (fun _ ↦ True)
    (fun _ rest i ↦ Valid i ∧ rest (i+1)) size start

private theorem range_zero (i : Nat) : CheckedRange i 0 := True.intro

private theorem range_succ {i n : Nat} (head : Valid i) (tail : CheckedRange (i+1) n) :
    CheckedRange i (n+1) := ⟨head, tail⟩

private theorem range_get {start size i : Nat} (facts : CheckedRange start size)
    (lo : start ≤ i) (hi : i < start+size) : Valid i := by
  induction size generalizing start with
  | zero => omega
  | succ n ih =>
    obtain ⟨head,tail⟩ := facts
    by_cases h : start = i
    · exact h ▸ head
    · exact ih tail (by omega) (by omega)

private theorem range_join {start left right : Nat} (first : CheckedRange start left)
    (rest : CheckedRange (start+left) right) : CheckedRange start (left+right) := by
  induction left generalizing start with
  | zero => simpa only [Nat.zero_add, Nat.add_zero] using rest
  | succ n ih =>
    obtain ⟨head,tail⟩ := first
    have h : start+(n+1) = start+1+n := by omega
    have next := ih tail (h ▸ rest)
    rw [show n+1+right = (n+right)+1 by omega]
    exact range_succ head next

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_links : (List.range 477).all orderedChildren = true := by decide +kernel

private theorem child_lt {i j : Nat} (hi : i < 477) (hj : j ∈ children i) : j < i :=
  TernaryCheck.blt_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp all_links i
    (List.mem_range.mpr hi)) j hj)

private theorem close_search (checked : CheckedRange 0 477) (i : Nat) (hi : i < 477) :
    Dead (stateAt i) := by
  induction i using Nat.strong_induction_on with
  | h i smaller =>
    have valid := range_get checked (Nat.zero_le i) hi
    change evaluated i ≠ 0 at valid
    rw [evaluated_eq] at valid
    apply H4FourCases.step (Q := fun _ ↦ False) (stateAt i) (frontier i) valid
    intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    exact smaller j (child_lt hi hj) ((child_lt hi hj).trans hi)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange0 : CheckedRange 0 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange24 : CheckedRange 24 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange48 : CheckedRange 48 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange72 : CheckedRange 72 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange96 : CheckedRange 96 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange120 : CheckedRange 120 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange144 : CheckedRange 144 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange168 : CheckedRange 168 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange192 : CheckedRange 192 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange216 : CheckedRange 216 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange240 : CheckedRange 240 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange264 : CheckedRange 264 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange288 : CheckedRange 288 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange312 : CheckedRange 312 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange336 : CheckedRange 336 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange360 : CheckedRange 360 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange384 : CheckedRange 384 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange408 : CheckedRange 408 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange432 : CheckedRange 432 24 := by
  iterate 24
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRange456 : CheckedRange 456 21 := by
  iterate 21
    refine range_succ ?_ ?_
    · decide +kernel
  exact range_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem certificates : CheckedRange 0 477 := by
  exact (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join (range_join checkedRange0 checkedRange24) checkedRange48) checkedRange72) checkedRange96) checkedRange120) checkedRange144) checkedRange168) checkedRange192) checkedRange216) checkedRange240) checkedRange264) checkedRange288) checkedRange312) checkedRange336) checkedRange360) checkedRange384) checkedRange408) checkedRange432) checkedRange456)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem from_checks (checks : CheckedRange 0 477) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1.H3 := by
  intro p hp h400 hp3 far T allowed balance w listed equal
  have exclude (i : ℕ) (hi : i < 477) (s : State) (eq : stateAt i = s)
      {L : Finset ℕ} (fixed : T.filter (· ≤ s.2.2.2.1) = L)
      (aligned : H4FourCases.MatchesPrefix L s) : False := by
    have dead := close_search checks i hi
    rw [eq] at dead
    apply dead p hp h400 hp3 far T allowed balance
    change H4FourCases.MatchesPrefix (T.filter (· ≤ s.2.2.2.1)) s
    rwa [fixed]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine exclude 470 (by decide) H4FourCases.state1496 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 250 (by decide) H4FourCases.state1164 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 236 (by decide) H4FourCases.state1039 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 234 (by decide) H4FourCases.state1037 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 15 (by decide) H4FourCases.state22 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 251 (by decide) H4FourCases.state1167 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 233 (by decide) H4FourCases.state1035 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 235 (by decide) H4FourCases.state1038 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 474 (by decide) H4FourCases.state1553 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 120 (by decide) H4FourCases.state238 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 253 (by decide) H4FourCases.state1171 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 117 (by decide) H4FourCases.state215 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 0 (by decide) H4FourCases.state1 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 476 (by decide) H4FourCases.state1885 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 254 (by decide) H4FourCases.state1275 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel
  · refine exclude 475 (by decide) H4FourCases.state1560 ?_ equal ?_
    · decide +kernel
    · unfold H4FourCases.MatchesPrefix
      decide +kernel

theorem bound : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1.H3 := from_checks certificates

end
end H4Without23

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1.H3 := H4Without23.bound
