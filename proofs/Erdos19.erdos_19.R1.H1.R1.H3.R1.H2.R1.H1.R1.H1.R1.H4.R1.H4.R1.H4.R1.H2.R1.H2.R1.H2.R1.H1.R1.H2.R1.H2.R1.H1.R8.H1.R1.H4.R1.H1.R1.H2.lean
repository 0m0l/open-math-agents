import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8_H1_R1_H4_R1_H1_R1

/-! Verify the palettes for the final three blocks. -/

/- Decode compact actions for the three final blocks. -/

namespace E19InsideLowCompact

private def words (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % 2^width :: words width n (data >>> width)

private def action (x : Nat) : Nat :=
  if x.testBit 0 then 4096 + x/2 else x/2

private def middle : Nat → List Nat → List (Sum Nat (List Nat)) × List Nat
  | 0, data => ([],data)
  | _+1, [] => ([],[])
  | n+1, tag::data =>
    if tag.testBit 0 then
      let (rest,remain) := middle n data
      (.inl (tag/2)::rest,remain)
    else
      let k := tag/2
      let (rest,remain) := middle n (data.drop k)
      (.inr ((data.take k).map action)::rest,remain)

private def first : Nat → List Nat → List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep
  | 0, _ => []
  | _+1, [] => []
  | n+1, tag::data =>
    if tag.testBit 0 then
      .inl (tag/2)::first n data
    else
      let (steps,remain) := middle (tag/2) data
      .inr steps::first n remain

def decode (n : Nat) (chunks : List (Nat × Nat × Nat)) : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  first n (chunks.flatMap fun (n,width,packed) => words width n packed)

end E19InsideLowCompact

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (108579643735426, [(6,0x43020400b001002a00400a202002480020520)]),
  (88835529213315, [(6,0x803080080a802002880010a080082500002520)]),
  (20910884038149, [(4,0xb020004a800402880040940)]),
  (102136911311885, [(3,0x2c102002880004940)]),
  (110550994494992, [(6,0x43040008c08000aa000049400082480002520)]),
  (84818525283473, [(3,0x80c100402880800520)]),
  (45183816699032, [(3,0x2c100802c00400520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(64,12,0x800000000000600000095f00600000000000300900500600700500400396000400c000000009001004960002008c3fc3f2ff00000000d00100400900100400b00100496000200900900300300300ac3fc3f2ff01464f64f64f64f),(9,12,0x6aff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (64633496618370, [(6,0xb080010c081002c00200a2002028200088c0)]),
  (66306428177290, [(3,0x200c800082880004940)]),
  (66615798667553, [(3,0x2000c200042a00800940)]),
  (72265778372900, [(3,0x20c802002822000940)]),
  (21455850113102, [(3,0x20c201002820004940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(32,12,0x664f64f64f00565000400365000400700900400c64f64f000000001001004001002001002a8364f00e2ff),(17,12,0x64f64f64f64f64f00064f64f00800000064f006000a9f64f006)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (50872597382661, [(7,0x10c100013020800b002012a00100a2002025010008c0)]),
  (35810414307854, [(4,0x2003200400a201002820200940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(52,12,0xb07000000000008000000000006000a9f00000000800000095f00600000000000100100400300100100600396000400cc3fc3f000000001001004001001004960002c3fc3f00e2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (64633538624898, [(8,0x103200002c200043020200b000802a00200a0820024800088c0)]),
  (62447250146691, [(6,0x2003040800c080202a02000a2000124800208c0)]),
  (72997693281425, [(3,0x80c100402c000108c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(51,12,0xb0700000000000800000000000600000000000600000095f00600000000000300100400196000400ac3fc3f000000000001005001006003003004001960004a83c3fc3f0122ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 10 [(19,12,0x600000000000600000095f006a83c3fc3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(12,12,0x600000095f006)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(16,12,0x600000000000600000095f006)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x95f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9f000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaff000000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07000000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_592_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 592, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 592, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_592_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (22033646916612, [(3,0x20c208002840800940)]),
  (75970056167577, [(5,0x800c200202840080a08000a500010540)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(64,12,0x63f63f00000000000063f63f00000096100a63f63f00000095f00a63f00000000064000196200664000396000600c63f63f2ff2ff63f00000000064000396200664000396000663f63f2ff2ff01463f63f63f63f00f00f00f00f00f00f00f00f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (38210899557762, [(5,0x2c800402880400a100802820004940)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(40,12,0x64f64f64f64f64f00064f64f008000a9f64f64f00800000064f00600000095f00664f64f64f00165065000600165000400196000400c64f64f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (64599178624386, [(4,0xb200400a100802820c00920)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(35,12,0xb0700000000000800000000000600000096100600000095f00600000000000196200400196000400ac3fc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_2336

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 6 [(12,12,0x96100600000095f006)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 2336] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_2336
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 7 [(16,12,0x600000096100600000095f006)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x95f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x961)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9f000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07000000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_704_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 704, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 704, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_704_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_832_2240

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 10 [(19,12,0x600000096100600000095f006a8363f63f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 832, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 832, 2240] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_832_2240
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_832_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x63f63f00000095f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 832, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 832, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_832_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_832_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x63f63f000000961)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 832, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 832, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_832_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_832_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9f000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 832, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 832, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_832_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_832_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 832, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 832, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_832_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_832_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 832, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 832, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_832_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_832_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 832, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 832, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_832_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_832_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 832, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 832, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_832_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2240_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,12,0x95f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2240, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2240, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2240_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2240_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,4,0xf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2240, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2240, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2240_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2240_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,4,0xff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2240, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2240, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2240_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2240_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,4,0xfff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2240, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2240, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2240_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2368_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,12,0x63f00095f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2368, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2368, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2368_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2368_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,11,0x18fc0000f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2368, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2368, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2368_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2368_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 3 [(3,4,0xff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2368, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2368, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2368_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2568_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2568, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2568, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2568_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2568_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2568, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2568, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2568_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2576_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2576, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2576, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2576_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2576_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2576, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2576, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2576_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2592_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2592, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2592, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2592_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2592_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2592, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2592, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2592_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_176_2624_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 176, 2624, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 176, 2624, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_176_2624_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_530

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (85387257068930, [(15,0x2c800103080200a800012900040a2004015000105080101410100502020128001044800810900023080140c10090244)]),
  (55952720106883, [(20,0x23400200c800803100200c20200288010054000114204005040401409000490000914080044820011104084240010d002003080040c102002a00008910800224)]),
  (35604401263620, [(14,0x1003100008c200012a0020050800414080204a0080124004045000810902003408000c204003040900920080224)]),
  (30381190193415, [(10,0x43080040b002002a0001054000214200024a002011408004480011110004244)]),
  (54136356997389, [(19,0x4c401003080010b000102a00004a20001150100050440094080024a0c001241000450002112000244440010910003080008a808002480008910004224)]),
  (57731806464526, [(17,0x200d008003200040c400102c00400a4000094200204a0002124004045001011204004440080d000403084000a800202480010910004224)]),
  (89110517884432, [(10,0x403400040c80000ac00080504000928220045010010920003080040a80200248)]),
  (97444992391954, [(4,0x1011100203040040a80004248)]),
  (70439080835604, [(4,0x10029000045024001240010304)]),
  (30321602466326, [(3,0x100a400081500040490)]),
  (35390804865177, [(9,0x400d000043100080b00010288001054080014200044a00100c10100248)]),
  (101166079463578, [(6,0x4003080020a2020012808003400020c100802a0)]),
  (109663678187933, [(9,0x1000b000102900020a20008142040050440012800804908001090040340)]),
  (41619039228319, [(4,0x1030820005080800d008002a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 35 [(64,12,0x900900b0e04843083c0c403000030030090030220df0610030030030033623620053203083c0c4030030000b00300300500300300300b06202c00300300300336236200500b4843c0c4030030000300300300500300300300906202c0df03a),(64,12,0x3083c0c4030030001e00b00536236200900500b320484308c4030030000900500900502200300300336200900500b3204843083c030030000300300300302200300300336200900500b3204843083c0c403000030030030050220030030030e0),(64,12,0x36200ad9f31f4833073bfc3f2ff2ff003003362362009009da03203083c0c4030030001a00300300336200b00500b3204843c0c4030030001a003003003362362009009da03204843083c0c4030030001e003003003362362009005da0320484),(64,12,0x30221250030010013620070010013204843083c0c403000010010010030227a30610030010030013623620010014843c0c4030030000100100100100300900100106202c243038000000d9fd9f36136100b00900936236200ab00005005362),(64,12,0x33623620090010013204843083c0c4030030001e0010030013623620090010013204843083c0c4030030001e00b009362362007001001320484308c403003000010010010010220030030033620090090033204843083c0300300003003003),(64,12,0x900900900906200f02a034000000da3da336136100b00900736236200ab0000900136236200ada331f4833073bfc3f2ff2ff0010013623620070010013203083c0c4030030001a0010030013620070010013204843c0c4030030001a001003),(64,12,0x30000b00900b00902200d00d0053623620090050094843083c0c40300009005005005005024061015e080050053623620053e04843083c0c4030001500500500500500500f00506202c00b00b009009362362009484308c4030000900b009009),(64,12,0x3c0c4030001a00b005362362009005009484308c4030000900500900501e00b0050053620090050094843083c030000900b00900501e00b00b0053620090050094843083c0c4000b00d00500501e00b00b0093623620090090094843083c0c40),(64,12,0x936236200ab0000500536236200a3df4833073bfc3f2ff5940093623620090090093083c0c4030001600b00500536200b0050154843c0c4030001600d0090093623620090090094843083c0c4030001a518005005362362009005009484308),(64,12,0x30000b00300300300300300300306202800b00b00900936236200b484c4030030000900d009009009009009009062028003e08003017362362544320484308c4030030000300300300300300300300306202c03600000000000036136100b009),(64,12,0x1c00300b00936200900b320484308c4030000300300301c00300b009362362009544320484308c4030030000300300302000300d003362362009544320484308c4030030000300300300300300302606100300b003017362362320308c40300),(64,12,0x320484c4030030001600d003009362362009544320484308c4030030001a518003009362362009544320484308c4030030001a00300300936200900b32048430830030000300300300301e00300b00936200900b320484308c40300003003003),(64,12,0x2540030260030010033623620010010013204843083c0c4030030000100100100300300102a06103400000000000036136100b00900936236200a54331f483307c3f2ff2ff594009362362009544320308c4030030001600b00301b36200b00b),(64,12,0x50110033204843083c03003000030030030200030030033620054260033204843083c0c403000030030050200030010013620010010013204843083c0c40300001001003020003003003362362d40db40033204843083c0c40300300003003),(64,12,0xa00300100336236200a31f4833073bfc3f2ff2ff0010013623620010010013203083c0c4030030001a0010030013620010010033204843c0c4030030001a169015005362362001001001320484308c40300300001001001020003003003362),(64,12,0x13620010010014843c0c4030000100100100301e003003003362362009db40034843c0c4030030000300b0030200030010033623620010010014843c0c40300300001001003003001024061030e07e07000000361361d3fe08001001362362),(64,12,0x30030001a0010030013623620010010014843c0c4030030001a00b005362362001001001484c4030030000100100101c00300300336200500b0034843c030030000300300301c00300300336200500b0034843c0c4030000300300501c003001),(64,12,0x3620050033203083c0c40300300019003003003003024061030000000000000361361d3f00b00100136236200a00300100336236200a4833bfc3f2ff2ff0010013623620010010013c0c403003000160010030033623620010010014843c0c40),(64,12,0x33203083c030030000b00300301c0030030033620050033203083c0c4030000b00300300501e0030030033625840033203083c0c4030000300300b00301e0030030033623625840033203083c0c4030030000b00300b003022003003003362),(64,12,0x3bfc3f2ff2ff00b00b01b3625840193203c0c403003000160030030033623625840033203083c0c4030030001a0030030033623620050033203083c0c4030030001a00b005362362005017320308c4030030000b01900501c003003003362005),(64,12,0x3620090010010013204843083c0c4030030001e0030033620090050190033204843083c030030000300300302000300336200d0054260033204843083c0c4030000300301e0ef02c06100000000000036136158300300300336236200a31f307),(64,12,0x4843083c030030000300301e028000000daf36136100d009362362008b00005362362008dafdaf31f4833073bfc3f2ff2ff0013623620090010010013203083c0c4030030001a0010033620190010010013204843c0c4030030001a001003362),(64,12,0x24000000db336136100b007362362008b00007362362008db3db331f4833073bfc3f2ff2ff003003362007007db40033204843c0c4030030001a003003362362009009db40033204843083c0c4030030001e253003003362009009db4003320),(64,12,0x36200631f4833073bfc3f2ff0010033620090010010013204843083c0c4030001a0010013620090010010013204843083c0c4030001a00b362007001001001320484308c4030000100101a00300300900900b0033204843083c030000300301a),(64,12,0x1600300336200de184260033204843083c0c4030001a0030033620090054260033204843083c0c4030001a00b36200700500b009320484308c4030000500d00501c0240000003ef36100b007362006b0000136200600b001001362008003001),(64,12,0x160030033620090090190033204843083c030030001a0030033620090050110033204843083c030030001a02400000000036100b007362006b0000536200642500300336200631f4833073bfc3f2ff00300300700500b0033204843c0c40300),(64,12,0x30030001a005362362009001001001320484308c4030030001a02400000000036100900936200646100baa436200600300336200631f4833073bf2ff2ff0033620090090130033203083c030030001600300300b46200b0033204843c0300300),(64,12,0x20000553361361009362362006b0000536236200800b36236200601501536236200831f483307c3f2ff2ff362362007001001001320308c40300300016005362007001001001320484c40300300016009362362009001001001320484308c40),(64,12,0x100136200600100336200631f4833bfc3f2ff2ff01cd4f000000361361e17e17001aa436236200800100336236200831f4833073bfc3f2ff2ff02051700000036136146951700100136236200800100336236200831f4833073bfc3f2ff2ff),(64,12,0x36136100a000000aa336136100a0000003df36136100a31f4833073bfc3f2ff2ff59300036136159400936236200800136236200600100136236200800136236200631f3073bfc3f2ff2ff01cd4f00000036100b015007362008005001362006),(15,12,0x361361b0700000036136100aaff000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 530] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 530] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_530
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_532

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (88170852030977, [(16,0x23200808c200042c00010a80004290020854008014100105020021282008490008112020044408010902103400200c201002a0)]),
  (73544873286147, [(16,0x23400200c802003101000b000042900010a2004815004005040081281000490200112080044410210900203400200c080202a0)]),
  (35603403037700, [(12,0x1003100020c200012a0020050800414080204a008012400404500800d020003080400a80340248)]),
  (92091951393031, [(18,0x83200020c400043080040b000202900010a20004150000850800414080024a0024114000444401010900303400080c200103020100a80100248)]),
  (42013824715658, [(13,0x2000c400102c00800a800401420008504000928080045000411102004240800d000403080400a80002248)]),
  (62932450029837, [(15,0x400c200042c00040a8000128800045404001410002502c001241000450001112000244440010910003080008c08800248)]),
  (92916175408526, [(16,0x2803400040c400083080040b000082900080a2000094202004a0002124004045010011100204240100c200043020800a80020248)]),
  (45130052772112, [(3,0x100d000041122000308)]),
  (100690615079446, [(4,0x20034000404500200d000102a0)]),
  (941365141783, [(4,0x10028800205048001142000308)]),
  (42218631827487, [(3,0x10c201001410002450)]),
  (98000449932451, [(3,0x405080401240080340)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(64,12,0x7c62c620070090074843083c0c4030000700700700b00702400f00d007007007c62c6200b00b4843083c0c4030000b00700b00700b00700700701002c00d007005005c62c62009484308c4030000700500900500500500700901000702a034),(64,12,0x7005007484308c4030000700500900501e00d005005c6200b00500b4843083c030000b00d00b00501e00d007005c620070050074843083c0c4000500900500501e00d007007c62c620070090074843083c0c4030000700700700b02200d007),(64,12,0xc6200a3df4833073bfc3f2ff00700bc62c6200700b0073083c0c40300016007005005c620070050074843c0c40300016d5000900bc62c6200900900b4843083c0c4030001a007005005c62c620070050074843083c0c4030001a00d005c62c62),(64,12,0x101002800d001005001c62c62001484c40300300001001001001005001001001010028003003003007c62c62003c62484308c4030030000300700300300700300300301002c036000000000000c61c61007007007c62c6200ab00005005c62),(64,12,0x484308c4030000100100101c003001001c62c62001001c62484308c40300300007001001020003001003c62c62001001c62484308c4030030000100900100100900102600f011001005001c62c62c62308c40300300007001001001005001001),(64,12,0x1c62c62001001c62484308c4030030001a001005001c62c62518001c62484308c4030030001a003003001c62001001c6248430830030000100d00100101e00d007005c62009007c62484308c4030000500900501c003001001c62001001c62),(64,12,0xc6200b003003c624843083c0c4030030000300700300700302800f034000000000000c61c61001003001c62c6200a543c61483307c3f2ff2ff001001c62c62001001c62308c40300300016007005005c62009007c62484c40300300016001003),(64,12,0x3c030030000300d00302000d007007c6200b00700bc624843083c0c4030000720800702000300300bc6200b003003c624843083c0c40300003003003020003003007c62c6200b003003c624843083c0c40300300007003003024003003003c62),(64,12,0xac614833073bfc3f2ff2ff00300bc62c6200b003003c623083c0c4030030001a007007007c6250800700d5284843c0c4030030001a207003003c62c62508003003c62484308c4030030000300700302000300300bc6200b003003c62484308),(64,12,0x3c0c4030000100100100101e00d001001c62c620010010074843c0c4030030000100100102000d001007c62c620010010074843c0c4030030000100100100700102400f030507507000000c61c61507003003007c62c6200a003003003c62c62),(64,12,0xc625380010010074843c0c4030030001a00d005c62c62001001007484c4030030000100100101c00d005001c6200100100b4843c030030000100100101c00d007005c620050070074843c0c4030000900500501c00f001001c6200100100b484),(64,12,0xc4030030000700100100700102400f030000000000000c61c61d3f00d001001c62c6200a00d007007c62c6200a4833bfc3f2ff2ff001001c62c620010010073c0c40300300016001009001c62c620010010134843c0c4030030001a001005001),(64,12,0x1700100101c011007005c62005007c623083c0c4030000700900500501e003001001c62001003c623083c0c4030000100100100101e003001001c62c62009003c623083c0c40300300007007001001022003001003c62c62001003c623083c0),(64,12,0x7c62009007c623c0c40300300016001003001c62c62009003c623083c0c4030030001a001005001c62c62001007c623083c0c4030030001a003003c62c62001003c62308c4030030000700100101c003003001c62001003c623083c0300300),(64,12,0x4843083c0c4030030001e003003c62001001001003c624843083c030030000100d00102000d007c62007009007007c624843083c0c4030000700701e0ef02c00f000000000000c61c61583003003003c62c6200ac613073bfc3f2ff2ff007007),(64,12,0x101e028000000dafc61c61001003c62c62008b00009c62c62008dafd21c614833073bfc3f2ff2ff003c62c62001001001003c623083c0c4030030001a007007c62007009007007c624843c0c4030030001a001007c62c62007001001007c62),(64,12,0x1001c62c62008b00001c62c62008d25db3c614833073bfc3f2ff2ff007007c62007009007007c624843c0c4030030001a001001c62c62007001001007c624843083c0c4030030001e253003001c62001001001003c624843083c030030000d),(64,12,0xc3f2ff001001c62001001001003c624843083c0c4030001a001001c6200b00100100bc624843083c0c4030001a003c62001001001003c62484308c4030000100101a003001001001001003c624843083c030000100101a024000000db3c61c61),(64,12,0xd26013c624843083c0c4030001a007005c62007005d26007c624843083c0c4030001a00dc62007005007007c62484308c4030000500900501c0240000003efc61001001c62006b00001c62006003001001c62008003003c62006c614833073bf),(64,12,0x1003c624843083c030030001a005001c6200b00100100bc624843083c030030001a024000000000c61007007c62006b00005c62006d2500d007c62006c614833073bfc3f2ff007005007005007007c624843c0c40300016d50015c62009009),(64,12,0x7001001007c62484308c4030030001a024000000000c61003001c62006d61003001c62006003003c62006c614833073bf2ff2ff001c62001001001003c623083c030030001600d00d00dd4000d00dc624843c0300300016003001c62001001),(64,12,0xc62c62006b00005c62c62008003c62c62006003003c62c62008c61483307c3f2ff2ffc62c62001001001003c62308c40300300016005c62007005007007c62484c40300300016003c62c62001001001003c62484308c4030030001a005c62c62),(64,12,0xc62006c614833bfc3f2ff2ff01cd4f000000c61c61d69d3f001001c62c62008003003c62c62008c614833073bfc3f2ff2ff020517000000c61c61517517001001c62c62008007007c62c62008c614833073bfc3f2ff2ff020000553c61c61003),(64,12,0xc61c6100a000000a9fc61c6100ac614833073bfc3f2ff2ff593000c61c61001001c62c62008001c62c62006001001c62c62008003c62c62006c613073bfc3f2ff2ff01cd4f000000c61007007007c62008005005c62006007007c62006007007),(21,12,0xc61c61b07000000c61c6100aaff000000c61c6100a000000aa3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 532] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 532] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_532
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_548

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (2765456246147, [(14,0x23400200c800202a00010a102002820100540100141100049080011408004480800c200803022000a40004250)]),
  (53197870765060, [(12,0x12a00004a100801420010504040128020049001011405004480800d020003080020c08010290)]),
  (36300347116553, [(15,0x2000d008003200020c10000b020004a8000228200405400141410040502400128002049002011202003400040c22000302)]),
  (13426522393482, [(15,0x2000d008003040008c080102c00800a80000a840100508002141000450200092808004500100c200023020400a41000250)]),
  (13751338207886, [(16,0x803402800c804003040008c080802c00400a801002820002508080128000849001011400404480040d000083022000a40200250)]),
  (54177434214672, [(8,0xac00002a08008140880049080011400104480010a40400250)]),
  (53103413479697, [(7,0x90c101002c02000a1000215008004a00100a40010250)]),
  (35872341252882, [(8,0x403400004c80010284000250202011402004481000d00010290)]),
  (82249463202707, [(4,0x10030201805400200a40080250)]),
  (28709749107477, [(4,0x40030200085040201140002290)]),
  (17970817638553, [(6,0x1002c00080a1000415010005088001408008490)]),
  (42214224300315, [(5,0x20c080102c000045400011410040250)]),
  (21492461147552, [(3,0x10a101001420200340)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 34 [(64,12,0x13f000900b0010094843083c0c4000100b00900101e79f00f00f001001da0da00070070014843c0c403000010010070070010017a0010010028001001da0da00070070070014843083c0c403000010070010070010017a001001002c0340df),(64,12,0xc40300016001da0da00070170070010014843083c0c4030001a518da0da000700700700700b4843083c0c4030001a007554007007007007009484308c4030000d00700700701e001da0da0c9000b0010014843083c030000100900100b01e001),(64,12,0x3c03003000010030010030010017a001001002c036000000d9fd9f000000b08da0da000700700a001da0da000700700a001001da0da000900a4833073bfc3f2ff001da000d01100d0010013083c0c40300016009da0da00070070070094843c0),(64,12,0x94843083c030000100b00301c79f00f00f009009da0da00090090093083c030030000900300f0030030037a0010010028001001da0da0007007da04843c03003000010010070030010017a0010010028001001da0da0007007da0009484308),(64,12,0xda0007013007da0c804843083c030030001a00fda0da0007007007da000b4843083c030030001a007554007007007da000948430830030000d00300300701e001001da0007007da00094843083c030000300100700301e0010013f0009009da0),(64,12,0x3f0005003da00010054843083c0c4030000100300102079f00f00f034000000d9fd9f000000009da0da000700700ad9fc7f4833073bf2ff2ff001da000d01100dda0c803083c0300300016009da0da0007007da00094843c0300300016001da0),(64,12,0x3da00030094843c0c4030030001a207007554005005003544003005484308c40300300005003003020001da0da0005003da00010014843083c0300300001009001020001001da0007003da00010014843083c0c40300003001003020001001),(64,12,0x10013f0005001da00014843c0c4030000100500300101e79f00f00f030507507d9fd9f000000507d9f001001da0da096200a001001da0da000500a4833073bfc3f2ff2ff001da00050050055ec0010013083c0c4030030001a009da0da0007),(64,12,0x3c0c4030030001a005da0da0005005005da00074843c0c4030030001a005554005005003da0003484c4030030000500300501c001da0da0005001da00014843c030030000100100501c001001da0007001da00014843c0c4030000100700301c),(64,12,0x300f00301e0050053f00050030030053083c0c4030000300500300301e79f00f00f030000000d9fd9f000000d3fd9f001001da0da000700a4833bfc3f2ff2ff001da0005005001da00013c0c40300300016001da0da0005005001da0001484),(64,12,0x30053083c0c4030030001a0055fcda000500500500f0053083c0c4030030001a005554005005003003005308c4030030000900300501c005da0da00050030030053083c030030000900300501c009009da00090030030093083c0c40300009),(64,12,0x30000300501a0013f0009001da00010054843083c030000100501a02479f00f00f000000d9fd9f00000058300f00fda0da096200a005005da0da000500a3073bfc3f2ff2ff009da0da00090090190093c0c40300300016005da0da0005005003),(64,12,0x3ef0000093f00090060013f0005006d9f0010013f00060050053f00050084833073bfc3f2ff0013f0005e18001da00010054843083c0c4030001a0053f000500b005da000f0054843083c0c4030001a005005009003da0003005484308c40),(64,12,0xab00064833073bfc3f2ff009da0007003da00030094843c0c40300016001da0013007001da00010014843083c0c4030001a00fda0007007007da000700b4843083c0c4030001a007007007003da0003009484308c4030000300300701c024000),(64,12,0x300300016da0da0009009da00150094843c0300300016da0da0005e18001da00010014843083c030030001ada0da000500b005da00150054843083c030030001a024000000d9f000009da0007006001da0007006d9f001001da0007008001001),(64,12,0x5007003da0003005484308c4030030001a554005005007005da0007005484308c4030030001a024000d9fd9fc8fda0da0c90006001da0da0005008d9f001da0da0962008001da0da00064833073bf2ff2ffda0005015001da00010013083c0),(64,12,0xda0007008005da0da00050084833073bfc3f2ff2ff020000553000000554007007006e9fd9f007554007006005554005006483307c3f2ff2ff00500500d005da000d005308c40300300016554007007003da0003009484c40300300016554005),(64,12,0xd4fd9fd9f000009da0da0007008da0da0007006d9fd50da0da0006009da0da00090084833bfc3f2ff2ff01cd4fd9fd9f000000e17e17d9f001da0da0962008001da0da00050084833073bfc3f2ff2ff020517d9fd9f000000517517d9f00fda0),(64,12,0xd9fd9f000000b07d9fd9f00000000aaffd9fd9f00000000ad9f000000d9fd9f96100a000000d9fd9f95f00a4833073bfc3f2ff2ff593d9f000000594da000d017008da0005005006d9f001da0962006001da00050063073bfc3f2ff2ff01c),(1,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 548] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 548] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_548
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_580

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (32629991160962, [(14,0x2003400002c800103040010c080802a00040a100102820100540004142004050404014080204a00008c20400290)]),
  (55542014379395, [(10,0x23400200c808002a00010a10040150000250440012420004500011120200308)]),
  (54544812804746, [(10,0x403402000c108023020800a80002141000450200092808004500100c20002302)]),
  (13751341353486, [(16,0x803402000c804003040008c080102c00400a8010028200805400009420080504008128000849001011400404480080c20008302)]),
  (62947757433104, [(13,0x4d008003200100c08000ac00400a100201410020502200124200045000411202003084000c08004290)]),
  (35775030942482, [(5,0x20c1001014102004480100c08800290)]),
  (105623486482580, [(3,0x10a100041280080448)]),
  (67713342378518, [(6,0xb202000c100012c004004a00101140080290)]),
  (27329644208407, [(4,0x8030400805020021282000448)]),
  (79543066304665, [(6,0x202840040a0840014220005020021240010450)]),
  (59246121882015, [(5,0x200050800412802004500101120040290)]),
  (26526424064163, [(5,0x400b0000228400805081800c08200290)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(64,12,0x1e0090093f000b009da4c804843083c030000900901501c00f00f00f001001da4da4001001da44843c0300300001001001001009009010010010028009009da4da400b009da4c804843083c03003002ec01700924400900901001001002c034),(64,12,0x4843c0300300016001da4da400b001009da40014843083c030030001a001da4da4001001009da40014843083c030030001a00155400100100fda400148430830030000100100100101e00900fda4009009da4c804843083c030001500900900f),(64,12,0x70050050200070073f0007007da40090074843083c0c4030000700700702000f00f00f034243000000da3da3000000009da4da400f00900ada3c7f4833073bf2ff2ff001da4001001eacda40013083c0300300016001da4da4001017da4001),(64,12,0x9da4da400900a007007da4da400700a4833073bfc3f2ff2ff2eb007da4da4007007da40170074843c0c4030030001a207243007da4da4009007da40090074843083c0300300007007007020005007da4005005da40090074843083c0c40300),(64,12,0x30000100100101c003da4da4009003da40034843c030030000300300901c003003da4005003da40034843c0c4030000300500501c0030033f0007003da40034843c0c4030000300900700301e00f00f00f030507507da3da3000000507da3009),(64,12,0xd3fda3001001da4da400100a4833bfc3f2ff2ff001da4001001001da40013c0c40300300016001da4da4005001001da40014843c0c4030030001a001da4da4001001001da40014843c0c4030030001a001554001001001da4001484c40300),(64,12,0x3f0007007003da40030074843083c0c4030001a0093f0011009518da4009de44843083c0c4030001a007007007007da400d007484308c4030000701101a0033f0007003da40030074843083c030000300901a02400f00f00f000000da3da3000),(64,12,0x3da40030074843083c0c4030001a518da4005009005da40090134843083c0c4030001a005005007005da4de6007484308c4030000700500501c0240000003ef0000073f00070060033f0007006da30030033f0006de34833073bfc3f2ff003),(64,12,0x3da40030074843083c030030001ada4da4009009518da40090134843083c030030001a024000000da3000007da4007006003da4005006da3de5007007ab00064833073bfc3f2ff007da4007007da40130074843c0c40300016003da4005007),(64,12,0x1484308c4030030001a024000da3da3c8fda4da4009006003da4da4c90008da3003da4da4009008007da4da40064833073bf2ff2ffda4c90007003da40030073083c0300300016da4da4007007da40130074843c0300300016da4da4009007),(64,12,0x1554001001008da3001554001006001554007006483307c3f2ff2ff001001007001da4001001308c40300300016554001007001da4001001484c40300300016554005001007001da4001001484308c4030030001a554001001518001da4001),(64,12,0x4833bfc3f2ff2ff01cd4fda3da3000000e17e17da3001da4da4001008001da4da40070084833073bfc3f2ff2ff020517da3da3000000517517da3001da4da4001008001da4da49600084833073bfc3f2ff2ff020000553000000554007007006),(64,12,0xda3da396100a000000da3da395f00a4833073bfc3f2ff2ff593da3000000eabda4001001006da3001da4001006001da40070063073bfc3f2ff2ff01cd4fda3da3000007da4da4007008da4da4001006da3001da4da4006001da4da4007008),(20,12,0xda3da3000000b07da3da300000000aaffda3da300000000ada3000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 580] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 580] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_580
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_584

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (50187817467266, [(14,0x2003400040c200103040010c080802a00200a100401500010508010141010050201012800404900040c10400290)]),
  (44401702247428, [(14,0x1003100020c200023040002c080012a00004a100801500200508004141001050208012420003040040a80200290)]),
  (80273430252553, [(13,0x2000c400013080020c10000b020004a80010150001050401014090004a008012400803048000c08100290)]),
  (6829452626826, [(16,0x803202000c400023020040b000802a00800a10080150010050800214100045020009280a004500010c100403021000a80100290)]),
  (89320787816717, [(8,0x13100400c20080b040010b0000115000024a080012400022a0)]),
  (40483212560910, [(7,0x200d0040030400204a000212400404500010c090002a0)]),
  (71518365394448, [(10,0x13400008c08000ac00400a10020142008050420012420004500400c080102a0)]),
  (44571123929874, [(6,0x23100020c1004014200204900080c11000302)]),
  (67714013467158, [(7,0x800d008003040004b0020014204004a00101142000290)]),
  (61950880260249, [(3,0x20c800202840010450)]),
  (57460492259482, [(8,0x4003080400b00010284002050200111400083042000c084002a0)]),
  (59246121882015, [(6,0x103080008a8080014204005040801140010290)]),
  (74260831901088, [(3,0x4c101002c00010290)]),
  (70506888924323, [(6,0x803080800b0022014201004900200c09000290)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,11,0xa0040d01100e05c038077c1211843c000e01c0380703403c0780f01e0040380300200400be0908c21e030000200c0080100e040080100200a28400700a014028057c1211843c06000140380500a01c0801002004014030),(64,11,0x360640380a7bf20d83bbf5ff6500080100201df0308780c0009007006004008077c1211e030002401c0180300600403be0908c21e030002c01c0180100200403be0908c21e030002c0040280500201df0484610c0000801),(64,12,0x7007484308c4000700700701800f00f00f00fe08007003003003003003484308c4030000300300300300701001001001002800b00700701500b007007484308c4030000700700700b007010010010010028030000000000000000000007007),(64,12,0xc3f2ff594003003003007003308c40300012007003003003007003484c40300012007003003003003007003484308c40300016007003003003003007003484308c4030001600b00300300300900348430830000900d00300301a00b007015007),(64,12,0x7484308c4030000500700501c00b0050050050053e000d4843083c030000500d00501c00b0070150070073e00074843083c0c4000700700701c00f00f00f00f03000000000000000000000700700900900700a00d00700300300300a483307),(64,12,0x74843083c0c4000701500701c00f00f00f00f0305075070000000000005073df00d00700701500700a4833073bfc3f2ff5080050050050053e00073083c0c4030001600700701b00f0073e00074843c0c4030001620700b0050050050053e0),(64,12,0x3bfc3f2ff5940010010010013e00013083c0c403000160070030030030033e00034843c0c403000162170010050050010013e0001484308c4030000100700101c0010030030010013e00014843083c030000100f00101ce080070150070073e0),(64,12,0x3e00074843c0c4001200701700d0070073e00074843083c0c400160070150070070073e00074843083c0c4001600b0070070073e0007484308c4000700700701802000f00f00f00fe07e07000000000000d3f3df00100700300100100a483307),(64,12,0x3c030001200f01b00d0013e00014843c030001200300300300d0033e00034843083c03000160030030015180013e00014843083c0300016020000000000000007015007006b000170070063df00d0130150070084833073bfc3f007017007007),(64,12,0x110070013e0001484c403000120050050050070053e0007484308c403000160050050010070013e0001484308c40300016020000000000c8f00900900d0060010030030010083df0010030030010084833073bf2ff0050010090013e0001308),(64,12,0x3df0070030030010084833073bfc3f2ff01c5170000000000005175173df0070030010010084833073bfc3f2ff01c0005530000000070090070060010050050010083df001007001006483307c3f2ff0050010070013e0001308c40300012007),(64,12,0x96100a4833073bfc3f2ff5930000000005940090090070080010010010063df5940010010063073bfc3f2ff018d4f00000000000700701b0110080030010010063df0070030010064833bfc3f2ff018d4f000000000000e17e17),(19,12,0xb0700000000000000aaff00000000000000a3df)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 584] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 584] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_584
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (11561549268355, [(14,0x23400200c800803100200c200202a00800a20004282010054010014110004900800c200023040200c082002a0)]),
  (53197795269636, [(13,0x400c400083080008c10000b020004a800801500200508004141001050208012422003088000c100102a0)]),
  (55648575324805, [(17,0x80d00000b100002c200013020800b008012a00100a208002822000540800142300050480014088004a000812410003080008c080022a0)]),
  (30519300237575, [(3,0x20c800080c200402a0)]),
  (63574459288585, [(11,0x20c10000b020002a800082880040540010141004050204012804003080200c12000302)]),
  (77198196804490, [(7,0x8c08008288010050800092800043040008c081002a0)]),
  (80455916597517, [(12,0x1003080202c100042c00004a200402820004540400141000250200092810003080008c080022a0)]),
  (13751341361678, [(11,0x2000c800103100800c100102c00080a20100282000250800812800084900020c090002a0)]),
  (26715134707985, [(5,0x80c1004028800045082001240400304)]),
  (100656255341078, [(3,0x2000c200008c080102a0)]),
  (96929093918873, [(3,0x80a080011280040304)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0xf00f005007003003003003484c40300003003003003010010010010010024001e08001003003003001484308c4030000100300300101001001001001002800100f00101300f00b001484308c4030000100b001001010010010010010028032),(64,12,0x307c3f2ff594003003003005001308c4030001200f00300300300500f484c40300012d50001003003003005001484308c40300016518003003003003005005484308c4030001600100100300300500148430830000100500100301a00f00f00f),(64,12,0x500500f4843c0c40300016207005005009005005005005484308c4030000500500501c0010010010050050010014843083c030000100500101c00f00f00f00f00f03000000000000000000000f00500d00d00500a00100f00100d00d00a483),(64,12,0xb00901c0010010010030010010014843083c030000101100301c00f00f00f00f00f03050750700000000000050700100100100d00500a00100100100100d00a4833073bfc3f2ff0010010090050050010013083c0c4030001600f00500500f),(64,12,0xf00f02ce07e07000000000000d3f00100100101100900a00100100100196000a4833073bfc3f2ff0010010030030010010013083c0c40300016d5000300300300300be284843c0c40300016217e08554009009009009015484308c40300009),(64,12,0x2ff0010010030030010013c0c403000120010010010030030010014843c0c403000165180030030030030030054843c0c40300016005005009005005005484c403000050050050180010010010030010014843c030000100100301800f00f00f),(64,12,0x50010010013083c030001200500500500500500f4843c03000120010010030050010010014843083c03000160030030030050030050054843083c030001602000f00f00f00f00f000000000000000000d3f00100100100d00500a4833bfc3f),(64,12,0x30001200500f00500500500f484c40300012005009005005005005005484308c40300016005009005005005005005484308c40300016020000000000c8f0050050050060010010010030080010010050060010010010064833073bf2ff001005),(64,12,0x84833073bfc3f2ff01c51700000000000051751751800500d00500851800500500d0084833073bfc3f2ff01c00055300000000500d00500600500500900500800500500d00500800500500d006483307c3f2ff009005005005005005308c40),(64,12,0x500d00500800100300300600100d00500600100100d0063073bfc3f2ff018d4f00000000000f00500500f00800300300300600f00500f00600f00f96800f0084833bfc3f2ff018d4f000000000000e17e1700100100d00500800100100100d),(40,12,0xb0700000000000000aaff00000000000000a000000a9f000a9f00a00000000000095f00a4833073bfc3f2ff593000000000594)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_656

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (88382167358468, [(10,0x1003100020c200023040002c08080142001050400414080203408000c22000304)]),
  (30532185139463, [(14,0x83200020c400043080004c080102c00080a400041500008508004141001050200092800203400080c20400302)]),
  (68402103782282, [(11,0x200c800023020020a20040142000850400114080024a00800d000403080010c10002302)]),
  (4205414928652, [(9,0x4d000013040800a20010142100050402014084004a04000c20010304)]),
  (80527453624589, [(12,0x80b040400c080042c00200a400012880004540400141080050201092808003404000c20002302)]),
  (92916174686734, [(10,0x803401000c100102c00400a40020288000250800812800203400100c20004302)]),
  (11244938518032, [(4,0x23020400a400009280010304)]),
  (88648899369746, [(3,0x20c100042900020304)]),
  (109796075254294, [(3,0x205401001281000304)]),
  (22266372593953, [(8,0x8003082000c102003020010a2020095000203084000c10002302)]),
  (19283107348772, [(3,0x800a400081420002304)]),
  (45860865061293, [(3,0x200c200202c00002540)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x300300900300a00b005aa000900500ac7f4833073bf2ff2ff003013009003003009c803083c030030001600300300300b0030055284843c030030001620700b003009003003005c8048430830030000300300301c00f00f00f00f00f00f030),(64,12,0xaa000700500ac7f4833073bf2ff2ff594013013013eec013c803083c0300300016005001001001015005c804843c030030001621700755400700500d005c8048430830030001100500701c00f00f00f00f00f00f03050750700000000000000b),(64,12,0x30093c03003000120030010010010010030054843c03003000160030010010010010030054843c030030001600700300700300300548430030000300300301800f00f00f00f00f00f02ce07e07000000000000e08e08aa400f00d00a007005),(64,12,0xc803083c0300300016003001001001001005c803083c030030001600b554009003005c8030830030000300300301800f00f00f00f00f00f02c00000000000000000000b00300300900300a007005aa000700500a4833bf2ff2ff003013009003),(64,12,0x3007003003003005c80484308300300016003007003003003005c8048430830030001602000f00f00f00f00f00f00000000000000000000b005aa000900500ac7f3073bf2ff2ff003001001001005c803c0300300012003001001001001005),(64,12,0x517003aa4009003008005554007005008c7f4833073bf2ff2ff01c00055300000000300900300600b009003006007554007005008c7f4833072ff2ff009003003003009c80308300300012003007003003005c80484300300012),(64,12,0x3008003aa4009003008594009009006c7f3073bf2ff2ff018d4f00000000000300300300b00800300300b006005aa0007006c7f4833bf2ff2ff018d4f000000000c8fe17003aa4009003008005aa0007009008c7f4833073bf2ff2ff01c517),(37,12,0xb0700000000000000a000000aa300000000a000000a9f00000000ac7f4833073bf2ff2ff593000000000003017009)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 656] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 656] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_656
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (37949811556867, [(11,0x200c800803100200c204002c00010a10200282002054010014102003080008c10080302)]),
  (26809516203012, [(12,0x1003100020c200023040002c082002c00004a10080142001050400414082003408000c22000304)]),
  (14402571600776, [(9,0x800c400023080008c10000ac00400a0840015020005080080c20010304)]),
  (103586475871114, [(9,0x200c808003100802a10002282010050800214100045020800d00002302)]),
  (62346388844812, [(5,0x200d000103080004a080401408800340)]),
  (101712271575566, [(4,0x40030400025080040d00004302)]),
  (53103413840145, [(3,0x10c100021500004302)]),
  (90282386631445, [(5,0x1000c0804015000803080008c10004302)]),
  (32528970289686, [(3,0x2000c080012c00020540)]),
  (44186893885593, [(3,0x400d000042840800308)]),
  (94018042991007, [(3,0x40c208001420200340)]),
  (22265969957153, [(3,0x800c200041420002302)]),
  (44118073009315, [(3,0x800d000012840080340)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0xf00f00f00f00f00f03050750700000000000054350800100100196200a50800100100196000a483307c3f2ff2ff00100100d00f544001001308c4030030001600700701700b544007007484c4030030001620700f00f00f00f00f00f00f030),(64,12,0x3484c4030030001600f00f00f00f00f00f00f02ce07e07000000000000543e0800100100100300ae0800100100100500a483307c3f2ff2ff00100100500f544001001308c40300300016d50003003003544003005484c4030030001621700f),(64,12,0x3003003003003007308c4030030001600f00f00f00f00f00f00f02c00000000000000000054301300100100100300a483c3f2ff2ff00100100500f544001c40300300012001001001003003544001484c40300300016518003003003003544),(64,12,0x8007007009960008483307c3f2ff2ff01c00f00f00f00f00f00f00f00000000000000000001900700300300300a00900700700996000a307c3f2ff2ff00700701500b007007c40300300012007003003003003003007308c40300300016007),(64,12,0x6307c3f2ff2ff018d4f000000000b08003003003008543007003003006007005005005008483c3f2ff2ff018d4f000000000000e17543001001001003008001001001960008483307c3f2ff2ff01c517553000000000517543007003003003),(47,12,0xb0700000000000000a54300000000000096100a00000000000095f00a483307c3f2ff2ff593000000000001001005011008543001001962006001001005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_770

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (55552080708867, [(3,0x200c200042840100540)]),
  (18012215219204, [(4,0x1003100008c200012840200508)]),
  (107005842295817, [(5,0x4c20000b020020a200022820040540)]),
  (107319069313930, [(3,0x2000c100082880100508)]),
  (92033140404492, [(5,0x4c108002900080a208001502000508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(48,12,0x65080019620065080059600063073bfc3f2ff2ff01c507000000000507508544009006508aa00070065080030030065274833bfc3f2ff2ff01c20700f00f00f00f00f00f00f00f),(46,12,0x50750700000000000050750750754300000000a507507a9f00000000a50750700000096100a50750700000095f00a4833073bfc3f2ff2ff5070000000005075eb508009005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 770] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 770] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_770
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (2765456246147, [(3,0x200c200042840100540)]),
  (105974294682628, [(4,0x1003100020c200012840200508)]),
  (30460547969292, [(3,0x4c100202880040508)]),
  (62939168022800, [(3,0x100c20000a820010540)]),
  (100690545119766, [(4,0x8003042000c080202880020540)]),
  (48557721274407, [(3,0x100c100202900002508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(48,12,0x65940019620065940079600063073bfc3f2ff2ff01cd4f000000000d3fd50aa400b006d50aa0005006d50003003006e274833bfc3f2ff2ff01c00f00f00f00f00f00f00f00f00f),(46,12,0xe07e07000000000000d3fe07e07aa300000000ae07e07a9f00000000ae07e0700000096100ae07c7f00000095f00a4833073bfc3f2ff2ff593000000000d3feeb594009009)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (73129905456515, [(3,0x200c200042840100540)]),
  (98209213451273, [(3,0x2c080082880040540)]),
  (27751086829837, [(3,0x2c100012880004540)]),
  (17919621863697, [(4,0x203040020c080042900200540)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(63,12,0xd3f000000aa300000000a000000a9f00000000a00000000000096100a4833bfc3f2ff2ff593000000000d3f594aa40070070085940050030065940019620063bfc3f2ff2ff01800f00f00f00f00f00f00f00f00f00f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_832

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(41,12,0x583000000a9f00000000a00000000000096100a00000000000095f00a3073bfc3f2ff2ff00f00f00f00f00f00f00f00f00f00f00f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 832] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 832] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_832
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x95f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,4,0xf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9f00f00f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,4,0xfff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaff00f00f00f00f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_304_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,4,0xfffff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 304, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 304, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_304_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_548

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (49760154214913, [(3,0x4c800801480080340)]),
  (88374220789123, [(7,0x8d00080320010054000094801005044001240040308)]),
  (55396894151556, [(3,0x105040801240200340)]),
  (55098286846597, [(8,0x203400002c80800144100050480014080404a00800d00100308)]),
  (91611984301065, [(5,0x800d0001014082004900080d00010308)]),
  (38024976373899, [(3,0x4005084001240800340)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 35 [(64,12,0xc4030030030001e007da0da0362362518da04844843aa3c0c4030030030001e0070e00e00e0d400e04844843aac403000e03000e0007007007022003da0da0362462da04844843aa3c03003003000030030030090220df0df0df0df0610380df),(64,12,0x361d3fd9f4834833a93bfc3f2ff2ff2ff003da0362362d40da04843aa3c0c4030030030001a003da0362362d40da04843aa3c0c4030030030001a007da0da0362d40da04844843c0c4030030030001a003da0da0362362d40da04844843aa3c0),(64,12,0x30001a007da0da0362362584320484c40c403c0c4030030030001e007554da0362362518320484c40c403c0c4030030030001e0df0090e00e00e04620e0484c40c403c03000e03000e000b0050090220df0df0df0df061038000000d9fd9f361),(64,12,0x240df0df0df0df0df0df061000000d9fd9f36136158331f483c3fc3f3bfc3f2ff2ff2ff001da0362362584320c40c403c0c4030030030001a007da0da0362584320484c403c0c4030030030001ad50da0da0362584320484c403c0c40300300),(64,12,0x2ff2ff020d4fd9fd9f361b08da0da0362008da0da0362006d9f31f483483c3f3bfc3f2ff2ff2ff0200df0df0df0df0dfe17e170df0df483483c3fc3f3bfc3f2ff0df2ff0240df0df0df0df0df4695170df0df483483c3fc3f3bfc3f2ff0df2ff),(48,12,0xdf0df0df0df0dfb070df0df0df0df00aaff0df0df0df0df00a0df0df483483c3fc3f3bfc3f2ff0df2ff0df0df000d9fd9f361469da0da0362006d9f31f483483c3f3bfc3f2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 548] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 548] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_548
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_580

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (84837601917314, [(12,0x2003400002c800802a00100540004142004050404014088004a000411200404300010c80002308)]),
  (53739570958851, [(9,0x8d004002c0002054004014100204a0400124000444880010c0040308)]),
  (72987738018692, [(8,0x803400004a80004144001050200812802004900401120008320)]),
  (57297846968965, [(10,0xb200004a80010148200051040014100404a000211208004301000c81000308)]),
  (72060168872199, [(4,0x102c000085080009280002430)]),
  (3407404991368, [(6,0x8340100054008014210005040401242000320)]),
  (82815891278857, [(3,0x405020801240010308)]),
  (3558822217997, [(3,0x10b000021422000490)]),
  (62148894040336, [(5,0x2000b0000094808004900041120400308)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 35 [(64,12,0x1001022003da4da4362462da44844843aa3c030030030000301100300d0221250010013f03620013e04844843aa3c0c40300300007007001001001003026001001da43300013e04844843aa3c0c403003000010030010010227a3061038243),(64,12,0x30030001a007da4da4362007da44844843c0c4030030030001a001da4da4362362001da44844843aa3c0c4030030030001e001da4da4362362001da44844843aa3c0c4030030030001e003554362362001da44844843aac40300300300001007),(64,12,0x24001001da4330001320484c40c403c0c403003000010010070010010247a3061038000000da3da3361361d3fda34834833a93bfc3f2ff2ff2ff001da4362362001da44843aa3c0c4030030030001a007da4362362007da44843aa3c0c40300),(64,12,0xc40c403c0c4030030030001e005554362362001320484c40c40c4030030030000100500100100102400bda4da4362005320484c40c403c030030030000b00b00b0050221250010013f0362001320484c40c403c0c40300300005001001001005),(64,12,0x362362001320c40c403c0c4030030030001a007da4da4362005320484c403c0c4030030030001a001da4da4362001320484c403c0c4030030030001a001da4da4362362001320484c40c403c0c4030030030001e0015545f8362362001320484),(64,12,0xc403c0c4030030001e001da433046a0013e0320484484c40c403c0c4030030001e0010010030013e0320484484c40c403c0c4030000300101e02a7a3061000000da3da3361361001b74da436236200a31f483c3fc3f3bfc3f2ff2ff2ff001da4),(64,12,0x300502002c000000da332fb08da4330006001da43300063df31f483483c3fc3f3bfc3f2ff2ff0013300030013e0320484c40c403c0c4030030001a001da40090013e0320484484c403c0c4030030001a007da43300030073e0320484484c40),(64,12,0x1a0013f03620030013e0320484484c40c403c0c4030030001e0013f036246a0013e0320484484c40c403c0c4030030001e0033620030013e0320484484c40c40c403003000050010010200033f00030053e0320484484c40c403c0300300011),(64,12,0x46a005da43204844843aac403c030030030001e02a1250000003ef361b083f03620060013f03620063df31f483483c3fc3f3bfc3f2ff2ff0073620110073e0320484c40c403c0c4030030001a0073f046a0053e0320484484c403c0c40300300),(64,12,0x2ff2ff2ffda4362003462da4320484c40c403c030030030001ada4362011462da4320484c40c403c030030030001ada4da400f462da4320484484c403c030030030001ada4da4362003462da4320484484c40c403c030030030001eda4da4362),(64,12,0x1a554362009001da4320484484c40c4030030030001a554362362003001da4320484484c40c40c4030030030001e55436236246a001da4320484484c40c40c4030030030001e02a000da3da3361da4da4362006461da331f483483c3fc3f3bf),(64,12,0x469517da331f483483c3fc3f3bfc3f2ff2ff2ff024000553361361554362362006005554362362008da331f483483c3fc3fc3f2ff2ff2ff362362eac001da4320484c40c40c4030030030001a55436246a005da4320484484c40c40300300300),(64,12,0x469da4da4362006da331f483483c3f3bfc3f2ff2ff2ff020d4fda3da3361b08da4da4362008da4da4362006da331f483483c3f3bfc3f2ff2ff2ff020d4fda3da3361361e17e17da331f483483c3fc3f3bfc3f2ff2ff2ff024517da3da3361361),(64,12,0xda3da336136100ada331f483483c3fc3f3bfc3f2ff2ff2ff593da3361361eabda4362362006da331f483c3fc3f3bfc3f2ff2ff2ff020000da3361361b08da4362362008b74362362006da331f483c3fc3f3bfc3f2ff2ff2ff020000da3da3361),(13,12,0xda3da3361361b07da3da336136100aaff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 580] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 580] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_580
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_584

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (49618872712578, [(15,0x800d00000b200040c200802a0010054000814800105080101410100502210128004049001010c00204240010c80010304)]),
  (26949746165123, [(11,0x8d000803200800c400202a000025200401411000490800114080044480010c0408424)]),
  (64191712105348, [(8,0x1003100028c200012a0001251000092800044440081090008320)]),
  (6720312091269, [(15,0x2080d00000b200080b000012a02000540010148204050840014100404a0030114008044430010c08004241000c80020304)]),
  (72163113795847, [(5,0x10c200102c00800a800021420080450)]),
  (21010370396424, [(15,0x20d000083200800c40000ac0100054040014402005084001410200490010111000c43000410920003200040c100042a0)]),
  (85083634011145, [(8,0x13080040540004141004050208012400804500040c80080304)]),
  (6726660201354, [(14,0x203100080c200102c00800a8004014801005100401420008504001140880045002011100104240010c105002a0)]),
  (81626349842573, [(5,0x20c80000940a00049000111400022a0)]),
  (38834574240270, [(5,0x800d00800320002052008011410002a0)]),
  (71168325377552, [(8,0xac000025200201420020502200124040044400090c00102a0)]),
  (12782594956050, [(3,0x8c400009408800430)]),
  (53998508157717, [(4,0x80308004054002012400202a0)]),
  (98766196593174, [(3,0x4b004001480040490)]),
  (67963834474649, [(5,0x10c4040014220005020021240040304)]),
  (57185614520474, [(4,0x4003080400b000021500800490)]),
  (59261154271647, [(3,0x40c208001420080490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(64,12,0xb00b00b33000b484484c40c40c4030000b00b00b01500b02000b00b00b36236200b484484c40c40c4030030000b00b00b00f00b00f02606100b00b00b00f362362484484c40c40c4030030000b00f00b00b16a00b00f00b00b00f062030036),(64,12,0xf36236200f484484c40c40c4030030001a00b00b01936200b484484c40c4030030000b01501500b01102001301100f36200f484484c40c40c4030000f00f00f00f01e00b00bdb436236200b484484c40c40c4030030000f00b00b00f00b024),(64,12,0xb01936236200b484c40c40c4030030001601300f36236200f484c40c40c4030030001600b00b00f36200b484484c40c4030030001600b00b00f36200b484484c40c4030030001600b00b00f36236200b484484c40c40c4030030001a01100f),(64,12,0x700b02a00100100b3300013e0484484c40c403c0c4030000100700100702200100100f3623620013e0484484c40c403c0c4030030000100f00700100100702a06103800000000000036136100b00b00f36236200a483483c3fc3fc3f2ff2ff),(64,12,0xc40c4030030000116a00700102200100b00d3620013e0484484c40c403c030030000100101d00102200700700d3620073e0484484c40c403c0c4030000700700d007022007007db43623620073e0484484c40c403c0c4030030000700b00716a),(64,12,0x361d3f3df483483c3fc3f3bfc3f2ff2ff0010013623620013e0484c40c403c0c4030030001a00100f3623620013e0484c40c403c0c4030030001a16900700b00f3620073e0484484c403c0c4030030001a1690015543623620013e0484484c40),(64,12,0x1e007007005362362005484c40c403c0c403003000050071d400500b02400100100b330001484c40c403c0c40300001001007001007020001001005362362001484c40c403c0c40300300001005001001001007026061034e07e07000000361),(64,12,0x30001a001554001362362001484c40c403c0c4030030001a001005362362001484c40c40c4030030000100500100100102000100b00d362001484c40c403c030030000100100b00101e00700700d362007484c40c403c0c4030000700700d007),(64,12,0x36136100100500136236200a483c3fc3f3bfc3f2ff2ff001001362362001c40c403c0c4030030001600b005005362005484c403c0c4030030001600100b001362001484c403c0c4030030001600100bef8362362001484c40c403c0c40300),(64,12,0xb0053e0484484c403c0c4030030001a00100b3620070013e0484484c403c0c4030030001a1d300100336200b0013e0484484c40c403c03003000010010010200030033620070033e0484484c40c403c0c4030000700f01e02c061000000000),(64,12,0xc40c403c0c4030001a0030033300070033e0484484c40c403c0c4030000701501e026000000daf36136100700b3623620080010033623620083df483483c3fc3f3bfc3f2ff2ff0013623620070013e0484c40c403c0c4030030001a00b005362),(64,12,0x32f00700b3300060010033300063df483483c3fc3f3bfc3f2ff0013300070013e0484c40c403c0c4030001600100b0070013e0484484c403c0c403000160030033300070033e0484484c40c403c0c4030001a0010173300150013e0484484),(64,12,0x33623620070033e0484c40c403c0c4030030001a00b00536200b0053e0484484c403c0c4030030001a007db43620070073e0484484c403c0c4030030001a1d3253003db436200b0033e0484484c40c403c030030000301501502002c000000),(64,12,0x33e0484484c40c403c0c4030001a01100d36200f00f3e0484484c40c403c0c4030001a0073620070073e0484484c40c40c403000070071d401c026000000db3361361007db43623620080030053623620083df483483c3fc3f3bfc3f2ff2ff),(64,12,0x1a01d00d3620150013e04844843aac403c030030001a0260000000003610070093620060030093620063df483483c3fc3f3bfc3f2ff0033620070033e0484c40c403c0c403000160070090070073e0484484c403c0c4030001600300d362007),(64,12,0x36100b01f3620064613df483483c3fc3f3bf2ff2ff00d36200b0013e0484c40c403c030030001600336201b0013e0484c40c403c030030001601d0210150013e0484484c403c030030001600300d36200b0033e0484484c40c403c0300300),(64,12,0x13e0484c40c40c4030030001600536246a0053e0484484c40c403003000165543620070013e0484484c40c403003000165543623620070013e0484484c40c40c4030030001a1d41d41d446a0013e01d41d4c401d4c4030030001a026000000),(64,12,0xc3f3bfc3f2ff2ff01cd4f000000361361e17e173df483483c3fc3f3bfc3f2ff2ff0205170000003613614695173df483483c3fc3f3bfc3f2ff2ff0200005533613615543623620060010053623620083df483483c3fc3fc3f2ff2ff362362007),(64,12,0x483c3fc3f3bfc3f2ff2ff01c00000036136100700f3623620080033623620063df483c3fc3f3bfc3f2ff2ff01c0000000003614690050053620063df483483c3f3bfc3f2ff2ff01cd4f00000036100700b00936200800f0013620063df483483),(41,12,0x361361b0700000036136100aaff00000036136100a3df483483c3fc3f3bfc3f2ff2ff59300036136100701f3623620080013623620063df)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 584] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 584] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_584
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (66183840195841, [(11,0x4c8000831000085402801481000504400140810044808011100484301001090040308)]),
  (82157710097794, [(10,0x103100040c200041420040504020124001044802010c00204240008c20010304)]),
  (62698503636355, [(17,0x8d000803200200c400803080100540000948010050804014101005024001242000450200112080044480010c04084240100c20010304)]),
  (81785231938564, [(10,0x1003100008c202002c00002510080142001050408012404004480011110200340)]),
  (11118358946437, [(9,0x2c400202c0004052001014200c0450001112008044410010c0800424)]),
  (80959341011207, [(8,0x43080040b00004150000852000214200804900801140002430)]),
  (12203414127496, [(10,0x83200800c40000ac01000540440144010049004011200404440041090020308)]),
  (35921290867721, [(14,0x2003402000c800013080800b0002015000405200101440010504080124080045020011200104240800d00010308)]),
  (61856301138188, [(12,0x13402004c8080031000805080201410080502001124200044800111100084304001090800340)]),
  (100063096637966, [(6,0x803400040c4000814800025080101140010340)]),
  (27202892637712, [(3,0x205020801140800340)]),
  (54300232562708, [(3,0x45200801110100340)]),
  (36406316870421, [(3,0x200c208001408004340)]),
  (111622711189919, [(3,0x40c208001420200340)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(64,12,0x5005362362544320484484c40c40c4030030030000516a005005005028005005003330544320484484c40c40c40300300005005005003005024005005003362362544320484484c40c40c4030030030000516a00500500300500302c061038),(64,12,0x320484484c40c4030030030001a169005003003362544320484484c40c40300300300005005005005022005005005362426320484484c40c40c40300300005005005020005005003362544320484484c40c40c4030030000516a005003022005),(64,12,0x3aac4030030030000100d001003005001026061034e07e0700000036136154331f483483c3fc3fc3f2ff2ff2ff005005362362544320484c40c40c4030030030001a005005362362544320484c40c40c4030030030001a169005005005362544),(64,12,0x500500501c0050010033625444844843aac4030030000100d0010010030200050010053623625444844843aac4030030030000100d0010050220050010013305444844843aac40300300001001001001001020005001001362362544484484),(64,12,0x362544484484c403003003000160010010053623625444844843aac4030030030001a0010010053623625444844843aac4030030030001a0050030033625444844843aa30030030000500500300501e0050050053624264844843aac40300300),(64,12,0x2000f00f011362362320484c40c40c4030030030000f01101100f00f00f0260610340000000000003613615434834833a9c3f2ff2ff2ff0010053623625444843aac403003003000160010013623625444843aac4030030030001600d00d00f),(64,12,0x320484c40c40c4030030000f01300f01501e01100f007362320484c40c40c4030030000f007007011007020ebc011007362362320484c40c40c40300300300017007011011007024011011011330320484c40c40c40300300011011011011011),(64,12,0x30030030001601101101b362320484c40c4030030030001600f007007362362320484c40c40c4030030030001a01101101936236232048451ec40c4030030030001a00f007007362320484c40c4030030030000f01100701101e01300f00f362),(64,12,0x484484c40c40300300300005003005020005005362009426320484484c40c40c4030030000500501e0ef02e06100000000000036136131f483c3fc3fc3f2ff2ff2ff00f013362362320c40c40c4030030030001600f007007362320484c40c40),(64,12,0xd00936236200854331f483483c3fc3fc3f2ff2ff2ff00136236200d544320484c40c40c4030030030001a00d00d36200d544320484484c40c4030030030001a005003362009544320484484c40c4030030030001a1d300500336200d544320),(64,12,0x1001330e18544320484484c40c40c4030030001a00100133046a5443204844843aac40c4030030001a005001009544320484484c40c40c4030000100101a005001330009544320484484c40c40c4030030000500101e028000eafdaf361361),(64,12,0x30030030001a1d3005005362007544320484484c40c4030030030000500500502002a00000000032fb0800933000654331f483483c3fc3fc3f2ff2ff00133000b544320484c40c40c40300300016005003009544320484484c40c40300300016),(64,12,0x30000500300501c026000000db336136100d00736236200854331f483483c3fc3fc3f2ff2ff2ff001362362009544320484c40c40c4030030030001a00d007362007544320484484c40c4030030030001a005005362007544320484484c40c40),(64,12,0x2ff2ff001362009544320484c40c40c4030030001600d007007544320484484c40c40300300016001005362007544320484484c40c40c4030030001a0010051d446a5443201d41d4c401d4c4030030001a005003007544320484484c40c40300),(64,12,0x320484c40c40c40300300016005005009426320484484c40c4030030001600500536200f426320484484c40c40c4030030001a00500536246a426320484484c40c40c4030030001a0240000003ef36100d00736200654331f483483c3fc3fc3f),(64,12,0x30001600300300b544320484484c40300300300016005005362007544320484484c40c4030030030001a00500536246a5443204844843aac4030030030001a02600000000036100f00b36200642531f483483c3fc3fc3f2ff2ff005362009426),(64,12,0x483c3fc3fc3f2ff2ff2ff02051755300036136146954331f483483c3fc3fc3f2ff2ff2ff02000000000036100700736200654331f483483c3fc3f2ff2ff2ff00536200b544320484c40c4030030030001600536200b544320484c40c40300300),(64,12,0x2ff01c00000036136100f00936236200854331f483c3fc3fc3f2ff2ff2ff01c00000000036146954331f483483c3fc3f2ff2ff2ff01cd4f000000361b0800700736200854331f483483c3fc3f2ff2ff2ff01cd4f000000361361e1754331f483),(39,12,0x361361b0700000036136100a54331f483483c3fc3fc3f2ff2ff2ff59300036136100d00f36236200854331f483c3fc3fc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (49103641786754, [(7,0x1000c40001290001050802012800104484001110040430)]),
  (32848850031107, [(3,0x800a2004015000204a0)]),
  (81783831040900, [(3,0x4a400801240100448)]),
  (39712102851205, [(8,0x1002900100a20010148004050820012800804500021120800424)]),
  (72300684951815, [(3,0x10c200021420080450)]),
  (29795726001416, [(3,0x40a204001500200490)]),
  (58283046711433, [(6,0x400290004054000114801004902001120010424)]),
  (26611988804236, [(7,0x200c400022900004a2002014800405080031240004444)]),
  (48468272101396, [(4,0x830800025084001240020424)]),
  (6169752343317, [(3,0x200c200401500080490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(64,12,0x3c0c4030030030001e169d50db0362d40007007320484484c403c0c4030030030001e169e08db036246200ddb0320484484c40c403c030030030000d01116a024e08e08362d40007007320484484c40c403c0c4030030000716a0220ef032061),(64,12,0x1a169e08e08d400013e0320484484c40c403c0c4030016a01ce08e08330d400013e0320484484c40c403c0c4030030000116a02202ae07e07daf361361d3fdafdaf31f483483c3fc3f3bfc3f2ff2ff2ff594362362d4000ddb0320484c40c40),(64,12,0x36246200f00f320484484c40c403c030030030000f00f16a024030e07e0700032fd3fe08e083300063df31f483483c3fc3f3bfc3f2ff2ff594330d40eec3e0320484c40c403c0c4030030001ad50001d400013e0320484484c403c0c40300300),(64,12,0xc40c403c030030000d16a01e02ae07e07db3361361d3fdb3db331f483483c3fc3f3bfc3f2ff2ff2ffe08362362d4000f00f320484c40c403c0c4030030030001e169d50db4362d4000100f320484484c403c0c4030030030001e169253e08db4),(64,12,0x716a01e028e07e073ef361d3fe08e083f03620083df31f483483c3fc3f3bfc3f2ff2ffe08362d40007007320484c40c403c0c4030030001a169169e08362d40001007320484484c40c40c4030030016a16a01ee083f04620053e0320484484),(64,12,0x30030030001a169028e07e07000361d3f4253df31f483483c3fc3f3bfc3f2ff2ffe08362d40007007320484c40c403c0c4030030001ad50009d40007007320484484c403c0c4030030001a169e08362d40007007320484484c40c40c40300300),(64,12,0x30001a169028e07000000361461e08aa4362006e0800f36200631f483483c3fc3f3bf2ff2ff2ff01336246200d00b320484c40c403c030030030001a00f36246200d00f320484c40c403c030030030001a00f01146200f00f320484484c403c0),(64,12,0xf36200631f483483c3f3bfc3f2ff2ff2ff020169e07553361361d3fe08362362006e083e036236200831f483483c3fc3fc3f2ff2ff2ff362362d40eec003320484c40c40c4030030030001a169001362d40001007320484484c40c40300300),(64,12,0x36136100a31f483483c3fc3f3bfc3f2ff2ff2ff593000361361d3feeb3e036236200631f483c3fc3f3bfc3f2ff2ff2ff020e07000361361d3fb64362362006ee731f483c3fc3f3bfc3f2ff2ff2ff020169d4f000000361d3fd50aa4362006d50),(16,12,0xe07e07000000361361d3fe07e07aa336136100ae07e073df)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (88242807432449, [(12,0x1b200020c400042901000a200809480040510100141100050220012801004480009110800430)]),
  (5123176676738, [(4,0x129001005400201280040430)]),
  (20213383470084, [(6,0x1003100008c2000129000105040041408200490)]),
  (99079288840837, [(12,0x8203400002c801002900040520100144200050401012800c0450002112008044410010c0800424)]),
  (72300684935431, [(3,0x10c208001408080450)]),
  (88184983892236, [(9,0x4d000803101000a400212880080520020141000c4900081120024444)]),
  (29948172110861, [(4,0x128800045408001240010424)]),
  (71590694202133, [(6,0x803080002a4004015000085040201240080450)]),
  (32520625721878, [(3,0x800d000101241000424)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x2ff594362362d40db000d4843aa3c0c4030030030001a007db0362d40007db04844843c0c4030030030001a1d3011db0362462db000d4844843aa3c030030030000d1d401e007007362d400073e04844843aa3c0c403003001d401c0ef02c061),(64,12,0x3c0c4030030001a0010013305180010014844843aa3c0c4030030001a007001d400010014844843aa3c0c4030000100101a007001330d400010014844843aa3c0c4030030000101c026000000daf361361d3fdafdaf4834833a93bfc3f2ff2ff),(64,12,0x4843c0c4030030030001a1d325300bdb436246200b00b4844843aa3c030030030000b1d401e02a00000000032fd3f0070013300063df4834833a93bfc3f2ff2ff594330d400033e04843aa3c0c40300300016001001330d400010014844843aa),(64,12,0x14844843aac4030030000100100101c00b3f046200b00b4844843aa3c030030000b00b1d401c028000000db3361361d3fdb3db34834833a93bfc3f2ff2ff2ff001362362d400010014843aa3c0c4030030030001a001db4362d40001001484),(64,12,0x1d401a0240000003ef361d3f0070013f03620083df4834833a93bfc3f2ff2ff001362d400010014843aa3c0c403003000160013f0d400010014844843c0c403003000160013f0362d400010014844843aa3c0c4030030001a1d3007362d40001),(64,12,0x361d3f4253df4834833a93bfc3f2ff2ff007362d400073e04843aa3c0c4030030001600700f362d400073e04844843aa3c0c4030030001a5180093625184263e04844843aa3c0c4030030001a007362d400073e04844843aac40300300007),(64,11,0x6c401a41c83752efd7faff5fe03db146201e036423aa780c018030002c02db146201602e423aa780c018030002c01402b628c401405c84908ea9e0300600c000d00500a75231005854750ea3aa3a8c018030003409000000),(64,12,0x63e00013623620084834833a9c3f2ff2ff2ff362362d400033e04843aac40300300300016001362d40001001484484c40300300300016001362362d400010014844843aac4030030030001a1d302400000000036146100b00536200600b00b),(64,12,0x3620064834833bfc3f2ff2ff2ff01cd4f000000361361d3f0010053623620080010013623620084834833a93bfc3f2ff2ff2ff0205170000003613615170010053623620084294834833a93bfc3f2ff2ff2ff020000553361361d3f007362362),(64,12,0xa4834833a93bfc3f2ff2ff2ff593000361361d3f59400f3623620083e03623620064833a93bfc3f2ff2ff2ff01c000000361361d3f0013623620060010013623620084833a93bfc3f2ff2ff2ff01c000000000361d3f001aa4362006001001),(18,12,0x361361d3f000000aa336136100a0003df3df361361)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (13919269698946, [(10,0xb200040c200022a001005400041420040504020128001044801010c0020424)]),
  (20212580783108, [(11,0x400c400083080004a800012900012510080142001050400092802004901001120004444)]),
  (81487102796421, [(14,0x8203400002c80000b100004a808002900040508400141200050201012800c0450002112008044420010c0800424)]),
  (109029290017672, [(10,0x83400020c80002290100054044014404004a0040124090044800110c0010424)]),
  (12354915141901, [(7,0x4c400102a0020051000214220004900009111000424)]),
  (62413032447504, [(3,0x400a408001420800490)]),
  (5704024666265, [(3,0x400d000021240010444)]),
  (111934096384415, [(3,0x40c200022a00200450)]),
  (67122195283360, [(3,0x85080081280010450)]),
  (70644201756964, [(3,0x800c800081440400444)]),
  (66287202622375, [(4,0x430800025400009420080490)]),
  (2809507105071, [(3,0x400c200011420020450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x9362009007320484c403c0c4030030030001a001005362001005320484c403c0c4030030030001a1d3007009362009007320484c40c403c03003003000070091d4020005005362005005320484c40c403c0c4030030000500501e0ef02e061),(64,12,0x1005320484c40c403c0c4030000500501a005005330005005320484c40c403c0c4030030000500501e028eb7000daf361361005005362362008daf31f483c3fc3f3bfc3f2ff2ff2ff001362362001007320c40c403c0c4030030030001a007),(64,12,0x33000631f483c3fc3f3bfc3f2ff2ff001330001007320c40c403c0c40300300016001005001005320484c403c0c40300300016005005330005005320484c40c403c0c4030030001a0050053300050053204843aac403c0c4030030001a005001),(64,12,0xc3fc3f3bfc3f2ff2ff2ff013003362003db4320484c403c0c4030030030001a005003362003005320484c403c0c4030030030001a1d325300d003362003db4320484c40c403c03003003000091d401e02a00000000032f005005330006005005),(64,12,0xc403c0c40300300016001003362001003320484c40c403c0c4030030001a1d3005362001003320484c40c40c4030030000300100501c007003003003320484c40c403c03003000031d401a026000000db3361361005003362362008db331f483),(64,12,0xc40c403c0c4030030001a0051d41d40050053201d43aa1d41d4c4030030001a005362005005320484c40c40c4030030001100500501c0240000003ef36100500136200600500500336200831f483c3fc3f3bfc3f2ff2ff007003003003320484),(64,12,0x901500900b320484c403c0300300300016003003362003003320484c40c403c030030030001a1d302400000000036100500f36200642531f483c3fc3f3bfc3f2ff2ff005017005005320484c403c0c40300300016005ef8362005005320484),(64,12,0x484c40c40300300300016003362001003320484c40c40300300300016003362362001003320484c40c40c4030030030001a1d302600000000036146100700336200631f483c3fc3f3bf2ff2ff2ff015362462007320c40c403c0300300300016),(64,12,0xc3f2ff2ff2ff0205175535f73613615170055f836236200831f4833a9c3f3bfc3f2ff2ff2ff02000055336136100500336236200800536236200631f483c3fc3fc3f2ff2ff2ff362362001007320c40c40c40300300300016003362003003320),(64,12,0x3bfc3f2ff2ff2ff01c00000000036100300336200600700336200631f483c3f3bfc3f2ff2ff2ff01cd4f00000036100300136200600500336200631f483c3f3bfc3f2ff2ff2ff01cd4f000ef7361361e1700500336236200831f483c3fc3f3bf),(43,12,0x361361affb7300036136100a000b63aa336136100a31f483c3fc3f3bfc3f2ff2ff2ff593000361361001362362006007aa436236200831fc3fc3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_832

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (36706068896644, [(5,0x8d0000414100024a00401120020430)]),
  (30931427893511, [(10,0x83400100c800803100010c2000214200024a002011402004480801110002430)]),
  (47387870626696, [(13,0x20d000083200800c401002880010520440144020050840014104004a00c012401004480801110010424)]),
  (88184639959692, [(8,0x13200080520010142008050410012800084900021140004444)]),
  (10018043046677, [(5,0x200c2004014200085040201240080450)]),
  (2043558478358, [(4,0x2003400002c800101140200424)]),
  (67122195283360, [(3,0x85080041140020424)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x5005362584005320484c403c0c4030030030001a005005362584005320484c403c0c4030030030001a1d3005005362462005320484c40c403c03003003000051d401e00b00b3625843e0320484c40c403c0c4030030000d1d401e0ef02c061),(64,12,0x30030001a1d41d41d45183e03201d43aa1d41d4c4030030001a0010035843e0320484c40c403c0c403000011d401a0030033305843e0320484c40c403c0c403003000031d401e026000000daf361361583daf31f483c3fc3f3bfc3f2ff2ff2ff),(64,12,0xc403c0c4030030030001a1d3253005db4362462005320484c40c403c03003003000050071d402002c00000000032f5833df31f483c3fc3f3bfc3f2ff2ff0030035843e0320484c403c0c40300300016d50efc3305843e0320484c40c403c0c40),(64,12,0x5320484c40c403c03003000050051d401c028ebb000db3361361583db331f483c3fc3f3bfc3f2ff2ff2ff005362362584005320c40c403c0c4030030030001a005db4362584005320484c403c0c4030030030001a003003362584db4320484),(64,12,0x483c3fc3f3bfc3f2ff2ff005362584005320c40c403c0c403003000160053f0584005320484c403c0c403003000160053f0362584005320484c40c403c0c4030030001a1d30013625843e0320484c40c40c403003000050011d401c0053f0462),(64,12,0x2ff2ff0073625843e0320c40c403c0c403003000160030035843e0320484c403c0c403003000160070093625843e0320484c40c403c0c4030030001a1d30033625843e0320484c40c40c403003000030071d401c0260000003ef3615833df31f),(64,12,0x500536200631f483c3fc3f3bf2ff2ff2ff005362462005320c40c403c0300300300016005009462005320484c403c0300300300016005009362462005320484c40c403c030030030001a1d30240000000003615833df31f483c3fc3f3bfc3f),(64,12,0xc3f2ff2ff2ff0200005533613615833df31f483c3fc3fc3f2ff2ff2ff0053625843e0320484c40c403003003000160033625843e0320484c40c403003003000160053623625843e0320484c40c40c4030030030001a1d3024000000000361461),(64,12,0x500536200631f483c3f3bfc3f2ff2ff2ff01cd4f00000036158300500536200631f483c3f3bfc3f2ff2ff2ff01cd4fefb00036136158300500536236200831f483c3fc3f3bfc3f2ff2ff2ff02051755300036136151742931f48351dc3f3bf),(46,12,0x3613615830003df3df36136100a31f483c3fc3f3bfc3f2ff2ff2ff00000036136158300500536236200831fc3fc3f3bfc3f2ff2ff2ff01c000000000361583)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 832] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 832] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_832
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1060

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (55098286846597, [(4,0x202c00004a808001420040450)]),
  (29804315934984, [(3,0x2b004001500200490)]),
  (100315845168141, [(3,0x10b000021420010490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(64,12,0xdb03e0320484c40c403c030030030001adb0005462db03e0320484484c403c030030030001a1d3026000000361b08362004b003620044253df31f483483c3fc3f3bfc3f2ff2ffd500010014263e0320484484c403c0c4030030001a1d30240ef),(64,12,0x20000daf361469db0362004dafdaf31f483483c3f3bfc3f2ff2ff2ff020d4fdaf361b08db0362006db0362004dafdaf31f483483c3f3bfc3f2ff2ff2ff0201d3000daf361db0362004461daf3df31f483483c3fc3f3bf2ff2ff2ff362003462),(48,12,0xdaf361361b07daf361361008affdaf361361008dafdaf31f483483c3fc3f3bfc3f2ff2ff2ff593361361594362362006362362004dafdaf31f483c3fc3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1060] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1060] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1060
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1072

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (46599517541380, [(3,0x400c400012a00200508)]),
  (81487102771845, [(10,0x203400002c80000b100080b000012a02000a4001014210005040021120080444)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(64,12,0x30030043df31f483483c3fc3f3bfc3f2ff0030030030033e0320484484c40c403c0c4030001a1d302000000032f003330004b00330004db33df31f483483c3fc3f3bfc3f2ff2ff0030030030033e0320484484c403c0c4030030001a1d3024),(64,12,0x32f5943300043300025943300043df31f483c3fc3f3bfc3f2ff2ff01cd4f0000030030040010020030023df31f483483c3f3bfc3f2ff2ff01cd4f00032fe17e170033300043df31f483483c3fc3f3bfc3f2ff2ff0201d3000000003002003002),(27,12,0x32fb0700032f006aff00032f00600000032f0063df31f483483c3fc3f3bfc3f2ff2ff593)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1072] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1072] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1072
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1092

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (37973302283787, [(3,0x1000b001001421000490)]),
  (9361598555280, [(3,0x2000b000009480800490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 25 [(48,12,0xdb3361db4362004461db33df31f483483c3fc3f3bf2ff2ff2ff362003462db43e0320484c40c403c030030030001adb4001462db43e0320484484c403c030030030001a1d3026),(48,12,0xc3f2ff2ff2ff020000db3361469db4362004db3db331f483483c3f3bfc3f2ff2ff2ff020d4fdb3361b08db4362006db4362004db3db331f483483c3f3bfc3f2ff2ff2ff0201d3253),(44,12,0xdb3361361b07db3361361008affdb3361361008db3db331f483483c3fc3f3bfc3f2ff2ff2ff000361361b08362362006362362004db3db331f483c3fc3f3bf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1092] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1092] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1092
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1096

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (31511455743362, [(6,0xb200200a80001290100051001014100804a0)]),
  (64088238625668, [(3,0x200d0000129000024a0)]),
  (91379114574088, [(6,0x83400002b0080029020005204001410200490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(64,12,0x300300016362e180010013e0320484484c40c40c4030030001a1d30220003ef3f00024610053f00043df31f483483c3fc3f3bf2ff2ff0054620053e0320484c40c403c03003000163f00054620053e0320484484c40c403c030030001a1d3022),(64,12,0x3f00020013f00043df31f483483c3f3bfc3f2ff2ff01cd4f3ef361e17e170013f03620063df31f483483c3fc3f3bfc3f2ff2ff0201d3000361362002b003620040033620043df31f483483c3fc3fc3f2ff2ff46a0010013e0320484484c40c40),(50,12,0x3ef361b073ef361006aff3ef3610060000003ef3610083df31f483483c3fc3f3bfc3f2ff2ff000361b08362004362002b643620043df31f483c3fc3f3bfc3f2ff2ff01c0003ef469)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (46600725765124, [(4,0x83080004a8008014200024a0)]),
  (54571062042887, [(4,0x43080040b0000214200024a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(64,12,0x1cd4f000361e17e174253df31f483483c3fc3f3bfc3f2ff2ff0201d3000361362002b003620044253df31f483483c3fc3fc3f2ff2ff0030014263e0320484484c40c40300300016362e18e184263e0320484484c40c40c4030030001a1d3022),(58,12,0x361b07000361006aff0003610064253df31f483483c3fc3f3bfc3f2ff2ff000361b083620043620024253df31f483c3fc3f3bfc3f2ff2ff01cd4f000b080030040010024253df31f483483c3f3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (109111938484493, [(4,0x13100010b000801480008508)]),
  (54055411006247, [(4,0x1003080200b000009500002508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(64,12,0x483c3fc3f3bf2ff2ff2ff01c0003610013620044613620023df31f483c3fc3f3bf2ff2ff2ff01c000000001003004461aa40023df31f483483c3f3bf2ff2ff2ff01c000000361e17461aa43620043df31f483483c3fc3f3bf2ff2ff2ff0201d3),(34,12,0x361000000361006461000aa33610063df31f483483c3fc3f3bf2ff2ff2ff000361003362004461aa43620043df31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(64,12,0xc3fc3f2ff2ff2ff01c5533614695543620043620023df31f483483c3fc3f2ff2ff2ff01c5533615543620045543620043620023df31f483483c3fc3f2ff2ff2ff01c553361361e17e173623620043df31f483483c3fc3fc3f2ff2ff2ff0201d3),(42,12,0x553361361553361361006aff5533613610080003613610063df31f483483c3fc3fc3f2ff2ff2ff3613613623620043623620043623620043df31f483c3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(27,12,0x1d31d31d31d31d34695171d3aa33613610081d33df36136100831f1d31d3c3f1d31d3c3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(27,12,0xd4f000000361361e17e17d4faa33613610083df3df36136100831f483483c3fc3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(30,12,0xd4f000000361b07000000361008000000361006d4faa33610063df3df36100631f483483c3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(26,12,0x361469000000361006000aa33610063df3df36100631f483483c3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(27,12,0x361361b07000361361008b73361361006b633613610063df31f483c3fc3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(28,12,0x593000361361593000361361008000361361006593aa33613610083df31f483c3fc3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,10,0x3dff7fdfd8761)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaa3361361)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaff000000361361)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07000000361361)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_530_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 530, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 530, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_530_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_584

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (32117234043393, [(12,0x13200004c400013080400b000022a010085400801480400504800124020044400210c0200320)]),
  (30798674418179, [(15,0x8d000803200800c404002c00080a80048150010052004014201005040081282000490800114080044410210900202a0)]),
  (64190705490948, [(9,0x400c400083080004a80080150001051008014200204a00011112000320)]),
  (3421640532101, [(15,0x80d00000b200800b002002a02000540800144200050840014108004a0010114100044410010c08004245000c800042a0)]),
  (20534878515206, [(3,0x200c4000094400102a0)]),
  (63880544519048, [(8,0x83400800c40080142010049000110c00104248000c808002a0)]),
  (83365672486921, [(7,0x4c200802c00040540010144001050408012400022a0)]),
  (2328613690250, [(7,0x80c200102c00800a80040142000850420011401002a0)]),
  (55647775396629, [(3,0x200c200101420004490)]),
  (56910736613530, [(3,0x1000c200011140200320)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(64,12,0x30030031d401e003003db4c62c62003484484c40c40c403003000030070031d400302400700700b330007484484c40c40c403000070070071d4007020003003003c62c62003484484c40c40c403003000030070031d400300302600f1c3036),(64,12,0xc62007484484c40c4030030001600300300fc62003484484c40c4030030001600300300dc62c62003484484c40c40c4030030001a1d300300300dc62003484484c40c403003000030030030031d402000300300fc62003484484c40c40c40300),(64,12,0x7484c40c403c0c403003000070070071d400b00702600f0341c3000000000000c61c6100300300dc62c6200a483483c3fc3fc3f2ff2ff00300dc62c62003484c40c40c40300300016003003c62c62003484c40c40c4030030001600700900d),(64,12,0x30030000100b0011d401e007007013c62007484c40c403c0c403000070071d400701e007001001c62c62001484c40c403c0c403003000050051d4005001024007001001330001484c40c403c0c403000010070011d400102000700700bc62c62),(64,12,0x5005c62005484c403c0c40300300016007005005c62005484c403c0c40300300016001001001c62c62001484c40c403c0c4030030001a1d3007005c62c62005484c40c40c403003000050050050071d402000b001001c62001484c40c403c0),(64,12,0x30033e0484484c40c403c03003000030031d4020003003c620030033e0484484c40c403c0c403000031d401e02c00f000000000000c61c61007001001c62c6200a483c3fc3f3bfc3f2ff2ff001001c62c62001c40c403c0c40300300016007),(64,12,0xdafc61c61003003c62c62008d613df483483c3fc3f3bfc3f2ff2ff003c62c620030033e0484c40c403c0c4030030001a007db0c620070073e0484484c403c0c4030030001a003003c620030033e0484484c403c0c4030030001a1d3003003c62),(64,12,0x483c3fc3f3bfc3f2ff0013300010013e0484c40c403c0c4030001600700b0070073e0484484c403c0c403000160010013300070013e0484484c40c403c0c4030001a1d30070013300010013e0484484c40c403c0c403000071d401e026000000),(64,12,0x30001a007005c620070053e0484484c403c0c4030030001a003005c620030033e0484484c403c0c4030030001a1d3253003001c620010013e0484484c40c403c03003000030031d402002c00000000032f0010013300060070013300063df483),(64,12,0x1600300fc620030033e0484484c40c403c0c4030001a1d3003c620030033e0484484c40c40c403000030031d401c026000000db3c61c61001001c62c62008d653df483483c3fc3f3bfc3f2ff2ff003c62c620030033e0484c40c403c0c40300),(64,12,0xc403c0300300016001001c620030013e0484484c40c403c030030001a1d3026000000000c6100300fc6200600300fc620063df483483c3fc3f3bfc3f2ff003c620030033e0484c40c403c0c4030001600300f0030033e0484484c403c0c40300),(64,12,0x31d41d40030033e01d41d4c401d4c4030030001a1d3026000000000c61001001c62006d3f3df483483c3fc3f3bf2ff2ff001c620010013e0484c40c403c0300300016001c620010013e0484c40c403c03003000160030110030033e0484484),(64,12,0xc3f3bfc3f2ff2ff0201d3000553c61c61003c62c62006003003c62c620083df483483c3fc3fc3f2ff2ffc62c620030033e0484c40c40c40300300016005c620070053e0484484c40c40300300016003c620030033e0484484c40c40300300016),(64,12,0xc61001001c62c62008001c62c620063df483c3fc3f3bfc3f2ff2ff01c000000000c61d69d3f3df483483c3f3bfc3f2ff2ff01cd4f000000c6100300300fc62008d3f3df483483c3f3bfc3f2ff2ff01cd4f000000c61c61d69d3f3df483483c3f),(52,12,0xc61c61b07000000c61c6100aaff000000c61c6100a3df483483c3fc3f3bfc3f2ff2ff593000c61c61001001c62c62008001c62c620063df483c3fc3f3bfc3f2ff2ff01c000000c61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 584] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 584] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_584
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (39599078998531, [(13,0x200c800803100200c204002c000205400009480400504400124200045020011208004441001090040308)]),
  (64190705490948, [(10,0x1003100020c202002c00010520004144020050808012401004480011110200340)]),
  (12217733554309, [(15,0x80d00000b200002c402002c0080052080014420005084001410040450001112100044410010c08004240800d00100308)]),
  (12770484027656, [(4,0xac0100054000210c0020308)]),
  (4029036595209, [(7,0x4c20010144001050408012400104240080d00010308)]),
  (4106430558477, [(5,0x4c400012c000085088001240002444)]),
  (102262158691726, [(9,0x200d000083080002508002124004045001011200204240040d00040308)]),
  (31623945034258, [(3,0x4d000081240002444)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(64,12,0x10050011d4001020005001001c62c62544484484c40c403003003000010051d4001022005005005330544484484c40c403003000070051d4005005020005001001c62c62544484484c40c403003003000010051d400100100102600f0341c3),(64,12,0x484484c40300300300016001001001c62c62544484484c40c4030030030001a1d300d001001c62544484484c403003003000010010011d401e005001001c62544484484c40c403003000010011d401c005001001c62544484484c40c40300300),(64,12,0x5005c62c62c62484c40c40c403003003000050051d400900500502600f034000000000000c61c61543483483c3fc3f2ff2ff2ff001001c62c62544484c40c40300300300016001001c62c62544484c40c40300300300016005005009c62544),(64,12,0xc40c40c403003000050050051d401e005005003c62c62484c40c40c403003000030030051d4003020005005003c62c62c62484c40c40c403003003000030030051d4003024005005005330c62484c40c40c403003000050051d4005005020005),(64,12,0x300300016005003003c62c62484c40c4030030030001600500500dc62c62484c40c40300300300016005005009c62c62c62484c40c40c4030030030001a1d300d003003c62c62484c40c4030030030000300d0091d401e00500500dc62c62484),(64,12,0x30030030001a1d300d001c62001544c62484484c40c4030030030000100d1d4020005001c62001544c62484484c40c40c403003000051d401e0ef02e00f000000000000c61c61c61483c3fc3fc3f2ff2ff2ff005003c62c62c62c40c40c40300),(64,12,0x3003000051d401e028000eafdafc61c61001001c62c62008543c61483483c3fc3fc3f2ff2ff2ff001c62c62001544c62484c40c40c4030030030001a005005c62005544c62484484c40c4030030030001a005005c62005544c62484484c40c40),(64,12,0x594330007544c62484c40c40c40300300016005005005544c62484484c40c40300300016005005330005544c62484484c40c40c4030030001a1d3005005005544c62484484c40c40c403000051d401a005005330005544c62484484c40c40c40),(64,12,0x5003c62003544c62484484c40c4030030030001a005003c62003544c62484484c40c4030030030001a1d300f001c62001544c62484484c40c4030030030000100b1d402002a00000000032f005005330006543c61483483c3fc3fc3f2ff2ff),(64,12,0x11d4001544c621d41d4c401d4c4030030001a1d300d001001544c62484484c40c403003000010011d401c026000000db3c61c61001001c62c62008543c61483483c3fc3fc3f2ff2ff2ff001c62c62001544c62484c40c40c4030030030001a),(64,12,0x484c40c40300300016001001c62001544c62484484c40c40c4030030001a1d30240000003efc61001001c62006543c61483483c3fc3fc3f2ff2ff001c62001544c62484c40c40c40300300016005003003544c62484484c40c40300300016001),(64,12,0x1600b00d00b544c62484484c40300300300016001001c62001544c62484484c40c4030030030001a1d3026000000000c61001001c62006543c61483483c3fc3fc3f2ff2ff001c62001544c62484c40c40c4030030001600500d005544c62484),(64,12,0xc3fc3f2ff2ff2ff01cd4f000000c61c61d69543c61483483c3fc3fc3f2ff2ff2ff0201d3000000000c61001001c62006543c61483483c3fc3f2ff2ff2ff001c62001544c62484c40c40300300300016001c62001544c62484c40c40300300300),(64,12,0xc61c61001001c62c62008543c61483c3fc3fc3f2ff2ff2ff01c000000c61c61001001c62c62008543c61483c3fc3fc3f2ff2ff2ff01c000000000c61d69543c61483483c3fc3f2ff2ff2ff01cd4f000000c61005003003c62008543c61483483),(24,12,0xc61c61b07000000c61c6100a543c61483483c3fc3fc3f2ff2ff2ff593000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (58488333240833, [(12,0x13200004c400013080010a400021500200520010144040050480012400204480801110008430)]),
  (48395155413507, [(13,0x208d000803200010a4000428801205400401480400504008128100049080011408004482001110008424)]),
  (82592920182917, [(10,0x203400002c808002900100a2080014408004a0001112100044410010c0800424)]),
  (18264378157845, [(3,0x200c200101410080450)]),
  (10466115302056, [(3,0x8a400081500004430)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x2ff003c62c62d40003003484c403c0c4030030030001a005db0c62d400050054844843c0c4030030030001a1d3003db0c62d40003003484484c403c03003003000031d401e003003c62d40003003484484c403c0c403003001d401c0ef02c00f),(64,12,0xc40300300016001001330d40001d22484484c403c0c4030030001a1d3005001d40001005484484c403c0c403000011d401a005001330d40001005484484c403c0c403003001d401c026000000dafc61c61d3fdafd21483483c3f3bfc3f2ff2ff),(64,12,0x3c0c4030030030001a001001c62d400010054844843c0c4030030030001a1d3253003001c62d40001003484484c403c03003003000031d401e02a00000000032fd3f005001330006d21483483c3f3bfc3f2ff2ff594330d40009d22484c403c0),(64,12,0x4844843c0c403003000161d31d3003c62d40003003484484c40c403003000050031d401c003001d40001003484484c403c03003000010011d401c028000000db3c61c61d3fd25db3483483c3f3bfc3f2ff2ff2ff003c62c62d40003003484c40),(64,12,0x3003484484c403c0c4030030001a1d3003c62d40003003484484c40c403003000031d401a0240000003efc61d3f003001001c62008003003c62006483483c3f3bfc3f2ff2ff001c62d40001003484c403c0c40300300016001001d40001005),(64,12,0x300300016001c62d40001003484c403c03003003000160010011d4d400010031d41d4c401d430030030001a1d3024000000000c61d3fd25003003970006483483c3f3bfc3f2ff2ff003c62d40003003484c403c0c40300300016003007c62d40),(64,12,0x8483483c3fc3f2ff2ff2ffc62c62d40003003484c40c40300300300016554c62d40005005484484c403003003000161d31d3024000000000c61d3f003001c62006003aa0c62006483483c3f3bf2ff2ff2ff001c62d40001003484c403c0300),(64,12,0x2ff2ff2ff01c000000000c61d3f001001c62006005aa0c620064834833bfc3f2ff2ff2ff01cd4f000000c61c61d3f001001c62c62008003aa0c62c62008483483c3f3bfc3f2ff2ff2ff0201d3000553c61c61d3f003c62c62006003554c62aa0),(64,12,0xc61c61d3f000000aa3c61c6100a000000a9fc61c6100a483483c3f3bfc3f2ff2ff2ff593000c61c61d3f001001c62c62008003c62c62006483c3f3bfc3f2ff2ff2ff01c000000c61c61d3f001c62c62006003aa0c62c62008483c3f3bfc3f),(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (76080519285249, [(10,0x13200004c400013080010a40002150040050480012400204480801110048430)]),
  (4414723687811, [(9,0x8d000803202000a40040150100049080011408004482001110008424)]),
  (108171170601988, [(7,0x8d000012a00004a4000414402005080081280100448)]),
  (82586477731973, [(9,0x80d00000b20200051080014208004a001011400044484001110800424)]),
  (109510327403784, [(8,0x83400080a80002290100054010012801004480101110004430)]),
  (12904670966029, [(5,0x4c4000214220004900009111000424)]),
  (105944725594391, [(3,0x200a800011282000450)]),
  (77248101767207, [(4,0x1003080080a400009420008490)]),
  (46020591684264, [(5,0x20c40000a9004005080009110080430)]),
  (54164207209899, [(3,0x2c200081420100450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0xdb0c62d40db0c62484c403c0c4030030030001a00700bc62d40db0c62484c403c0c4030030030001a1d3eb800bc62d40003c62484c40c403c030030030000300b1d4020007003c62d62d26c62484c40c403c0c403003000071d401e0ef02e00f),(64,12,0x1a1d3009001009001c62484c40c403c0c403000011d401a009001330009001c62484c40c403c0c403003000111d401e028eb7000dafc61c61d61dafc61483c3fc3f3bfc3f2ff2ff2ff003c62c62d62003c62c40c403c0c4030030030001a007),(64,12,0x30030030000b1d401e02a00000000032f009b74330006009001330006c61483c3fc3f3bfc3f2ff2ff001330009001c62c40c403c0c40300300016d50011d40011c62484c403c0c40300300016001001330d40001c62484c40c403c0c40300300),(64,12,0xc403c03003000011d401a026000000db3c61c61d65d25c61483c3fc3f3bfc3f2ff2ff2ff007db4c62d40d26c62484c403c0c4030030030001a007db4c62d40d26c62484c403c0c4030030030001a1d3253003001c62d40001c62484c40c403c0),(64,12,0x3003000071d41d401c0240000003efc610053f0c62006003001001c62008c61483c3fc3f3bfc3f2ff2ff0073f0005005c62484c403c0c403003000161d31d3005c62005005c62484c40c40c403003000051d41d401c003001d40001c62484c40),(64,12,0xc62484c403c03003003000161d31d3024000000000c61b00d62c62006d25c61483c3fc3f3bfc3f2ff2ff007013d40d26c62484c403c0c403003000161d41d41d4d40d26c621d4c401d41d4c4030030001a1d3007c6200dd26c62484c40c40c40),(64,12,0x300300300016554c62005005c62484c40c40300300300016554c62005005c62484c40c403003003000161d31d3026000000000c61d3f003001c62006c61483c3fc3f3bf2ff2ff2ff001c62d40001c62c40c403c030030030001600b00fd4000f),(64,12,0xb6400fc62006c61483c3f3bfc3f2ff2ff2ff01cd4f000ef7c61c61d3f001001c62c62008c61483c3fc3f3bfc3f2ff2ff2ff0201d3000553c61c61005554c62c62008005c62c62006c61483c3fc3fc3f2ff2ff2ffc62c62009009c62c40c40c40),(64,12,0xd61c61c6100a000b63aa3c61c6100ac61483c3fc3f3bfc3f2ff2ff2ff593000c61c61d62c62c62006001001c62c62008c61c3fc3f3bfc3f2ff2ff2ff01c000000000c61d3fb64aa4c62006c61483c3f3bfc3f2ff2ff2ff01cd4f000000c61d3f),(8,12,0xc61c61affb73)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_832

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (58350894287361, [(8,0x23400004c80001310020052080012400204480801110008430)]),
  (39618391841283, [(12,0x23400200c802003100004a200401480004508008128100049080011408004482001110408424)]),
  (73790384709765, [(11,0x80d00000b200002c40040288040051080014208004a0001112100044410010c0800424)]),
  (36955179864327, [(3,0x10c200021420080450)]),
  (11667310285589, [(3,0x200c200101420004490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x5005c62584005c62484c403c0c4030030030001a003003c62584003c62484c403c0c4030030030001a1d3003003c62584003c62484c40c403c03003003000031d401e003003c62584003c62484c40c403c0c403003000031d401e0ef02c00f),(64,12,0x3000161d41d41d4584d22c621d4c401d41d4c4030030001a1d3005001584005c62484c40c403c0c403001d41d401a005001330584005c62484c40c403c0c403003000051d401e026000000dafc61c61583d21c61483c3fc3f3bfc3f2ff2ff2ff),(64,12,0x3c0c4030030030001a003db4c62584003c62484c403c0c4030030030001a1d3253001db4c62584003c62484c40c403c03003003000030031d402002c00000000032f583d21c61483c3fc3f3bfc3f2ff2ff005005584005c62484c403c0c40300),(64,12,0x484c40c40c403003000051d41d401c0013f0584003c62484c40c403c03003000011d41d401c028ebb000db3c61c61583db3c61483c3fc3f3bfc3f2ff2ff2ff003c62c62584003c62c40c403c0c4030030030001a005db4c62584005c62484c40),(64,12,0x3c62584003c62484c40c40c403003000031d41d401c0260000003efc61583003003c62006c61483c3fc3f3bfc3f2ff2ff001c62584003c62c40c403c0c403003000160053f0584005c62484c403c0c403003000161d31d3003c62584003c62),(64,12,0xc403c0300300300016003009584003c62484c403c03003003000161d31d3024000000000c61583003003970006c61483c3fc3f3bfc3f2ff2ff003c62584003c62c40c403c0c40300300016003007584003c62484c403c0c403003000161d31d3),(64,12,0x583003003c62aa0008c61483c3fc3fc3f2ff2ff2ff005c62584005c62484c40c40300300300016003c62584003c62484c40c403003003000161d31d3024000000000c61583003003aa0006c61483c3fc3f3bf2ff2ff2ff001c62584003c62c40),(64,12,0x2ff01c000000000c61583005005c62006c61483c3f3bfc3f2ff2ff2ff01cd4f000000c61583003003c62006c61483c3f3bfc3f2ff2ff2ff01cd4fefb000c61c61583d50aa0c62c62008c61483c3fc3f3bfc3f2ff2ff2ff0201d3000553c61c61),(39,12,0xc61c61583000000a9fc61c6100ac61483c3fc3f3bfc3f2ff2ff2ff000000c61c61583003003c62c62008c61c3fc3f3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 832] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 832] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_832
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1060

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (22006926508547, [(3,0x1000b000081501000490)]),
  (29801497067784, [(3,0x2b004001420200490)]),
  (28716825648010, [(3,0x40b000401420800450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(64,12,0x1d40db0d22c62484c40c403c030030030001adb0003d40db0d22c62484484c403c030030030001a1d3026000000c61b08c62004d61d25d21c61483483c3fc3f3bfc3f2ff2ffd50005d40d26d22c62484484c403c0c4030030001a1d30240ef),(64,12,0xc3f3bfc3f2ff2ff2ff020000dafc61d69d3fdafd21c61483483c3f3bfc3f2ff2ff2ff020d4fdafc61b08db0c62006d3fdafd21c61483483c3f3bfc3f2ff2ff2ff0201d3000dafc61db0c62004d3fdafd21c61483483c3fc3f3bf2ff2ff2ffc62),(36,12,0xdafc61c61b07dafc61c61008d61dafd21c61483483c3fc3f3bfc3f2ff2ff2ff593c61c61594c62c62006d61dafd21c61483c3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1060] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1060] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1060
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1072

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (23303692716545, [(4,0x13100400b000101420200444)]),
  (82586477723781, [(3,0x80d008002900004448)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(64,12,0x483c3f3bfc3f2ff2ff01c1d31d3000000b08002b00002003b64004d21c61483483c3fc3f3bfc3f2ff1d31d302000000032fb08330004d65d25d21c61483483c3fc3f3bfc3f2ff2ffd50001d40d26d22c62484484c403c0c4030030001a1d3024),(57,12,0x32fb0700032f006aff00032f00600000032f006d21c61483483c3fc3f3bfc3f2ff2ff59332f594330004330002594330004d21c61483c3fc3f3bfc3f2ff2ff01cd4f000b08001004d3fb64002d21c61483)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1072] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1072] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1072
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1092

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (92375620524547, [(3,0x1000b000401481000490)]),
  (40223862531595, [(3,0x80b001001420040490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 25 [(48,12,0xdb3c61db4c62004d3fd25db3c61483483c3fc3f3bf2ff2ff2ffc62001d40d26db4c62484c40c403c030030030001adb4003d40d26db4c62484484c403c030030030001a1d3026),(48,12,0x483c3fc3f3bfc3f2ff2ff2ff020000db3c61d69d3fd25db3c61483483c3f3bfc3f2ff2ff2ff020d4fdb3c61b08db4c62006d3fd25db3c61483483c3f3bfc3f2ff2ff2ff0201d3253),(34,12,0xdb3c61c61b07db3c61c61008d65d25db3c61483483c3fc3f3bfc3f2ff2ff2ff000c61c61b08c62c62006d65d25db3c61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1092] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1092] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1092
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1096

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (40891852044801, [(4,0x1002c00010a400801482000490)]),
  (92375622453763, [(7,0x8d000803202000a4020028801005200081281000490)]),
  (64191242343428, [(3,0x4a4000414400204a0)]),
  (12183365427333, [(4,0xb200100a2080014408004a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(48,12,0xd6ad40005007c62484484c40c403003000161d31d30220003ef3f0002d3f0033f0004003002c61483483c3fc3f3bf2ff2ff001d40001003c62484c40c403c03003000161d31d3022),(48,12,0xc3fc3f3bfc3f2ff2ff01c0003efd69d3fb643f0004007002c61483483c3f3bfc3f2ff2ff01c1d31d3000c61c62002b00c62004003c62004003c62004c61483483c3fc3fc3f2ff2ff),(45,12,0x3efc61b073efc61006aff3efc61006000b633efc61008000000c61006c61483483c3fc3f3bfc3f2ff2ff000c61b08c62004c62002003c62004003c62004c61483)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (110262011828739, [(7,0x8d000803201000b00004288010052004014200204a0)]),
  (66751585989037, [(3,0x200c200202c00010508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(64,12,0x4c61483c3fc3f3bfc3f2ff2ff01cd4f000001003004d3fd25001002c61483483c3f3bfc3f2ff2ff01c1d31d3000c61c62002b00c62004d25001970004c61483483c3fc3fc3f2ff2ff001d40d26001c62484484c40c403003000161d31d3022),(36,12,0xc61b07000c61006affd61c61006d2500000096f006c61483483c3fc3f3bfc3f2ff2ff000c61001c62004c62002d25001970)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (111264891374081, [(6,0x13100004c201002c000085400801480040508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(48,12,0xc3fc3f3bf2ff2ff2ff01c000c61001c62004d3fc62002aa0aa0004c61483c3fc3f3bf2ff2ff2ff01c000000001001004d3faa4002aa0002c61483483c3f3bf2ff2ff2ff01c1d31d3),(39,12,0xc61000000c61006d3f000aa3c61006000a9fa9f006c61483483c3fc3f3bf2ff2ff2ff000c61001c62004d3faa4c62004aa0002c61483)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(48,12,0x483c3fc3fc3f2ff2ff2ff01c553c61d69d3fc62002554aa0004c61483483c3fc3f2ff2ff2ff01c553c61554c62004d3fc62002554c62004c61483483c3fc3f2ff2ff2ff01c1d31d3),(46,12,0x553c61c61553c61c61006aff553c61c61008000c61c61006000553c61a9f008c61483483c3fc3fc3f2ff2ff2ffc61c61c62c62004c62c62004c62c62004c62aa0004c61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(27,12,0x1d31d31d31d31d3d69d3f1d3aa3c61c610081d3a9fc61c61008c611d31d3c3f1d31d3c3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(27,12,0xd4f000000c61b07000000c61008d3fb63aa3c61006d4fa9fc61006c61483483c3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(23,12,0xc61d69d3f000aa3c61006000a9fc61006c61483483c3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(31,12,0xc61c61b07000c61c61008b73c61c61006b63c61c61006000a9fc61a9f008c61483c3fc3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(31,12,0x593000c61c61593000c61c61008d61c61c61006593aa3c61c61008593c61a9f006c61483c3fc3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9fc61a9f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaa3c61c61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaff000d61c61c61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07000000c61c61)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_532_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 532, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 532, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_532_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (108516112124417, [(9,0x4c800013020400b000022820008540080148002044820210c0080308)]),
  (43983336192386, [(11,0x800d001002c00200a80080282010054000414228004a0200124001044820010c0400308)]),
  (14604500212227, [(6,0x23400080a8004014810004902001120040308)]),
  (53197929616388, [(6,0xb020004a8008015000125101801120200308)]),
  (108974356603525, [(12,0x8203400002c80000b020004a80080282004052001014400404a0010124008044801010c0100308)]),
  (64130661223433, [(5,0x20c10000aa000405400201120010308)]),
  (100185148562314, [(10,0x8003040008c080102c00800a80040148010051004014200024a00201120004308)]),
  (70925677791758, [(3,0x400a080081480008490)]),
  (38604131849361, [(3,0x80c1008015000204a0)]),
  (54761673786259, [(7,0x800c101003022000b00100282010054010014400084a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(64,12,0xc4030030000300d1d41d401e005da0da0009003484484c403c03003000030051d41d401e0030013f000b003484484c403c0c403000010071d41d400300302279f009001da0001003484484c403c0c403000011d41d40017a002000f00f0341c3),(64,12,0x79f02800f00f000000d9fd9f000000d3f483483c3f3bfc3f2ff2ff001da000b001003484c403c0c40300300016001da000d001005484c403c0c40300300016009da0da00070074844843c0c403003000161d31d300355400d009003484484c40),(64,12,0x79f000000d9f32f001da0001006009b74009006009001da0006483483c3fc3f3bfc3f2ff001001001003001484c40c403c0c40300016d50da0003003003484484c403c0c403000161d31d3009001001003001484484c40c403c0c401d41d401a),(64,12,0x483483c3fc3f3bfc3f2ff00100d001005001484c40c403c0c403000160093f000d007009484484c403c0c403000161d31d300300d003003003484484c40c40c4030000d1d41d401c0053f0003003003484484c40c403c03000051d41d401c028),(64,12,0x6483483c3fc3f3bf2ff2ffda0c90003003003484c40c403c0300300016da0c90ea800500f484c40c403c0300300016da0da0003003003484484c403c03003000161d31d30260000003ef0000013f000d0060033f000b0060030013f0960008),(64,12,0x13006483483c3fc3fc3f2ff2ff011013003003003484c40c40c4030030001655400d00d00d013484484c40c4030030001655400d003003003484484c40c403003000161d31d3026000d9fd9fc8fda0da0c90006005b74da0009008009da0960),(64,12,0xd9fd9f000b08da0da000d008b74da0007006009da0960006483483c3f3bfc3f2ff2ff01cd4fd9fd9f000b08da0da000d008b74da000d006d50da0960960008483483c3f3bfc3f2ff2ff01c1d31d300055300000055400d00d006e9f003554),(64,12,0xd9f00000000a000000d9f95f95f00a483483c3fc3f3bfc3f2ff2ff593d9f000000001da0013001008da000b007006001960013006483c3fc3f3bfc3f2ff2ff01c000d9f000000ea7b7400d009006001da0960006483c3fc3f3bfc3f2ff2ff01c),(14,12,0xd9fd9f000000b07d9fd9f00000000aaffb73)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_656

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (38180922384897, [(9,0x4c800013020400b000021500200520800128002044820210c0080340)]),
  (89077085641219, [(10,0x23400200c804002c0010054004014800204a080011408004480080d00040308)]),
  (30108126712836, [(7,0x800b000801440200508040128050044800810c0020340)]),
  (64993891492485, [(12,0x8203400002c80000b020040520800144200050801012800c045002011204004300800d01000308)]),
  (90175318068233, [(8,0x83040002c0801015000044a002011202004300800d00010308)]),
  (67852347976586, [(9,0x2000c100023020040b00040148020051004014200024a02001140004308)]),
  (89748408900370, [(5,0x20c10000ac001005200801120040340)]),
  (54761673851795, [(3,0x800c108002c00080540)]),
  (5723084132757, [(3,0x80c100101420004340)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(64,12,0xc403003003000030071d41d401e003003da0007da0484484c403c03003000031d41d400301e0030033f0009da0484484c403c03003000030071d41d400302079f007007da0007da0484484c403c03003000091d41d40077a002000f00f0341c3),(64,12,0x7a002000f00f034000000d9fd9f000000d9f483483c3f3bf2ff2ff2ff003da0009009da0484c403c0300300300016003da000b007da0484c403c0300300300016007da0da0007da04844843c03003003000161d31d3003554009007da0484484),(64,12,0x9001c80484c40c403003003000050051d41d401e003003da0007c80484c40c403c03003000030071d41d40030200030013f0009c80484c40c403c03003000010051d41d400102079f007001da0001c80484c40c403c03003000051d41d4001),(64,12,0xc403c03001d41d401a79f02800f00f000000d9fd9f000000c7f483c3fc3f3bf2ff2ff2ff001da000d001c80c40c403c0300300300016007da0da0007c80484c403c0300300300016007da0da0011c80484c403c03003003000161d31d3003554),(64,12,0xc80484484c40c403003000051d41d401c02679f000000d9f32f001da0001006d9fc7f483483c3fc3f3bf2ff2ff001001001da0c80484c40c403c0300300016007da0005da0c80484484c403c03003000161d31d3007001001da0c80484484c40),(64,12,0x1d3003007003da0c80484484c40c403003000071d41d401c0260000003ef0000013f000d006d9fc7f483483c3fc3f3bf2ff2ff00100d001da0c80484c40c403c03003000160073f0005da0c80484484c403c03003000161d31d3003009001da0),(64,12,0x484484c4030030030001655400b005da0c80484484c403003003000161d31d3026000000d9f000003da000b006d9fc7f483483c3fc3f3bf2ff2ff003007003da0c80484c40c403c0300300016007da000bda0c80484484c403c03003000161d3),(64,12,0xc7f483483c3f3bf2ff2ff2ff01cd4fd9fd9f000b08da0da000b008d9fc7f483483c3f3bf2ff2ff2ff01c1d31d300055300000055400b001006d9fc7f483483c3fc3f2ff2ff2ff009001001da0c80484c40c40300300300016554007005da0c80),(64,12,0xd9fd9f000000b07d9fd9f00000000ad9fc7f483483c3fc3f3bf2ff2ff2ff593d9f000000001da000f001008d9fc7f483c3fc3f3bf2ff2ff2ff01c000d9f000000ea7d9fc7f483c3fc3f3bf2ff2ff2ff01c000d9fd9f000b08da0da000b008d9f),(2,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 656] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 656] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_656
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (75878684525955, [(8,0x23400200c80004284010054000094810004908001140800448)]),
  (66628662895237, [(6,0x203400002c0820014820005102101280040450)]),
  (39690659562760, [(7,0x20c80004284020054040014404004a00801120004430)]),
  (28946289134601, [(3,0x20c100801480080448)]),
  (14960097827722, [(5,0x2000c10000a8400024a02001140800448)]),
  (93132308066572, [(3,0x4d000081120008430)]),
  (15653505938445, [(3,0x8c0800815000024a0)]),
  (73957908717840, [(3,0x4d000009280010448)]),
  (110892528050455, [(3,0x80c1010015000044a0)]),
  (89439073443993, [(3,0x400d0002028400044a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x1c0013f0d40da0001484484c403c03003000011d41d401c02879f000000d9f32fd3fd9fde1483483c3f3bfc3f2ff2ff005330d40da0005484c403c0c403003000161d31d300b005d40da0005484484c403c0c403001d41d401a79f02600f00f),(64,12,0xc403003001d41d401a0240000003ef000d3fd9f0010013f0006483483c3f3bfc3f2ff2ff001007d40da0001484c403c0c403003000160053f0d40da00054844843c0c403003000161d31d300f009d40da0005484484c40c403003000051d41d4),(64,12,0xda0001484c403c0300300300016da0c90d40da0001484c403c03003003000161d31d3024000000d9f000d3fd9f001001da0962008483483c3f3bfc3f2ff2ff001003d40da0001484c403c0c403003000161d31d3003003d40da0009484484c40),(64,12,0x553000000d3fd9f013554962006483483c3fc3f2ff2ff2ff01100dd40da0005484c40c40300300300016554003d40da0005484484c403003003000161d31d3024000d9fd9fc8fd3fd9f001da0da0962008483483c3f3bf2ff2ff2ffda0c90d40),(64,12,0xc3f3bfc3f2ff2ff2ff593d9f000000d3fd9f001da0962006483c3f3bfc3f2ff2ff2ff01c000d9f000000d3fd9f001da0962006483c3f3bfc3f2ff2ff2ff01c000d9fd9f000d3fd9f005da0da09620084834833bfc3f2ff2ff2ff01c1d31d3000),(16,12,0xd9fd9f000000d3fd9f000000d9fd9f96100a483483)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (58290760063491, [(9,0x8d000803202000a80008150010052000812810004908001140800448)]),
  (3719906366468, [(5,0x8d000012a002005081001120020430)]),
  (21019868308101, [(11,0x2080d00000b200002c080012a00200a08210148004050821012800c04500201120400430)]),
  (91368376763656, [(7,0x400a08400150001052010012802004902001120004430)]),
  (9019668541708, [(3,0x10a800101420008490)]),
  (44537398725134, [(8,0x803400800c101002a00400a0800214800025080081280008490)]),
  (82790227435793, [(4,0x43040002a800021501000430)]),
  (81149952918419, [(6,0x2003040400c080022a000805400021280010448)]),
  (19363900271381, [(3,0x10c100101480800448)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0xd9f32f003b74005006d9f005005da0006483483c3f3bfc3f2ff2ff59433000dda0007484c403c0c40300300016005da0003da00054844843c0c403003000161d31d3003005003da0005484484c403c0c403001d41d401a79f02800f00f),(64,12,0x3ef0000013f000f006d9f0050053f0960008483483c3f3bfc3f2ff2ff001011001da0005484c403c0c403003000161d31d300100f001da0005484484c40c403003001d41d401a0013f0001da0007484484c403c03003000011d41d401c02679f),(64,12,0xd9f000001da0005006d9f005005960006483483c3f3bfc3f2ff2ff001005001da0005484c403c0c40300300016005da0005da00054844843c0c403003000161d31d3001005001da0005484484c40c403003000051d41d401c026000000),(64,12,0x161d31d3024000d9fd9fc8f001b74da0c90008d9f00bda0ab0006483483c3f3bf2ff2ff2ffda0c90001da0007484c403c0300300300016da0c90001da0007484c403c0300300300016da0da0009da000b4844843c03003003000161d31d3026),(64,12,0xd4fd9fd9f000b74da000b006d9f005da0ab000b0084834833bfc3f2ff2ff2ff01c1d31d3000553000000e9fd9f00555400b006483483c3fc3f2ff2ff2ff00f00fea0da0007484c40c4030030030001655400b005da0005484484c40300300300),(64,12,0xaffb73d9f000faf00ad9f000f9fd9faaf95f00a483483c3f3bfc3f2ff2ff2ff593d9f000000da000d00f006d9f594ab0960006483c3f3bfc3f2ff2ff2ff01c000d9f000000b7400b005006d9f005da000b006483c3f3bfc3f2ff2ff2ff01c),(5,12,0xd9fd9f000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_832

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (27765539617154, [(7,0x800d00000b200440a1008028228004a00101240040450)]),
  (14310330434947, [(7,0x8d000803200010a1000094810004908001140800448)]),
  (74088591823876, [(5,0x8d0000828400105100401280500448)]),
  (75445693883013, [(9,0x2c80000b022000a10200148200051001014208404a00101140080448)]),
  (30998274900872, [(10,0x83400020c800202840400a08440144020050800412803004900401120004430)]),
  (93132308066572, [(6,0x13040004a1002014800405080021140020448)]),
  (26945212680718, [(8,0x8003201000c10100282002852000094200204a00021240040450)]),
  (49573418781204, [(3,0x4a080011480800448)]),
  (11770398091669, [(3,0x80c100041280100448)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x584003009484c40c403c03003000031d41d401c02879f000000d9f32f583de1009009da0006483c3fc3f3bfc3f2ff2ff009da0584009009484c403c0c403003000161d31d3009009584009009484c40c403c0c403001d41d401a79f02600f00f),(64,12,0x3ef0005830030033f00060090093f0960008483c3fc3f3bfc3f2ff2ff00300b58400300fc40c403c0c403003000160073f0584005009484c403c0c403003000161d31d3005011584005009484c40c40c403003000051d41d401c0033f0),(64,12,0x24000000d9f000583001001da0007008001001960006483c3fc3f3bfc3f2ff2ff00300758400300dc40c403c0c4030030001600dda058400b00d484c403c0c403003000161d31d3001007584001001484c40c40c4030030000d1d41d401c026),(64,12,0x30001655400d584007009484c40c403003003000161d31d3024000d9fd9fc8f583001da0da0962008001da0ab0006483c3fc3f3bf2ff2ff2ffda0c9058400300dc40c403c0300300300016da0da0584009009484c403c03003003000161d31d3),(64,12,0xab0006483c3f3bfc3f2ff2ff2ff01cd4fd9fd9f000583007da0da0006009da0ab000d008483c3f3bfc3f2ff2ff2ff01c1d31d300055300000058300155400700600155400d006483c3fc3fc3f2ff2ff2ff554007584005009484c40c40300300),(60,12,0xd9fd9f000000583000000d9fd9f96100a000000d9faaf95f00a483c3fc3f3bfc3f2ff2ff2ff000d9f000000583003da000700600dda000d006c3fc3f3bfc3f2ff2ff2ff01c000d9fd9f000583009da0da0962008009da0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 832] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 832] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_832
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_1072

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (43983697230210, [(3,0x800d000102820010448)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(48,12,0xc3f2ff2ff01cd4fd9fb08da0004b74002d9fde1d50da0004483483c3f3bfc3f2ff2ff01c1d31d3000000b08002b00002d9fde1001fa0004483483c3fc3f3bfc3f2ff1d31d30201d3),(41,12,0xd9f32fb07d9f32f006affb7332f006d9fde1000f9fd9f006483483c3fc3f3bfc3f2ff2ff59332f594330004330002d9fde1594002483c3fc3f3bf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 1072] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 1072] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_1072
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_1096

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (43983848226178, [(5,0x800d000102840200a0840014400804a0)]),
  (93475134081539, [(6,0x23400200c800202a00010a100401481000490)]),
  (65292498801668, [(3,0x400c800082840010510)]),
  (74330000218375, [(3,0x40b0000414400024a0)]),
  (92477955113224, [(4,0x83400400a084001480200490)]),
  (54990887160841, [(3,0x20c102002c008004a0)]),
  (56202561133450, [(3,0x2000c102002a00100520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(64,12,0xd9f001002001960004483483c3fc3fc3f2ff2ff007ea0da0001001484484c40c403003000161d31d30220003ef3f00020033f0004d9f0033f00040093f0004483483c3fc3f3bf2ff2ffea8003da0003009484c40c403c03003000161d31d3022),(64,12,0x3ef0060000003ef95f008483483c3fc3f3bfc3f2ff2ff000000ea700d002d9f003002fa0960004483c3fc3f3bfc3f2ff2ff01c0003efb083f00043f0002d9f0053f0004fa03f0004483483c3f3bfc3f2ff2ff01c1d31d300000000b002e9f),(14,12,0x3ef000b073ef000006aff3ef000006d9f000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (43983294249346, [(5,0x800d001002840200a0800414200804a0)]),
  (111067351582083, [(3,0x200c800042840002520)]),
  (53989035087239, [(4,0x13020040b0000414200024a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(64,12,0xc3fc3f3bfc3f2ff2ff01cd4fd9fb08da0004da0002d9fd50da0004d50960004483483c3f3bfc3f2ff2ff01c1d31d3000000005002e9fd9f001962004001002483483c3fc3fc3f2ff2ff005ea0da0001001484484c40c403003000161d31d3022),(42,13,0x6cf800160ed9f00000195fed9f0000019b3e000000367d2c200800000012be006241920d87ec3f1dfb0fc5fe2ff0000001d4f100001367c0069620023e80004483)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(64,12,0xc90004da0c90004d9fda0962004ab0002483c3fc3f3bf2ff2ff2ff01cd9fc8fea7b74c90004d9fda0962004da0002483c3fc3f3bf2ff2ff2ff01cd9fd9fda0da0004b74da0004d9fda0da0004da0ab0004483483c3f3bf2ff2ff2ff01c1d31d3),(34,12,0xd9fd9fc8fd9fd9fc8f006affb73d9fc8f008d9f000d9fd9f961008000d9faaf006483483c3fc3f3bf2ff2ff2ffd9fc8fda0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (84779896930568, [(4,0x43040002b004001500200508)]),
  (3428091763594, [(3,0x8c080102c00200510)]),
  (3563392639248, [(3,0x100c08000ac00800540)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(48,12,0xc3fc3f2ff2ff2ff01c553000554003004e9fd9f554962004554002483483c3fc3f2ff2ff2ff01c553000554001004e9fd9f554002554960004483483c3fc3f2ff2ff2ff01c1d31d3),(39,12,0x553000000553000000006e9fd9f00055396100600055395f006483483c3fc3fc3f2ff2ff2ff000000001005004e9fd9f962002960002483c3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(31,12,0xd4fd9fd9f000b07d9fd9f000008b73d9f000006d9fd4fd9fd9f006d4fd9faaf95f008483483c3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(31,12,0xd9fd9f000b07d9fd9f000008b73d9ffaf006d9f000d9fd9f961008f9fd9faaf006483483c3f3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(26,13,0xd9f0000001d4eb7300043fc00cd9f000367d2c20067cfb67d2be006241b0fd87e3bf61f8bfc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(30,13,0xb26d9f0000000b26d9f0000000010d9f00043fc00cd9f2c9b67d2c20062c9aabd2be006241b0fd87e3bf61f8bfc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xd9faaf95f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xd9fd9f961)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaffb73d9f000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07d9fd9f000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_548_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 548, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 548, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_548_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_584

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (108476967697794, [(7,0x10c081002c00200a8004015000105082001280800490)]),
  (29149440509315, [(7,0x200c802003100080a8000094801005084001242000450)]),
  (96880265568901, [(10,0x8003400002c40000b020080b000012a00040520800144204050801012800c0450)]),
  (36403532792072, [(8,0x2003100020c20000ac00080a8040015010005100801420200490)]),
  (85564670348297, [(4,0x83040800b00000aa00040540)]),
  (4080673557386, [(5,0x2000c100102c00200a8004014200024a0)]),
  (36085166287374, [(5,0x800c100102c00400a8000a1480008490)]),
  (55647775593237, [(5,0x200c200022c000405080201240400450)]),
  (57047098626463, [(3,0x40c200022a00200450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x121d31d3022000000000000b0800f005006005011005006483483c3fc3f3bfc3f003005005003484c40c403c0c4001200300f005003484484c403c0c400121d31d3005005005005484484c40c40c400051d41d40180221d300f00f00f1c31c3),(64,12,0xc4030001200500b001001484484c40c403000121d31d3022000000000c8f007007001006b00003007001008483483c3fc3f3bf2ff007001001001484c40c403c0300012003c9000d003484c40c403c030001200300f001001484484c403c0300),(64,12,0x483c3f3bfc3f2ff018d4f000000000b0800500700b00800300700b006483483c3f3bfc3f2ff0181d31d300055300000000500b00100600500500b001008483483c3fc3fc3f2ff1d40010010011d4c401d4c40300012005005005005484484c40),(64,12,0xa483483c3fc3f3bfc3f2ff593000000000594007009001008007009001006483c3fc3f3bfc3f2ff018000000000000b0800500d00500800300d005006483c3fc3f3bfc3f2ff018000000000000b08005007005008005007005006483),(15,12,0xb0700000000000000aaffb73000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 584] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 584] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_584
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (72033749435779, [(9,0x8d000803200800c40010290010054000094810004908001140800448)]),
  (61702335406725, [(9,0x80d00000b200002c08100290084052080014408404a00101140008448)]),
  (35292889887624, [(6,0x23042000a4040015000105201001280100448)]),
  (21217619894545, [(3,0x20c080042900200540)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x10013f0005008483483c3f3bfc3f2ff001005d40001484c403c0c403000120033f0d400034844843c0c403000121d31d3003005d40003484484c40c403000031d41d40180013f0d40001484484c403c03000011d41d40180241d300f00f00f),(64,12,0xc401d4300300012001c90d40001484c403c03003000121d31d3020000000000000d3f001001aa4003008483483c3f3bfc3f2ff001003d40001484c403c0c403000121d31d3003003d40003484484c40c403001d41d40160200000003ef000d3f),(64,12,0xd3f003aa40030064834833bfc3f2ff2ff0181d31d3000553000000d3f003005003006483483c3fc3f2ff2ff1d3554003d40003484484c403003000121d31d3020000000000c8fd3f001aa4c90006483483c3f3bf2ff2ff1d41d4d400011d4),(56,12,0xd3f000b63aa300000000a483483c3f3bfc3f2ff2ff593000000000d3f001aa4005007008483c3f3bfc3f2ff2ff018000000000000d3f001005003006483c3f3bfc3f2ff2ff018000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_832

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (10462039901571, [(5,0x8d0008032000025204001240800448)]),
  (53984990200712, [(4,0x832010005101001280100448)]),
  (90383528997132, [(4,0x130400805201001280020448)]),
  (11667310351125, [(4,0x8030800405080201240080450)]),
  (92095108534426, [(3,0x2000c080081480004450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x3ef00058331f483c3fc3f3bfc3f2ff001005584320c40c403c0c403000120033f0584320484c403c0c403000121c31c31c40051c43201c4c401c4c403000031c41c40180013f0584320484c40c403c03000011c41c40180241c300f00f00f),(64,12,0x1c3000000000c8f58331f483c3fc3f3bf2ff2ff1c31c40071c43201c4c401c43003000121c31c302000000000000058331f483c3fc3f3bfc3f2ff1c40091c4320c401c41c4c40300012d50007584320484c403c0c403000121c31c31c3022000),(32,12,0x1c31c31c30000000001c331f1c3c3f1c31c3c3f2ff2ff1c31c31c30000001c331f1c31c31c3c3f2ff2ff0181c31c31c3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 832] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 832] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_832
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_1096

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (89626875004291, [(5,0x8d000202a02000a400009481000490)]),
  (81233731163140, [(3,0x4a8000094400204a0)]),
  (56163296092805, [(7,0x2000d00000b040004a80200290001052080014400404a0)]),
  (56983975168778, [(4,0x8003040040b0008014400024a0)]),
  (45979831405070, [(4,0xb040040b0000a1480008490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(64,12,0x2ff0181d31d300000000700200500500400500500431f483483c3fc3fc3f2ff007003005320484484c40c403000121d31d301e0003ef3f00020013f00040013f000431f483483c3fc3f3bf2ff009001001320484c40c403c03000121d31d301e),(59,12,0x3ef000b073ef000006aff3ef000006000b633ef00000831f483483c3fc3f3bfc3f2ff000000b08009004005002b6400500431f483c3fc3f3bfc3f2ff0180003efb083f00043f0002b643f000431f483483c3f3bfc3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (48931096903042, [(5,0x2c200043020040a8000414200804a0)]),
  (47700371346436, [(4,0x1003020010a4008014200024a0)]),
  (44069339308677, [(5,0x2c080202c00004a808002900010520)]),
  (67972459138057, [(3,0x4c202002c00080508)]),
  (92041603779466, [(4,0x23020040b0004014200024a0)]),
  (70968609449488, [(3,0x4d0010029000024a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0x4005002b6400500431f483c3fc3f3bfc3f2ff018d4f000b08007004001002b64aa400431f483483c3f3bfc3f2ff0181d31d3000000009002b0000100400b00300431f483483c3fc3fc3f2ff009001003320484484c40c403000121d31d301e),(29,12,0xb07000000006aff000000006000b63aa300000831f483483c3fc3f3bfc3f2ff000000b08005)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (90816020233602, [(3,0x40c401002c00010508)]),
  (39155905102469, [(6,0xb100002c200202c00004a800101480040508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0xc8f000000c8f006affb73000c8f008000aa3c8f00631f483483c3fc3f3bf2ff2ff1d3000c8f003c90004003c90004c9000231f483c3fc3f3bf2ff2ff018000000001003004003003004aa400231f483483c3f3bf2ff2ff0181d31d3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (55700459896194, [(5,0x20c101002c00200a800012900010508)]),
  (44103707435653, [(4,0xb020080b008002902000510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0x553000000553000000006aff55300000000800000000000631f483483c3fc3fc3f2ff2ff1d3553000554003004554fb000400300231f483483c3fc3f2ff2ff01855300055400100455400100400100231f483483c3fc3f2ff2ff0181d31d3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0xd4f000000000b07000000000008b73000000006b63aa300000631f483483c3f3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0xb07000000000008b73000faf006b63aa300000631f483483c3f3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0xb07000000000008b73000000006b6300000000631f483c3fc3f3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_1344

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(16,12,0x61d3aa300000000831f1d3c3f1d31d3c3f2ff2ff),(10,9,0x3a7d3e9f4fa7d30074c11d3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_1344
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb63aa3000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaffb73000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07000000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_560_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 560, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 560, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_560_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_656

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (47969065258370, [(8,0xb200040c400043020400b0000814801005102001280004320)]),
  (10462023123459, [(7,0x200c802003101000b0000094800045080081280800450)]),
  (92780214000644, [(5,0x20c2000230400025100009282000320)]),
  (105676358591109, [(9,0x2080d00000b200004c080202c0004052080014200404a00301140400320)]),
  (110783653183751, [(4,0x43080040b000021420080450)]),
  (53995719229704, [(3,0x800c400801422000320)]),
  (14096414561289, [(7,0x4c200083040800b0001014402004a00801140010320)]),
  (61702241590154, [(4,0x8003040040b000401480100508)]),
  (57218000698784, [(3,0x4c100021420800320)]),
  (27763930749217, [(3,0x2000c200041421000320)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 31 [(64,12,0xc3f3bf2ff2ff1d3001001005001484c403c030030001200700b013011484c403c03003000121d31d3007001005001484c40c403003001d40010071d41d401c00700700d007484c40c403c03000071d41d400701a00f00f00f00f00f0301c31c3),(64,12,0x30090070063df483483c3fc3f3bf2ff0030070033e0484c40c403c03000120030090033e0484484c403c03000121d31d30070070033e0484484c40c403000031d41d401802200f00f00f00f00f000000000000000000483c3f),(64,12,0x483c3f3bf2ff2ff018d4f00000000000300300900f0083df483483c3f3bf2ff2ff0181d31d300055300000000100d0010063df483483c3fc3f2ff2ff1d30010010013e0484484c403003000120031d40033e01d41d4c403003000121d31d3022),(49,12,0xb0700000000000000a3df483483c3fc3f3bf2ff2ff1d300000000000000100100f0010083df483c3fc3f3bf2ff2ff01800000000000000100100d0010083df483)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 656] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 656] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_656
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (50821460934018, [(9,0x800d00000b200040c400043020400a1000414208004900101140400310)]),
  (31207562845188, [(7,0x400c400083080800b0080828400025100801240008310)]),
  (10015119507720, [(3,0x20c204001420200490)]),
  (96880171228042, [(6,0x203080008c080102c001005200401420800450)]),
  (23304733432076, [(7,0x200c800103080084a1002014800045100021140004310)]),
  (99307219094030, [(3,0x200d000021240040310)]),
  (30590326821782, [(3,0x800d000022840040490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 31 [(64,12,0x3000121c31c302000f00f00f00f00f1c31c31c30000000001c31c31c3c3f2ff2ff1c31c31c31c31c300b001003001484484c403003001c41c40011c41c401c001001009001484484c40c403000090011c41c401a00f00f00f00f00f0301c31c3),(64,12,0x600d001003001008483483c3fc3f2ff2ff1c31c30010051c40011c41c4c403003000121c31c3022000000000000b08007007006001001009001008483483c3fc3fc3f2ff0090070070091c4c401c4c40300012001007007001484484c40c40),(49,12,0x1c31c31c30000000001c300000000000096100a1c31c3c3f1c3c3f2ff2ff1c31c31c31c30000001c30090030039620081c31c31c3c3f2ff2ff0181c31c31c3000000000c8f003003c90)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (99646651776386, [(7,0x40c200103040008a8000814800105082001280840490)]),
  (58836254295427, [(8,0x803200200c400803082000a8000094801005084001242000450)]),
  (17717575328389, [(6,0x8003400004c080012a0080052001012800c0450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x4843c03003000121d31d3022000000000000005003fb00063df483483c3f3bfc3f2ff0030050033e0484c403c0c403000120030030033e04844843c0c403000121d31d30050050053e0484484c40c403001d41d41d401802200f00f00f00f00f),(64,12,0x63df4834833bfc3f2ff2ff0181d31d3000553000000005554001fb00083df483483c3fc3f2ff2ff1d31d31d31d3020000000000c8fb00003001c900083df483483c3f3bf2ff2ff1d3003c900013e0484c403c03003000120030010013e0484),(44,12,0xaffb73000000faf00a3df483483c3f3bfc3f2ff2ff1d3000000000000003001fb00063df483c3f3bfc3f2ff2ff018d4f000000000003001001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (15568369368450, [(8,0x2003400040c200103040008a801102840010508a001280800490)]),
  (22411604038660, [(6,0x1003100020c200012a02020a100009440200490)]),
  (96882412528261, [(6,0x203400002c800012a02000a108001420040450)]),
  (106772277362952, [(7,0x20d000083200800c4000428410005100801420200490)]),
  (44110189763466, [(5,0x2000c202002a001005080009280800450)]),
  (14553997127949, [(3,0x4c400021422000490)]),
  (59496066296597, [(4,0x803080008a100081280080450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x1d300b001001001484c403c03003000121d31d3020000000000000005009fb400600500500d962008483c3fc3f3bfc3f2ff005009005005484c403c0c403000121d31d31d41d400900d1d4c401d4c403000091d41d401802000f00f00f00f00f),(64,13,0x16e8001000801800a0070008018906c3f1dfb0fc5fe2ff00c074c3a60002a980000000012aa000620000800095512c4006241b0fd87ec3f17f8bfc3a61d30e9874c3a60220000000000c8f580000c002c90004001c0060014b10020906c3f61f8efc5fe2ff),(48,13,0x15feb7300000021fe00a00000000000004b08028906c3f61f8efd87e2ff17f874c00000000000000060037d8001800e003001a58801048361f8efd87e2ff17f8061a9e000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (50168049712514, [(3,0x2c801002840020520)]),
  (63880544158600, [(4,0x83080002b000202840200508)]),
  (88090520656778, [(6,0x203080008c080102c00800a800401480100508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0xb07000000006aff000fb30063df000000000961008483483c3fc3f3bfc3f2ff000000b080050040050023df001962004483c3fc3f3bfc3f2ff018d4f000b080030040050023dfd50003004483483c3f3bfc3f2ff0181d31d31d3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (75153668217860, [(5,0x400c400083080004a808082841000508)]),
  (111311020503309, [(5,0x4c400042c00002a100801480008508)]),
  (91545352888474, [(3,0x1000c201002c00004508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0xc8f000000c8f006affb73000c8f0083df000000000961008483483c3fc3f3bf2ff2ff1d3000c8f003c90004b74c900043df003962004483c3fc3f3bf2ff2ff0180000000030050040010010043df001001004483483c3f3bf2ff2ff0181d31d3),(3,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(30,12,0x1d31d31d31d31d30001d30061d31d30000000083df0005539610061d31d3c3f1d3c3f2ff2ff1d31d31d31d31d3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0xd4f000000000b07000000000008b730000000063dfd4f000000006483483c3f3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(26,12,0xb07000000000008b73000faf0063df000000000961008483483c3f3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0xb07000000000008b730000000063df000000961006483c3fc3f3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x961)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaffb73000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07000000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_584_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 584, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 584, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_584_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (70930882200963, [(5,0x8d000803200800a200009481000490)]),
  (100185242378885, [(3,0x2c800402880040510)]),
  (35742111017486, [(3,0x800c100202880008520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x5970008483c3f3bfc3f2ff2ff018000000000000d3f003aa09700064834833bfc3f2ff2ff0181d31d31d3000000000c8fd3f001aa0970006483483c3f3bf2ff2ff1d31d41d4d400011d4c401d43003000121d31d302000f00f00f00f00f00f),(28,12,0xd3f000000a9f00096f00a483483c3f3bfc3f2ff2ff1d3000000000000d3f001aa0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (10070811229570, [(5,0x40c200802a00040a080041420800490)]),
  (82586614407813, [(5,0x80d00000b102000a080101440040490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(48,12,0x1c3c3f2ff2ff0181c31c31c31c3000000000c8fb00b74001c90008003003960006483c3fc3f3bf2ff2ff1c31c40010010011c4c401c43003000121c31c302000f00f00f00f00f00f),(32,12,0x1c31c31c30000000001c3000fa300095f95f00a1c3c3f1c31c3c3f2ff2ff1c31c31c30000001c3fa00039600061c31c3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (74054156590084, [(3,0x20c200012a01000508)]),
  (86123658466449, [(3,0x8c400042820004508)]),
  (55579056116501, [(3,0x200c200022c00040508)]),
  (85385161085081, [(3,0x10c401002c01000508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(52,12,0xc8f000000c8f006affb73000c8f008000a9f96f00600000095f006483483c3fc3f3bf2ff2ff1d31d3000000007005004b74001004aa0002003960004483483c3f3bf2ff2ff0181d31d3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(24,12,0x8b73000000006d4fa9f000006d4f00095f95f008483483c3f3bfc3f2ff2ff),(5,12,0xd4f000000000b07)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(28,12,0xb07000000000008b73000faf006000a9f96f006f9f00095f006483483c3f3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(29,12,0x1d31d31d31d31d31d30001d30081d30000000061d3a9f00096f008fa300095f0061d3c3f1d31d3c3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xfa300095f95f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9f00096f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaffb73000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07000000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_592_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 592, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 592, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_592_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (38604703924488, [(3,0x20c801002880200510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(48,12,0x1c31c31c30000000001c3000000a9f00096f00a1c31c3c3f1c32ff2ff2ff1c31c31c31c30000001c3001aa09700061c31c31c32ff2ff2ff0181c31c31c300f00f00f00f00f00f00f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0x1d31d31d31d31d31d31d30000081d3aa30000061d3a9f000006c7f1d31d3c3f1d32ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0xb07000000000008b63aa3000006000a9f96f006c7f483483c3f3bf2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9f00096f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb63aa3000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07000000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_656_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 656, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 656, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_656_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_784_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xf9f00095f95f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 784, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 784, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_784_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_784_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9f00096f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 784, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 784, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_784_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_784_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 784, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 784, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_784_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_784_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 784, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 784, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_784_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_784_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 784, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 784, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_784_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_2568_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 2568, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 2568, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_2568_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_2568_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 2568, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 2568, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_2568_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_2568_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 2568, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 2568, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_2568_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_2576_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 2576, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 2576, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_2576_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_2576_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 2576, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 2576, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_2576_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_194_2576_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 194, 2576, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 194, 2576, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_194_2576_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_322

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (3074698610051, [(20,0x23400200c800803100200c208202a02000a402002880010a100011420400504000928080044820011104084240800c202002a002009108022240800850080212)]),
  (35226846925828, [(18,0x1003100008c20000b020004a200082840200508008128100248212011200044240100c220003041000a0820024882009100802240080850080212)]),
  (29156415936005, [(18,0xb400040c400013020004a808001421000504010120804044801011108004244000c202003040400a8000428240009202002440200850020212)]),
  (63505739811849, [(19,0x2000d008003202004c200083040002c080012a01000a400022840040504040128040048202011210003080200c1000228200409204002440008851000212)]),
  (59490045070218, [(15,0x200c800023020040b00200a840100508002141100044820011102004240100c200043044000a800022480010890020214)]),
  (5023162837518, [(20,0x803402000c800103101000c100023020040b001002900080a2010028200204a0800120820044810011100043044000a8100028200809200042440010850080212)]),
  (63100229297680, [(18,0x13400100c200023020002b001002900002a0802014100024a0001120801044810010910003084000c100102a008009200802240010850004212)]),
  (88115987073297, [(14,0x243040100b000042900100a0800114200404a010012080044480020c200403040200a800402820200890040212)]),
  (44742922623762, [(3,0x20c104002880080308)]),
  (100664463077910, [(5,0x2000c208003040008a1008014100102a0)]),
  (35994049271960, [(5,0x2c100042a00040a084001410100224)]),
  (61745124155545, [(6,0x1002c00080a0840014200044a08000922400244)]),
  (13617466103194, [(4,0x130400105080200920200244)]),
  (6106644779423, [(3,0x40c200081420080248)]),
  (27501795678505, [(3,0x4c2000094201002a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(64,10,0x340b0140b0040bc230000401014010040118805014280140700c0301c0302c0500f08f00050140300c0500c6200c050a00501c0300c0700c0b0140302f08f030000c0500c0300c03188030142c37c38),(64,10,0x40b0800100401d8803034010040103708f0300004030042018401004010040f00c0100401f03000040100c0100401188240140700c0301c030140b00c0bc23c0c000300c0300c0500c620a00102c01),(64,10,0x3708f0300068010040700c0b004010040bc2300004010680500c0301c0302c0502c0302f08f030000c05078010040101c0b004010040bc23c00040100c1c004010040b0140b004010040bc23c0c0001),(64,12,0x33083c000500500300300500301000500302803400000000000036136100bb7c00d00b00b00a00100100100700700a00100100100b00b00a3df31f3073bf2ff00100100100f00f00100100100f3c030001600100100100700500d001001001),(64,12,0x1c6200300900100100100d3083c030000100300102000f00500700300300700300500d0033c030000700300300300500301002400500900500d00b00500900b00b30830000500500500500500501000502673f005007003003007003009005),(64,10,0x40101c0302c010040102f08c00010041a0140300c0700c0b0140700c0bc23c0c00030141e0040100407024010040102f08f000100403070010040102c05024010040102f08f03000040102c2000401),(64,12,0x30037a001001000302a0df032000000000000c61c61009b7c00d00b00900ad3f00100100100700700a00100100100b00300ac613073bf2ff001001001c62009001001001c623c030001600100100100700500900100100100d3083c030001a),(64,11,0x60368800d006035843c060000d0801e0020040080f0120040080101ac21e000100200c0e79f01e03c008010020040780300200400bc060000400803002004080100494028000300603c0180f01e00c07b08780c0001a00),(64,12,0x1015fb000ad9f00100100100100300a00dfa0da000d00f00a3073bf2ff00100100100f00900100100100f3c0300016001001001015c900090010010010153083c030001a00100100f00300d00100100100d30830000100101a51000300300f),(64,12,0x3083c000100100301c00f00f00f0010010010010070030010010013c030000100100300100101001002400100b001da400b00500b00100b30830000100100500100101001000502624b032000000d9fd9f000000009b7c00d00f00900a001001),(64,12,0x100300a00b00b00b96000b00a3073bf2ff0010010010190170010010010173c030001686b00100100700300b00100100100b30830000100101a00500300300700300b00500300300b3083c030000300501e00100100100700b00100100100b),(64,12,0x1001002400500900500d00b00500900930800500500500500501001000502200500700300300700300b0030033083c000500500300500301001000302602e000000da3da300000000bb7cda400b00b00a00100100100700700ada3001001001),(64,10,0x2405f8009f001201c0501c0701409017e001f08f001601c0301c0302c0700c03c201701c160140300c0700c0b0140300f08f00050141a03c0f03c0f0140700c0301c030140300f08f000500c0301403),(64,12,0x300f00f00f00300300f3c03000161ff00700300700300b00700300300b30830000300701a00f00f00f00f00f1ff1ff030000000000000000000009b7c00d00b00900a00500500700700700a3df00700700300300300a3073bf00900501b019),(64,12,0xf00500d00930000900500500500501001002000500900500d00b00500b00900b30830000500500500500501001002402c4ff4ff0000000000004ff54b00b00b00300b00300a00700700300300300a00b00b00b96000b00a3073bf2ff500003),(64,11,0x4d8c01a02c0480a00202c0680b0160280080900204c0480a01602c0580d01602983aff0120040e80f0120040080f6000480480101a04c0280900200406b086000580780f01e03c0780f00a0240280d),(64,12,0x100100300a3bf2ff00f00f00f00f00f00f00f00f028e07e07000000000000d3f00700700700700700a00b00b00300b00300a00700700300300300ac7f3073bf2ff00900300300f00500f00300300f3c030001600f00f00f00f00f00f00f02c),(64,12,0xaaff00f00f00f00f00ab6b00000f00f00f00a000000a9f00f00f00a00000000000000f00a000f9f00095f95f00a3073bf2ff00f00f00f00f00f00f00f00f00f000000000000000000d3f00100100100f00d00a00100100101100300a001001),(11,4,0xfffffffffff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 322] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 322] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_322
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (38259069650307, [(20,0x23400200c400803080200c088202a02000a4000428400208a010014100024a0200111000244210210900023040200c088002a002009101002422008890080212)]),
  (35397306584068, [(23,0x400c400083080008c10000b020004b000012a00004a4000828401008a000114100105020081280002482001111080044200110900803040200c0840028280009120002428200890020212)]),
  (90729868207621, [(7,0x80d0004014080404820008c081002a00800910008212)]),
  (59778077887370, [(10,0x803200002a10200282000850400114080024a000812080023020080908004224)]),
  (92985429985806, [(12,0x803400800c801002900400a0800414080204a010011100104420020c080042440010890080212)]),
  (36709802233360, [(8,0x403100002b00000a8200805020040a801002440400908004212)]),
  (88115987067153, [(12,0x1203200410c100042902000a1004028200404240200a8100028200089100042420200890800212)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 31 [(64,12,0x300300101c061001e080010010030010010013e032000100300100300100100106202400100d00100100d00100b00100b0010050050010010010620010220050090030030030030030033e00090030030030030030030030620050260df030),(64,10,0x4030040300401f8009004030580500c0300f6200c0300fe0c800300c1800409004030040300401f80090040300403070010240100c0100c01007e00240100403068010340100c0100c01007e003401),(64,12,0x100240df02e63f000000000000361361b0800300300300300a00100100100300100a00100900100300100a3df31f00100100300100300132000ed50001001003001e180010013e03200010160090030030030030030030033e0009003016001),(64,11,0x200c008030020040080700200c0b51000600c01e5000600c0180300e00c01818f3e6cc0780f00201c008010060040080100201c0080100200c008010200401250001a00c0180300600c0180301a00c0180300600c01810),(64,12,0xd9fd9f000000b0800300300300300a00100100100300100ad9f00100700100100100a009007da096000d00a001001003001003001001d00010007001001003001e18001001001007001016007003003003003003003003003007003016001),(64,11,0x600c01be000601c0181600200401801006005f000100e00401816c9e68c0780f01e0072000100200c008017c00059000100600401801002040080240020340080101a0040580101600405e500020040801000208816000),(64,12,0x2400100d00100100d00100b00100b00100500500100101001000502263f02e0000004a34a3000000b0800300300300300a00100100100300100a3df00100700100100100a31f3bf007001001003001e180013e0001007001016007003003003),(64,12,0x100a009009da496000d00a0010010030010030013c000e64f009003003003003003003da4003009003016001001003001003001da400100900100301664f00f00f00f00f005009003003003003003da4003009003003003003003003010010),(64,12,0xf00f63f63f63f63f00000000000063f00100d00100d00100a00100d00100100100a64000d00b96000d00a63f63f00f00f00f00f00f00f63f63f02863f000000da3da3000000b0800300300300300a00100100100300100ada300100d001001),(48,12,0xf00f00f00f00f00f63f63f00064f00f00f00f00a000000a9f00f00f00a63f63f00000000f00a63f63f00095f95f00a00f00f00f00f3bf3bf3bf3bf01000f00f00f00f00f00f00f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_530

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (85386853891458, [(15,0x2c800802a00004a4000125004008a0040150004050404014080804a000211080204240020d000023080100c10080244)]),
  (55857022866819, [(18,0x23400200c800803100200c208002a02000a4000825000208a00401500004508140141000244210210900043400800c200103040800a80100244)]),
  (35226444272644, [(18,0x1003100008c201002a00020940040228020050800414080204a0000920808044820011080044248800d020003081000c120002a08800922080244)]),
  (37953335760389, [(18,0x103100002c202002c00004a8002025010008a0002150200050840014108004a00501208040448410111000844200410910003080400a81000248)]),
  (30381861284103, [(11,0x100c800102c00080a40400228000854000214200024a080012080044440080c20004244)]),
  (106507456293770, [(13,0x2000d000803200080940010228010050808014080024a0008120880044400410902003400400a80002248)]),
  (4622296261260, [(15,0x4d000013200008a40010142008050404114084004a0100120802444400811080403080040c100042a00020920008244)]),
  (85301042354317, [(13,0x10b0001029000108a00011500002502000928100048200111200024440200c100022a02000920802244)]),
  (10323671164432, [(9,0x4d0010029000208a002014100024a000411201003408000c200102a0)]),
  (88115987171601, [(8,0x1203200010a40002150000444810011084003400020c210802a0)]),
  (30295827952150, [(5,0x2c8000815000402a00400920100244)]),
  (50097785670680, [(4,0x80014100404480020c20004244)]),
  (109977204993434, [(3,0x40a800101110800340)]),
  (63862241823133, [(5,0x8d0010032000809400041120004244)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(48,11,0x24be8c3080300200c01b626c4005f0001002c00008010020040281700200431028006054018056c4d8807b20006c218000f00600c0280501e00c0186201a0a81a0df),(48,10,0x1762d8809007e0c8001c230000405004010780d01405d8b6202405f83200170801700024050342006c1b0176203c05f83200170801417014050141e),(48,12,0x13e03203080013000160030030033620090033e0320003003300016001003003362362e180013e032000130800130001a00100500536236200f0013e032000130800130001a00d),(48,12,0x62005026030000000da3da3361361009da4da436236200a00300300336236200a3df31f0010033623620013e032000e3070030033623620093200013080102ff001da4362362009),(48,12,0x530800500700500500500502006100d00d005005362362d403e000530800500f00500500500500d00500506202800b00b005005362362007005308007007007005005007005005),(48,10,0x17e00170801407014070700b02c07d8b6201c07f8007c200701c0b01c070780d03405d8b3001c05f8005c2005014070141c02c0b01762d8807017e0),(48,10,0xf8005014120340701f62d880701fe001f0801c160340501762d880f017e0017080141602c05d8b6201c05f8005c2007014070141a02c0501762d8807),(48,12,0x361361b0800700736236200ab0000700536236200a3df00b0053623620053e000c30700b00536236200700530800e0150073623620070073e030800701200b005005362007005),(48,12,0x300306202400d01300700736236200d00730000700d00d007007007007007062024003e0800300536236200332000330830000300300500500500d003003062028032000000000),(48,10,0xc1301762cc00700f2000f08c000300c1a00c0b00f62d880700f2000f08c000300c050140500c221840302c0301762d8b20c230002c03014050140b),(48,10,0xc8005c23000580b01405d8b6201c0dc8005c230001c0501c1c044130176201c0fc8005c2007014050600b02c07d8b6201c0dc8007c230001c0b01c1c),(48,12,0x31f00b00536236232000a3072ff01300736236200700332030830001200b003005362007003320003300012d5000300736236200700332000330830001651800500536236200f00d),(48,12,0x32000130800130000300101e0030010033623620010013e0320001308001300001003001005005001026061030000000000000361361b0800700736236200a003013aa436236200a),(48,12,0x30830000100500101c20fe08e08005362d4000f3e032000530800500500500501c00d00ddb4362362d4000d3e0320e7c30800f30000d00d00d00d0220030010033623300010013e0),(48,10,0xf832003b0700c03d8b620072000708042ff00403d8b6200401f8320c2001c001600c0300f6200c03f832000c03c00165a40d01762d8801007e0c8001),(48,12,0x10013e000100130000100101a0030010033623620010013e000100130000100100500500102006102ce07e07000000361361d3f00300100336236200a3df31f001003362362001),(48,10,0x340501762d8805027e001405c00070341a044130176201411f800501411014050141a0340901f62d8807027e001c07c000d01c070700300403d8b30),(48,10,0xbfc0100f62d8801007e0007000480100c03d8b6200401f8001007000580101405d8b6200401f8001007000580d01762d8801007e0007000040100418),(48,12,0x1c0030010033623620013e032030800130000500100500500302006102c000000000000361361d3f00300100336236200a3df0010033623620013e000c00300336236200100100c),(48,12,0x30000521001a0110130053620053e032030800501100500500501a00b00bdb43623620193e032030800b30000b2fc00b00b01e0030030033623300033e0320308003300005003005),(48,10,0x480100c03d8b62007e0c8308007000580101405d8b62007e0c8308007000580b01762d8801f8320c2300014010041802c0501762d8805f8320c2005),(48,12,0x7005db03e032000530800530000700501e0ef0ef02806100000000000036136100300300336236200a3df31f30700300336236232030800c2ff00b0050053620053e0320005300),(48,11,0x2c8000b08024bfc00b626c401c008017c0c8184001600058018036c401c018037c0c8001803600058008056c4d8a35001002f81900016100058001a016015b1362),(48,12,0x30001a00d3623300070010013e032000130830000500101a022000000daf361361b08007362362008003003362362008daf3df31f0013623620013e032000c307003003362362007),(48,11,0x66002212bdf63e00401b62660005f032001cc1c01b6266001c00b20002c20082ff00600db100700600df032000600d8001600200db133000e00400be064000584001),(48,12,0xb30800b30001a00b3623620070070093e032000730830000700b01a00b0073623620070070093e032000730800730000701c0240000003ef36132fb08007362330008003003362),(48,12,0xb00007362362008db33df31f00b0073623620073e032000e30700b3623620070093200073080102ff0090073620070070093e032000700730001600ddb436236246a51800d3e0320),(48,12,0x51800536200f00500f3e032000530800501601136200700500f3e032000530800700501651000536200700500f3e0320005308005007018020000000db3361361009007362362008),(48,12,0x220000003ef361b08007362006b000053620060110133f03620083df31f01b0053620053e032000c30701136200700f32000530800ed500073620070070113e0320007308007016),(48,12,0x2050f00000036136150f46100daa43623620083df31f0053623620053e032000c30700b0053623620070093200053080122ff0073623620070070093e032030800730001620f20f),(48,11,0x64002983aff6c4d8803801002f819030860004802b6200e01404be06400158001200ed89b1007002005f0320002c218001600ad89b146a002005f0320002c2180016),(48,12,0x3623620083df31f0010053623620013e032000e30700536236246a0013200013080102ff01c000000361361007362362006b0000736236200800d3623620063df31f3623620013e0),(48,12,0x32000500c2ff018d4f000000361361e17e170010033623620083df31f0010033623620013e032000e3070033623620070013200013080102ff01c517000000361361469517001aa4),(48,12,0x60010033623620083df31f30736236200700132030800c2ff018d4f0000003610090070073620080030033620060030033620063df31f0030033620033e032000c003362007003),(48,12,0xaa336136100a3df31f0000003613610033623620063df31f00e30700000036136100736236200600336236200631f3bf3070122ff000000361361009007362362008003362362),(19,12,0x361361b0700000036136100aaff00000036136100a000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 530] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 530] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_530
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_548

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (88271781220867, [(14,0x23400200c804002c00080a800042840120540041142010050400812810004820010d002003080200c08100282)]),
  (52819913774084, [(11,0x2020a1020825001008a0080142001050404012800804488800d020003080020c08400282)]),
  (20361128220165, [(16,0x203400002c080012a00100a1008028200809404402280008540800142100050405012080404480800d001003080008c08004282)]),
  (13585704618890, [(12,0x803202000c100023020040b00000a840084940040142000850400114080024a00008c0a000282)]),
  (13819787479566, [(15,0xa00d002003201000c100023020040b001002a00400a0808025000808a0008128200048208011200103400020c09000282)]),
  (54304136275472, [(9,0x8c08000a82002094000822800a050200092800104480400d02000308)]),
  (52931614787857, [(13,0x10c101002c00002a8004028220008a0082150000450801012804004821000d000083080010c09000282)]),
  (82146383987603, [(3,0x400c0804015000084a0)]),
  (99078493120917, [(9,0x1000c800203040008a1002028200088a000214102004a02001120080308)]),
  (17764659208345, [(4,0x2028400208a08001408800308)]),
  (22188476126618, [(6,0x8013040020a1000122800205020021120800340)]),
  (67215335625374, [(7,0x2c80000b04100094008014100804480040d00002308)]),
  (98619739578660, [(6,0x1003040800a0800094100205021000d02000308)]),
  (47397472448056, [(3,0x80c080042c02000540)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 32 [(64,12,0x33080142ff001da000d005001da000100530800530001663f1ff1ff2df0050093f0009009da000300500330800300320000301c79f1b300f00f001001da0da00090050010093080033000010012000010037a01b40100100281ff0340df0df),(64,12,0x330830000100100101c2070050093f0009005da000300500330800300300300501c79f1b300f00f0304ff4ffd9fd9f0000004ffd9f001001da0da000500a005009da096000900a007da000700500300500c307005da0009005009b80003005),(64,12,0x1da0da000500a005009da096000900a007da000700500500300500e307005da0009005da00030050033080122ff001da000d0050055ec001005308005300016001da0da0007005da0001005003003300016207001da0007007009da0001009),(64,12,0x1900b518da001300b00b300016001da000d00b001da000100330000100100b018001da0da000d005001da000100500530000100101a0050113f0011005da000300300300300b00300501a79f1b300f00f02c507507d9fd9f000000507d9f001),(64,12,0xb00300501a79f1b300f00f02c000000d9fd9f000000d3fd9f001001da0da096200a017da001700500500300c005da000d005da000300300e2ff001da000d005001da0001005300012001da0da0011005001da0001003003300016518da0da0),(64,12,0x3300012001da0da00170050010010193080033000165185fcda001500b51801500b30800b300016001da000900900100100930830000100100b018001da0da000900500100100930800530000100101a0050093f0009005003009308003003),(64,12,0xb00b30800b016009009009009da000300900330800300b01664f02079f1b300f00f000000d9fd9f000000001da0da000900500a001001da0da000500a009009da096000900a307005da000900500300930800e2ff001da0da000d00100100d),(64,12,0x142ff64f20f20f0220000003ef0000093f00090060053f0009006d9f0050113f00060050093f00090080173f001700500300500c307005009009da00030050033080100113f0011e18005da00030050033080030165183f0015518518da0015),(64,12,0x3300012da0007c90001001da0001011003308300016da0007007007518da000700b00730830001602050f64f64f64f64f50f50fd9f001da0da0005008005da096000900865000900500500500500c307005650009005009da0005005005308),(64,12,0x7b9c00700751800700b00e307da001500b518da001300b3c03080122ff01c000d9f000000da0007007006e9fd9f001da0007006009da000900600700700900300900a3072ff00d00f001001da000100d308300012da0007001001da000100d),(64,12,0xda000300500300e2ff018d4fd9fd9f000c8fe17e17d9f001da0da0005008011da0960019008007da000700500500300500e307da0011005e18da00030050033080122ff01c517d9fd9f000000517517d9f007da0da0007008518da0960019008),(64,12,0x1da000d01b008da000d005006d9f001da0005006fa096000d00630700d00500dda000500530800e2ff018d4fd9fd9f000001da0da0007008da0da000d006d9f001da0da0006d50da096000d008007da000700500300500cda000d00d),(64,13,0x2c1db3ed9f0000000014aff6cfb67c000faf005367c0000006cfb67d2c200a0003e7db3e95f4af8028000d9f0000001b40009002801800eda00028018012960004801801c307000367c00000089fb67c00ada0002801800ada0004801877e30700a0bfc000d9f),(5,12,0xd9fd9f000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 548] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 548] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_548
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_578

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (50153457728898, [(15,0x800d00000b200040c100043020800b000802a00200a101102280100540004142004050404014080404a00008c20010304)]),
  (66535522162051, [(10,0x23400200c800042840020940008228000450800111202003080008c10a002a0)]),
  (52818630317060, [(13,0x2c081002a02020a1000825001008a0080150020050800414080204a008011222003081000c120002a0)]),
  (30656684140807, [(4,0x102c010008a00009280200448)]),
  (42174902766346, [(13,0x100d008003200008c080102c00002a100012500080540020142000850400092800804480100c200802a0)]),
  (92037764424332, [(10,0x33040010a804002500004508020141000450210012800403080040c100042a0)]),
  (8951149971729, [(5,0x10c101002c0000854001012800802a0)]),
  (44742922623762, [(7,0x20c100022a020008a008011200083080080c104002a0)]),
  (75979238301999, [(3,0x400c100801280004448)]),
  (98638509097393, [(4,0x10030420009400011408002448)]),
  (98723088577716, [(3,0x200c100202c00008448)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 29 [(64,11,0x6400158430002d93c018037e003c0480364000d8400900b9400c1a301e03c078030072925200b00a00c01b0001202402e50006690080100200900180394929005805006c8001b086000140180542000cd201002004014030),(64,12,0x4a30000000094a44a400d00900a0030034a44a400500a31f0034a400b00500332000c3072ff0094a400d0050090053203083000120034a44a400b0090033200033000120094a44a400bc900090093200093083000165184a44a400b005518005),(64,11,0x14c7c01ca4016017203e0006c800830700329000801002c8002b08020bfd55e3f42e0065200b002005f0001640015843000020140081c41e00c01bf001e03df000364000d8400300a0150801c34603c0780f060000004a3),(64,11,0x7c00040480160005800ca4948004008017c00040280160005800ca401600400be0002015800010120040c64f00600df800f00af800180300602402805ca0068d180f01e03c1663fc7f28e518000018fdef80100329252001),(64,12,0x90110070053e000532000530800900501664f0201a300f00f00f0000004a34a3000000d3f3df0010014a44a400100a0034a400b0050053e000300e0014a400100100100500c2ff0014a40010010013e00010013000120014a44a400b001001),(64,12,0x1264f4a400b0010010013e000132000530830001602064f0000003ef0000093f0015006b003f000f0063df0030033f000631f0033f00130053e000332000e30700300f00700332000530800e64f5183f00135180053e0005320005308005016),(64,11,0x9480040431fad6c1e5200100200400b2000ac20082ff038002518000012900680100c0065200b002021ef8019480040331f01601402be000ac80063075fe03400801002f8000b20610c00094a401600400be0002c8002b00),(64,12,0x631f0034a400b0053e000332000e4a400100100132000500c2ff01864f4a34a364f64fe17e173df0014a44a400100831f0094a400b65000b3e00093200103074a46500010010013203c03080102ff01c5174a34a30000005175173df0014a4),(64,12,0x500631f0103070004a30000004a40010010060014a400100631f3bf3070122ff0004a30000005ab4a40010010063df0014a400100631f30700100100100132030800c2ff018d4f4a34a30000014a44a40010084a44a40010063df0014a44a4),(34,12,0x4a34a3000000b074a34a300000000aaff4a34a3000faf00a3df0000004a34a396100a31f0004a3000000b4b3df0034a4)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 578] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 578] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_578
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_580

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (6239162252674, [(8,0xb200010c080042a00010a10080282010054000414208004a0)]),
  (53087409132035, [(12,0x23400200c804002c02000a80004284012054000114200204a000111202003084000c080202a0)]),
  (53059492287492, [(10,0x12840020940010228020050800414080204a004011202003080020c081002a0)]),
  (59561333033610, [(10,0x203200008c08000a84000494000114080024a040011200403080008c090002a0)]),
  (63085196387856, [(9,0x4d000023020002b0010028400208a000411202003084000c080102a0)]),
  (88115987204369, [(13,0x10c101002c00002a800042840100a08800228020854000114200404a000111200083080010c080802a0)]),
  (35946829699858, [(6,0x83040100a0808025000403084000c080402a0)]),
  (65480627859990, [(8,0x2003402000c1000228200108a008014084004a00040c200102a0)]),
  (74915239350810, [(8,0x13042000c082002c00400940001228000854020012800802a0)]),
  (74273315820960, [(4,0xa82004094010014200204a0)]),
  (48420974876961, [(3,0x2000c101002500002448)]),
  (28288039530788, [(6,0x1003040004c0880025000205400009421000308)]),
  (88754294060, [(3,0x80a084002500008502)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x530830001664f0030033f000b00300300b00530865000565001800f00f00f00f003003da4da400b007003005300003650005650003010010010010024003003da4da400b00700300b00530830000300320820800301001001001002803063f),(64,12,0xf030000000da3da3000000003da4da400b00900a003003da4da400700a00ffa0da496000b00a007da400d00700500d00c3072ff003da400b01100300300b308300012003da4da400b00300300b00530001264f007da4da400f00751800500f),(64,12,0xa508508da496000b00a007da400d007508b8c00500d010307009da400b00900500b0053080102ff2eb63f207003da400b007003da400300b00530830000300320801c2070030033f000b003da400300b00530800520800320801c00f00f00f),(64,12,0xda400300b30001264f007da4da400f007518da4005005005300016003da400b007003da400300530000365000501864f0030033f000b003da400300500565000500365001a00f00f00f00f02c507507da3da3000000507da3003003da4da4009),(64,12,0x30700900b00900500b00530800e64f64f00300b003003da400300b00530865000501664f02000f00f00f00f000000da3da3000000d3fda3003003da4da400700a007da400d007d40da400500e009da400b00900500500c2ff003da400b017003),(64,13,0x3003db4800b003004400eea46d2001402600c1838bfc0160010018005b480010008c206000126d2002c0060016d200040020051800048c9e64f010193c0000001f780000063f000580180063f00058019b460030018fc000cde30038fc002b14c6d20015bc800e),(64,12,0xb00500b00500c2ff01864f51764f64f64f64f517517da3007da4da4007008518da496000f008518650650650518da400501901030765000f65051800500f0053080102ff01c000da3000000da400b011006003da400bfb0008da3003da4007),(64,13,0x18380485fe0006d18000000eab6d2002df600066d18005b4896200300052c000b0030c1c016011005802c0163080060bfc030d4f6d1b68c0000036d236900160086d236900160066d18005b48da40030005b489600058021aa0da400bc531b480050098039b4800b),(64,13,0x1b46da3000000160eda36d1800000000a57fb68db460007d78029b46000000368db469610050001f3eda34afa57c0140006d1800000114b6d1801db480070033e812c000d003004060e0006d18000000da4005802400c0096d2002400c00f6d2002c00c3bf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 580] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 580] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_580
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_584

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (44263457985540, [(9,0x400c400023080002c080012a00004a1000825000408a008014200204a0)]),
  (99938278082053, [(10,0xb200002c40000b080004c082002c00080940400228200050820012801022a0)]),
  (6990799112970, [(11,0x100d008003202000c400023020040b002402840004940020150008050800092800802a0)]),
  (94096791449869, [(10,0x1003080602c100042c00200a80010a842000940001150000850800092800022a0)]),
  (40209005718030, [(3,0x1000c100102c000808a0)]),
  (63093786326544, [(6,0x13400008c08000ac00400a100802280080540)]),
  (26544409757969, [(3,0x10c108002280008540)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(48,11,0xc0180300e00c0500500a0140380501400c018070060140530700a01c0380500a0158400e00600c018070060140180ec9f93f2780f01e03c0780fc7f8fc1663f),(48,12,0x3007003006b000010070010083df0050010010060070010013e000100a3070070050050073e000530800e64f64f64f01c64f00f00f00f00f00f63f63f000000000000000),(48,11,0xa01c0280660e0340580b016c2005014c9f93f27e4f00600c018070100040080700cf7c028010020180180100e005f00010180072800300200405014c9f93c00000),(48,12,0x96100a0000000000000010070010063df00500100100600e30700000000000000300900300600b0010010063bf307010000000000000005007007005008007007fb00063df),(21,12,0xb0700000000000000aaff000000000faf00a3df000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 584] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 584] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_584
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (38259048698371, [(7,0x200c800803100200c208002900010a100081500004340)]),
  (105905768141828, [(3,0x8c200012840020940)]),
  (98138987989518, [(3,0x40c401002820010340)]),
  (52931615082769, [(3,0x80c100042900008540)]),
  (1349325160750, [(3,0x100c081002900010540)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x63f0010010070090080010019620066409609600063072ff01463f63f63f00f00f00f00f00f00f00f63f63f00000000000064000100100196200a64064000596096000a3072ff63f63f63f00f00f00f00f00f00f00f02863f63f63f),(41,12,0x63f63f00000000000063f000000aa300000000a63f63f00000096100a63f63f00095f95f00a63f00000000064000396200664096096000600c3072ff63f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_832

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (11870786409859, [(3,0x200c4000428400208a0)]),
  (79319894051089, [(3,0x10c4004028220008a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 24 [(52,12,0x63f63f00000000000063f000000a9f00096f00a63f63f00000096100a63f63f00095f95f00a30763f00000000064000196200664000396000630700e2ff00f00f00f00f00f00f00f00f00f00f00f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 832] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 832] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_832
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 10 [(19,12,0xf00f00f00f63f00000f00f00663f00000f00663f00095f0063bf307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_2368

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(17,12,0xf00f00f00f63f00000f00f00663f00000f00663f95f95f006)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 2368] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_2368
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x63f63f00095f95f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x63fc7e0000000f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xa9f00f00f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_304_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0xc9e03c0780f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 304, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 304, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_304_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_322_530

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (50684057632130, [(17,0x2c800103100040c201002c00400a8000129000205200041420040504030128004044808011100204240010c800023080040c10080244)]),
  (58969023484932, [(17,0x400c4000a3080020b000012a00004a4000814800125100801420002482020112000444400810900083200080c204203048800922000244)]),
  (31172076019975, [(11,0x20c800083100040b000802a00080a400021440008508040128200048200090c2000244)]),
  (89900437212169, [(12,0x2003402000c800013081000a40010144004050402011200104240800c810003081000920400244)]),
  (107593947224970, [(14,0x803202000c400102c001005200401440100508002141002048220011100104241000c200043040400a80002248)]),
  (5163462148748, [(18,0x13400204c800803100010a8000229000045100111420080504100128000448200111100084300010c800403080040c100042a00020920008244)]),
  (55064070031629, [(11,0x10b000102901000510800928100048200091100404300010c800022a02000920800244)]),
  (52851876604430, [(16,0x803402000c800102c00004a80040290002052004014100204a0840120820044844010c00103200010c110002a00080920004244)]),
  (14721717675536, [(8,0x1340000252002014400024a000411200024304000c200102a0)]),
  (22746921179922, [(7,0x4d00010111080043020010900803080040a80004248)]),
  (21578990893588, [(3,0x4d000801110010320)]),
  (83185600897177, [(3,0x400d000011280010444)]),
  (96815811961247, [(6,0x10308200050800114102003081000c108002a0)]),
  (29189983649184, [(5,0x10c200402c002005108000a81000248)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 35 [(64,12,0x3e03203c84ce3083c030000500b00500f0227a306124b0070010010013623620013e03c83aa3c030030000100300100100300100b00106202c00b00b00bda436236200d3203c84ce30830030000f00b00b00b00d00f00b24c06200b02e03a0df),(64,12,0x1a86b00b0013623620010013e03203c84ce30830030000500100102000f0030033623620030033e03203c84ce3083c030030000300300300b0260070010033620010013e03203c84ce3083c030000100300700100302400b005005330005005),(64,12,0xda336136100100100136236200a00b00100136236200a3df31f3c74cd3073bf2ff2ff0010013623620010013e03204ce3083c030030001a0050030033620030033e03203c83083c030030001a0010010013620010013e03203c84ce3c0300300),(64,12,0x34ce3083c030000300300700b00300300b00306202800b0090030033623620033e03c84ce3083c030000300300300b00300300b00306202c00b00900901b3623620093c84ce30830000f00900900900900900b00906200902a036000000da3),(64,11,0x600c0180904404c048036c4d88018037c0f2267308780c000180300602c0182401602c05b3001a02df03c899cc21e000b01602c0581e00e01c01b626c400c01be0791339843c060000c018030401840380700600db1362),(64,11,0x6d88018037c0f21843c060005804803006d88018037c0f22673c06000580380900ed89b1009016f81e44ce610f018001a01602db136201a02df03c899cc218000b01602c0e00f00600db136200600df03c899cc21e0300),(64,11,0xc40a005809012065b1362016c81e44ce610c018000f0120240480f01202c048620580d000000000001b0b6101200c01b626c402805803006d89b100a7bef1e66b0777ebfc048036c4d88048037c1339843c060005803803),(64,12,0x4ce30830030025c00900900902200b00b00b33000d00b3203c84ce30830000b00b00d00f00b020013009009362362009db03203c84ce3083003000090090090f002206100b00900901936236200b3c83aa30030001100900900901100900b009),(64,12,0xb3203c84ce30030001600900901936236200900b3203c84ce30830030001a00f0095f036236200900d3203c84ce30830030000f00900900902201100f3f036200f00f3203c84ce30830000f01100f00f01e013009db436236200900b3203c8),(64,11,0x610f018030000600c0180104c1841a000000000003616c20240481b6c4d880500b017531b1362014c7de3ccd60ebfd7f80fab8d89b100f01ec8267308600c000b00901206db1009016c81e4308600c000b009012065b1009),(64,12,0x13623620010013e03203c84ce30830030000b00b01e20fe080010033620010013e03203c84ce3083c030000100300100302287b00b00b00b330d4000b3e03203c84ce3083c030000b00b00f00b022e080010013623620010013e03203c84ce),(64,12,0x13e03c83aa3c0300300003003001020061030e07e07000000361361d3f00b00100136236200a3df31f3c74cd3073bf2ff2ff0010013623620010013e03204ce3083c030030001a1690090030033620030033e03203c84ce3c030030001a00b),(64,10,0xf0300c000900c090800700403d8801007e0f23aaf03000040301c0100c2004c0100762d8801007e0f23aaf0300c000100c0100c2202c0b02f3002c0bf83c8eabc0c000b02c1102c1e01c0100762d8801),(64,10,0xbfeff00401d8b6200401f83aaf0300c001601c0300f6200c03f83c8f0300c00160040901f62d8801007e0f23aaf0300c001a02c01d8b6200401f83c8eab00c000b0041a8500300e148500300fe0f23aa),(64,12,0x4ce3083c030030000300100100302200f00b00b33000b00b3204ce3083c030000b00b00b00f00b0200070010013623620010033204ce3083c0300300003001003001022061030000000000000361361d3f00b00100136236200a3df3c73a93bf),(64,11,0xec8267308780c018001a01e005b136200202d904ce610c018000d0020040e00f00600db136200600d904ce610f018030000600c0582000e00401b6200200d904ce610f018000300e0040181e02a00400b626c400405b20),(64,11,0x6f81903c899cc21e030060000c018221de0a030800000000003616c203c008016c4d880554b63f33583bbf5febfc03803006d8801803640c21e030060005800801002d8800803641339e03006000580080b00ed89b1001),(64,12,0x3c030000b00d01e026000000daf361361001001362362008b00001362362008daf3df31f3c74cd3073bf2ff2ff0070033620030030033e03203c83083c030030001a0010013620010010013e03203c84ce3c030030001a510003362362003003),(64,11,0xa015f0320791339e030002c02c05b3001e02c05be0640f2267308780c000d00f00acc00280500af81903c899cc21e030000a02c0f01101e03c0780f7c0c81e44ce610f000780f03404c05b3001a02c05be0640f2267308),(64,11,0x790c21e0300600068008016c4004008017c0c81e44ce780c018001a02ed89b1001002005f0320791339843006000340081e4b60a800000000cbc028056600180580566001805805660019efb1f78f33583bbf5fe01402805),(64,12,0x3620010010013e03203c84ce30830001100f01a5100033620030030033e03203c84ce3083c030000300300f020026000000db3361361001001362362008b00001362362008db33df31f3c74cd3073bf2ff2ff25b00900336200300300d3e0320),(64,12,0x280000003ef361001003362006b000033620060070010033620083df31f3c74cd3073bf2ff0013620010010013e03204ce3083c03000160070030030030033e03203c83083c030001600700736200f00f0073e03203c84ce3083c030001a011),(64,11,0x6c4d8800801002f81903c899cc218030003408a87d5b000d85b0d0f8c203c01b626c4021efb1f78f33583bbf5febfc01b626c4024018037c0c8267308780c018001a00600db100300600df0320790c21e030060006907a0f),(64,12,0xe170010073623620083df31f3c74cd3073bf2ff2ff02000000036136100136236200600b00136236200800b3623620063df31f3c74cd3072ff2ff0053620050050053e03203c83083003000160013620010010013e03203c84ce30030001600b),(64,12,0x13623620063df31f4cd3073bf2ff2ff01c0000000003614690030033620060050033620063df31f3c73073bf2ff2ff01cd4f0000003610010010013620080010013620060010013620063df31f3c74cd3bf2ff2ff01cd4f000000361361e17),(45,12,0x361361b07b7b00036136100aaff00000036136100ab6b000aa336136100a3df31f3c74cd3073bf2ff2ff00055b361361001001362362008001362362006)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 322, 530] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 322, 530] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_322_530
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_208_322_532

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (72584413322499, [(15,0x8d000803201000b000042900010a20040148000450810014100204a0400120880044810011104084242000c800202a0)]),
  (58987352595460, [(16,0x1003100020c200082c00004a4000814800405100801420010504040128008044800111100204248000c800603080040a80100248)]),
  (89892927608199, [(17,0x8d000083200020c400043080040b000202900018a20001148100050800214101004a0800120900044800111100024300080c20100248)]),
  (1939506990089, [(13,0x800d008003200004c204002900020a200101440400482020112008044400410902003200200c20400248)]),
  (37225203047306, [(6,0x80320010051000812080043080400a80002248)]),
  (63860163064077, [(14,0x13100010b000102900004a2040014400025080009281000482001112000244401010c00043200008a80800248)]),
  (8873600916878, [(9,0x200d008003200020c200102c010004300040c800403080040a80200248)]),
  (63859797074072, [(3,0x100050400110c00402a0)]),
  (14044750021154, [(3,0x1050410010c0020320)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(64,12,0x501e007007003c62c62003d400073c84ce3083c030000300300702000f007007003003c62c62d404ce3083c030000300300300300700300b00301002800d009003003c62c620033c84ce30830000300300300300900300b00301002873f036),(64,12,0xc62c62003d400053c84ce30830000300300301c005005005c62c620055100053c84ce3083c0300005007005005022005005003c62c62003d400053c84ce3083c0300003003003003005024005005005330005d400053c84ce3083c0005005005),(64,12,0x3005c62c6200ad3f3df3c74cd3073bf2ff005003c62c62005d400054ce3083c0300016007003003c62003d400073c83083c0300016005003003c62003d400053c84ce3c0300016005003003c62c62003d400053c84ce3083c030001a005003),(64,12,0xb33000b00bc623c84ce30830000b00f00b00b00b020001001003c62c62001001c623c84ce30830030000300100100102200f00d009003003c62c620033c84ce30030000300300300900300300d00301002803273f000000000000c61c61005),(64,12,0xc62001001c623c84ce30830030001a00100b5f0c62c62001001c623c84ce308300300001009001001022001001003c62001001c623c84ce30830000100300100101e001001003c62c62001001c623c84ce30830030000100300100102200d00d),(64,12,0xc61c6100100300dc62c6200a001001003c62c6200ac613c74cd3072ff2ff001003c62c62001001c624ce308300300016009003003c62003003c623c8308300300016001003003c62001001c623c84ce300300016001003003c62),(64,12,0x53c84ce3c0300003003003003005020005005003c62c62d400050053c84ce3c0300300003003003005022005005005330d400050053c84ce3c030000500500500501e007007003c62c62d400030073c84ce3c030030000300700302000f030),(64,12,0x16007003003c62d400030073c83c0300300016005003003c62c62d400030053c84ce3c030030001a005003c62c62d400030053c84ce30030000300301a005005005c62c625100050053c84ce3c0300300005007005020005005003c62d40003),(64,12,0x3083c030000b01100b00b00b020001001003c62c62d40001c624ce3083c030030000300100100102200f030000000000000c61c61d3f005005003c62c6200a005005005c6297000a3c74cd3bf2ff2ff005003c62c62d400030054ce3c0300300),(64,12,0x30000300100101c00100b007c62c62510001c624ce3083c0300300007001001020001001003c62d40001c624ce3083c030000300100100101e001001003c62c62d40001c624ce3083c030030000300100100102200d00d00b330d4000bc624ce),(64,12,0x2800f000000000000c61c61d3f54bc614cd3073bf2ff2ff007003003c62d40003c623083c0300300016001003003c62d40001c624ce3c0300300016001003003c62c62d40001c624ce3083c030030001a001003c62c62d40001c624ce308300),(64,12,0xc61c61001003c62c62008d3fdafd21c613c74cd3073bf2ff2ff007003c62003d40003007c623c83083c030030001a001003c62001d40001001c623c84ce3c030030001a00155cc62c62001510001001c623c84ce3083c03003000070010220ef),(64,12,0x5005330005d40005005c623c84ce3083c030001a005005330005510005005c623c84ce3083c030000500501e005005005d40005005c623c84ce3083c000500501a005005330005d40005005c623c84ce3083c030000500501e026000000daf),(64,12,0x1003c62001d40001001c623c84ce3c030030001a001c62c62001d40001001c623c84ce30830030000300101e25b02a00000000032f005005330006d3f005005330006d21c613c74cd3073bf2ff005005005d40005005c623c84ce3c0300016),(64,12,0xd40001001c623c84ce30830000300101a001005c62001510001001c623c84ce3083c0300001007001020026000000db3c61c61001005c62c62008d3fd25db3c613c74cd3073bf2ff2ff25b007003c62003d40007007c623c83083c030030001a),(64,12,0x3efc61001005c62006d3f001001003c62008001001c62006c613c74cd3073bf2ff001c62001d40001001c624ce3083c0300016007003003d40003007c623c83083c0300016001003c62001d40001001c623c84ce3083c030001a001c62001),(64,12,0xc623c84ce300300016003c62c62001d40001001c623c84ce30830030001a02250f55b000c61c6150f50f001005c62c62008001005c62970008c613c74cd3073bf2ff2ff005c62c62001510001001c624ce3083c030030001a75320f20f028000),(64,12,0xc61c61d69d3f001003c62c62008001005c62970008c613c74cd3073bf2ff2ff020000000c61c61003c62c62006d3f001c62c62006001005c62970008c613c74cd3072ff2ff003c62003d4000300bc623c8308300300016003c62001d40001001),(64,12,0xc62c62006001005c62970008c614cd3073bf2ff2ff01c000000000c61d69d3f007003c62006007aa0970006c613c73073bf2ff2ff01cd4f000000c61001003005c62008d3f001003c62006001005c62006c613c74cd3bf2ff2ff01cd4f000000),(43,12,0xc61c61b07b7b000c61c6100ad3fb6b000aa3c61c6100a000000a9fc6196f00ac613c74cd3073bf2ff2ff00055bc61c61001005c62c62008d3f001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 208, 322, 532] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 208, 322, 532] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_208_322_532
end

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8_H1_R1_H4_R1_H1_R1.H2 := by
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_592_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_2336.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_704_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_832_2240.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_832_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_832_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_832_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_832_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_832_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_832_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_832_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2240_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2240_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2240_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2240_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2368_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2368_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2368_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2568_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2568_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2576_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2576_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2592_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2592_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_176_2624_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_530.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_532.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_548.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_580.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_584.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_656.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_770.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_832.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_304_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_548.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_580.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_584.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_832.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1060.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1072.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1092.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_530_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_584.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_832.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1060.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1072.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1092.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_532_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_656.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_832.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_1072.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_548_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_584.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_832.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_1344.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_560_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_656.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_584_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_592_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_656_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_784_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_784_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_784_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_784_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_784_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_2568_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_2568_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_2568_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_2576_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_2576_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_194_2576_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_322.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_530.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_548.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_578.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_580.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_584.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_832.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_2368.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_304_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_322_530.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_208_322_532.tail ?_
  exact OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_nil
