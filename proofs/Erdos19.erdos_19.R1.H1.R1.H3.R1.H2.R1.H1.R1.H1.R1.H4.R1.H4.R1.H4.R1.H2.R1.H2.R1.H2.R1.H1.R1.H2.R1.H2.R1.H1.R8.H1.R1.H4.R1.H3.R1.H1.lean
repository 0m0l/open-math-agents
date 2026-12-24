import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8_H1_R1_H4_R1_H3_R1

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

namespace E19InsideTwoLowPart_42_140_322_580_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 580, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 580, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_580_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 580, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 580, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_580_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_642

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (22581952586880, [(6,0x803040002c08000a8400085200401300100450)]),
  (46240579027459, [(5,0x10a1000093000204a08001140800320)]),
  (83709243071492, [(6,0x23040002c0801094410004c00009282000320)]),
  (15138447991429, [(3,0x2c080101280400320)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(64,12,0x50034ce3083c0c4030030000520020001c50055c0050070034ce30848cc4030030000520020001c50055c3f0c905224ce30848c3c030030020020001a5005003f03300034ce30848c3c0c4030020020000301c00f00f00f00f00f0341ff1ff),(64,12,0x30848c3c0c403000161ff1ff5003305003e00033c84ce30848cc4030020020001a02400f00f00f00f00f4ff4ff55b3ef00000050050055c3f033000a4cd30748b3bfc3f2ff2ff50055c3f000552230848c3c05023003000161ff1ff5003f0005),(64,12,0x5223c830848c5023003000161ff1ff0224ff55b3efc8f4ff3df5213c74cd30748b3bf2ff2ff55cc905003e05224ce30848c3c03003000161ff1ff0224ff4ff3ef32f4ff3df5005003f03300083c74cd30748b3bfc3f2ff5000015003e00014ce),(64,12,0x3ef0000004ff3df5003f03300063c74cd3073bfc3f2ff2ff0010015003e00014ce3083c0c403003000163f00055003e05223c83083c05023003000161ff1ff0244ff55b0000004ff3df50055c3300063c74cd30748bc3f2ff2ff55cc905003e0),(58,12,0x4ff4ff55b3ef0000004ff3df4ff4ff55b3ef32f00a3c74cd30748b3bfc3f2ff2ff4ff55b0000004ff3df50055c3300064cd30748b3bfc3f2ff2ff01c4ff55b3efc8f4ff3df5213c730748b3bf5012ff2ff01c1ff1ff4ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 642] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 642] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_642
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_656

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (92505336093700, [(4,0x230400025101001302000320)]),
  (111895471236613, [(9,0x2d000202c00040520810142100050400213001004820301140400320)]),
  (56833260793222, [(10,0x403200200c400023040020b00002148100050804412800104504000c80010304)]),
  (110794390601991, [(3,0x40b0000414400024a0)]),
  (13999775175689, [(5,0x2000c4001014402004a00040c80080304)]),
  (61702238444298, [(7,0x2000c100102c0008052006014200204c00200c80004304)]),
  (57355425496480, [(3,0x85080101280800320)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x300016d500093f0c903e03c830848c3c03003000160050053f00053e03c8c4048c3c030030001628b59c005005c903e03c8c4030848c30030000900501a20fe080053f03303e03c8c4030848c3c030000500500521001e00f00f00f00f00f034),(64,12,0x30000900d29c01800355c3f05325304ce30848c3c030030021000300301c0030053f0330c4030848c3c030000300300500301a00f00f00f00f00f030e07d4f0003ef000c8f3df3c7c3f30748b3bf2ff2ff00500500bc903e0c4030848c3c0300),(64,12,0x55b3ef000c8fc3f30748b3bf2ff2ffd500093f0c9030848c3c0300300012d5055c3f000bc4048c3c0300300012d5055c3f0e3ac90c4030848c3c03003000160033f0001c904ce3083c030030000100300301859c005005c904ce30848c300),(64,12,0x33e0c4030848c3c03000120053f00033e03c8c4048c3c0300012d503f03300033e03c8c4030848c3c030001659c3300053e03c8c4030848c30000529c0160033f03300033e03c84de30848c3c030000300300301c02200f00f00f00f00f000),(64,12,0x30848c3003000120050050053e03c8c4048c30030001229b01e50f55b3ef53152f50f3df3c74dd30748b3bf2ff2ff55c5325300033e04de30848c3c030030001620f20f20f0240000003ef32f0053f03300063df3c7c3f30748b3bf2ff005330),(64,12,0x59b3ef000c8f58b3df3c74dd3073bf2ff2ff00bc900033e04de3083c03003000123f0c9058c3e03c83083c03003000123f000b0033e03c84de3c030030001229b02059b55b000c8f005005c900063df3c7c3f30748b2ff2ff009c900073e03c8),(64,12,0xc8f00500500bc900083dfc3f30748b3bf2ff2ff018d4f0003efc8f58c55c3f0c900083df3c730748b3bf2ff2ff018d4f0003ef0000050053f00050083df3c7c3f48b3bf2ff2ff018d4f0003efe39c8fe173df3c7c3f30748b3bf2ff2ff01c),(22,12,0x3ef000c8f58b55b3ef000c8f00a3df3c7c3f30748b3bf2ff2ff00055b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 656] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 656] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_656
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (110576937051264, [(11,0x200d000803040002c08000a840040520010142004050404013001004900081208004450)]),
  (47935245407618, [(10,0x2003400040c400103040010c08100284002052004014420004820101140400310)]),
  (30932684938244, [(8,0x1003100002c08008284000251000414104004c00801240008310)]),
  (15791283250693, [(4,0x1014800405080021300008310)]),
  (30451424177542, [(9,0x100c800803100008c10008284000852040014204004c00041140400310)]),
  (33345472536971, [(8,0x83400004c40020148040050800094100404904001140100310)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x30001659c3f00090053c8308c4030030000700700501800b0053f00053c830848c30030000b00b0050180030033f00030033c830848c51230030000321021001c0030093f00033c830848cc4030000300900b00301a00f00f00f00f00f03028b),(64,12,0x160013f00015100013c84de30848cc4030000100100101c02000f00f00f00f00f0000000003ef0000003c730748bc3f2ff2ff00900300300330848cc403003000120090093f00093c848cc40300300012d500053f0e3a0053c830848cc40300),(64,12,0x2ff0030010015100014de30848cc4030030001620f20f20f0240000003ef32f58b0010093f00030083c7c3f30748bc3f2ff00900158c001c4030848cc403000120093f058c0013c8c4048cc40300012d503f000158c0013c8c4030848cc40300),(64,12,0x3efc8f58b0010053f00050083c7c3f30748b2ff2ff00b00158c0014de30848c30030001200b3f058c0013c8c4048c3003000120053f000158c0013c8c4030848c30030001601e50f55b3ef00000050f0010033f00030083c74dd30748bc3f2ff),(64,12,0xc8f58bd500053f00050083c7c3f30748bc3f2ff2ff01c59b3ef00000058b0013f00050063c74dd307c3f2ff2ff00100158c0014de308c403003000123f0c9058c0053c8308c403003000123f000158c0013c84dec4030030001229b020000000),(64,12,0x3ef32f00a3c7c3f30748bc3f2ff2ff00055b00000058b009003003006c3f30748bc3f2ff2ff018d4f0003efc8f58bd500033f00030083c730748bc3f2ff2ff018d4f0003ef00058b0090093f00063c7c3f48bc3f2ff2ff018d4f0003ef000),(9,11,0x1f780000162c00000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (40223225259136, [(5,0x200c10000a8400405080021280004450)]),
  (94787932508673, [(3,0x4c400401422000490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x2020fe07d4f3ef32fd3f3dfe08d503f03300083c7c3f30748b3bfc3f2ffd50330d403e0e2a4de30848c3c0c40300016d503f0d403e00013c8c4048c3c0c4030001659c330d403e00013c8c4030848cc4030000101820f02400f00f00f00f00f),(64,12,0x2ff55cc90d403e0e2a3c830848cc4030030001655c001d403e00013c8c4048cc40300300016020e070003efc8fd3f3dfe293c7c3f30748b3bf2ff2ff55cc90d403e0e2a4de30848c3c03003000160033f0d403e0e2a3c8c4048c3c0300300016),(64,12,0x2ff2ffd4f55b000000d3f3dfe29c3f30748b3bfc3f2ff2ff01cd4f0003efc8fd3f3dfe293c730748b3bfc3f2ff2ff01cd4f0003ef000d3f3dfe293c7c3f48b3bfc3f2ff2ff01c28b59b55b000000d3f3df59c55c3300063c7c3f30748bc3f2ff),(20,12,0xe07d4f0003ef000000d3f3dfe07d4fe2d3ef32f00a3c7c3f30748b3bfc3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (89290357579009, [(3,0x4c401001412000490)]),
  (14997525202179, [(4,0x4003200082520000920a000450)]),
  (23936687973893, [(4,0xb0208405200021300040482)]),
  (82712584138118, [(6,0x803100008c1040014201004a00401240010450)]),
  (70498314689418, [(4,0x800304010052004014200204c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x330d403e030848c3c0c40300012d503f0d403e03c848c3c0c40300012d503f0330d403e03c830848c3c0c4030001659c330d403e03c830848cc4030000729c0165103f03305103e03c830848c3c051230000321021001c02200f00f00f00f00f),(64,12,0x3f0d403e03c848c3c03003000120013f0c90d403e03c830848c3c030030001601e50f55b3ef53100050f3df3c730748b3bf5112ff2ff55c5320055103e030848c3c051230030001620f20f0220000003ef32fd3f3df3c730748b3bfc3f2ff003),(64,12,0x3c0c403003000123f0009d403e03c83c0c4030030001229b01e59b55b000000d3f3df3c730748bc3f2ff2ff007007d403e03c848cc4030030001229b01c0000003efc8fd3f3df3c730748b3bf2ff2ff55cc90d403e030848c3c0300300012007),(64,12,0x30748b3bfc3f2ff2ff00055b000000d3f3df30748b3bfc3f2ff2ff018d4f0003ef000d3f3df3c748b3bfc3f2ff2ff018d4f0003efe39c8fd3f3df3c730748b3bfc3f2ff2ff01c59b3ef000000d3f3df3c73073bfc3f2ff2ff009005d403e0308),(9,12,0x3ef000000d3f3df3c7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (11651361684866, [(4,0x2003400400a100101410840490)]),
  (94024923448579, [(10,0x23401000c800202a00010a1000114204005040009281000490400120a000450)]),
  (22136726131716, [(4,0x12a00020a1000094404004c0)]),
  (100751446715782, [(3,0x20a1020014401004a0)]),
  (14455212880141, [(7,0x200c100802a00002a10080144000a50880013000024a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x33f0330008c3f30748b3bfc3f2ff0033f0003003c4048c3c0c403000120033f0330003003c4030848c3c0c40300016003330003003c4030848cc403000030030160033f03300030034ce30848c3c0c4030000300301a02000f00f00f00f00f),(64,12,0x55c3f0330008c3f30748b3bf2ff2ff55c3f0003003c4048c3c030030001255c3f0c90003001c4030848c3c030030001601c50f55b3ef00000050f00355c3f03300084cd30748b3bfc3f2ff2ff20f20f20f0220000003ef32f0033f0330006003),(64,13,0x90fc00120090049338780c401800c0002429b00f166cab6000000000cab9100648002000655c198001899a307245b0fc5fe2ff2ae324001200718412318803001800048ab8009001800c99c48c6200c0060001214d807800055b1f7b23c00655c1f83240010001),(64,13,0xc353cab63ef00034fc00655c1f8001987e48b1dfb0fc5fe2ff00c353cab63ef71cb23da7e0032ae0fc066000861f8c1c9163bf61f8bfc5fe01c2cd8fbc0000002ce0fc2200c9000416707e0330003133460e3bf61f8bfc5fe3f0648001400a3081e03100600300),(44,13,0xab63ef0000000b3655b1f7c3fd91e00a0000000ab63ef197802987e3072458efd87e2ff17fb53cab63ef64795707e0c900033540ab83f0198002060e48b1dfb0fc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (30451424177542, [(6,0x82c00020a1000214810005080401280100482)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(48,12,0x30748bc3f2ff001d403e00013c8c4048cc4030001229b01c50f3ef32f50f50f3df5103f03300063c74dd30748b3bfc3f2ff3300015103e00014de30848c3c0c4030001620f20f022),(48,12,0xd4f3ef58c3f0004d3f3dfd503f00043c7c3f48b3bfc3f2ff018d4f3ef32fe17d3f3dfd503f03300063c7c3f30748b3bfc3f2ff01c59b32f33000259c3300043df59c3300043c7c3f),(43,13,0x3ef197962c7de32f003166c7de32f0030f7c0000001f78cbc0103c761f8c1c9163bf61f8bfc00032f2c60cc00083300010f7e220330002137460e48b1dfb0fc5fe018)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_1154

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(41,12,0x50f55b3ef00000050f50f3df50f55b3ef32f0083c74dd30748b3bfc3f2ff2ff55b00000050f50f3df55c3300044dd30748b3bfc3f2ff2ff01c20f20f20f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 1154] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 1154] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_1154
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (13787702082688, [(4,0x83100002a100101420040504)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(48,12,0xc900043df55c3300044dd30748b3bf2ff2ff0180003ef55c3f0004d3f3df0013f00043c7c3f48b3bf2ff2ff0180003efc8fe17d3f3df0013f03300063c7c3f30748b3bf2ff2ff01c),(32,12,0x3efc8f55b3efc8f00659bb7b3efc8f0083df0000003ef32f0083c7c3f30748b3bf2ff2ff55bc8f55cc9000455c)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (92987670084736, [(3,0x200c100202c00040508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(61,12,0x59b55b00000055b00000000659b55b000c8f0083df59b55b32f0063c7c3f30748bc3f2ff2ff55bc8f55cc9000455cc900043df55c3300043c730748bc3f2ff2ff01855b00055c001004d3f3df55c0023c7c3f48bc3f2ff2ff01829b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(48,13,0xb1710464800107be330001137460e3bf61f8bfc5fe0181f7b23cb163f064800107be3f0198001078e3071dfb0fc5fe2ff00c0fbc00058b69f8f7c7e00021e3937477ec3f17f8bfc03029b),(22,13,0xb363ef0000000b1659b1f7c40d91e0081ef966c7de32f0030f1c9ba3071dfb0fc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(21,12,0xd4f0003ef000c8fe17d3f3dfd4f0003ef32f0083c7c3f30748b3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(22,12,0xd4f0003ef00058b55b3ef000008d3f3dfd4f0003ef0063c7c3f48b3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(26,12,0xd4f0003efc8f58b55b3efc8f008b7b3efc8f0063dfd4f0003ef32f0083c730748b3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,13,0x2ad800000058b2ad80000000082ad800191e0061efc43cab632f00330fc60e48b1dfb0fc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,10,0xfbf2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x59bb7b3ef000c8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x58bab6fbc00000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_584_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 584, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 584, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_584_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_642

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (23131406574720, [(8,0x803080200c10000b02000852004013008004a00011240002320)]),
  (38868576539652, [(5,0x28c2000494404004c00009280008320)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 33 [(64,12,0xc9032030848c3c05023003000161ff1ff5000010010013204ce3083c0c4030030000320020001c50055c0010013204ce30848cc4030030000320020001c50055c0010013204ce30848c3c030030020020001a00f00f00f00f00f00f0341ff1ff),(64,12,0x3e03203c830848c5023003000161ff1ff0224ff55b000c8f4ff3df31f3c74cd30748b3bf2ff2ff55c0015003e03204ce30848c3c03003000161ff1ff02200f00f00f00f00f00f4ff4ff55b00000000031f4cd30748b3bfc3f2ff2ff50055c003),(64,12,0x5012ff2ff01c1ff1ff4ff0000000004ff3df31f3c74cd3073bfc3f2ff2ff0010015003e03204ce3083c0c40300300016003c905003e03203c83083c05023003000161ff1ff0244ff55b0000004ff3df31f3c74cd30748bc3f2ff2ff55cc90500),(43,12,0x4ff4ff55b0000000004ff3df31f3c74cd30748b3bfc3f2ff2ff4ff55b0000004ff3df31f4cd30748b3bfc3f2ff2ff01c4ff55b000c8f4ff3df31f3c730748b3bf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 642] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 642] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_642
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (82019568991618, [(7,0x2c20004302002052001014108004908001208002308)]),
  (36059759608323, [(7,0x800c40080308010052000114200024c04001240200308)]),
  (29833173310468, [(10,0x1003100020c200023040002c08000944020050800414104004c00801240040308)]),
  (12492747220485, [(5,0x40c10000b0208005200021300002308)]),
  (98631879470470, [(3,0x2d002001240200308)]),
  (39155425348617, [(3,0x20c100101481000482)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x70014ce48cc40300300012d50005005c903c848cc40300300012d500050010050013c8c4048cc4030030001659c0030050053c84cec403003000030050050180090030010013c8c4048c30030000100101620f00f00f00f00f00f00f03028b),(64,12,0x1200500100158c3203c8c4030848c30030001601e50f55b5ef00000050f31f3c74cd30748bc3f2ff2ff55c00b0015103204ce30848cc4030030001620f20f20f02400f00f00f00f00f00f000d4f0000000000003c7c3f48bc3f2ff2ffd50003),(64,12,0x2ff00700758c3204ce308c40300300012005c9058c3203c8308c4030030001200300558c3203c84cec4030030001229b020000000000c8f58b31f3c7c3f30748b2ff2ff00300158c3204ce30848c30030001200300358c3203c8c4048c300300),(64,12,0x55b00000058b31f4cd30748bc3f2ff2ff018d4f000000c8f58b31f3c730748bc3f2ff2ff018d4f00000000058b31f3c7c3f48bc3f2ff2ff018d4f000ef7000c8f58b31f3c7c3f30748bc3f2ff2ff01c59b00000000058b31f3c74cd307c3f2ff),(16,12,0x58b31f3c7c3f30748bc3f2ff2ff000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (27092153107715, [(3,0x200c200011421000490)]),
  (38880463199236, [(3,0x8c1008014200204a0)]),
  (82021009569158, [(3,0x200c404001420800490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x48cc4030030001655c003d403e03203c8c4048cc40300300016020e07000000c8fd3f3df31f3c7c3f30748b3bf2ff2ff55cc90d403e03204de30848c3c0300300016005001d403e03203c8c4048c3c030030001602020f00f00f00f00f00f00f),(64,12,0xd3f3df31f4dd30748b3bfc3f2ff2ff01cd4f000000c8fd3f3df31f3c730748b3bfc3f2ff2ff01cd4f000000000d3f3df31f3c7c3f48b3bfc3f2ff2ff01c28b59b55b000000d3f3df31f3c7c3f30748bc3f2ff2ff55cc90d403e03203c8308),(20,12,0xe07d4f000000000000d3f3df31f3c7c3f30748b3bfc3f2ff2ffd4f55b000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (71072618218755, [(3,0x200c201001411000490)]),
  (72952897541124, [(5,0x8c20000b02002052000094404004c0)]),
  (81069984451593, [(3,0x20c1008014808004c0)]),
  (64700061655193, [(3,0x10c408001410400490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0xd3f3df3c7c3f48bc3f2ff2ff55cc90d403e03c848cc4030030001229b01c000000000c8fd3f3df3c7c3f48b3bf2ff2ff55cc90d403e04de48c3c0300300012007001c90d403e03c8c4048c3c030030001601c20f00f00f00f00f00f00f),(64,12,0xd4f000000c8fd3f3df3c748b3bfc3f2ff2ff018d4f000000e39c8fd3f3df3c7c3f48b3bfc3f2ff2ff01c59b000000000d3f3df3c74dd3bfc3f2ff2ff005003d403e04de3c0c40300300012003c90d403e03c83c0c4030030001229b01e59b55b),(28,12,0xd4f000000000000d3f3df3c7c3f48b3bfc3f2ff2ffd4f55b000000d3f3df4dd48b3bfc3f2ff2ff018)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (10001557372290, [(4,0xb080400a800101300040490)]),
  (88527365309699, [(3,0x200c200011421000490)]),
  (21037214503940, [(5,0x20c200012a0000251008014204004c0)]),
  (86056969479685, [(6,0x43040004a80010144004050800213008004a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x1e00055b000c8f59c55c001c9000831f4cd30748b3bf2ff2ff55c003d403204ce48c3c030030001255cef8c90d403204ce30848c3c030030001601c50f55b5ef00000050f31f4cd30748b3bfc3f2ff2ff20f20f20f02200f00f00f00f00f00f),(64,12,0x3073bfc3f2ff2ff005c900053203083c0c403003000120050070053204ce3c0c4030030001229b01e59b55b00000059c55c007c9000831f4cd30748bc3f2ff2ff55cc9000732030848cc4030030001255c0070073204ce48cc4030030001229b),(64,12,0xa31f4cd30748b3bfc3f2ff2ffd4f55b000c8f55c005c9000631f30748b3bfc3f2ff2ff018d4f55b000000d3f31f4cd48b3bfc3f2ff2ff018d4f55bef7e39c8fd3f31f4cd30748b3bfc3f2ff2ff01c59b00000000059c001007c9000831f4cd),(11,13,0x55b000000000059b2ad80021fec8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_1154

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(35,12,0x50f55b00000000050f50f3df31f3c74dd30748b3bfc3f2ff2ff55b00000050f50f3df31f4dd30748b3bfc3f2ff2ff01c20f20f20f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 1154] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 1154] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_1154
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(64,12,0xbcdc8f00659bb7b000c8f0083df31f3c7c3f30748b3bf2ff2ff55bc8f55cc9000455cc900043df31f4dd30748b3bf2ff2ff01800000055cbcc004d3f3df31f3c7c3f48b3bf2ff2ff018000000c8fe17d3f3df31f3c7c3f30748b3bf2ff2ff01c),(5,12,0xc8f55b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (91657584289285, [(3,0x40c102002c02000508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(55,13,0x166cab6000000156c000000003166cab70ff64780207be31f1e3b0fc60e48b61f8bfc5fe55b64795719200042ae32400083df18f8f1c60e48b61f8bfc5fe0182ad8000ab800100234fc7be31f1e39374916c3f17f8bfc03029b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (82609731443716, [(3,0x20c200012a00002510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(63,13,0x166c000000000162cb36000881b23c0103df18f8f1c9ba3071dfb0fc5fe2ff0000000b1710064800107be31f26e8c1c77ec3f17f8bfc030000647962c002c900020f7c63e3c71838efd87e2ff17f80600000002c5b4fc7be31f1e3937477ec3f17f8bfc03029b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xd4f000000000c8fe17d3f3df31f3c7c3f30748b3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(19,12,0xd4f00000000058b55bbcb000008d3f3df31f3c7c3f48b3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(22,12,0xd4f000000c8f58b55bbcdc8f008b7b000c8f0063df31f3c730748b3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(22,12,0x55b00000058b55b00000000855b000c8f0063df31f4dd30748b3bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x59bb7b000000c8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x58bab600000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_592_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 592, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 592, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_592_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (22685542421508, [(3,0x20c2000094410004c0)]),
  (98634026790278, [(4,0x40282080051004013000404a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(48,12,0x3200064cd30748bc3f2ff2ff2ff55cc9054c52200330848c5023003003000161ff1ff0224ff55b000c8f54b52151f4cd30748b3bf2ff2ff2ff1ff1ff02000f00f00f00f00f00f00f),(48,12,0x1ff1ff4ff00000000054b500ab03300065003203200064cd3073bfc3f2ff2ff2ff001c9054c5220033083c05023003003000161ff1ff0224ff55b00000054b50055c33000650055c),(45,12,0x4ff4ff55b00000000054b4ff4ff55baaf32f00a4ff4ff55b31f31f00a4cd30748b3bfc3f2ff2ff2ff4ff55b000c8f54b52150055c32000630748b3bf5012ff2ff2ff01c)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(34,12,0x4ff55b000c8f4ff54b5df52151f3c74cd30748b3bf2ff2ff2ff55bc8f4ff54b5df52151f4cd30748b3bf2ff2ff2ff01c1ff1ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(41,12,0x4ff55b0000004ff54b5df4ff55b32f0064ff55b31f0063c74cd30748bc3f2ff2ff2ff55bc8f4ff54b5df52155c0023c730748b5012ff2ff2ff01c1ff1ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(58,12,0x4ff0000000004ff54b5df4ffaaf32f0064ff31f31f0063c74cd3073bfc3f2ff2ff2ff0000004ff54b5df3300023200024cd3073bfc3f2ff2ff2ff01c000c8f4ff54b5df5213200023c73073bf5012ff2ff2ff01c1ff1ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(20,12,0x4ff55b000c8f4ff54b5df5214ff55b31f0063c730748b3bf5012ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(23,12,0x4ff55b0000004ff54b5df4ff55b32f0064ff55b31f0064cd30748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x4ff9ff56d8fb1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x4ff4ff55baaf32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x4ff9fef7eefb2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_642_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 642, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 642, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_642_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (41273345287296, [(4,0x803040100a4001014208004a0)]),
  (41079486454788, [(3,0x4a4001014400204a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(48,12,0xc8f54c001970006ee7c7f3c74dd30748b2ff2ff2ff55cc90003ee8c803c830848c30030030001655c001001ee8c803c84de48c30030030001602000f00f00f00f00f00f00f00f),(48,12,0x2ff2ff01cd4f000000c8fb6c3f0970006d503e0330006c7f3c730748b3bf2ff2ff2ff01cd4f000000000b6c3f0001006d503e0aa8006c7f3c7c3f48b3bf2ff2ff2ff01c28b59b55b),(39,12,0xe07d4f000000000c8f54bb6b3ef00096f00abddd4f3dfaa732f00ac7f3c7c3f30748b3bf2ff2ff2ffd4f55b000c8f54bee7c7f4dd30748b3bf2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (49624379988996, [(5,0x20c200023040004a4000094404004c0)]),
  (73875687976326, [(4,0x8288080051000213000104a0)]),
  (31042205387785, [(7,0x20c104002900020a20080148004051020013000044a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x2ff2ff2ff005c900050054ce3c0300300300012001c900010033c83c030030030001229b01e59b55b000c8f54c00597000659c3e0aa03300083c74cd48b2ff2ff2ff55cc900050033c848c30030030001229b01c00f00f00f00f00f00f00f00f),(64,12,0x48b3bf2ff2ff2ff018d4f000000c8fb6c001970006d503e03300063c748b3bf2ff2ff2ff018d4f000000e39c8fb6c3f0e3a970008d503e0aa83300083c7c3f48b3bf2ff2ff2ff01c59b000000c8f54c00100197000859caa03300063c74cd3bf),(36,12,0xd4f000000000c8f54bb6b3ef00096f00abdbd4f3dfaa732f00a3c7c3f48b3bf2ff2ff2ffd4f55b000c8f54bd503e0aa83300084cd)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (19387947062276, [(4,0x8308000251008014204004c0)]),
  (83308190410245, [(4,0x4304004050800213008004a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x1c9054cc803083c030030030001200100354cc804ce3c030030030001229b01e59b55b000c8f54bc7f4cd30748b2ff2ff2ff55cc9054cc8030848c30030030001255c00354cc804ce48c30030030001229b01e00f00f00f00f00f00f00f00f),(64,12,0xc8f54bc7f4cd30748b3bf2ff2ff2ffd4f55b000c8f54bc7f30748b3bf2ff2ff2ff018d4f55b00000054bc7f4cd48b3bf2ff2ff2ff018d4f55bef7e39c8f54bc7f4cd30748b3bf2ff2ff2ff01c59b000000c8f54bc7f4cd3073bf2ff2ff2ff),(4,11,0x2ad800)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (62382472707081, [(3,0x20c104002901000508)]),
  (3977849150218, [(3,0x2000c100102c00080508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(62,12,0x59b55b000c8f55b000c8f00654b00096f00659b3dfa9f32f008c7f3c74cd30748b2ff2ff2ff55bc8f55cc900049700023e0330004c7f3c730748b2ff2ff2ff01855b00055c0030040010023e0aa0004c7f3c74cd48b2ff2ff2ff01829b)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (84808754699268, [(3,0x8c100012900200508)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(48,12,0xc8f58b54baa0330004c7f4cd3073bf2ff2ff2ff018000c8f58b3f0970004330002c7f3c73073bf2ff2ff2ff01800000058b3f0001004aa0002c7f3c74cd3bf2ff2ff2ff01829b),(22,12,0x59b000000c8f58b54b3ef00096f00859ba9f32f006c7f3c74cd3073bf2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(25,12,0xd4f000000e39c8fe17b6b3efe3996f008d4f3dfaa732f008c7f3c7c3f30748b3bf2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0xd4f00000000058b55bbcb000008b6b3ef000006d4f3dfaa7006c7f3c7c3f48b3bf2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0xd4f000000c8f58b55bbcdc8f008b6b3ef96f006d4f3df32f006c7f3c730748b3bf2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(23,12,0x55b000c8f58b55b000c8f00854b0003dfaa732f008c7f4cd30748b3bf2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xbdd0003dfaa732f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x54bb6b3ef00096f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x58b55bbcd000c8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_656_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 656, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 656, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_656_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (35775787154560, [(5,0x200c10000b020002a1001014801004c0)]),
  (47425490949124, [(6,0x1003100008c20008284000251000414104004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0xef7e39c8f54bd500030033300083c74cd48bc3f2ff2ff2ff01c59b00000000054b59c0033300063c74cdc3f2ff2ff2ff00100154c0014cec40300300300012003c9054c0033c8c4030030030001229b01e00f00f00f00f00f00f00f00f00f),(54,12,0xd4f00000000000054b000d4f000aaf32f00a3c74cd48bc3f2ff2ff2ffd4f55b00000054bd5055c3300064cd48bc3f2ff2ff2ff018d4f000000c8f54bd500030033300083c748bc3f2ff2ff2ff018d4f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (35775787154560, [(6,0x803080200c10000b02004052001014201004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x48bc3f2ff2ff2ff018d4f000ef7e39c8f54bc7f3c730748bc3f2ff2ff2ff01c59b00000000054bc7f3c7307c3f2ff2ff2ff00100154cc80308c4030030030001200100154cc803c8c4030030030001229b01e00f00f00f00f00f00f00f00f00f),(35,12,0x54bc7f3c730748bc3f2ff2ff2ff00055b00000054bc7f30748bc3f2ff2ff2ff018d4f00000000054bc7f3c7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(48,12,0x58b54b3300023200024cd307c3f2ff2ff2ff018000c8f58b54bab03300043200023c7307c3f2ff2ff2ff01800000058b54bab00023203200043c74cdc3f2ff2ff2ff01829b),(21,12,0x59b00000000058b54b59baaf32f00659b31f31f0063c74cd307c3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(25,12,0xd4f000ef7e39c8f58b54bd4f000aaf32f008c7f00031f31f0083c74cd30748bc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(22,12,0xd4f00000000058b54bd4f000aaf006c7f95f31f31f0083c74cd48bc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(22,12,0xd4f000000c8f58b54bd4f000aaf32f008c7f95f31f0063c730748bc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(21,13,0x2ad800000058b2a5c43cab632f00331fcab631f003133460e48b61f8bfc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xc7f95f31f31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,13,0x887800155e32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_672_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 672, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 672, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_672_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (92571729388801, [(3,0x4c400202840040510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(48,12,0xd503e0aa0330008d5055c3300064cd3bfc3f2ff2ff2ff018d4f000000c8fd503e0330006d50001ab03300083c73bfc3f2ff2ff2ff01829b00f00f00f00f00f00f00f00f00f00f),(28,12,0x59bd4f00000000000059bd4f3dfa9f32f00a59bd4f000aaf32f00a3c74cd3bfc3f2ff2ff2ffd4f55b000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (82019568598402, [(3,0x2c800402880020520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x59b00000000000000059b0003dfa9f32f00ac7f3c73073bfc3f2ff2ff2ff00055b0000000013e0aa0330008c7f3073bfc3f2ff2ff2ff018d4f000000000d503e0aa0006c7f3c73bfc3f2ff2ff2ff01829b00f00f00f00f00f00f00f00f00f00f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x59bc7f55b31f31f00a4cd3073bfc3f2ff2ff2ffd4f55b000c8fd5055cab0330008c8055c3200063073bfc3f2ff2ff2ff018d4f55b000000d5055cab0006c8055c3203200084cd3bfc3f2ff2ff2ff01829b00f00f00f00f00f00f00f00f00f00f),(12,13,0x2cd8000ab60000000000b3710f2adaabc65e00a)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0xd4f00000000058bd4f3dfa9f006d4f000aaf006c7f96731f31f0083c74cd3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0xd4f000000c8f58bd4f3df32f006d4f000aaf32f008c7f96731f0063c73073bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,13,0x2ad800000058b0000f7d53e32f004443cab632f00331fcab631f003133460e3bf61f8bfc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x59bc7f00031f31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,13,0x59b889800155e32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x59b0003dfa9f32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_704_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 704, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 704, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_704_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_772_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(23,12,0xd4f000000000d3fb6b3ef000006d4f3dfaa7006e29c7f3c7c3f48b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 772, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 772, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_772_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_772_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(23,12,0xd4f000000c8fd3fb6b3ef977006d4f3df32f006e29c7f3c730748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 772, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 772, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_772_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_772_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xd4f55b000c8fd3f54bee7e29c7f4dd30748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 772, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 772, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_772_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_772_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xe07d4fe2dab732f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 772, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 772, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_772_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_772_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xbdbd4f3dfaa732f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 772, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 772, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_772_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_772_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x54bb6b3ef000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 772, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 772, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_772_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_772_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 772, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 772, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_772_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_772_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 772, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 772, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_772_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_772_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 772, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 772, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_772_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_772_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 772, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 772, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_772_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_776_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(25,12,0xd4f000000c8fd3fb6b3ef977006d4f3df32f006d4f000ab732f0083c748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 776, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 776, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_776_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_776_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(22,12,0xd4f55b000000d3f54bd4f3dfaa732f008d4f55b32f0064cd48b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 776, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 776, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_776_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_776_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xd4f000ab732f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 776, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 776, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_776_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_776_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xbdbd4f3dfaa732f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 776, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 776, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_776_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_776_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x54bb6b3ef000977)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 776, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 776, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_776_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_776_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 776, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 776, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_776_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_776_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 776, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 776, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_776_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_776_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 776, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 776, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_776_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_776_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 776, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 776, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_776_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_776_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 776, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 776, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_776_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_784_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(19,12,0x55b000000d3f54b0003dfaa732f008c7f30748b3bfc3f2ff2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 784, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 784, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_784_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_784_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xbdb0003dfaa732f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 784, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 784, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_784_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_784_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x54bb6b3ef000977)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 784, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 784, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_784_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_784_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 784, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 784, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_784_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_784_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 784, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 784, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_784_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_784_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 784, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 784, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_784_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_784_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 784, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 784, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_784_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_784_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 784, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 784, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_784_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_784_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 784, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 784, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_784_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_800_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xc7f55b31f31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 800, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 800, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_800_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_800_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,13,0x887956d56e32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 800, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 800, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_800_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_800_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,13,0x59b2ad80021fec8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 800, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 800, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_800_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_800_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 800, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 800, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_800_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_800_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 800, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 800, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_800_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_800_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 800, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 800, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_800_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_800_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 800, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 800, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_800_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_800_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 800, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 800, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_800_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_2568_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 2568, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 2568, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_2568_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_2576_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 2576, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 2576, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_2576_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_2576_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 2576, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 2576, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_2576_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_2576_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 2576, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 2576, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_2576_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_322_2592_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 322, 2592, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 322, 2592, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_322_2592_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (82053291195778, [(7,0x2d00010310010050201013000804900801110080430)]),
  (54570705916932, [(8,0x1003100800b0000414804004c008012400044441001108020430)]),
  (81141878694151, [(6,0x8310001050404013000804900801108002430)]),
  (29812458564110, [(8,0x803402000c800102c0002052040012402004500101108100430)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 29 [(64,12,0x4263203c8c40d04c4030001651800133046a4263203c83aad043a23000160013300034263203c8c40c4030000500101620f001eb43300034263203c8c40d04c4030000121001a0070073300034263203c8c40574c403000050180240ef061169),(64,12,0xc403003000165b43f033046a4263203c8574c403003000165b43f0362330e184263203c8c40574c4030030001a0073f03300034263203c8c4057430030000300501a02400000000032f00700333000642531f3c7c3fd03c3f2ffd50005330e18),(64,12,0x4263203c8d04c403003000165183f036233046a4263203c83aad043a230030001a0013f03300034263203c8c40d0430030000300101a20f0260005b33ef36132f0073f036233000842531f3c7c3f573c3f2ff2ff007362330003426320c40574),(64,12,0xd04c40300012d503f0330e184263203c8c40d04c403000165183f033046a4263203c83aad043a230001620f020000eb33ef36132f46a3f036233000842531f3c7c3fd03c3f2ff2ffeb4362330003426320c40d04c40300300016d503f033046a),(64,12,0x42531f3c7c3fd032ff2ff003330003426320c40d043003000120053f033046a4263203c8c40d043003000160013f033046a4263203c83aad0430030001601e20f0000003ef32f0073f033000642531f3c7c3fd03c3f2ff007330007426320c40),(64,12,0x3ef36132f3f036233000642531f3c7c3fc3f2ff2ff362330003426320c40c403003000123f033046a4263203c8c403003000123f0362330e184263203c8c40c403003000163f036233046a4263203c83aa3a23003000160200000003ef32f469),(64,12,0xc3f2ff2ff00000036132f00700336233000842531fc3fd03c3f2ff2ff018d4f0003ef32f46942531f3c7d03c3f2ff2ff018d4f0003ef36132fe1742531f3c7c3fd03c3f2ff2ff01c5170003ef36132f46942531f3c73a9d033a12ff2ff01c000),(17,12,0x3ef36132f4690003ef36132f00a42531f3c7c3fd03)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_704

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (49066432019842, [(9,0x2d002002c0004050404014088004a0001124020044420010c0004320)]),
  (62836347340163, [(11,0x8d000803200200c4000094801005044001242000450200111000244280010c0200320)]),
  (90305110643588, [(7,0x400c40000944001050200812801004500011110008320)]),
  (81234084733191, [(6,0x83100040b0000092800804500801108002430)]),
  (1332179712778, [(8,0x403402000c400102c0010052000214100804a01001140800444)]),
  (91404839979534, [(4,0x40014400204a00041108010320)]),
  (62440951832080, [(3,0x25202001240020442)]),
  (57185617132954, [(3,0x800b000401480040442)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x3f0330320c403c0c4030000300500521001a0010033f0362330320c403c0c403003000050010010012100200030033f0362330320c403c0c4030030000b00300b00301e001003003330320c403c0c4030000100121000100301c0ef061030169),(64,12,0x2ff2ffd500053f03303203c0c403003000120030033f0362330320c403c0c403003000165180053f03623303203aa3c03a2300300016001005362330320c40c403003000050010010180010033f03303203aa3c030030000100101620f003003),(64,12,0x33300013e03203c8c403c0c403000165185fc3300013e03203c83aa3c03a230001620f0010033300013e03203c8c403c0c4030000121001a0030033300073e03203c8c403c0c403000030180220ef0610000000003ef36132f31fc3f3bfc3f),(64,12,0xc403c0c403003000165b43f033046a3e03203c83c0c403003000162bb5bc3623300073e03203c8c40c4030030000b2bc01a0033f033046a3e03203c8c403c030030000d00301a02600000000032f46a0073300063df31f3c7c3f3bfc3f2ff003),(64,12,0x46a3e03203c83c0c403003000162fb0013623300013e03203c8c40c4030030000500101a0013f03300013e03203c8c403c030030000300101a20f0285bb5b33ef36132f46a3f03623300083df31f3c7c3f3bfc3f2ff2ff5b436233000f3e0320),(64,12,0xc403c0c403000165183f033046a3e03203c83aa3c03a23000160093300073e03203c8c40c4030000900501620f022ebbeb33ef36132f46a3f03623300083df31f3c7c3f3bfc3f2ff2ff0033623300093e0320c403c0c40300300016d503f0330),(64,12,0x320c403c03003000120033f03300013e03203c8c403c03003000165fc3f03300013e03203c83aa3c030030001601e20f0000003ef32f46a3f03300063df31f3c7c3f3bfc3f2ff0033300093e0320c403c0c403000120033f03300093e03203c8),(64,12,0x36132f0073623300063df31f3c7c3fc3f2ff2ff00533046a3e03203c8c403003000120093623300013e03203c8c40c403003000160053623300013e03203c83aa3a230030001601e0000003ef32f4693df31f3c7c3f3bf2ff2ff00333046a3e0),(64,12,0x2ff2ff00000036132f46a0093623300083df31fc3f3bfc3f2ff2ff018d4f0003ef32f4693df31f3c73bfc3f2ff2ff018d4fefb3ef36132fe173df31f3c7c3f3bfc3f2ff2ff01c5175fb3ef36132f4693df31f3c73a93bf3a12ff2ff01c000000),(18,12,0x3ef36132f4690003ef36132f00a3df31f3c7c3f3bfc3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 704] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 704] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_704
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (11684547018114, [(4,0x103100008a800301280200444)]),
  (19386602263556, [(8,0x1003100420a8000094404004c000812800044442001108020430)]),
  (10773193269511, [(10,0x83400020c802002a0001050480014080104c000092800804500011110002430)]),
  (44268465101452, [(5,0x4c8040014104004c00081108008430)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x5426320c40d043c0c403000160055fc3300054263203aad043c03a2300016005330003426320c403c0c4030000700501620f005005330003426320c40d043c0c4030000521001a5bc007330003426320c40d043c0c403000070180240ef061),(64,12,0xd033bfc3f2ff2ffd503f0330003426320d043c0c403003000162bb5bc362330003426320c40574c403003000032bc01a5bc3f03304624263203aad043c03003002bc01802400000000032f00500333000642531fc3fd033bfc3f2ff005efc330),(64,12,0x842531fc3fd033bfc3f2ff2ffd503f0330003426320d043c0c403003000162fb005362330001426320c40d04c4030030000300501aebc3f03304624263203aad043c03003002fc01820f0265bb0003ef36132f4623f036233000842531fc3f),(64,12,0x1c20f0000003ef32f0053f033000642531fc3fd033bfc3f2ff0053f0330005426320c40d043c0c403000160053f03300054263203aad043c03a2300016005330005426320c40d04c4030000500501620f020ebb0003ef36132f0053f0362330),(64,12,0x300300012efc362330005426320c40d04c403003000165fc3623300054263203aad043a230030001601e0000003ef32f46142531f3a9d033bf2ff2ffefc3f03304624263203aad043c03003000165fc3f03304624263203aad043c0300300016),(64,12,0x31fc3f3bfc3f2ff2ff3f03300034263203c0c403003000123f0362330d40426320c403c0c403003000163f03623300054263203aa3c03a230030001601e00000036132f00500136233000842531fc3fd03c3f2ff2ff003330003426320d043a2),(64,12,0x36132f00a42531fc3fd033bfc3f2ff2ffd4f0003ef32f46142531fd033bfc3f2ff2ff018d4fefb3ef36132fd3f42531fc3fd033bfc3f2ff2ff01c5175fb3ef36132f46142531f3a9d033bf3a12ff2ff01c0003ef36132f0053f0362330008425),(9,11,0x1f7b6165f184003ef)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_1072

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(64,12,0x46a3300044623300044253df31f3c7c3fd033bfc3f2ff51833046a4624263e03203c83aad043c03a230001a20f02000000032f46a3300044623300044253df31f3c7c3fd033bfc3f2ffd50330e18d404263e03203c8c40d043c0c4030001a01e),(64,12,0xd033bfc3f2ff01c51700032f4694614253df31f3c73a9d033bf3a12ff01c00032f3300024623300044253df31f3c7c3f3bfc3f2ff330e18d404263e03203c8c403c0c4030001633046a4624263e03203c83aa3c03a230001601c20f00000032f),(31,12,0x32f46900032f00646100032f0064253df31f3c7c3fd033bfc3f2ffd4f00032fe17d3f4253df31f3c7c3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 1072] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 1072] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_1072
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_1090

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(64,12,0x3e03203c85743a23003000162be3302be2be2be2be3202bec40574c4030030001a0200003ef32f4694614253df31f3c7c3fd033bf2ff2ff33046a4624263e03203aa5743c03003000163f033046a4624263e03203c8c40d043c030030001a020),(64,12,0x3df31fc3f5733bfc3f2ff2ff01cd4f3ef32f4694614253df31f3c7d033bfc3f2ff2ff01cd4f3ef36132fe17d3f4253df31f3c7c3fd033bfc3f2ff2ff02000036132f3623300044623623300064253df31f3c7c3f573c3f2ff2ff33046a462426),(36,12,0x3ef36132f4693ef36132f0084613ef36132f0084253df31f3c7c3fd033bfc3f2ff2ff00036132f46a362330006362330004425)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 1090] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 1090] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_1090
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_1092

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(64,12,0x3203c8d043a23003000162fe3302fe2fe2fe2fe3203c83aad043a230030001a0200003ef32f4694614253df31f3c7c3fd033bf2ff2ff33046a4624263e03203aad043c03003000163f033046a4624263e03203c83aad043c030030001a02020f),(64,12,0x31fc3fd033bfc3f2ff2ff01cd4f3ef32f4694614253df31f3c7d033bfc3f2ff2ff01c5173ef36132f4694614253df31f3c73a9d033bf3a12ff2ff02000036132f3623300044623623300064253df31f3c7c3fd03c3f2ff2ff33046a4624263e0),(37,12,0x3ef36132f4693ef36132f0084613ef36132f0084253df31f3c7c3fd033bfc3f2ff2ff00036132f46a3623300063623300044253df)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 1092] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 1092] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_1092
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0x31f3c7c3fd033bfc3f2ff01c5173ef32f4694614253df31f3c73a9d033bf3a12ff01c00032f3300024623300044253df31f3c7c3fd03c3f2ff330e18d404263e03203c8c40d04c4030001633046a4624263e03203c83aad043a230001601c20f),(44,12,0x3ef32f4693ef32f0064613ef32f0064253df31f3c7c3fd033bfc3f2ff00032f46a3300043300024253df31fc3fd033bfc3f2ff018d4f3ef32fe17d3f4253df)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(58,12,0x3ef32f4694614253df31f3c7c3fd033bf2ff2ff00032f4694614253df31f3a9d033bf2ff2ff0180003ef32f4694614253df31f3c7c3fd033bf2ff2ff01c0003ef32f4694614253df31f3c73a9d033bf2ff2ff01c)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(48,12,0xc3fd03c3f2ff2ff00032f4694614253df31f3c7d033a12ff2ff01800036132fe17d3f4253df31f3c7c3fd03c3f2ff2ff01c00036132f4694614253df31f3c73a9d033a12ff2ff01c),(17,11,0xd85978006c2cbc03461000d859780884af7d8fbc7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(48,12,0x3bfc3f2ff2ff0183ef32f4694614253df31f3c73bfc3f2ff2ff0183ef36132fe17d3f4253df31f3c7c3f3bfc3f2ff2ff01c3ef36132f4694614253df31f3c73a93bf3a12ff2ff01c),(34,12,0x3ef36132f3ef36132f0064613ef36132f0084253df31f3c7c3f3bfc3f2ff2ff36132f3623300043623300044253df31fc3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0x5170003ef36132f4694614253df31f3c73a9d033bf3a12ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0xd4f0003ef36132fe17d3f4253df31f3c7c3fd033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(15,12,0xd4f0003ef32f4694614253df31f3c7d033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(22,12,0x36132f46900036132f00800036132f0064253df31fc3fd033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x461000fbdb0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x469000fbdb0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_530_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 530, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 530, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_530_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_642

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 31 [(48,12,0x63f4ff4ff3ef32f4ffd9fde15005003200063c7c3fd033bfc3f2ff2df1ff1ff2df0240df0df4ff0df0df0df4ff0df0df0df3c7c3fd033bfc3f2ff1ff1ff0df0df0df02600f00f1ff),(33,12,0x4ff4ffd9fd9f0000004ffd9f4ff4ffd9f3ef32f00a4ff4ff31f31f31f00a3c763fd033bf63f2ff2ff2df63f1ff1ff2df2df)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 642] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 642] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_642
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_656

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (89199494158851, [(6,0x23401000c8004014801005040081282000450)]),
  (29730169590788, [(6,0x82c0020051000414104004c000810c0008302)]),
  (27063319136782, [(7,0x200d002003040040b0000814800084c040010c0800302)]),
  (54029224992272, [(3,0x805020009282000450)]),
  (66787313025939, [(3,0x805020101300800430)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 29 [(64,12,0xda05283c8d043c0300300016207005da0005c905ecc803c850a3c030030000500300301c2e72075085083f0330da0c803c850ad043c03002e82082e820801e0df0df005508da0330da03203c850ad043c03000030032080e00e002000f00f034),(64,12,0x3c0300016518da0330518da03203c851ad043c0300016005330003da03203c8c403c0300003009016510650330510da03203c8650d043c03002100180df0df02400f00f507507d9fd9f000c8fd9fc7f3c7509d033bf2ff2ff2e7508da0da0c90),(64,12,0x3f0330518da0c803c851ad043c0300016001330ea8da0c803c8c40d043000010070165103f0330510da0c803c8c40d043c030075021001a0220df0df000000d9f32fb08da0330006d9f31f3c7c3fd033bf2ffd50da0330003da03203c8c40d04),(64,12,0xc803c851ad0430030001601e50fd9fd9f53152f50fd9fc7f3c7c3fd033bf2ff2ff74f20f20f0220000003ef32fb083f0330006d9fc7f3c7c3fd033bf2ff001330ea8da0c80c40d043c03000120013f0330e18da0c803c8c40d043c0300016518),(64,12,0xda0e3ac90003da0c803c8c403c0300300016da053ac90518da0c803c851a3c0300300016020000d9f000c8fea7d9fc7f3c7c3fd032ff2ffda0c90ea8da0c803c8d04300300012da0e3ac90e18da0c803c8c40d04300300016da053ac90518da0),(64,12,0xd9fd9fe39c8fe17d9fc7f3c7c3fd033bf2ff2ff01c517d9fd9f539c8f517d9fc7f3c7519d033bf2ff2ff01c000d9f000c8fda0005c90006d9fc7f3c7c3f3bf2ff2ff005c90005da0c80c403c0300300012da0c90003da0c803c83c0300300012),(51,12,0xd9fd9f000c8fb07d9fd9f000c8f00ad9fc7f3c7c3fd033bf2ff2ff000d9f000c8fea7d9fc7fc3fd033bf2ff2ff018d4fd9fd9fc8fb08da0da0c90008d9fc7f3c7d033bf2ff2ff018d4f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 656] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 656] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_656
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_704

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (44120773377410, [(9,0x40c10000b020400a10080282004050404014088004a02001240400310)]),
  (76009666347523, [(11,0x200d004003200200c08004284000252004014100204a040012410004828001140004310)]),
  (91543336293380, [(4,0x82840004a0800414401004a0)]),
  (6269244625674, [(6,0x2282010052000114080804a00081208400450)]),
  (27097678776846, [(7,0x1000c10100282000852000414082404500100c41000302)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x5078a78a70008a75085088a83f033000a50850832032000900a3c7c3f3bfc3f2ff2ff2e78a72072e7508da0da0c9052ac803c850a3c03003002e820801a2075085083f0330de20093c8c403c0c403000092082e820801e0df0df0df00f00f034),(64,12,0x300300016003da00010010013c8c40300300001001016003da0da00010013c83c03003000030010010180035f45f0532003c803c83c051230030000300301a0030033f00030093c83c0c4030000300300900300301c0df0df0df00f00f030507),(64,12,0x160033f00035100030073c8c403c0c4030000300301a0220df0df0df00f00f000000d9fd9f000000c7f3c73bfc3f2ff2ff003da00090030093c0c40300300012003da0da0e3a0010013c83c0c403003000165185fcda00010010013c83c0c40),(64,12,0x220000003ef32fb083f0330006de1c80c803200063c7c3f3bfc3f2ff003003ea8003007c403c0c403000120033f0003e18003c803c8c403c0c403000165183f0330518de20073c8c403c0c40300016003003ea80030073c8c40c40300003007),(64,12,0x300300012da0da0001e180010013c8c403c03003000165fcda00015180010013c851a3c030030001601e50f5f35ef00000050f0035f43f00030085103203203200083c7c3f3bfc3f2ff2ff5f46500035100030076503c065030030001620f20f),(64,12,0xc3f2ff2ffda0c90ea80050053c8c40300300012da0e3a001e180010013c8c40c403003000165fc0010015180010013c8c40c4030030001601e000d9fd9fc8fda0da0c90006003da03f0001008c7f3c7c3f3bf2ff2ffda0003ea8003c80c403c0),(64,12,0x63c73bfc3f2ff2ff018d4fd9fd9fe39c8fe17003da03f0001008c7f3c7c3f3bfc3f2ff2ff01c5175fbd9f0000005175185fc3f00010085183203200010083c7c3f3bfc3f2ff2ff01c000d9f000000ea7003da0001006c803200010063c7c3f),(64,12,0xd9fd9f000000b07d9fd9fea9c8f00a000d4fd9f3ef32f00ac7fc7f31f31f31f00a3c7c3f3bfc3f2ff2ff000d9f000000ea7003da0003006c80320009006c3f3bfc3f2ff2ff018d4fd9fd9fc8fb08da0da0c90008d50da03f0330008c80320320),(2,0,0x0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 704] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 704] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_704
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_770

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0xc3f2ff2ff2e7da0c905085ec52a5283c83c0c403003000162070222e7507d9fd9fc8f507d9f529c7f3c7509d033bf2ff2ff2e72070202075075073ef32f507d9fde15085083200063c7c3fd033bfc3f2ff2e72072e72070240df0df7a700f00f),(61,12,0x507507d9fd9f000000507d9f507507d9f3ef32f00a50750731f31f31f00a3c7c3fd033bfc3f2ff2ff2e7507d9fd9fc8f507d9f5295273c7d033bfc3f2ff2ff01c207507d9f0000005075eb5083f03300065083203200063c7c3f3bf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 770] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 770] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_770
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (29917271089665, [(4,0x234004005040801300808430)]),
  (58413168581123, [(8,0x23401000c80080302010052004014110004c00081282000450)]),
  (74030498489861, [(3,0x1005022001280008450)]),
  (28915131595015, [(3,0x20005020041300002430)]),
  (27288804624910, [(3,0x800c1000214820004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0xd043c051230065021001a0220df0df000000d9f32fd3fd9f31f3c7d033bfc3f2ffd50da0330d40da03203c8d043c0c40300016518da0330518da03203c8d043c0c403000160010e0d400e00e03c83c0c403000010070160df0df0df02400f00f),(64,12,0x3ef32fd3fd9fc7f3c7d033bfc3f2ff003003d40da0c80d043c0c403000120033f0003d40da0c803c8d043c0c403000165183f0330518da0c803c8d043c0c40300016003003d40da0c803c8d04c403000030050165103f0330510da0c803c8),(64,12,0xd9fd9fc8fd3fd9fc7f3c7d033bf2ff2ffda0c90d40da0c80d043c0300300012da0da0c90d40da0c803c8d043c0300300016da0da0538518da0c803c8d043c030030001601e50fd9fd9f53100050fd9fc7f3c7d033bf5112ff2ff64f20f020000),(64,12,0x12da0e3a003d40da0c803c83c0c40300300016bb853a538518da0c803c83c0c4030030001601e000d9f000000d3fd9fc7f3c7d03c3f2ff2ffda0e3a003d40da0c803c8d04c40300300016da053a538518da0c803c8d04c4030030001601c000),(64,12,0xd9f000000d3fd9fc7fd033bfc3f2ff2ff018d4fd9fd9fe39c8fd3fd9fc7f3c7d033bfc3f2ff2ff01c517d9fd9f539537517d9fc7f3c7d033bfc3f2ff2ff01c000d9f000000d3fd9fc7f3c73bfc3f2ff2ff009003d40da0c803c0c40300300),(15,12,0xd9fd9f000000d3fd9fc7f3c7d033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_1072

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(55,12,0xdf0df0dfb070df0df006aff0df0df0060df0df0df3c7c3fd033bfc3f2ff0df0df0dfe17d3f0df0df0df3c7c3fd033bfc3f2ff01c0df0df0df5175170df0df0df3c7c3fd033bfc3f2ff01c0df0df0df0df)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 1072] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 1072] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_1072
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (44120735300994, [(3,0x200a0804014080804a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0xc7f3c7c3fd033bfc3f2ff01c5173ef32f517517d9fde15183200043c7c3fd033bfc3f2ff01c00032fea7e9fd9fde1c800023c7c3fd03c3f2ff330e18d40da0de2c803c8c40d04c40300016330518518da0de20013c8c40d04c4030001601c64f),(45,12,0x3ef32fb073ef32f006aff3ef32f006d9fde1c7fc7f31f0063c7c3fd033bfc3f2ff00032fea7e9fd9fde1c80002c3fd033bfc3f2ff018d4f3ef32fe17d3fd9fde1)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_1154

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(28,12,0x50f64f64f64f64f50f50fd9f50fd9f3ef32f00850f31f31f31f0083c764fd033bf64f2ff2ff64f20f20f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 1154] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 1154] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_1154
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(48,12,0xe9fd9fda0330004c7fc3fd033bf2ff2ff018d9fd9fc8fe17d3fd9fda03f0330006c7f3c7c3fd033bf2ff2ff01cd9fd9fc8f517517d9fda03f0330006c7f3c7519d033bf2ff2ff01c),(29,12,0xd9fd9fc8fd9fd9fc8f006affd9fd9fc8f008d9f000d9f3ef32f008c7f3c7c3fd033bf2ff2ffd9fc8fea7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(64,12,0x32f006c7f31f31f0063c7c3fd03c3f2ff2ffd9fc8fea7e9fd9fda03300043200023c7d03c3f2ff2ff018d9fe39c8fe17d3fd9fda0330004c7f3c7c3fd03c3f2ff2ff01cd9f000000517517d9f5fe3300043203200043c7c3fd03c3f2ff2ff01c),(9,12,0xd9f000000ea7e9fd9f000d9f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(48,12,0xd9f3f03300043200023c73bfc3f2ff2ff018d9fe39c8fe17d3fd9f3f0330004c7f3c7c3f3bfc3f2ff2ff01cbb7000000517517d9f3f03300043203200043c7c3f3bfc3f2ff2ff01c),(45,12,0xd9f000000d9f000c8f006e9fd9f0003ef32f006c7f31f31f0063c7c3f3bfc3f2ff2ff000000ea7e9fd9f330002320002c3f3bfc3f2ff2ff018d9fc8fda0c90004e9f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(25,12,0x517d9fd9f000000517517d9f517d9f3ef32f00851731f31f31f0083c7c3fd033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(21,12,0xd4fd9fd9fe39c8fe17d3fd9fd4fd9f3ef32f008c7f3c7c3fd033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(29,12,0xd4fd9fd9fc8fb07d9fd9fc8f008d9fd9fc8f006d9fd4fd9f3ef32f008c7f31f31f0063c7d033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(21,12,0xd9f000000ea7e9fd9fd4fd9f32f006c7f31f31f006c3fd033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xc7fc7f31f31f31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xd4fd9f3ef32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaffd9fd9fd3fc8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07d9fd9f000c8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_548_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 548, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 548, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_548_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_578

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (49067909201282, [(6,0x103040200b00040140a0004c02001280002304)]),
  (37115290356740, [(9,0x8c100012c00004a80008148000251010013000204a00801240400304)]),
  (89755572283918, [(7,0x800d000102c0010050400414080204a00801140100304)]),
  (66845539491344, [(4,0x103200002a800009480200450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 29 [(64,12,0xd504a43f03300033203c8d043c0c403000162172ab0054a40013300033203c8c40564c4030000300101ae084a43f03300033203c8c40d043c030000321801a20f005d503f0330d403203c8c40d043c0c402ac00500521001e1a300f00f00f034),(64,12,0x7320c40d043c0c40012d503f0330005d403203c8c40d043c0c400165183f03300055183203c8c405643c0c400160053300055a43203c8c40564c4000500501664f0221a300f00f00fe07d4f4a33ef00032fd3f31f3c7c3fd033bfc3f2ff2ab),(64,12,0x831f3c7c3fd033bf2ff4a4330003003320c40d043c03000124a43f0330e18d403203c8650d043c03000164a43f03305185183203c851a5643c030001601e64f0000003ef32f5ac3f03300065a43f033000631f3c7c3fd033bfc3f0073305ac),(64,12,0x160200004a300032f4a40013300065a331f3c7c3f563c3f2ff4a43300030033203c8564c403000124a4e3a3300055a43203c8c40564c403000164a40013300015183203c8c40564c4030001601e0004a33ef32f4a43f03300065a44a43f0330),(64,12,0x51731f3c7c3f5633bfc3f2ff01c0003ef00032f5ab5a331f3c7c3f3bfc3f2ff003330003003320c403c0c403000123f03300030033203c83c0c403000123f0e3a3305ac5a43203c8c403c0c403000163f00013300015183203c8c403c0c40300),(64,12,0x31f3c7c3fd033bfc3f2ff0004a300032f5ab4a400333000631fc3fd033bfc3f2ff018d4f4a33ef32f5ac4a43f03300084a43f033000631f3c7d033bfc3f2ff018d4f4a33efe3932fe17d3f31f3c7c3fd033bfc3f2ff01c5174a33ef00032f517),(18,12,0x4a33ef00032f5ab4a33ef00032f00a5a34a33efd3f32f00a)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 578] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 578] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_578
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_580

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (63366071749636, [(5,0x8c100012c0001050210013000204a0)]),
  (62884162321672, [(4,0xac010005100041280010302)]),
  (53471730575886, [(11,0x800d002003200800c100102c01000a80002148001050280013000204a00801140040302)]),
  (50945963299231, [(3,0x205040041280200450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0xda4da43305083203c8d043c0c403000162072eb005da40053300053203c8c40d04c4030000320801a508da4da43305083203c850ad043c03002ec20801a2070050053f03300053203c8c40d043c0c4000520800520801e1b300f00f00f03463f),(64,12,0x320c40d043c0c40012d503f0330e18d403203c8c40d043c0c400160053f03300050053203c8c40d043c0c400160053300050053203c8c40d04c4000700501664f0221b300f00f00f507507da3da300032f50731f3c7c3fd033bfc3f2ff2eb508),(64,13,0xb0078000da36d18cbdb48da4198001a20631f1e3b0fda063bf17fb690660eac8820c81880d041e00c0002464f328194066051828c0c8079051a6820f0060001600f193c0000001f78cbc00a3f0198001800a3f0198001863e3c761fb40c77ec3f0028cc000a005),(64,12,0xc40300016ab80013300010053203c8c403c0c40300016020000da300032fda4001330006ea331f3c7c3fd03c3f2ffda4330003ea43203c8d04c40300012da4e3a330e18d403203c8c40d04c40300016da40013300010053203c8c40d04c40300),(64,12,0x31f3c7c3fd033bfc3f2ff01c517da3ab700032f51751731f3c7c3fd033bfc3f2ff01c000da300032feabea331f3c7c3f3bfc3f2ff005330005005320c403c0c40300012da4330eacea43203c83c0c40300012da4e3a330e18d403203c8c403c0),(64,12,0x32fb07da3da300032f00aaffda3da3d3f32f00a31f3c7c3fd033bfc3f2ff000da300032feabda400533000631fc3fd033bfc3f2ff018d4fda3da332fb08da4da4330008da4da433000631f3c7d033bfc3f2ff018d4fda3da3e3932fe17d3f),(4,12,0xda3da3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 580] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 580] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_580
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_704

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (2888420834690, [(7,0x40c400802c008004a020012400404420040c12000302)]),
  (89754409536516, [(9,0x400c400083080008c100012c0000251000414080204a00801240004444)]),
  (4070221351690, [(11,0x100d008003102000c100102c00400510002141000450202012804004502001110004304)]),
  (75679908869133, [(10,0x1013100002c100012c0004052040014420024a080012400024440010c10002302)]),
  (88656102664718, [(9,0x2000c800102c0000852040014400204a008011400404424000c10040302)]),
  (14068880727568, [(5,0x252008014400204420040c10800302)]),
  (22694615913624, [(5,0x200c2080014400804902000c11000302)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x100d3303203c850a3c03000072080162075080093f03303203c8c403c0c4000920800920801a508508db4df63303203c8c403c0c403000070070070072080205085083f04f63303203c8c403c0c4030000b00b20800100102000f00f00f030),(64,12,0x3f04f63303203c8c403c0c4030000900b00100101e00f00f00f03050750700000000032f31f3c7c3f3bfc3f2ff009007007330320c403c0c4030001200900700d3303203c83c0c403000122075080010073303203c8c40c40300007208016508),(64,12,0x3c0c403000122170050010053303203c8c40c40300005218016e0800100d3303203c8c403c030000721801620f0050093f03303203c8c403c0c4000921800521001a005d50db40053303203c8c403c0c403000070052180050072100225bc009),(64,12,0x93203c83c0c403000122bb5bc4f63300013203c8c40c403000092bc0165bc3f03300013203c8c403c03006502bc01602200f00f00fe07d4f00000000032f31f3c7c3f3bfc3f2ff009007007330320c403c0c40300012d5000500d3303203c8),(64,12,0x3300033203c83c0c403000122fb0050033300033203c8c40c40300003003016ebc0033300033203c8c403c03000070030162f30245bb5b33ef4f532f0093f04f633000831f3c7c3f3bfc3f2ff0094f6330009320c403c0c403000120093f0330),(64,12,0xc403c0c4000ed503f03300053203c8c403c0c400125183f03300053203c8c403c0c400120053300053203c8c40c4000500501264f01eebbeb3db3df532fb0800300333000831f3c7c3f3bfc3f2ffeb4df6330007320c403c0c40300012d50003),(64,12,0xe0050053300053203c8c40c403000120030033300033203c8c40c4030001201a00000000032f00100333000631f3c7c3f3bf2ff0073300073206503c030000e64f64f01a64f0000003ef32f0093f033000631f3c7c3f3bfc3f009330009320),(64,12,0xc3f2ff014d4f00000032f00900300333000831f3c73bfc3f2ff014d4fefb000e3932fe1731f3c7c3f3bfc3f2ff0185175fb3f700032f51731f3c7c3f3bfc3f2ff01800000000032f00100333000631f3c7c3fc3f2ff0033300033203c8c40300),(30,12,0x32fb0700000000032f00a31f3c7c3f3bfc3f2ff00000000032f00900700733000831fc3f3bf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 704] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 704] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_704
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_770

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (19386604753924, [(4,0x10031000025100081280800442)]),
  (47855382891402, [(3,0x2005100009280800444)]),
  (48178946746894, [(3,0x800c1000814820004c0)]),
  (88663874817552, [(3,0x400a400009282000450)]),
  (77129862710163, [(3,0x800a4002014400404a0)]),
  (109701250191775, [(3,0x1000c1000829000104a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x31f3c7c3f5733bfc3f2ff5084f63305084b4320c405743c0c403000165083f03305084b43203c85743c0c403000162075084f63305084b43203c8c40574c4030000120801a5083f03305084b43203c850a5743c030065020801a02600f00f00f),(64,12,0xc3fd033bfc3f2ff508df63305085ec320c40d043c0c403000165083f8330508db43203c8d043c0c40300016508df6330508db43203c8c40d04c40300003018508650330508db43203c850ad043c03006500182070265075073ef4f532f5074b3),(64,12,0x5075083f033000631f3c7509d033bf2ff64f20701c2075075073ef32f5075085083f033000831f3c7c3fd033bfc3f5083305085ec320c40d043c0c400122075083305080073203c8c40d04c40208014207020507507db3df532f507db331f3c7),(64,12,0x3f700032f5075eb31f3c7c3f3bfc3f2ff0053305085ec320c403c0c403000123f83305085ec3203c83c0c4030001220701e50700000032f50750800b33000631f3c7c3fd03c3f2ff0013305080093203c8d04c4030001220701c50700000032f),(51,12,0x50750700000000032f5075075073ef00032f00a31f3c7c3fd033bfc3f2ff50700000032f5075eb31fc3fd033bfc3f2ff0185070003f732f5075083f033000631f3c7d033bfc3f2ff018207507)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 770] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 770] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_770
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (54569980300292, [(3,0x8c1000129000204a0)]),
  (58976675319945, [(3,0x20c1000114808004c0)]),
  (29953673495443, [(5,0x800a4010014400404a00801110200442)]),
  (109696955224479, [(3,0x1000c4000814400104a0)]),
  (30640450618163, [(3,0x200a400801280040450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x32fd3f4b331f3c7c3fd033bfc3f2ffd504f6330d404b4320c405743c0c40300016d503f0330d400053203c8d043c0c40300016e084f6330d400053203c8c40574c403000050186503f0330d404b43203c8650d043c030065001802400f00f00f),(64,12,0x21801420f020e07d4fdb3df532fd3fdb331f3c7c3fd033bfc3f2ffd50df6330d40db4320c40d043c0c40300016d503f8330d400053203c8d043c0c40300016217e08df6330d400053203c8c40d04c4030000521801a64f20f028e07d4f3ef4f5),(64,12,0x53203c8d04c4030001221701ce0700000032fd3fe083f033000631f3c7c3fd033bf2ff64f21701c20fe07d4f3ef32fd3fe08d503f033000831f3c7c3fd033bfc3fd50330d40eec320c40d043c0c40012217e08330d400093203c8c40d04c40),(64,12,0xd503f033000631f3c7d033bfc3f2ff018217e0700000032fd3feeb31f3c7c3f3bfc3f2ff003330d40eec320c403c0c403000123f8330d40eec3203c83c0c4030001221701ee0700000032fd3fe0800133000631f3c7c3fd03c3f2ff007330d40),(38,12,0xe07d4f00000000032fd3fe07d4f3ef00032f00a31f3c7c3fd033bfc3f2ffd4f00000032fd3feeb31fc3fd033bfc3f2ff018d4f0003f732fd3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_1090

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (89754409536516, [(4,0x12c00004a8000094400204a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0x4b331f3c7d033bfc3f2ff018d4f3ef4f532fe17d3f4b331f3c7c3fd033bfc3f2ff01c0004f532f4f63300045bc4f63300064b331f3c7c3f573c3f2ff3300010014b43203c8574c403000124f6330e18d404b43203c8c40574c4030001601c64f),(51,12,0x3ef4f532f5b33ef4f532f0085bb3ef4f532f0084b331f3c7c3fd033bfc3f2ff0004f532f5b44f63300064f63300044b331fc3f5733bfc3f2ff018d4f3ef32f5b43f03300063f0330004)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 1090] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 1090] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_1090
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_1092

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (10589572336644, [(4,0x12c00004a8000094400204a0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(64,12,0x31f3c7d033bfc3f2ff0185173f7df532f517517db331f3c7c3fd033bfc3f2ff01c000df532fdf6330004b00d40330006db331f3c7c3fd03c3f2ff330001001db43203c8d04c40300012df6330518518db43203c8c40d04c4030001601c64f64f),(52,13,0x1b66df5197ac1c7eedf519780215fedb369f8cbc010db318f8f1d87ed031dfb0fc5ff1f36fa8cbd610df61980019a8033000236cc63ec3f6818efd87e2ff00c353c7ee32f5840fe06600061fc0cc0008db3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 1092] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 1092] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_1092
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (45773944556548, [(4,0x1290000450400414080204a0)]),
  (106256060763664, [(3,0x4d0010029000024a0)]),
  (101386504131094, [(3,0x2c800402900020520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(64,12,0xd503f033000631f3c7c3fd033bfc3f0185173ef32f5175175183f033000631f3c7c3fd033bfc3f01800032f330002b0033000400333000431f3c7c3fd03c3f330e18d400013203c8c40d04c400123305185180013203c8c40d04c4001201864f),(44,12,0x3ef32fb073ef32f006aff3ef32f0060000003ef32f00831f3c7c3fd033bfc3f00032fb0833000433000200533000431fc3fd033bfc3f014d4f3ef32fe17d3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 16 [(26,12,0x64f64f64f32f0003f732f00664fd4300032f0080003ef32f00631f3c764fd033bf2ff64f64f64f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (55802468121986, [(3,0x20c100012900100502)]),
  (36977851403268, [(4,0x1003100004b000012a00002510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 16 [(64,12,0x32f006aff000d3f32f00800000032f00631f3c7c3fd03c3f2ff00032f00333000400333000433000231f3c7d03c3f2ff014000e3932fe17d3fe3a33000431f3c7c3fd03c3f2ff01800000032f51751700133000431f3c7c3fd03c3f2ff018),(5,10,0xcbc00)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (80958316514308, [(3,0x8c100012900010502)]),
  (110555022340365, [(3,0x2c100042c00040520)]),
  (9499037519376, [(3,0x10c101002900002520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(64,12,0x3330004d4033000400533000431fc3f3bfc3f2ff0143f732f3f83300043f83300043f033000431f3c73bfc3f2ff0143f7e3932fe17d3f3f0e3a33000631f3c7c3f3bfc3f2ff0183f700032f5175173f000133000631f3c7c3f3bfc3f2ff018),(26,12,0x3f700032f3f700032f006aff3f7d3f32f0080003ef00032f00831f3c7c3f3bfc3f2ff00032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(19,12,0x5170003f700032f5175175173ef00032f00831f3c7c3fd033bfc3f2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(19,12,0xd4f000000e3932fe17d3fd4f3efe3932f00831f3c7c3fd033bfc3f2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(23,12,0xd4f0003f732fb070003f732f0080003f732f006d4f3ef32f00631f3c7d033bfc3f2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(23,12,0x32fb0700000032f008000d3f32f00600000032f00631fc3fd033bfc3f2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,10,0x3ef0032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaff0003f7d3f32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb070003f700032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_560_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 560, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 560, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_560_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (47968430538114, [(6,0xb400040c1001014120004c00101140400310)]),
  (39186764235267, [(6,0x400320010252010014100024c08001140004310)]),
  (99074901103370, [(4,0x800304010052000114080804c0)]),
  (27647836985870, [(6,0x4003040008520004140a0004c00801140040310)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x3000160013f00013303203c8c4030030000300100701864f64f0010033f03303203c8564c4030000300300765001a1a300f00f00f00f0302ab2ab2ab2ab0002ab4e531f2ab63f56363f2ff2ff2ab2ab2172ab63f20f2ab1a300f00f00f00f034),(64,12,0x165183f03305184e63203c8c40564c4030001664f0201a300f00f00f00f0000004a33ef00032f31f3c7563c3f2ff2ff0034a4007330320564c403003000120034a43f0e3a3303203c8564c403003000165184a43f00073303203c8564c40300),(64,12,0xc403003000123f0e3a3305ac4e63203c8c40c403003000163f00053305184e63203c8c40c4030030001602064f64f0000003ef32f5ab4e531f3c7c3f563c3f2ff0033305ac4e6320c40564c403000120033f03305ac4e63203c8c40564c40300),(64,12,0x3c7563c3f2ff2ff018d4f4a33efe3932fe174e531f3c7c3f563c3f2ff2ff01c5174a33ef00032f5174e531f3c7c3f563c3f2ff2ff01c0003ef00032f5ab4e531f3c7c3fc3f2ff2ff0053305ac4e6320c40c403003000123f03305ac4e63203c8),(40,12,0x4a33ef00032f5ab4a33ef5ab32f00a4e531f3c7c3f563c3f2ff2ff0004a300032f5ab4e531fc3f563c3f2ff2ff018d4f4a33ef32f5ab4e531f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_772

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0xd033bf63f2ff2ff2ab63f2172ab63f4a300032f5a33df4e531f3c763f56363f2ff2ff63f21702063f20fe07d4f3ef32fd3f3df4e531f3c7c3fd033bfc3f2ff2ab217e083305a43e04e63203c8c40564c4030021801820f0241a300f00f00f00f),(12,11,0xc7f8fe51bef000cbf1fbdf9cac7de3e3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 772] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_772
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (31217041127687, [(3,0x200d000009280080450)]),
  (49623397878286, [(3,0x105020081280200450)]),
  (92127732325904, [(3,0x40c800009480200450)]),
  (92385018992794, [(3,0x2000c1040014800404c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x3ef32fd3f3df31f3c7d033bfc3f2ff005330d403e0320d043c0c403000126503f0330d403e03203c8d043c06503000165183f03305183e03203c85643c0c403000160013305a43e03203c8564c4030065000301664f0221a300f00f00f00f),(64,12,0x73305a43e03203c0c403003000123f0e3a3305a43e03203c83c0c403003000163f053a3305183e03203c83c0c4030030001601e0004a300032f5a33df31f3c7563c3f2ff2ff64f4a453a3305183e03203c8564c4030030001601c64f64f000),(64,12,0xd3f3df31f3c7d033bfc3f2ff2ff0004a300032fd3f3df31fd033bfc3f2ff2ff018d4f4a33efe3932fd3f3df31f3c7d033bfc3f2ff2ff01c5174a33ef53932f5173df31f3c75633bfc3f2ff2ff01c0003ef00032f5a33df31f3c73bfc3f2ff2ff),(6,11,0x946fbc0032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (2889628401026, [(3,0x40c1000214088004a0)]),
  (74371153102211, [(3,0x8d000009282000450)]),
  (46607309034250, [(5,0x2000c1000114080804c00009280400450)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0xc4030030001264f4a40013305184e6320c40564c4030030001601e64f64f0000003ef32f5a34e531fc3f5633bfc3f2ff64f5183f03305184e6320c405643c0c403000160033305a44e6320c40564c4030065000501664f0201a300f00f00f00f),(64,12,0x3ef00032f5a34e531fc3f3bfc3f2ff2ff3f03305a44e63203c0c403003000123f06503305a44e63206503c06503003000163f00053305184e6320c403c0c4030030001601e0004a300032f5a34e531fc3f563c3f2ff2ff4a43305a44e6320564),(64,12,0x3ef00032f5a34a33ef5a332f00a4e531fc3f5633bfc3f2ff2ffd4f4a33ef32f4a43f03300064e531f5633bfc3f2ff2ff018d4f4a33efe3932fd3f4e531fc3f5633bfc3f2ff2ff01c5174a33ef00032f5174e531fc3f5633bfc3f2ff2ff01c000),(3,11,0x4a3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(64,12,0x3c7c3fd033bfc3f2ff00032f5ab3300023df4e531fc3fd033bfc3f2ff01864f5173ef32f5175173df4e531f3c7c3f5633bfc3f2ff01c00032f3300025a33df4e531f3c7c3f563c3f2ff64f3305185183e04e63203c8c40564c4030001601c64f),(15,11,0x3ef65f6adf7b2f00d68df7b2f00cf7e72b1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(49,12,0x4a300032f4a300032f0065a33df4e531f3c7c3f563c3f2ff2ff4a332f4a43300045a33df4e531f3c7563c3f2ff2ff01864f4a300032f5175173df4e531f3c7c3f563c3f2ff2ff01c)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(57,12,0x3ef00032f5ab5a33df4e531f3c7c3f3bfc3f2ff2ff00032f5ab5a33df4e531fc3f3bfc3f2ff2ff0183ef32f5ab5a33df4e531f3c73bfc3f2ff2ff01864f3ef00032f5175173df4e531f3c7c3f3bfc3f2ff2ff01c)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0x5174a33ef00032f5175173df4e531f3c7c3f5633bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(17,12,0x64f4a33ef64f32fe17d3f3df4e531f3c764fd033bf64f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(22,12,0xd4f4a33ef32f5ab4a33ef32f0084a33ef32f0063df4e531f3c7d033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(18,12,0x4a300032f5ab4a3d3f32f0063df4e531fc3fd033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0x5a34a33efd3f32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x5ab946fbc0032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_578_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 578, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 578, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_578_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (38637008421379, [(9,0x200d004003200200c080042840800a0800094810004c08001140004310)]),
  (56908720018436, [(4,0x82840004a0800414404004c0)]),
  (29846860241422, [(8,0x4003040008c081002820008520004140a0004c00801140040310)]),
  (30470067737110, [(3,0x8a1008014080204c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x30000165000501864f64f0010013f00010013c8d04c4030000165000565001a00f00f00f00f00f0302eb2eb2eb2eb0002eb2ec2ec2ec2ec33000a2ec2ec2ec2ec32000a3c763fd0363f2ff2ff2eb2eb2072eb2eb2078ab00f00f00f00f00f034),(64,12,0x1264f5183f0005518de60053c8c40d04c4030001664f02000f00f00f00f00f000000da3da3000000c7f3c7d03c3f2ff2ff001da4005001001d04c4030030001264f518da45f80050050053c8d04c40300300016001da40050010013c8c40300),(64,12,0x50063c7c3fc3f2ff2ff005001eac001001c40c40300300012da4c90eac0030033c8c4030030001264f5f80050055180070053c8c40c4030030001602064f64f0000003ef32feadde5de33c7c3fd03c3f2ff001001eac001001c40d04c40300),(64,13,0x190001400cc3f681b0fc5fe2ff00c353db46da3647c7adaa0da41f80cc0010c801900c8000c3c7681b0fc5fe2ff00c193ca2eda32fb800000051728c36907e03300041460640320002802078ec3f681b0fc5fe2ff00e0001b460000003aac0023f00008018002320),(40,12,0xda3da3000000b07da3da3eadc8f00a000d4fda33ef32f00ac7fc7f31f31f31f00a3c7c3fd03c3f2ff2ff000da3000000eab001da4001006001)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_770

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(48,12,0x63c763fd0363f2ff2ff63f20702063f2075075073ef32f507da3de5de33c7c3fd033bfc3f2ff2eb2075083305085e8de6de43c8c40d04c4030020801820702400f00f00f00f00f),(44,12,0x507507da3da3000000507da3507507da33ef32f00a50750731f31f31f00a3c763fd033bf63f2ff2ff2eb63f2072eb507da30000005075e7508da4330006508320320)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 770] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 770] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_770
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_784

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (12233680214531, [(7,0x8d004003200200c0802014810004c00081282000450)]),
  (47424416565774, [(3,0x800c1000214820004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x3c7d03c3f2ff2ff64f64f01c64f64f0000003ef32fd3fda3c7f3c7d033bfc3f2ff001001d40da4c80d043c0c4030001264f5183f0330518da4c803c8d043c0650300016001001d40da4c803c8d04c4030065065001664f02200f00f00f00f00f),(64,12,0x3bfc3f2ff2ff01864f517da3da3539537517da3c7f3c7d033bfc3f2ff2ff01c000da3000000d3fda3c7f3c73bfc3f2ff2ff003001d40da4c803c0c4030030001264f5fa53a538518da4c803c83c0c4030030001601e000da3000000d3fda3c7f),(23,12,0xda3da3000000d3fda3c7f3c7d033bfc3f2ff2ff000da3000000d3fda3c7fd03)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 784] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_784
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (73806331369987, [(5,0x8d0000428410004c00081282000450)]),
  (54159940948996, [(5,0x20a10001282001051010013001004a0)]),
  (55953426305802, [(3,0x2a1000114080204c0)]),
  (64880493354512, [(3,0x400a0800814080044c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0xea3001da4330006c80320320006c3fd03c3f2ff2ffda4c90ea4003003d04c4030030001264f64f01e64f64f0000003ef32fea5de5de3c3fd033bfc3f2ff64f64f001330ea4001de4c40d04c4030065065001664f02000f00f00f00f00f),(64,12,0x5175185fc3f0330008518320320320008c3fd033bfc3f2ff2ff01c000da3000000ea30013f0330006c80320320006c3f3bfc3f2ff2ffda4c90ea40030033c0c4030030001264f5f86506505180050076503c065030030001601e000da3),(49,13,0x368db46000000478c000d4f6d18fbc65e00a63fb1fc63e31f18f802987ed031dfb0fc5fe2ff6a7b68db46c8f8f1b541b483f019800219003201900019a063bf61f8bfc5fe018327945cbf65f7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_1104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 20 [(54,12,0x3ef32fb073ef32f006aff3ef32f006da3de5de33c7c3fd033bfc3f2ff00032feab330002da3de5de3c3fd033bfc3f2ff01864f64f00032f330002ea3da3de5de33c7c3fd03c3f2ff64f64f01c64f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 1104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_1104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(44,12,0xda3000000da3000c8f006ea3da3000da332f006c7f31f31f0063c7c3fd03c3f2ff2ffda3c8fda4c90004ea3da3da43300043200023c7d03c3f2ff2ff01864f64f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(54,12,0xda3000000eabea3da30003ef32f006c7f31f31f0063c7c3f3bfc3f2ff2ff000000eabea3da3330002320002c3f3bfc3f2ff2ff018da3c8feabea3da33f03300043200023c73bfc3f2ff2ff01864f64f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(25,12,0x51764f64f64f64f517517da3517da33ef32f00851731f31f31f0083c764fd033bf64f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(29,12,0xd4fda3da3c8fb07da3da3c8f008da3da3c8f006da3d4fda33ef32f008c7f31f31f0063c7d033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(24,12,0xda3000000eabda3d3fc8f006da3d4fda332f006c7f31f31f006c3fd033bfc3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xc7fc7f31f31f31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xd4fda33ef32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaffda3da3d3fc8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07da3da3000c8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_580_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 580, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 580, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_580_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (35888229351939, [(6,0x2003100200c200803021000b0000094810004c0)]),
  (55259511297028, [(5,0x400c400023080800b0000094404004c0)]),
  (12458387482117, [(3,0x40c100402c000084c0)]),
  (32045883496974, [(4,0x4003040040b0000214802004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(48,12,0xd03c3f2ff01464f64f00000000000000100500100631f3c7c3fc3f2ff007001001320c40c4030000e003c900033203c8c4030000e64f64f01c64f64f00f00f00f00f00f00f63f63f),(44,12,0xb07000000000c8f00a31f3c7c3fd03c3f2ff000000000000b0800100700100831fc3fd03c3f2ff014d4f000000c8fb08003003c9000831f3c7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (10035246022018, [(3,0x40c401002a008004a0)]),
  (65065294800389, [(4,0x103080004a8080014400084c0)]),
  (27083451476494, [(3,0x40c404002a01000510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(48,12,0xb00003d40c9000831fc3f3bfc3f2ff0036500033203c065030000e64f64f01a000000000000b00001d40c9000831fc3fd03c3f2ff64f64f64f01a64f64f00f00f00f00f00f00f),(37,12,0xaff000000d3fc8f00a31fc3fd033bfc3f2ffd4f000000c8f005003c9000631fd033bfc3f2ff01464f64f000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 16 [(23,12,0xc8f006aff000d3fc8f0083df31f3c7c3fd03c3f2ff64f64f64f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (111211123350030, [(3,0x1000c100102c00008520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(38,12,0xc8f006aff000d3fc8f0083df31f3c7c3f3bfc3f2ff000000001c90004d40c900043df31fc3f3bfc3f2ff01464f64f64f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_1296

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(20,12,0x64f64f64f64f64f00064f64f00800000064f0063df31f3c7d033bf64f2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(20,12,0xb07000000c8f008000d3fc8f0063df31fc3fd033bfc3f2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xaff000000d3fc8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07000000000c8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_592_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 592, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 592, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_592_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_672_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (105605072531725, [(3,0x2c100802900040520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(44,12,0xc8f0060003ef00032f0080003ef32f006c7f31f31f0063c7c3fc3f2ff2ff00000063f00133000433000232000263f63f2ff2ff01463f63f63f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 672, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 672, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_672_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_672_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x63fc7ec7d8fb1f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 672, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 672, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_672_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_672_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x63fc7e001f7b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 672, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 672, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_672_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_672_2624

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,10,0x3ef0032f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 672, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 672, 2624] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_672_2624
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_672_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 672, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 672, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_672_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_672_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 672, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 672, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_672_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_672_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 672, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 672, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_672_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_672_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 672, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 672, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_672_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 26 [(36,11,0xc7f8fc000000000031fe3f000fbd9780ac7f8fd8fb1f63e02b1fbbfc7ebfd7fe3fc7f8fc0780f01e03c0780f01e03c0780f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 13 [(27,12,0x64f64f64f64f64f00064f64f0080003df3df32f008d4f00032f006c7f31f31f00664f3bf64f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_2568

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xc7fc7f31f31f31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 2568] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_2568
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_2576

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xd4f0003ef32f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 2576] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_2576
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_2592

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,10,0x3dff7f2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 2592] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_2592
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,12,0xb07000000000c8f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_3080

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 3080] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_3080
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_3088

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 3088] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_3088
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_3104

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 3104] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_3104
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_704_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 704, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 704, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_704_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_2576_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 2576, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 2576, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_2576_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_2592_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 2592, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 2592, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_2592_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_2592_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 2592, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 2592, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_2592_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_328_2624_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 328, 2624, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 328, 2624, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_328_2624_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_584

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (29747919488387, [(10,0x23400800c40008228008252004014110004c04001240800444000910a000430)]),
  (65016345826180, [(10,0x1003100004a80000948001050210013000204a0001111080044200090c0008320)]),
  (98048492480005, [(10,0x203400080b0040022808005208001421000504200128008044430010c0400320)]),
  (6898457328394, [(13,0x100d008003100040b000402280080520020142000850400114080204c000092808004440200c801002a0)]),
  (100146194811149, [(10,0x13100010b0020094080024a0800124000244400111080404300010c800022a0)]),
  (38594056071694, [(10,0x803400800c800102c000808a00081480500504800130004044204010c10002a0)]),
  (62475311668752, [(10,0x13400100c80000948000850802014100044c0800124040044400090c00102a0)]),
  (30923900074516, [(7,0x40c4080014200204a0400124008044200210c00202a0)]),
  (62525287711254, [(9,0x2c8008031000108a02001420080502008130008044200210c0020320)]),
  (11942232417304, [(3,0x100c800009110020320)]),
  (64357001142425, [(4,0x822810005088001408400490)]),
  (72268102981024, [(4,0x1022800085080801240800320)]),
  (50654039712036, [(3,0x20d000101240010320)]),
  (79545624236838, [(3,0x105040801240200320)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 31 [(64,12,0x3c8308d0430000d00d00d00901a20f00700d3f03623300073c8308d04c4030000700700700921002000b00b3f03623300093c8308574c4030000b00f00b00901e00b00b0093300093c8308d04c4000d00b00900b2100090090200ef061169032),(64,12,0x2ff00b007362330007308d04c4030001200d0073f03620073c8d04c4030001200b0073f03623300073c8308d04c403000165180073f03623300073c8308d043a23000160073f03623300073c8308c4030000700700700701a00d0093f0330009),(64,12,0x308d04005c403000050030030092100205bc0113f0362330003308d04011c403000112bc00300901e005011003330003308d04005c400050050030032100030030200ef0610301690000000003ef36132f00b0073f036233000a3c7307d03c3f),(64,12,0x308d04005c403000160110033f0362330003308d040073a23000160073f0362330003308007c40300011007003018005003362330003308d04c403000050050030180190093f0330462308d0401730001701b00901820f0070133f0362330003),(64,12,0x3c8308d04001c4000500321001c00100b3300090033e03c8308d04001c4000f00101a0260ef0610000000003ef36132f4620033f036233000a307d0300500736233030800ac3f2ff0110113f0362d40d04005c40300012d500073f0362330d40),(64,12,0x3c7307d0300100133000530800ac3f00d00f005d403e03c8d04005c4001200b001330005d403e03c8308d04001c400160110033300090033e03c8308d040113a201600133000b0033e03c8308001c4000d00100301820f00100d3300050033e0),(64,12,0x3e03c8d04011c4030001600b3f036233000bd403e03c8308d04001c4030001a5bc3623300090033e03c8308574c4030000f2bc01a0013f03300094623e03c8308d0400130000100f00101c02600000000032f00b0093300064620033300063df),(64,12,0x500301a0013f03300094623e03c8308d0400130000100d00901c20f0280000003ef36132f00b3f03623300084623f03623300083df3c7307d0300136233000b30800ac3f2ff00b36233000b0033e0308574001c403000160113f036246a466),(64,12,0x3623300083df3c7307d0300136233000530800ac3f2ff00d3623300050033e0308d04001c4030001600d3f0362005d403e03c8d04005c403000165183f03623300070033e03c8308d040073a230001a0073623300050033e03c8308d04c40300),(64,12,0x133046a30800a2ff00133046a4623e0308d0400130001200f3f046a4623e03c8d040153000120013f033046a4623e03c8308d040013000160093f03300094623e03c8308d0401530001602020f0000003ef36132f46a3f03623300084623f0),(64,12,0x36132f0073623300064620033623300083df3c7307d03c3f2ff007362005d403e03c8d04c40300012007362330005d403e03c8308d04c403000160033623300070033e03c8308d043a230001601e0000003ef32f4694613df3c7307d03001),(64,12,0x3300064623f03623300083df3c730700136233000730800ac3f2ff3623300070033e0308001c403000123f0362007d403e03c8007c403000123f0362330007d403e03c8308001c403000163f03623300070033e03c83080073a2300016020000),(64,12,0x2ff018d4f0003ef361469d3f3df3c7d03007362005006c3f2ff018d4f0003ef36132fe17d3f3df3c7307d0300136233000530800ac3f2ff01c5170003ef36132f4694613df3c7307d0300736233000730800a3a12ff01c0003ef36132f3f0362),(57,12,0x3ef36132f4690003ef36132f00a4610003ef36132f00a3df3c7307d0300000036132f00736233000630700cc3f2ff00000036132f00b0073623300080033623300063df307d0300136233000530800ac3f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 584] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 584] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_584
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_672

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (38818873442819, [(12,0x4003200800c404002c0008252000114201005044001240020448200111000244280010c0200308)]),
  (11187078305285, [(10,0x203400080b0080014210005040021300004448400111000844210010c0100308)]),
  (61822000214668, [(6,0x803100080502001124000444400210c0040308)]),
  (100166170356238, [(3,0x40b0000814802004c0)]),
  (27290939579920, [(8,0x1340000252000814080044c0800124001044800090c2000308)]),
  (30659994192285, [(3,0x200d000201240004444)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 30 [(64,12,0x3624263c8d043a230000100100900121001c0030013f03623304263c8d043a230030000100500121001e0030013f03623304263c85743a230030000100100101c0030010013304263c8d043a23000010050032100010010010200ef061030169),(64,12,0x1001362330426d043a23003000120010013f03623304263c8d043a23003000165180053f03623304263c8d043a23003000160033f03623304263c83a23003000090030090180090013f03304263c8d0430030000100100501820f0030013f0),(64,12,0xc4030000300300901820f0030010014263203c8308d04c400010092100180030013300014263203c8308d04c4030000100521001c0030013300014263203c8308574c4030000100101a0280ef061000d4f0003ef36132f4253c7d033a12ff2ff),(64,12,0x57430030000100100101c02400000000032f46a00133000642531f3c7307d03c3f2ff0010010014263203c8d043a23000120010013300014263203c8308d04c4030001651800533046a4263203c8308d043a23000160033300034263203c8308),(64,12,0x5b33ef36132f46a3f036233000842531f3c7307573c3f2ff2ff001362330001426320308574c403003000160013f03620014263203c8574c403003000160012be2be3300012be3202be308574c4030030001a5be3f03300014263203c8308),(64,12,0x842531f3c7307d03c3f2ff2ff001362330001426320308d04c403003000160013f03620014263203c8d04c403003000162fe2fe2fe3302fe2fe3203c8308d043a230030001a00b3f03300014263203c8308d043003000010012fe01c20f026),(64,12,0x31f3c7307d03c3f2ff001362001426320308d04c403000120013f03620014263203c8308d04c403000165183f036246a4263203c8308d043a23000160093f00014263203c8308d0430000100100901820f022000eb33ef36132f46a3f0362330),(64,12,0x32f46942531f3c7307d032ff2ff001330001426320308d043003000120013f00014263203c8d043003000120013f03300014263203c8308d043003000160053f033046a4263203c8308d0430030001602020f0000003ef36146a3f0362006425),(64,12,0x1c0003ef36132f3f036233000642531f3c7307c3f2ff2ff362330007426320308c403003000123f03620034263203c8c403003000123f03623300034263203c8308c403003000163f036233046a4263203c83083a23003000160200000003ef),(64,12,0x307d03c3f2ff2ff00000036132f46a00136233000842531f307d03c3f2ff2ff018d4f0003ef36146942531f3c7d03c3f2ff2ff018d4f0003ef36132fe1742531f3c7307d03c3f2ff2ff01c5170003ef36132f46942531f3c7307d033a12ff2ff),(15,11,0x7ded8597c69000fbdb0b2f0150958fbc7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 672] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_672
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_704

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (64932274602499, [(13,0x200c800803101000b00020948002050804014100204a04001240820448100111000244280010c0020308)]),
  (91404624892804, [(7,0x400c4000414080204a0020112000444400090c0008320)]),
  (1291469235717, [(11,0x80d004002280800520800142100050420012800084480201110c004301000c81000308)]),
  (81199725158663, [(9,0x20c4020022800085080009280100490200112020044200090c2000308)]),
  (54177457322762, [(9,0x2000c400402280080508002141000450200092810004488000c80400308)]),
  (82549713242381, [(10,0x1310100050400094080024a0c00124000244400111080404300010c81000308)]),
  (62269153140240, [(5,0x4d0002014088004900041120400308)]),
  (40802618434705, [(5,0x20008a000094084004900021110020430)]),
  (10848216037910, [(7,0x800d00000b2000108a0010124008044200210c0100320)]),
  (46386856405145, [(4,0x822800045201001240010442)]),
  (107460939227806, [(5,0x100250800092404004480081108800320)]),
  (53161640137510, [(3,0x1000c800081120200320)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 31 [(64,12,0x3c80053a230000100100900100121001eebc0013f03623303e03c80053a23003000012fc0010012100205bc0013f03623303e03c80073a230030000100100100101e0050010013303e03c80053a230000100b21000100100101e0ef061030169),(64,11,0x2d89983e000ae898030002400400bf06c4cc1f03c8012e898030002d46004bf06c4cc1f03c8012e898030002c01400b62660f81e43a2600c000080902c03400bf0660f81e4007600c000080101606107805002fc1b13e0),(64,12,0x308005c4030030000500300300b2100200110113f0362330320308011c4030030001500b00b00b01e005011003330320308005c4030000500500321000300300b0200ef061030000d4f0003ef36132f3df3c70050073623300083a12ff2ff001),(64,12,0xc403003000165180033f03623303203080093a2300300016005003362330320308c4030030000500500301801100b3f033032030801130030001500b00b01820f0050173f0362320308005c4030000500300301521001cebceb43f0362330320),(64,12,0x3e03203c8308005c4030000100321001c0110013300013e03203c8308007c4030000100101a0260ef0610000000003ef36132f31f30700500936233032030800cc3f2ff2ffd500093f0362320005c40300300012d500093f0362330320308005),(64,13,0x18f8f1c60e0050038cc2180320184003187e2ff00080040023e01900f2000a3a2180004800200119800047c03201e40c2000ac401800058a3000319811a87c03201e40c2001e3a2180005841e00500080047c03201e40c2000ac40000800c42001875e0004660001),(64,12,0x13623300013e0320308013c403003000160013f03620013e03203c8007c403003000162bb5bc3623300013e03203c8308c4030030000700101a0113f03300013e03203c830800730030000100100101c02600000000032f0010013300063df),(64,13,0x1f00c807900056200c0060001617dbaf06c43300008f806403c81843100600300002800c034ebc1f80cc00023e01900f2061000f1800c00002001007807041e0282dd96cc7de36119780047e036219800207be31f1e38c1c022362198430064030800630fc5fe2ff),(64,13,0x1f00c807903086200c0000200300b00347e00011f00c807903080038c00002001006806041e02475dbacc7de36119780047e036219800207be31f1e38c1dd78362198430064030800630fc5fe2ff0008d886600011f00c806100056200c006000160008fc06c4001),(64,13,0x184003c60030000b008041e0000000fbc6c20011f80d8800c3df18f8f1c60e0051b1430064030800530fc5fe0011b100047c0320184001588030000900047e03620008f806403c8184001588030000b14607e03622350f806403c8184002474430000b00146c4001),(64,12,0x3c83083a230030001601e0000003ef32f4693df31f3c730701100733046a32030800c2ff2ff0013300013e03203080133003000120013f00013e03203c80073003000120013f03300013e03203c8308d1030030001600b3f033046a3e03203c8),(64,12,0x5175fb3ef36132f4693df31f3c730700936233046a32030800c3a12ff2ff01c00000036132f0013623300063df31f3c7307c3f2ff2ff00736246a3e03203c8c403003000120013623300013e03203c8308c4030030001600336233046a3e0320),(64,13,0x61f8bfc5fe0000000d8465e0010008d886600081ef8c7c60ea901b10cc2180320184003187e2ff17f8061a9e0001f78d848d23df18f8f1c00e3622350c80010c3f17f8bfc030d4f77d8fbc6c232f70b8f7c63e3c718380246c433070c0c8061000c61f8bfc5fe01c),(24,13,0x3ef1b08cbc8d20001f78d8465e00a1ef8c7c78e30700000006c232f85f8c7c60e00e)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 704] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 704] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_704
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_776

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (74003262309763, [(10,0x23400800c40008228008252004014110004902001120800444000910a000430)]),
  (21038017190916, [(10,0x10031001008a0000948001050400414084004c008012400804480011110002430)]),
  (98048492480005, [(4,0x2034001005022001280008448)]),
  (47390015228430, [(3,0x1005040081280200448)]),
  (106455776779792, [(3,0x4d008001300002430)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0x4263e03c8d040033a23000160093304624263e03c80033a230000300301620f001d504624263e03c8d040013a2001003210018001d503304624263e03c8d040013a230000321001a001d503304624263e03c8d040013a23000010180260ef061),(64,12,0x3a230030001a5bc3623304624263e03c85743a23003002bc0180013f03304624263e03c8d0400130030000100101a024000d4f00032f4614253df3c7d030010013304260083a12ffd500013304624263e03c8d040013a2300016518003330462),(64,12,0x3e03c8d043a23003002fc0180013f03304624263e03c8d0400130030000100301a20f026000d4f3ef36132f4614253df3c7d030013623304260083a12ff2ff5b43623304624263e05740013a2300300016d503f03623304624263e03c8d04001),(64,12,0x13f04624263e03c8d0400130000100100301820f024000d4f3ef36132f4614253df3c7d030013623304260083a12ff2ffd503623304624263e0d040013a23003000165183f03623304624263e03c8d040033a230030001aebc362330462426),(64,12,0x1601e20f000d4f3ef3614614253df3c7d030013624260063a12ffd503624624263e0d040013a2300012d503f03624624263e03c8d040013a23000165183f03624624263e03c8d040033a23000160053624624263e03c8d043a2300007005016),(64,12,0x3000165fc3623304624263e03c8d043a230030001601c0000003ef32f4614253df3c7d030010013304260082ff2ff0013304624263e0d040013003000120013f03304624263e03c8d040013003000160033f03304624263e03c8d04003300300),(64,12,0x3623304260083a12ff2ff3623304624263e00033a23003000123f03623304624263e03c80033a23003000163f03623304624263e03c80033a230030001601e00000036132f4614253df3c7d033a12ff2ffefc3623304624263e03c8d043a2300),(64,13,0x6a780006c232f23090947bed030008d886604260040e845fe2ff00c353c0003ef1b08cbc8c24251ef8f1da060011b10cc084c0081d08bfc5fe01c28b80007de361197918484a3df1e3b40c00636219810980103a117f8bfc0380001f78d8465e4612128f7c78f0d0),(20,12,0xd4f0003ef36132f4614253df3c7d0300000036132f42500a3a12ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_800

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (11617035500930, [(8,0x103100008a80010228001050804014080c04a00101120200444)]),
  (19386604884996, [(11,0x400c400012a001008a008014204004c0008128020049002011200044442001108002430)]),
  (80456306435589, [(6,0x2034010008a040014108004a00021120800430)]),
  (10841909138823, [(10,0x23400100c800083100010508002141000850200413001004900011110002430)]),
  (9046380032652, [(3,0x405080011240020442)]),
  (67491799916048, [(4,0x1032000205020041120002430)]),
  (30924571163156, [(4,0x134000045024001242000448)]),
  (5704292837529, [(6,0x10228200050808014081004c01001240004430)]),
  (102070603186478, [(3,0x405040401240008448)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 28 [(64,12,0xd0400f3a2300016007330003426320308003c4030000300700701820f00500b003426320308d04003c4000500b210018007007330003426320308d04003c4030000300721001c5bc5b6330003426320308d04003c403000032bc01a0280ef061),(64,12,0x3f0330003426320308d040033003000092bc01a02400000000032f46200333000642531f307d0300500333042632030800cc3f2ff007003003426320d040033a2300012007007330d40426320308d04005c40300016007007330462426320308),(64,12,0x426320308d0400330030000700701a20f0265bb0003ef36132f4623f036233000842531f307d033d036233042632030800cc3f2ff2ffd503f0362003426320d04003c403003000162bb5bc362330003426320308574c403003000032bc01a5bc),(64,12,0x308d0400330001100d01620f022ebb0003ef36132f4623f036233000842531f307d03ebc36233042632030800cc3f2ff2ff0073f0362001426320d04001c403003000162fbebc362330001426320308d04c4030030000100101a0073f0330003),(64,12,0x1601e20f0000003ef3614623f036200642531f307d0300536242632030800ac3f2ffd503f0362d40426320308d04005c4030001600b3f0362001426320308d040013a2300016005362001426320308d04c4030000500101600d3f0003426320),(64,13,0x8d886600012130c80610d041d10c0060001600f00000003ef197918484a31f183b40e1a000319810986403080060bfc5fe0071f8118884c320682003c600300009001c7e03302311098640308682344060030000b001c7e03302311098640308682003c600300),(64,12,0x123f0362330d40426320308d10c403003000163f036233046242632030800f3a230030001601e00000036132f46200136233000842531f307d03c3f2ff2ff001362001426320d043a2300300012efc362330d40426320308d04c40300300016),(64,13,0x681b4406c43302130c8061000c61f8bfc5fe01c28b97ec7de361197918484a31f183b40cbf836219810986403080060e845fe2ff00e00007de36119791887e0362198002084a31f183c3406c43302130c8061000c61f8bfc5fe3f01b1000c84c320001b100600300),(53,12,0x3ef36132f4610003ef36132f00a42531f307d0300000036132f42531f30700ec3f2ff2ffd4f0003ef361d3f42531fd03003362426320008c3f2ff2ff018d4fefb3ef36132fd3f42531f307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 800] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_800
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_1072

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (109187634398595, [(3,0x208a00011420080444)]),
  (3443015062532, [(5,0x408a008014200105021001300080448)]),
  (80456306427397, [(5,0x80b0040022808005020021120080444)]),
  (64981261397390, [(3,0x40b0002022820004c0)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(64,12,0x3a23000165183300054624263e03203c8308d040053a230001a20f02200000032f46a3300044623300044253df31f3c7307d033cfc3f2ffd5046a4664263e03203c8d043d03a2300016d50330e18d404263e03203c8308d043d0c4030001a020),(64,12,0x42632030800ac3fd50e18d404263e03203c8308d04d10c400165180054624263e03203c8308d040033a201620f01e00000032f46a3300044623300044253df31f3c7307d03ebc33000542632030800cc3f2ffd5046ad404263e03203c8d04001),(64,13,0x2128f7c63e3c7183c3406600072130c8061000c61f8bfc8d4d402130f806403c80018e886000121983861a804261f00c80790308688310060001619811a88c44261f00c807903080018e8860001600f083c00000023500088c40022128f7c63e3c7183b40e1a0005),(64,12,0x30700ec3f2ffd4f000469d3f4253df31f3c7d03a9046a4263200083a12ff018d4f00032fe17d3f4253df31f3c7307d03d0fc3f2ff01c51700032f4694614253df31f3c7307d035fc33000542632030800c3a12ff01c00032f330002462330004),(26,13,0xcbc8d200019780188c2000197801884a3df18f8f1c60ed03867aa3c65ea90198001084a31f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 1072] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 1072] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_1072
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_1090

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 22 [(64,12,0x4263e03203c85743a23003000162bb0200003ef32f4694614253df31f3c7307d033cf2ff2ff33046a4624263e03203085743d03003000163f046a4624263e03203c8d043d03003000163f033046a4624263e03203c8308d043d030030001a022),(64,12,0xc3f2ff2ff01cd4f3ef3614694654253df31f3c7d033cfc3f2ff2ff01cd4f3ef36132fe17d3f4253df31f3c7307d03362330d103d032030800cc3f2ff2ff0205bb36132f3623300044623623300064253df31f3c7307573c3f2ff2ff36246a466),(48,12,0x3ef36132f4693ef36132f0084613ef36132f0084253df31f3c7307d033cf36132f3cf3cf31f30700ec3f2ff2ff5b336132f46a3623300063623300044253df31f3075733cf)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 1090] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 1090] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_1090
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_1092

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (91595448354179, [(4,0x822800025200011421000490)]),
  (29344430366873, [(3,0x208a08001408400490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 23 [(64,12,0x3000162fb0200003ef32f4694614253df31f3c7307d03ebc33046a42632030800c2ff2ff33046a4624263e0320308d040013003000163f046a4624263e03203c8d040013003000163f033046a4624263e03203c8308d0400330030001a02220f),(64,12,0x31f3c7d0336246a426320008c3f2ff2ff01c5173ef36132f4694614253df31f3c7307d0336233046a42632030800c3a12ff2ff020ebb36132f3623300044623623300064253df31f3c7307d03c3f2ff2ff36246ad404263e03203c8d043a2300),(64,13,0x1b08cbc8d23ef1b08cbc0104611f78d8465e0082128f7c63e3c7183b40dd763611978d886600042128c7c60e00e61f8bfc5feeb31b08cbc8d436219800186c433000210947be31f183b40c6c4330860109864030800630fc5fe2ff00e353c7de361234b4fc84a3df),(3,10,0x3ef)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 1092] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 1092] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_1092
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_1096

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  (91595448354179, [(3,0x208a00009481000490)]),
  (37418966263961, [(3,0x208a00041408400490)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 21 [(64,13,0x23110987c03201e40c21a083a218000580380001f791a48c24251ef8c7c78e307681c3408d44261900c200142ff235118884c3e01900c21a0800118000487e046a23110987c03201e40c21a08d1018000587e046a23110987c03201e40c21a08003180005803c20f),(64,12,0xd4f3ef361e17d3f4253df31f3c7307d03d0fc3f2ff01c5173ef3614694614253df31f3c7307d0336246a42632030800a3a12ff01c0003613620024623620044253df31f3c7307d03c3f2ff362e18d404263e03203c8308d04c4030001636246a),(49,13,0xfbc6c24691f78d8400c4611f78d8400c4251ef8c7c78e307681c33c6c2362001109463e30700630fc5fe0001b091a86c40041b1000884a3df18f8c1da06362860109864030800530fc5fe018)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_1168

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(64,12,0xd03a9033046a42632030800c2ff2ff0180003ef4694614253df31f3c7d03a9046a4263200082ff2ff0180003ef32f4694614253df31f3c7307d03d0f2ff2ff01c0003ef32f4694614253df31f3c7307d035fc33046a42632030800c2ff2ff01c),(30,13,0x1f78cbc8d24612128f7c63e3c7183b40e19ea8f19791a484a31f18380385fe2ff0000cbc8d24612128f7c63e307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_1184

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 18 [(48,12,0x307d03c3f2ff2ff000361469d3f4253df31f3c7d033a12ff2ff018efb36132fe17d3f4253df31f3c7307d03c3f2ff2ff01c5fb36132f4694614253df31f3c7307d033a12ff2ff01c),(17,11,0xd85978006c2cbc03461000d859780884af7d8fbc7)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 1184] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_1184
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_1216

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 19 [(48,12,0x3df31f3c736246a426320008c3f2ff2ff0183ef36132fe17d3f4253df31f3c7307d0fc3f2ff2ff01c3ef36132f4694614253df31f3c730736233046a42632030800c3a12ff2ff01c),(48,13,0x1f78d8465e0082128f7c63e3c7183c33c6c232f85f909463e30700730fc5fe2ff1b08cbc6c43300020d886600042128f7c63e3071b10cc21804261900c20018c3f17f8bfc0303ef1b091a5a7e425),(9,11,0x7ded8597bef6c2cbc03461)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 1216] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_1216
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_1282

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(24,12,0x5170003ef36132f4694614253df31f3c7307d035fb36132f46942531f30700e3a12ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 1282] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_1282
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_1284

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 17 [(24,12,0xd4f0003ef36132fe17d3f4253df31f3c7307d03a8f36132fd0f42531f30700ec3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 1284] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_1284
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_1288

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(20,12,0xd4f0003ef361469d3f4253df31f3c7d03a8f36146942531f00ac3f2ff2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_1312

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 15 [(29,13,0xd8465e4690000d8465e0080000d8465e0062128f7c63e307681aa3c6c232f85f909463e30700730fc5fe2ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_2208

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 8 [(11,12,0xa8f36132fa8f36132f00642531f307)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 2208] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_2208
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_2688

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x461000fbdb0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 2688] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_2688
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_2816

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 5 [(5,11,0x469000fbdb0b2f)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 2816] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_2816
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_3136

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 3136] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_3136
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_3200

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 3200] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_3200
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_530_3328

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 530, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 530, 3328] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_530_3328
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_42_140_336_548_642

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.StartStep :=
  E19InsideLowCompact.decode 31 [(56,12,0x4ff4ffd9fd9f0000004ffd9f4ff4ffd9f3ef32f00a4ff4ff31f31f31f00a3c7307d034ff3cf0000004ff3bf5003d03300063c032032000630701263f2ff2ff2df1ff1ff1ff2df2df1ff0df0df0df0df00f00f1ff)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.zero_path_spec 1 [42, 140, 336, 548, 642] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.verified false [42, 140, 336, 548, 642] tables steps (by decide +kernel)

end E19InsideTwoLowPart_42_140_336_548_642
end

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8_H1_R1_H4_R1_H3_R1.H1 := by
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_580_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_580_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_642.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_656.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_1154.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_584_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_642.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_1154.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_592_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_642_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_656_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_672_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_704_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_772_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_772_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_772_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_772_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_772_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_772_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_772_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_772_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_772_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_772_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_776_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_776_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_776_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_776_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_776_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_776_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_776_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_776_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_776_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_776_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_784_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_784_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_784_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_784_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_784_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_784_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_784_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_784_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_784_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_800_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_800_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_800_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_800_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_800_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_800_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_800_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_800_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_2568_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_2576_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_2576_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_2576_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_322_2592_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_704.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_1072.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_1090.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_1092.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_530_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_642.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_656.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_704.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_770.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_1072.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_1154.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_548_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_578.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_580.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_704.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_770.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_1090.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_1092.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_560_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_772.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_578_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_770.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_784.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_1104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_580_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_592_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_672_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_672_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_672_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_672_2624.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_672_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_672_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_672_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_672_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_2568.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_2576.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_2592.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_3080.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_3088.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_3104.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_704_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_2576_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_2592_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_2592_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_328_2624_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_584.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_672.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_704.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_800.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_1072.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_1090.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_1092.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_1184.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_1216.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_1282.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_1284.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_2208.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_2688.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_2816.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_3136.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_3200.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_530_3328.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_push E19InsideTwoLowPart_42_140_336_548_642.tail ?_
  exact OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R8.range_nil
