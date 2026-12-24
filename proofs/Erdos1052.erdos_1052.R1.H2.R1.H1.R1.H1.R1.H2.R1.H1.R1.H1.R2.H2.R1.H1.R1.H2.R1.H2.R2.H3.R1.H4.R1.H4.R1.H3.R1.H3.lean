import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
The six windows correspond to states 1876, 1524, 241, 1043, 1126 and 239.
Their continuations have 25057 nodes in total. We split at subtree boundaries
to keep each kernel check small. Every cut has a certificate for its children.

This extends the search strategy suggested by @NathanNT for the neighboring
pair in desk note 2495812. The leaf table, step lemma and splits are due to
@astandrik (faa5cabf, ee94fe72 and receipt 73342). The underlying FastSharp
checker and proof are from @AmitPinchasi (987c02ab, PR 129271).
-/

open private H4FourCases.publishedCount H4FourCases.leafTable H4FourCases.Leads
  H4FourCases.step H4FourCases.MatchesPrefix from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1

namespace SixWindows

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ

private abbrev Gate (Q : State → Prop) : Prop :=
  ∀ (s : State) (fr : List State), H4FourCases.publishedCount H4FourCases.leafTable fr s ≠ 0 →
    (∀ child ∈ fr, Q child) → Q s

/-- One finite search segment and its continuation at every cut. -/
private structure Segment (root : State) where
  frontier : List State
  checked : H4FourCases.publishedCount H4FourCases.leafTable frontier root ≠ 0
  continuation : ∀ Q : State → Prop, Gate Q → ∀ child ∈ frontier, Q child

private theorem Segment.close {s : State} (c : Segment s) (Q : State → Prop) (next : Gate Q) :
    Q s :=
  next s c.frontier c.checked (c.continuation Q next)

private def s1876_0 : State := (672405002262431117876785031994410721607680, 419788219440260757959203438804701935307355, [65983, 9343, 8191, 1123, 487, 383, 127], 65983, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_0 : Segment s1876_0 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_1 : State := (4524105296981485319243133229704789329024926957422124237175704277483520, 2824378156784041373656290229799973719496963016034761246341748868266285, [1568767, 1048573, 143743, 131071, 16381, 15583, 1031, 127, 73], 1568767, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_1 : Segment s1876_1 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_2 : State := (3162653324378290774454283003335984860814877342447828635316387840, 1974431368284275353487474512950630214580491282382619579461597305, [1149943, 524287, 131071, 16381, 15583, 1031, 383, 127, 73], 1149943, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_2 : Segment s1876_2 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_3 : State := (5245718482215517438423921936370681616546940028190720, 3274889410894540460283460161117939404285769476005105, [143743, 131071, 16381, 15583, 1031, 383, 127, 73], 143743, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_3 : Segment s1876_3 where
  frontier := [s1876_1, s1876_2]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1876_1.close Q next
    · exact c1876_2.close Q next

private def s1876_4 : State := (36493477864923178973897497887707880791872634880, 22782948810686714902871514864152963304548878735, [131071, 16381, 15583, 1123, 1031, 383, 127, 73], 131071, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_4 : Segment s1876_4 where
  frontier := [s1876_3]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_3.close Q next

private def s1876_5 : State := (2725483445284313642405807878558338824320673403371520, 1701510899225561023530678809320708729136291209838305, [131071, 65983, 18541, 15583, 8191, 1123, 383], 131071, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_5 : Segment s1876_5 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_6 : State := (278423140448937827864818556882536932311040, 173821431214278634502456797187424856028785, [16381, 15583, 1123, 1031, 383, 127, 73], 16381, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_6 : Segment s1876_6 where
  frontier := [s1876_4]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_4.close Q next

private def s1876_7 : State := (250995910069204672255504542243644407073403670758212351959278551040, 156695521658129840878089519699736683082788379037528719144713243605, [16777183, 4194271, 15583, 5503, 3061, 1123, 127, 73], 16777183, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_7 : Segment s1876_7 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_8 : State := (6803322655992031149680670072624467525196840960, 4247290497040486032491479357984288143284514155, [131071, 15583, 5503, 3061, 1123, 127, 73], 131071, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_8 : Segment s1876_8 where
  frontier := [s1876_7]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_7.close Q next

private def s1876_9 : State := (51905232665954827496953354435916652871680, 32404502117482021442511916121676710662805, [15583, 5503, 3061, 1123, 127, 73], 15583, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_9 : Segment s1876_9 where
  frontier := [s1876_8]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_8.close Q next

private def s1876_10 : State := (4883218859848262488325070418642433668460519749775114895360, 3048571179360695734174372208116092901176283373460848496755, [1566847, 524287, 131071, 1123, 487, 127, 73, 43], 1566847, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_10 : Segment s1876_10 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_11 : State := (3267972600243630518361048671701129427661343688794759495680, 2040179690330825414396188006474732939250047379074001667545, [1048573, 131071, 12241, 1123, 487, 127, 73, 43], 1048573, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_11 : Segment s1876_11 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_12 : State := (6780352772453770355223741972166977503342100480, 4232957953005530861759801099618071524286376435, [149503, 12241, 1123, 487, 127, 43], 149503, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_12 : Segment s1876_12 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_13 : State := (6519123427624643928866662872211914157751009280, 4069872009517361007216839056489839368544421235, [143743, 12241, 487, 127, 73, 43], 143743, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_13 : Segment s1876_13 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_14 : State := (5944418869000565790881088852310774797450608640, 3711082933843387327222322561607728625912119795, [131071, 12241, 1123, 487, 127, 73, 43], 131071, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_14 : Segment s1876_14 where
  frontier := [s1876_10, s1876_11]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1876_10.close Q next
    · exact c1876_11.close Q next

private def s1876_15 : State := (65873933579367967837585345345233886670823986943470413745676531793920, 41124810601161262815829820763969179471996105853199770087900297547685, [1149943, 524287, 131071, 100447, 15583, 6121, 127], 1149943, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_15 : Segment s1876_15 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_16 : State := (5397943856641068857583703861869191525585387520, 3369968922177205807101452782298288533250835595, [93497, 6121, 1123, 127, 73, 43], 93497, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_16 : Segment s1876_16 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_17 : State := (5799189977452802034338358954384441917067755520, 3620471975848784364267512622046869827902998845, [100447, 15583, 6121, 1123, 127], 100447, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_17 : Segment s1876_17 where
  frontier := [s1876_15]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_15.close Q next

private def s1876_18 : State := (45352316810612226798104010408865164165120, 28313531855585044191486465820873638149645, [12241, 1123, 487, 127, 73, 43], 12241, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_18 : Segment s1876_18 where
  frontier := [s1876_12, s1876_13, s1876_14]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact c1876_12.close Q next
    · exact c1876_13.close Q next
    · exact c1876_14.close Q next

private def s1876_19 : State := (57733254793055133345993538491402934026240, 36043604844831447074253214352313855345635, [15583, 6121, 1123, 127, 73, 43], 15583, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_19 : Segment s1876_19 where
  frontier := [s1876_16, s1876_17]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1876_16.close Q next
    · exact c1876_17.close Q next

private def s1876_20 : State := (6071366878142356053924471721369850967522017280, 3790396629957884124761763842169201647031412235, [131071, 9343, 8191, 3061, 1123, 487, 127, 43], 131071, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_20 : Segment s1876_20 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_21 : State := (1387768865542539432863086019858623076846098013328852918133063680, 866377369472439714657382225148895504454471068757182618553969055, [4194271, 1994623, 16381, 3061, 1123, 127, 73, 43], 4194271, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_21 : Segment s1876_21 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_22 : State := (181919522755477054029417429937051326044332747653120, 113571635808254613221180514827047086050334448645055, [143743, 16381, 15583, 3061, 127, 73, 43], 143743, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_22 : Segment s1876_22 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_23 : State := (31035273790142659142424865826415333438688609962484971822120960, 19375171326877799672423047047387984475494964210516242528471815, [1149943, 131071, 18541, 15583, 8191, 3061, 43], 1149943, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_23 : Segment s1876_23 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_24 : State := (13525746027240453191741050697133883682173400500925553365048906219520, 8444059486164093490817320873011480346011011415340747627028322446195, [524287, 524221, 131071, 18541, 15583, 3061, 1123, 43], 524287, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_24 : Segment s1876_24 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_25 : State := (25801561222612658743320674632376900782823690155936899567452160, 16107823773111137270001241600415626894021817926677389167981295, [524287, 262111, 131071, 18541, 15583, 3061, 1123, 43], 524287, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_25 : Segment s1876_25 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_26 : State := (26988508823162396727514440552248921198500631302467747840, 16848810181789705813612541706317603981671234322497934705, [143743, 131071, 18541, 15583, 8191, 3061, 43], 143743, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_26 : Segment s1876_26 where
  frontier := [s1876_23]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_23.close Q next

private def s1876_27 : State := (205905981622027562923541569154731149280552912158720, 128547200996327988751230567450600086835922777139855, [143743, 18541, 15583, 8191, 3061, 43], 143743, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_27 : Segment s1876_27 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_28 : State := (97431181020835627160727229313579135108132068392960, 60826402352150805780085000500146766710018447996135, [50221, 15583, 8191, 3061, 1123, 127], 50221, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_28 : Segment s1876_28 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_29 : State := (1432449226555734937969874006252303743325306880, 894284946024001090496445513524833117688671985, [18541, 15583, 8191, 3061, 1123, 43], 18541, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_29 : Segment s1876_29 where
  frontier := [s1876_24, s1876_25, s1876_26, s1876_27]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact c1876_24.close Q next
    · exact c1876_25.close Q next
    · exact c1876_26.close Q next
    · exact c1876_27.close Q next

private def s1876_30 : State := (1265579939026860627430831408177394020232724480, 790102027982264271798839003130914799679528385, [16381, 15583, 3061, 1123, 127, 73, 43], 16381, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_30 : Segment s1876_30 where
  frontier := [s1876_21, s1876_22]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1876_21.close Q next
    · exact c1876_22.close Q next

private def s1876_31 : State := (23221054212791835633215667516396686625090566091636155288287672762204491446333552545095525335040, 14496790214331822428996019810221563884566892621427540519969206391325198179458524424720815546705, [33554167, 9199543, 1048573, 18541, 16381, 3061, 487, 43], 33554167, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_31 : Segment s1876_31 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_32 : State := (75226205638732745201853543804664645446238444164276378311504574640205274934149120, 46963357598453553755109935226117158893287291525999072029143138821254552179194305, [4194271, 1149943, 1048573, 18541, 16381, 3061, 487, 43], 4194271, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_32 : Segment s1876_32 where
  frontier := [s1876_31]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_31.close Q next

private def s1876_33 : State := (11697632301364779162756111941460796113613667932859117679726947205120, 7302781234682249016329542513277489066292494561292505263705678334195, [786431, 524287, 143743, 131071, 18541, 16381, 3061, 487, 43], 786431, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_33 : Segment s1876_33 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_34 : State := (28370492270344352104090192834121010464183607674347192320, 17711631880119179293639674368939785075002020755749128435, [143743, 131071, 18541, 16381, 3061, 487, 43], 143743, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_34 : Segment s1876_34 where
  frontier := [s1876_32, s1876_33]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1876_32.close Q next
    · exact c1876_33.close Q next

private def s1876_35 : State := (46320853257311676436801694651564414730240, 28918651951674162284271607313358421367285, [9343, 8191, 3061, 1123, 487, 127, 43], 9343, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_35 : Segment s1876_35 where
  frontier := [s1876_20]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_20.close Q next

private def s1876_36 : State := (3799050693634800122799821605715312640, 2371957472905016678664236937492184265, [6277, 3061, 1123, 487, 127], 6277, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_36 : Segment s1876_36 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_37 : State := (3704649306535878679799380036665999360, 2313008075776900922431702133883966845, [6121, 1123, 487, 127, 73, 43], 6121, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_37 : Segment s1876_37 where
  frontier := [s1876_18, s1876_19]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1876_18.close Q next
    · exact c1876_19.close Q next

private def s1876_38 : State := (4957283096886951673459085472128040960, 3095221229976898457055721643300697995, [8191, 3061, 1123, 487, 127, 73, 43], 8191, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_38 : Segment s1876_38 where
  frontier := [s1876_28, s1876_29, s1876_30, s1876_34, s1876_35]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact c1876_28.close Q next
    · exact c1876_29.close Q next
    · exact c1876_30.close Q next
    · exact c1876_34.close Q next
    · exact c1876_35.close Q next

private def s1876_39 : State := (965569955457556143687073791281761896219279360, 602832862194548108540414373163070200167703255, [18541, 8191, 5843, 5503, 1531, 1123], 18541, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_39 : Segment s1876_39 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_40 : State := (63730119070788741180459472510769206085815086466837493605392723168547203333488640, 39786399622993763142526841125587880347838921450934368191290893790122511146317535, [2147483647, 100646911, 4194271, 1048447, 9343, 5503, 1531, 1123, 487, 127], 2147483647, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_40 : Segment s1876_40 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_41 : State := (70300403626607833603981543925111054345918288659344261120, 43888206849164561851198276985373150180243664252897077505, [1048447, 131071, 9343, 6143, 5503, 1531, 1123, 487, 127], 1048447, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_41 : Segment s1876_41 where
  frontier := [s1876_40]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_40.close Q next

private def s1876_42 : State := (67051874414952228058980077147470408018250107453440, 41860205474539544537013580071642295872126740076415, [131071, 9343, 8191, 6143, 5503, 1531, 1123, 487, 127], 131071, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_42 : Segment s1876_42 where
  frontier := [s1876_41]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_41.close Q next

private def s1876_43 : State := (1510477820361647303141273072926545187546159630330420101075456491520, 942984339151491023042273472831481774329666618877649096629155963685, [1048447, 524287, 131071, 24571, 15583, 5503, 1531, 1123, 127, 73], 1048447, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_43 : Segment s1876_43 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_44 : State := (1440679767009567764105871796146823864937659884257893668618240, 899410594099168601791290807099912322062695223390070357995355, [524287, 131071, 24571, 15583, 8191, 5503, 1531, 1123, 127, 73], 524287, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_44 : Segment s1876_44 where
  frontier := [s1876_43]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_43.close Q next

private def s1876_45 : State := (2747878583926330116473907081884048204303092735782420480, 1715492839035048745803902837758541260917579919757824165, [131071, 24571, 15583, 8191, 5503, 1531, 1123, 127, 73], 131071, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_45 : Segment s1876_45 where
  frontier := [s1876_44]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_44.close Q next

private def s1876_46 : State := (3013542626708270235156443020464634895930051896761384960, 1881347415991447474026217894178925898696704003217713445, [143743, 24571, 15583, 8191, 5503, 1531, 127, 73], 143743, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_46 : Segment s1876_46 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_47 : State := (4108400499991417390939015373402810352332065408674693120, 2564869308902666475184849641850814102877336589597863205, [195967, 24571, 15583, 8191, 5503, 1123, 127, 73], 195967, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_47 : Segment s1876_47 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_48 : State := (8893974702887366433427963420163402218790000988432407691936846161514927939126463341527040, 5552472495833492856032655947073904554844735785654423239442113836816989708872015819519785, [1048573, 524221, 149503, 143743, 131071, 48991, 15583, 6143, 5503, 127], 1048573, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_48 : Segment s1876_48 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_49 : State := (41799614398415039383638036926204728474809390858240, 26096109683041452480947545130407052024858529348415, [48991, 15583, 8191, 6143, 5503, 1123, 127, 73], 48991, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_49 : Segment s1876_49 where
  frontier := [s1876_48]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_48.close Q next

private def s1876_50 : State := (821537382054330804417378711131496717712802089855973924536320, 512883267241614374687829082109507990285221777566573102046585, [284407, 131071, 24571, 16381, 5503, 1531, 1123, 127], 284407, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_50 : Segment s1876_50 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_51 : State := (1015137201630941982685383534160702445306511360, 633784403981021569529995805979931583027588755, [18541, 8191, 6143, 5503, 1531, 1123, 487], 18541, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_51 : Segment s1876_51 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_52 : State := (896881546603283980172147182430192398824898560, 559949426763017870151063119451877420936029955, [16381, 6143, 5503, 1531, 1123, 487, 127, 73], 16381, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_52 : Segment s1876_52 where
  frontier := [s1876_50]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_50.close Q next

private def s1876_53 : State := (511565203971498321983185403041613830705643520, 319370459327689149674707449181300942787700865, [9343, 8191, 6143, 5503, 1531, 1123, 487, 127], 9343, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_53 : Segment s1876_53 where
  frontier := [s1876_42]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_42.close Q next

private def s1876_54 : State := (935679050785318131257110445569555482217021440, 584178402515523363590702045758258599749096335, [15583, 8191, 6737, 5503, 1531, 127, 73], 15583, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_54 : Segment s1876_54 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_55 : State := (6683104057462226161998401315788554240, 4173221807245740547378824010095439105, [6143, 5503, 1531, 1123, 487, 127, 73], 6143, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_55 : Segment s1876_55 where
  frontier := [s1876_45, s1876_46, s1876_47, s1876_49, s1876_51, s1876_52, s1876_53]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1876_45.close Q next
    · exact c1876_46.close Q next
    · exact c1876_47.close Q next
    · exact c1876_49.close Q next
    · exact c1876_51.close Q next
    · exact c1876_52.close Q next
    · exact c1876_53.close Q next

private def s1876_56 : State := (7329224469267656230394731130498580480, 4576753266386871897719540510501867695, [6737, 5503, 1531, 487, 127, 73], 6737, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_56 : Segment s1876_56 where
  frontier := [s1876_54]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_54.close Q next

private def s1876_57 : State := (783958687824486075949329779026418460776202240, 489450232030296433530581687917221017475965485, [12553, 8191, 6143, 1531, 1123, 487, 127], 12553, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_57 : Segment s1876_57 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_58 : State := (930541110238039176878013656938279886478555550454234477040388041661387417601421323796480, 580932699332512359962887338655913227014033928524148237481246279731453021898755732803565, [1048573, 786271, 195967, 143743, 131071, 16381, 15583, 9343, 127, 43], 1048573, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_58 : Segment s1876_58 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_59 : State := (76422082051565656224872438244790392345376938591253388328960, 47710740362966775638259731360361557958083601796522062434065, [131071, 24571, 16381, 15583, 9343, 1531, 1123, 127, 43], 131071, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_59 : Segment s1876_59 where
  frontier := [s1876_58]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_58.close Q next

private def s1876_60 : State := (7622915565542851716029426500821319680, 4760187767414412759566941361324563195, [6277, 6143, 1531, 1123, 487, 127], 6277, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_60 : Segment s1876_60 where
  frontier := [s1876_57]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_57.close Q next

private def s1876_61 : State := (1240708913662573521489164469534720, 774896266875209630403213635247365, [6277, 1531, 1123, 487, 127], 6277, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_61 : Segment s1876_61 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_62 : State := (1214226754626131206758430471618560, 758353953706294847788265311665535, [6143, 1531, 1123, 487, 127, 73, 43], 6143, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_62 : Segment s1876_62 where
  frontier := [s1876_59, s1876_60]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1876_59.close Q next
    · exact c1876_60.close Q next

private def s1876_63 : State := (1087744801019242539387760630824960, 679345890809985438284034512468735, [5503, 1531, 1123, 487, 127, 73], 5503, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_63 : Segment s1876_63 where
  frontier := [s1876_39, s1876_55, s1876_56]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact c1876_39.close Q next
    · exact c1876_55.close Q next
    · exact c1876_56.close Q next

private def s1876_64 : State := (605137096787957967951548519546880, 377880750821254847644453869283445, [3061, 1123, 487, 127, 73, 43], 3061, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_64 : Segment s1876_64 where
  frontier := [s1876_9, s1876_36, s1876_37, s1876_38]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact c1876_9.close Q next
    · exact c1876_36.close Q next
    · exact c1876_37.close Q next
    · exact c1876_38.close Q next

private def s1876_65 : State := (197628052510763542766671626240, 123450098275483452350360623745, [1531, 1123, 487, 127, 73, 43], 1531, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_65 : Segment s1876_65 where
  frontier := [s1876_61, s1876_62, s1876_63, s1876_64]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact c1876_61.close Q next
    · exact c1876_62.close Q next
    · exact c1876_63.close Q next
    · exact c1876_64.close Q next

private def s1876_66 : State := (241667199553309118483603529454985778684861985410133933424640, 150872417500111608750931899175034240465662724127872957070685, [391711, 131071, 9343, 8191, 1523, 487, 281, 43], 391711, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_66 : Segment s1876_66 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_67 : State := (7850313792786106624915397816937418728416854671360, 4901197357704428632779788580824924371668901062685, [15583, 12241, 8191, 1523, 281, 73, 43], 15583, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_67 : Segment s1876_67 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_68 : State := (384493083442422966827986086634413769390817280, 240060425175430867855660171184324919340229485, [9343, 8191, 6121, 1523, 487, 281, 43], 9343, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_68 : Segment s1876_68 where
  frontier := [s1876_66]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_66.close Q next

private def s1876_69 : State := (4998415191366133158113443396410408960, 3121501271507744408614966387014889495, [6091, 3061, 487, 281, 73, 43], 6091, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_69 : Segment s1876_69 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_70 : State := (4515968025817333700304726272791019520, 2820164422444117136858998526964855835, [5503, 3061, 1523, 487, 281, 73], 5503, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_70 : Segment s1876_70 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876_71 : State := (129000034275955315121848320, 80633637018604475735049395, [1123, 487, 383, 127, 73, 43], 1123, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_71 : Segment s1876_71 where
  frontier := [s1876_65]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1876_65.close Q next

private def s1876_72 : State := (118441312609240111393013760, 74027853754391108177057815, [1031, 487, 383, 281, 127, 73], 1031, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_72 : Segment s1876_72 where
  frontier := [s1876_0, s1876_5, s1876_6]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact c1876_0.close Q next
    · exact c1876_5.close Q next
    · exact c1876_6.close Q next

private def s1876_73 : State := (87453759891706361319260160, 54641315913764920778604265, [761, 487, 383, 281, 73, 43], 761, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876_73 : Segment s1876_73 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1876 : State := (114768713768643518791680, 71801992002319212586865, [487, 383, 281, 127, 73, 43], 487, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1876 : Segment s1876 where
  frontier := [s1876_67, s1876_68, s1876_69, s1876_70, s1876_71, s1876_72, s1876_73]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1876_67.close Q next
    · exact c1876_68.close Q next
    · exact c1876_69.close Q next
    · exact c1876_70.close Q next
    · exact c1876_71.close Q next
    · exact c1876_72.close Q next
    · exact c1876_73.close Q next

private def s1524_0 : State := (30951103548442997239746525162653713108556285214720, 19322973682392574052730556105452143907495571075315, [72031, 15607, 8191, 4111, 1531, 127, 73], 72031, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_0 : Segment s1524_0 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_1 : State := (429685466854217531649079925070159277939752960, 268259134017195013990234150649750023010864365, [15607, 8191, 4111, 2251, 1531, 127, 73], 15607, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_1 : Segment s1524_1 where
  frontier := [s1524_0]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1524_0.close Q next

private def s1524_2 : State := (510457965556823518185369039636781992027095040, 318689857359698388825074094137054858502238495, [18541, 8191, 4111, 2251, 1951, 1531], 18541, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_2 : Segment s1524_2 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_3 : State := (27630639545789698451436531257937147985920, 17251339030090811781681807289325110622545, [8221, 2251, 1951, 1531, 127, 73], 8221, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_3 : Segment s1524_3 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_4 : State := (2502450785959802040621615050769039360, 1562478373035030573514424072477265895, [3061, 2251, 1951, 257, 127, 73], 3061, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_4 : Segment s1524_4 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_5 : State := (229157214169033340870244539067894863851683840, 143068921068896551118744354958594795694636045, [8191, 6121, 4111, 1951, 563, 127, 73], 8191, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_5 : Segment s1524_5 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_6 : State := (3773133492310254089052459486594619582758939890887660019027804160, 2355553799344621085514296766085356624299331636205332742778204545, [144103, 131071, 32887, 8191, 3061, 1951, 127, 73], 144103, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_6 : Segment s1524_6 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_7 : State := (6074055342831922109563665276369760725487992176640, 3792181666435680511802743373187975276917373641695, [18013, 8191, 4111, 3061, 1951, 127, 73], 18013, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_7 : Segment s1524_7 where
  frontier := [s1524_6]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1524_6.close Q next

private def s1524_8 : State := (337185263841008221914270305116562713749749760, 210524713619923417076708120423470564421105515, [9007, 8191, 4111, 3061, 1951, 127, 73], 9007, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_8 : Segment s1524_8 where
  frontier := [s1524_7]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1524_7.close Q next

private def s1524_9 : State := (37431756643095939377694305630169040158720, 23373455492386301440735885469464923328645, [8191, 4111, 3061, 1951, 563, 127, 73], 8191, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_9 : Segment s1524_9 where
  frontier := [s1524_8]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1524_8.close Q next

private def s1524_10 : State := (5031167027690393725327820070348039927401657919693799347789496320, 3140938763166050085201240297218419766213547685150767637038501205, [524287, 131071, 15607, 9343, 9007, 8191, 6121, 257, 127], 524287, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_10 : Segment s1524_10 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_11 : State := (836773029123292741162676080476784667978534679052538984847926089482240, 522395118707949151201392885000213868234669971072340096898652308156785, [524287, 144103, 131071, 9343, 8191, 6121, 1951, 257, 127], 524287, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_11 : Segment s1524_11 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_12 : State := (11075458648425350131535805139005103672450590324959603589120, 6914439782110893554727298057168519936467699816557303708185, [131071, 18013, 9343, 8191, 6121, 1951, 257, 127], 131071, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_12 : Segment s1524_12 where
  frontier := [s1524_11]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1524_11.close Q next

private def s1524_13 : State := (73213116086705030834532518497843410694646560582533120, 45707110515392419507579999704313318729484991078862165, [15607, 9343, 9007, 8191, 6121, 257, 127], 15607, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_13 : Segment s1524_13 where
  frontier := [s1524_10]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1524_10.close Q next

private def s1524_14 : State := (77153340171330365656483269108952358989335381116190720, 48167158752268797567832911843201201585432155332481965, [16447, 9343, 9007, 8191, 6121, 1951, 127], 16447, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_14 : Segment s1524_14 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_15 : State := (113950899404499354707417751127452745870437661896867840, 71142322635209580696401417842938029651577258613671865, [18541, 12241, 9007, 8191, 1951, 257], 18541, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_15 : Segment s1524_15 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_16 : State := (110706045835004388722868264955772503727217346640609280, 69116372236019102372271114805287887822332191327763945, [18013, 12241, 8191, 1951, 257, 127, 73], 18013, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_16 : Segment s1524_16 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_17 : State := (4690742957887303359465179298939224160343833968640, 2928628853424259595539181117723670066603766968595, [9343, 9007, 8191, 6121, 1951, 257, 127], 9343, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_17 : Segment s1524_17 where
  frontier := [s1524_12, s1524_13, s1524_14]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact c1524_12.close Q next
    · exact c1524_13.close Q next
    · exact c1524_14.close Q next

private def s1524_18 : State := (8223860352751477272555497353940750234883635281920, 5134739296579556505889684885950063080491951911865, [16381, 9007, 6121, 1951, 257, 127, 73], 16381, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_18 : Segment s1524_18 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_19 : State := (7835307800375110320476510969375365014409948692480, 4892123570094447127002033576400868963875092698155, [15607, 9007, 8191, 6121, 257, 127, 73], 15607, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_19 : Segment s1524_19 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_20 : State := (23673447332685878373413451962029622581505548445731246718601780803172418191360, 14779216951622550319449840520856620084435380875820019963412401324615051380085, [16842751, 1048573, 24481, 16381, 9343, 1951, 563, 127], 16842751, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_20 : Segment s1524_20 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524_21 : State := (520730790173990159798532337804087939647406080, 325150311249501453929075287856519381215029085, [9343, 8191, 6121, 1951, 563, 257, 127], 9343, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_21 : Segment s1524_21 where
  frontier := [s1524_20]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1524_20.close Q next

private def s1524_22 : State := (502005881623213116381119359903598476064194560, 313457010962673616133916420606193949117389165, [9007, 8191, 6121, 1951, 257, 127, 73], 9007, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_22 : Segment s1524_22 where
  frontier := [s1524_15, s1524_16, s1524_17, s1524_18, s1524_19]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact c1524_15.close Q next
    · exact c1524_16.close Q next
    · exact c1524_17.close Q next
    · exact c1524_18.close Q next
    · exact c1524_19.close Q next

private def s1524_23 : State := (6802843566450225618421637362703400960, 4248747277364470075736023877224942045, [6121, 1951, 563, 257, 127, 73], 6121, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_23 : Segment s1524_23 where
  frontier := [s1524_21, s1524_22]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1524_21.close Q next
    · exact c1524_22.close Q next

private def s1524_24 : State := (817260217491770751346053249761280, 510447034640650301703503453929195, [2251, 1951, 1531, 257, 127, 73], 2251, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_24 : Segment s1524_24 where
  frontier := [s1524_1, s1524_2, s1524_3, s1524_4]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact c1524_1.close Q next
    · exact c1524_2.close Q next
    · exact c1524_3.close Q next
    · exact c1524_4.close Q next

private def s1524_25 : State := (1492261995704334515779294388551680, 932229124570285824212839937406895, [4111, 1951, 1531, 563, 127, 73], 4111, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524_25 : Segment s1524_25 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1524 : State := (362904181834711701308194160640, 226764564478298668015772302945, [1951, 1531, 563, 257, 127, 73], 1951, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1524 : Segment s1524 where
  frontier := [s1524_5, s1524_9, s1524_23, s1524_24, s1524_25]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact c1524_5.close Q next
    · exact c1524_9.close Q next
    · exact c1524_23.close Q next
    · exact c1524_24.close Q next
    · exact c1524_25.close Q next

private def s241_0 : State := (38741510714882863925312412182184268772638017454080, 24186135610887096998111658025897702265550170470135, [7995391, 131071, 6091, 6007, 5503, 383, 191, 73], 7995391, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c241_0 : Segment s241_0 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s241_1 : State := (4845479835745747541247810261483648177930240, 3025009735094518454208388060808746222110985, [131071, 6091, 6007, 5503, 383, 191, 73, 61], 131071, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c241_1 : Segment s241_1 where
  frontier := [s241_0]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c241_0.close Q next

private def s241_2 : State := (152228317914889782536468461360971098776267653120, 95036118499067547035521543871331894301714463995, [98047, 31231, 8191, 6007, 5503, 1523, 191, 73], 98047, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c241_2 : Segment s241_2 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s241_3 : State := (49711505209144652220615256293947473920, 31036196309743561891342394526281687035, [8191, 6007, 5503, 1523, 383, 191, 73, 61], 8191, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c241_3 : Segment s241_3 where
  frontier := [s241_2]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c241_2.close Q next

private def s241_4 : State := (4932651087734544399416609670092462740282369980152767168144980616151040, 3079429982454644660911156428510289454982433592198782996209256108008685, [1048573, 223087, 194911, 131071, 31231, 8191, 5503, 751, 383], 1048573, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c241_4 : Segment s241_4 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s241_5 : State := (10541977581411486628474945995288661986232201122660042670080, 6581328337417783184589558025992002201947509843993141093055, [262111, 194911, 131071, 31231, 5503, 751, 383, 191, 73], 262111, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c241_5 : Segment s241_5 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s241_6 : State := (30849591573463902467589384132544750565030488210145280, 19259360767327453488026838337787382315324368662452865, [149503, 131071, 31231, 8191, 6091, 5503, 751, 383, 191], 149503, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c241_6 : Segment s241_6 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s241_7 : State := (206346262129868782558255191383138582011387576320, 128822570565991675672239609491363934605488643455, [131071, 31231, 8191, 6091, 5503, 751, 383, 191, 73], 131071, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c241_7 : Segment s241_7 where
  frontier := [s241_4, s241_5, s241_6]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact c241_4.close Q next
    · exact c241_5.close Q next
    · exact c241_6.close Q next

private def s241_8 : State := (6153142037303720798375362418442240, 3842045748292398043656399261285505, [6091, 5503, 751, 383, 191, 73, 61], 6091, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c241_8 : Segment s241_8 where
  frontier := [s241_7]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c241_7.close Q next

private def s241 : State := (1010036447357800525012370718720, 630774215776128393310851955555, [5503, 1523, 751, 383, 191, 73, 61], 5503, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c241 : Segment s241 where
  frontier := [s241_1, s241_3, s241_8]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact c241_1.close Q next
    · exact c241_3.close Q next
    · exact c241_8.close Q next

private def s1043_0 : State := (589182170928434244488100375495768903775287279246191241587589120, 367823581169993170909947592824299181555981267361555189163310235, [6152191, 524287, 499711, 149503, 131071, 48991, 2063, 191, 127], 6152191, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1043_0 : Segment s1043_0 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1043_1 : State := (622685870197417954087577394799063139594476258752506419772129280, 388739820521391330935596559522441278774363019400925849915754395, [6152191, 528127, 524287, 149503, 131071, 48991, 191, 127, 61], 6152191, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1043_1 : Segment s1043_1 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1043_2 : State := (191646078486514179864975902199922421657435929313280, 119643979244126436397470116508917427718399145262235, [524287, 149503, 131071, 48991, 2063, 751, 191, 127, 61], 524287, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1043_2 : Segment s1043_2 where
  frontier := [s1043_1]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1043_1.close Q next

private def s1043_3 : State := (182662668557458827683805156784301058142243620126720, 114035657020032283193396344732537020224779472460955, [499711, 149503, 131071, 48991, 2063, 751, 191, 127], 499711, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1043_3 : Segment s1043_3 where
  frontier := [s1043_0]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1043_0.close Q next

private def s1043_4 : State := (2444990674397540468377812653268680048640, 1526412282687456240664427232890391188635, [131071, 48991, 2063, 751, 191, 127, 73, 61], 131071, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1043_4 : Segment s1043_4 where
  frontier := [s1043_2, s1043_3]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1043_2.close Q next
    · exact c1043_3.close Q next

private def s1043_5 : State := (11891644230359833028466906255851520, 7423946357359672995347012433174085, [31231, 2063, 1531, 751, 191, 127, 73], 31231, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1043_5 : Segment s1043_5 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1043 : State := (380751928482320473503679119360, 237710811608967788266370351035, [2063, 1531, 751, 191, 127, 73, 61], 2063, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1043 : Segment s1043 where
  frontier := [s1043_4, s1043_5]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1043_4.close Q next
    · exact c1043_5.close Q next

private def s1126_0 : State := (6046850169843059124233959039932676408813415301120, 3775025120268951381999183649061079144712224525265, [524287, 131071, 25111, 6121, 761, 191, 61, 47], 524287, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1126_0 : Segment s1126_0 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1126 : State := (3504031979539339612509421342556160, 2187661559845561162747023859153495, [6121, 761, 191, 73, 61, 47, 43], 6121, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1126 : Segment s1126 where
  frontier := [s1126_0]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1126_0.close Q next

private def s239_0 : State := (24062746499578711208864776663110211637995694331002880, 15022265953508378480705183970288513887063839855670545, [194911, 131071, 16381, 6277, 751, 383, 191, 61], 194911, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c239_0 : Segment s239_0 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s239_1 : State := (7018427636299556535646897758535680, 4382431612217223790665313131580795, [6277, 6091, 751, 383, 191, 61], 6277, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c239_1 : Segment s239_1 where
  frontier := [s239_0]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c239_0.close Q next

private def s239 : State := (1117940050382216714821105090560, 698172950807268406988260814335, [6091, 751, 383, 191, 73, 61, 43], 6091, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c239 : Segment s239 where
  frontier := [s239_1]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c239_1.close Q next

end SixWindows

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  let Q := H4FourCases.Leads (fun _ => False)
  have next : SixWindows.Gate Q :=
    fun s fr checked children => H4FourCases.step (Q := fun _ => False) s fr checked children
  intro p hp high rem3 large T ok balance W hm window
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · refine SixWindows.c1876.close Q next p hp high rem3 large T ok balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 487)) SixWindows.s1876
    change T.filter (· ≤ 487) = {5,11,19,31,37,43,47,61,73,127,281,383,487} at window
    rw [window]
    unfold H4FourCases.MatchesPrefix
    decide +kernel
  · refine SixWindows.c1524.close Q next p hp high rem3 large T ok balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 1951)) SixWindows.s1524
    change T.filter (· ≤ 1951) = {5,11,19,31,37,43,47,61,73,127,257,383,563,1531,1951} at window
    rw [window]
    unfold H4FourCases.MatchesPrefix
    decide +kernel
  · refine SixWindows.c241.close Q next p hp high rem3 large T ok balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 5503)) SixWindows.s241
    change T.filter (· ≤ 5503) = {5,11,19,31,37,43,47,61,73,127,191,383,751,1523,5503} at window
    rw [window]
    unfold H4FourCases.MatchesPrefix
    decide +kernel
  · refine SixWindows.c1043.close Q next p hp high rem3 large T ok balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 2063)) SixWindows.s1043
    change T.filter (· ≤ 2063) = {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,2063} at window
    rw [window]
    unfold H4FourCases.MatchesPrefix
    decide +kernel
  · refine SixWindows.c1126.close Q next p hp high rem3 large T ok balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 6121)) SixWindows.s1126
    change T.filter (· ≤ 6121) = {5,11,19,31,37,43,47,61,73,127,191,383,761,1531,3061,6121} at window
    rw [window]
    unfold H4FourCases.MatchesPrefix
    decide +kernel
  · refine SixWindows.c239.close Q next p hp high rem3 large T ok balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 6091)) SixWindows.s239
    change T.filter (· ≤ 6091) = {5,11,19,31,37,43,47,61,73,127,191,383,751,1523,6091} at window
    rw [window]
    unfold H4FourCases.MatchesPrefix
    decide +kernel
