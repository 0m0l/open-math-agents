import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1.R1
-- Credit: @para1lel
-- H3 := ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →     ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →     (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →     ∀ st ∈ ([     (284313830078616018569259909120,177613072657511472635368106755,[6121, 1471, 127, 73, 43, 31],6121,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →       False

-- Certificates for the 6121 successor above 3061, using the profile split by @astandrik.
-- The 88-bit checker runs with a separate frontier at each checkpoint, keeping the
-- reduction of any one expression bounded. The kernel verifies every cut below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.lean#L321-L327 (via LTS Wiki)
-- See also @Topgrace's sibling certificates in https://github.com/lefttosolve2/open-math-agents/pull/273481.
namespace Successor6121

open private Profile267Arm1471.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1

private abbrev s0 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (3267457615668558658138917861185598109790328464430861781099203632614323774875736755121684480, 2039857706514728157481219775684699567758062839087845469207933807902104923406635275501870895, [65011447, 1048447, 524287, 131071, 24481, 12553, 6143, 1471, 127], 65011447, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover0 : Profile267Arm1471.Covers s0 := by
  refine Profile267Arm1471.of_check (st := s0) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s1 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (50259726804863024403623771942221593184485422697105004969266391860927690379634933760, 31376900540526780729572436307788989341493396371993465538583286846424213929688955785, [8126431, 1048447, 524287, 131071, 24481, 12553, 6143, 1471, 127], 8126431, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover1 : Profile267Arm1471.Covers s1 := by
  refine Profile267Arm1471.of_check (st := s1) (frontier := [s0]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover0

private abbrev s2 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (6798325631900444632363900658541928566508853986894278279304497036395967520463592121051818882980904960, 4244161227999490760312120352435116558356353390228372580825112564043553481888636926179741412531640915, [2080366303, 1048573, 131071, 24481, 12553, 8191, 6143, 1471, 127], 2080366303, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover2 : Profile267Arm1471.Covers s2 := by
  refine Profile267Arm1471.of_check (st := s2) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s3 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (3267850290993967489469537504363427992971786754576408616597405259836379045900751198213898240, 2040102852021387870130349997519218882654798216191051514462601139355002080077739524018689805, [65011447, 1048573, 131071, 24481, 12553, 8191, 6143, 1471, 127], 65011447, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover3 : Profile267Arm1471.Covers s3 := by
  refine Profile267Arm1471.of_check (st := s3) (frontier := [s2]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover2

private abbrev s4 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (74537534548407054884033016328021871193503214250054301650702428262368659534386298880, 46533418518676399252164577048539498894267433523358676901609176391435039186382032315, [12050431, 1048573, 253951, 131071, 24481, 12553, 8191, 6143, 127], 12050431, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover4 : Profile267Arm1471.Covers s4 := by
  refine Profile267Arm1471.of_check (st := s4) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s5 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (50265766899915342440450449655627236497974737535093951708280751719856771162838138880, 31380671345792193644456952289021022446320848945125794761384116544198779025449772315, [8126431, 1048573, 131071, 24481, 12553, 8191, 6143, 1471, 127], 8126431, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover5 : Profile267Arm1471.Covers s5 := by
  refine Profile267Arm1471.of_check (st := s5) (frontier := [s3]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover3

private abbrev s6 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (5420088592721641781110450551007480575827769149025304161137570717897623014392983861488284168355840, 3383734794976914524667245182757563016308651124083160283202417166558481567583900175040013020959945, [16777183, 8126431, 4194271, 1606783, 24481, 8191, 6143, 1471, 127], 16777183, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover6 : Profile267Arm1471.Covers s6 := by
  refine Profile267Arm1471.of_check (st := s6) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s7 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (323063071414227905059064176145858600336490864558992984826152631925454415615456316238069760, 201686707177057943795883086138928270396088015734415025645390955475569502197353404027363415, [8126431, 4194271, 1606783, 524287, 24481, 8191, 6143, 1471, 127], 8126431, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover7 : Profile267Arm1471.Covers s7 := by
  refine Profile267Arm1471.of_check (st := s7) (frontier := [s6]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover6

private abbrev s8 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (39754602193709109367932221194474844598034028286829076380157076552840707411992903680, 24818608215224856249426480842442182847068782806919178375524379087888582601310883465, [4194271, 1606783, 524287, 253951, 24481, 8191, 6143, 1471, 127], 4194271, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover8 : Profile267Arm1471.Covers s8 := by
  refine Profile267Arm1471.of_check (st := s8) (frontier := [s7]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover7

private abbrev s9 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (9276706212825758906566013191237898415938895290223734016232881171700415201280, 5791404670099888456464949771067607098823099661152975074794190658680915680535, [1572607, 524287, 253951, 131071, 24481, 12553, 8191, 1471, 127], 1572607, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover9 : Profile267Arm1471.Covers s9 := by
  refine Profile267Arm1471.of_check (st := s9) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s10 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (9478308081523828060729542860948179945896219483817233689221175105677625917440, 5917263861878466186239868821647953326589717928793627873717358532123599691415, [1606783, 524287, 253951, 131071, 24481, 8191, 6143, 1471, 127], 1606783, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover10 : Profile267Arm1471.Covers s10 := by
  refine Profile267Arm1471.of_check (st := s10) (frontier := [s8]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover8

private abbrev s11 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (5898931083159795007125751103414136527309345552244255412812907712348160, 3682677662060443872159382332056010878002641258211984987218161090902505, [524287, 253951, 131071, 24481, 12553, 8191, 6143, 1471, 127], 524287, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover11 : Profile267Arm1471.Covers s11 := by
  refine Profile267Arm1471.of_check (st := s11) (frontier := [s9, s10, s1, s4, s5]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact cover9
  · exact cover10
  · exact cover1
  · exact cover4
  · exact cover5

private abbrev s12 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (11796421997598115454923590646500291087693078471297044942956671648399360, 7364463255343516425991657103641952665256310416334147182542995232140905, [1048447, 253951, 131071, 24481, 12553, 6143, 1471, 127], 1048447, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover12 : Profile267Arm1471.Covers s12 := by
  refine Profile267Arm1471.of_check (st := s12) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s13 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (5714566984174778373163572763302320042597715806343005776745798974832640, 3567579717288739761072890317390246145619516596229022247343709144477115, [507901, 131071, 24481, 12553, 8191, 6143, 1471, 127], 507901, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover13 : Profile267Arm1471.Covers s13 := by
  refine Profile267Arm1471.of_check (st := s13) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s14 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (6384217496624230356145057619903688375218932678689975537556567234605786071040, 3985636599820526125843011132933957184336349986771548653697284789694316673765, [1048573, 262111, 131071, 24481, 12553, 6143, 1471, 127, 31], 1048573, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover14 : Profile267Arm1471.Covers s14 := by
  refine Profile267Arm1471.of_check (st := s14) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s15 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (6088475869728059589637982269161440561389975985185571583461507947560960, 3801010134554796018820827098288776446023643548681444833785806796183305, [524287, 262111, 131071, 24481, 12553, 6143, 1471, 127, 31], 524287, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover15 : Profile267Arm1471.Covers s15 := by
  refine Profile267Arm1471.of_check (st := s15) (frontier := [s14]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover14

private abbrev s16 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (11251318136519994749309065062359116606348696808327208352685752320, 7024163601348963205571342284008588574583465274195211758479918615, [253951, 131071, 24481, 12553, 8191, 6143, 1471, 127], 253951, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover16 : Profile267Arm1471.Covers s16 := by
  refine Profile267Arm1471.of_check (st := s16) (frontier := [s11, s12, s13]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact cover11
  · exact cover12
  · exact cover13

private abbrev s17 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (44304900676190755533758604233709979076158867850330804060160, 27659523299175680369722278250562465099895118641766371301865, [131071, 24481, 12553, 8191, 6143, 1471, 127, 31], 131071, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover17 : Profile267Arm1471.Covers s17 := by
  refine Profile267Arm1471.of_check (st := s17) (frontier := [s16, s15]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact cover16
  · exact cover15

private abbrev s18 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (6208204586793075856556316066388755063410561324423978377186157905383669104640, 3875752682622307565685278241389393501262514902877728879546208498484003430215, [1048573, 253951, 131071, 24571, 12553, 12241, 8191, 1471, 127], 1048573, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover18 : Profile267Arm1471.Covers s18 := by
  refine Profile267Arm1471.of_check (st := s18) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s19 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (6207458589106755265393531088099797886198471638119647522830122512654039777280, 3875286959360302525737390640756519048476529495206767874600608313975334043885, [1048447, 524287, 253951, 131071, 24571, 12553, 12241, 1471, 127], 1048447, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover19 : Profile267Arm1471.Covers s19 := by
  refine Profile267Arm1471.of_check (st := s19) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s20 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (5920616558099929863372843563152200095949891304213129809804704203407360, 3696216365119364665774608197416291952265140245722261473017337370391955, [524287, 253951, 131071, 24571, 12553, 12241, 8191, 1471, 127], 524287, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover20 : Profile267Arm1471.Covers s20 := by
  refine Profile267Arm1471.of_check (st := s20) (frontier := [s18, s19]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact cover18
  · exact cover19

private abbrev s21 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (8879118008366294962947640331433881137547899123280078891400841490595840, 5543200074804006155260891385807211106892721135836456464972076117766515, [786271, 253951, 131071, 12553, 12241, 8191, 1471, 127], 786271, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover21 : Profile267Arm1471.Covers s21 := by
  refine Profile267Arm1471.of_check (st := s21) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s22 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (80610957551163937699613417920822405324589151661879684002164150616197087488565575680, 50325025680036257644148743539313411338613855301710219220721743941565229969089329715, [16777183, 786271, 262111, 131071, 12553, 12241, 1471, 127, 31], 16777183, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover22 : Profile267Arm1471.Covers s22 := by
  refine Profile267Arm1471.of_check (st := s22) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s23 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (6407686967039073127652820677896962288860371447625605706594231275579338915840, 4000289077006255767251690149394234793363361607980218208814835364878030104615, [1048573, 262111, 131071, 24571, 12553, 12241, 1471, 127, 31], 1048573, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover23 : Profile267Arm1471.Covers s23 := by
  refine Profile267Arm1471.of_check (st := s23) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s24 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (6110858143573150896029103027441994831895861853932679721788096286556160, 3814983865697720394528268560600201219527263822337804052569382737184755, [524287, 262111, 131071, 24571, 12553, 12241, 1471, 127, 31], 524287, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover24 : Profile267Arm1471.Covers s24 := by
  refine Profile267Arm1471.of_check (st := s24) (frontier := [s23, s22]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact cover23
  · exact cover22

private abbrev s25 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (7501097888436989724845152154111927469932016245292121712507613702989739795110952960, 4682900346733145930907417910955111497430455159600428671200401331023101377596900185, [1048447, 783421, 524287, 131071, 24571, 12553, 1471, 127, 31], 1048447, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover25 : Profile267Arm1471.Covers s25 := by
  refine Profile267Arm1471.of_check (st := s25) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s26 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (7501999352633538395552073707847943088123105773859019457875792152780837405306388480, 4683463127153795116214156672816016573269936065502309885999595997580122295939531915, [1048573, 783421, 131071, 24571, 12553, 8191, 1471, 127, 31], 1048573, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover26 : Profile267Arm1471.Covers s26 := by
  refine Profile267Arm1471.of_check (st := s26) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s27 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (9574785860541304335141408020341434718366367354110711356724235090397946183680, 5977501683938962487484274624952754007654192521773642359855558289888963121485, [1048447, 524287, 391711, 131071, 24571, 12553, 1471, 127, 31], 1048447, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover27 : Profile267Arm1471.Covers s27 := by
  refine Profile267Arm1471.of_check (st := s27) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s28 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (7180504925508496789731398378336265183279819688006784542365742290506895851520, 4482759954992834138489354343744821480105593900585803146869598245928773626605, [786271, 524287, 391711, 131071, 12553, 8191, 1471, 127, 31], 786271, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover28 : Profile267Arm1471.Covers s28 := by
  refine Profile267Arm1471.of_check (st := s28) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s29 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (9132342148147837885275576872044617108684805878890237147406676430684160, 5701291227824546674733462564109348405455108862702303845454809150952755, [524287, 391711, 131071, 24571, 12553, 8191, 1471, 127, 31], 524287, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover29 : Profile267Arm1471.Covers s29 := by
  refine Profile267Arm1471.of_check (st := s29) (frontier := [s27, s28, s25, s26]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact cover27
  · exact cover28
  · exact cover25
  · exact cover26

private abbrev s30 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (17693912912036435902721430189586445648076811390349834473100435584450560, 11046265399073269011768596776367559216321486441198100596545203764594905, [758941, 524287, 131071, 24571, 12553, 8191, 1471, 127], 758941, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover30 : Profile267Arm1471.Covers s30 := by
  refine Profile267Arm1471.of_check (st := s30) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s31 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (17418560310645747919608262771691545693750011213093256277860024320, 10874370769873269172673483348069565725366276224095397836404124365, [391711, 131071, 24571, 12553, 8191, 1471, 127, 31], 391711, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover31 : Profile267Arm1471.Covers s31 := by
  refine Profile267Arm1471.of_check (st := s31) (frontier := [s29]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover29

private abbrev s32 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (11655536925455381195123868994602193511764262874474868243766968320, 7276518139297217734806067212424113547593710739228331147957860365, [262111, 131071, 24571, 12553, 12241, 1471, 127, 31], 262111, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover32 : Profile267Arm1471.Covers s32 := by
  refine Profile267Arm1471.of_check (st := s32) (frontier := [s24]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover24

private abbrev s33 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (23313919788384930472580816702180727444359135995042881370513735680, 14554840757151437347262299409792802360554359879355708278436932205, [524287, 131071, 24571, 12553, 12241, 8191, 1471, 127, 31], 524287, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover33 : Profile267Arm1471.Covers s33 := by
  refine Profile267Arm1471.of_check (st := s33) (frontier := [s30]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover30

private abbrev s34 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (11292679897498950697656333090118789855861456497598895663842590720, 7049986677372058940569970640920511003067289949440404726833465965, [253951, 131071, 24571, 12553, 12241, 8191, 1471, 127], 253951, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover34 : Profile267Arm1471.Covers s34 := by
  refine Profile267Arm1471.of_check (st := s34) (frontier := [s20, s21]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact cover20
  · exact cover21

private abbrev s35 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (22582602793069801065552496177041749929043259319295057222298501120, 14098305940998907012014370643867186940856256806904455778586007565, [262111, 253951, 24571, 12553, 12241, 1471, 127], 262111, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover35 : Profile267Arm1471.Covers s35 := by
  refine Profile267Arm1471.of_check (st := s35) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s36 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (86156310253135305005312599869680708739177371960440793333760, 53787540168092552437762515285002105752357805688828228416915, [253951, 24571, 12553, 12241, 8191, 1471, 127], 253951, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover36 : Profile267Arm1471.Covers s36 := by
  refine Profile267Arm1471.of_check (st := s36) (frontier := [s35]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover35

private abbrev s37 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (33223267194072242583481336158164111506938955713449966960640, 20741215612621330030489227584511977546893466998318108312955, [97927, 24571, 12553, 8191, 1471, 127, 31], 97927, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover37 : Profile267Arm1471.Covers s37 := by
  refine Profile267Arm1471.of_check (st := s37) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s38 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (44467773033876286454354890255319075478285095205388796559360, 27761208569259656156384383762696390260590783062245884941715, [131071, 24571, 12553, 12241, 8191, 1471, 127, 31], 131071, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover38 : Profile267Arm1471.Covers s38 := by
  refine Profile267Arm1471.of_check (st := s38) (frontier := [s31, s32, s33, s34]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact cover31
  · exact cover32
  · exact cover33
  · exact cover34

private abbrev s39 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (1658804335503415865880134080273729279507201067845296981853165836042240, 1035590116790107722121133331758508287205245395979235415036997664728185, [253951, 131071, 97927, 36857, 12553, 8191, 1471, 127], 253951, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover39 : Profile267Arm1471.Covers s39 := by
  refine Profile267Arm1471.of_check (st := s39) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s40 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (339262184401521960863913652460625270677834283488378880, 211802828766543752289861096372930627374406108614765165, [24571, 12553, 12241, 8191, 1471, 127, 31], 24571, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover40 : Profile267Arm1471.Covers s40 := by
  refine Profile267Arm1471.of_check (st := s40) (frontier := [s36, s37, s38]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact cover36
  · exact cover37
  · exact cover38

private abbrev s41 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (508893276602282941295870478690937906016751425232568320, 317708553166273374227642767043144525381078749143885055, [36857, 12553, 12241, 8191, 1471, 127, 31], 36857, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover41 : Profile267Arm1471.Covers s41 := by
  refine Profile267Arm1471.of_check (st := s41) (frontier := [s39]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover39

private abbrev s42 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (18016886583949630491839743451412033125296185016320, 11248686305159536795066901343991035964517151004355, [16381, 12241, 6277, 6143, 1471, 127, 31], 16381, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover42 : Profile267Arm1471.Covers s42 := by
  refine Profile267Arm1471.of_check (st := s42) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s43 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (1099797740443757202529590004359176725997813760, 686691063131648665836450848177219703590571455, [12241, 8191, 6277, 6143, 1471, 127, 31], 12241, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover43 : Profile267Arm1471.Covers s43 := by
  refine Profile267Arm1471.of_check (st := s43) (frontier := [s42, s40, s41, s17]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact cover42
  · exact cover40
  · exact cover41
  · exact cover17

private abbrev s44 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (86350710383548314284148972430857244508160, 53919744165753104819022681048372710857265, [7873, 6277, 6143, 6121, 1471], 7873, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover44 : Profile267Arm1471.Covers s44 := by
  refine Profile267Arm1471.of_check (st := s44) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s45 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (2234569583778422675175252486995148977919885489550784998695025459556473896960, 1395036002809589259902926697083380727398401456430148469170406700369143095295, [524287, 391711, 262111, 131071, 24571, 9343, 7873, 1471, 43], 524287, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover45 : Profile267Arm1471.Covers s45 := by
  refine Profile267Arm1471.of_check (st := s45) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s46 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (4262103240544171667433266614904687839355250338651247022047091406929920, 2660825087804178360140393900827944861113095416117791341708657091190785, [391711, 262111, 131071, 24571, 9343, 7873, 1471, 43], 391711, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover46 : Profile267Arm1471.Covers s46 := by
  refine Profile267Arm1471.of_check (st := s46) (frontier := [s45]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover45

private abbrev s47 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (41511668052801627741481054821227133425879415321018425671680, 25915841298715900314820252385448929955673312420760666627585, [131071, 24571, 12241, 9343, 8191, 7873, 1471, 43], 131071, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover47 : Profile267Arm1471.Covers s47 := by
  refine Profile267Arm1471.of_check (st := s47) (frontier := [s46]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover46

private abbrev s48 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (316708893225110074931953848428551738173518488472125440, 197723686389177623691131160862806646441038158103323135, [24571, 12241, 9343, 8191, 7873, 1471, 43], 24571, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover48 : Profile267Arm1471.Covers s48 := by
  refine Profile267Arm1471.of_check (st := s48) (frontier := [s47]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover47

private abbrev s49 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (315548881814143938404854880238800409163441300454768640, 196999453277988580260574740510454174088277039946581485, [24481, 9343, 8191, 7873, 6143, 1471, 43], 24481, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover49 : Profile267Arm1471.Covers s49 := by
  refine Profile267Arm1471.of_check (st := s49) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s50 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (553223649601809289271011627576201659130511064217681920, 345397414550650854463071264508375235549616417784967495, [24481, 16381, 7873, 6143, 1471, 73, 43], 24481, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover50 : Profile267Arm1471.Covers s50 := by
  refine Profile267Arm1471.of_check (st := s50) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s51 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (1379389520269854127543483863383905310689198080, 861290224635250907460630480755018436572975795, [12241, 8191, 7873, 6143, 1471, 73, 43], 12241, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover51 : Profile267Arm1471.Covers s51 := by
  refine Profile267Arm1471.of_check (st := s51) (frontier := [s50]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover50

private abbrev s52 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (172133979613629784779414755853623743601847515232495114185018195982082357560606720, 107462406792817559167058747762708586336964701751883479348187644000931752425342035, [1048573, 131071, 97927, 85303, 16381, 9343, 6143, 1471, 127], 1048573, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover52 : Profile267Arm1471.Covers s52 := by
  refine Profile267Arm1471.of_check (st := s52) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s53 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (756586551987969882145951629455050441342953354729793346014851139849829744640, 472333984297605130714909319497515606942978263905326914205113357442610854215, [1048447, 524287, 131071, 24571, 24481, 10663, 9343, 1471, 127], 1048447, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover53 : Profile267Arm1471.Covers s53 := by
  refine Profile267Arm1471.of_check (st := s53) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s54 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (427357540724667381146732593709241499024503178568663040, 266811275283016922560460873626695396710694535367763035, [24481, 10663, 9343, 8191, 6143, 1471, 127], 24481, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover54 : Profile267Arm1471.Covers s54 := by
  refine Profile267Arm1471.of_check (st := s54) (frontier := [s53]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover53

private abbrev s55 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (1425909960490386727540406187648166393974620160, 890344595491871000354620724130825045536029835, [10663, 9343, 8191, 6143, 6121, 1471, 127], 10663, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover55 : Profile267Arm1471.Covers s55 := by
  refine Profile267Arm1471.of_check (st := s55) (frontier := [s54, s52]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact cover54
  · exact cover52

private abbrev s56 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (133712486917703181502288652255079369277440, 83498508439639032200564636981227144850045, [9343, 8191, 6143, 6121, 1471, 127, 43, 31], 9343, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover56 : Profile267Arm1471.Covers s56 := by
  refine Profile267Arm1471.of_check (st := s56) (frontier := [s55]) ?_ (by decide +kernel)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact cover55

private abbrev s57 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (10966562151834939583966087430893731840, 6848690990188378612856939038279272305, [6277, 6143, 6121, 1471, 127, 31], 6277, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover57 : Profile267Arm1471.Covers s57 := by
  refine Profile267Arm1471.of_check (st := s57) (frontier := [s44, s43]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact cover44
  · exact cover43

private abbrev s58 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (13754493530351754425636981909980446720, 8590050050303187003189848820833632445, [7873, 6143, 6121, 1471, 73, 43], 7873, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover58 : Profile267Arm1471.Covers s58 := by
  refine Profile267Arm1471.of_check (st := s58) (frontier := [s51, s48, s49]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact cover51
  · exact cover48
  · exact cover49

private abbrev s59 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (1784922225233551364577813709455360, 1114877257071199513732205606101135, [6277, 6121, 1471, 127, 31], 6277, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover59 : Profile267Arm1471.Covers s59 := by
  refine Profile267Arm1471.of_check (st := s59) (frontier := []) ?_ (by decide +kernel)
  simp

private abbrev s60 : ℕ × ℕ × List ℕ × ℕ × ℕ :=
  (284313830078616018569259909120, 177613072657511472635368106755, [6121, 1471, 127, 73, 43, 31], 6121, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem cover60 : Profile267Arm1471.Covers s60 := by
  refine Profile267Arm1471.of_check (st := s60) (frontier := [s59, s57, s58, s56]) ?_ (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact cover59
  · exact cover57
  · exact cover58
  · exact cover56

end Successor6121

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro p hp high residue far T allowed balance st mem inv
  obtain rfl := List.mem_singleton.mp mem
  exact Successor6121.cover60 p hp high residue far T allowed balance inv

