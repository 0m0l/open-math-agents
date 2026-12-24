import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for Erdos49.erdos_49.variants.primes_maximal.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let n := i
  ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases452 (i : ℕ) (lo : 452 ≤ i) (hi : i ≤ 466) : Row i := by
  interval_cases i
  · exact ⟨204311, by norm_num⟩
  · exact ⟨205211, by norm_num⟩
  · exact ⟨206123, by norm_num⟩
  · exact ⟨207029, by norm_num⟩
  · exact ⟨207941, by norm_num⟩
  · exact ⟨208877, by norm_num⟩
  · exact ⟨209767, by norm_num⟩
  · exact ⟨210709, by norm_num⟩
  · exact ⟨211619, by norm_num⟩
  · exact ⟨212557, by norm_num⟩
  · exact ⟨213449, by norm_num⟩
  · exact ⟨214373, by norm_num⟩
  · exact ⟨215297, by norm_num⟩
  · exact ⟨216233, by norm_num⟩
  · exact ⟨217157, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases467 (i : ℕ) (lo : 467 ≤ i) (hi : i ≤ 481) : Row i := by
  interval_cases i
  · exact ⟨218107, by norm_num⟩
  · exact ⟨219031, by norm_num⟩
  · exact ⟨219971, by norm_num⟩
  · exact ⟨220901, by norm_num⟩
  · exact ⟨221849, by norm_num⟩
  · exact ⟨222787, by norm_num⟩
  · exact ⟨223747, by norm_num⟩
  · exact ⟨224677, by norm_num⟩
  · exact ⟨225629, by norm_num⟩
  · exact ⟨226601, by norm_num⟩
  · exact ⟨227531, by norm_num⟩
  · exact ⟨228509, by norm_num⟩
  · exact ⟨229459, by norm_num⟩
  · exact ⟨230431, by norm_num⟩
  · exact ⟨231367, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases482 (i : ℕ) (lo : 482 ≤ i) (hi : i ≤ 496) : Row i := by
  interval_cases i
  · exact ⟨232333, by norm_num⟩
  · exact ⟨233293, by norm_num⟩
  · exact ⟨234259, by norm_num⟩
  · exact ⟨235231, by norm_num⟩
  · exact ⟨236207, by norm_num⟩
  · exact ⟨237173, by norm_num⟩
  · exact ⟨238151, by norm_num⟩
  · exact ⟨239137, by norm_num⟩
  · exact ⟨240101, by norm_num⟩
  · exact ⟨241093, by norm_num⟩
  · exact ⟨242069, by norm_num⟩
  · exact ⟨243073, by norm_num⟩
  · exact ⟨244043, by norm_num⟩
  · exact ⟨245029, by norm_num⟩
  · exact ⟨246017, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases497 (i : ℕ) (lo : 497 ≤ i) (hi : i ≤ 511) : Row i := by
  interval_cases i
  · exact ⟨247031, by norm_num⟩
  · exact ⟨248021, by norm_num⟩
  · exact ⟨249017, by norm_num⟩
  · exact ⟨250007, by norm_num⟩
  · exact ⟨251003, by norm_num⟩
  · exact ⟨252013, by norm_num⟩
  · exact ⟨253013, by norm_num⟩
  · exact ⟨254021, by norm_num⟩
  · exact ⟨255043, by norm_num⟩
  · exact ⟨256049, by norm_num⟩
  · exact ⟨257053, by norm_num⟩
  · exact ⟨258067, by norm_num⟩
  · exact ⟨259099, by norm_num⟩
  · exact ⟨260111, by norm_num⟩
  · exact ⟨261127, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases512 (i : ℕ) (lo : 512 ≤ i) (hi : i ≤ 526) : Row i := by
  interval_cases i
  · exact ⟨262147, by norm_num⟩
  · exact ⟨263171, by norm_num⟩
  · exact ⟨264211, by norm_num⟩
  · exact ⟨265231, by norm_num⟩
  · exact ⟨266261, by norm_num⟩
  · exact ⟨267299, by norm_num⟩
  · exact ⟨268343, by norm_num⟩
  · exact ⟨269377, by norm_num⟩
  · exact ⟨270407, by norm_num⟩
  · exact ⟨271451, by norm_num⟩
  · exact ⟨272507, by norm_num⟩
  · exact ⟨273551, by norm_num⟩
  · exact ⟨274579, by norm_num⟩
  · exact ⟨275641, by norm_num⟩
  · exact ⟨276707, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases527 (i : ℕ) (lo : 527 ≤ i) (hi : i ≤ 541) : Row i := by
  interval_cases i
  · exact ⟨277741, by norm_num⟩
  · exact ⟨278801, by norm_num⟩
  · exact ⟨279847, by norm_num⟩
  · exact ⟨280909, by norm_num⟩
  · exact ⟨281971, by norm_num⟩
  · exact ⟨283027, by norm_num⟩
  · exact ⟨284093, by norm_num⟩
  · exact ⟨285161, by norm_num⟩
  · exact ⟨286243, by norm_num⟩
  · exact ⟨287297, by norm_num⟩
  · exact ⟨288383, by norm_num⟩
  · exact ⟨289453, by norm_num⟩
  · exact ⟨290527, by norm_num⟩
  · exact ⟨291619, by norm_num⟩
  · exact ⟨292693, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases542 (i : ℕ) (lo : 542 ≤ i) (hi : i ≤ 556) : Row i := by
  interval_cases i
  · exact ⟨293767, by norm_num⟩
  · exact ⟨294859, by norm_num⟩
  · exact ⟨295937, by norm_num⟩
  · exact ⟨297049, by norm_num⟩
  · exact ⟨298153, by norm_num⟩
  · exact ⟨299213, by norm_num⟩
  · exact ⟨300317, by norm_num⟩
  · exact ⟨301403, by norm_num⟩
  · exact ⟨302507, by norm_num⟩
  · exact ⟨303613, by norm_num⟩
  · exact ⟨304709, by norm_num⟩
  · exact ⟨305821, by norm_num⟩
  · exact ⟨306919, by norm_num⟩
  · exact ⟨308027, by norm_num⟩
  · exact ⟨309137, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases557 (i : ℕ) (lo : 557 ≤ i) (hi : i ≤ 571) : Row i := by
  interval_cases i
  · exact ⟨310273, by norm_num⟩
  · exact ⟨311371, by norm_num⟩
  · exact ⟨312509, by norm_num⟩
  · exact ⟨313603, by norm_num⟩
  · exact ⟨314723, by norm_num⟩
  · exact ⟨315851, by norm_num⟩
  · exact ⟨316991, by norm_num⟩
  · exact ⟨318103, by norm_num⟩
  · exact ⟨319237, by norm_num⟩
  · exact ⟨320377, by norm_num⟩
  · exact ⟨321509, by norm_num⟩
  · exact ⟨322627, by norm_num⟩
  · exact ⟨323767, by norm_num⟩
  · exact ⟨324901, by norm_num⟩
  · exact ⟨326057, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases572 (i : ℕ) (lo : 572 ≤ i) (hi : i ≤ 586) : Row i := by
  interval_cases i
  · exact ⟨327193, by norm_num⟩
  · exact ⟨328331, by norm_num⟩
  · exact ⟨329489, by norm_num⟩
  · exact ⟨330641, by norm_num⟩
  · exact ⟨331777, by norm_num⟩
  · exact ⟨332933, by norm_num⟩
  · exact ⟨334093, by norm_num⟩
  · exact ⟨335249, by norm_num⟩
  · exact ⟨336403, by norm_num⟩
  · exact ⟨337583, by norm_num⟩
  · exact ⟨338731, by norm_num⟩
  · exact ⟨339907, by norm_num⟩
  · exact ⟨341057, by norm_num⟩
  · exact ⟨342233, by norm_num⟩
  · exact ⟨343411, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases587 (i : ℕ) (lo : 587 ≤ i) (hi : i ≤ 601) : Row i := by
  interval_cases i
  · exact ⟨344587, by norm_num⟩
  · exact ⟨345749, by norm_num⟩
  · exact ⟨346933, by norm_num⟩
  · exact ⟨348149, by norm_num⟩
  · exact ⟨349291, by norm_num⟩
  · exact ⟨350503, by norm_num⟩
  · exact ⟨351653, by norm_num⟩
  · exact ⟨352837, by norm_num⟩
  · exact ⟨354031, by norm_num⟩
  · exact ⟨355261, by norm_num⟩
  · exact ⟨356441, by norm_num⟩
  · exact ⟨357611, by norm_num⟩
  · exact ⟨358811, by norm_num⟩
  · exact ⟨360007, by norm_num⟩
  · exact ⟨361211, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases602 (i : ℕ) (lo : 602 ≤ i) (hi : i ≤ 616) : Row i := by
  interval_cases i
  · exact ⟨362407, by norm_num⟩
  · exact ⟨363611, by norm_num⟩
  · exact ⟨364829, by norm_num⟩
  · exact ⟨366029, by norm_num⟩
  · exact ⟨367243, by norm_num⟩
  · exact ⟨368453, by norm_num⟩
  · exact ⟨369673, by norm_num⟩
  · exact ⟨370883, by norm_num⟩
  · exact ⟨372107, by norm_num⟩
  · exact ⟨373327, by norm_num⟩
  · exact ⟨374557, by norm_num⟩
  · exact ⟨375773, by norm_num⟩
  · exact ⟨377011, by norm_num⟩
  · exact ⟨378229, by norm_num⟩
  · exact ⟨379459, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases617 (i : ℕ) (lo : 617 ≤ i) (hi : i ≤ 631) : Row i := by
  interval_cases i
  · exact ⟨380707, by norm_num⟩
  · exact ⟨381937, by norm_num⟩
  · exact ⟨383171, by norm_num⟩
  · exact ⟨384403, by norm_num⟩
  · exact ⟨385657, by norm_num⟩
  · exact ⟨386887, by norm_num⟩
  · exact ⟨388133, by norm_num⟩
  · exact ⟨389381, by norm_num⟩
  · exact ⟨390647, by norm_num⟩
  · exact ⟨391879, by norm_num⟩
  · exact ⟨393137, by norm_num⟩
  · exact ⟨394393, by norm_num⟩
  · exact ⟨395657, by norm_num⟩
  · exact ⟨396919, by norm_num⟩
  · exact ⟨398171, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases632 (i : ℕ) (lo : 632 ≤ i) (hi : i ≤ 646) : Row i := by
  interval_cases i
  · exact ⟨399433, by norm_num⟩
  · exact ⟨400703, by norm_num⟩
  · exact ⟨401957, by norm_num⟩
  · exact ⟨403241, by norm_num⟩
  · exact ⟨404497, by norm_num⟩
  · exact ⟨405781, by norm_num⟩
  · exact ⟨407047, by norm_num⟩
  · exact ⟨408337, by norm_num⟩
  · exact ⟨409609, by norm_num⟩
  · exact ⟨410899, by norm_num⟩
  · exact ⟨412171, by norm_num⟩
  · exact ⟨413461, by norm_num⟩
  · exact ⟨414737, by norm_num⟩
  · exact ⟨416071, by norm_num⟩
  · exact ⟨417317, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases647 (i : ℕ) (lo : 647 ≤ i) (hi : i ≤ 661) : Row i := by
  interval_cases i
  · exact ⟨418631, by norm_num⟩
  · exact ⟨419921, by norm_num⟩
  · exact ⟨421207, by norm_num⟩
  · exact ⟨422537, by norm_num⟩
  · exact ⟨423803, by norm_num⟩
  · exact ⟨425107, by norm_num⟩
  · exact ⟨426421, by norm_num⟩
  · exact ⟨427717, by norm_num⟩
  · exact ⟨429043, by norm_num⟩
  · exact ⟨430343, by norm_num⟩
  · exact ⟨431657, by norm_num⟩
  · exact ⟨432979, by norm_num⟩
  · exact ⟨434293, by norm_num⟩
  · exact ⟨435619, by norm_num⟩
  · exact ⟨436957, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases662 (i : ℕ) (lo : 662 ≤ i) (hi : i ≤ 676) : Row i := by
  interval_cases i
  · exact ⟨438253, by norm_num⟩
  · exact ⟨439573, by norm_num⟩
  · exact ⟨440903, by norm_num⟩
  · exact ⟨442229, by norm_num⟩
  · exact ⟨443561, by norm_num⟩
  · exact ⟨444893, by norm_num⟩
  · exact ⟨446227, by norm_num⟩
  · exact ⟨447569, by norm_num⟩
  · exact ⟨448907, by norm_num⟩
  · exact ⟨450257, by norm_num⟩
  · exact ⟨451601, by norm_num⟩
  · exact ⟨452953, by norm_num⟩
  · exact ⟨454277, by norm_num⟩
  · exact ⟨455627, by norm_num⟩
  · exact ⟨456979, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases677 (i : ℕ) (lo : 677 ≤ i) (hi : i ≤ 691) : Row i := by
  interval_cases i
  · exact ⟨458333, by norm_num⟩
  · exact ⟨459691, by norm_num⟩
  · exact ⟨461051, by norm_num⟩
  · exact ⟨462401, by norm_num⟩
  · exact ⟨463763, by norm_num⟩
  · exact ⟨465133, by norm_num⟩
  · exact ⟨466517, by norm_num⟩
  · exact ⟨467867, by norm_num⟩
  · exact ⟨469229, by norm_num⟩
  · exact ⟨470597, by norm_num⟩
  · exact ⟨471997, by norm_num⟩
  · exact ⟨473351, by norm_num⟩
  · exact ⟨474737, by norm_num⟩
  · exact ⟨476101, by norm_num⟩
  · exact ⟨477497, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases692 (i : ℕ) (lo : 692 ≤ i) (hi : i ≤ 706) : Row i := by
  interval_cases i
  · exact ⟨478871, by norm_num⟩
  · exact ⟨480287, by norm_num⟩
  · exact ⟨481639, by norm_num⟩
  · exact ⟨483031, by norm_num⟩
  · exact ⟨484417, by norm_num⟩
  · exact ⟨485819, by norm_num⟩
  · exact ⟨487211, by norm_num⟩
  · exact ⟨488603, by norm_num⟩
  · exact ⟨490001, by norm_num⟩
  · exact ⟨491417, by norm_num⟩
  · exact ⟨492839, by norm_num⟩
  · exact ⟨494213, by norm_num⟩
  · exact ⟨495617, by norm_num⟩
  · exact ⟨497041, by norm_num⟩
  · exact ⟨498439, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases707 (i : ℕ) (lo : 707 ≤ i) (hi : i ≤ 721) : Row i := by
  interval_cases i
  · exact ⟨499853, by norm_num⟩
  · exact ⟨501271, by norm_num⟩
  · exact ⟨502687, by norm_num⟩
  · exact ⟨504103, by norm_num⟩
  · exact ⟨505523, by norm_num⟩
  · exact ⟨506963, by norm_num⟩
  · exact ⟨508373, by norm_num⟩
  · exact ⟨509797, by norm_num⟩
  · exact ⟨511237, by norm_num⟩
  · exact ⟨512657, by norm_num⟩
  · exact ⟨514093, by norm_num⟩
  · exact ⟨515539, by norm_num⟩
  · exact ⟨516973, by norm_num⟩
  · exact ⟨518411, by norm_num⟩
  · exact ⟨519863, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases722 (i : ℕ) (lo : 722 ≤ i) (hi : i ≤ 736) : Row i := by
  interval_cases i
  · exact ⟨521299, by norm_num⟩
  · exact ⟨522737, by norm_num⟩
  · exact ⟨524189, by norm_num⟩
  · exact ⟨525641, by norm_num⟩
  · exact ⟨527081, by norm_num⟩
  · exact ⟨528559, by norm_num⟩
  · exact ⟨529987, by norm_num⟩
  · exact ⟨531457, by norm_num⟩
  · exact ⟨532907, by norm_num⟩
  · exact ⟨534367, by norm_num⟩
  · exact ⟨535849, by norm_num⟩
  · exact ⟨537307, by norm_num⟩
  · exact ⟨538763, by norm_num⟩
  · exact ⟨540233, by norm_num⟩
  · exact ⟨541699, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases737 (i : ℕ) (lo : 737 ≤ i) (hi : i ≤ 751) : Row i := by
  interval_cases i
  · exact ⟨543187, by norm_num⟩
  · exact ⟨544651, by norm_num⟩
  · exact ⟨546137, by norm_num⟩
  · exact ⟨547601, by norm_num⟩
  · exact ⟨549089, by norm_num⟩
  · exact ⟨550577, by norm_num⟩
  · exact ⟨552053, by norm_num⟩
  · exact ⟨553543, by norm_num⟩
  · exact ⟨555029, by norm_num⟩
  · exact ⟨556519, by norm_num⟩
  · exact ⟨558017, by norm_num⟩
  · exact ⟨559511, by norm_num⟩
  · exact ⟨561019, by norm_num⟩
  · exact ⟨562501, by norm_num⟩
  · exact ⟨564013, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 452 ≤ i) (hi : i ≤ 751) : Row i := by
  by_cases hb452 : i ≤ 466
  · exact cases452 i (by omega) hb452
  by_cases hb467 : i ≤ 481
  · exact cases467 i (by omega) hb467
  by_cases hb482 : i ≤ 496
  · exact cases482 i (by omega) hb482
  by_cases hb497 : i ≤ 511
  · exact cases497 i (by omega) hb497
  by_cases hb512 : i ≤ 526
  · exact cases512 i (by omega) hb512
  by_cases hb527 : i ≤ 541
  · exact cases527 i (by omega) hb527
  by_cases hb542 : i ≤ 556
  · exact cases542 i (by omega) hb542
  by_cases hb557 : i ≤ 571
  · exact cases557 i (by omega) hb557
  by_cases hb572 : i ≤ 586
  · exact cases572 i (by omega) hb572
  by_cases hb587 : i ≤ 601
  · exact cases587 i (by omega) hb587
  by_cases hb602 : i ≤ 616
  · exact cases602 i (by omega) hb602
  by_cases hb617 : i ≤ 631
  · exact cases617 i (by omega) hb617
  by_cases hb632 : i ≤ 646
  · exact cases632 i (by omega) hb632
  by_cases hb647 : i ≤ 661
  · exact cases647 i (by omega) hb647
  by_cases hb662 : i ≤ 676
  · exact cases662 i (by omega) hb662
  by_cases hb677 : i ≤ 691
  · exact cases677 i (by omega) hb677
  by_cases hb692 : i ≤ 706
  · exact cases692 i (by omega) hb692
  by_cases hb707 : i ≤ 721
  · exact cases707 i (by omega) hb707
  by_cases hb722 : i ≤ 736
  · exact cases722 i (by omega) hb722
  exact cases737 i (by omega) hi

theorem OMA.solution : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  exact allCases n (by omega) hu
