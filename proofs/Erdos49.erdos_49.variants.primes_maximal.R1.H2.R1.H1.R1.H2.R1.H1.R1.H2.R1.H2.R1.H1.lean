import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Explicit witnesses for Erdos49.erdos_49.variants.primes_maximal.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let n := i
  ∃ r : ℕ, r.Prime ∧ n * (n - 1) < r ∧ r < n * n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases452 (i : ℕ) (lo : 452 ≤ i) (hi : i ≤ 466) : Row i := by
  interval_cases i
  · exact ⟨203857, by norm_num⟩
  · exact ⟨204781, by norm_num⟩
  · exact ⟨205663, by norm_num⟩
  · exact ⟨206593, by norm_num⟩
  · exact ⟨207481, by norm_num⟩
  · exact ⟨208393, by norm_num⟩
  · exact ⟨209311, by norm_num⟩
  · exact ⟨210229, by norm_num⟩
  · exact ⟨211151, by norm_num⟩
  · exact ⟨212081, by norm_num⟩
  · exact ⟨212987, by norm_num⟩
  · exact ⟨213919, by norm_num⟩
  · exact ⟨214849, by norm_num⟩
  · exact ⟨215767, by norm_num⟩
  · exact ⟨216703, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases467 (i : ℕ) (lo : 467 ≤ i) (hi : i ≤ 481) : Row i := by
  interval_cases i
  · exact ⟨217643, by norm_num⟩
  · exact ⟨218579, by norm_num⟩
  · exact ⟨219503, by norm_num⟩
  · exact ⟨220447, by norm_num⟩
  · exact ⟨221393, by norm_num⟩
  · exact ⟨222317, by norm_num⟩
  · exact ⟨223259, by norm_num⟩
  · exact ⟨224209, by norm_num⟩
  · exact ⟨225157, by norm_num⟩
  · exact ⟨226103, by norm_num⟩
  · exact ⟨227053, by norm_num⟩
  · exact ⟨228013, by norm_num⟩
  · exact ⟨228983, by norm_num⟩
  · exact ⟨229937, by norm_num⟩
  · exact ⟨230891, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases482 (i : ℕ) (lo : 482 ≤ i) (hi : i ≤ 496) : Row i := by
  interval_cases i
  · exact ⟨231859, by norm_num⟩
  · exact ⟨232811, by norm_num⟩
  · exact ⟨233777, by norm_num⟩
  · exact ⟨234743, by norm_num⟩
  · exact ⟨235723, by norm_num⟩
  · exact ⟨236699, by norm_num⟩
  · exact ⟨237673, by norm_num⟩
  · exact ⟨238639, by norm_num⟩
  · exact ⟨239611, by norm_num⟩
  · exact ⟨240599, by norm_num⟩
  · exact ⟨241589, by norm_num⟩
  · exact ⟨242591, by norm_num⟩
  · exact ⟨243553, by norm_num⟩
  · exact ⟨244547, by norm_num⟩
  · exact ⟨245521, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases497 (i : ℕ) (lo : 497 ≤ i) (hi : i ≤ 511) : Row i := by
  interval_cases i
  · exact ⟨246523, by norm_num⟩
  · exact ⟨247519, by norm_num⟩
  · exact ⟨248509, by norm_num⟩
  · exact ⟨249503, by norm_num⟩
  · exact ⟨250501, by norm_num⟩
  · exact ⟨251513, by norm_num⟩
  · exact ⟨252509, by norm_num⟩
  · exact ⟨253531, by norm_num⟩
  · exact ⟨254537, by norm_num⟩
  · exact ⟨255551, by norm_num⟩
  · exact ⟨256561, by norm_num⟩
  · exact ⟨257561, by norm_num⟩
  · exact ⟨258581, by norm_num⟩
  · exact ⟨259603, by norm_num⟩
  · exact ⟨260629, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases512 (i : ℕ) (lo : 512 ≤ i) (hi : i ≤ 526) : Row i := by
  interval_cases i
  · exact ⟨261637, by norm_num⟩
  · exact ⟨262657, by norm_num⟩
  · exact ⟨263723, by norm_num⟩
  · exact ⟨264731, by norm_num⟩
  · exact ⟨265747, by norm_num⟩
  · exact ⟨266797, by norm_num⟩
  · exact ⟨267811, by norm_num⟩
  · exact ⟨268843, by norm_num⟩
  · exact ⟨269887, by norm_num⟩
  · exact ⟨270923, by norm_num⟩
  · exact ⟨271967, by norm_num⟩
  · exact ⟨273029, by norm_num⟩
  · exact ⟨274061, by norm_num⟩
  · exact ⟨275129, by norm_num⟩
  · exact ⟨276151, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases527 (i : ℕ) (lo : 527 ≤ i) (hi : i ≤ 541) : Row i := by
  interval_cases i
  · exact ⟨277213, by norm_num⟩
  · exact ⟨278261, by norm_num⟩
  · exact ⟨279317, by norm_num⟩
  · exact ⟨280373, by norm_num⟩
  · exact ⟨281431, by norm_num⟩
  · exact ⟨282493, by norm_num⟩
  · exact ⟨283571, by norm_num⟩
  · exact ⟨284623, by norm_num⟩
  · exact ⟨285697, by norm_num⟩
  · exact ⟨286763, by norm_num⟩
  · exact ⟨287849, by norm_num⟩
  · exact ⟨288907, by norm_num⟩
  · exact ⟨289987, by norm_num⟩
  · exact ⟨291077, by norm_num⟩
  · exact ⟨292141, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases542 (i : ℕ) (lo : 542 ≤ i) (hi : i ≤ 556) : Row i := by
  interval_cases i
  · exact ⟨293257, by norm_num⟩
  · exact ⟨294311, by norm_num⟩
  · exact ⟨295411, by norm_num⟩
  · exact ⟨296489, by norm_num⟩
  · exact ⟨297581, by norm_num⟩
  · exact ⟨298667, by norm_num⟩
  · exact ⟨299771, by norm_num⟩
  · exact ⟨300857, by norm_num⟩
  · exact ⟨301979, by norm_num⟩
  · exact ⟨303053, by norm_num⟩
  · exact ⟨304153, by norm_num⟩
  · exact ⟨305267, by norm_num⟩
  · exact ⟨306367, by norm_num⟩
  · exact ⟨307471, by norm_num⟩
  · exact ⟨308587, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases557 (i : ℕ) (lo : 557 ≤ i) (hi : i ≤ 571) : Row i := by
  interval_cases i
  · exact ⟨309707, by norm_num⟩
  · exact ⟨310819, by norm_num⟩
  · exact ⟨311951, by norm_num⟩
  · exact ⟨313081, by norm_num⟩
  · exact ⟨314161, by norm_num⟩
  · exact ⟨315313, by norm_num⟩
  · exact ⟨316423, by norm_num⟩
  · exact ⟨317539, by norm_num⟩
  · exact ⟨318671, by norm_num⟩
  · exact ⟨319811, by norm_num⟩
  · exact ⟨320923, by norm_num⟩
  · exact ⟨322057, by norm_num⟩
  · exact ⟨323201, by norm_num⟩
  · exact ⟨324341, by norm_num⟩
  · exact ⟨325477, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases572 (i : ℕ) (lo : 572 ≤ i) (hi : i ≤ 586) : Row i := by
  interval_cases i
  · exact ⟨326617, by norm_num⟩
  · exact ⟨327757, by norm_num⟩
  · exact ⟨328919, by norm_num⟩
  · exact ⟨330053, by norm_num⟩
  · exact ⟨331207, by norm_num⟩
  · exact ⟨332393, by norm_num⟩
  · exact ⟨333517, by norm_num⟩
  · exact ⟨334667, by norm_num⟩
  · exact ⟨335821, by norm_num⟩
  · exact ⟨336983, by norm_num⟩
  · exact ⟨338153, by norm_num⟩
  · exact ⟨339307, by norm_num⟩
  · exact ⟨340477, by norm_num⟩
  · exact ⟨341641, by norm_num⟩
  · exact ⟨342821, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases587 (i : ℕ) (lo : 587 ≤ i) (hi : i ≤ 601) : Row i := by
  interval_cases i
  · exact ⟨343997, by norm_num⟩
  · exact ⟨345181, by norm_num⟩
  · exact ⟨346337, by norm_num⟩
  · exact ⟨347513, by norm_num⟩
  · exact ⟨348709, by norm_num⟩
  · exact ⟨349903, by norm_num⟩
  · exact ⟨351059, by norm_num⟩
  · exact ⟨352249, by norm_num⟩
  · exact ⟨353443, by norm_num⟩
  · exact ⟨354643, by norm_num⟩
  · exact ⟨355819, by norm_num⟩
  · exact ⟨357031, by norm_num⟩
  · exact ⟨358213, by norm_num⟩
  · exact ⟨359407, by norm_num⟩
  · exact ⟨360611, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases602 (i : ℕ) (lo : 602 ≤ i) (hi : i ≤ 616) : Row i := by
  interval_cases i
  · exact ⟨361807, by norm_num⟩
  · exact ⟨363017, by norm_num⟩
  · exact ⟨364213, by norm_num⟩
  · exact ⟨365423, by norm_num⟩
  · exact ⟨366631, by norm_num⟩
  · exact ⟨367849, by norm_num⟩
  · exact ⟨369067, by norm_num⟩
  · exact ⟨370373, by norm_num⟩
  · exact ⟨371491, by norm_num⟩
  · exact ⟨372719, by norm_num⟩
  · exact ⟨373937, by norm_num⟩
  · exact ⟨375157, by norm_num⟩
  · exact ⟨376393, by norm_num⟩
  · exact ⟨377617, by norm_num⟩
  · exact ⟨378869, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases617 (i : ℕ) (lo : 617 ≤ i) (hi : i ≤ 631) : Row i := by
  interval_cases i
  · exact ⟨380117, by norm_num⟩
  · exact ⟨381319, by norm_num⟩
  · exact ⟨382549, by norm_num⟩
  · exact ⟨383791, by norm_num⟩
  · exact ⟨385027, by norm_num⟩
  · exact ⟨386263, by norm_num⟩
  · exact ⟨387509, by norm_num⟩
  · exact ⟨388757, by norm_num⟩
  · exact ⟨390001, by norm_num⟩
  · exact ⟨391273, by norm_num⟩
  · exact ⟨392503, by norm_num⟩
  · exact ⟨393761, by norm_num⟩
  · exact ⟨395023, by norm_num⟩
  · exact ⟨396293, by norm_num⟩
  · exact ⟨397541, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases632 (i : ℕ) (lo : 632 ≤ i) (hi : i ≤ 646) : Row i := by
  interval_cases i
  · exact ⟨398813, by norm_num⟩
  · exact ⟨400067, by norm_num⟩
  · exact ⟨401329, by norm_num⟩
  · exact ⟨402593, by norm_num⟩
  · exact ⟨403861, by norm_num⟩
  · exact ⟨405143, by norm_num⟩
  · exact ⟨406423, by norm_num⟩
  · exact ⟨407699, by norm_num⟩
  · exact ⟨408971, by norm_num⟩
  · exact ⟨410243, by norm_num⟩
  · exact ⟨411527, by norm_num⟩
  · exact ⟨412807, by norm_num⟩
  · exact ⟨414097, by norm_num⟩
  · exact ⟨415381, by norm_num⟩
  · exact ⟨416677, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases647 (i : ℕ) (lo : 647 ≤ i) (hi : i ≤ 661) : Row i := by
  interval_cases i
  · exact ⟨417983, by norm_num⟩
  · exact ⟨419261, by norm_num⟩
  · exact ⟨420557, by norm_num⟩
  · exact ⟨421891, by norm_num⟩
  · exact ⟨423173, by norm_num⟩
  · exact ⟨424471, by norm_num⟩
  · exact ⟨425779, by norm_num⟩
  · exact ⟨427067, by norm_num⟩
  · exact ⟨428401, by norm_num⟩
  · exact ⟨429683, by norm_num⟩
  · exact ⟨430999, by norm_num⟩
  · exact ⟨432317, by norm_num⟩
  · exact ⟨433627, by norm_num⟩
  · exact ⟨434947, by norm_num⟩
  · exact ⟨436273, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases662 (i : ℕ) (lo : 662 ≤ i) (hi : i ≤ 676) : Row i := by
  interval_cases i
  · exact ⟨437587, by norm_num⟩
  · exact ⟨438913, by norm_num⟩
  · exact ⟨440239, by norm_num⟩
  · exact ⟨441563, by norm_num⟩
  · exact ⟨442903, by norm_num⟩
  · exact ⟨444253, by norm_num⟩
  · exact ⟨445567, by norm_num⟩
  · exact ⟨446893, by norm_num⟩
  · exact ⟨448241, by norm_num⟩
  · exact ⟨449591, by norm_num⟩
  · exact ⟨450913, by norm_num⟩
  · exact ⟨452269, by norm_num⟩
  · exact ⟨453617, by norm_num⟩
  · exact ⟨454967, by norm_num⟩
  · exact ⟨456329, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases677 (i : ℕ) (lo : 677 ≤ i) (hi : i ≤ 691) : Row i := by
  interval_cases i
  · exact ⟨457661, by norm_num⟩
  · exact ⟨459007, by norm_num⟩
  · exact ⟨460373, by norm_num⟩
  · exact ⟨461801, by norm_num⟩
  · exact ⟨463093, by norm_num⟩
  · exact ⟨464447, by norm_num⟩
  · exact ⟨465809, by norm_num⟩
  · exact ⟨467183, by norm_num⟩
  · exact ⟨468551, by norm_num⟩
  · exact ⟨469919, by norm_num⟩
  · exact ⟨471283, by norm_num⟩
  · exact ⟨472669, by norm_num⟩
  · exact ⟨474037, by norm_num⟩
  · exact ⟨475417, by norm_num⟩
  · exact ⟨476803, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases692 (i : ℕ) (lo : 692 ≤ i) (hi : i ≤ 706) : Row i := by
  interval_cases i
  · exact ⟨478189, by norm_num⟩
  · exact ⟨479561, by norm_num⟩
  · exact ⟨480959, by norm_num⟩
  · exact ⟨482347, by norm_num⟩
  · exact ⟨483727, by norm_num⟩
  · exact ⟨485113, by norm_num⟩
  · exact ⟨486509, by norm_num⟩
  · exact ⟨487933, by norm_num⟩
  · exact ⟨489329, by norm_num⟩
  · exact ⟨490733, by norm_num⟩
  · exact ⟨492103, by norm_num⟩
  · exact ⟨493523, by norm_num⟩
  · exact ⟨494917, by norm_num⟩
  · exact ⟨496333, by norm_num⟩
  · exact ⟨497737, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases707 (i : ℕ) (lo : 707 ≤ i) (hi : i ≤ 721) : Row i := by
  interval_cases i
  · exact ⟨499151, by norm_num⟩
  · exact ⟨500567, by norm_num⟩
  · exact ⟨501997, by norm_num⟩
  · exact ⟨503407, by norm_num⟩
  · exact ⟨504817, by norm_num⟩
  · exact ⟨506251, by norm_num⟩
  · exact ⟨507667, by norm_num⟩
  · exact ⟨509087, by norm_num⟩
  · exact ⟨510529, by norm_num⟩
  · exact ⟨511961, by norm_num⟩
  · exact ⟨513397, by norm_num⟩
  · exact ⟨514819, by norm_num⟩
  · exact ⟨516247, by norm_num⟩
  · exact ⟨517711, by norm_num⟩
  · exact ⟨519121, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases722 (i : ℕ) (lo : 722 ≤ i) (hi : i ≤ 736) : Row i := by
  interval_cases i
  · exact ⟨520567, by norm_num⟩
  · exact ⟨522017, by norm_num⟩
  · exact ⟨523459, by norm_num⟩
  · exact ⟨524921, by norm_num⟩
  · exact ⟨526367, by norm_num⟩
  · exact ⟨527803, by norm_num⟩
  · exact ⟨529259, by norm_num⟩
  · exact ⟨530713, by norm_num⟩
  · exact ⟨532183, by norm_num⟩
  · exact ⟨533633, by norm_num⟩
  · exact ⟨535099, by norm_num⟩
  · exact ⟨536561, by norm_num⟩
  · exact ⟨538049, by norm_num⟩
  · exact ⟨539501, by norm_num⟩
  · exact ⟨540961, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases737 (i : ℕ) (lo : 737 ≤ i) (hi : i ≤ 751) : Row i := by
  interval_cases i
  · exact ⟨542441, by norm_num⟩
  · exact ⟨543911, by norm_num⟩
  · exact ⟨545387, by norm_num⟩
  · exact ⟨546863, by norm_num⟩
  · exact ⟨548347, by norm_num⟩
  · exact ⟨549833, by norm_num⟩
  · exact ⟨551311, by norm_num⟩
  · exact ⟨552793, by norm_num⟩
  · exact ⟨554293, by norm_num⟩
  · exact ⟨555823, by norm_num⟩
  · exact ⟨557269, by norm_num⟩
  · exact ⟨558757, by norm_num⟩
  · exact ⟨560281, by norm_num⟩
  · exact ⟨561761, by norm_num⟩
  · exact ⟨563263, by norm_num⟩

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

theorem OMA.solution : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  exact allCases n (by omega) hu
