import OMAReductions.R_OeisA110835_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA110835.conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let k := i
  (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 515) : Row i := by
  interval_cases i
  · exact ⟨⟨250501, by norm_num⟩, ⟨251003, by norm_num⟩⟩
  · exact ⟨⟨251513, by norm_num⟩, ⟨252013, by norm_num⟩⟩
  · exact ⟨⟨252509, by norm_num⟩, ⟨253013, by norm_num⟩⟩
  · exact ⟨⟨253531, by norm_num⟩, ⟨254021, by norm_num⟩⟩
  · exact ⟨⟨254537, by norm_num⟩, ⟨255043, by norm_num⟩⟩
  · exact ⟨⟨255551, by norm_num⟩, ⟨256049, by norm_num⟩⟩
  · exact ⟨⟨256561, by norm_num⟩, ⟨257053, by norm_num⟩⟩
  · exact ⟨⟨257561, by norm_num⟩, ⟨258067, by norm_num⟩⟩
  · exact ⟨⟨258581, by norm_num⟩, ⟨259099, by norm_num⟩⟩
  · exact ⟨⟨259603, by norm_num⟩, ⟨260111, by norm_num⟩⟩
  · exact ⟨⟨260629, by norm_num⟩, ⟨261127, by norm_num⟩⟩
  · exact ⟨⟨261637, by norm_num⟩, ⟨262147, by norm_num⟩⟩
  · exact ⟨⟨262657, by norm_num⟩, ⟨263171, by norm_num⟩⟩
  · exact ⟨⟨263723, by norm_num⟩, ⟨264211, by norm_num⟩⟩
  · exact ⟨⟨264731, by norm_num⟩, ⟨265231, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases516 (i : ℕ) (lo : 516 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  · exact ⟨⟨265747, by norm_num⟩, ⟨266261, by norm_num⟩⟩
  · exact ⟨⟨266797, by norm_num⟩, ⟨267299, by norm_num⟩⟩
  · exact ⟨⟨267811, by norm_num⟩, ⟨268343, by norm_num⟩⟩
  · exact ⟨⟨268843, by norm_num⟩, ⟨269377, by norm_num⟩⟩
  · exact ⟨⟨269887, by norm_num⟩, ⟨270407, by norm_num⟩⟩
  · exact ⟨⟨270923, by norm_num⟩, ⟨271451, by norm_num⟩⟩
  · exact ⟨⟨271967, by norm_num⟩, ⟨272507, by norm_num⟩⟩
  · exact ⟨⟨273029, by norm_num⟩, ⟨273551, by norm_num⟩⟩
  · exact ⟨⟨274061, by norm_num⟩, ⟨274579, by norm_num⟩⟩
  · exact ⟨⟨275129, by norm_num⟩, ⟨275641, by norm_num⟩⟩
  · exact ⟨⟨276151, by norm_num⟩, ⟨276707, by norm_num⟩⟩
  · exact ⟨⟨277213, by norm_num⟩, ⟨277741, by norm_num⟩⟩
  · exact ⟨⟨278261, by norm_num⟩, ⟨278801, by norm_num⟩⟩
  · exact ⟨⟨279317, by norm_num⟩, ⟨279847, by norm_num⟩⟩
  · exact ⟨⟨280373, by norm_num⟩, ⟨280909, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 545) : Row i := by
  interval_cases i
  · exact ⟨⟨281431, by norm_num⟩, ⟨281971, by norm_num⟩⟩
  · exact ⟨⟨282493, by norm_num⟩, ⟨283027, by norm_num⟩⟩
  · exact ⟨⟨283571, by norm_num⟩, ⟨284093, by norm_num⟩⟩
  · exact ⟨⟨284623, by norm_num⟩, ⟨285161, by norm_num⟩⟩
  · exact ⟨⟨285697, by norm_num⟩, ⟨286243, by norm_num⟩⟩
  · exact ⟨⟨286763, by norm_num⟩, ⟨287297, by norm_num⟩⟩
  · exact ⟨⟨287849, by norm_num⟩, ⟨288383, by norm_num⟩⟩
  · exact ⟨⟨288907, by norm_num⟩, ⟨289453, by norm_num⟩⟩
  · exact ⟨⟨289987, by norm_num⟩, ⟨290527, by norm_num⟩⟩
  · exact ⟨⟨291077, by norm_num⟩, ⟨291619, by norm_num⟩⟩
  · exact ⟨⟨292141, by norm_num⟩, ⟨292693, by norm_num⟩⟩
  · exact ⟨⟨293257, by norm_num⟩, ⟨293767, by norm_num⟩⟩
  · exact ⟨⟨294311, by norm_num⟩, ⟨294859, by norm_num⟩⟩
  · exact ⟨⟨295411, by norm_num⟩, ⟨295937, by norm_num⟩⟩
  · exact ⟨⟨296489, by norm_num⟩, ⟨297049, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases546 (i : ℕ) (lo : 546 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  · exact ⟨⟨297581, by norm_num⟩, ⟨298153, by norm_num⟩⟩
  · exact ⟨⟨298667, by norm_num⟩, ⟨299213, by norm_num⟩⟩
  · exact ⟨⟨299771, by norm_num⟩, ⟨300317, by norm_num⟩⟩
  · exact ⟨⟨300857, by norm_num⟩, ⟨301403, by norm_num⟩⟩
  · exact ⟨⟨301979, by norm_num⟩, ⟨302507, by norm_num⟩⟩
  · exact ⟨⟨303053, by norm_num⟩, ⟨303613, by norm_num⟩⟩
  · exact ⟨⟨304153, by norm_num⟩, ⟨304709, by norm_num⟩⟩
  · exact ⟨⟨305267, by norm_num⟩, ⟨305821, by norm_num⟩⟩
  · exact ⟨⟨306367, by norm_num⟩, ⟨306919, by norm_num⟩⟩
  · exact ⟨⟨307471, by norm_num⟩, ⟨308027, by norm_num⟩⟩
  · exact ⟨⟨308587, by norm_num⟩, ⟨309137, by norm_num⟩⟩
  · exact ⟨⟨309707, by norm_num⟩, ⟨310273, by norm_num⟩⟩
  · exact ⟨⟨310819, by norm_num⟩, ⟨311371, by norm_num⟩⟩
  · exact ⟨⟨311951, by norm_num⟩, ⟨312509, by norm_num⟩⟩
  · exact ⟨⟨313081, by norm_num⟩, ⟨313603, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 575) : Row i := by
  interval_cases i
  · exact ⟨⟨314161, by norm_num⟩, ⟨314723, by norm_num⟩⟩
  · exact ⟨⟨315313, by norm_num⟩, ⟨315851, by norm_num⟩⟩
  · exact ⟨⟨316423, by norm_num⟩, ⟨316991, by norm_num⟩⟩
  · exact ⟨⟨317539, by norm_num⟩, ⟨318103, by norm_num⟩⟩
  · exact ⟨⟨318671, by norm_num⟩, ⟨319237, by norm_num⟩⟩
  · exact ⟨⟨319811, by norm_num⟩, ⟨320377, by norm_num⟩⟩
  · exact ⟨⟨320923, by norm_num⟩, ⟨321509, by norm_num⟩⟩
  · exact ⟨⟨322057, by norm_num⟩, ⟨322627, by norm_num⟩⟩
  · exact ⟨⟨323201, by norm_num⟩, ⟨323767, by norm_num⟩⟩
  · exact ⟨⟨324341, by norm_num⟩, ⟨324901, by norm_num⟩⟩
  · exact ⟨⟨325477, by norm_num⟩, ⟨326057, by norm_num⟩⟩
  · exact ⟨⟨326617, by norm_num⟩, ⟨327193, by norm_num⟩⟩
  · exact ⟨⟨327757, by norm_num⟩, ⟨328331, by norm_num⟩⟩
  · exact ⟨⟨328919, by norm_num⟩, ⟨329489, by norm_num⟩⟩
  · exact ⟨⟨330053, by norm_num⟩, ⟨330641, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases576 (i : ℕ) (lo : 576 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  · exact ⟨⟨331207, by norm_num⟩, ⟨331777, by norm_num⟩⟩
  · exact ⟨⟨332393, by norm_num⟩, ⟨332933, by norm_num⟩⟩
  · exact ⟨⟨333517, by norm_num⟩, ⟨334093, by norm_num⟩⟩
  · exact ⟨⟨334667, by norm_num⟩, ⟨335249, by norm_num⟩⟩
  · exact ⟨⟨335821, by norm_num⟩, ⟨336403, by norm_num⟩⟩
  · exact ⟨⟨336983, by norm_num⟩, ⟨337583, by norm_num⟩⟩
  · exact ⟨⟨338153, by norm_num⟩, ⟨338731, by norm_num⟩⟩
  · exact ⟨⟨339307, by norm_num⟩, ⟨339907, by norm_num⟩⟩
  · exact ⟨⟨340477, by norm_num⟩, ⟨341057, by norm_num⟩⟩
  · exact ⟨⟨341641, by norm_num⟩, ⟨342233, by norm_num⟩⟩
  · exact ⟨⟨342821, by norm_num⟩, ⟨343411, by norm_num⟩⟩
  · exact ⟨⟨343997, by norm_num⟩, ⟨344587, by norm_num⟩⟩
  · exact ⟨⟨345181, by norm_num⟩, ⟨345749, by norm_num⟩⟩
  · exact ⟨⟨346337, by norm_num⟩, ⟨346933, by norm_num⟩⟩
  · exact ⟨⟨347513, by norm_num⟩, ⟨348149, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 605) : Row i := by
  interval_cases i
  · exact ⟨⟨348709, by norm_num⟩, ⟨349291, by norm_num⟩⟩
  · exact ⟨⟨349903, by norm_num⟩, ⟨350503, by norm_num⟩⟩
  · exact ⟨⟨351059, by norm_num⟩, ⟨351653, by norm_num⟩⟩
  · exact ⟨⟨352249, by norm_num⟩, ⟨352837, by norm_num⟩⟩
  · exact ⟨⟨353443, by norm_num⟩, ⟨354031, by norm_num⟩⟩
  · exact ⟨⟨354643, by norm_num⟩, ⟨355261, by norm_num⟩⟩
  · exact ⟨⟨355819, by norm_num⟩, ⟨356441, by norm_num⟩⟩
  · exact ⟨⟨357031, by norm_num⟩, ⟨357611, by norm_num⟩⟩
  · exact ⟨⟨358213, by norm_num⟩, ⟨358811, by norm_num⟩⟩
  · exact ⟨⟨359407, by norm_num⟩, ⟨360007, by norm_num⟩⟩
  · exact ⟨⟨360611, by norm_num⟩, ⟨361211, by norm_num⟩⟩
  · exact ⟨⟨361807, by norm_num⟩, ⟨362407, by norm_num⟩⟩
  · exact ⟨⟨363017, by norm_num⟩, ⟨363611, by norm_num⟩⟩
  · exact ⟨⟨364213, by norm_num⟩, ⟨364829, by norm_num⟩⟩
  · exact ⟨⟨365423, by norm_num⟩, ⟨366029, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases606 (i : ℕ) (lo : 606 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  · exact ⟨⟨366631, by norm_num⟩, ⟨367243, by norm_num⟩⟩
  · exact ⟨⟨367849, by norm_num⟩, ⟨368453, by norm_num⟩⟩
  · exact ⟨⟨369067, by norm_num⟩, ⟨369673, by norm_num⟩⟩
  · exact ⟨⟨370373, by norm_num⟩, ⟨370883, by norm_num⟩⟩
  · exact ⟨⟨371491, by norm_num⟩, ⟨372107, by norm_num⟩⟩
  · exact ⟨⟨372719, by norm_num⟩, ⟨373327, by norm_num⟩⟩
  · exact ⟨⟨373937, by norm_num⟩, ⟨374557, by norm_num⟩⟩
  · exact ⟨⟨375157, by norm_num⟩, ⟨375773, by norm_num⟩⟩
  · exact ⟨⟨376393, by norm_num⟩, ⟨377011, by norm_num⟩⟩
  · exact ⟨⟨377617, by norm_num⟩, ⟨378229, by norm_num⟩⟩
  · exact ⟨⟨378869, by norm_num⟩, ⟨379459, by norm_num⟩⟩
  · exact ⟨⟨380117, by norm_num⟩, ⟨380707, by norm_num⟩⟩
  · exact ⟨⟨381319, by norm_num⟩, ⟨381937, by norm_num⟩⟩
  · exact ⟨⟨382549, by norm_num⟩, ⟨383171, by norm_num⟩⟩
  · exact ⟨⟨383791, by norm_num⟩, ⟨384403, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 635) : Row i := by
  interval_cases i
  · exact ⟨⟨385027, by norm_num⟩, ⟨385657, by norm_num⟩⟩
  · exact ⟨⟨386263, by norm_num⟩, ⟨386887, by norm_num⟩⟩
  · exact ⟨⟨387509, by norm_num⟩, ⟨388133, by norm_num⟩⟩
  · exact ⟨⟨388757, by norm_num⟩, ⟨389381, by norm_num⟩⟩
  · exact ⟨⟨390001, by norm_num⟩, ⟨390647, by norm_num⟩⟩
  · exact ⟨⟨391273, by norm_num⟩, ⟨391879, by norm_num⟩⟩
  · exact ⟨⟨392503, by norm_num⟩, ⟨393137, by norm_num⟩⟩
  · exact ⟨⟨393761, by norm_num⟩, ⟨394393, by norm_num⟩⟩
  · exact ⟨⟨395023, by norm_num⟩, ⟨395657, by norm_num⟩⟩
  · exact ⟨⟨396293, by norm_num⟩, ⟨396919, by norm_num⟩⟩
  · exact ⟨⟨397541, by norm_num⟩, ⟨398171, by norm_num⟩⟩
  · exact ⟨⟨398813, by norm_num⟩, ⟨399433, by norm_num⟩⟩
  · exact ⟨⟨400067, by norm_num⟩, ⟨400703, by norm_num⟩⟩
  · exact ⟨⟨401329, by norm_num⟩, ⟨401957, by norm_num⟩⟩
  · exact ⟨⟨402593, by norm_num⟩, ⟨403241, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases636 (i : ℕ) (lo : 636 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  · exact ⟨⟨403861, by norm_num⟩, ⟨404497, by norm_num⟩⟩
  · exact ⟨⟨405143, by norm_num⟩, ⟨405781, by norm_num⟩⟩
  · exact ⟨⟨406423, by norm_num⟩, ⟨407047, by norm_num⟩⟩
  · exact ⟨⟨407699, by norm_num⟩, ⟨408337, by norm_num⟩⟩
  · exact ⟨⟨408971, by norm_num⟩, ⟨409609, by norm_num⟩⟩
  · exact ⟨⟨410243, by norm_num⟩, ⟨410899, by norm_num⟩⟩
  · exact ⟨⟨411527, by norm_num⟩, ⟨412171, by norm_num⟩⟩
  · exact ⟨⟨412807, by norm_num⟩, ⟨413461, by norm_num⟩⟩
  · exact ⟨⟨414097, by norm_num⟩, ⟨414737, by norm_num⟩⟩
  · exact ⟨⟨415381, by norm_num⟩, ⟨416071, by norm_num⟩⟩
  · exact ⟨⟨416677, by norm_num⟩, ⟨417317, by norm_num⟩⟩
  · exact ⟨⟨417983, by norm_num⟩, ⟨418631, by norm_num⟩⟩
  · exact ⟨⟨419261, by norm_num⟩, ⟨419921, by norm_num⟩⟩
  · exact ⟨⟨420557, by norm_num⟩, ⟨421207, by norm_num⟩⟩
  · exact ⟨⟨421891, by norm_num⟩, ⟨422537, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 665) : Row i := by
  interval_cases i
  · exact ⟨⟨423173, by norm_num⟩, ⟨423803, by norm_num⟩⟩
  · exact ⟨⟨424471, by norm_num⟩, ⟨425107, by norm_num⟩⟩
  · exact ⟨⟨425779, by norm_num⟩, ⟨426421, by norm_num⟩⟩
  · exact ⟨⟨427067, by norm_num⟩, ⟨427717, by norm_num⟩⟩
  · exact ⟨⟨428401, by norm_num⟩, ⟨429043, by norm_num⟩⟩
  · exact ⟨⟨429683, by norm_num⟩, ⟨430343, by norm_num⟩⟩
  · exact ⟨⟨430999, by norm_num⟩, ⟨431657, by norm_num⟩⟩
  · exact ⟨⟨432317, by norm_num⟩, ⟨432979, by norm_num⟩⟩
  · exact ⟨⟨433627, by norm_num⟩, ⟨434293, by norm_num⟩⟩
  · exact ⟨⟨434947, by norm_num⟩, ⟨435619, by norm_num⟩⟩
  · exact ⟨⟨436273, by norm_num⟩, ⟨436957, by norm_num⟩⟩
  · exact ⟨⟨437587, by norm_num⟩, ⟨438253, by norm_num⟩⟩
  · exact ⟨⟨438913, by norm_num⟩, ⟨439573, by norm_num⟩⟩
  · exact ⟨⟨440239, by norm_num⟩, ⟨440903, by norm_num⟩⟩
  · exact ⟨⟨441563, by norm_num⟩, ⟨442229, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases666 (i : ℕ) (lo : 666 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact ⟨⟨442903, by norm_num⟩, ⟨443561, by norm_num⟩⟩
  · exact ⟨⟨444253, by norm_num⟩, ⟨444893, by norm_num⟩⟩
  · exact ⟨⟨445567, by norm_num⟩, ⟨446227, by norm_num⟩⟩
  · exact ⟨⟨446893, by norm_num⟩, ⟨447569, by norm_num⟩⟩
  · exact ⟨⟨448241, by norm_num⟩, ⟨448907, by norm_num⟩⟩
  · exact ⟨⟨449591, by norm_num⟩, ⟨450257, by norm_num⟩⟩
  · exact ⟨⟨450913, by norm_num⟩, ⟨451601, by norm_num⟩⟩
  · exact ⟨⟨452269, by norm_num⟩, ⟨452953, by norm_num⟩⟩
  · exact ⟨⟨453617, by norm_num⟩, ⟨454277, by norm_num⟩⟩
  · exact ⟨⟨454967, by norm_num⟩, ⟨455627, by norm_num⟩⟩
  · exact ⟨⟨456329, by norm_num⟩, ⟨456979, by norm_num⟩⟩
  · exact ⟨⟨457661, by norm_num⟩, ⟨458333, by norm_num⟩⟩
  · exact ⟨⟨459007, by norm_num⟩, ⟨459691, by norm_num⟩⟩
  · exact ⟨⟨460373, by norm_num⟩, ⟨461051, by norm_num⟩⟩
  · exact ⟨⟨461801, by norm_num⟩, ⟨462401, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 695) : Row i := by
  interval_cases i
  · exact ⟨⟨463093, by norm_num⟩, ⟨463763, by norm_num⟩⟩
  · exact ⟨⟨464447, by norm_num⟩, ⟨465133, by norm_num⟩⟩
  · exact ⟨⟨465809, by norm_num⟩, ⟨466517, by norm_num⟩⟩
  · exact ⟨⟨467183, by norm_num⟩, ⟨467867, by norm_num⟩⟩
  · exact ⟨⟨468551, by norm_num⟩, ⟨469229, by norm_num⟩⟩
  · exact ⟨⟨469919, by norm_num⟩, ⟨470597, by norm_num⟩⟩
  · exact ⟨⟨471283, by norm_num⟩, ⟨471997, by norm_num⟩⟩
  · exact ⟨⟨472669, by norm_num⟩, ⟨473351, by norm_num⟩⟩
  · exact ⟨⟨474037, by norm_num⟩, ⟨474737, by norm_num⟩⟩
  · exact ⟨⟨475417, by norm_num⟩, ⟨476101, by norm_num⟩⟩
  · exact ⟨⟨476803, by norm_num⟩, ⟨477497, by norm_num⟩⟩
  · exact ⟨⟨478189, by norm_num⟩, ⟨478871, by norm_num⟩⟩
  · exact ⟨⟨479561, by norm_num⟩, ⟨480287, by norm_num⟩⟩
  · exact ⟨⟨480959, by norm_num⟩, ⟨481639, by norm_num⟩⟩
  · exact ⟨⟨482347, by norm_num⟩, ⟨483031, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases696 (i : ℕ) (lo : 696 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact ⟨⟨483727, by norm_num⟩, ⟨484417, by norm_num⟩⟩
  · exact ⟨⟨485113, by norm_num⟩, ⟨485819, by norm_num⟩⟩
  · exact ⟨⟨486509, by norm_num⟩, ⟨487211, by norm_num⟩⟩
  · exact ⟨⟨487933, by norm_num⟩, ⟨488603, by norm_num⟩⟩
  · exact ⟨⟨489329, by norm_num⟩, ⟨490001, by norm_num⟩⟩
  · exact ⟨⟨490733, by norm_num⟩, ⟨491417, by norm_num⟩⟩
  · exact ⟨⟨492103, by norm_num⟩, ⟨492839, by norm_num⟩⟩
  · exact ⟨⟨493523, by norm_num⟩, ⟨494213, by norm_num⟩⟩
  · exact ⟨⟨494917, by norm_num⟩, ⟨495617, by norm_num⟩⟩
  · exact ⟨⟨496333, by norm_num⟩, ⟨497041, by norm_num⟩⟩
  · exact ⟨⟨497737, by norm_num⟩, ⟨498439, by norm_num⟩⟩
  · exact ⟨⟨499151, by norm_num⟩, ⟨499853, by norm_num⟩⟩
  · exact ⟨⟨500567, by norm_num⟩, ⟨501271, by norm_num⟩⟩
  · exact ⟨⟨501997, by norm_num⟩, ⟨502687, by norm_num⟩⟩
  · exact ⟨⟨503407, by norm_num⟩, ⟨504103, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 725) : Row i := by
  interval_cases i
  · exact ⟨⟨504817, by norm_num⟩, ⟨505523, by norm_num⟩⟩
  · exact ⟨⟨506251, by norm_num⟩, ⟨506963, by norm_num⟩⟩
  · exact ⟨⟨507667, by norm_num⟩, ⟨508373, by norm_num⟩⟩
  · exact ⟨⟨509087, by norm_num⟩, ⟨509797, by norm_num⟩⟩
  · exact ⟨⟨510529, by norm_num⟩, ⟨511237, by norm_num⟩⟩
  · exact ⟨⟨511961, by norm_num⟩, ⟨512657, by norm_num⟩⟩
  · exact ⟨⟨513397, by norm_num⟩, ⟨514093, by norm_num⟩⟩
  · exact ⟨⟨514819, by norm_num⟩, ⟨515539, by norm_num⟩⟩
  · exact ⟨⟨516247, by norm_num⟩, ⟨516973, by norm_num⟩⟩
  · exact ⟨⟨517711, by norm_num⟩, ⟨518411, by norm_num⟩⟩
  · exact ⟨⟨519121, by norm_num⟩, ⟨519863, by norm_num⟩⟩
  · exact ⟨⟨520567, by norm_num⟩, ⟨521299, by norm_num⟩⟩
  · exact ⟨⟨522017, by norm_num⟩, ⟨522737, by norm_num⟩⟩
  · exact ⟨⟨523459, by norm_num⟩, ⟨524189, by norm_num⟩⟩
  · exact ⟨⟨524921, by norm_num⟩, ⟨525641, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases726 (i : ℕ) (lo : 726 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact ⟨⟨526367, by norm_num⟩, ⟨527081, by norm_num⟩⟩
  · exact ⟨⟨527803, by norm_num⟩, ⟨528559, by norm_num⟩⟩
  · exact ⟨⟨529259, by norm_num⟩, ⟨529987, by norm_num⟩⟩
  · exact ⟨⟨530713, by norm_num⟩, ⟨531457, by norm_num⟩⟩
  · exact ⟨⟨532183, by norm_num⟩, ⟨532907, by norm_num⟩⟩
  · exact ⟨⟨533633, by norm_num⟩, ⟨534367, by norm_num⟩⟩
  · exact ⟨⟨535099, by norm_num⟩, ⟨535849, by norm_num⟩⟩
  · exact ⟨⟨536561, by norm_num⟩, ⟨537307, by norm_num⟩⟩
  · exact ⟨⟨538049, by norm_num⟩, ⟨538763, by norm_num⟩⟩
  · exact ⟨⟨539501, by norm_num⟩, ⟨540233, by norm_num⟩⟩
  · exact ⟨⟨540961, by norm_num⟩, ⟨541699, by norm_num⟩⟩
  · exact ⟨⟨542441, by norm_num⟩, ⟨543187, by norm_num⟩⟩
  · exact ⟨⟨543911, by norm_num⟩, ⟨544651, by norm_num⟩⟩
  · exact ⟨⟨545387, by norm_num⟩, ⟨546137, by norm_num⟩⟩
  · exact ⟨⟨546863, by norm_num⟩, ⟨547601, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 755) : Row i := by
  interval_cases i
  · exact ⟨⟨548347, by norm_num⟩, ⟨549089, by norm_num⟩⟩
  · exact ⟨⟨549833, by norm_num⟩, ⟨550577, by norm_num⟩⟩
  · exact ⟨⟨551311, by norm_num⟩, ⟨552053, by norm_num⟩⟩
  · exact ⟨⟨552793, by norm_num⟩, ⟨553543, by norm_num⟩⟩
  · exact ⟨⟨554293, by norm_num⟩, ⟨555029, by norm_num⟩⟩
  · exact ⟨⟨555823, by norm_num⟩, ⟨556519, by norm_num⟩⟩
  · exact ⟨⟨557269, by norm_num⟩, ⟨558017, by norm_num⟩⟩
  · exact ⟨⟨558757, by norm_num⟩, ⟨559511, by norm_num⟩⟩
  · exact ⟨⟨560281, by norm_num⟩, ⟨561019, by norm_num⟩⟩
  · exact ⟨⟨561761, by norm_num⟩, ⟨562501, by norm_num⟩⟩
  · exact ⟨⟨563263, by norm_num⟩, ⟨564013, by norm_num⟩⟩
  · exact ⟨⟨564761, by norm_num⟩, ⟨565507, by norm_num⟩⟩
  · exact ⟨⟨566273, by norm_num⟩, ⟨567011, by norm_num⟩⟩
  · exact ⟨⟨567767, by norm_num⟩, ⟨568523, by norm_num⟩⟩
  · exact ⟨⟨569321, by norm_num⟩, ⟨570029, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases756 (i : ℕ) (lo : 756 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact ⟨⟨570781, by norm_num⟩, ⟨571541, by norm_num⟩⟩
  · exact ⟨⟨572303, by norm_num⟩, ⟨573101, by norm_num⟩⟩
  · exact ⟨⟨573809, by norm_num⟩, ⟨574597, by norm_num⟩⟩
  · exact ⟨⟨575359, by norm_num⟩, ⟨576089, by norm_num⟩⟩
  · exact ⟨⟨576881, by norm_num⟩, ⟨577601, by norm_num⟩⟩
  · exact ⟨⟨578363, by norm_num⟩, ⟨579133, by norm_num⟩⟩
  · exact ⟨⟨579883, by norm_num⟩, ⟨580663, by norm_num⟩⟩
  · exact ⟨⟨581407, by norm_num⟩, ⟨582173, by norm_num⟩⟩
  · exact ⟨⟨582937, by norm_num⟩, ⟨583697, by norm_num⟩⟩
  · exact ⟨⟨584471, by norm_num⟩, ⟨585251, by norm_num⟩⟩
  · exact ⟨⟨585997, by norm_num⟩, ⟨586769, by norm_num⟩⟩
  · exact ⟨⟨587527, by norm_num⟩, ⟨588293, by norm_num⟩⟩
  · exact ⟨⟨589063, by norm_num⟩, ⟨589829, by norm_num⟩⟩
  · exact ⟨⟨590593, by norm_num⟩, ⟨591377, by norm_num⟩⟩
  · exact ⟨⟨592133, by norm_num⟩, ⟨592903, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 785) : Row i := by
  interval_cases i
  · exact ⟨⟨593689, by norm_num⟩, ⟨594449, by norm_num⟩⟩
  · exact ⟨⟨595229, by norm_num⟩, ⟨596009, by norm_num⟩⟩
  · exact ⟨⟨596767, by norm_num⟩, ⟨597539, by norm_num⟩⟩
  · exact ⟨⟨598303, by norm_num⟩, ⟨599087, by norm_num⟩⟩
  · exact ⟨⟨599857, by norm_num⟩, ⟨600631, by norm_num⟩⟩
  · exact ⟨⟨601411, by norm_num⟩, ⟨602179, by norm_num⟩⟩
  · exact ⟨⟨602971, by norm_num⟩, ⟨603731, by norm_num⟩⟩
  · exact ⟨⟨604517, by norm_num⟩, ⟨605309, by norm_num⟩⟩
  · exact ⟨⟨606077, by norm_num⟩, ⟨606847, by norm_num⟩⟩
  · exact ⟨⟨607627, by norm_num⟩, ⟨608401, by norm_num⟩⟩
  · exact ⟨⟨609199, by norm_num⟩, ⟨609979, by norm_num⟩⟩
  · exact ⟨⟨610763, by norm_num⟩, ⟨611531, by norm_num⟩⟩
  · exact ⟨⟨612307, by norm_num⟩, ⟨613097, by norm_num⟩⟩
  · exact ⟨⟨613883, by norm_num⟩, ⟨614657, by norm_num⟩⟩
  · exact ⟨⟨615449, by norm_num⟩, ⟨616229, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases786 (i : ℕ) (lo : 786 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact ⟨⟨617011, by norm_num⟩, ⟨617801, by norm_num⟩⟩
  · exact ⟨⟨618587, by norm_num⟩, ⟨619373, by norm_num⟩⟩
  · exact ⟨⟨620159, by norm_num⟩, ⟨620947, by norm_num⟩⟩
  · exact ⟨⟨621739, by norm_num⟩, ⟨622529, by norm_num⟩⟩
  · exact ⟨⟨623321, by norm_num⟩, ⟨624119, by norm_num⟩⟩
  · exact ⟨⟨624917, by norm_num⟩, ⟨625697, by norm_num⟩⟩
  · exact ⟨⟨626477, by norm_num⟩, ⟨627269, by norm_num⟩⟩
  · exact ⟨⟨628057, by norm_num⟩, ⟨628861, by norm_num⟩⟩
  · exact ⟨⟨629653, by norm_num⟩, ⟨630451, by norm_num⟩⟩
  · exact ⟨⟨631247, by norm_num⟩, ⟨632029, by norm_num⟩⟩
  · exact ⟨⟨632839, by norm_num⟩, ⟨633623, by norm_num⟩⟩
  · exact ⟨⟨634421, by norm_num⟩, ⟨635249, by norm_num⟩⟩
  · exact ⟨⟨636017, by norm_num⟩, ⟨636809, by norm_num⟩⟩
  · exact ⟨⟨637603, by norm_num⟩, ⟨638423, by norm_num⟩⟩
  · exact ⟨⟨639211, by norm_num⟩, ⟨640007, by norm_num⟩⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 800) : Row i := by
  by_cases hb501 : i ≤ 515
  · exact cases501 i (by omega) hb501
  by_cases hb516 : i ≤ 530
  · exact cases516 i (by omega) hb516
  by_cases hb531 : i ≤ 545
  · exact cases531 i (by omega) hb531
  by_cases hb546 : i ≤ 560
  · exact cases546 i (by omega) hb546
  by_cases hb561 : i ≤ 575
  · exact cases561 i (by omega) hb561
  by_cases hb576 : i ≤ 590
  · exact cases576 i (by omega) hb576
  by_cases hb591 : i ≤ 605
  · exact cases591 i (by omega) hb591
  by_cases hb606 : i ≤ 620
  · exact cases606 i (by omega) hb606
  by_cases hb621 : i ≤ 635
  · exact cases621 i (by omega) hb621
  by_cases hb636 : i ≤ 650
  · exact cases636 i (by omega) hb636
  by_cases hb651 : i ≤ 665
  · exact cases651 i (by omega) hb651
  by_cases hb666 : i ≤ 680
  · exact cases666 i (by omega) hb666
  by_cases hb681 : i ≤ 695
  · exact cases681 i (by omega) hb681
  by_cases hb696 : i ≤ 710
  · exact cases696 i (by omega) hb696
  by_cases hb711 : i ≤ 725
  · exact cases711 i (by omega) hb711
  by_cases hb726 : i ≤ 740
  · exact cases726 i (by omega) hb726
  by_cases hb741 : i ≤ 755
  · exact cases741 i (by omega) hb741
  by_cases hb756 : i ≤ 770
  · exact cases756 i (by omega) hb756
  by_cases hb771 : i ≤ 785
  · exact cases771 i (by omega) hb771
  exact cases786 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA110835_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  exact allCases n (by omega) hu
