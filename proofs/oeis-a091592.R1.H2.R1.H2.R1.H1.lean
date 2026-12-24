import OMAReductions.R_oeis_a091592_R1_H2_R1_H2_R1

-- Look for twin primes strictly inside the two endpoints.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, i^2 < p ∧ p+2 < i^2+2*i ∧ p.Prime ∧ (p+2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases407 (i : ℕ) (lo : 407 ≤ i) (hi : i ≤ 418) : Row i := by
  interval_cases i
  · exact ⟨165701, by norm_num⟩
  · exact ⟨166601, by norm_num⟩
  · exact ⟨167309, by norm_num⟩
  · exact ⟨168449, by norm_num⟩
  · exact ⟨169007, by norm_num⟩
  · exact ⟨169751, by norm_num⟩
  · exact ⟨170759, by norm_num⟩
  · exact ⟨171401, by norm_num⟩
  · exact ⟨172421, by norm_num⟩
  · exact ⟨173189, by norm_num⟩
  · exact ⟨174017, by norm_num⟩
  · exact ⟨174761, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases419 (i : ℕ) (lo : 419 ≤ i) (hi : i ≤ 430) : Row i := by
  interval_cases i
  · exact ⟨175631, by norm_num⟩
  · exact ⟨176417, by norm_num⟩
  · exact ⟨177431, by norm_num⟩
  · exact ⟨178091, by norm_num⟩
  · exact ⟨178931, by norm_num⟩
  · exact ⟨179819, by norm_num⟩
  · exact ⟨180749, by norm_num⟩
  · exact ⟨181499, by norm_num⟩
  · exact ⟨182339, by norm_num⟩
  · exact ⟨183299, by norm_num⟩
  · exact ⟨184187, by norm_num⟩
  · exact ⟨184901, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases431 (i : ℕ) (lo : 431 ≤ i) (hi : i ≤ 442) : Row i := by
  interval_cases i
  · exact ⟨185819, by norm_num⟩
  · exact ⟨186647, by norm_num⟩
  · exact ⟨187631, by norm_num⟩
  · exact ⟨188831, by norm_num⟩
  · exact ⟨189251, by norm_num⟩
  · exact ⟨190367, by norm_num⟩
  · exact ⟨191141, by norm_num⟩
  · exact ⟨192191, by norm_num⟩
  · exact ⟨192887, by norm_num⟩
  · exact ⟨193601, by norm_num⟩
  · exact ⟨194681, by norm_num⟩
  · exact ⟨195539, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases443 (i : ℕ) (lo : 443 ≤ i) (hi : i ≤ 454) : Row i := by
  interval_cases i
  · exact ⟨196277, by norm_num⟩
  · exact ⟨197159, by norm_num⟩
  · exact ⟨198221, by norm_num⟩
  · exact ⟨198941, by norm_num⟩
  · exact ⟨199811, by norm_num⟩
  · exact ⟨200867, by norm_num⟩
  · exact ⟨201767, by norm_num⟩
  · exact ⟨202637, by norm_num⟩
  · exact ⟨203417, by norm_num⟩
  · exact ⟨204329, by norm_num⟩
  · exact ⟨205211, by norm_num⟩
  · exact ⟨206177, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases455 (i : ℕ) (lo : 455 ≤ i) (hi : i ≤ 466) : Row i := by
  interval_cases i
  · exact ⟨207197, by norm_num⟩
  · exact ⟨207971, by norm_num⟩
  · exact ⟨208889, by norm_num⟩
  · exact ⟨209819, by norm_num⟩
  · exact ⟨210809, by norm_num⟩
  · exact ⟨211661, by norm_num⟩
  · exact ⟨212669, by norm_num⟩
  · exact ⟨213611, by norm_num⟩
  · exact ⟨214481, by norm_num⟩
  · exact ⟨215351, by norm_num⟩
  · exact ⟨216317, by norm_num⟩
  · exact ⟨217199, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases467 (i : ℕ) (lo : 467 ≤ i) (hi : i ≤ 478) : Row i := by
  interval_cases i
  · exact ⟨218417, by norm_num⟩
  · exact ⟨219311, by norm_num⟩
  · exact ⟨219977, by norm_num⟩
  · exact ⟨220901, by norm_num⟩
  · exact ⟨221951, by norm_num⟩
  · exact ⟨222791, by norm_num⟩
  · exact ⟨223757, by norm_num⟩
  · exact ⟨224909, by norm_num⟩
  · exact ⟨225749, by norm_num⟩
  · exact ⟨226817, by norm_num⟩
  · exact ⟨227531, by norm_num⟩
  · exact ⟨228509, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases479 (i : ℕ) (lo : 479 ≤ i) (hi : i ≤ 490) : Row i := by
  interval_cases i
  · exact ⟨229547, by norm_num⟩
  · exact ⟨230561, by norm_num⟩
  · exact ⟨231431, by norm_num⟩
  · exact ⟨232409, by norm_num⟩
  · exact ⟨233327, by norm_num⟩
  · exact ⟨234317, by norm_num⟩
  · exact ⟨235241, by norm_num⟩
  · exact ⟨236207, by norm_num⟩
  · exact ⟨237689, by norm_num⟩
  · exact ⟨238157, by norm_num⟩
  · exact ⟨239231, by norm_num⟩
  · exact ⟨240257, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases491 (i : ℕ) (lo : 491 ≤ i) (hi : i ≤ 502) : Row i := by
  interval_cases i
  · exact ⟨241259, by norm_num⟩
  · exact ⟨242171, by norm_num⟩
  · exact ⟨243119, by norm_num⟩
  · exact ⟨244157, by norm_num⟩
  · exact ⟨245129, by norm_num⟩
  · exact ⟨246119, by norm_num⟩
  · exact ⟨247067, by norm_num⟩
  · exact ⟨248117, by norm_num⟩
  · exact ⟨249131, by norm_num⟩
  · exact ⟨250049, by norm_num⟩
  · exact ⟨251057, by norm_num⟩
  · exact ⟨252827, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases503 (i : ℕ) (lo : 503 ≤ i) (hi : i ≤ 514) : Row i := by
  interval_cases i
  · exact ⟨253157, by norm_num⟩
  · exact ⟨254039, by norm_num⟩
  · exact ⟨255179, by norm_num⟩
  · exact ⟨256187, by norm_num⟩
  · exact ⟨257219, by norm_num⟩
  · exact ⟨258107, by norm_num⟩
  · exact ⟨259121, by norm_num⟩
  · exact ⟨260189, by norm_num⟩
  · exact ⟨261167, by norm_num⟩
  · exact ⟨262151, by norm_num⟩
  · exact ⟨263267, by norm_num⟩
  · exact ⟨264527, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases515 (i : ℕ) (lo : 515 ≤ i) (hi : i ≤ 526) : Row i := by
  interval_cases i
  · exact ⟨265247, by norm_num⟩
  · exact ⟨266291, by norm_num⟩
  · exact ⟨267299, by norm_num⟩
  · exact ⟨268517, by norm_num⟩
  · exact ⟨269387, by norm_num⟩
  · exact ⟨270461, by norm_num⟩
  · exact ⟨271499, by norm_num⟩
  · exact ⟨272537, by norm_num⟩
  · exact ⟨273641, by norm_num⟩
  · exact ⟨274709, by norm_num⟩
  · exact ⟨275921, by norm_num⟩
  · exact ⟨276779, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases527 (i : ℕ) (lo : 527 ≤ i) (hi : i ≤ 538) : Row i := by
  interval_cases i
  · exact ⟨277787, by norm_num⟩
  · exact ⟨278807, by norm_num⟩
  · exact ⟨280097, by norm_num⟩
  · exact ⟨281189, by norm_num⟩
  · exact ⟨282089, by norm_num⟩
  · exact ⟨283097, by norm_num⟩
  · exact ⟨284129, by norm_num⟩
  · exact ⟨285281, by norm_num⟩
  · exact ⟨286367, by norm_num⟩
  · exact ⟨287501, by norm_num⟩
  · exact ⟨288527, by norm_num⟩
  · exact ⟨289841, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases539 (i : ℕ) (lo : 539 ≤ i) (hi : i ≤ 550) : Row i := by
  interval_cases i
  · exact ⟨290531, by norm_num⟩
  · exact ⟨291647, by norm_num⟩
  · exact ⟨292709, by norm_num⟩
  · exact ⟨293861, by norm_num⟩
  · exact ⟨294947, by norm_num⟩
  · exact ⟨295949, by norm_num⟩
  · exact ⟨297467, by norm_num⟩
  · exact ⟨298157, by norm_num⟩
  · exact ⟨299357, by norm_num⟩
  · exact ⟨300317, by norm_num⟩
  · exact ⟨301487, by norm_num⟩
  · exact ⟨302579, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases551 (i : ℕ) (lo : 551 ≤ i) (hi : i ≤ 562) : Row i := by
  interval_cases i
  · exact ⟨303617, by norm_num⟩
  · exact ⟨304847, by norm_num⟩
  · exact ⟨306167, by norm_num⟩
  · exact ⟨306947, by norm_num⟩
  · exact ⟨308291, by norm_num⟩
  · exact ⟨309269, by norm_num⟩
  · exact ⟨310361, by norm_num⟩
  · exact ⟨311537, by norm_num⟩
  · exact ⟨312551, by norm_num⟩
  · exact ⟨313637, by norm_num⟩
  · exact ⟨314777, by norm_num⟩
  · exact ⟨315881, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases563 (i : ℕ) (lo : 563 ≤ i) (hi : i ≤ 574) : Row i := by
  interval_cases i
  · exact ⟨317087, by norm_num⟩
  · exact ⟨318179, by norm_num⟩
  · exact ⟨319439, by norm_num⟩
  · exact ⟨320387, by norm_num⟩
  · exact ⟨321569, by norm_num⟩
  · exact ⟨322631, by norm_num⟩
  · exact ⟨323801, by norm_num⟩
  · exact ⟨324977, by norm_num⟩
  · exact ⟨326099, by norm_num⟩
  · exact ⟨327209, by norm_num⟩
  · exact ⟨328331, by norm_num⟩
  · exact ⟨329627, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases575 (i : ℕ) (lo : 575 ≤ i) (hi : i ≤ 586) : Row i := by
  interval_cases i
  · exact ⟨330641, by norm_num⟩
  · exact ⟨331841, by norm_num⟩
  · exact ⟨332987, by norm_num⟩
  · exact ⟨334331, by norm_num⟩
  · exact ⟨335381, by norm_num⟩
  · exact ⟨336527, by norm_num⟩
  · exact ⟨337607, by norm_num⟩
  · exact ⟨339137, by norm_num⟩
  · exact ⟨340061, by norm_num⟩
  · exact ⟨341057, by norm_num⟩
  · exact ⟨342239, by norm_num⟩
  · exact ⟨343529, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases587 (i : ℕ) (lo : 587 ≤ i) (hi : i ≤ 598) : Row i := by
  interval_cases i
  · exact ⟨344681, by norm_num⟩
  · exact ⟨345887, by norm_num⟩
  · exact ⟨346961, by norm_num⟩
  · exact ⟨348239, by norm_num⟩
  · exact ⟨349379, by norm_num⟩
  · exact ⟨350561, by norm_num⟩
  · exact ⟨351731, by norm_num⟩
  · exact ⟨352907, by norm_num⟩
  · exact ⟨354041, by norm_num⟩
  · exact ⟨355361, by norm_num⟩
  · exact ⟨356441, by norm_num⟩
  · exact ⟨357611, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases599 (i : ℕ) (lo : 599 ≤ i) (hi : i ≤ 610) : Row i := by
  interval_cases i
  · exact ⟨358859, by norm_num⟩
  · exact ⟨360089, by norm_num⟩
  · exact ⟨361211, by norm_num⟩
  · exact ⟨362429, by norm_num⟩
  · exact ⟨363887, by norm_num⟩
  · exact ⟨364919, by norm_num⟩
  · exact ⟨366029, by norm_num⟩
  · exact ⟨367259, by norm_num⟩
  · exact ⟨368651, by norm_num⟩
  · exact ⟨369791, by norm_num⟩
  · exact ⟨371027, by norm_num⟩
  · exact ⟨372269, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases611 (i : ℕ) (lo : 611 ≤ i) (hi : i ≤ 622) : Row i := by
  interval_cases i
  · exact ⟨373361, by norm_num⟩
  · exact ⟨374639, by norm_num⟩
  · exact ⟨375899, by norm_num⟩
  · exact ⟨377171, by norm_num⟩
  · exact ⟨378239, by norm_num⟩
  · exact ⟨379499, by norm_num⟩
  · exact ⟨380837, by norm_num⟩
  · exact ⟨381989, by norm_num⟩
  · exact ⟨383219, by norm_num⟩
  · exact ⟨384479, by norm_num⟩
  · exact ⟨385661, by norm_num⟩
  · exact ⟨386987, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases623 (i : ℕ) (lo : 623 ≤ i) (hi : i ≤ 634) : Row i := by
  interval_cases i
  · exact ⟨388181, by norm_num⟩
  · exact ⟨389399, by norm_num⟩
  · exact ⟨390671, by norm_num⟩
  · exact ⟨391889, by norm_num⟩
  · exact ⟨393299, by norm_num⟩
  · exact ⟨394409, by norm_num⟩
  · exact ⟨395849, by norm_num⟩
  · exact ⟨397151, by norm_num⟩
  · exact ⟨398339, by norm_num⟩
  · exact ⟨399491, by norm_num⟩
  · exact ⟨400721, by norm_num⟩
  · exact ⟨401957, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases635 (i : ℕ) (lo : 635 ≤ i) (hi : i ≤ 646) : Row i := by
  interval_cases i
  · exact ⟨403241, by norm_num⟩
  · exact ⟨404531, by norm_num⟩
  · exact ⟨405827, by norm_num⟩
  · exact ⟨407177, by norm_num⟩
  · exact ⟨408431, by norm_num⟩
  · exact ⟨409691, by norm_num⟩
  · exact ⟨410999, by norm_num⟩
  · exact ⟨412187, by norm_num⟩
  · exact ⟨413681, by norm_num⟩
  · exact ⟨414767, by norm_num⟩
  · exact ⟨416147, by norm_num⟩
  · exact ⟨417377, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases647 (i : ℕ) (lo : 647 ≤ i) (hi : i ≤ 658) : Row i := by
  interval_cases i
  · exact ⟨418631, by norm_num⟩
  · exact ⟨419927, by norm_num⟩
  · exact ⟨421469, by norm_num⟩
  · exact ⟨422549, by norm_num⟩
  · exact ⟨423989, by norm_num⟩
  · exact ⟨425147, by norm_num⟩
  · exact ⟨426551, by norm_num⟩
  · exact ⟨427787, by norm_num⟩
  · exact ⟨429137, by norm_num⟩
  · exact ⟨430511, by norm_num⟩
  · exact ⟨431657, by norm_num⟩
  · exact ⟨433049, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases659 (i : ℕ) (lo : 659 ≤ i) (hi : i ≤ 670) : Row i := by
  interval_cases i
  · exact ⟨434387, by norm_num⟩
  · exact ⟨435647, by norm_num⟩
  · exact ⟨437111, by norm_num⟩
  · exact ⟨438521, by norm_num⟩
  · exact ⟨440177, by norm_num⟩
  · exact ⟨440939, by norm_num⟩
  · exact ⟨442397, by norm_num⟩
  · exact ⟨443561, by norm_num⟩
  · exact ⟨445019, by norm_num⟩
  · exact ⟨446261, by norm_num⟩
  · exact ⟨447569, by norm_num⟩
  · exact ⟨448997, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases671 (i : ℕ) (lo : 671 ≤ i) (hi : i ≤ 682) : Row i := by
  interval_cases i
  · exact ⟨450257, by norm_num⟩
  · exact ⟨451667, by norm_num⟩
  · exact ⟨453197, by norm_num⟩
  · exact ⟨454451, by norm_num⟩
  · exact ⟨455681, by norm_num⟩
  · exact ⟨457001, by norm_num⟩
  · exact ⟨458399, by norm_num⟩
  · exact ⟨460079, by norm_num⟩
  · exact ⟨461051, by norm_num⟩
  · exact ⟨462419, by norm_num⟩
  · exact ⟨463829, by norm_num⟩
  · exact ⟨465161, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases683 (i : ℕ) (lo : 683 ≤ i) (hi : i ≤ 694) : Row i := by
  interval_cases i
  · exact ⟨466649, by norm_num⟩
  · exact ⟨467867, by norm_num⟩
  · exact ⟨469367, by norm_num⟩
  · exact ⟨470597, by norm_num⟩
  · exact ⟨472247, by norm_num⟩
  · exact ⟨473351, by norm_num⟩
  · exact ⟨474809, by norm_num⟩
  · exact ⟨476477, by norm_num⟩
  · exact ⟨477551, by norm_num⟩
  · exact ⟨479027, by norm_num⟩
  · exact ⟨480341, by norm_num⟩
  · exact ⟨481697, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases695 (i : ℕ) (lo : 695 ≤ i) (hi : i ≤ 706) : Row i := by
  interval_cases i
  · exact ⟨483209, by norm_num⟩
  · exact ⟨484457, by norm_num⟩
  · exact ⟨485831, by norm_num⟩
  · exact ⟨487211, by norm_num⟩
  · exact ⟨488639, by norm_num⟩
  · exact ⟨490001, by norm_num⟩
  · exact ⟨491501, by norm_num⟩
  · exact ⟨493109, by norm_num⟩
  · exact ⟨494267, by norm_num⟩
  · exact ⟨495617, by norm_num⟩
  · exact ⟨497111, by norm_num⟩
  · exact ⟨498467, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 407 ≤ i) (hi : i ≤ 706) : Row i := by
  by_cases hb407 : i ≤ 418
  · exact cases407 i (by omega) hb407
  by_cases hb419 : i ≤ 430
  · exact cases419 i (by omega) hb419
  by_cases hb431 : i ≤ 442
  · exact cases431 i (by omega) hb431
  by_cases hb443 : i ≤ 454
  · exact cases443 i (by omega) hb443
  by_cases hb455 : i ≤ 466
  · exact cases455 i (by omega) hb455
  by_cases hb467 : i ≤ 478
  · exact cases467 i (by omega) hb467
  by_cases hb479 : i ≤ 490
  · exact cases479 i (by omega) hb479
  by_cases hb491 : i ≤ 502
  · exact cases491 i (by omega) hb491
  by_cases hb503 : i ≤ 514
  · exact cases503 i (by omega) hb503
  by_cases hb515 : i ≤ 526
  · exact cases515 i (by omega) hb515
  by_cases hb527 : i ≤ 538
  · exact cases527 i (by omega) hb527
  by_cases hb539 : i ≤ 550
  · exact cases539 i (by omega) hb539
  by_cases hb551 : i ≤ 562
  · exact cases551 i (by omega) hb551
  by_cases hb563 : i ≤ 574
  · exact cases563 i (by omega) hb563
  by_cases hb575 : i ≤ 586
  · exact cases575 i (by omega) hb575
  by_cases hb587 : i ≤ 598
  · exact cases587 i (by omega) hb587
  by_cases hb599 : i ≤ 610
  · exact cases599 i (by omega) hb599
  by_cases hb611 : i ≤ 622
  · exact cases611 i (by omega) hb611
  by_cases hb623 : i ≤ 634
  · exact cases623 i (by omega) hb623
  by_cases hb635 : i ≤ 646
  · exact cases635 i (by omega) hb635
  by_cases hb647 : i ≤ 658
  · exact cases647 i (by omega) hb647
  by_cases hb659 : i ≤ 670
  · exact cases659 i (by omega) hb659
  by_cases hb671 : i ≤ 682
  · exact cases671 i (by omega) hb671
  by_cases hb683 : i ≤ 694
  · exact cases683 i (by omega) hb683
  exact cases695 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a091592_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
