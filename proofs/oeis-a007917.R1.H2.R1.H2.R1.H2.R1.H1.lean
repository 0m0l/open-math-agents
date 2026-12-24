import OMAReductions.R_oeis_a007917_R1_H2_R1_H2_R1_H2_R1

-- A prime strictly between the square and the next multiple of the index.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, i ^ 2 < p ∧ p < i * (i + 1) ∧ p.Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases302 (i : ℕ) (lo : 302 ≤ i) (hi : i ≤ 316) : Row i := by
  interval_cases i
  · exact ⟨91229, by norm_num⟩
  · exact ⟨91811, by norm_num⟩
  · exact ⟨92419, by norm_num⟩
  · exact ⟨93047, by norm_num⟩
  · exact ⟨93637, by norm_num⟩
  · exact ⟨94253, by norm_num⟩
  · exact ⟨94873, by norm_num⟩
  · exact ⟨95483, by norm_num⟩
  · exact ⟨96137, by norm_num⟩
  · exact ⟨96731, by norm_num⟩
  · exact ⟨97367, by norm_num⟩
  · exact ⟨97973, by norm_num⟩
  · exact ⟨98597, by norm_num⟩
  · exact ⟨99233, by norm_num⟩
  · exact ⟨99859, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases317 (i : ℕ) (lo : 317 ≤ i) (hi : i ≤ 331) : Row i := by
  interval_cases i
  · exact ⟨100493, by norm_num⟩
  · exact ⟨101141, by norm_num⟩
  · exact ⟨101771, by norm_num⟩
  · exact ⟨102407, by norm_num⟩
  · exact ⟨103043, by norm_num⟩
  · exact ⟨103687, by norm_num⟩
  · exact ⟨104347, by norm_num⟩
  · exact ⟨104987, by norm_num⟩
  · exact ⟨105649, by norm_num⟩
  · exact ⟨106277, by norm_num⟩
  · exact ⟨106937, by norm_num⟩
  · exact ⟨107599, by norm_num⟩
  · exact ⟨108247, by norm_num⟩
  · exact ⟨108907, by norm_num⟩
  · exact ⟨109567, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases332 (i : ℕ) (lo : 332 ≤ i) (hi : i ≤ 346) : Row i := by
  interval_cases i
  · exact ⟨110233, by norm_num⟩
  · exact ⟨110899, by norm_num⟩
  · exact ⟨111577, by norm_num⟩
  · exact ⟨112237, by norm_num⟩
  · exact ⟨112901, by norm_num⟩
  · exact ⟨113591, by norm_num⟩
  · exact ⟨114259, by norm_num⟩
  · exact ⟨114941, by norm_num⟩
  · exact ⟨115601, by norm_num⟩
  · exact ⟨116293, by norm_num⟩
  · exact ⟨116969, by norm_num⟩
  · exact ⟨117659, by norm_num⟩
  · exact ⟨118343, by norm_num⟩
  · exact ⟨119027, by norm_num⟩
  · exact ⟨119723, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases347 (i : ℕ) (lo : 347 ≤ i) (hi : i ≤ 361) : Row i := by
  interval_cases i
  · exact ⟨120413, by norm_num⟩
  · exact ⟨121123, by norm_num⟩
  · exact ⟨121843, by norm_num⟩
  · exact ⟨122501, by norm_num⟩
  · exact ⟨123203, by norm_num⟩
  · exact ⟨123911, by norm_num⟩
  · exact ⟨124633, by norm_num⟩
  · exact ⟨125329, by norm_num⟩
  · exact ⟨126031, by norm_num⟩
  · exact ⟨126739, by norm_num⟩
  · exact ⟨127453, by norm_num⟩
  · exact ⟨128173, by norm_num⟩
  · exact ⟨128903, by norm_num⟩
  · exact ⟨129607, by norm_num⟩
  · exact ⟨130337, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases362 (i : ℕ) (lo : 362 ≤ i) (hi : i ≤ 376) : Row i := by
  interval_cases i
  · exact ⟨131059, by norm_num⟩
  · exact ⟨131771, by norm_num⟩
  · exact ⟨132499, by norm_num⟩
  · exact ⟨133241, by norm_num⟩
  · exact ⟨133963, by norm_num⟩
  · exact ⟨134699, by norm_num⟩
  · exact ⟨135427, by norm_num⟩
  · exact ⟨136163, by norm_num⟩
  · exact ⟨136943, by norm_num⟩
  · exact ⟨137653, by norm_num⟩
  · exact ⟨138389, by norm_num⟩
  · exact ⟨139133, by norm_num⟩
  · exact ⟨139883, by norm_num⟩
  · exact ⟨140627, by norm_num⟩
  · exact ⟨141397, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases377 (i : ℕ) (lo : 377 ≤ i) (hi : i ≤ 391) : Row i := by
  interval_cases i
  · exact ⟨142151, by norm_num⟩
  · exact ⟨142897, by norm_num⟩
  · exact ⟨143651, by norm_num⟩
  · exact ⟨144407, by norm_num⟩
  · exact ⟨145177, by norm_num⟩
  · exact ⟨145931, by norm_num⟩
  · exact ⟨146701, by norm_num⟩
  · exact ⟨147457, by norm_num⟩
  · exact ⟨148229, by norm_num⟩
  · exact ⟨148997, by norm_num⟩
  · exact ⟨149771, by norm_num⟩
  · exact ⟨150551, by norm_num⟩
  · exact ⟨151337, by norm_num⟩
  · exact ⟨152111, by norm_num⟩
  · exact ⟨152897, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases392 (i : ℕ) (lo : 392 ≤ i) (hi : i ≤ 406) : Row i := by
  interval_cases i
  · exact ⟨153689, by norm_num⟩
  · exact ⟨154459, by norm_num⟩
  · exact ⟨155251, by norm_num⟩
  · exact ⟨156041, by norm_num⟩
  · exact ⟨156817, by norm_num⟩
  · exact ⟨157627, by norm_num⟩
  · exact ⟨158407, by norm_num⟩
  · exact ⟨159209, by norm_num⟩
  · exact ⟨160001, by norm_num⟩
  · exact ⟨160807, by norm_num⟩
  · exact ⟨161611, by norm_num⟩
  · exact ⟨162413, by norm_num⟩
  · exact ⟨163223, by norm_num⟩
  · exact ⟨164039, by norm_num⟩
  · exact ⟨164837, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases407 (i : ℕ) (lo : 407 ≤ i) (hi : i ≤ 421) : Row i := by
  interval_cases i
  · exact ⟨165653, by norm_num⟩
  · exact ⟨166471, by norm_num⟩
  · exact ⟨167309, by norm_num⟩
  · exact ⟨168109, by norm_num⟩
  · exact ⟨168937, by norm_num⟩
  · exact ⟨169751, by norm_num⟩
  · exact ⟨170579, by norm_num⟩
  · exact ⟨171401, by norm_num⟩
  · exact ⟨172243, by norm_num⟩
  · exact ⟨173059, by norm_num⟩
  · exact ⟨173891, by norm_num⟩
  · exact ⟨174737, by norm_num⟩
  · exact ⟨175573, by norm_num⟩
  · exact ⟨176401, by norm_num⟩
  · exact ⟨177257, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases422 (i : ℕ) (lo : 422 ≤ i) (hi : i ≤ 436) : Row i := by
  interval_cases i
  · exact ⟨178091, by norm_num⟩
  · exact ⟨178931, by norm_num⟩
  · exact ⟨179779, by norm_num⟩
  · exact ⟨180629, by norm_num⟩
  · exact ⟨181499, by norm_num⟩
  · exact ⟨182333, by norm_num⟩
  · exact ⟨183191, by norm_num⟩
  · exact ⟨184043, by norm_num⟩
  · exact ⟨184901, by norm_num⟩
  · exact ⟨185767, by norm_num⟩
  · exact ⟨186629, by norm_num⟩
  · exact ⟨187507, by norm_num⟩
  · exact ⟨188359, by norm_num⟩
  · exact ⟨189229, by norm_num⟩
  · exact ⟨190097, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases437 (i : ℕ) (lo : 437 ≤ i) (hi : i ≤ 451) : Row i := by
  interval_cases i
  · exact ⟨190979, by norm_num⟩
  · exact ⟨191861, by norm_num⟩
  · exact ⟨192737, by norm_num⟩
  · exact ⟨193601, by norm_num⟩
  · exact ⟨194483, by norm_num⟩
  · exact ⟨195389, by norm_num⟩
  · exact ⟨196271, by norm_num⟩
  · exact ⟨197137, by norm_num⟩
  · exact ⟨198031, by norm_num⟩
  · exact ⟨198929, by norm_num⟩
  · exact ⟨199811, by norm_num⟩
  · exact ⟨200713, by norm_num⟩
  · exact ⟨201611, by norm_num⟩
  · exact ⟨202519, by norm_num⟩
  · exact ⟨203417, by norm_num⟩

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

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 302 ≤ i) (hi : i ≤ 601) : Row i := by
  by_cases hb302 : i ≤ 316
  · exact cases302 i (by omega) hb302
  by_cases hb317 : i ≤ 331
  · exact cases317 i (by omega) hb317
  by_cases hb332 : i ≤ 346
  · exact cases332 i (by omega) hb332
  by_cases hb347 : i ≤ 361
  · exact cases347 i (by omega) hb347
  by_cases hb362 : i ≤ 376
  · exact cases362 i (by omega) hb362
  by_cases hb377 : i ≤ 391
  · exact cases377 i (by omega) hb377
  by_cases hb392 : i ≤ 406
  · exact cases392 i (by omega) hb392
  by_cases hb407 : i ≤ 421
  · exact cases407 i (by omega) hb407
  by_cases hb422 : i ≤ 436
  · exact cases422 i (by omega) hb422
  by_cases hb437 : i ≤ 451
  · exact cases437 i (by omega) hb437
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
  exact cases587 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a007917_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi
  obtain ⟨p, hs, ht, hp⟩ := allCases m (by omega) hhi
  exact ⟨p, Finset.mem_Ioo.mpr ⟨hs, ht⟩, hp⟩
