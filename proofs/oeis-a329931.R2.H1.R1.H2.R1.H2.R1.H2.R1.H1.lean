import OMAReductions.R_oeis_a329931_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- A prime strictly between the lower endpoint and the cube.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i^3-i < p ∧ p < i^3

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases465 (i : ℕ) (lo : 465 ≤ i) (hi : i ≤ 470) : Row i := by
  interval_cases i
  · exact ⟨100544161, by norm_num⟩
  · exact ⟨101194231, by norm_num⟩
  · exact ⟨101847103, by norm_num⟩
  · exact ⟨102502781, by norm_num⟩
  · exact ⟨103161269, by norm_num⟩
  · exact ⟨103822531, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases471 (i : ℕ) (lo : 471 ≤ i) (hi : i ≤ 476) : Row i := by
  interval_cases i
  · exact ⟨104486663, by norm_num⟩
  · exact ⟨105153577, by norm_num⟩
  · exact ⟨105823379, by norm_num⟩
  · exact ⟨106496011, by norm_num⟩
  · exact ⟨107171411, by norm_num⟩
  · exact ⟨107849761, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases477 (i : ℕ) (lo : 477 ≤ i) (hi : i ≤ 482) : Row i := by
  interval_cases i
  · exact ⟨108530857, by norm_num⟩
  · exact ⟨109214923, by norm_num⟩
  · exact ⟨109901761, by norm_num⟩
  · exact ⟨110591527, by norm_num⟩
  · exact ⟨111284171, by norm_num⟩
  · exact ⟨111979687, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases483 (i : ℕ) (lo : 483 ≤ i) (hi : i ≤ 488) : Row i := by
  interval_cases i
  · exact ⟨112678133, by norm_num⟩
  · exact ⟨113379451, by norm_num⟩
  · exact ⟨114083653, by norm_num⟩
  · exact ⟨114790771, by norm_num⟩
  · exact ⟨115500821, by norm_num⟩
  · exact ⟨116213791, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases489 (i : ℕ) (lo : 489 ≤ i) (hi : i ≤ 494) : Row i := by
  interval_cases i
  · exact ⟨116929691, by norm_num⟩
  · exact ⟨117648511, by norm_num⟩
  · exact ⟨118370281, by norm_num⟩
  · exact ⟨119095001, by norm_num⟩
  · exact ⟨119822669, by norm_num⟩
  · exact ⟨120553291, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases495 (i : ℕ) (lo : 495 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact ⟨121286887, by norm_num⟩
  · exact ⟨122023457, by norm_num⟩
  · exact ⟨122762977, by norm_num⟩
  · exact ⟨123505517, by norm_num⟩
  · exact ⟨124251047, by norm_num⟩
  · exact ⟨124999507, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 506) : Row i := by
  interval_cases i
  · exact ⟨125751013, by norm_num⟩
  · exact ⟨126505559, by norm_num⟩
  · exact ⟨127263047, by norm_num⟩
  · exact ⟨128023561, by norm_num⟩
  · exact ⟨128787151, by norm_num⟩
  · exact ⟨129553741, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases507 (i : ℕ) (lo : 507 ≤ i) (hi : i ≤ 512) : Row i := by
  interval_cases i
  · exact ⟨130323341, by norm_num⟩
  · exact ⟨131096039, by norm_num⟩
  · exact ⟨131871739, by norm_num⟩
  · exact ⟨132650491, by norm_num⟩
  · exact ⟨133432333, by norm_num⟩
  · exact ⟨134217221, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases513 (i : ℕ) (lo : 513 ≤ i) (hi : i ≤ 518) : Row i := by
  interval_cases i
  · exact ⟨135005219, by norm_num⟩
  · exact ⟨135796247, by norm_num⟩
  · exact ⟨136590451, by norm_num⟩
  · exact ⟨137387581, by norm_num⟩
  · exact ⟨138187919, by norm_num⟩
  · exact ⟨138991319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases519 (i : ℕ) (lo : 519 ≤ i) (hi : i ≤ 524) : Row i := by
  interval_cases i
  · exact ⟨139797857, by norm_num⟩
  · exact ⟨140607517, by norm_num⟩
  · exact ⟨141420241, by norm_num⟩
  · exact ⟨142236137, by norm_num⟩
  · exact ⟨143055151, by norm_num⟩
  · exact ⟨143877317, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases525 (i : ℕ) (lo : 525 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  · exact ⟨144702601, by norm_num⟩
  · exact ⟨145531063, by norm_num⟩
  · exact ⟨146362663, by norm_num⟩
  · exact ⟨147197431, by norm_num⟩
  · exact ⟨148035389, by norm_num⟩
  · exact ⟨148876489, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 536) : Row i := by
  interval_cases i
  · exact ⟨149720783, by norm_num⟩
  · exact ⟨150568237, by norm_num⟩
  · exact ⟨151418909, by norm_num⟩
  · exact ⟨152272781, by norm_num⟩
  · exact ⟨153129881, by norm_num⟩
  · exact ⟨153990127, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases537 (i : ℕ) (lo : 537 ≤ i) (hi : i ≤ 542) : Row i := by
  interval_cases i
  · exact ⟨154853639, by norm_num⟩
  · exact ⟨155720351, by norm_num⟩
  · exact ⟨156590297, by norm_num⟩
  · exact ⟨157463461, by norm_num⟩
  · exact ⟨158339899, by norm_num⟩
  · exact ⟨159219551, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases543 (i : ℕ) (lo : 543 ≤ i) (hi : i ≤ 548) : Row i := by
  interval_cases i
  · exact ⟨160102483, by norm_num⟩
  · exact ⟨160988687, by norm_num⟩
  · exact ⟨161878091, by norm_num⟩
  · exact ⟨162770819, by norm_num⟩
  · exact ⟨163666777, by norm_num⟩
  · exact ⟨164566063, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases549 (i : ℕ) (lo : 549 ≤ i) (hi : i ≤ 554) : Row i := by
  interval_cases i
  · exact ⟨165468613, by norm_num⟩
  · exact ⟨166374463, by norm_num⟩
  · exact ⟨167283607, by norm_num⟩
  · exact ⟨168196073, by norm_num⟩
  · exact ⟨169111829, by norm_num⟩
  · exact ⟨170030911, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases555 (i : ℕ) (lo : 555 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  · exact ⟨170953327, by norm_num⟩
  · exact ⟨171879067, by norm_num⟩
  · exact ⟨172808137, by norm_num⟩
  · exact ⟨173740571, by norm_num⟩
  · exact ⟨174676349, by norm_num⟩
  · exact ⟨175615469, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 566) : Row i := by
  interval_cases i
  · exact ⟨176557921, by norm_num⟩
  · exact ⟨177503771, by norm_num⟩
  · exact ⟨178453003, by norm_num⟩
  · exact ⟨179405609, by norm_num⟩
  · exact ⟨180361603, by norm_num⟩
  · exact ⟨181320941, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases567 (i : ℕ) (lo : 567 ≤ i) (hi : i ≤ 572) : Row i := by
  interval_cases i
  · exact ⟨182283697, by norm_num⟩
  · exact ⟨183249881, by norm_num⟩
  · exact ⟨184219499, by norm_num⟩
  · exact ⟨185192431, by norm_num⟩
  · exact ⟨186168847, by norm_num⟩
  · exact ⟨187148681, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases573 (i : ℕ) (lo : 573 ≤ i) (hi : i ≤ 578) : Row i := by
  interval_cases i
  · exact ⟨188131981, by norm_num⟩
  · exact ⟨189118651, by norm_num⟩
  · exact ⟨190108837, by norm_num⟩
  · exact ⟨191102419, by norm_num⟩
  · exact ⟨192099461, by norm_num⟩
  · exact ⟨193099987, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases579 (i : ℕ) (lo : 579 ≤ i) (hi : i ≤ 584) : Row i := by
  interval_cases i
  · exact ⟨194103971, by norm_num⟩
  · exact ⟨195111421, by norm_num⟩
  · exact ⟨196122373, by norm_num⟩
  · exact ⟨197136803, by norm_num⟩
  · exact ⟨198154753, by norm_num⟩
  · exact ⟨199176121, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases585 (i : ℕ) (lo : 585 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  · exact ⟨200201041, by norm_num⟩
  · exact ⟨201229481, by norm_num⟩
  · exact ⟨202261417, by norm_num⟩
  · exact ⟨203296909, by norm_num⟩
  · exact ⟨204335891, by norm_num⟩
  · exact ⟨205378423, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 596) : Row i := by
  interval_cases i
  · exact ⟨206424481, by norm_num⟩
  · exact ⟨207474101, by norm_num⟩
  · exact ⟨208527283, by norm_num⟩
  · exact ⟨209583991, by norm_num⟩
  · exact ⟨210644311, by norm_num⟩
  · exact ⟨211708151, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases597 (i : ℕ) (lo : 597 ≤ i) (hi : i ≤ 602) : Row i := by
  interval_cases i
  · exact ⟨212775601, by norm_num⟩
  · exact ⟨213846599, by norm_num⟩
  · exact ⟨214921207, by norm_num⟩
  · exact ⟨215999411, by norm_num⟩
  · exact ⟨217081217, by norm_num⟩
  · exact ⟨218166671, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases603 (i : ℕ) (lo : 603 ≤ i) (hi : i ≤ 608) : Row i := by
  interval_cases i
  · exact ⟨219255661, by norm_num⟩
  · exact ⟨220348273, by norm_num⟩
  · exact ⟨221444521, by norm_num⟩
  · exact ⟨222544423, by norm_num⟩
  · exact ⟨223647947, by norm_num⟩
  · exact ⟨224755117, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases609 (i : ℕ) (lo : 609 ≤ i) (hi : i ≤ 614) : Row i := by
  interval_cases i
  · exact ⟨225865963, by norm_num⟩
  · exact ⟨226980407, by norm_num⟩
  · exact ⟨228098569, by norm_num⟩
  · exact ⟨229220377, by norm_num⟩
  · exact ⟨230345807, by norm_num⟩
  · exact ⟨231474949, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases615 (i : ℕ) (lo : 615 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  · exact ⟨232607891, by norm_num⟩
  · exact ⟨233744293, by norm_num⟩
  · exact ⟨234884497, by norm_num⟩
  · exact ⟨236028421, by norm_num⟩
  · exact ⟨237176041, by norm_num⟩
  · exact ⟨238327391, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 626) : Row i := by
  interval_cases i
  · exact ⟨239482447, by norm_num⟩
  · exact ⟨240641227, by norm_num⟩
  · exact ⟨241803763, by norm_num⟩
  · exact ⟨242970017, by norm_num⟩
  · exact ⟨244140019, by norm_num⟩
  · exact ⟨245313751, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases627 (i : ℕ) (lo : 627 ≤ i) (hi : i ≤ 632) : Row i := by
  interval_cases i
  · exact ⟨246491269, by norm_num⟩
  · exact ⟨247672549, by norm_num⟩
  · exact ⟨248857561, by norm_num⟩
  · exact ⟨250046383, by norm_num⟩
  · exact ⟨251238961, by norm_num⟩
  · exact ⟨252435361, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases633 (i : ℕ) (lo : 633 ≤ i) (hi : i ≤ 638) : Row i := by
  interval_cases i
  · exact ⟨253635523, by norm_num⟩
  · exact ⟨254839511, by norm_num⟩
  · exact ⟨256047257, by norm_num⟩
  · exact ⟨257258831, by norm_num⟩
  · exact ⟨258474241, by norm_num⟩
  · exact ⟨259693451, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases639 (i : ℕ) (lo : 639 ≤ i) (hi : i ≤ 644) : Row i := by
  interval_cases i
  · exact ⟨260916529, by norm_num⟩
  · exact ⟨262143391, by norm_num⟩
  · exact ⟨263374121, by norm_num⟩
  · exact ⟨264608647, by norm_num⟩
  · exact ⟨265847081, by norm_num⟩
  · exact ⟨267089353, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases645 (i : ℕ) (lo : 645 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  · exact ⟨268335491, by norm_num⟩
  · exact ⟨269585501, by norm_num⟩
  · exact ⟨270839377, by norm_num⟩
  · exact ⟨272097151, by norm_num⟩
  · exact ⟨273358817, by norm_num⟩
  · exact ⟨274624351, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 656) : Row i := by
  interval_cases i
  · exact ⟨275893811, by norm_num⟩
  · exact ⟨277167161, by norm_num⟩
  · exact ⟨278444459, by norm_num⟩
  · exact ⟨279725639, by norm_num⟩
  · exact ⟨281010721, by norm_num⟩
  · exact ⟨282299761, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases657 (i : ℕ) (lo : 657 ≤ i) (hi : i ≤ 662) : Row i := by
  interval_cases i
  · exact ⟨283592747, by norm_num⟩
  · exact ⟨284889691, by norm_num⟩
  · exact ⟨286190573, by norm_num⟩
  · exact ⟨287495353, by norm_num⟩
  · exact ⟨288804137, by norm_num⟩
  · exact ⟨290116877, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases663 (i : ℕ) (lo : 663 ≤ i) (hi : i ≤ 668) : Row i := by
  interval_cases i
  · exact ⟨291433589, by norm_num⟩
  · exact ⟨292754347, by norm_num⟩
  · exact ⟨294078991, by norm_num⟩
  · exact ⟨295407647, by norm_num⟩
  · exact ⟨296740313, by norm_num⟩
  · exact ⟨298076969, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases669 (i : ℕ) (lo : 669 ≤ i) (hi : i ≤ 674) : Row i := by
  interval_cases i
  · exact ⟨299417669, by norm_num⟩
  · exact ⟨300762331, by norm_num⟩
  · exact ⟨302111053, by norm_num⟩
  · exact ⟨303463781, by norm_num⟩
  · exact ⟨304820561, by norm_num⟩
  · exact ⟨306181361, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases675 (i : ℕ) (lo : 675 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact ⟨307546219, by norm_num⟩
  · exact ⟨308915119, by norm_num⟩
  · exact ⟨310288061, by norm_num⟩
  · exact ⟨311665087, by norm_num⟩
  · exact ⟨313046191, by norm_num⟩
  · exact ⟨314431333, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 686) : Row i := by
  interval_cases i
  · exact ⟨315820573, by norm_num⟩
  · exact ⟨317213887, by norm_num⟩
  · exact ⟨318611309, by norm_num⟩
  · exact ⟨320012821, by norm_num⟩
  · exact ⟨321418441, by norm_num⟩
  · exact ⟨322828171, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases687 (i : ℕ) (lo : 687 ≤ i) (hi : i ≤ 692) : Row i := by
  interval_cases i
  · exact ⟨324242027, by norm_num⟩
  · exact ⟨325660003, by norm_num⟩
  · exact ⟨327082081, by norm_num⟩
  · exact ⟨328508321, by norm_num⟩
  · exact ⟨329938723, by norm_num⟩
  · exact ⟨331373219, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases693 (i : ℕ) (lo : 693 ≤ i) (hi : i ≤ 698) : Row i := by
  interval_cases i
  · exact ⟨332811881, by norm_num⟩
  · exact ⟨334254703, by norm_num⟩
  · exact ⟨335701687, by norm_num⟩
  · exact ⟨337152841, by norm_num⟩
  · exact ⟨338608181, by norm_num⟩
  · exact ⟨340067699, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases699 (i : ℕ) (lo : 699 ≤ i) (hi : i ≤ 704) : Row i := by
  interval_cases i
  · exact ⟨341531447, by norm_num⟩
  · exact ⟨342999329, by norm_num⟩
  · exact ⟨344471419, by norm_num⟩
  · exact ⟨345947711, by norm_num⟩
  · exact ⟨347428231, by norm_num⟩
  · exact ⟨348913003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases705 (i : ℕ) (lo : 705 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact ⟨350401937, by norm_num⟩
  · exact ⟨351895127, by norm_num⟩
  · exact ⟨353392547, by norm_num⟩
  · exact ⟨354894233, by norm_num⟩
  · exact ⟨356400151, by norm_num⟩
  · exact ⟨357910297, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 716) : Row i := by
  interval_cases i
  · exact ⟨359424733, by norm_num⟩
  · exact ⟨360943417, by norm_num⟩
  · exact ⟨362466409, by norm_num⟩
  · exact ⟨363993671, by norm_num⟩
  · exact ⟨365525201, by norm_num⟩
  · exact ⟨367061003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases717 (i : ℕ) (lo : 717 ≤ i) (hi : i ≤ 722) : Row i := by
  interval_cases i
  · exact ⟨368601127, by norm_num⟩
  · exact ⟨370145533, by norm_num⟩
  · exact ⟨371694287, by norm_num⟩
  · exact ⟨373247297, by norm_num⟩
  · exact ⟨374804693, by norm_num⟩
  · exact ⟨376366327, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases723 (i : ℕ) (lo : 723 ≤ i) (hi : i ≤ 728) : Row i := by
  interval_cases i
  · exact ⟨377932351, by norm_num⟩
  · exact ⟨379502723, by norm_num⟩
  · exact ⟨381077413, by norm_num⟩
  · exact ⟨382656511, by norm_num⟩
  · exact ⟨384239861, by norm_num⟩
  · exact ⟨385827647, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases729 (i : ℕ) (lo : 729 ≤ i) (hi : i ≤ 734) : Row i := by
  interval_cases i
  · exact ⟨387419761, by norm_num⟩
  · exact ⟨389016283, by norm_num⟩
  · exact ⟨390617167, by norm_num⟩
  · exact ⟨392222437, by norm_num⟩
  · exact ⟨393832121, by norm_num⟩
  · exact ⟨395446237, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases735 (i : ℕ) (lo : 735 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact ⟨397064671, by norm_num⟩
  · exact ⟨398687533, by norm_num⟩
  · exact ⟨400314841, by norm_num⟩
  · exact ⟨401946553, by norm_num⟩
  · exact ⟨403582681, by norm_num⟩
  · exact ⟨405223267, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 746) : Row i := by
  interval_cases i
  · exact ⟨406868281, by norm_num⟩
  · exact ⟨408517757, by norm_num⟩
  · exact ⟨410171681, by norm_num⟩
  · exact ⟨411830059, by norm_num⟩
  · exact ⟨413492881, by norm_num⟩
  · exact ⟨415160191, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases747 (i : ℕ) (lo : 747 ≤ i) (hi : i ≤ 752) : Row i := by
  interval_cases i
  · exact ⟨416831999, by norm_num⟩
  · exact ⟨418508273, by norm_num⟩
  · exact ⟨420189083, by norm_num⟩
  · exact ⟨421874251, by norm_num⟩
  · exact ⟨423564077, by norm_num⟩
  · exact ⟨425258257, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases753 (i : ℕ) (lo : 753 ≤ i) (hi : i ≤ 758) : Row i := by
  interval_cases i
  · exact ⟨426957049, by norm_num⟩
  · exact ⟨428660327, by norm_num⟩
  · exact ⟨430368137, by norm_num⟩
  · exact ⟨432080471, by norm_num⟩
  · exact ⟨433797337, by norm_num⟩
  · exact ⟨435518771, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases759 (i : ℕ) (lo : 759 ≤ i) (hi : i ≤ 764) : Row i := by
  interval_cases i
  · exact ⟨437244721, by norm_num⟩
  · exact ⟨438975247, by norm_num⟩
  · exact ⟨440710321, by norm_num⟩
  · exact ⟨442450003, by norm_num⟩
  · exact ⟨444194197, by norm_num⟩
  · exact ⟨445942993, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 465 ≤ i) (hi : i ≤ 764) : Row i := by
  by_cases hb465 : i ≤ 470
  · exact cases465 i (by omega) hb465
  by_cases hb471 : i ≤ 476
  · exact cases471 i (by omega) hb471
  by_cases hb477 : i ≤ 482
  · exact cases477 i (by omega) hb477
  by_cases hb483 : i ≤ 488
  · exact cases483 i (by omega) hb483
  by_cases hb489 : i ≤ 494
  · exact cases489 i (by omega) hb489
  by_cases hb495 : i ≤ 500
  · exact cases495 i (by omega) hb495
  by_cases hb501 : i ≤ 506
  · exact cases501 i (by omega) hb501
  by_cases hb507 : i ≤ 512
  · exact cases507 i (by omega) hb507
  by_cases hb513 : i ≤ 518
  · exact cases513 i (by omega) hb513
  by_cases hb519 : i ≤ 524
  · exact cases519 i (by omega) hb519
  by_cases hb525 : i ≤ 530
  · exact cases525 i (by omega) hb525
  by_cases hb531 : i ≤ 536
  · exact cases531 i (by omega) hb531
  by_cases hb537 : i ≤ 542
  · exact cases537 i (by omega) hb537
  by_cases hb543 : i ≤ 548
  · exact cases543 i (by omega) hb543
  by_cases hb549 : i ≤ 554
  · exact cases549 i (by omega) hb549
  by_cases hb555 : i ≤ 560
  · exact cases555 i (by omega) hb555
  by_cases hb561 : i ≤ 566
  · exact cases561 i (by omega) hb561
  by_cases hb567 : i ≤ 572
  · exact cases567 i (by omega) hb567
  by_cases hb573 : i ≤ 578
  · exact cases573 i (by omega) hb573
  by_cases hb579 : i ≤ 584
  · exact cases579 i (by omega) hb579
  by_cases hb585 : i ≤ 590
  · exact cases585 i (by omega) hb585
  by_cases hb591 : i ≤ 596
  · exact cases591 i (by omega) hb591
  by_cases hb597 : i ≤ 602
  · exact cases597 i (by omega) hb597
  by_cases hb603 : i ≤ 608
  · exact cases603 i (by omega) hb603
  by_cases hb609 : i ≤ 614
  · exact cases609 i (by omega) hb609
  by_cases hb615 : i ≤ 620
  · exact cases615 i (by omega) hb615
  by_cases hb621 : i ≤ 626
  · exact cases621 i (by omega) hb621
  by_cases hb627 : i ≤ 632
  · exact cases627 i (by omega) hb627
  by_cases hb633 : i ≤ 638
  · exact cases633 i (by omega) hb633
  by_cases hb639 : i ≤ 644
  · exact cases639 i (by omega) hb639
  by_cases hb645 : i ≤ 650
  · exact cases645 i (by omega) hb645
  by_cases hb651 : i ≤ 656
  · exact cases651 i (by omega) hb651
  by_cases hb657 : i ≤ 662
  · exact cases657 i (by omega) hb657
  by_cases hb663 : i ≤ 668
  · exact cases663 i (by omega) hb663
  by_cases hb669 : i ≤ 674
  · exact cases669 i (by omega) hb669
  by_cases hb675 : i ≤ 680
  · exact cases675 i (by omega) hb675
  by_cases hb681 : i ≤ 686
  · exact cases681 i (by omega) hb681
  by_cases hb687 : i ≤ 692
  · exact cases687 i (by omega) hb687
  by_cases hb693 : i ≤ 698
  · exact cases693 i (by omega) hb693
  by_cases hb699 : i ≤ 704
  · exact cases699 i (by omega) hb699
  by_cases hb705 : i ≤ 710
  · exact cases705 i (by omega) hb705
  by_cases hb711 : i ≤ 716
  · exact cases711 i (by omega) hb711
  by_cases hb717 : i ≤ 722
  · exact cases717 i (by omega) hb717
  by_cases hb723 : i ≤ 728
  · exact cases723 i (by omega) hb723
  by_cases hb729 : i ≤ 734
  · exact cases729 i (by omega) hb729
  by_cases hb735 : i ≤ 740
  · exact cases735 i (by omega) hb735
  by_cases hb741 : i ≤ 746
  · exact cases741 i (by omega) hb741
  by_cases hb747 : i ≤ 752
  · exact cases747 i (by omega) hb747
  by_cases hb753 : i ≤ 758
  · exact cases753 i (by omega) hb753
  exact cases759 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a329931_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
