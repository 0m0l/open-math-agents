import OMAReductions.R_oeis_a188542_R1_H2_R1_H2_R1_H2_R1

-- Search upwards from n cubed minus n for a prime in the closed interval.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i^3 - i ≤ p ∧ p ≤ i^3+i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 655) : Row i := by
  interval_cases i
  · exact ⟨275893811, by norm_num⟩
  · exact ⟨277167161, by norm_num⟩
  · exact ⟨278444459, by norm_num⟩
  · exact ⟨279725639, by norm_num⟩
  · exact ⟨281010721, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases656 (i : ℕ) (lo : 656 ≤ i) (hi : i ≤ 660) : Row i := by
  interval_cases i
  · exact ⟨282299761, by norm_num⟩
  · exact ⟨283592747, by norm_num⟩
  · exact ⟨284889691, by norm_num⟩
  · exact ⟨286190573, by norm_num⟩
  · exact ⟨287495353, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases661 (i : ℕ) (lo : 661 ≤ i) (hi : i ≤ 665) : Row i := by
  interval_cases i
  · exact ⟨288804137, by norm_num⟩
  · exact ⟨290116877, by norm_num⟩
  · exact ⟨291433589, by norm_num⟩
  · exact ⟨292754347, by norm_num⟩
  · exact ⟨294078991, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases666 (i : ℕ) (lo : 666 ≤ i) (hi : i ≤ 670) : Row i := by
  interval_cases i
  · exact ⟨295407647, by norm_num⟩
  · exact ⟨296740313, by norm_num⟩
  · exact ⟨298076969, by norm_num⟩
  · exact ⟨299417669, by norm_num⟩
  · exact ⟨300762331, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases671 (i : ℕ) (lo : 671 ≤ i) (hi : i ≤ 675) : Row i := by
  interval_cases i
  · exact ⟨302111053, by norm_num⟩
  · exact ⟨303463781, by norm_num⟩
  · exact ⟨304820561, by norm_num⟩
  · exact ⟨306181361, by norm_num⟩
  · exact ⟨307546219, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases676 (i : ℕ) (lo : 676 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact ⟨308915119, by norm_num⟩
  · exact ⟨310288061, by norm_num⟩
  · exact ⟨311665087, by norm_num⟩
  · exact ⟨313046191, by norm_num⟩
  · exact ⟨314431333, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 685) : Row i := by
  interval_cases i
  · exact ⟨315820573, by norm_num⟩
  · exact ⟨317213887, by norm_num⟩
  · exact ⟨318611309, by norm_num⟩
  · exact ⟨320012821, by norm_num⟩
  · exact ⟨321418441, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases686 (i : ℕ) (lo : 686 ≤ i) (hi : i ≤ 690) : Row i := by
  interval_cases i
  · exact ⟨322828171, by norm_num⟩
  · exact ⟨324242027, by norm_num⟩
  · exact ⟨325660003, by norm_num⟩
  · exact ⟨327082081, by norm_num⟩
  · exact ⟨328508321, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases691 (i : ℕ) (lo : 691 ≤ i) (hi : i ≤ 695) : Row i := by
  interval_cases i
  · exact ⟨329938723, by norm_num⟩
  · exact ⟨331373219, by norm_num⟩
  · exact ⟨332811881, by norm_num⟩
  · exact ⟨334254703, by norm_num⟩
  · exact ⟨335701687, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases696 (i : ℕ) (lo : 696 ≤ i) (hi : i ≤ 700) : Row i := by
  interval_cases i
  · exact ⟨337152841, by norm_num⟩
  · exact ⟨338608181, by norm_num⟩
  · exact ⟨340067699, by norm_num⟩
  · exact ⟨341531447, by norm_num⟩
  · exact ⟨342999329, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases701 (i : ℕ) (lo : 701 ≤ i) (hi : i ≤ 705) : Row i := by
  interval_cases i
  · exact ⟨344471419, by norm_num⟩
  · exact ⟨345947711, by norm_num⟩
  · exact ⟨347428231, by norm_num⟩
  · exact ⟨348913003, by norm_num⟩
  · exact ⟨350401937, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases706 (i : ℕ) (lo : 706 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact ⟨351895127, by norm_num⟩
  · exact ⟨353392547, by norm_num⟩
  · exact ⟨354894233, by norm_num⟩
  · exact ⟨356400151, by norm_num⟩
  · exact ⟨357910297, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 715) : Row i := by
  interval_cases i
  · exact ⟨359424733, by norm_num⟩
  · exact ⟨360943417, by norm_num⟩
  · exact ⟨362466409, by norm_num⟩
  · exact ⟨363993671, by norm_num⟩
  · exact ⟨365525201, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases716 (i : ℕ) (lo : 716 ≤ i) (hi : i ≤ 720) : Row i := by
  interval_cases i
  · exact ⟨367061003, by norm_num⟩
  · exact ⟨368601127, by norm_num⟩
  · exact ⟨370145533, by norm_num⟩
  · exact ⟨371694287, by norm_num⟩
  · exact ⟨373247297, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases721 (i : ℕ) (lo : 721 ≤ i) (hi : i ≤ 725) : Row i := by
  interval_cases i
  · exact ⟨374804693, by norm_num⟩
  · exact ⟨376366327, by norm_num⟩
  · exact ⟨377932351, by norm_num⟩
  · exact ⟨379502723, by norm_num⟩
  · exact ⟨381077413, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases726 (i : ℕ) (lo : 726 ≤ i) (hi : i ≤ 730) : Row i := by
  interval_cases i
  · exact ⟨382656511, by norm_num⟩
  · exact ⟨384239861, by norm_num⟩
  · exact ⟨385827647, by norm_num⟩
  · exact ⟨387419761, by norm_num⟩
  · exact ⟨389016283, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases731 (i : ℕ) (lo : 731 ≤ i) (hi : i ≤ 735) : Row i := by
  interval_cases i
  · exact ⟨390617167, by norm_num⟩
  · exact ⟨392222437, by norm_num⟩
  · exact ⟨393832121, by norm_num⟩
  · exact ⟨395446237, by norm_num⟩
  · exact ⟨397064671, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases736 (i : ℕ) (lo : 736 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact ⟨398687533, by norm_num⟩
  · exact ⟨400314841, by norm_num⟩
  · exact ⟨401946553, by norm_num⟩
  · exact ⟨403582681, by norm_num⟩
  · exact ⟨405223267, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 745) : Row i := by
  interval_cases i
  · exact ⟨406868281, by norm_num⟩
  · exact ⟨408517757, by norm_num⟩
  · exact ⟨410171681, by norm_num⟩
  · exact ⟨411830059, by norm_num⟩
  · exact ⟨413492881, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases746 (i : ℕ) (lo : 746 ≤ i) (hi : i ≤ 750) : Row i := by
  interval_cases i
  · exact ⟨415160191, by norm_num⟩
  · exact ⟨416831999, by norm_num⟩
  · exact ⟨418508273, by norm_num⟩
  · exact ⟨420189083, by norm_num⟩
  · exact ⟨421874251, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases751 (i : ℕ) (lo : 751 ≤ i) (hi : i ≤ 755) : Row i := by
  interval_cases i
  · exact ⟨423564077, by norm_num⟩
  · exact ⟨425258257, by norm_num⟩
  · exact ⟨426957049, by norm_num⟩
  · exact ⟨428660327, by norm_num⟩
  · exact ⟨430368137, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases756 (i : ℕ) (lo : 756 ≤ i) (hi : i ≤ 760) : Row i := by
  interval_cases i
  · exact ⟨432080471, by norm_num⟩
  · exact ⟨433797337, by norm_num⟩
  · exact ⟨435518771, by norm_num⟩
  · exact ⟨437244721, by norm_num⟩
  · exact ⟨438975247, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases761 (i : ℕ) (lo : 761 ≤ i) (hi : i ≤ 765) : Row i := by
  interval_cases i
  · exact ⟨440710321, by norm_num⟩
  · exact ⟨442450003, by norm_num⟩
  · exact ⟨444194197, by norm_num⟩
  · exact ⟨445942993, by norm_num⟩
  · exact ⟨447696383, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases766 (i : ℕ) (lo : 766 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact ⟨449454331, by norm_num⟩
  · exact ⟨451216951, by norm_num⟩
  · exact ⟨452984071, by norm_num⟩
  · exact ⟨454755841, by norm_num⟩
  · exact ⟨456532259, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 775) : Row i := by
  interval_cases i
  · exact ⟨458313241, by norm_num⟩
  · exact ⟨460098887, by norm_num⟩
  · exact ⟨461889157, by norm_num⟩
  · exact ⟨463684051, by norm_num⟩
  · exact ⟨465483653, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases776 (i : ℕ) (lo : 776 ≤ i) (hi : i ≤ 780) : Row i := by
  interval_cases i
  · exact ⟨467287801, by norm_num⟩
  · exact ⟨469096673, by norm_num⟩
  · exact ⟨470910199, by norm_num⟩
  · exact ⟨472728371, by norm_num⟩
  · exact ⟨474551221, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases781 (i : ℕ) (lo : 781 ≤ i) (hi : i ≤ 785) : Row i := by
  interval_cases i
  · exact ⟨476378779, by norm_num⟩
  · exact ⟨478211021, by norm_num⟩
  · exact ⟨480047917, by norm_num⟩
  · exact ⟨481889557, by norm_num⟩
  · exact ⟨483735859, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases786 (i : ℕ) (lo : 786 ≤ i) (hi : i ≤ 790) : Row i := by
  interval_cases i
  · exact ⟨485586889, by norm_num⟩
  · exact ⟨487442617, by norm_num⟩
  · exact ⟨489303091, by norm_num⟩
  · exact ⟨491168281, by norm_num⟩
  · exact ⟨493038211, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases791 (i : ℕ) (lo : 791 ≤ i) (hi : i ≤ 795) : Row i := by
  interval_cases i
  · exact ⟨494912903, by norm_num⟩
  · exact ⟨496792313, by norm_num⟩
  · exact ⟨498676471, by norm_num⟩
  · exact ⟨500565413, by norm_num⟩
  · exact ⟨502459091, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases796 (i : ℕ) (lo : 796 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact ⟨504357563, by norm_num⟩
  · exact ⟨506260817, by norm_num⟩
  · exact ⟨508168853, by norm_num⟩
  · exact ⟨510081623, by norm_num⟩
  · exact ⟨511999223, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases801 (i : ℕ) (lo : 801 ≤ i) (hi : i ≤ 805) : Row i := by
  interval_cases i
  · exact ⟨513921607, by norm_num⟩
  · exact ⟨515848843, by norm_num⟩
  · exact ⟨517780829, by norm_num⟩
  · exact ⟨519717673, by norm_num⟩
  · exact ⟨521659363, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases806 (i : ℕ) (lo : 806 ≤ i) (hi : i ≤ 810) : Row i := by
  interval_cases i
  · exact ⟨523605827, by norm_num⟩
  · exact ⟨525557173, by norm_num⟩
  · exact ⟨527513333, by norm_num⟩
  · exact ⟨529474321, by norm_num⟩
  · exact ⟨531440201, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases811 (i : ℕ) (lo : 811 ≤ i) (hi : i ≤ 815) : Row i := by
  interval_cases i
  · exact ⟨533410937, by norm_num⟩
  · exact ⟨535386563, by norm_num⟩
  · exact ⟨537366997, by norm_num⟩
  · exact ⟨539352337, by norm_num⟩
  · exact ⟨541342561, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases816 (i : ℕ) (lo : 816 ≤ i) (hi : i ≤ 820) : Row i := by
  interval_cases i
  · exact ⟨543337693, by norm_num⟩
  · exact ⟨545337697, by norm_num⟩
  · exact ⟨547342669, by norm_num⟩
  · exact ⟨549352469, by norm_num⟩
  · exact ⟨551367191, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases821 (i : ℕ) (lo : 821 ≤ i) (hi : i ≤ 825) : Row i := by
  interval_cases i
  · exact ⟨553386857, by norm_num⟩
  · exact ⟨555411431, by norm_num⟩
  · exact ⟨557440969, by norm_num⟩
  · exact ⟨559475401, by norm_num⟩
  · exact ⟨561514819, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases826 (i : ℕ) (lo : 826 ≤ i) (hi : i ≤ 830) : Row i := by
  interval_cases i
  · exact ⟨563559151, by norm_num⟩
  · exact ⟨565608457, by norm_num⟩
  · exact ⟨567662741, by norm_num⟩
  · exact ⟨569721979, by norm_num⟩
  · exact ⟨571786183, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases831 (i : ℕ) (lo : 831 ≤ i) (hi : i ≤ 835) : Row i := by
  interval_cases i
  · exact ⟨573855361, by norm_num⟩
  · exact ⟨575929559, by norm_num⟩
  · exact ⟨578008729, by norm_num⟩
  · exact ⟨580092871, by norm_num⟩
  · exact ⟨582182053, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases836 (i : ℕ) (lo : 836 ≤ i) (hi : i ≤ 840) : Row i := by
  interval_cases i
  · exact ⟨584276221, by norm_num⟩
  · exact ⟨586375421, by norm_num⟩
  · exact ⟨588479651, by norm_num⟩
  · exact ⟨590588881, by norm_num⟩
  · exact ⟨592703171, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases841 (i : ℕ) (lo : 841 ≤ i) (hi : i ≤ 845) : Row i := by
  interval_cases i
  · exact ⟨594822491, by norm_num⟩
  · exact ⟨596946851, by norm_num⟩
  · exact ⟨599076281, by norm_num⟩
  · exact ⟨601210759, by norm_num⟩
  · exact ⟨603350311, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases846 (i : ℕ) (lo : 846 ≤ i) (hi : i ≤ 850) : Row i := by
  interval_cases i
  · exact ⟨605494931, by norm_num⟩
  · exact ⟨607644593, by norm_num⟩
  · exact ⟨609799363, by norm_num⟩
  · exact ⟨611959207, by norm_num⟩
  · exact ⟨614124209, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases851 (i : ℕ) (lo : 851 ≤ i) (hi : i ≤ 855) : Row i := by
  interval_cases i
  · exact ⟨616294201, by norm_num⟩
  · exact ⟨618469373, by norm_num⟩
  · exact ⟨620649637, by norm_num⟩
  · exact ⟨622835021, by norm_num⟩
  · exact ⟨625025537, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases856 (i : ℕ) (lo : 856 ≤ i) (hi : i ≤ 860) : Row i := by
  interval_cases i
  · exact ⟨627221167, by norm_num⟩
  · exact ⟨629421937, by norm_num⟩
  · exact ⟨631627861, by norm_num⟩
  · exact ⟨633838937, by norm_num⟩
  · exact ⟨636055141, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases861 (i : ℕ) (lo : 861 ≤ i) (hi : i ≤ 865) : Row i := by
  interval_cases i
  · exact ⟨638276531, by norm_num⟩
  · exact ⟨640503113, by norm_num⟩
  · exact ⟨642734789, by norm_num⟩
  · exact ⟨644971699, by norm_num⟩
  · exact ⟨647213771, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases866 (i : ℕ) (lo : 866 ≤ i) (hi : i ≤ 870) : Row i := by
  interval_cases i
  · exact ⟨649461053, by norm_num⟩
  · exact ⟨651713497, by norm_num⟩
  · exact ⟨653971211, by norm_num⟩
  · exact ⟨656234041, by norm_num⟩
  · exact ⟨658502147, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases871 (i : ℕ) (lo : 871 ≤ i) (hi : i ≤ 875) : Row i := by
  interval_cases i
  · exact ⟨660775463, by norm_num⟩
  · exact ⟨663053983, by norm_num⟩
  · exact ⟨665337787, by norm_num⟩
  · exact ⟨667626787, by norm_num⟩
  · exact ⟨669921029, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases876 (i : ℕ) (lo : 876 ≤ i) (hi : i ≤ 880) : Row i := by
  interval_cases i
  · exact ⟨672220537, by norm_num⟩
  · exact ⟨674525261, by norm_num⟩
  · exact ⟨676835279, by norm_num⟩
  · exact ⟨679150579, by norm_num⟩
  · exact ⟨681471149, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases881 (i : ℕ) (lo : 881 ≤ i) (hi : i ≤ 885) : Row i := by
  interval_cases i
  · exact ⟨683796973, by norm_num⟩
  · exact ⟨686128087, by norm_num⟩
  · exact ⟨688464577, by norm_num⟩
  · exact ⟨690806239, by norm_num⟩
  · exact ⟨693153259, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases886 (i : ℕ) (lo : 886 ≤ i) (hi : i ≤ 890) : Row i := by
  interval_cases i
  · exact ⟨695505589, by norm_num⟩
  · exact ⟨697863233, by norm_num⟩
  · exact ⟨700226201, by norm_num⟩
  · exact ⟨702594583, by norm_num⟩
  · exact ⟨704968129, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases891 (i : ℕ) (lo : 891 ≤ i) (hi : i ≤ 895) : Row i := by
  interval_cases i
  · exact ⟨707347153, by norm_num⟩
  · exact ⟨709731409, by norm_num⟩
  · exact ⟨712121077, by norm_num⟩
  · exact ⟨714516107, by norm_num⟩
  · exact ⟨716916539, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases896 (i : ℕ) (lo : 896 ≤ i) (hi : i ≤ 900) : Row i := by
  interval_cases i
  · exact ⟨719322257, by norm_num⟩
  · exact ⟨721733387, by norm_num⟩
  · exact ⟨724149931, by norm_num⟩
  · exact ⟨726571841, by norm_num⟩
  · exact ⟨728999107, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases901 (i : ℕ) (lo : 901 ≤ i) (hi : i ≤ 905) : Row i := by
  interval_cases i
  · exact ⟨731431801, by norm_num⟩
  · exact ⟨733869931, by norm_num⟩
  · exact ⟨736313437, by norm_num⟩
  · exact ⟨738762361, by norm_num⟩
  · exact ⟨741216731, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases906 (i : ℕ) (lo : 906 ≤ i) (hi : i ≤ 910) : Row i := by
  interval_cases i
  · exact ⟨743676517, by norm_num⟩
  · exact ⟨746141743, by norm_num⟩
  · exact ⟨748612451, by norm_num⟩
  · exact ⟨751088531, by norm_num⟩
  · exact ⟨753570109, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases911 (i : ℕ) (lo : 911 ≤ i) (hi : i ≤ 915) : Row i := by
  interval_cases i
  · exact ⟨756057143, by norm_num⟩
  · exact ⟨758549629, by norm_num⟩
  · exact ⟨761047597, by norm_num⟩
  · exact ⟨763551067, by norm_num⟩
  · exact ⟨766059961, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases916 (i : ℕ) (lo : 916 ≤ i) (hi : i ≤ 920) : Row i := by
  interval_cases i
  · exact ⟨768574381, by norm_num⟩
  · exact ⟨771094301, by norm_num⟩
  · exact ⟨773619719, by norm_num⟩
  · exact ⟨776150659, by norm_num⟩
  · exact ⟨778687097, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases921 (i : ℕ) (lo : 921 ≤ i) (hi : i ≤ 925) : Row i := by
  interval_cases i
  · exact ⟨781229077, by norm_num⟩
  · exact ⟨783776527, by norm_num⟩
  · exact ⟨786329567, by norm_num⟩
  · exact ⟨788888101, by norm_num⟩
  · exact ⟨791452217, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases926 (i : ℕ) (lo : 926 ≤ i) (hi : i ≤ 930) : Row i := by
  interval_cases i
  · exact ⟨794021869, by norm_num⟩
  · exact ⟨796597063, by norm_num⟩
  · exact ⟨799177843, by norm_num⟩
  · exact ⟨801764167, by norm_num⟩
  · exact ⟨804356083, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases931 (i : ℕ) (lo : 931 ≤ i) (hi : i ≤ 935) : Row i := by
  interval_cases i
  · exact ⟨806953571, by norm_num⟩
  · exact ⟨809556637, by norm_num⟩
  · exact ⟨812165323, by norm_num⟩
  · exact ⟨814779571, by norm_num⟩
  · exact ⟨817399447, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases936 (i : ℕ) (lo : 936 ≤ i) (hi : i ≤ 940) : Row i := by
  interval_cases i
  · exact ⟨820024939, by norm_num⟩
  · exact ⟨822656099, by norm_num⟩
  · exact ⟨825292747, by norm_num⟩
  · exact ⟨827935091, by norm_num⟩
  · exact ⟨830583073, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases941 (i : ℕ) (lo : 941 ≤ i) (hi : i ≤ 945) : Row i := by
  interval_cases i
  · exact ⟨833236699, by norm_num⟩
  · exact ⟨835895989, by norm_num⟩
  · exact ⟨838560889, by norm_num⟩
  · exact ⟨841231453, by norm_num⟩
  · exact ⟨843907709, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases946 (i : ℕ) (lo : 946 ≤ i) (hi : i ≤ 950) : Row i := by
  interval_cases i
  · exact ⟨846589591, by norm_num⟩
  · exact ⟨849277183, by norm_num⟩
  · exact ⟨851970461, by norm_num⟩
  · exact ⟨854669437, by norm_num⟩
  · exact ⟨857374051, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 950) : Row i := by
  by_cases hb651 : i ≤ 655
  · exact cases651 i (by omega) hb651
  by_cases hb656 : i ≤ 660
  · exact cases656 i (by omega) hb656
  by_cases hb661 : i ≤ 665
  · exact cases661 i (by omega) hb661
  by_cases hb666 : i ≤ 670
  · exact cases666 i (by omega) hb666
  by_cases hb671 : i ≤ 675
  · exact cases671 i (by omega) hb671
  by_cases hb676 : i ≤ 680
  · exact cases676 i (by omega) hb676
  by_cases hb681 : i ≤ 685
  · exact cases681 i (by omega) hb681
  by_cases hb686 : i ≤ 690
  · exact cases686 i (by omega) hb686
  by_cases hb691 : i ≤ 695
  · exact cases691 i (by omega) hb691
  by_cases hb696 : i ≤ 700
  · exact cases696 i (by omega) hb696
  by_cases hb701 : i ≤ 705
  · exact cases701 i (by omega) hb701
  by_cases hb706 : i ≤ 710
  · exact cases706 i (by omega) hb706
  by_cases hb711 : i ≤ 715
  · exact cases711 i (by omega) hb711
  by_cases hb716 : i ≤ 720
  · exact cases716 i (by omega) hb716
  by_cases hb721 : i ≤ 725
  · exact cases721 i (by omega) hb721
  by_cases hb726 : i ≤ 730
  · exact cases726 i (by omega) hb726
  by_cases hb731 : i ≤ 735
  · exact cases731 i (by omega) hb731
  by_cases hb736 : i ≤ 740
  · exact cases736 i (by omega) hb736
  by_cases hb741 : i ≤ 745
  · exact cases741 i (by omega) hb741
  by_cases hb746 : i ≤ 750
  · exact cases746 i (by omega) hb746
  by_cases hb751 : i ≤ 755
  · exact cases751 i (by omega) hb751
  by_cases hb756 : i ≤ 760
  · exact cases756 i (by omega) hb756
  by_cases hb761 : i ≤ 765
  · exact cases761 i (by omega) hb761
  by_cases hb766 : i ≤ 770
  · exact cases766 i (by omega) hb766
  by_cases hb771 : i ≤ 775
  · exact cases771 i (by omega) hb771
  by_cases hb776 : i ≤ 780
  · exact cases776 i (by omega) hb776
  by_cases hb781 : i ≤ 785
  · exact cases781 i (by omega) hb781
  by_cases hb786 : i ≤ 790
  · exact cases786 i (by omega) hb786
  by_cases hb791 : i ≤ 795
  · exact cases791 i (by omega) hb791
  by_cases hb796 : i ≤ 800
  · exact cases796 i (by omega) hb796
  by_cases hb801 : i ≤ 805
  · exact cases801 i (by omega) hb801
  by_cases hb806 : i ≤ 810
  · exact cases806 i (by omega) hb806
  by_cases hb811 : i ≤ 815
  · exact cases811 i (by omega) hb811
  by_cases hb816 : i ≤ 820
  · exact cases816 i (by omega) hb816
  by_cases hb821 : i ≤ 825
  · exact cases821 i (by omega) hb821
  by_cases hb826 : i ≤ 830
  · exact cases826 i (by omega) hb826
  by_cases hb831 : i ≤ 835
  · exact cases831 i (by omega) hb831
  by_cases hb836 : i ≤ 840
  · exact cases836 i (by omega) hb836
  by_cases hb841 : i ≤ 845
  · exact cases841 i (by omega) hb841
  by_cases hb846 : i ≤ 850
  · exact cases846 i (by omega) hb846
  by_cases hb851 : i ≤ 855
  · exact cases851 i (by omega) hb851
  by_cases hb856 : i ≤ 860
  · exact cases856 i (by omega) hb856
  by_cases hb861 : i ≤ 865
  · exact cases861 i (by omega) hb861
  by_cases hb866 : i ≤ 870
  · exact cases866 i (by omega) hb866
  by_cases hb871 : i ≤ 875
  · exact cases871 i (by omega) hb871
  by_cases hb876 : i ≤ 880
  · exact cases876 i (by omega) hb876
  by_cases hb881 : i ≤ 885
  · exact cases881 i (by omega) hb881
  by_cases hb886 : i ≤ 890
  · exact cases886 i (by omega) hb886
  by_cases hb891 : i ≤ 895
  · exact cases891 i (by omega) hb891
  by_cases hb896 : i ≤ 900
  · exact cases896 i (by omega) hb896
  by_cases hb901 : i ≤ 905
  · exact cases901 i (by omega) hb901
  by_cases hb906 : i ≤ 910
  · exact cases906 i (by omega) hb906
  by_cases hb911 : i ≤ 915
  · exact cases911 i (by omega) hb911
  by_cases hb916 : i ≤ 920
  · exact cases916 i (by omega) hb916
  by_cases hb921 : i ≤ 925
  · exact cases921 i (by omega) hb921
  by_cases hb926 : i ≤ 930
  · exact cases926 i (by omega) hb926
  by_cases hb931 : i ≤ 935
  · exact cases931 i (by omega) hb931
  by_cases hb936 : i ≤ 940
  · exact cases936 i (by omega) hb936
  by_cases hb941 : i ≤ 945
  · exact cases941 i (by omega) hb941
  exact cases946 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a188542_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  exact allCases n lo hi
