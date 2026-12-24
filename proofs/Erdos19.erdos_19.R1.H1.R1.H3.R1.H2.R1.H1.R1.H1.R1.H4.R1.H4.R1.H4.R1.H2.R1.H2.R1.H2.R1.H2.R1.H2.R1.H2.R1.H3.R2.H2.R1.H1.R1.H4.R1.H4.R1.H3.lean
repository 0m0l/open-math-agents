import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H4_R1_H4_R1

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

private def tree2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    branch [
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x397a5489861a69275803a941278a5079346463571721821064520,
    color 0x852734792085354a0683746a17949861a53653a99811292306270,
    color 0x96757a320423684a085792398a74a198035573643911621405620,
    reject 31,
    reject 31,
    color 0x5854249893204587031768969274a957308736547812611036520,
    color 0x82845467623950391680746715940937658795847613212504210,
    color 0x9342a975a464089108267376852487605a1645735825311103420,
    reject 31,
    reject 31],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x82386a97a7617a462a430a9182636750984536499311292408710,
    color 0x319367259168879840a267829358a730956576435624151047120,
    color 0x94798254206282a6807948523a971398054475635433611067120,
    color 0x25404069473874a691835a683547839a6015a917a711522360240,
    color 0x8994576348a855a794620638294316a0987467534922511037120,
    color 0x19828a93246049352a70498587632478069746536436511057120,
    color 0x862937502a64547470689913a58a049315745a934a16212380260,
    color 0x353485a2642719628073a7a869549607853897546314123590120,
    color 0x168263539a4799845702a6a3872a1078369765438a25411046120,
    color 0x39a5874a69647847251092a867520a358696843a9613122501370],
    reject 31,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    color 0x763238a689579628056702a419235a40796574637914311054820,
    color 0x53279486670564830429a68a7357451a069a19474715213302180,
    color 0x38643495829270aa87605a3275670589431573646842611103920,
    reject 31,
    reject 31],
    share 0x14396453767a862823547a9089564776a90483a8426a75211023150 [(5124, 1), (5376, 9)],
    share 0x839707654a9a59326a2810571582365068749a47563172141630420 [(5152, 8)],
    reject 31,
    reject 31,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 31,
    reject 31],
    branch [
    reject 7,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa249846052897303065799a8245975a048637a64931821157a120,
    color 0x28479563309467938505a27686470528a19859765643211102430,
    color 0x9a45456887520278a06a47238843a905716576943611323014520,
    color 0x534557860449810762a3a28756487a39051946a8a622311103420,
    color 0x85654747585043a710628a917740a826953642a8a611233302410,
    color 0x4730630594a7365294867671954596a3802739255912181820340,
    color 0x3624a5785903859567056a481940a312687897612643212104350,
    color 0x43862579388599a54074a76127460139a28974681653121204350,
    color 0x68595a517098078a69565483a34a2178609936a41623121034250,
    color 0x387569685110a807495941876947653082a579365643122204310],
    reject 31,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    color 0x5a7984317a0636478579028693130258967953482714212605410,
    color 0x53959386873560756410829674a40826391312976717214402350,
    color 0x746773820a845a9a2859098a642a0148765365745819121406720,
    reject 31,
    reject 31],
    share 0x83276a569950760849a187a74825742a53610945936573212104380 [(5248, 6)],
    share 0x98a7542570675483329a8063285957a08936143647589241110a720 [],
    reject 31,
    reject 31,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 31,
    reject 31],
    branch [
    reject 7,
    reject 7,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6836a8257058996a503479357643745802a247a84714211023160,
    color 0x579697a35231078509a63418786742a0935283646a14215084210,
    color 0x8205393a5934923875668a2949a461587035796a7311248a60120,
    color 0x520696473786495382a4972a58a17495603a358747132148a0120,
    color 0x608429a543a73254a89a982769a48761503835465411267790120,
    reject 39,
    reject 39,
    reject 39,
    reject 39,
    reject 39],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x956378614243a4a8342659808a457936a095727895a571213026140 [(5152, 10)],
    share 0xa4738651739584506254097a6921236940a8758697a571213026310 [(5152, 10), (5184, 9), (5248, 10), (5376, 10)],
    share 0x465789807a37968230a594543a82a72604581985476642311120730 [(5136, 3)],
    share 0x45a856382745a4937805a69a78637419603825639543712170291a0 [(5184, 2)],
    share 0x819967a3508206642785a968527a7536a14809a5391571324401320 [],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    reject 31,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 31,
    reject 31],
    branch [
    reject 7,
    branch [
    ],
    branch [
    ],
    reject 31,
    reject 31],
    branch [
    reject 7,
    reject 7,
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 39,
    branch [
    ]],
    reject 31,
    reject 31,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368 : Classical.choose (branch_goal 5 [162, 2368]) :=
  from_hybrid_tree 5 [162, 2368] tree2368 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  apply (Classical.choose_spec (cover_goal 5 [162] [2368])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_goal 5 [162, 2368])).mp certify2368 ht
