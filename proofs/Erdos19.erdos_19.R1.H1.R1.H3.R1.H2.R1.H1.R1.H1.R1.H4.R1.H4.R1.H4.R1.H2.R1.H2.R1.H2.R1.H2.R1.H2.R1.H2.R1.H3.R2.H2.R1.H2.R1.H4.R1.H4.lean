import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1_H4_R1

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

private def tree2208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    branch [
    reject 15,
    reject 15,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 4,
    reject 4,
    color 0x36a3a952751865243894759828a91746386134975441270063120,
    reject 16,
    reject 16,
    color 0x8655791406564a283673748527943258a92a73859812130a04160,
    color 0x78a037143a58a9582069356726720a95842658975212314640130,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 4,
    reject 4,
    branch [
    reject 16,
    reject 16,
    color 0x97a14a230582463957857863923a56874487965a5913210604210,
    color 0x4a559032659a968207468a2755730689414368758912131740320,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 16,
    reject 16,
    branch [
    reject 7,
    reject 7,
    color 0x8139052986a77904135725143956340784a673982316242580610,
    color 0x537925230a8434a786964378aa629587178a36959746120105240,
    color 0x34aa86857048561874995374a756291a8716325a1723120056240],
    branch [
    reject 7,
    reject 7,
    reject 7,
    color 0x29370356638958062979542874367809a81673547612141450320,
    color 0x6547890a67a9a491857a354129356724847a69824718210205610],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    color 0x36a9369768234703985a753895970842618724a67421151560230],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 15,
    reject 15,
    branch [
    reject 7,
    reject 7,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x65248979a48685a07232a3769349780a551a68797611231350420,
    reject 4,
    reject 4,
    color 0x938649a09854743a526657a3885126749a6417984612130702130,
    color 0x6704590694628573924247a58a418637981479a65613210a83120,
    reject 16,
    reject 16,
    color 0x4239a43098541485a673a75687528614961825a98661230901230,
    color 0x426a7536a6093405a797354a89524780687491565611231904230,
    color 0x594568a03a857439621128694256a9843964a5788612310032510,
    reject 24,
    reject 24,
    color 0x395a4860397a8562174a46159543672a85a867494612130902310,
    color 0xa619570389477429586684a93258694a7758642a4613210025130,
    color 0x3846a037679a24376594a725875921846659481a4612130802130],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 4,
    reject 4,
    reject 4,
    reject 16,
    reject 16,
    color 0x83690860735156a9478475896459a736125a94719731242120380,
    color 0x479096146a93a630785685a749584a06323658747a13212520910,
    reject 24,
    reject 24,
    color 0x6a987086a5544593a0727354634096a8138246716712132410850,
    color 0x4327a960632a5a784135684a946815397243578678125700612a0],
    reject 4,
    reject 4,
    branch [
    reject 4,
    reject 4,
    color 0x6574819034797a96258a798563985a6722a576835621130302410,
    reject 12,
    reject 12,
    color 0x3956138a94a72456078943578a6758902287639a8714213026140,
    color 0x47534a2063864368a757586a3a693217419748a26751120204150],
    branch [
    reject 16,
    reject 16,
    reject 20,
    color 0x29580674634754a1608174258470835a9462a3577a31212590310,
    reject 24,
    reject 24,
    color 0xa459667a6587a64930827893a8913047581a34959331212520160,
    color 0x34196380652339a874679a8345a67829121497857412570051230],
    reject 16,
    reject 16,
    branch [
    reject 16,
    reject 16,
    reject 16,
    color 0x8749a04367452507869792a8659a6042364195739a13121230480,
    color 0x87a5266089a63154987415a394a983726792148a7912530301250],
    branch [
    reject 24,
    reject 24,
    color 0x93a78068095946592172a184652a7643936475a87812130452310,
    color 0x659a1405a2469a754283829674596387a57864936413210073120,
    color 0x8763504964784975263945a833468917229346187612150a02150],
    branch [
    reject 24,
    reject 24,
    color 0xa899468530874365a878347653427659174532615912120014280,
    color 0x564a69876a85382a0463678598294150a71924355a12317032160,
    color 0x27033a4769734a5869276928a536a8094391a6577612141450320],
    reject 24,
    reject 24,
    branch [
    ],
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
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 4,
    reject 4,
    reject 4,
    reject 16,
    reject 16,
    reject 16,
    reject 24,
    reject 24,
    reject 24,
    color 0x64067a09675859217838739623198674559418367812240351420],
    reject 4,
    reject 4,
    branch [
    reject 4,
    reject 4,
    reject 4,
    color 0xa6812794504a89257365928a665789413364987a5471320063120,
    reject 12,
    reject 12,
    reject 12,
    color 0x99828704a676a238945235a94546a372147683513a12130501690],
    branch [
    reject 16,
    reject 16,
    reject 20,
    color 0x8345927690865876a90645837659072a1a5374217631213105280,
    reject 24,
    reject 24,
    reject 28,
    color 0x835547906a434921765924a875768943147196587512620081320],
    reject 16,
    reject 16,
    branch [
    reject 16,
    reject 16,
    reject 16,
    color 0x36572475388a4629850629a17589076a4a6439577513121406320,
    color 0x9874a46170247a8569358a69753a6928437852646713210035210],
    branch [
    reject 24,
    reject 24,
    reject 24,
    color 0x38585860547334a62577391464815739224a73817a62120041860,
    color 0x4573609865a3a39542737a45935297a16a1593789714210802140],
    branch [
    reject 24,
    reject 24,
    reject 24,
    color 0xa468790a6438587a24694a5373928175651768a97612510092140,
    color 0xa594867054a66974081218637a86927549753a828612313042510],
    reject 24,
    reject 24,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 4,
    reject 4,
    reject 4,
    reject 16,
    reject 16,
    reject 16,
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 4,
    reject 4,
    branch [
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4],
    branch [
    reject 16,
    reject 16,
    reject 16,
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 16,
    reject 16,
    branch [
    reject 7,
    reject 7,
    reject 16,
    reject 16,
    reject 16],
    branch [
    reject 7,
    reject 7,
    reject 7,
    branch [
    ],
    branch [
    ]],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    branch [
    ]],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2208 : Classical.choose (branch_goal 5 [52, 2208]) :=
  from_hybrid_tree 5 [52, 2208] tree2208 (by decide +kernel)

private def tree2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 4,
    reject 4,
    reject 4,
    branch [
    reject 4,
    reject 4,
    reject 4,
    branch [
    reject 4,
    reject 4,
    reject 4],
    reject 12,
    reject 12,
    reject 12,
    color 0x644587a809378a369209384569250786178564216912134201730],
    reject 16,
    reject 16,
    reject 16,
    branch [
    reject 16,
    reject 16,
    reject 16,
    color 0x6974046392875427a864926854786395138657418913120501320,
    color 0x5764454931083685a909843a554a7908626859a49a12312026130],
    branch [
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    color 0x95874a6825075786209385629a561930747695139612314043120],
    reject 24,
    reject 24,
    reject 24,
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 4,
    reject 4,
    reject 4,
    branch [
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4],
    reject 16,
    reject 16,
    reject 16,
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 16,
    reject 16],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    branch [
    ]],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240 : Classical.choose (branch_goal 5 [52, 2240]) :=
  from_hybrid_tree 5 [52, 2240] tree2240 (by decide +kernel)

private def tree2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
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
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    color 0x6921708264a7134985aa6984196784253573489645321a0063210],
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 11],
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
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4],
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 15,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688 : Classical.choose (branch_goal 5 [52, 2688]) :=
  from_hybrid_tree 5 [52, 2688] tree2688 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1_H4_R1.H4 := by
  apply (Classical.choose_spec (cover_goal 5 [52] [2208, 2240, 2688])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_goal 5 [52, 2208])).mp certify2208 ht
  · exact (Classical.choose_spec (branch_goal 5 [52, 2240])).mp certify2240 ht
  · exact (Classical.choose_spec (branch_goal 5 [52, 2688])).mp certify2688 ht
