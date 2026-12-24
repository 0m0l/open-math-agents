import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H4_R1_H4_R1

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

private def tree2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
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
    reject 0,
    reject 0,
    share 0x848a9975072951366038471376841a78046529245a9a42311620530 [(5248, 5), (5376, 4)],
    branch [
    reject 8,
    color 0x6579738469155683a80a849379417a203653a279a742211504280,
    color 0x74a6783190973a985405319681975048a62645726a32211025730,
    color 0x68578996a460340735895463735a7210968765897812412301240],
    branch [
    reject 8,
    color 0x9457a3317489a5367086a1459894126a05796a244512231806230,
    color 0x7a29839485a714907686531a4874a603259a65235612519840210,
    color 0x97589a760468a394780a32617a6451039282465a1852311032570],
    branch [
    reject 8,
    color 0x98587294063a704765835a97632a96415086a2848a21133402170,
    color 0x375729a54368936508437849a429a08637186a797812511460250,
    color 0x3467348059a389061a498731675a9286034349788721125602510],
    reject 8,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]],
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
    branch [
    reject 8,
    reject 8,
    color 0x83726498a7586645930a643592490156a786794a4713212501230,
    color 0x4785745801985768041312967465a9370284539a9716232063510],
    share 0x7194737a5586a982a0826582a914813064a79556374944231103720 [(5152, 6)],
    branch [
    reject 8,
    reject 40,
    color 0x948251643968783a7507564a323901a7568a75895743212601240,
    color 0x5767143a5496836058a186497638520719a5a9678742213310240],
    branch [
    reject 8,
    color 0x6558748916643898270a57932a596430718673453742231105620,
    color 0x944a7598107406382799a7362731659a80467354a452211063520,
    color 0x7298276058469a38640834197861504a392645314a71522031570],
    reject 8,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    reject 31,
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
    reject 0,
    reject 0,
    branch [
    reject 8,
    reject 8,
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    branch [
    reject 8,
    reject 8,
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    reject 31,
    reject 31,
    reject 8,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 31,
    reject 31]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576 : Classical.choose (branch_goal 5 [162, 2576]) :=
  from_hybrid_tree 5 [162, 2576] tree2576 (by decide +kernel)

private def tree2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    reject 7,
    reject 39,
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
    reject 0,
    reject 32,
    branch [
    reject 8,
    reject 8,
    reject 8,
    color 0x597aa8286438745029a8356299a18730564576436531261047120,
    reject 32],
    reject 8,
    reject 8,
    reject 8,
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
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 32,
    branch [
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 32],
    reject 8,
    reject 8,
    reject 8,
    branch [
    ],
    reject 40,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624 : Classical.choose (branch_goal 5 [162, 2624]) :=
  from_hybrid_tree 5 [162, 2624] tree2624 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  apply (Classical.choose_spec (cover_goal 5 [162] [2576, 2624])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (Classical.choose_spec (branch_goal 5 [162, 2576])).mp certify2576 ht
  · exact (Classical.choose_spec (branch_goal 5 [162, 2624])).mp certify2624 ht
