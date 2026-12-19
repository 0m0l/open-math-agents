import OMAReductions.R_opg_weak_saturation_of_the_cube_in_the_clique_R1

/-!
# The weak cube saturation lower bound at order eight

The numerical lower bound is due to the finite searches reported by Alper Ferudun,
*Weak Saturation of the Cube in the Clique: Exact Values for n ≤ 13 and Linear Bounds*,
https://doi.org/10.5281/zenodo.23483625. The certificate below checks this case by
classifying the at most three pairs outside the first completed cube. Each triple
fits inside a proper graph closed under cube-completing steps. For each balanced
cut, its missing pairs are a perfect matching, or deleting any one missing pair
leaves two with a common vertex. In the first case two perfect matchings cannot
differ at just one pair. This proves the claimed lower bound at n = 8 without
assuming results about larger orders.
-/

namespace OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1_H2_R2

open OMA.S_opg_weak_saturation_of_the_cube_in_the_clique
open OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1

private def baseMask : ℕ := 36169948976392214

private def extraPairs : Array (Fin 8 × Fin 8) := #[
  (0, 3), (0, 5), (0, 6), (0, 7), (1, 2), (1, 4), (1, 6), (1, 7),
  (2, 4), (2, 5), (2, 7), (3, 4), (3, 5), (3, 6), (4, 7), (5, 6)]

private def closedMasks : Array ℕ := #[
  36169948976392318, 36169949246941374, 36169948976397374, 36169949246946454,
  36169948976397398, 36169948976393334, 36169949246941406, 36169948976425054,
  36169948977445910, 36169948977474582, 36169949246942366, 36169949246942390,
  36169949246941342, 36169949246942422, 36169949246941398, 36169949246974166,
  36169949248022678, 36169949514344534, 36169949247989918, 36240317721651230,
  36169949247989910, 36169949246974166, 36169949246941334]

private def permutations : Array (Array (Fin 8)) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7], #[1, 0, 3, 2, 5, 4, 7, 6], #[2, 3, 0, 1, 6, 7, 4, 5],
  #[3, 2, 1, 0, 7, 6, 5, 4], #[4, 5, 6, 7, 0, 1, 2, 3], #[5, 4, 7, 6, 1, 0, 3, 2],
  #[6, 7, 4, 5, 2, 3, 0, 1], #[7, 6, 5, 4, 3, 2, 1, 0], #[0, 1, 4, 5, 2, 3, 6, 7],
  #[1, 0, 5, 4, 3, 2, 7, 6], #[2, 3, 6, 7, 0, 1, 4, 5], #[3, 2, 7, 6, 1, 0, 5, 4],
  #[4, 5, 0, 1, 6, 7, 2, 3], #[5, 4, 1, 0, 7, 6, 3, 2], #[6, 7, 2, 3, 4, 5, 0, 1],
  #[7, 6, 3, 2, 5, 4, 1, 0], #[0, 2, 1, 3, 4, 6, 5, 7], #[1, 3, 0, 2, 5, 7, 4, 6],
  #[2, 0, 3, 1, 6, 4, 7, 5], #[3, 1, 2, 0, 7, 5, 6, 4], #[4, 6, 5, 7, 0, 2, 1, 3],
  #[5, 7, 4, 6, 1, 3, 0, 2], #[6, 4, 7, 5, 2, 0, 3, 1], #[7, 5, 6, 4, 3, 1, 2, 0],
  #[0, 2, 4, 6, 1, 3, 5, 7], #[1, 3, 5, 7, 0, 2, 4, 6], #[2, 0, 6, 4, 3, 1, 7, 5],
  #[3, 1, 7, 5, 2, 0, 6, 4], #[4, 6, 0, 2, 5, 7, 1, 3], #[5, 7, 1, 3, 4, 6, 0, 2],
  #[6, 4, 2, 0, 7, 5, 3, 1], #[7, 5, 3, 1, 6, 4, 2, 0], #[0, 4, 1, 5, 2, 6, 3, 7],
  #[1, 5, 0, 4, 3, 7, 2, 6], #[2, 6, 3, 7, 0, 4, 1, 5], #[3, 7, 2, 6, 1, 5, 0, 4],
  #[4, 0, 5, 1, 6, 2, 7, 3], #[5, 1, 4, 0, 7, 3, 6, 2], #[6, 2, 7, 3, 4, 0, 5, 1],
  #[7, 3, 6, 2, 5, 1, 4, 0], #[0, 4, 2, 6, 1, 5, 3, 7], #[1, 5, 3, 7, 0, 4, 2, 6],
  #[2, 6, 0, 4, 3, 7, 1, 5], #[3, 7, 1, 5, 2, 6, 0, 4], #[4, 0, 6, 2, 5, 1, 7, 3],
  #[5, 1, 7, 3, 4, 0, 6, 2], #[6, 2, 4, 0, 7, 3, 5, 1], #[7, 3, 5, 1, 6, 2, 4, 0]]

-- In colex order on triples of the sixteen non-cube pairs. Each entry gives
-- a closed-mask index and a relabelling index, encoded as 48 * row + permutation.
private def coverageTable : Array ℕ := #[
  0, 48, 64, 72, 96, 112, 240, 480, 528, 544, 104, 248, 120, 536, 488,
  552, 97, 105, 192, 144, 145, 288, 296, 576, 584, 672, 481, 537, 624, 577,
  529, 489, 632, 585, 49, 193, 336, 344, 625, 633, 720, 114, 249, 337, 289,
  241, 122, 345, 297, 1, 546, 554, 721, 673, 66, 74, 272, 128, 136, 560,
  568, 512, 113, 208, 129, 160, 216, 121, 137, 168, 384, 864, 872, 515, 960,
  330, 322, 912, 920, 816, 768, 432, 440, 774, 304, 161, 320, 592, 688, 608,
  482, 640, 561, 593, 880, 491, 874, 976, 314, 986, 603, 619, 1056, 698, 602,
  867, 573, 1008, 615, 332, 171, 620, 545, 634, 513, 609, 65, 298, 618, 773,
  352, 209, 368, 641, 736, 638, 98, 353, 273, 305, 928, 832, 944, 784, 448,
  883, 1024, 557, 591, 316, 789, 222, 375, 351, 79, 387, 469, 303, 242, 369,
  138, 321, 2, 464, 173, 445, 530, 737, 570, 689, 50, 790, 604, 327, 76,
  312, 328, 169, 696, 600, 616, 483, 882, 866, 984, 642, 490, 569, 601, 306,
  595, 978, 611, 1057, 594, 690, 565, 875, 1009, 623, 163, 324, 612, 626, 553,
  514, 617, 290, 73, 610, 771, 579, 587, 962, 1058, 578, 586, 1059, 963, 674,
  541, 1025, 876, 607, 147, 787, 979, 174, 300, 588, 385, 433, 441, 334, 326,
  775, 115, 218, 913, 865, 210, 123, 921, 873, 276, 162, 170, 769, 961, 564,
  572, 133, 141, 817, 519, 132, 140, 516, 339, 347, 818, 1010, 338, 346, 1011,
  819, 291, 75, 770, 614, 627, 555, 621, 518, 722, 253, 374, 924, 575, 195,
  949, 879, 143, 348, 637, 67, 299, 772, 622, 547, 635, 613, 517, 723, 675,
  558, 449, 386, 465, 318, 791, 302, 99, 929, 220, 881, 355, 834, 371, 1026,
  354, 307, 786, 77, 590, 643, 738, 277, 948, 350, 559, 211, 372, 639, 194,
  945, 139, 878, 252, 370, 571, 925, 146, 785, 172, 977, 540, 1027, 605, 877,
  556, 109, 833, 125, 495, 108, 835, 494, 127, 124, 492, 51, 788, 323, 606,
  531, 739, 691, 574, 636, 589, 493, 3, 468, 444, 175, 243, 373, 325, 142,
  349, 301, 126, 78, 360, 376, 217, 744, 646, 630, 840, 936, 952, 792, 361,
  106, 274, 313, 456, 1032, 884, 549, 583, 797, 308, 383, 214, 343, 71, 477,
  389, 295, 377, 250, 130, 329, 472, 4, 165, 437, 1033, 533, 868, 599, 795,
  149, 987, 166, 292, 367, 359, 198, 55, 461, 453, 150, 7, 390, 311, 745,
  538, 562, 697, 798, 52, 596, 335, 68, 580, 319, 382, 245, 916, 567, 957,
  197, 871, 135, 340, 550, 279, 629, 366, 932, 246, 543, 941, 356, 534, 255,
  213, 887, 111, 645, 223, 457, 473, 388, 799, 310, 294, 842, 363, 379, 1034,
  937, 107, 212, 886, 362, 794, 315, 69, 582, 746, 644, 956, 278, 342, 551,
  380, 219, 631, 953, 196, 131, 870, 378, 244, 563, 917, 796, 53, 331, 598,
  747, 539, 699, 566, 628, 940, 358, 254, 535, 364, 933, 542, 247, 221, 647,
  793, 148, 164, 985, 1035, 532, 597, 869, 548, 581, 885, 476, 5, 436, 167,
  381, 251, 333, 134, 341, 70, 215, 293, 460, 452, 6, 151, 365, 357, 54,
  199, 275, 317, 110, 309, 391, 841, 101, 117, 487, 843, 100, 486, 119, 116,
  485, 103, 484, 118, 102]

private def pairBit (x y : Fin 8) : ℕ :=
  8 * min x.val y.val + max x.val y.val

private abbrev MaskAdj (m : ℕ) (x y : Fin 8) : Prop :=
  x ≠ y ∧ m.testBit (pairBit x y) = true

private def maskGraph (m : ℕ) : SimpleGraph (Fin 8) where
  Adj := MaskAdj m
  symm.symm x y h := ⟨h.1.symm, by simpa [pairBit, min_comm, max_comm] using h.2⟩
  loopless.irrefl x h := h.1 rfl

private instance (m : ℕ) : DecidableRel (maskGraph m).Adj :=
  fun x y => inferInstanceAs (Decidable (MaskAdj m x y))

private def extraPair (i : Fin 16) : Fin 8 × Fin 8 :=
  extraPairs[i.val]?.getD (0, 0)

private def closedMask (i : Fin 23) : ℕ :=
  closedMasks[i.val]?.getD 0

private def permute (i : Fin 48) (x : Fin 8) : Fin 8 :=
  ((permutations[i.val]?.getD #[])[x.val]?).getD 0

private theorem permute_injective :
    ∀ i : Fin 48, ∀ x y, permute i x = permute i y → x = y := by decide +kernel

private theorem permute_preserves_base :
    ∀ i : Fin 48, ∀ x y, MaskAdj baseMask x y →
      MaskAdj baseMask (permute i x) (permute i y) := by decide +kernel

private theorem mask_contains_base :
    ∀ i : Fin 23, ∀ x y, MaskAdj baseMask x y → MaskAdj (closedMask i) x y := by
  decide +kernel

private theorem mask_incomplete :
    ∀ i : Fin 23, ∃ x y : Fin 8, x ≠ y ∧ ¬ MaskAdj (closedMask i) x y := by
  decide +kernel

private def tripleCode (a b c : Fin 16) : ℕ :=
  coverageTable[c.val.choose 3 + b.val.choose 2 + a.val]?.getD 0

private def tripleMask (a b c : Fin 16) : Fin 23 :=
  ⟨(tripleCode a b c / 48) % 23, Nat.mod_lt _ (by decide)⟩

private def triplePermutation (a b c : Fin 16) : Fin 48 :=
  ⟨tripleCode a b c % 48, Nat.mod_lt _ (by decide)⟩

private abbrev ExtraCovered (m : ℕ) (f : Fin 8 → Fin 8) (i : Fin 16) : Prop :=
  MaskAdj m (f (extraPair i).1) (f (extraPair i).2)

private theorem table_covers_triples :
    ∀ a b c : Fin 16, a < b → b < c →
      ExtraCovered (closedMask (tripleMask a b c)) (permute (triplePermutation a b c)) a ∧
      ExtraCovered (closedMask (tripleMask a b c)) (permute (triplePermutation a b c)) b ∧
      ExtraCovered (closedMask (tripleMask a b c)) (permute (triplePermutation a b c)) c := by
  decide +kernel

private theorem extra_of_nonbase :
    ∀ x y : Fin 8, x ≠ y → ¬ MaskAdj baseMask x y →
      ∃ i : Fin 16, extraPair i = (x, y) ∨ extraPair i = (y, x) := by decide +kernel

private theorem extra_not_base :
    ∀ i : Fin 16, ¬ MaskAdj baseMask (extraPair i).1 (extraPair i).2 := by decide +kernel

private def extraEdge (i : Fin 16) : Sym2 (Fin 8) :=
  s((extraPair i).1, (extraPair i).2)

private theorem extraEdge_injective :
    ∀ i j : Fin 16, extraEdge i = extraEdge j → i = j := by decide +kernel

private theorem base_card : (maskGraph baseMask).edgeFinset.card = 12 := by decide +kernel

private def bits (x : Fin 8) : CubeVertex := fun i => x.val.testBit i.val

private theorem bits_bijective : Function.Bijective bits := by
  refine ⟨?_, ?_⟩
  · change ∀ x y : Fin 8, bits x = bits y → x = y
    decide +kernel
  · change ∀ v : CubeVertex, ∃ x : Fin 8, bits x = v
    decide +kernel

private instance cubeAdjDecidable : DecidableRel cube.Adj :=
  fun x y => inferInstanceAs
    (Decidable (x ≠ y ∧
      ((∃ i : Fin 3, x i ≠ y i ∧ ∀ j, x j ≠ y j → j = i) ∨
       (∃ i : Fin 3, y i ≠ x i ∧ ∀ j, y j ≠ x j → j = i))))

private theorem base_adj_iff_cube :
    ∀ x y : Fin 8, MaskAdj baseMask x y ↔ cube.Adj (bits x) (bits y) := by decide +kernel

private def parity (v : CubeVertex) : Bool := (v 0 != v 1) != v 2

private abbrev CubeOmission (x y : CubeVertex) : Prop :=
  parity x ≠ parity y ∧ ¬ cube.Adj x y

private theorem cube_crosses :
    ∀ x y : CubeVertex, cube.Adj x y → parity x ≠ parity y := by decide +kernel

private theorem cube_omission :
    ∀ x : CubeVertex, ∃ y : CubeVertex, CubeOmission x y ∧
      ∀ z, CubeOmission x z → z = y := by decide +kernel

private theorem parity_card : (Finset.univ.filter fun v : CubeVertex => parity v = true).card = 4 := by
  decide +kernel

private abbrev CrossMissing (m : ℕ) (q : Fin 8 → Bool) (x y : Fin 8) : Prop :=
  q x ≠ q y ∧ ¬ MaskAdj m x y

private abbrev SamePair (a b x y : Fin 8) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private abbrev CutChecked (m : ℕ) (q : Fin 8 → Bool) : Prop :=
  (∀ x, (Finset.univ.filter fun y => CrossMissing m q x y).card = 1) ∨
  (∀ a b, CrossMissing m q a b →
    ∃ x, 2 ≤ (Finset.univ.filter fun y =>
      CrossMissing m q x y ∧ ¬ SamePair a b x y).card)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem masks_checked (i : Fin 23) :
    ∀ q : Fin 8 → Bool, (Finset.univ.filter fun x => q x = true).card = 4 →
      CutChecked (closedMask i) q := by
  fin_cases i <;> decide +kernel

private abbrev Closed (K : SimpleGraph (Fin 8)) : Prop :=
  ∀ G J : SimpleGraph (Fin 8), IsCubeCompletingStep G J → G ≤ K → J ≤ K

private theorem first_step_le (G J : SimpleGraph (Fin 8)) (h : IsCubeCompletingStep G J) :
    G ≤ J := by
  obtain ⟨a, b, _, _, hchange, _⟩ := h
  intro x y he
  exact (hchange x y).mpr (Or.inl he)

private theorem step_card (G J : SimpleGraph (Fin 8)) (h : IsCubeCompletingStep G J) :
    J.edgeSet.ncard ≤ G.edgeSet.ncard + 1 := by
  obtain ⟨a, b, _, _, hchange, _⟩ := h
  have sub : J.edgeSet ⊆ insert s(a, b) G.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases (hchange x y).mp he with hG | hnew | hnew
        · exact Set.mem_insert_of_mem _ (by rwa [SimpleGraph.mem_edgeSet])
        · rcases hnew with ⟨rfl, rfl⟩
          exact Set.mem_insert _ _
        · rcases hnew with ⟨rfl, rfl⟩
          rw [Sym2.eq_swap]
          exact Set.mem_insert _ _
  exact (Set.ncard_mono sub).trans (Set.ncard_insert_le _ _)

private noncomputable def embeddingPermutation (f : CubeVertex ↪ Fin 8) : Fin 8 ≃ Fin 8 :=
  Equiv.ofBijective (fun x => f (bits x))
    ⟨f.injective.comp bits_bijective.1,
     Finite.surjective_of_injective (f.injective.comp bits_bijective.1)⟩

private theorem packed_cut {e : CubeVertex ≃ Fin 8} :
    (Finset.univ.filter fun x => parity (e.symm x) = true).card = 4 := by
  classical
  have eq :
      (Finset.univ.filter fun v : CubeVertex => parity v = true).map e.toEmbedding =
        (Finset.univ.filter fun x => parity (e.symm x) = true) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  rw [← eq, Finset.card_map, parity_card]

private theorem one_missing_impossible (m : ℕ) (q : Fin 8 → Bool)
    (O : Fin 8 → Fin 8 → Prop) (hOsym : ∀ x y, O x y → O y x)
    (hOdistinct : ∀ x y, O x y → x ≠ y)
    (hO : ∀ x, ∃ y, O x y ∧ ∀ z, O x z → z = y)
    (a b : Fin 8) (hmiss : CrossMissing m q a b) (hnot : ¬ O a b)
    (other : ∀ x y, CrossMissing m q x y → ¬ SamePair a b x y → O x y)
    (hcheck : CutChecked m q) : False := by
  have uniqueO (x y z : Fin 8) (hy : O x y) (hz : O x z) : y = z := by
    obtain ⟨w, _, huniq⟩ := hO x
    exact (huniq y hy).trans (huniq z hz).symm
  rcases hcheck with hmatching | hcollision
  · have matching (x : Fin 8) :
        ∃ y, CrossMissing m q x y ∧ ∀ z, CrossMissing m q x z → z = y := by
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hmatching x)
      have exists_mem : y ∈ (Finset.univ.filter fun w => CrossMissing m q x w) := by simp [hy]
      refine ⟨y, (Finset.mem_filter.mp exists_mem).2, ?_⟩
      intro z hz
      have hz' : z ∈ (Finset.univ.filter fun w => CrossMissing m q x w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      rwa [hy, Finset.mem_singleton] at hz'
    obtain ⟨y, hay, _⟩ := hO a
    have hya : y ≠ a := (hOdistinct a y hay).symm
    have hyb : y ≠ b := fun he => hnot (he ▸ hay)
    obtain ⟨z, hyz, _⟩ := matching y
    have hOyz := other y z hyz (fun h => h.elim (fun h => hya h.1) (fun h => hyb h.1))
    have hza := uniqueO y z a hOyz (hOsym a y hay)
    have hmay : CrossMissing m q a y := by
      subst z
      exact ⟨hyz.1.symm, fun h => hyz.2 ((maskGraph m).adj_symm h)⟩
    obtain ⟨w, _, huniq⟩ := matching a
    exact hyb ((huniq y hmay).trans (huniq b hmiss).symm)
  · obtain ⟨x, hx⟩ := hcollision a b hmiss
    obtain ⟨w, _, huniq⟩ := hO x
    have sub : (Finset.univ.filter fun y =>
        CrossMissing m q x y ∧ ¬ SamePair a b x y) ⊆ {w} := by
      intro y hy
      obtain ⟨_, hm, hs⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_singleton.mpr (huniq y (other x y hm hs))
    have bound := Finset.card_le_card sub
    simp only [Finset.card_singleton] at bound
    omega

private noncomputable def cubeEquiv (f : CubeVertex ↪ Fin 8) : CubeVertex ≃ Fin 8 :=
  Equiv.ofBijective f ⟨f.injective, fun x => by
    obtain ⟨i, hi⟩ := (embeddingPermutation f).surjective x
    exact ⟨bits i, hi⟩⟩

private theorem mask_closed (i : Fin 23) : Closed (maskGraph (closedMask i)) := by
  intro G J hstep hbound
  obtain ⟨a, b, _, _, hchange, f, hmap, x, y, hxy, hxa, hyb⟩ := hstep
  let e := cubeEquiv f
  let q (u : Fin 8) := parity (e.symm u)
  let O (u v : Fin 8) := CubeOmission (e.symm u) (e.symm v)
  have he (u : Fin 8) : f (e.symm u) = u := e.apply_symm_apply u
  have hx : e.symm a = x := e.injective ((he a).trans hxa.symm)
  have hy : e.symm b = y := e.injective ((he b).trans hyb.symm)
  have hnew : cube.Adj (e.symm a) (e.symm b) := by rwa [hx, hy]
  have hnewIn : MaskAdj (closedMask i) a b := by
    by_contra hno
    have hm : CrossMissing (closedMask i) q a b := ⟨cube_crosses _ _ hnew, hno⟩
    have hOsym (u v : Fin 8) (h : O u v) : O v u :=
      ⟨h.1.symm, fun h' => h.2 h'.symm⟩
    have hOne (u : Fin 8) : ∃ v, O u v ∧ ∀ w, O u w → w = v := by
      obtain ⟨z, hz, only⟩ := cube_omission (e.symm u)
      refine ⟨e z, ?_, ?_⟩
      · simpa only [O, Equiv.symm_apply_apply] using hz
      · intro w hw
        apply e.symm.injective
        rw [Equiv.symm_apply_apply]
        exact only _ hw
    have hOther (u v : Fin 8) (h : CrossMissing (closedMask i) q u v)
        (hn : ¬ SamePair a b u v) : O u v := by
      refine ⟨h.1, fun hAdj => h.2 (hbound ?_)⟩
      have hj := hmap _ _ hAdj
      simp only [he] at hj
      exact ((hchange u v).mp hj).resolve_right hn
    exact one_missing_impossible _ q O hOsym (fun u v h huv => h.1 (congrArg q huv))
      hOne a b hm (fun h => h.2 hnew) hOther (masks_checked i q (packed_cut (e := e)))
  intro u v huv
  rcases (hchange u v).mp huv with hg | h | h
  · exact hbound hg
  · rcases h with ⟨rfl, rfl⟩
    exact hnewIn
  · rcases h with ⟨rfl, rfl⟩
    exact (maskGraph _).adj_symm hnewIn

private theorem closed_comap (K : SimpleGraph (Fin 8)) (hK : Closed K) (e : Fin 8 ≃ Fin 8) :
    Closed (K.comap e) := by
  intro G J hstep hbound
  have translated : IsCubeCompletingStep (G.comap e.symm) (J.comap e.symm) := by
    obtain ⟨a, b, hne, hnew, hchange, f, hmap, x, y, hxy, hxa, hyb⟩ := hstep
    have cancel (u v : Fin 8) : e.symm u = v ↔ u = e v := by
      constructor
      · intro h
        rw [← h, Equiv.apply_symm_apply]
      · rintro rfl
        exact e.symm_apply_apply v
    refine ⟨e a, e b, fun h => hne (e.injective h), ?_, ?_, f.trans e.toEmbedding, ?_, ?_⟩
    · simpa only [SimpleGraph.comap_adj, Equiv.symm_apply_apply] using hnew
    · intro u v
      simpa only [SimpleGraph.comap_adj, cancel] using hchange (e.symm u) (e.symm v)
    · intro u v huv
      change J.Adj (e.symm (e (f u))) (e.symm (e (f v)))
      simpa only [Equiv.symm_apply_apply] using hmap u v huv
    · exact ⟨x, y, hxy, congrArg e hxa, congrArg e hyb⟩
  have translated_bound : G.comap e.symm ≤ K := by
    intro u v h
    simpa only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] using hbound h
  have hJ := hK _ _ translated translated_bound
  intro u v h
  apply hJ
  simpa only [SimpleGraph.comap_adj, Equiv.symm_apply_apply] using h

private theorem bounded_extras (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hcube : maskGraph baseMask ≤ G) (hsmall : G.edgeSet.ncard ≤ 15) :
    (Finset.univ.filter fun i : Fin 16 => G.Adj (extraPair i).1 (extraPair i).2).card ≤ 3 := by
  classical
  let D := Finset.univ.filter fun i : Fin 16 => G.Adj (extraPair i).1 (extraPair i).2
  let e : Fin 16 ↪ Sym2 (Fin 8) := ⟨extraEdge, extraEdge_injective⟩
  have hsubset : D.map e ⊆ G.edgeFinset \ (maskGraph baseMask).edgeFinset := by
    intro uv huv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp huv
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · apply SimpleGraph.mem_edgeFinset.mpr
      change extraEdge i ∈ G.edgeSet
      rw [extraEdge, SimpleGraph.mem_edgeSet]
      exact (Finset.mem_filter.mp hi).2
    · intro hadj
      have he : extraEdge i ∈ (maskGraph baseMask).edgeSet := SimpleGraph.mem_edgeFinset.mp hadj
      rw [extraEdge, SimpleGraph.mem_edgeSet] at he
      exact extra_not_base i he
  have hs := Finset.card_le_card hsubset
  rw [Finset.card_map,
    Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono hcube), base_card] at hs
  rw [Set.ncard_eq_toFinset_card'] at hsmall
  change D.card ≤ 3
  change G.edgeFinset.card ≤ 15 at hsmall
  omega

set_option maxRecDepth 8192 in
private theorem covered_by_proper_closed (G : SimpleGraph (Fin 8)) (hcube : maskGraph baseMask ≤ G)
    (hsmall : G.edgeSet.ncard ≤ 15) :
    ∃ C : SimpleGraph (Fin 8), G ≤ C ∧ Closed C ∧ ∃ x y, x ≠ y ∧ ¬ C.Adj x y := by
  classical
  let D := Finset.univ.filter fun i : Fin 16 => G.Adj (extraPair i).1 (extraPair i).2
  have hcard : D.card ≤ 3 := bounded_extras G hcube hsmall
  obtain ⟨T, hDT, _, hT⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ D) hcard
      (show 3 ≤ (Finset.univ : Finset (Fin 16)).card by decide)
  let e := T.orderIsoOfFin hT
  let a : Fin 16 := e 0
  let b : Fin 16 := e 1
  let c : Fin 16 := e 2
  have hab : a < b := e.strictMono (show (0 : Fin 3) < 1 by decide)
  have hbc : b < c := e.strictMono (show (1 : Fin 3) < 2 by decide)
  let m := tripleMask a b c
  let p := triplePermutation a b c
  let r : Fin 8 ≃ Fin 8 := Equiv.ofBijective (permute p)
    ⟨permute_injective p, Finite.surjective_of_injective (permute_injective p)⟩
  let C := (maskGraph (closedMask m)).comap r
  have covers (i : Fin 16) (hi : i ∈ D) :
      C.Adj (extraPair i).1 (extraPair i).2 := by
    change ExtraCovered (closedMask m) (permute p) i
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hDT hi⟩
    have hval := congrArg Subtype.val hj
    have triple := table_covers_triples a b c hab hbc
    fin_cases j
    · change a = i at hval
      subst i
      exact triple.1
    · change b = i at hval
      subst i
      exact triple.2.1
    · change c = i at hval
      subst i
      exact triple.2.2
  refine ⟨C, ?_, closed_comap _ (mask_closed m) r, ?_⟩
  · intro u v huv
    by_cases h : MaskAdj baseMask u v
    · change MaskAdj (closedMask m) (permute p u) (permute p v)
      exact mask_contains_base m _ _ (permute_preserves_base p _ _ h)
    · obtain ⟨i, hi | hi⟩ := extra_of_nonbase u v huv.ne h
      · have hid : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hi] using huv⟩
        simpa [hi] using covers i hid
      · have hid : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hi] using huv.symm⟩
        have hcv : C.Adj v u := by simpa [hi] using covers i hid
        exact hcv.symm
  · obtain ⟨u, v, hne, hno⟩ := mask_incomplete m
    refine ⟨r.symm u, r.symm v, fun h => hne (r.symm.injective h), ?_⟩
    change ¬ MaskAdj (closedMask m) (r (r.symm u)) (r (r.symm v))
    simpa only [Equiv.apply_symm_apply] using hno

private theorem eight_lower (G : SimpleGraph (Fin 8)) (hG : IsWeaklyCubeSaturated G) :
    15 ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨steps, stage, h0, hl, hs⟩ := hG
  cases steps with
  | zero =>
    have htop : G = ⊤ := h0.symm.trans hl
    rw [htop, ws_top_ncard]
    decide
  | succ k =>
    by_contra h
    let first := stage (0 : Fin (k + 1)).succ
    have hFirst : IsCubeCompletingStep (stage 0) first := hs 0
    have hFirstCard : first.edgeSet.ncard ≤ 15 := by
      have hc := step_card _ _ hFirst
      rw [h0] at hc
      omega
    have hFirstData := hFirst
    obtain ⟨_, _, _, _, _, f, hmap, _⟩ := hFirstData
    let e := embeddingPermutation f
    let D := first.comap e
    have hnorm : D.edgeSet.ncard = first.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      exact (SimpleGraph.Iso.comap e first).card_edgeFinset_eq
    have hcube : maskGraph baseMask ≤ D := by
      intro u v hAdj
      exact hmap _ _ ((base_adj_iff_cube u v).mp hAdj)
    obtain ⟨C, hDC, hClosed, x, y, hne, hno⟩ :=
      covered_by_proper_closed D hcube (hnorm.trans_le hFirstCard)
    let upper := C.comap e.symm
    have hFirstUpper : first ≤ upper := by
      intro u v huv
      apply hDC
      simpa only [D, SimpleGraph.comap_adj, Equiv.apply_symm_apply] using huv
    have hAll (i : Fin (k + 1 + 1)) : stage i ≤ upper := by
      refine Fin.induction ((first_step_le _ _ hFirst).trans hFirstUpper) ?_ i
      intro j hj
      exact closed_comap _ hClosed e.symm _ _ (hs j) hj
    have hLast := hAll (Fin.last (k + 1))
    rw [hl] at hLast
    have hAdj : (⊤ : SimpleGraph (Fin 8)).Adj (e x) (e y) :=
      fun he => hne (e.injective he)
    exact hno (by
      simpa only [upper, SimpleGraph.comap_adj, Equiv.symm_apply_apply] using hLast hAdj)

def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → n ≤ 13 → ∀ G : SimpleGraph (Fin n),
    IsWeaklyCubeSaturated G → proposedValue n ≤ G.edgeSet.ncard

def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n → ∀ G : SimpleGraph (Fin n),
    IsWeaklyCubeSaturated G → proposedValue n ≤ G.edgeSet.ncard

theorem main : H1 → H2 → OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1.H2 := by
  intro small large n hn G hG
  by_cases h8 : n = 8
  · subst n
    exact eight_lower G hG
  · by_cases h13 : n ≤ 13
    · exact small n (by omega) h13 G hG
    · exact large n (by omega) G hG

end OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1_H2_R2
