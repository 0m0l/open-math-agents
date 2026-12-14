import OMAStatements.S_mo_474314

/-!
# Disproof of mo-474314 (Five-colorability of 1-planar graphs with minimum degree 7)

We construct a 48-vertex 1-planar graph `G` with `G.minDegree = 7` containing `K_6`
(so `¬ G.Colorable 5`). Geometrically, `G` consists of two nested 1-planar
rhombicuboctahedron drawings (each with all 18 square faces convex and both diagonals
added) connected across an empty inner triangle of the outer drawing and the outer
triangle of the inner drawing by the 9 edges of `K_{3,3}` (3 convex trapezoids with
crossed diagonals), forming `K_6`.
-/

namespace OMA.P_mo_474314

open OMA.S_mo_474314

def pxVal : Nat → Int
  | 0 => 2315
  | 1 => 702
  | 2 => 702
  | 3 => 545
  | 4 => -459
  | 5 => -235
  | 6 => -235
  | 7 => -108
  | 8 => -1158
  | 9 => 85
  | 10 => 229
  | 11 => 264
  | 12 => -787
  | 13 => -272
  | 14 => -29
  | 15 => 54
  | 16 => -1158
  | 17 => 229
  | 18 => 85
  | 19 => 264
  | 20 => -787
  | 21 => -29
  | 22 => -272
  | 23 => 54
  | 24 => -47
  | 25 => -17
  | 26 => -12
  | 27 => -11
  | 28 => 9
  | 29 => 4
  | 30 => 6
  | 31 => 2
  | 32 => 13
  | 33 => -6
  | 34 => -3
  | 35 => -5
  | 36 => 14
  | 37 => 3
  | 38 => 2
  | 39 => -1
  | 40 => 34
  | 41 => -7
  | 42 => 3
  | 43 => -6
  | 44 => 18
  | 45 => -1
  | 46 => 8
  | 47 => -2
  | _ => 0

def pyVal : Nat → Int
  | 0 => 0
  | 1 => -504
  | 2 => 504
  | 3 => 0
  | 4 => 0
  | 5 => -169
  | 6 => 169
  | 7 => 0
  | 8 => -2005
  | 9 => -860
  | 10 => 397
  | 11 => 119
  | 12 => -356
  | 13 => -472
  | 14 => 288
  | 15 => 94
  | 16 => 2005
  | 17 => -397
  | 18 => 860
  | 19 => -119
  | 20 => 356
  | 21 => -288
  | 22 => 472
  | 23 => -94
  | 24 => -12
  | 25 => 7
  | 26 => -14
  | 27 => -3
  | 28 => 2
  | 29 => 5
  | 30 => -2
  | 31 => 1
  | 32 => 47
  | 33 => 17
  | 34 => -9
  | 35 => -4
  | 36 => 11
  | 37 => 11
  | 38 => -6
  | 39 => -2
  | 40 => -35
  | 41 => 7
  | 42 => -18
  | 43 => 1
  | 44 => -3
  | 45 => 6
  | 46 => -8
  | 47 => 2
  | _ => 0

def pt (v : Fin 48) : Int × Int := (pxVal v.1, pyVal v.1)

def adjMaskVal : Nat → Nat
  | 0 => 328462
  | 1 => 656141
  | 2 => 330763
  | 3 => 658439
  | 4 => 5255392
  | 5 => 10498256
  | 6 => 5292208
  | 7 => 1103833907312
  | 8 => 1126915
  | 9 => 2240771
  | 10 => 4507660
  | 11 => 8963084
  | 12 => 1123120
  | 13 => 2233136
  | 14 => 4492480
  | 15 => 1103832304832
  | 16 => 5509381
  | 17 => 11018762
  | 18 => 5325829
  | 19 => 10651658
  | 20 => 4526416
  | 21 => 9052832
  | 22 => 1393744
  | 23 => 1103826159776
  | 24 => 5510686343296
  | 25 => 11008219283456
  | 26 => 5549282295808
  | 27 => 11046773325824
  | 28 => 88170846748672
  | 29 => 176131508535296
  | 30 => 88788516732928
  | 31 => 176748373213184
  | 32 => 18906504790144
  | 33 => 37593899073536
  | 34 => 75625985474560
  | 35 => 150375596294144
  | 36 => 18842826833920
  | 37 => 37465805029376
  | 38 => 75371307335680
  | 39 => 149863220117504
  | 40 => 92432083484800
  | 41 => 184864150126592
  | 42 => 89352583512064
  | 43 => 178705167024128
  | 44 => 75940658937856
  | 45 => 151881317875712
  | 46 => 23383144136704
  | 47 => 46766288273408
  | _ => 0

def adjBool (u v : Fin 48) : Bool := ((adjMaskVal u.1 >>> v.1) &&& 1) == 1

def edgeChunk0 : List (Fin 48 × Fin 48) := [(0, 1), (0, 2), (0, 3), (0, 8), (0, 9), (0, 16), (0, 18), (1, 2), (1, 3), (1, 8), (1, 9), (1, 17), (1, 19), (2, 3), (2, 10), (2, 11), (2, 16), (2, 18), (3, 10), (3, 11)]
def edgeChunk1 : List (Fin 48 × Fin 48) := [(3, 17), (3, 19), (4, 5), (4, 6), (4, 7), (4, 12), (4, 13), (4, 20), (4, 22), (5, 6), (5, 7), (5, 12), (5, 13), (5, 21), (5, 23), (6, 7), (6, 14), (6, 15), (6, 20), (6, 22)]
def edgeChunk2 : List (Fin 48 × Fin 48) := [(7, 14), (7, 15), (7, 21), (7, 23), (7, 24), (7, 32), (7, 40), (8, 9), (8, 12), (8, 13), (8, 16), (8, 20), (9, 12), (9, 13), (9, 17), (9, 21), (10, 11), (10, 14), (10, 15), (10, 18)]
def edgeChunk3 : List (Fin 48 × Fin 48) := [(10, 22), (11, 14), (11, 15), (11, 19), (11, 23), (12, 13), (12, 16), (12, 20), (13, 17), (13, 21), (14, 15), (14, 18), (14, 22), (15, 19), (15, 23), (15, 24), (15, 32), (15, 40), (16, 18), (16, 20)]
def edgeChunk4 : List (Fin 48 × Fin 48) := [(16, 22), (17, 19), (17, 21), (17, 23), (18, 20), (18, 22), (19, 21), (19, 23), (20, 22), (21, 23), (23, 24), (23, 32), (23, 40), (24, 25), (24, 26), (24, 27), (24, 32), (24, 33), (24, 40), (24, 42)]
def edgeChunk5 : List (Fin 48 × Fin 48) := [(25, 26), (25, 27), (25, 32), (25, 33), (25, 41), (25, 43), (26, 27), (26, 34), (26, 35), (26, 40), (26, 42), (27, 34), (27, 35), (27, 41), (27, 43), (28, 29), (28, 30), (28, 31), (28, 36), (28, 37)]
def edgeChunk6 : List (Fin 48 × Fin 48) := [(28, 44), (28, 46), (29, 30), (29, 31), (29, 36), (29, 37), (29, 45), (29, 47), (30, 31), (30, 38), (30, 39), (30, 44), (30, 46), (31, 38), (31, 39), (31, 45), (31, 47), (32, 33), (32, 36), (32, 37)]
def edgeChunk7 : List (Fin 48 × Fin 48) := [(32, 40), (32, 44), (33, 36), (33, 37), (33, 41), (33, 45), (34, 35), (34, 38), (34, 39), (34, 42), (34, 46), (35, 38), (35, 39), (35, 43), (35, 47), (36, 37), (36, 40), (36, 44), (37, 41), (37, 45)]
def edgeChunk8 : List (Fin 48 × Fin 48) := [(38, 39), (38, 42), (38, 46), (39, 43), (39, 47), (40, 42), (40, 44), (40, 46), (41, 43), (41, 45), (41, 47), (42, 44), (42, 46), (43, 45), (43, 47), (44, 46), (45, 47)]

def edgeChunks : List (List (Fin 48 × Fin 48)) := [edgeChunk0, edgeChunk1, edgeChunk2, edgeChunk3, edgeChunk4, edgeChunk5, edgeChunk6, edgeChunk7, edgeChunk8]

def edgeList : List (Fin 48 × Fin 48) := edgeChunks.flatten

def mate (e : Fin 48 × Fin 48) : Fin 48 × Fin 48 :=
  match (e.1.1, e.2.1) with
  | (0, 3) => (1, 2)
  | (0, 9) => (1, 8)
  | (0, 18) => (2, 16)
  | (1, 2) => (0, 3)
  | (1, 8) => (0, 9)
  | (1, 19) => (3, 17)
  | (2, 11) => (3, 10)
  | (2, 16) => (0, 18)
  | (3, 10) => (2, 11)
  | (3, 17) => (1, 19)
  | (4, 7) => (5, 6)
  | (4, 13) => (5, 12)
  | (4, 22) => (6, 20)
  | (5, 6) => (4, 7)
  | (5, 12) => (4, 13)
  | (5, 23) => (7, 21)
  | (6, 15) => (7, 14)
  | (6, 20) => (4, 22)
  | (7, 14) => (6, 15)
  | (7, 21) => (5, 23)
  | (7, 32) => (15, 24)
  | (7, 40) => (23, 24)
  | (8, 13) => (9, 12)
  | (8, 20) => (12, 16)
  | (9, 12) => (8, 13)
  | (9, 21) => (13, 17)
  | (10, 15) => (11, 14)
  | (10, 22) => (14, 18)
  | (11, 14) => (10, 15)
  | (11, 23) => (15, 19)
  | (12, 16) => (8, 20)
  | (13, 17) => (9, 21)
  | (14, 18) => (10, 22)
  | (15, 19) => (11, 23)
  | (15, 24) => (7, 32)
  | (15, 40) => (23, 32)
  | (16, 22) => (18, 20)
  | (17, 23) => (19, 21)
  | (18, 20) => (16, 22)
  | (19, 21) => (17, 23)
  | (23, 24) => (7, 40)
  | (23, 32) => (15, 40)
  | (24, 27) => (25, 26)
  | (24, 33) => (25, 32)
  | (24, 42) => (26, 40)
  | (25, 26) => (24, 27)
  | (25, 32) => (24, 33)
  | (25, 43) => (27, 41)
  | (26, 35) => (27, 34)
  | (26, 40) => (24, 42)
  | (27, 34) => (26, 35)
  | (27, 41) => (25, 43)
  | (28, 31) => (29, 30)
  | (28, 37) => (29, 36)
  | (28, 46) => (30, 44)
  | (29, 30) => (28, 31)
  | (29, 36) => (28, 37)
  | (29, 47) => (31, 45)
  | (30, 39) => (31, 38)
  | (30, 44) => (28, 46)
  | (31, 38) => (30, 39)
  | (31, 45) => (29, 47)
  | (32, 37) => (33, 36)
  | (32, 44) => (36, 40)
  | (33, 36) => (32, 37)
  | (33, 45) => (37, 41)
  | (34, 39) => (35, 38)
  | (34, 46) => (38, 42)
  | (35, 38) => (34, 39)
  | (35, 47) => (39, 43)
  | (36, 40) => (32, 44)
  | (37, 41) => (33, 45)
  | (38, 42) => (34, 46)
  | (39, 43) => (35, 47)
  | (40, 46) => (42, 44)
  | (41, 47) => (43, 45)
  | (42, 44) => (40, 46)
  | (43, 45) => (41, 47)
  | _ => (0, 0)

def iorient (a b c : Int × Int) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def idot (a b c : Int × Int) : Int :=
  (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)

def vertexNotOnOpenSeg (v a b : Int × Int) : Bool :=
  (iorient a b v != 0) || (idot a v b <= 0) || (idot b v a <= 0)

def sameSide (a b c d : Int × Int) : Bool :=
  let o1 := iorient a b c
  let o2 := iorient a b d
  (o1 > 0 && o2 >= 0) || (o1 >= 0 && o2 > 0) || (o1 < 0 && o2 <= 0) || (o1 <= 0 && o2 < 0)

def disjointOpenSeg (a b c d : Int × Int) : Bool :=
  (max a.1 b.1 < min c.1 d.1) || (max c.1 d.1 < min a.1 b.1) ||
  (max a.2 b.2 < min c.2 d.2) || (max c.2 d.2 < min a.2 b.2) ||
  sameSide a b c d || sameSide c d a b

def crossDet (a b c d : Int × Int) : Int :=
  (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)

def checkPosInj : Bool :=
  (List.finRange 48).all fun u =>
    (List.finRange 48).all fun v =>
      (u == v) || (pt u != pt v)

def checkEdgesComplete : Bool :=
  (List.finRange 48).all fun u =>
    (List.finRange 48).all fun v =>
      !(u < v) || !(adjBool u v) || edgeChunks.any (fun c => c.contains (u, v))

def checkVertexAvoid : Bool :=
  edgeChunks.all fun c =>
    c.all fun e =>
      let a := pt e.1
      let b := pt e.2
      (List.finRange 48).all fun v =>
        vertexNotOnOpenSeg (pt v) a b

def checkChunkPairs (c1 : List (Fin 48 × Fin 48)) : Bool :=
  c1.all fun e1 =>
    let a := pt e1.1
    let b := pt e1.2
    let m := mate e1
    edgeChunks.all fun c2 =>
      c2.all fun e2 =>
        (e1 == e2) || (m == e2) || disjointOpenSeg a b (pt e2.1) (pt e2.2)

def checkCrossDet : Bool :=
  edgeChunks.all fun c =>
    c.all fun e1 =>
      let e2 := mate e1
      (e2 == (0, 0)) || (crossDet (pt e1.1) (pt e1.2) (pt e2.1) (pt e2.2) != 0)

theorem posInj_ok : checkPosInj = true := by decide
theorem edgesComplete_ok : checkEdgesComplete = true := by decide
theorem vertexAvoid_ok : checkVertexAvoid = true := by decide
theorem edgePairs_chunk0_ok : checkChunkPairs edgeChunk0 = true := by decide
theorem edgePairs_chunk1_ok : checkChunkPairs edgeChunk1 = true := by decide
theorem edgePairs_chunk2_ok : checkChunkPairs edgeChunk2 = true := by decide
theorem edgePairs_chunk3_ok : checkChunkPairs edgeChunk3 = true := by decide
theorem edgePairs_chunk4_ok : checkChunkPairs edgeChunk4 = true := by decide
theorem edgePairs_chunk5_ok : checkChunkPairs edgeChunk5 = true := by decide
theorem edgePairs_chunk6_ok : checkChunkPairs edgeChunk6 = true := by decide
theorem edgePairs_chunk7_ok : checkChunkPairs edgeChunk7 = true := by decide
theorem edgePairs_chunk8_ok : checkChunkPairs edgeChunk8 = true := by decide
theorem crossDet_ok : checkCrossDet = true := by decide

theorem edgePairs_ok :
    ∀ e1 ∈ edgeList, ∀ e2 ∈ edgeList,
      (e1 = e2) ∨ (mate e1 = e2) ∨ disjointOpenSeg (pt e1.1) (pt e1.2) (pt e2.1) (pt e2.2) = true := by
  have hall : edgeChunks.all checkChunkPairs = true := by
    simp only [edgeChunks, List.all_cons, List.all_nil, Bool.and_true,
      edgePairs_chunk0_ok, edgePairs_chunk1_ok, edgePairs_chunk2_ok,
      edgePairs_chunk3_ok, edgePairs_chunk4_ok, edgePairs_chunk5_ok,
      edgePairs_chunk6_ok, edgePairs_chunk7_ok, edgePairs_chunk8_ok]
  intro e1 he1 e2 he2
  rw [edgeList, List.mem_flatten] at he1 he2
  obtain ⟨c1, hc1, he1'⟩ := he1
  obtain ⟨c2, hc2, he2'⟩ := he2
  have h1 := (List.all_eq_true.mp hall) c1 hc1
  have h2 := (List.all_eq_true.mp h1) e1 he1'
  have h3 := (List.all_eq_true.mp h2) c2 hc2
  have h4 := (List.all_eq_true.mp h3) e2 he2'
  have h4' : ((e1 == e2 || mate e1 == e2) ||
      disjointOpenSeg (pt e1.1) (pt e1.2) (pt e2.1) (pt e2.2)) = true := h4
  rcases (Bool.or_eq_true _ _).mp h4' with h12 | h3
  · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
    · exact Or.inl (beq_iff_eq.mp h1)
    · exact Or.inr (Or.inl (beq_iff_eq.mp h2))
  · exact Or.inr (Or.inr h3)

theorem adjBool_symm : ∀ u v : Fin 48, adjBool u v = true → adjBool v u = true := by decide
theorem adjBool_irrefl : ∀ v : Fin 48, adjBool v v ≠ true := by decide

def G : SimpleGraph (Fin 48) where
  Adj u v := adjBool u v = true
  symm := ⟨adjBool_symm⟩
  loopless := ⟨adjBool_irrefl⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (adjBool u v = true))

def k6Verts : Fin 6 → Fin 48 := ![7, 15, 23, 24, 32, 40]

theorem k6_adj : ∀ i j : Fin 6, i ≠ j → G.Adj (k6Verts i) (k6Verts j) := by decide

theorem not_colorable_5 : ¬ G.Colorable 5 := by
  intro ⟨c⟩
  have hlt : Fintype.card (Fin 5) < Fintype.card (Fin 6) := by decide
  obtain ⟨i, j, hij, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (k6Verts i)) hlt
  exact c.valid (k6_adj i j hij) hceq

theorem deg_ge_7 : ∀ v : Fin 48, 7 ≤ G.degree v := by decide
theorem deg_0_eq_7 : G.degree 0 = 7 := by decide

theorem minDeg_eq_7 : G.minDegree = 7 := by
  apply le_antisymm
  · exact (G.minDegree_le_degree 0).trans_eq deg_0_eq_7
  · exact G.le_minDegree_of_forall_le_degree 7 deg_ge_7

noncomputable def pos (v : Fin 48) : Plane :=
  WithLp.toLp 2 ![(pxVal v.1 : ℝ), (pyVal v.1 : ℝ)]

theorem pos_coord0 (v : Fin 48) : pos v 0 = (pxVal v.1 : ℝ) := rfl
theorem pos_coord1 (v : Fin 48) : pos v 1 = (pyVal v.1 : ℝ) := rfl

theorem pos_injective : Function.Injective pos := by
  intro u v huv
  have h0 : (pxVal u.1 : ℝ) = (pxVal v.1 : ℝ) := by
    have := congrArg (fun p : Plane => p 0) huv
    simpa [pos_coord0] using this
  have h1 : (pyVal u.1 : ℝ) = (pyVal v.1 : ℝ) := by
    have := congrArg (fun p : Plane => p 1) huv
    simpa [pos_coord1] using this
  have hpx : pxVal u.1 = pxVal v.1 := by exact_mod_cast h0
  have hpy : pyVal u.1 = pyVal v.1 := by exact_mod_cast h1
  by_contra hne
  have h := (List.all_eq_true.mp posInj_ok) u (List.mem_finRange u)
  have h' := (List.all_eq_true.mp h) v (List.mem_finRange v)
  simp [bne, beq_iff_eq, hne, pt, hpx, hpy] at h'

noncomputable def seg (p q : Plane) : C(unitInterval, Plane) :=
  ⟨fun t => (1 - (t : ℝ)) • p + (t : ℝ) • q, by fun_prop⟩

def orderedPair (s : Sym2 (Fin 48)) : Fin 48 × Fin 48 :=
  Sym2.lift ⟨fun u v => if u ≤ v then (u, v) else (v, u), by
    intro u v
    dsimp
    split_ifs with h1 h2 h2
    · have : u = v := le_antisymm h1 h2
      subst this; rfl
    · rfl
    · rfl
    · exact absurd (le_total u v) (by simp [h1, h2])⟩ s

theorem orderedPair_mk (u v : Fin 48) :
    orderedPair s(u, v) = if u ≤ v then (u, v) else (v, u) := rfl

theorem orderedPair_in_edgeList (e : G.edgeSet) : orderedPair e.1 ∈ edgeList := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := hs
    have hne : u ≠ v := G.ne_of_adj hadj
    have hlt : ∀ a b : Fin 48, a < b → adjBool a b = true → (a, b) ∈ edgeList := by
      intro a b hab hbool
      have h1 := (List.all_eq_true.mp edgesComplete_ok) a (List.mem_finRange a)
      have h2 := (List.all_eq_true.mp h1) b (List.mem_finRange b)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
        List.contains_eq_mem, decide_eq_true_eq] at h2
      rcases h2 with (hnot | hnot) | ⟨c, hc, hmem⟩
      · exact absurd hab hnot
      · exact absurd (hbool.symm.trans hnot) (by decide)
      · exact List.mem_flatten.mpr ⟨c, hc, hmem⟩
    rw [orderedPair_mk]
    split_ifs with huv
    · exact hlt u v (lt_of_le_of_ne huv hne) hadj
    · exact hlt v u (lt_of_not_ge huv) (adjBool_symm u v hadj)

theorem orderedPair_inj {e1 e2 : G.edgeSet} (h : orderedPair e1.1 = orderedPair e2.1) :
    e1 = e2 := by
  apply Subtype.ext
  rcases e1 with ⟨s1, _⟩
  rcases e2 with ⟨s2, _⟩
  induction s1 using Sym2.ind with
  | _ u1 v1 =>
    induction s2 using Sym2.ind with
    | _ u2 v2 =>
      dsimp only at h
      rw [orderedPair_mk, orderedPair_mk] at h
      split_ifs at h with h1 h2 h2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Sym2.eq_swap
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Sym2.eq_swap
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl

noncomputable def arc (e : G.edgeSet) : C(unitInterval, Plane) :=
  let p := orderedPair e.1
  seg (pos p.1) (pos p.2)

theorem seg_inj {p q : Plane} (hpq : p ≠ q) : Function.Injective (seg p q) := by
  intro t1 t2 ht
  dsimp [seg] at ht
  have hsub : ((t1 : ℝ) - (t2 : ℝ)) • (q - p) = 0 := by
    have h0 : (1 - (t1 : ℝ)) • p + (t1 : ℝ) • q - ((1 - (t2 : ℝ)) • p + (t2 : ℝ) • q) = 0 :=
      sub_eq_zero.mpr ht
    calc ((t1 : ℝ) - (t2 : ℝ)) • (q - p)
        = (1 - (t1 : ℝ)) • p + (t1 : ℝ) • q - ((1 - (t2 : ℝ)) • p + (t2 : ℝ) • q) := by
          module
      _ = 0 := h0
  rcases smul_eq_zero.mp hsub with hdt | hqp
  · exact Subtype.ext (sub_eq_zero.mp hdt)
  · exact absurd (sub_eq_zero.mp hqp).symm hpq

theorem arc_inj (e : G.edgeSet) : Function.Injective (arc e) := by
  apply seg_inj
  apply pos_injective.ne
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := G.ne_of_adj hs
    dsimp [orderedPair_mk]
    split_ifs
    · exact hne
    · exact hne.symm

theorem arc_endpoints (e : G.edgeSet) : Sym2.map pos e.1 = s(arc e 0, arc e 1) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have h0 : ∀ p q : Plane, seg p q 0 = p := fun p q => by simp [seg]
    have h1 : ∀ p q : Plane, seg p q 1 = q := fun p q => by simp [seg]
    dsimp [arc, orderedPair_mk]
    split_ifs <;> simp [h0, h1, Sym2.eq_swap]

def rorient (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

def rdot (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1)

theorem rorient_pos (a b c : Fin 48) :
    rorient (pos a) (pos b) (pos c) = (iorient (pt a) (pt b) (pt c) : ℝ) := by
  simp [rorient, iorient, pt, pos_coord0, pos_coord1]

theorem rdot_pos (a b c : Fin 48) :
    rdot (pos a) (pos b) (pos c) = (idot (pt a) (pt b) (pt c) : ℝ) := by
  simp [rdot, idot, pt, pos_coord0, pos_coord1]

theorem rorient_seg (a b c d : Plane) (t : ℝ) :
    rorient a b ((1 - t) • c + t • d) = (1 - t) * rorient a b c + t * rorient a b d := by
  simp [rorient]; ring

theorem rdot_seg_left (a b : Plane) (t : ℝ) :
    rdot a ((1 - t) • a + t • b) b = t * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
  simp [rdot]; ring

theorem rdot_seg_right (a b : Plane) (t : ℝ) :
    rdot b ((1 - t) • a + t • b) a = (1 - t) * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
  simp [rdot]; ring

theorem seg_coord0 (a b : Plane) (t : ℝ) :
    ((1 - t) • a + t • b) 0 = (1 - t) * a 0 + t * b 0 := by
  simp

theorem seg_coord1 (a b : Plane) (t : ℝ) :
    ((1 - t) • a + t • b) 1 = (1 - t) * a 1 + t * b 1 := by
  simp

theorem arc_avoids_vertices (e : G.edgeSet) (v : Fin 48) : pos v ∉ edgeInterior (arc e) := by
  rintro ⟨t, ht, htv⟩
  have hmem := orderedPair_in_edgeList e
  rw [edgeList, List.mem_flatten] at hmem
  obtain ⟨c, hc, hec⟩ := hmem
  have hcheck0 := (List.all_eq_true.mp vertexAvoid_ok) c hc
  have hcheck := (List.all_eq_true.mp hcheck0) (orderedPair e.1) hec
  have hv := (List.all_eq_true.mp hcheck) v (List.mem_finRange v)
  set a := (orderedPair e.1).1
  set b := (orderedPair e.1).2
  have hab : pos a ≠ pos b := by
    apply pos_injective.ne
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u w =>
      have hne : u ≠ w := G.ne_of_adj hs
      dsimp [a, b, orderedPair_mk]
      split_ifs
      · exact hne
      · exact hne.symm
  have hsq_pos : 0 < (pos b 0 - pos a 0) ^ 2 + (pos b 1 - pos a 1) ^ 2 := by
    by_contra hle
    have h0 : (pos b 0 - pos a 0) ^ 2 + (pos b 1 - pos a 1) ^ 2 ≤ 0 := le_of_not_gt hle
    have h0' : (pos b 0 - pos a 0) ^ 2 = 0 ∧ (pos b 1 - pos a 1) ^ 2 = 0 := by
      constructor <;> nlinarith [sq_nonneg (pos b 0 - pos a 0), sq_nonneg (pos b 1 - pos a 1)]
    apply hab
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h0'.1)).symm
    · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h0'.2)).symm
  have ht0 : 0 < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hpt : pos v = (1 - (t : ℝ)) • pos a + (t : ℝ) • pos b := htv.symm
  have hor : rorient (pos a) (pos b) (pos v) = 0 := by
    rw [hpt, rorient_seg]
    unfold rorient
    ring
  have hd1 : 0 < rdot (pos a) (pos v) (pos b) := by
    rw [hpt, rdot_seg_left]
    positivity
  have hd2 : 0 < rdot (pos b) (pos v) (pos a) := by
    rw [hpt, rdot_seg_right]
    have : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
    positivity
  rw [rorient_pos] at hor
  rw [rdot_pos] at hd1 hd2
  have hori : iorient (pt a) (pt b) (pt v) = 0 := by exact_mod_cast hor
  have hdi1 : 0 < idot (pt a) (pt v) (pt b) := by exact_mod_cast hd1
  have hdi2 : 0 < idot (pt b) (pt v) (pt a) := by exact_mod_cast hd2
  simp [vertexNotOnOpenSeg, hori] at hv
  omega

theorem disjointOpenSeg_sound {a b c d : Fin 48}
    (hdisj : disjointOpenSeg (pt a) (pt b) (pt c) (pt d) = true)
    {t s : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (heq : (1 - t) • pos a + t • pos b = (1 - s) • pos c + s • pos d) : False := by
  have hx := congrArg (fun p : Plane => p 0) heq
  have hy := congrArg (fun p : Plane => p 1) heq
  simp only [seg_coord0, seg_coord1, pos_coord0, pos_coord1] at hx hy
  have hor_ab : rorient (pos a) (pos b) ((1 - s) • pos c + s • pos d) = 0 := by
    rw [← heq, rorient_seg]; unfold rorient; ring
  have hor_cd : rorient (pos c) (pos d) ((1 - t) • pos a + t • pos b) = 0 := by
    rw [heq, rorient_seg]; unfold rorient; ring
  rw [rorient_seg, rorient_pos, rorient_pos] at hor_ab hor_cd
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  simp only [disjointOpenSeg, Bool.or_eq_true, decide_eq_true_eq] at hdisj
  rcases hdisj with ((((h | h) | h) | h) | h) | h
  · have : ((max (pt a).1 (pt b).1 : Int) : ℝ) < ((min (pt c).1 (pt d).1 : Int) : ℝ) := by
      exact_mod_cast h
    have h1 : (1 - t) * (pxVal a.1 : ℝ) + t * (pxVal b.1 : ℝ) ≤ (max (pt a).1 (pt b).1 : Int) := by
      have ha : (pxVal a.1 : ℝ) ≤ (max (pt a).1 (pt b).1 : Int) := by exact_mod_cast le_max_left _ _
      have hb : (pxVal b.1 : ℝ) ≤ (max (pt a).1 (pt b).1 : Int) := by exact_mod_cast le_max_right _ _
      nlinarith
    have h2 : ((min (pt c).1 (pt d).1 : Int) : ℝ) ≤ (1 - s) * (pxVal c.1 : ℝ) + s * (pxVal d.1 : ℝ) := by
      have hc : ((min (pt c).1 (pt d).1 : Int) : ℝ) ≤ (pxVal c.1 : ℝ) := by exact_mod_cast min_le_left _ _
      have hd : ((min (pt c).1 (pt d).1 : Int) : ℝ) ≤ (pxVal d.1 : ℝ) := by exact_mod_cast min_le_right _ _
      nlinarith
    linarith
  · have : ((max (pt c).1 (pt d).1 : Int) : ℝ) < ((min (pt a).1 (pt b).1 : Int) : ℝ) := by
      exact_mod_cast h
    have h1 : (1 - s) * (pxVal c.1 : ℝ) + s * (pxVal d.1 : ℝ) ≤ (max (pt c).1 (pt d).1 : Int) := by
      have hc : (pxVal c.1 : ℝ) ≤ (max (pt c).1 (pt d).1 : Int) := by exact_mod_cast le_max_left _ _
      have hd : (pxVal d.1 : ℝ) ≤ (max (pt c).1 (pt d).1 : Int) := by exact_mod_cast le_max_right _ _
      nlinarith
    have h2 : ((min (pt a).1 (pt b).1 : Int) : ℝ) ≤ (1 - t) * (pxVal a.1 : ℝ) + t * (pxVal b.1 : ℝ) := by
      have ha : ((min (pt a).1 (pt b).1 : Int) : ℝ) ≤ (pxVal a.1 : ℝ) := by exact_mod_cast min_le_left _ _
      have hb : ((min (pt a).1 (pt b).1 : Int) : ℝ) ≤ (pxVal b.1 : ℝ) := by exact_mod_cast min_le_right _ _
      nlinarith
    linarith
  · have : ((max (pt a).2 (pt b).2 : Int) : ℝ) < ((min (pt c).2 (pt d).2 : Int) : ℝ) := by
      exact_mod_cast h
    have h1 : (1 - t) * (pyVal a.1 : ℝ) + t * (pyVal b.1 : ℝ) ≤ (max (pt a).2 (pt b).2 : Int) := by
      have ha : (pyVal a.1 : ℝ) ≤ (max (pt a).2 (pt b).2 : Int) := by exact_mod_cast le_max_left _ _
      have hb : (pyVal b.1 : ℝ) ≤ (max (pt a).2 (pt b).2 : Int) := by exact_mod_cast le_max_right _ _
      nlinarith
    have h2 : ((min (pt c).2 (pt d).2 : Int) : ℝ) ≤ (1 - s) * (pyVal c.1 : ℝ) + s * (pyVal d.1 : ℝ) := by
      have hc : ((min (pt c).2 (pt d).2 : Int) : ℝ) ≤ (pyVal c.1 : ℝ) := by exact_mod_cast min_le_left _ _
      have hd : ((min (pt c).2 (pt d).2 : Int) : ℝ) ≤ (pyVal d.1 : ℝ) := by exact_mod_cast min_le_right _ _
      nlinarith
    linarith
  · have : ((max (pt c).2 (pt d).2 : Int) : ℝ) < ((min (pt a).2 (pt b).2 : Int) : ℝ) := by
      exact_mod_cast h
    have h1 : (1 - s) * (pyVal c.1 : ℝ) + s * (pyVal d.1 : ℝ) ≤ (max (pt c).2 (pt d).2 : Int) := by
      have hc : (pyVal c.1 : ℝ) ≤ (max (pt c).2 (pt d).2 : Int) := by exact_mod_cast le_max_left _ _
      have hd : (pyVal d.1 : ℝ) ≤ (max (pt c).2 (pt d).2 : Int) := by exact_mod_cast le_max_right _ _
      nlinarith
    have h2 : ((min (pt a).2 (pt b).2 : Int) : ℝ) ≤ (1 - t) * (pyVal a.1 : ℝ) + t * (pyVal b.1 : ℝ) := by
      have ha : ((min (pt a).2 (pt b).2 : Int) : ℝ) ≤ (pyVal a.1 : ℝ) := by exact_mod_cast min_le_left _ _
      have hb : ((min (pt a).2 (pt b).2 : Int) : ℝ) ≤ (pyVal b.1 : ℝ) := by exact_mod_cast min_le_right _ _
      nlinarith
    linarith
  · simp only [sameSide, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · have : (0 : ℝ) < (iorient (pt a) (pt b) (pt c) : ℝ) := by exact_mod_cast h1
      have : (0 : ℝ) ≤ (iorient (pt a) (pt b) (pt d) : ℝ) := by exact_mod_cast h2
      nlinarith
    · have : (0 : ℝ) ≤ (iorient (pt a) (pt b) (pt c) : ℝ) := by exact_mod_cast h1
      have : (0 : ℝ) < (iorient (pt a) (pt b) (pt d) : ℝ) := by exact_mod_cast h2
      nlinarith
    · have : (iorient (pt a) (pt b) (pt c) : ℝ) < 0 := by exact_mod_cast h1
      have : (iorient (pt a) (pt b) (pt d) : ℝ) ≤ 0 := by exact_mod_cast h2
      nlinarith
    · have : (iorient (pt a) (pt b) (pt c) : ℝ) ≤ 0 := by exact_mod_cast h1
      have : (iorient (pt a) (pt b) (pt d) : ℝ) < 0 := by exact_mod_cast h2
      nlinarith
  · simp only [sameSide, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · have : (0 : ℝ) < (iorient (pt c) (pt d) (pt a) : ℝ) := by exact_mod_cast h1
      have : (0 : ℝ) ≤ (iorient (pt c) (pt d) (pt b) : ℝ) := by exact_mod_cast h2
      nlinarith
    · have : (0 : ℝ) ≤ (iorient (pt c) (pt d) (pt a) : ℝ) := by exact_mod_cast h1
      have : (0 : ℝ) < (iorient (pt c) (pt d) (pt b) : ℝ) := by exact_mod_cast h2
      nlinarith
    · have : (iorient (pt c) (pt d) (pt a) : ℝ) < 0 := by exact_mod_cast h1
      have : (iorient (pt c) (pt d) (pt b) : ℝ) ≤ 0 := by exact_mod_cast h2
      nlinarith
    · have : (iorient (pt c) (pt d) (pt a) : ℝ) ≤ 0 := by exact_mod_cast h1
      have : (iorient (pt c) (pt d) (pt b) : ℝ) < 0 := by exact_mod_cast h2
      nlinarith

theorem unique_seg_intersection {a b c d : Fin 48}
    (hdet : crossDet (pt a) (pt b) (pt c) (pt d) ≠ 0)
    {t1 s1 t2 s2 : ℝ}
    (h1 : (1 - t1) • pos a + t1 • pos b = (1 - s1) • pos c + s1 • pos d)
    (h2 : (1 - t2) • pos a + t2 • pos b = (1 - s2) • pos c + s2 • pos d) :
    (1 - t1) • pos a + t1 • pos b = (1 - t2) • pos a + t2 • pos b := by
  have hx1 := congrArg (fun p : Plane => p 0) h1
  have hy1 := congrArg (fun p : Plane => p 1) h1
  have hx2 := congrArg (fun p : Plane => p 0) h2
  have hy2 := congrArg (fun p : Plane => p 1) h2
  simp only [seg_coord0, seg_coord1, pos_coord0, pos_coord1] at hx1 hy1 hx2 hy2
  have hdetR : ((crossDet (pt a) (pt b) (pt c) (pt d) : Int) : ℝ) ≠ 0 := by
    exact_mod_cast hdet
  have hmul : (t1 - t2) * ((crossDet (pt a) (pt b) (pt c) (pt d) : Int) : ℝ) = 0 := by
    simp only [crossDet, pt]
    push_cast
    linear_combination (pyVal d.1 - pyVal c.1 : ℝ) * (hx1 - hx2) -
      (pxVal d.1 - pxVal c.1 : ℝ) * (hy1 - hy2)
  have ht : t1 = t2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdetR)
  rw [ht]

theorem at_most_one_crossing (e : G.edgeSet) :
    Set.Subsingleton {fp : G.edgeSet × Plane |
      fp.1 ≠ e ∧ fp.2 ∈ edgeInterior (arc e) ∩ edgeInterior (arc fp.1)} := by
  rintro ⟨e1, p1⟩ ⟨hne1, ⟨t1, ht1, rfl⟩, ⟨s1, hs1, h1p⟩⟩ ⟨e2, p2⟩ ⟨hne2, ⟨t2, ht2, rfl⟩, ⟨s2, hs2, h2p⟩⟩
  have hemem := orderedPair_in_edgeList e
  have h1mem := orderedPair_in_edgeList e1
  have h2mem := orderedPair_in_edgeList e2
  have hne1' : orderedPair e.1 ≠ orderedPair e1.1 := fun h => hne1 (orderedPair_inj h).symm
  have hne2' : orderedPair e.1 ≠ orderedPair e2.1 := fun h => hne2 (orderedPair_inj h).symm
  have hm1 : mate (orderedPair e.1) = orderedPair e1.1 := by
    rcases edgePairs_ok (orderedPair e.1) hemem (orderedPair e1.1) h1mem with h | h | h
    · exact absurd h hne1'
    · exact h
    · exact absurd (disjointOpenSeg_sound h ht1 hs1 h1p.symm) id
  have hm2 : mate (orderedPair e.1) = orderedPair e2.1 := by
    rcases edgePairs_ok (orderedPair e.1) hemem (orderedPair e2.1) h2mem with h | h | h
    · exact absurd h hne2'
    · exact h
    · exact absurd (disjointOpenSeg_sound h ht2 hs2 h2p.symm) id
  have he12 : e1 = e2 := orderedPair_inj (hm1.symm.trans hm2)
  subst he12
  rw [edgeList, List.mem_flatten] at hemem
  obtain ⟨c, hc, hec⟩ := hemem
  have hdet0 := (List.all_eq_true.mp crossDet_ok) c hc
  have hdetCheck := (List.all_eq_true.mp hdet0) (orderedPair e.1) hec
  have hmne : mate (orderedPair e.1) ≠ (0, 0) := by
    rw [hm1]
    intro h0
    have h0adj : G.Adj (orderedPair e1.1).1 (orderedPair e1.1).2 := by
      rcases e1 with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        dsimp [orderedPair_mk]
        split_ifs
        · exact hs
        · exact adjBool_symm u v hs
    rw [h0] at h0adj
    exact adjBool_irrefl 0 h0adj
  have hdet : crossDet (pt (orderedPair e.1).1) (pt (orderedPair e.1).2)
      (pt (mate (orderedPair e.1)).1) (pt (mate (orderedPair e.1)).2) ≠ 0 := by
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hdetCheck
    exact hdetCheck.resolve_left hmne
  rw [hm1] at hdet
  have hp12 := unique_seg_intersection hdet h1p.symm h2p.symm
  exact Prod.ext rfl hp12

theorem isOnePlanar_G : IsOnePlanar G := by
  refine ⟨pos, arc, pos_injective, arc_inj, arc_endpoints, arc_avoids_vertices, ?_⟩
  exact at_most_one_crossing

end OMA.P_mo_474314

open OMA.P_mo_474314 OMA.S_mo_474314 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474314.main) := by
  intro h
  exact not_colorable_5 (h (Fin 48) G isOnePlanar_G (Or.inr minDeg_eq_7))
