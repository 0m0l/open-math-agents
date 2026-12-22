import FormalConjectures.ErdosProblems.«60»

/-!
# Two extremal comparisons for graphs with a unique square

Every four-cycle has two unordered opposite pairs. Counting labelled copies by
their opposite vertices and two common neighbors, then dividing by the eight
symmetries of a square, gives an exact formula for the number of copies.
If there is a unique square, precisely four ordered pairs have codegree two
and all other off-diagonal codegrees are at most one. The remaining extremal
questions separate squares with a chord from those without one.
-/
namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R4
open SimpleGraph Finset Function Filter

variable {V W : Type*}

theorem labelled_eq_natCard {U T : Type*} [Fintype U] [Fintype T]
    (A : SimpleGraph U) (G : SimpleGraph T) : G.labelledCopyCount A = Nat.card (A.Copy G) := by
  classical
  unfold labelledCopyCount
  exact (@Nat.card_eq_fintype_card _ _).symm

/-- Label a square by ordering an opposite pair and its two common neighbors. -/
theorem labelled_count [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.labelledCopyCount (cycleGraph 4) =
    ∑ u : V, ∑ v : {v : V // v ≠ u},
      Fintype.card (G.commonNeighbors u v.1) * (Fintype.card (G.commonNeighbors u v.1)-1) := by
  classical
  let DiagonalData (G : SimpleGraph V) :=
    (u : V) × (v : {v : V // v ≠ u}) ×
      (x : G.commonNeighbors u v.1) × {y : G.commonNeighbors u v.1 // y ≠ x}
  let cycleFromData (G : SimpleGraph V) : DiagonalData G → (cycleGraph 4).Copy G := by
    rintro ⟨u, ⟨v, hv⟩, x, ⟨y, hy⟩⟩
    let q : Fin 4 → V := ![u, x.1, v, y.1]
    have hux : G.Adj u x.1 := x.2.1
    have hvx : G.Adj v x.1 := x.2.2
    have huy : G.Adj u y.1 := y.2.1
    have hvy : G.Adj v y.1 := y.2.2
    have hxy : x.1 ≠ y.1 := fun h => hy (Subtype.ext h.symm)
    refine ⟨⟨q, ?_⟩, ?_⟩
    · intro i k h
      fin_cases i <;> fin_cases k <;>
        first | exact hux | exact hux.symm | exact hvx | exact hvx.symm |
          exact huy | exact huy.symm | exact hvy | exact hvy.symm | exact absurd h (by decide)
    · have ha := hux.ne
      have hb := hvx.ne
      have hc := huy.ne
      have hd := hvy.ne
      intro i k he
      fin_cases i <;> fin_cases k <;> simp_all [q]
      exact hv he.symm
  let cycleToData (G : SimpleGraph V) (c : (cycleGraph 4).Copy G) : DiagonalData G := by
    have h01 := c.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
    have h21 := c.toHom.map_adj (show (cycleGraph 4).Adj 2 1 by decide)
    have h03 := c.toHom.map_adj (show (cycleGraph 4).Adj 0 3 by decide)
    have h23 := c.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
    refine ⟨c 0, ⟨c 2, fun h => (by decide : (2:Fin 4) ≠ 0) (c.injective h)⟩,
      ⟨c 1, h01, h21⟩, ⟨c 3, h03, h23⟩, ?_⟩
    exact fun h => (by decide : (3:Fin 4) ≠ 1) (c.injective (congrArg Subtype.val h))
  let labellingEquiv (G : SimpleGraph V) : (cycleGraph 4).Copy G ≃ DiagonalData G := {
    toFun := cycleToData G
    invFun := cycleFromData G
    left_inv c := by ext i; fin_cases i <;> rfl
    right_inv := by rintro ⟨u, ⟨v, hv⟩, ⟨x, hx⟩, ⟨⟨y, hy⟩, hxy⟩⟩; rfl
  }
  rw [labelled_eq_natCard, Nat.card_congr (labellingEquiv G), Nat.card_eq_fintype_card]
  simp [DiagonalData, Fintype.card_subtype_compl]

/-- All labellings of the same subgraph differ by a symmetry of the pattern. -/
theorem count_automorphisms [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (A : SimpleGraph W) (G : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel G.Adj] :
    G.labelledCopyCount A = G.copyCount A * Nat.card (A ≃g A) := by
  classical
  let includeIso (S : G.Subgraph) (e : A ≃g S.coe) : A.Copy G :=
    ⟨S.hom.comp e.toHom, Subgraph.hom_injective.comp e.injective⟩
  have includeIso_subgraph (S : G.Subgraph) (e : A ≃g S.coe) :
      (includeIso S e).toSubgraph = S := by
    simp [includeIso, Copy.toSubgraph, Subgraph.map_comp]
  let imageFiber (S : G.Subgraph) :
      {c : A.Copy G // c.toSubgraph = S} ≃ (A ≃g S.coe) := {
    toFun c := c.2 ▸ c.1.isoToSubgraph
    invFun e := ⟨includeIso S e, includeIso_subgraph S e⟩
    left_inv := by
      rintro ⟨c, rfl⟩
      apply Subtype.ext
      ext w
      rfl
    right_inv e := by
      ext w
      have ev (c : A.Copy G) (S' : G.Subgraph) (h : c.toSubgraph = S') (w' : W) :
          (((h ▸ c.isoToSubgraph) w' : S'.verts) : V) = c w' := by subst S'; rfl
      exact ev (includeIso S e) S (includeIso_subgraph S e) w
  }
  let relabel {S : G.Subgraph} (k : A ≃g S.coe) : (A ≃g A) ≃ (A ≃g S.coe) := {
    toFun a := k.comp a
    invFun b := k.symm.comp b
    left_inv a := by ext w; simp
    right_inv b := by ext w; simp
  }
  let O := {S : G.Subgraph // Nonempty (A ≃g S.coe)}
  let f (c : A.Copy G) : O := ⟨c.toSubgraph, ⟨c.isoToSubgraph⟩⟩
  have ct (s : O) : Fintype.card {c : A.Copy G // f c = s} = Nat.card (A ≃g A) := by
    let e₁ : {c : A.Copy G // f c = s} ≃ {c : A.Copy G // c.toSubgraph = s.1} :=
      Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (e₁.trans ((imageFiber s.1).trans (relabel s.2.some).symm))
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [Fintype.card_sigma] at h
  simp only [ct, sum_const, card_univ, nsmul_eq_mul] at h
  rw [labelled_eq_natCard]
  have eqc : Nat.card (A.Copy G) = Fintype.card (A.Copy G) := Nat.card_eq_fintype_card
  rw [eqc, h]
  congr 1
  change Fintype.card {S : G.Subgraph // Nonempty (A ≃g S.coe)} = _
  rw [copyCount, Fintype.card_subtype]
  apply congrArg Finset.card
  ext s
  simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem eight : Nat.card ((cycleGraph 4) ≃g (cycleGraph 4)) = 8 := by
  let autoPerm (A : SimpleGraph (Fin 4)) :
      (A ≃g A) ≃ {p : Equiv.Perm (Fin 4) // ∀ i j, A.Adj (p i) (p j) ↔ A.Adj i j} := {
    toFun a := ⟨a.toEquiv, fun _ _ => a.map_rel_iff⟩
    invFun p := { p.1 with map_rel_iff' := p.2 _ _ }
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Nat.card_congr (autoPerm (cycleGraph 4)), Nat.card_eq_fintype_card]
  decide

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem twice_choose (t : ℕ) : 2*t.choose 2 = t*(t-1) := by
  cases t with
  | zero => decide
  | succ m => simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m 1).symm

/-- Each unlabelled square contributes four ordered choices of an opposite pair. -/
theorem count_codegrees :
    4*G.copyCount (cycleGraph 4) =
    ∑ u : V, ∑ v : {v : V // v ≠ u}, (Fintype.card (G.commonNeighbors u v.1)).choose 2 := by
  have a := count_automorphisms (cycleGraph 4) G
  rw [eight, labelled_count] at a
  have b : 2*(∑ u : V, ∑ v : {v : V // v ≠ u}, (Fintype.card (G.commonNeighbors u v.1)).choose 2) =
      ∑ u : V, ∑ v : {v : V // v ≠ u},
        Fintype.card (G.commonNeighbors u v.1)*(Fintype.card (G.commonNeighbors u v.1)-1) := by
    simp only [mul_sum,twice_choose]
  omega

theorem single_structure (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.copyCount (cycleGraph 4)=1) :
    (∀ u v : V, u ≠ v → Fintype.card (G.commonNeighbors u v) ≤ 2) ∧
    (∑ u : V, ∑ v : {v : V // v ≠ u},
      if Fintype.card (G.commonNeighbors u v.1)=2 then 1 else 0) = 4 := by
  classical
  let t (u v : V) := Fintype.card (G.commonNeighbors u v)
  let row (u : V) := ∑ v : {v : V // v≠u}, (t u v.1).choose 2
  have total : (∑ u : V, row u)=4 := by
    have h := count_codegrees G
    rw [hc] at h
    exact h.symm
  have entry (u v : V) (h : v≠u) : (t u v).choose 2 ≤ row u := by
    exact single_le_sum (f := fun w : {w : V // w≠u} => (t u w.1).choose 2)
      (fun _ _ => Nat.zero_le _) (mem_univ ⟨v,h⟩)
  have bound (u v : V) (h : u≠v) : t u v ≤ 2 := by
    have hr : row u + row v ≤ ∑ w : V, row w := by
      calc
        _ = ∑ w ∈ ({u,v}:Finset V), row w := by simp [h]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have hu := entry u v h.symm
    have hv := entry v u h
    have ts : t v u = t u v := Fintype.card_congr (Equiv.setCongr (G.commonNeighbors_symm v u))
    rw [ts] at hv
    by_contra! hn
    have cc : 3 ≤ (t u v).choose 2 := Nat.choose_le_choose 2 (show 3≤t u v by omega)
    omega
  refine ⟨bound, ?_⟩
  change (∑ u : V, ∑ v : {v : V // v≠u}, if t u v.1=2 then 1 else 0)=4
  rw [← total]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have hl := bound u v.1 v.2.symm
  interval_cases t u v.1 <;> decide

/-- An extremal comparison for a chordless exceptional square. All codegrees
are at most two. Four ordered pairs attain two, and none is an edge. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let c (u v : Fin n) := Fintype.card (G.commonNeighbors u v)
    (∀ u v, u ≠ v → c u v ≤ 2) →
    (∑ u : Fin n, ∑ v : {v : Fin n // v ≠ u}, if c u v.1 = 2 then 1 else 0) = 4 →
    (∀ u v, u ≠ v → c u v = 2 → ¬ G.Adj u v) →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧ G.edgeSet.ncard ≤ F.edgeSet.ncard

/-- The extremal comparison when an exceptional opposite pair is an edge. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let c (u v : Fin n) := Fintype.card (G.commonNeighbors u v)
    (∀ u v, u ≠ v → c u v ≤ 2) →
    (∑ u : Fin n, ∑ v : {v : Fin n // v ≠ u}, if c u v.1 = 2 then 1 else 0) = 4 →
    (∃ u v, u ≠ v ∧ c u v = 2 ∧ G.Adj u v) →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧ G.edgeSet.ncard ≤ F.edgeSet.ncard

theorem main : H1 → H2 → type_of% @Erdos60.erdos_60.variants.two_copies := by
  intro plain chord
  filter_upwards [plain, chord] with n plain chord
  intro G inst excess
  classical
  have excess' : extremalNumber (Fintype.card (Fin n)) (cycleGraph 4) < G.edgeFinset.card := by simpa using excess
  have flip : {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard =
      G.copyCount (cycleGraph 4) := by
    rw [Set.ncard_eq_toFinset_card', copyCount]
    apply congrArg Finset.card
    ext S
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter_univ]
    exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩
  rw [flip]
  by_contra! hfew
  have hpos : G.copyCount (cycleGraph 4) ≠ 0 := by
    intro h
    exact (Nat.not_lt_of_ge (card_edgeFinset_le_extremalNumber (copyCount_eq_zero.mp h))) excess'
  obtain ⟨bound, four⟩ := single_structure G (by omega)
  obtain ⟨F, free, size⟩ : ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧ G.edgeSet.ncard ≤ F.edgeSet.ncard := by
    by_cases h : ∃ u v : Fin n, u≠v ∧ Fintype.card (G.commonNeighbors u v)=2 ∧ G.Adj u v
    · exact chord G bound four h
    · exact plain G bound four (fun u v ne two adj => h ⟨u,v,ne,two,adj⟩)
  have hG : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  have hF : F.edgeSet.ncard = F.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [hG,hF] at size
  exact (Nat.not_lt_of_ge (size.trans (card_edgeFinset_le_extremalNumber free))) excess'

end OMA.R_Erdos60_erdos_60_variants_two_copies_R4
