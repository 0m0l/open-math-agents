import OMAStatements.S_mo_333754

namespace OMA.P_mo_333754

open CategoryTheory Opposite
open OMA.S_mo_333754 (Simplex Vertex ConeIndex PathRel vertex label extend coneEdge
  coneEdgeFlag Marked)

open OMA.S_mo_333754 renaming Flag → VertexFlag, Path → CellPath, Edge → StraightenedEdge

/-- Record the two sets of vertices visited by a path. -/
def trace {X : SSet} {a b : Option (Vertex X)} : CellPath X a b → VertexFlag (Option (Vertex X))
  | .id a => .single a
  | .cell s _ _ F _ _ _ => F.map (label s)
  | .comp p q => (trace p).union (trace q)

theorem low_endpoints {X : SSet} {a b : Option (Vertex X)} (p : CellPath X a b) :
    a ∈ (trace p).low ∧ b ∈ (trace p).low := by
  induction p with
  | id a => simp [trace, OMA.S_mo_333754.Flag.single]
  | cell s i j F h ha hb =>
      exact ⟨⟨i, h.1, ha⟩, ⟨j, h.2.1, hb⟩⟩
  | comp _ _ hp hq => exact ⟨Or.inl hp.1, Or.inr hq.2⟩

theorem high_endpoints {X : SSet} {a b : Option (Vertex X)} (p : CellPath X a b) :
    a ∈ (trace p).high ∧ b ∈ (trace p).high := by
  induction p with
  | id a => simp [trace, OMA.S_mo_333754.Flag.single]
  | cell s i j F h ha hb =>
      exact ⟨⟨i, h.2.2.1 h.1, ha⟩, ⟨j, h.2.2.1 h.2.1, hb⟩⟩
  | comp _ _ hp hq => exact ⟨Or.inl hp.1, Or.inr hq.2⟩

theorem label_restrict {X : SSet} {m n : ℕ} (s : Simplex X n) (θ : (SimplexCategory.mk m) ⟶ (SimplexCategory.mk n))
    (i : ConeIndex m) : label (X.map θ.op s) i = label s (extend θ i) := by
  cases i with
  | none => rfl
  | some i =>
      change some (vertex (X.map θ.op s) i) = some (vertex s (θ.toOrderHom i))
      congr 1
      rw [vertex, vertex, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem trace_respects {X : SSet} {a b : Option (Vertex X)} {p q : CellPath X a b}
    (h : PathRel X p q) : trace p = trace q := by
  induction h with
  | refl => rfl
  | comp _ _ hp hq => simp only [trace, hp, hq]
  | id_comp p =>
      have hl := (low_endpoints p).1
      have hh := (high_endpoints p).1
      cases ht : trace p with
      | mk low high =>
          simp only [ht] at hl hh
          simp [trace, ht, OMA.S_mo_333754.Flag.single, OMA.S_mo_333754.Flag.union, Set.singleton_union, Set.insert_eq_of_mem, hl, hh]
  | comp_id p =>
      have hl := (low_endpoints p).2
      have hh := (high_endpoints p).2
      cases ht : trace p with
      | mk low high =>
          simp only [ht] at hl hh
          simp [trace, ht, OMA.S_mo_333754.Flag.single, OMA.S_mo_333754.Flag.union, Set.union_singleton, Set.insert_eq_of_mem, hl, hh]
  | assoc p q r =>
      cases hp : trace p
      cases hq : trace q
      cases hr : trace r
      simp [trace, hp, hq, hr, OMA.S_mo_333754.Flag.union, Set.union_assoc]
  | cell_id => simp [trace, OMA.S_mo_333754.Flag.map, OMA.S_mo_333754.Flag.single]
  | cell_comp s i j k F G hF hG h =>
      cases F
      cases G
      simp [trace, OMA.S_mo_333754.Flag.map, OMA.S_mo_333754.Flag.union, Set.image_union]
  | restrict s θ i j F h h' ha hb ha' hb' =>
      cases F
      simp [trace, OMA.S_mo_333754.Flag.map, Set.image_image, label_restrict]

def edgeTrace {X : SSet} {x : Vertex X} (e : StraightenedEdge X x) : VertexFlag (Option (Vertex X)) :=
  Quot.lift trace (fun _ _ h => trace_respects h) e

abbrev SquareBase : SSet := SSet.stdSimplex.obj (SimplexCategory.mk 2)

theorem square_quasicategory : SquareBase.Quasicategory := by
  let I := SSet.stdSimplex.isoNerve 2
  refine ⟨?_⟩
  intro n i σ h₀ hₙ
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h₀ hₙ (σ ≫ I.hom)
  refine ⟨τ ≫ I.inv, ?_⟩
  calc
    σ = (σ ≫ I.hom) ≫ I.inv := by simp
    _ = _ := by rw [hτ, Category.assoc]

def rank (a : Option (Vertex SquareBase)) : WithTop (Fin 3) :=
  Option.map (fun (v : Vertex SquareBase) => v 0) a

theorem rank_label_mono {n : ℕ} (s : Simplex SquareBase n) :
    Monotone (fun i => rank (label s i)) := by
  intro i j h
  cases j with
  | none => exact le_top
  | some j =>
      cases i with
      | none => exact (WithTop.not_top_le_coe j h).elim
      | some i =>
          exact WithTop.coe_le_coe.mpr
            (SSet.stdSimplex.monotone_apply s (WithTop.coe_le_coe.mp h))

theorem rank_le_target {a b : Option (Vertex SquareBase)} (p : CellPath SquareBase a b) :
    ∀ z ∈ (trace p).high, rank z ≤ rank b := by
  induction p with
  | id a =>
      intro z hz
      have hz' : z = a := hz
      subst z
      exact le_rfl
  | cell s i j F h ha hb =>
      rintro z ⟨t, ht, rfl⟩
      rw [← hb]
      exact rank_label_mono s (h.2.2.2 ht).2
  | comp p q hp hq =>
      intro z hz
      change z ∈ (trace p).high ∪ (trace q).high at hz
      rcases hz with hz | hz
      · exact (hp z hz).trans (hq _ (high_endpoints q).1)
      · exact hq z hz

def identityTriangle : Simplex SquareBase 2 :=
  SSet.stdSimplex.objMk OrderHom.id

def zeroVertex : Vertex SquareBase := vertex identityTriangle 0

def diagonalFlag : VertexFlag (ConeIndex 2) :=
  ⟨{↑(0 : Fin 3), ⊤}, {↑(0 : Fin 3), ↑(1 : Fin 3), ↑(2 : Fin 3), ⊤}⟩

theorem diagonalFlag_between : diagonalFlag.Between (↑(0 : Fin 3)) ⊤ := by
  simp [diagonalFlag, OMA.S_mo_333754.Flag.Between, Set.insert_subset_iff, Set.singleton_subset_iff]

def diagonalPath : CellPath SquareBase (some zeroVertex) none :=
  .cell identityTriangle (↑(0 : Fin 3)) ⊤ diagonalFlag diagonalFlag_between rfl rfl

theorem diagonal_low :
    (trace diagonalPath).low = {some zeroVertex, none} := by
  simp [diagonalPath, trace, OMA.S_mo_333754.Flag.map, diagonalFlag, Set.image_insert_eq, label, zeroVertex] <;> rfl

theorem diagonal_has_one : some (vertex identityTriangle 1) ∈ (trace diagonalPath).high :=
  ⟨↑(1 : Fin 3), by simp [diagonalFlag], rfl⟩

theorem diagonal_has_two : some (vertex identityTriangle 2) ∈ (trace diagonalPath).high :=
  ⟨↑(2 : Fin 3), by simp [diagonalFlag], rfl⟩

theorem cone_high {X : SSet} (f : Simplex X 1) :
    (trace (coneEdge f)).high = {some (vertex f 0), some (vertex f 1), none} := by
  simp [coneEdge, trace, OMA.S_mo_333754.Flag.map, coneEdgeFlag, Set.image_insert_eq, label] <;> rfl

/-- The lower trace forces the precomposition to end at vertex zero.
The cone edge can then contribute at most one of vertices one and two. -/
theorem diagonal_unmarked :
    ¬ Marked (X := SquareBase) (x := zeroVertex) (Quot.mk _ diagonalPath) := by
  rintro ⟨f, g, h⟩
  have ht : trace diagonalPath = trace (.comp g (coneEdge f)) := congrArg edgeTrace h
  have hd : vertex f 0 = zeroVertex := by
    have hm : some (vertex f 0) ∈ (trace (.comp g (coneEdge f))).low :=
      Or.inl (low_endpoints g).2
    rw [← ht, diagonal_low] at hm
    simpa using hm
  have no_prefix {z : Option (Vertex SquareBase)}
      (hz : ¬ rank z ≤ rank (some zeroVertex)) : z ∉ (trace g).high := by
    intro hm
    apply hz
    rw [← hd]
    exact rank_le_target g z hm
  have only_end (i : Fin 3) (hi : i ≠ 0)
      (hm : some (vertex identityTriangle i) ∈ (trace diagonalPath).high) :
      vertex identityTriangle i = vertex f 1 := by
    rw [ht] at hm
    change some (vertex identityTriangle i) ∈ (trace g).high ∪ (trace (coneEdge f)).high at hm
    have hi' : ¬ rank (some (vertex identityTriangle i)) ≤ rank (some zeroVertex) := by
      change ¬ (↑i : WithTop (Fin 3)) ≤ ↑(0 : Fin 3)
      rw [WithTop.coe_le_coe]
      exact fun hle => hi (Fin.le_zero_iff.mp hle)
    have he : some (vertex identityTriangle i) ∈ (trace (coneEdge f)).high :=
      hm.resolve_left (no_prefix hi')
    rw [cone_high, hd] at he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq,
      Option.some_ne_none, or_false] at he
    rcases he with hzero | hend
    · exact (hi' (by rw [hzero])).elim
    · exact hend
  have he := (only_end 1 (by decide) diagonal_has_one).trans
    (only_end 2 (by decide) diagonal_has_two).symm
  have hv := congrArg (fun (v : Vertex SquareBase) => v 0) he
  change (1 : Fin 3) = 2 at hv
  exact (by decide : (1 : Fin 3) ≠ 2) hv

end OMA.P_mo_333754

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333754.main) := by
  intro h
  exact OMA.P_mo_333754.diagonal_unmarked
    (h _ OMA.P_mo_333754.square_quasicategory _ _)
