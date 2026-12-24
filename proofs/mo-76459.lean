import OMAStatements.S_mo_76459

/-!
# Disproof of MathOverflow 76459

We construct an infinite connected `3`-regular vertex-transitive simple graph `railGraph` on
`ℤ × Fin 4` (with `4`-cycles on each slab `{x} × Fin 4` and directed-pair undirected rails
`(x, 0) ~ (x + 1, 1)` and `(x, 2) ~ (x + 1, 3)` between adjacent slabs), rooted at `(0, 0)`.

On every finite box `S(L, R) = [-L, R] × Fin 4` (which induces a connected subgraph and contains
`(0, 0)`), we prove Dhar's burning equivalence for recurrent sandpile configurations, characterize
single-vertex (`n = 1`) avalanches triggered at `(0, 0)`, and use an exact `7`-state monotone
slab-burning automaton to derive the closed forms (for all `L ≥ 2`, `R ≥ 2`):

* `recurrentCount railGraph 3 (S(L, R)) = 9 * (3 * L + 3 * R + 5) * 16 ^ (L + R)`,
* `avalancheCount railGraph 3 (S(L, R)) (0, 0) 1 = 108 * (25 * L + 116) * 16 ^ (L + R - 3)`,
* `p(1; L, R) = (75 * L + 348) / (1024 * (3 * L + 3 * R + 5))`.

In particular, `p(1; L, R)` is strictly asymmetric in `(L, R)`: choosing a strictly increasing
rooted connected exhaustion `altGamma k = S(L_k, R_k)` that alternates between `L_k = 4 R_k`
(where `p(1, k) > 1 / 64`) and `R_k = 4 L_k` (where `p(1, k) < 1 / 128`) shows that
`lim_{k → ∞} p(1, k)` does not exist. (Likewise, `S(k, k^2)` yields limit `0` while `S(k^2, k)`
yields limit `25 / 1024`, so the limit also depends essentially on the exhaustion.)
-/

namespace Mo76459Disproof

open Filter OMA.S_mo_76459
open scoped BigOperators Classical Topology

/-! ## Section 1. The infinite connected `3`-regular vertex-transitive graph -/

private abbrev Vtx : Type := ℤ × Fin 4

private def railAdj (u v : Vtx) : Prop :=
  (u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)) ∨
    (v.1 = u.1 + 1 ∧ ((u.2 = 0 ∧ v.2 = 1) ∨ (u.2 = 2 ∧ v.2 = 3))) ∨
    (u.1 = v.1 + 1 ∧ ((v.2 = 0 ∧ u.2 = 1) ∨ (v.2 = 2 ∧ u.2 = 3)))

private lemma railAdj_symm : ∀ {u v : Vtx}, railAdj u v → railAdj v u := by
  rintro u v (⟨h1, h2 | h2⟩ | h | h)
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private def railGraph : SimpleGraph Vtx where
  Adj := railAdj
  symm := ⟨fun _ _ h => railAdj_symm h⟩
  loopless := ⟨by
    rintro ⟨x, a⟩ (⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · fin_cases a <;> simp at h
    · fin_cases a <;> simp at h
    · omega
    · omega⟩

private def thirdNbr (u : Vtx) : Vtx :=
  match u.2 with
  | 0 => (u.1 + 1, 1)
  | 1 => (u.1 - 1, 0)
  | 2 => (u.1 + 1, 3)
  | 3 => (u.1 - 1, 2)

private def railNbrs (u : Vtx) : Finset Vtx :=
  match u.2 with
  | 0 => {(u.1, 1), (u.1, 3), (u.1 + 1, 1)}
  | 1 => {(u.1, 2), (u.1, 0), (u.1 - 1, 0)}
  | 2 => {(u.1, 3), (u.1, 1), (u.1 + 1, 3)}
  | 3 => {(u.1, 0), (u.1, 2), (u.1 - 1, 2)}

private lemma mem_railNbrs (u v : Vtx) : v ∈ railNbrs u ↔ railGraph.Adj u v := by
  rcases u with ⟨x, a⟩
  rcases v with ⟨y, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [railNbrs, railGraph, railAdj, Fin.isValue] <;> omega

private lemma card_railNbrs (u : Vtx) : (railNbrs u).card = 3 := by
  rcases u with ⟨x, a⟩
  fin_cases a
  · have h1 : ((x, (1 : Fin 4)) : Vtx) ∉ ({(x, (3 : Fin 4)), (x + 1, (1 : Fin 4))} : Finset Vtx) :=
      by simp
    have h2 : ((x, (3 : Fin 4)) : Vtx) ≠ (x + 1, (1 : Fin 4)) := by simp
    change (insert (x, (1 : Fin 4)) {(x, (3 : Fin 4)), (x + 1, (1 : Fin 4))} : Finset Vtx).card = 3
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
  · have h1 : ((x, (2 : Fin 4)) : Vtx) ∉ ({(x, (0 : Fin 4)), (x - 1, (0 : Fin 4))} : Finset Vtx) :=
      by simp
    have h2 : ((x, (0 : Fin 4)) : Vtx) ≠ (x - 1, (0 : Fin 4)) := by simp; omega
    change (insert (x, (2 : Fin 4)) {(x, (0 : Fin 4)), (x - 1, (0 : Fin 4))} : Finset Vtx).card = 3
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
  · have h1 : ((x, (3 : Fin 4)) : Vtx) ∉ ({(x, (1 : Fin 4)), (x + 1, (3 : Fin 4))} : Finset Vtx) :=
      by simp
    have h2 : ((x, (1 : Fin 4)) : Vtx) ≠ (x + 1, (3 : Fin 4)) := by simp
    change (insert (x, (3 : Fin 4)) {(x, (1 : Fin 4)), (x + 1, (3 : Fin 4))} : Finset Vtx).card = 3
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
  · have h1 : ((x, (0 : Fin 4)) : Vtx) ∉ ({(x, (2 : Fin 4)), (x - 1, (2 : Fin 4))} : Finset Vtx) :=
      by simp
    have h2 : ((x, (2 : Fin 4)) : Vtx) ≠ (x - 1, (2 : Fin 4)) := by simp; omega
    change (insert (x, (0 : Fin 4)) {(x, (2 : Fin 4)), (x - 1, (2 : Fin 4))} : Finset Vtx).card = 3
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]

private noncomputable def railLocallyFinite : railGraph.LocallyFinite := fun u =>
  Fintype.ofFinset (railNbrs u) (mem_railNbrs u)

private lemma railGraph_regular :
    @SimpleGraph.IsRegularOfDegree Vtx railGraph railLocallyFinite 3 := by
  intro u
  letI : railGraph.LocallyFinite := railLocallyFinite
  have hfin : railGraph.neighborFinset u = railNbrs u := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, mem_railNbrs]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hfin, card_railNbrs]

private def shiftAut (m : ℤ) : railGraph ≃g railGraph where
  toFun u := (u.1 + m, u.2)
  invFun u := (u.1 - m, u.2)
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp
  map_rel_iff' := by
    intro ⟨x, a⟩ ⟨y, b⟩
    simp only [Equiv.coe_fn_mk, railGraph, railAdj]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)

private def rotAut : railGraph ≃g railGraph where
  toFun u := (u.1, u.2 + 2)
  invFun u := (u.1, u.2 + 2)
  left_inv := by rintro ⟨x, a⟩; fin_cases a <;> rfl
  right_inv := by rintro ⟨x, a⟩; fin_cases a <;> rfl
  map_rel_iff' := by
    intro ⟨x, a⟩ ⟨y, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [railGraph, railAdj, Fin.isValue]

private def finFlip : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

private def flipAut : railGraph ≃g railGraph where
  toFun u := (-u.1, finFlip u.2)
  invFun u := (-u.1, finFlip u.2)
  left_inv := by rintro ⟨x, a⟩; fin_cases a <;> simp [finFlip]
  right_inv := by rintro ⟨x, a⟩; fin_cases a <;> simp [finFlip]
  map_rel_iff' := by
    intro ⟨x, a⟩ ⟨y, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [railGraph, railAdj, finFlip, Fin.isValue] <;> omega

private lemma exists_aut_from_origin (v : Vtx) :
    ∃ φ : railGraph ≃g railGraph, φ (0, 0) = v := by
  rcases v with ⟨x, a⟩
  fin_cases a
  · exact ⟨shiftAut x, by simp [shiftAut]⟩
  · exact ⟨flipAut.trans (shiftAut x), by simp [flipAut, shiftAut, finFlip]⟩
  · exact ⟨rotAut.trans (shiftAut x), by simp [rotAut, shiftAut]⟩
  · exact ⟨(flipAut.trans rotAut).trans (shiftAut x),
      by simp [flipAut, rotAut, shiftAut, finFlip]⟩

private lemma railGraph_vertexTransitive : IsVertexTransitive railGraph := by
  intro u v
  rcases exists_aut_from_origin u with ⟨φu, hφu⟩
  rcases exists_aut_from_origin v with ⟨φv, hφv⟩
  refine ⟨φu.symm.trans φv, ?_⟩
  simp [← hφu, hφv]

private def rootVtx : Vtx := (0, 0)

private noncomputable def boxSet (L R : ℕ) : Finset Vtx :=
  Finset.Icc (-(L : ℤ)) (R : ℤ) ×ˢ Finset.univ

private lemma mem_boxSet {L R : ℕ} {v : Vtx} :
    v ∈ boxSet L R ↔ -(L : ℤ) ≤ v.1 ∧ v.1 ≤ (R : ℤ) := by
  simp [boxSet]

private lemma root_mem_boxSet (L R : ℕ) : rootVtx ∈ boxSet L R := by
  rw [mem_boxSet]
  simp [rootVtx]

private lemma boxSet_induce_connected (L R : ℕ) :
    (railGraph.induce (boxSet L R : Set Vtx)).Connected := by
  let G' := railGraph.induce (boxSet L R : Set Vtx)
  have hSlab : ∀ (x : ℤ) (hx : -(L : ℤ) ≤ x ∧ x ≤ (R : ℤ)) (a : Fin 4),
      G'.Reachable ⟨(x, 0), mem_boxSet.mpr hx⟩ ⟨(x, a), mem_boxSet.mpr hx⟩ := by
    intro x hx a
    have h01 : G'.Adj ⟨(x, 0), mem_boxSet.mpr hx⟩ ⟨(x, 1), mem_boxSet.mpr hx⟩ :=
      Or.inl ⟨rfl, Or.inl rfl⟩
    have h12 : G'.Adj ⟨(x, 1), mem_boxSet.mpr hx⟩ ⟨(x, 2), mem_boxSet.mpr hx⟩ :=
      Or.inl ⟨rfl, Or.inl rfl⟩
    have h03 : G'.Adj ⟨(x, 0), mem_boxSet.mpr hx⟩ ⟨(x, 3), mem_boxSet.mpr hx⟩ :=
      Or.inl ⟨rfl, Or.inr (Fin.ext (by simp))⟩
    fin_cases a
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h03.reachable
  have hBase : -(L : ℤ) ≤ -(L : ℤ) ∧ -(L : ℤ) ≤ (R : ℤ) := ⟨le_rfl, by omega⟩
  have hChain : ∀ k : ℕ, (hk : -(L : ℤ) + (k : ℤ) ≤ (R : ℤ)) →
      G'.Reachable ⟨(-(L : ℤ), 0), mem_boxSet.mpr hBase⟩
        ⟨(-(L : ℤ) + (k : ℤ), 0), mem_boxSet.mpr ⟨by omega, hk⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : (⟨(-(L : ℤ) + ((0 : ℕ) : ℤ), 0), mem_boxSet.mpr ⟨by omega, hk⟩⟩ :
          {v : Vtx // v ∈ boxSet L R}) = ⟨(-(L : ℤ), 0), mem_boxSet.mpr hBase⟩ := by
        apply Subtype.ext; simp
      rw [heq]
    | succ k ih =>
      intro hk
      have hk0 : -(L : ℤ) ≤ -(L : ℤ) + (k : ℤ) ∧ -(L : ℤ) + (k : ℤ) ≤ (R : ℤ) :=
        ⟨by omega, by omega⟩
      have hk1 : -(L : ℤ) ≤ -(L : ℤ) + ((k + 1 : ℕ) : ℤ) ∧
          -(L : ℤ) + ((k + 1 : ℕ) : ℤ) ≤ (R : ℤ) := ⟨by omega, hk⟩
      have hStep : G'.Adj ⟨(-(L : ℤ) + (k : ℤ), 0), mem_boxSet.mpr hk0⟩
          ⟨(-(L : ℤ) + ((k + 1 : ℕ) : ℤ), 1), mem_boxSet.mpr hk1⟩ :=
        Or.inr (Or.inl ⟨by dsimp; push_cast; ring, Or.inl ⟨rfl, rfl⟩⟩)
      exact (ih (by omega)).trans (hStep.reachable.trans (hSlab _ hk1 1).symm)
  have hFromBase : ∀ w : {v : Vtx // v ∈ boxSet L R},
      G'.Reachable ⟨(-(L : ℤ), 0), mem_boxSet.mpr hBase⟩ w := by
    rintro ⟨⟨x, a⟩, hw⟩
    have hx : -(L : ℤ) ≤ x ∧ x ≤ (R : ℤ) := mem_boxSet.mp hw
    let k : ℕ := (x + (L : ℤ)).toNat
    have hxk : -(L : ℤ) + (k : ℤ) = x := by omega
    have hr := hChain k (by omega)
    have hEq : (⟨(-(L : ℤ) + (k : ℤ), 0), mem_boxSet.mpr ⟨by omega, by omega⟩⟩ :
        {v : Vtx // v ∈ boxSet L R}) = ⟨(x, 0), mem_boxSet.mpr hx⟩ := by
      apply Subtype.ext
      exact Prod.ext hxk rfl
    rw [hEq] at hr
    exact hr.trans (hSlab x hx a)
  haveI : Nonempty {v : Vtx // v ∈ boxSet L R} := ⟨⟨rootVtx, root_mem_boxSet L R⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro u v
  exact (hFromBase u).symm.trans (hFromBase v)

private lemma railGraph_connected : railGraph.Connected := by
  haveI : Nonempty Vtx := ⟨rootVtx⟩
  refine SimpleGraph.Connected.mk ?_
  intro u v
  let M : ℕ := max u.1.natAbs v.1.natAbs
  have hu : u ∈ boxSet M M := by
    rw [mem_boxSet]
    have : (u.1.natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast le_max_left u.1.natAbs v.1.natAbs
    constructor <;> cases abs_cases u.1 <;> omega
  have hv : v ∈ boxSet M M := by
    rw [mem_boxSet]
    have : (v.1.natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast le_max_right u.1.natAbs v.1.natAbs
    constructor <;> cases abs_cases v.1 <;> omega
  obtain ⟨p⟩ := (boxSet_induce_connected M M).preconnected ⟨u, hu⟩ ⟨v, hv⟩
  exact ⟨p.map (SimpleGraph.Embedding.induce (boxSet M M : Set Vtx)).toHom⟩

/-! ## Section 2. Dhar's burning criterion on `boxSet L R` -/

private def intNbrs (U : Finset Vtx) (v : Vtx) : Finset Vtx :=
  (railNbrs v).filter (· ∈ U)

private lemma mem_intNbrs {U : Finset Vtx} {v w : Vtx} :
    w ∈ intNbrs U v ↔ railGraph.Adj v w ∧ w ∈ U := by
  rw [intNbrs, Finset.mem_filter, mem_railNbrs]

private lemma notMem_intNbrs_self (U : Finset Vtx) (v : Vtx) : v ∉ intNbrs U v := by
  rw [mem_intNbrs]
  exact fun h => railGraph.loopless.irrefl v h.1

private lemma card_intNbrs_le_three (U : Finset Vtx) (v : Vtx) : (intNbrs U v).card ≤ 3 :=
  (Finset.card_filter_le _ _).trans_eq (card_railNbrs v)

private def IsAllowed (S : Finset Vtx) (c : Vtx → ℕ) : Prop :=
  ∀ U : Finset Vtx, U ⊆ S → U.Nonempty → ∃ u ∈ U, (intNbrs U u).card ≤ c u

private lemma isAllowed_mono {S : Finset Vtx} {c c' : Vtx → ℕ}
    (hc : IsAllowed S c) (hle : ∀ v ∈ S, c v ≤ c' v) : IsAllowed S c' := by
  intro U hUS hUne
  rcases hc U hUS hUne with ⟨u, huU, hdeg⟩
  exact ⟨u, huU, hdeg.trans (hle u (hUS huU))⟩

private lemma isAllowed_topple {S : Finset Vtx} {c : Vtx → ℕ} {v : Vtx}
    (hc : IsAllowed S c) (hv : v ∈ S) :
    IsAllowed S (topple railGraph 3 S v c) := by
  intro U hUS hUne
  by_cases hvU : v ∈ U
  · by_cases hne : (U.erase v).Nonempty
    · rcases hc (U.erase v) ((Finset.erase_subset v U).trans hUS) hne with ⟨u, huE, hdeg⟩
      have huv : u ≠ v := (Finset.mem_erase.mp huE).1
      have huU : u ∈ U := (Finset.mem_erase.mp huE).2
      have huS : u ∈ S := hUS huU
      refine ⟨u, huU, ?_⟩
      by_cases hadj : railGraph.Adj v u
      · have hsub : intNbrs U u ⊆ insert v (intNbrs (U.erase v) u) := by
          intro w hw
          rw [mem_intNbrs] at hw
          by_cases hwv : w = v
          · exact Finset.mem_insert.mpr (Or.inl hwv)
          · exact Finset.mem_insert.mpr
              (Or.inr (mem_intNbrs.mpr ⟨hw.1, Finset.mem_erase.mpr ⟨hwv, hw.2⟩⟩))
        have hcard : (intNbrs U u).card ≤ (intNbrs (U.erase v) u).card + 1 :=
          (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        simp only [topple, huv, ↓reduceIte, huS, hadj, and_self]
        omega
      · have heq : intNbrs U u = intNbrs (U.erase v) u := by
          ext w
          simp only [mem_intNbrs, Finset.mem_erase]
          refine ⟨fun ⟨ha, hw⟩ => ⟨ha, ?_, hw⟩, fun ⟨ha, _, hw⟩ => ⟨ha, hw⟩⟩
          rintro rfl
          exact hadj (railAdj_symm ha)
        simp only [topple, huv, ↓reduceIte, huS, hadj, and_false, heq]
        exact hdeg
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hUeq : U = {v} := by
        ext w
        simp only [Finset.mem_singleton]
        refine ⟨fun hw => ?_, fun hw => hw ▸ hvU⟩
        by_contra hwv
        have : w ∈ U.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
        simp [hne] at this
      refine ⟨v, hvU, ?_⟩
      have hempty : intNbrs U v = ∅ := by
        rw [hUeq, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_intNbrs, Finset.mem_singleton] at hw
        exact railGraph.loopless.irrefl v (hw.2 ▸ hw.1)
      simp [hempty]
  · rcases hc U hUS hUne with ⟨u, huU, hdeg⟩
    have huv : u ≠ v := fun h => hvU (h ▸ huU)
    refine ⟨u, huU, hdeg.trans ?_⟩
    simp only [topple, huv, ↓reduceIte]
    split_ifs <;> omega

private lemma isAllowed_toppleSeq {S : Finset Vtx} {c c' : Vtx → ℕ} {s : List Vtx}
    (hseq : ToppleSeq railGraph 3 S c s c') (hc : IsAllowed S c) : IsAllowed S c' := by
  induction hseq with
  | nil _ => exact hc
  | cons v _ hv _ _ ih => exact ih (isAllowed_topple hc hv)

private lemma isAllowed_of_isRecurrent {S : Finset Vtx} {c : Vtx → ℕ}
    (hrec : IsRecurrent railGraph 3 S c) : IsAllowed S c := by
  let c₀ : Vtx → ℕ := fun w => if w ∈ S then 3 else 0
  have hc₀ : IsConfig S c₀ := fun w hw => by simp [c₀, hw]
  rcases hrec.2 c₀ hc₀ with ⟨a, _, _, s, hseq⟩
  have hall₀ : IsAllowed S (fun w => c₀ w + a w) := by
    intro U hUS ⟨u, huU⟩
    refine ⟨u, huU, (card_intNbrs_le_three U u).trans ?_⟩
    have huS : u ∈ S := hUS huU
    simp only [c₀, huS, ↓reduceIte]
    omega
  exact isAllowed_toppleSeq hseq hall₀

private noncomputable def addLap (S : Finset Vtx) (h c : Vtx → ℕ) (v : Vtx) : ℕ :=
  if v ∈ S then c v + 3 * h v - ∑ w ∈ intNbrs S v, h w else 0

private lemma exists_burn_list {S : Finset Vtx} {c : Vtx → ℕ} (hc : IsAllowed S c) :
    ∀ (n : ℕ) (U : Finset Vtx), U.card = n → U ⊆ S →
      ∃ l : List Vtx, l.Nodup ∧ l.toFinset = U ∧
        ∀ (i : ℕ) (hi : i < l.length),
          ((intNbrs U l[i]).filter
            (fun w => ∃ (j : ℕ) (hj : j < l.length), i < j ∧ l[j] = w)).card ≤
            c l[i] := by
  intro n
  induction n with
  | zero =>
    intro U hcard _
    rw [Finset.card_eq_zero] at hcard
    exact ⟨[], List.nodup_nil, by simp [hcard], fun i hi => by simp at hi⟩
  | succ n ih =>
    intro U hcard hUS
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    rcases hc U hUS hne with ⟨v, hvU, hdeg⟩
    let U' := U.erase v
    have hcard' : U'.card = n := by
      have := Finset.card_erase_add_one hvU
      change U'.card + 1 = U.card at this
      omega
    rcases ih U' hcard' ((Finset.erase_subset v U).trans hUS) with ⟨l, hnd, htf, hord⟩
    have hvnot : v ∉ l := by
      intro hmem
      have : v ∈ U' := htf ▸ List.mem_toFinset.mpr hmem
      exact Finset.notMem_erase v U this
    refine ⟨v :: l, List.nodup_cons.mpr ⟨hvnot, hnd⟩, ?_, ?_⟩
    · simp only [List.toFinset_cons, htf]
      exact Finset.insert_erase hvU
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact (Finset.card_filter_le _ _).trans hdeg
      | succ i =>
        have hi' : i < l.length := by simp at hi; omega
        simp only [List.getElem_cons_succ]
        refine le_trans ?_ (hord i hi')
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_filter, mem_intNbrs] at hw ⊢
        rcases hw with ⟨⟨hadj, hwU⟩, j, hj, hij, hlj⟩
        cases j with
        | zero => omega
        | succ j =>
          have hj' : j < l.length := by simp at hj; omega
          simp only [List.getElem_cons_succ] at hlj
          have hwU' : w ∈ U' := by
            rw [← htf, List.mem_toFinset, ← hlj]
            exact List.getElem_mem hj'
          exact ⟨⟨hadj, hwU'⟩, j, hj', by omega, hlj⟩

private lemma burn_level_step {S : Finset Vtx} {c : Vtx → ℕ}
    {l : List Vtx} (hnd : l.Nodup) (htf : l.toFinset = S)
    (hord : ∀ (i : ℕ) (hi : i < l.length),
      ((intNbrs S l[i]).filter
        (fun w => ∃ (j : ℕ) (hj : j < l.length), i < j ∧ l[j] = w)).card ≤
        c l[i])
    {m : ℕ} (hm : 1 ≤ m) {h : Vtx → ℕ}
    (hle : ∀ v ∈ S, h v ≤ m)
    (hsup : ∀ v ∈ S, ∑ w ∈ intNbrs S v, h w ≤ 3 * h v) :
    ∃ s : List Vtx,
      ToppleSeq railGraph 3 S (addLap S h c) s (addLap S (fun v => min (h v) (m - 1)) c) := by
  let rem : ℕ → Vtx → ℕ := fun k w =>
    if ∃ (i : ℕ) (hi : i < l.length), i < k ∧ l[i] = w then min (h w) (m - 1) else h w
  have hrem_le_h : ∀ k w, rem k w ≤ h w := by
    intro k w
    simp only [rem]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hrem_le_m : ∀ k w, w ∈ S → rem k w ≤ m := fun k w hw =>
    (hrem_le_h k w).trans (hle w hw)
  have hindex_bound : ∀ (k i : ℕ) (hi : i < l.length),
      i ≤ k → h l[i] = m →
      ∑ w ∈ intNbrs S l[i], rem k w ≤ c l[i] + 3 * (m - 1) := by
    intro k i hi hik hhm
    let A := intNbrs S l[i]
    let P : Vtx → Prop := fun w => ∃ (j : ℕ) (hj : j < l.length), i < j ∧ l[j] = w
    have hsplit : ∑ w ∈ A, rem k w =
        ∑ w ∈ A.filter P, rem k w + ∑ w ∈ A.filter (fun w => ¬ P w), rem k w :=
      (Finset.sum_filter_add_sum_filter_not A P (rem k)).symm
    have h1 : ∑ w ∈ A.filter P, rem k w ≤ (A.filter P).card * m := by
      refine (Finset.sum_le_card_nsmul _ _ m ?_).trans_eq (by simp)
      intro w hw
      exact hrem_le_m k w (mem_intNbrs.mp (Finset.mem_filter.mp hw).1).2
    have h2 : ∑ w ∈ A.filter (fun w => ¬ P w), rem k w ≤
        (A.filter (fun w => ¬ P w)).card * (m - 1) := by
      refine (Finset.sum_le_card_nsmul _ _ (m - 1) ?_).trans_eq (by simp)
      intro w hw
      have hwA : w ∈ A := (Finset.mem_filter.mp hw).1
      have hwnP : ¬ P w := (Finset.mem_filter.mp hw).2
      have hwS : w ∈ S := (mem_intNbrs.mp hwA).2
      have hwl : w ∈ l := List.mem_toFinset.mp (htf.symm ▸ hwS)
      rcases List.mem_iff_getElem.mp hwl with ⟨j, hj, hlj⟩
      have hji : j < i := by
        by_cases hlt : i < j
        · exact absurd ⟨j, hj, hlt, hlj⟩ hwnP
        · have hne : j ≠ i := by
            rintro rfl
            rw [← hlj] at hwA
            exact notMem_intNbrs_self S l[j] hwA
          omega
      have hrem_if : ∀ u, (∃ (i' : ℕ) (hi' : i' < l.length), i' < k ∧ l[i'] = u) →
          rem k u = min (h u) (m - 1) := fun u hx => if_pos hx
      exact (hrem_if w ⟨j, hj, by omega, hlj⟩).le.trans (min_le_right (h w) (m - 1))
    have hcards : (A.filter P).card + (A.filter (fun w => ¬ P w)).card = A.card :=
      Finset.card_filter_add_card_filter_not P
    have hA3 : A.card ≤ 3 := card_intNbrs_le_three S l[i]
    have hPcard : (A.filter P).card ≤ c l[i] := hord i hi
    have hcalc : (A.filter P).card * m + (A.filter (fun w => ¬ P w)).card * (m - 1) =
        A.card * (m - 1) + (A.filter P).card := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [← hcards]
      ring
    have hA_mul : A.card * (m - 1) ≤ 3 * (m - 1) := Nat.mul_le_mul_right (m - 1) hA3
    calc ∑ w ∈ A, rem k w
        = ∑ w ∈ A.filter P, rem k w + ∑ w ∈ A.filter (fun w => ¬ P w), rem k w := hsplit
      _ ≤ (A.filter P).card * m + (A.filter (fun w => ¬ P w)).card * (m - 1) :=
          Nat.add_le_add h1 h2
      _ = A.card * (m - 1) + (A.filter P).card := hcalc
      _ ≤ 3 * (m - 1) + c l[i] := Nat.add_le_add hA_mul hPcard
      _ = c l[i] + 3 * (m - 1) := Nat.add_comm _ _
  have hno_under : ∀ k, k ≤ l.length → ∀ w ∈ S,
      ∑ u ∈ intNbrs S w, rem k u ≤ c w + 3 * rem k w := by
    intro k _ w hw
    have hrem_if : ∀ k w,
        (∃ (i : ℕ) (hi : i < l.length), i < k ∧ l[i] = w) → rem k w = min (h w) (m - 1) :=
      fun k w hx => if_pos hx
    by_cases hex : ∃ (i : ℕ) (hi : i < l.length), i < k ∧ l[i] = w
    · have hremw : rem k w = min (h w) (m - 1) := hrem_if k w hex
      rcases hex with ⟨i, hi, hik, hli⟩
      by_cases hlt : h w ≤ m - 1
      · have hmw : rem k w = h w := by rw [hremw]; exact Nat.min_eq_left hlt
        have hsum : ∑ u ∈ intNbrs S w, rem k u ≤ ∑ u ∈ intNbrs S w, h u :=
          Finset.sum_le_sum fun u _ => hrem_le_h k u
        have := hsup w hw
        omega
      · have hhw : h w = m := by have := hle w hw; omega
        have hmw : rem k w = m - 1 := by rw [hremw]; omega
        rw [hmw, ← hli]
        exact hindex_bound k i hi (le_of_lt hik) (hli.symm ▸ hhw)
    · have hmw : rem k w = h w := if_neg hex
      have hsum : ∑ u ∈ intNbrs S w, rem k u ≤ ∑ u ∈ intNbrs S w, h u :=
        Finset.sum_le_sum fun u _ => hrem_le_h k u
      have := hsup w hw
      omega
  have hprefix : ∀ k, k ≤ l.length →
      ∃ s : List Vtx, ToppleSeq railGraph 3 S (addLap S (rem 0) c) s (addLap S (rem k) c) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], ToppleSeq.nil _⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨s, hs⟩
      let v := l[k]
      have hvS : v ∈ S := by
        rw [← htf, List.mem_toFinset]
        exact List.getElem_mem hk
      have hnot_prev : ¬ ∃ (i : ℕ) (hi : i < l.length), i < k ∧ l[i] = v := by
        rintro ⟨i, hi, hik, hli⟩
        have := (List.Nodup.getElem_inj_iff hnd).mp hli
        omega
      have hrem_kv : rem k v = h v := if_neg hnot_prev
      have hrem_succ_other : ∀ w, w ≠ v → rem (k + 1) w = rem k w := by
        intro w hwv
        have hiff : (∃ (i : ℕ) (hi : i < l.length), i < k + 1 ∧ l[i] = w) ↔
            (∃ (i : ℕ) (hi : i < l.length), i < k ∧ l[i] = w) := by
          refine ⟨?_, fun ⟨i, hi, hik, hli⟩ => ⟨i, hi, by omega, hli⟩⟩
          rintro ⟨i, hi, hik, hli⟩
          have hik' : i ≠ k := fun heq => hwv (by subst heq; exact hli.symm)
          exact ⟨i, hi, by omega, hli⟩
        by_cases h1 : ∃ (i : ℕ) (hi : i < l.length), i < k ∧ l[i] = w
        · exact (if_pos (hiff.mpr h1)).trans (if_pos h1).symm
        · exact (if_neg (fun h2 => h1 (hiff.mp h2))).trans (if_neg h1).symm
      have hrem_succ_v : rem (k + 1) v = min (h v) (m - 1) :=
        if_pos ⟨k, hk, by omega, rfl⟩
      by_cases hvm : h v = m
      · have hsum_v : ∑ u ∈ intNbrs S v, rem k u ≤ c v + 3 * (m - 1) :=
          hindex_bound k k hk le_rfl hvm
        have hleg : 3 ≤ addLap S (rem k) c v := by
          simp only [addLap, hvS, ↓reduceIte, hrem_kv, hvm]
          omega
        have htop : topple railGraph 3 S v (addLap S (rem k) c) = addLap S (rem (k + 1)) c := by
          funext w
          by_cases hwv : w = v
          · subst hwv
            have hsum_eq : ∑ u ∈ intNbrs S v, rem (k + 1) u = ∑ u ∈ intNbrs S v, rem k u := by
              refine Finset.sum_congr rfl fun u hu => hrem_succ_other u ?_
              rintro rfl
              exact notMem_intNbrs_self S v hu
            simp only [topple, ↓reduceIte, addLap, hvS, hrem_kv, hrem_succ_v, hvm, hsum_eq]
            have : min m (m - 1) = m - 1 := by omega
            omega
          · by_cases hwS : w ∈ S
            · by_cases hadj : railGraph.Adj v w
              · have hv_mem : v ∈ intNbrs S w := mem_intNbrs.mpr ⟨railAdj_symm hadj, hvS⟩
                have hsum_k := (Finset.add_sum_erase (intNbrs S w) (rem k) hv_mem).symm
                have hsum_s := (Finset.add_sum_erase (intNbrs S w) (rem (k + 1)) hv_mem).symm
                have herase_eq : ∑ u ∈ (intNbrs S w).erase v, rem (k + 1) u =
                    ∑ u ∈ (intNbrs S w).erase v, rem k u :=
                  Finset.sum_congr rfl fun u hu => hrem_succ_other u (Finset.mem_erase.mp hu).1
                have hnu := hno_under k (by omega) w hwS
                have hmv : min m (m - 1) = m - 1 := by omega
                simp only [topple, hwv, ↓reduceIte, hwS, hadj, and_self, addLap,
                  hrem_succ_other w hwv]
                rw [hrem_kv, hvm] at hsum_k
                rw [hrem_succ_v, hvm, hmv, herase_eq] at hsum_s
                omega
              · have hsum_eq : ∑ u ∈ intNbrs S w, rem (k + 1) u = ∑ u ∈ intNbrs S w, rem k u := by
                  refine Finset.sum_congr rfl fun u hu => hrem_succ_other u ?_
                  rintro rfl
                  exact hadj (railAdj_symm (mem_intNbrs.mp hu).1)
                simp [topple, hwv, hwS, hadj, addLap, hrem_succ_other w hwv, hsum_eq]
            · simp [topple, hwv, hwS, addLap]
        have hstep : ToppleSeq railGraph 3 S (addLap S (rem k) c) [v]
            (addLap S (rem (k + 1)) c) := by
          refine ToppleSeq.cons v [] hvS hleg ?_
          rw [htop]
          exact ToppleSeq.nil _
        have happ : ∀ {c₁ c₂ c₃ : Vtx → ℕ} {s₁ s₂ : List Vtx},
            ToppleSeq railGraph 3 S c₁ s₁ c₂ → ToppleSeq railGraph 3 S c₂ s₂ c₃ →
            ToppleSeq railGraph 3 S c₁ (s₁ ++ s₂) c₃ := by
          intro c₁ c₂ c₃ s₁ s₂ h1 h2
          induction h1 with
          | nil _ => exact h2
          | cons u t hu hdu _ ih1 => exact ToppleSeq.cons u (t ++ s₂) hu hdu (ih1 h2)
        exact ⟨s ++ [v], happ hs hstep⟩
      · have hle1 : h v ≤ m - 1 := by have := hle v hvS; omega
        have heq : rem (k + 1) = rem k := by
          funext w
          by_cases hwv : w = v
          · subst hwv
            rw [hrem_succ_v, hrem_kv, Nat.min_eq_left hle1]
          · exact hrem_succ_other w hwv
        rw [heq]
        exact ⟨s, hs⟩
  rcases hprefix l.length le_rfl with ⟨s, hs⟩
  have h0 : addLap S (rem 0) c = addLap S h c := by
    funext w
    simp [addLap, rem]
  have hL : addLap S (rem l.length) c = addLap S (fun v => min (h v) (m - 1)) c := by
    have hremL : ∀ u ∈ S, rem l.length u = min (h u) (m - 1) := by
      intro u hu
      rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp (htf.symm ▸ hu)) with ⟨i, hi, hli⟩
      exact if_pos ⟨i, hi, hi, hli⟩
    funext w
    by_cases hwS : w ∈ S
    · have hsum : ∑ u ∈ intNbrs S w, rem l.length u =
          ∑ u ∈ intNbrs S w, min (h u) (m - 1) :=
        Finset.sum_congr rfl fun u hu => hremL u (mem_intNbrs.mp hu).2
      simp [addLap, hwS, hremL w hwS, hsum]
    · simp [addLap, hwS]
  rw [h0, hL] at hs
  exact ⟨s, hs⟩

private lemma burn_all_levels {S : Finset Vtx} {c : Vtx → ℕ}
    (hcfg : IsConfig S c) (hc : IsAllowed S c) :
    ∀ (m : ℕ) (h : Vtx → ℕ),
      (∀ v ∈ S, h v ≤ m) →
      (∀ v ∈ S, ∑ w ∈ intNbrs S v, h w ≤ 3 * h v) →
      ∃ s : List Vtx, ToppleSeq railGraph 3 S (addLap S h c) s c := by
  rcases exists_burn_list hc S.card S rfl (Finset.Subset.refl S) with ⟨l, hnd, htf, hord⟩
  have happ : ∀ {c₁ c₂ c₃ : Vtx → ℕ} {s₁ s₂ : List Vtx},
      ToppleSeq railGraph 3 S c₁ s₁ c₂ → ToppleSeq railGraph 3 S c₂ s₂ c₃ →
      ToppleSeq railGraph 3 S c₁ (s₁ ++ s₂) c₃ := by
    intro c₁ c₂ c₃ s₁ s₂ h1 h2
    induction h1 with
    | nil _ => exact h2
    | cons u t hu hdu _ ih1 => exact ToppleSeq.cons u (t ++ s₂) hu hdu (ih1 h2)
  intro m
  induction m with
  | zero =>
    intro h hle _
    have heq : addLap S h c = c := by
      funext v
      by_cases hv : v ∈ S
      · have h0 : h v = 0 := Nat.le_zero.mp (hle v hv)
        have hsum : ∑ w ∈ intNbrs S v, h w = 0 :=
          Finset.sum_eq_zero fun w hw => Nat.le_zero.mp (hle w (mem_intNbrs.mp hw).2)
        simp [addLap, hv, h0, hsum]
      · simp [addLap, hv, hcfg v hv]
    rw [heq]
    exact ⟨[], ToppleSeq.nil _⟩
  | succ m ih =>
    intro h hle hsup
    rcases burn_level_step hnd htf hord (by omega) hle hsup with ⟨s₁, hs₁⟩
    let h' : Vtx → ℕ := fun v => min (h v) m
    have hle' : ∀ v ∈ S, h' v ≤ m := fun v _ => min_le_right _ _
    have hsup' : ∀ v ∈ S, ∑ w ∈ intNbrs S v, h' w ≤ 3 * h' v := by
      intro v hv
      by_cases hvm : h v ≤ m
      · have heq : h' v = h v := Nat.min_eq_left hvm
        rw [heq]
        exact (Finset.sum_le_sum fun w _ => min_le_left (h w) m).trans (hsup v hv)
      · have heq : h' v = m := Nat.min_eq_right (by omega)
        rw [heq]
        calc ∑ w ∈ intNbrs S v, h' w
            ≤ (intNbrs S v).card * m := by
              refine (Finset.sum_le_card_nsmul _ _ m ?_).trans_eq (by simp)
              intro w _; exact min_le_right _ _
          _ ≤ 3 * m := Nat.mul_le_mul_right m (card_intNbrs_le_three S v)
    rcases ih h' hle' hsup' with ⟨s₂, hs₂⟩
    simp only [Nat.add_sub_cancel] at hs₁
    exact ⟨s₁ ++ s₂, happ hs₁ hs₂⟩

private def boxRank (R : ℕ) (v : Vtx) : ℕ :=
  2 * (R - v.1).toNat + if v.2 = 0 ∨ v.2 = 2 then 0 else 1

private def boxPot (L R : ℕ) (v : Vtx) : ℕ :=
  4 ^ (2 * (L + R + 1)) - 4 ^ boxRank R v

private lemma boxPot_le (L R : ℕ) (v : Vtx) : boxPot L R v ≤ 4 ^ (2 * (L + R + 1)) :=
  Nat.sub_le _ _

private lemma boxPot_superharm (L R : ℕ) {v : Vtx} (hv : v ∈ boxSet L R) :
    ∑ w ∈ intNbrs (boxSet L R) v, boxPot L R w + 1 ≤ 3 * boxPot L R v := by
  rcases v with ⟨x, a⟩
  rw [mem_boxSet] at hv
  rcases hv with ⟨hLx, hxR⟩
  let N : ℕ := L + R + 1
  let C : ℕ := 4 ^ (2 * N)
  let d : ℕ := ((R : ℤ) - x).toNat
  have hd_le : d ≤ L + R := by omega
  have h2d1 : 2 * d + 2 ≤ 2 * N := by omega
  have hC_ge : 4 ^ (2 * d + 2) ≤ C := Nat.pow_le_pow_right (by omega) h2d1
  have hpow2 : 4 ^ (2 * d + 2) = 16 * 4 ^ (2 * d) := by rw [pow_add]; ring
  have hpow1 : 4 ^ (2 * d + 1) = 4 * 4 ^ (2 * d) := by rw [pow_add]; ring
  have hqd_pos : 1 ≤ 4 ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
  have hEven : ∀ b : Fin 4, (b = 0 ∨ b = 2) →
      (b = 0 ∧ thirdNbr (x, b) = (x + 1, 1) ∨ b = 2 ∧ thirdNbr (x, b) = (x + 1, 3)) := by
    rintro b (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hpot_even : ∀ (y : ℤ) (b : Fin 4), b = 0 ∨ b = 2 →
      boxPot L R (y, b) = C - 4 ^ (2 * ((R : ℤ) - y).toNat) := by
    intro y b hb
    simp [boxPot, boxRank, hb, C, N]
  have hpot_odd : ∀ (y : ℤ) (b : Fin 4), ¬ (b = 0 ∨ b = 2) →
      boxPot L R (y, b) = C - 4 ^ (2 * ((R : ℤ) - y).toNat + 1) := by
    intro y b hb
    simp [boxPot, boxRank, hb, C, N]
  have h1not : ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) := by simp
  have h3not : ¬ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) := by simp
  have h0yes : ((0 : Fin 4) = 0 ∨ (0 : Fin 4) = 2) := Or.inl rfl
  have h2yes : ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 2) := Or.inr rfl
  have hx_mem : ∀ b : Fin 4, (x, b) ∈ boxSet L R := fun b => mem_boxSet.mpr ⟨hLx, hxR⟩
  have hsum_even : ∀ (b c : Fin 4), b = 0 ∨ b = 2 → ¬ (c = 0 ∨ c = 2) →
      thirdNbr (x, b) = (x + 1, c) →
      railNbrs (x, b) = {(x, 1), (x, 3), (x + 1, c)} →
      ∑ w ∈ intNbrs (boxSet L R) (x, b), boxPot L R w + 1 ≤ 3 * boxPot L R (x, b) := by
    intro b c hb hc _ hnbr
    by_cases hxEq : x = (R : ℤ)
    · have hnot : ((x + 1, c) : Vtx) ∉ boxSet L R := by rw [mem_boxSet]; simp; omega
      have hint : intNbrs (boxSet L R) (x, b) = {(x, 1), (x, 3)} := by
        rw [intNbrs, hnbr]
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hw⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hw hnot
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hx_mem 1⟩
          · exact ⟨Or.inr (Or.inl rfl), hx_mem 3⟩
      have hne13 : ((x, (1 : Fin 4)) : Vtx) ≠ (x, 3) := by simp
      have hd0 : ((R : ℤ) - x).toNat = 0 := by omega
      rw [hint, Finset.sum_pair hne13, hpot_odd x 1 h1not, hpot_odd x 3 h3not,
        hpot_even x b hb, hd0]
      have : 16 ≤ C := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ 4 ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at *
      omega
    · have hx1_mem : ((x + 1, c) : Vtx) ∈ boxSet L R := mem_boxSet.mpr ⟨by omega, by omega⟩
      have hint : intNbrs (boxSet L R) (x, b) = {(x, 1), (x, 3), (x + 1, c)} := by
        rw [intNbrs, hnbr, Finset.filter_true_of_mem]
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hx_mem 1
        · exact hx_mem 3
        · exact hx1_mem
      have h1notS : ((x, (1 : Fin 4)) : Vtx) ∉ ({(x, (3 : Fin 4)), (x + 1, c)} : Finset Vtx) := by
        simp
      have h3ne : ((x, (3 : Fin 4)) : Vtx) ≠ (x + 1, c) := by simp
      have hd_pos : 1 ≤ d := by omega
      have hd1 : 2 * ((R : ℤ) - (x + 1)).toNat + 1 = 2 * d - 1 := by omega
      let q : ℕ := 4 ^ (2 * d - 1)
      have hq_pos : 1 ≤ q := Nat.one_le_pow _ _ (by omega)
      have hq0 : 4 ^ (2 * d) = 4 * q := by
        have : 2 * d = (2 * d - 1) + 1 := by omega
        rw [this, pow_succ]; ring
      have hq1 : 4 ^ (2 * d + 1) = 16 * q := by rw [hpow1, hq0]; ring
      have hC_q : 16 * q ≤ C := by omega
      rw [hint, Finset.sum_insert h1notS, Finset.sum_pair h3ne,
        hpot_odd x 1 h1not, hpot_odd x 3 h3not, hpot_odd (x + 1) c hc,
        hpot_even x b hb, hd1]
      change (C - 4 ^ (2 * d + 1) + (C - 4 ^ (2 * d + 1) + (C - q))) + 1 ≤
        3 * (C - 4 ^ (2 * d))
      rw [hq0, hq1]
      omega
  have hsum_odd : ∀ (b c : Fin 4), ¬ (b = 0 ∨ b = 2) → (c = 0 ∨ c = 2) →
      railNbrs (x, b) = {(x, 0), (x, 2), (x - 1, c)} →
      ∑ w ∈ intNbrs (boxSet L R) (x, b), boxPot L R w + 1 ≤ 3 * boxPot L R (x, b) := by
    intro b c hb hc hnbr
    by_cases hxEq : x = -(L : ℤ)
    · have hnot : ((x - 1, c) : Vtx) ∉ boxSet L R := by rw [mem_boxSet]; simp; omega
      have hint : intNbrs (boxSet L R) (x, b) = {(x, 0), (x, 2)} := by
        rw [intNbrs, hnbr]
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hw⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hw hnot
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hx_mem 0⟩
          · exact ⟨Or.inr (Or.inl rfl), hx_mem 2⟩
      have hne02 : ((x, (0 : Fin 4)) : Vtx) ≠ (x, 2) := by simp
      have hCeq : C = 16 * 4 ^ (2 * d) := by
        have : 2 * N = 2 * d + 2 := by omega
        change 4 ^ (2 * N) = _
        rw [this, hpow2]
      rw [hint, Finset.sum_pair hne02, hpot_even x 0 h0yes, hpot_even x 2 h2yes,
        hpot_odd x b hb]
      change (C - 4 ^ (2 * d) + (C - 4 ^ (2 * d))) + 1 ≤ 3 * (C - 4 ^ (2 * d + 1))
      rw [hpow1, hCeq]
      omega
    · have hx1_mem : ((x - 1, c) : Vtx) ∈ boxSet L R := mem_boxSet.mpr ⟨by omega, by omega⟩
      have hint : intNbrs (boxSet L R) (x, b) = {(x, 0), (x, 2), (x - 1, c)} := by
        rw [intNbrs, hnbr, Finset.filter_true_of_mem]
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hx_mem 0
        · exact hx_mem 2
        · exact hx1_mem
      have h0notS : ((x, (0 : Fin 4)) : Vtx) ∉ ({(x, (2 : Fin 4)), (x - 1, c)} : Finset Vtx) := by
        simp; omega
      have h2ne : ((x, (2 : Fin 4)) : Vtx) ≠ (x - 1, c) := by simp; omega
      have hd1 : 2 * ((R : ℤ) - (x - 1)).toNat = 2 * d + 2 := by omega
      rw [hint, Finset.sum_insert h0notS, Finset.sum_pair h2ne,
        hpot_even x 0 h0yes, hpot_even x 2 h2yes, hpot_even (x - 1) c hc,
        hpot_odd x b hb, hd1]
      change (C - 4 ^ (2 * d) + (C - 4 ^ (2 * d) + (C - 4 ^ (2 * d + 2)))) + 1 ≤
        3 * (C - 4 ^ (2 * d + 1))
      omega
  fin_cases a
  · exact hsum_even 0 1 h0yes h1not rfl (by rfl)
  · refine hsum_odd 1 0 h1not h0yes ?_
    ext w; simp [railNbrs, Fin.isValue]; tauto
  · refine hsum_even 2 3 h2yes h3not rfl ?_
    ext w; simp [railNbrs, Fin.isValue]; tauto
  · exact hsum_odd 3 2 h3not h2yes (by rfl)

private lemma isRecurrent_iff_isAllowed (L R : ℕ) {c : Vtx → ℕ} (hcfg : IsConfig (boxSet L R) c) :
    IsRecurrent railGraph 3 (boxSet L R) c ↔
      IsStable 3 (boxSet L R) c ∧ IsAllowed (boxSet L R) c := by
  refine ⟨fun h => ⟨h.1, isAllowed_of_isRecurrent h⟩, ?_⟩
  rintro ⟨hstab, hall⟩
  refine ⟨hstab, ?_⟩
  intro c₀ hc₀
  let S := boxSet L R
  let K : ℕ := S.sup c₀ + 1
  let h : Vtx → ℕ := fun v => K * boxPot L R v
  let M : ℕ := K * 4 ^ (2 * (L + R + 1))
  have hle : ∀ v ∈ S, h v ≤ M := fun v _ => Nat.mul_le_mul_left K (boxPot_le L R v)
  have hgain : ∀ v ∈ S, ∑ w ∈ intNbrs S v, h w + K ≤ 3 * h v := by
    intro v hv
    have hs := Nat.mul_le_mul_left K (boxPot_superharm L R hv)
    have hsum : K * ∑ w ∈ intNbrs S v, boxPot L R w = ∑ w ∈ intNbrs S v, h w := by
      rw [Finset.mul_sum]
    have hmul : K * (3 * boxPot L R v) = 3 * h v := by simp [h]; ring
    rw [mul_add, mul_one, hsum, hmul] at hs
    exact hs
  have hsup : ∀ v ∈ S, ∑ w ∈ intNbrs S v, h w ≤ 3 * h v := fun v hv =>
    le_trans (Nat.le_add_right _ K) (hgain v hv)
  rcases burn_all_levels hcfg hall M h hle hsup with ⟨s, hs⟩
  let a : Vtx → ℕ := fun w => if w ∈ S then addLap S h c w - c₀ w else 0
  have ha_cfg : IsConfig S a := fun w hw => by simp [a, hw]
  have hsum_eq : (fun w => c₀ w + a w) = addLap S h c := by
    funext w
    by_cases hw : w ∈ S
    · have hc₀_le : c₀ w ≤ K := le_trans (Finset.le_sup (f := c₀) hw) (Nat.le_succ _)
      have hlap_ge : K ≤ addLap S h c w := by
        have hg := hgain w hw
        simp only [addLap, hw, ↓reduceIte]
        omega
      simp only [a, hw, ↓reduceIte]
      omega
    · have hc₀0 : c₀ w = 0 := by
        -- Note `c₀` is an `IsConfig S c₀` from the hypothesis
        exact ‹IsConfig S c₀› w hw
      simp [a, addLap, hw, hc₀0]
  refine ⟨a, ha_cfg, hstab, s, ?_⟩
  rw [hsum_eq]
  exact hs

/-! ## Section 3. Characterization of size-`1` avalanches at the root -/

private lemma hasAvalancheSize_one_iff {L R : ℕ} (hR : 1 ≤ R)
    {c : Vtx → ℕ} (hstab : IsStable 3 (boxSet L R) c) :
    HasAvalancheSize railGraph 3 (boxSet L R) rootVtx c 1 ↔
      c (0, 0) = 2 ∧ c (0, 1) ≤ 1 ∧ c (0, 3) ≤ 1 ∧ c (1, 1) ≤ 1 := by
  let S := boxSet L R
  have hrS : rootVtx ∈ S := root_mem_boxSet L R
  have h01S : ((0 : ℤ), (1 : Fin 4)) ∈ S := mem_boxSet.mpr ⟨by omega, by omega⟩
  have h03S : ((0 : ℤ), (3 : Fin 4)) ∈ S := mem_boxSet.mpr ⟨by omega, by omega⟩
  have h11S : ((1 : ℤ), (1 : Fin 4)) ∈ S := by
    rw [mem_boxSet]
    exact ⟨by simp, Int.ofNat_le.mpr hR⟩
  have hadj01 : railGraph.Adj rootVtx (0, 1) := Or.inl ⟨rfl, Or.inl rfl⟩
  have hadj03 : railGraph.Adj rootVtx (0, 3) :=
    Or.inl ⟨rfl, Or.inr (Fin.ext rfl)⟩
  have hadj11 : railGraph.Adj rootVtx (1, 1) :=
    Or.inr (Or.inl ⟨by simp [rootVtx], Or.inl ⟨rfl, rfl⟩⟩)
  constructor
  · rintro ⟨s, c', hseq, hsc', hcard⟩
    cases hseq with
    | nil _ => simp at hcard
    | cons v s' hv hdv hseq' =>
      have hv_lt : c v < 3 := hstab v hv
      have hvr : v = rootVtx := by
        by_contra hne
        simp only [addGrain, hne, ↓reduceIte] at hdv
        omega
      subst hvr
      have hc00 : c (0, 0) = 2 := by
        simp only [addGrain, ↓reduceIte, rootVtx] at hdv hv_lt
        omega
      cases hseq' with
      | cons w s'' _ hdw _ =>
        rw [Finset.card_eq_one] at hcard
        rcases hcard with ⟨z, hz⟩
        have hsub := Finset.ext_iff.mp hz
        have hr_mem : rootVtx ∈ @List.toFinset Vtx (Classical.decEq Vtx) (rootVtx :: w :: s'') :=
          (@List.mem_toFinset Vtx (Classical.decEq Vtx) _ _).mpr List.mem_cons_self
        have hw_mem : w ∈ @List.toFinset Vtx (Classical.decEq Vtx) (rootVtx :: w :: s'') :=
          (@List.mem_toFinset Vtx (Classical.decEq Vtx) _ _).mpr
            (List.mem_cons_of_mem _ List.mem_cons_self)
        have hr_z : rootVtx = z := Finset.mem_singleton.mp ((hsub rootVtx).mp hr_mem)
        have hw_z : w = z := Finset.mem_singleton.mp ((hsub w).mp hw_mem)
        have hwr : w = rootVtx := hw_z.trans hr_z.symm
        subst hwr
        simp only [topple, ↓reduceIte, addGrain, rootVtx, hc00] at hdw
        omega
      | nil _ =>
        have h1 := hsc' (0, 1) h01S
        have h2 := hsc' (0, 3) h03S
        have h3 := hsc' (1, 1) h11S
        have hne1 : ((0 : ℤ), (1 : Fin 4)) ≠ rootVtx := by simp [rootVtx]
        have hne2 : ((0 : ℤ), (3 : Fin 4)) ≠ rootVtx := by simp [rootVtx]
        have hne3 : ((1 : ℤ), (1 : Fin 4)) ≠ rootVtx := by simp [rootVtx]
        rw [topple, if_neg hne1, if_pos ⟨h01S, hadj01⟩, addGrain, if_neg hne1] at h1
        rw [topple, if_neg hne2, if_pos ⟨h03S, hadj03⟩, addGrain, if_neg hne2] at h2
        rw [topple, if_neg hne3, if_pos ⟨h11S, hadj11⟩, addGrain, if_neg hne3] at h3
        exact ⟨hc00, by omega, by omega, by omega⟩
  · rintro ⟨hc00, hc01, hc03, hc11⟩
    let c' := topple railGraph 3 S rootVtx (addGrain rootVtx c)
    refine ⟨[rootVtx], c', ?_, ?_, by simp⟩
    · refine ToppleSeq.cons rootVtx [] hrS ?_ (ToppleSeq.nil _)
      simp [addGrain, rootVtx, hc00]
    · intro w hwS
      by_cases hwr : w = rootVtx
      · subst hwr
        simp [c', topple, addGrain, rootVtx, hc00]
      · by_cases hadj : railGraph.Adj rootVtx w
        · have hmem : w ∈ railNbrs rootVtx := (mem_railNbrs rootVtx w).mpr hadj
          simp only [railNbrs, rootVtx, zero_add,
            Finset.mem_insert, Finset.mem_singleton] at hmem
          have hc'w : c' w = c w + 1 := by
            change topple railGraph 3 S rootVtx (addGrain rootVtx c) w = c w + 1
            rw [topple, if_neg hwr, if_pos ⟨hwS, hadj⟩, addGrain, if_neg hwr]
          rcases hmem with rfl | rfl | rfl <;> omega
        · change topple railGraph 3 S rootVtx (addGrain rootVtx c) w < 3
          rw [topple, if_neg hwr, if_neg (fun h => hadj h.2), addGrain, if_neg hwr]
          exact hstab w hwS

/-! ## Section 4. Monotone slab-burning automaton and equivalence with `IsAllowed` -/

private abbrev Mask2 : Type := Bool × Bool
private abbrev SlabCfg : Type := Fin 4 → Fin 3

private def maskLe (m₁ m₂ : Mask2) : Prop :=
  (m₁.1 = true → m₂.1 = true) ∧ (m₁.2 = true → m₂.2 = true)

private def extBit (lm rm : Mask2) (a : Fin 4) : Bool :=
  match a with
  | 0 => rm.1
  | 1 => lm.1
  | 2 => rm.2
  | 3 => lm.2

private lemma extBit_mono {lm₁ lm₂ rm₁ rm₂ : Mask2} (hl : maskLe lm₁ lm₂) (hr : maskLe rm₁ rm₂)
    (a : Fin 4) (h : extBit lm₁ rm₁ a = true) : extBit lm₂ rm₂ a = true := by
  fin_cases a
  · exact hr.1 h
  · exact hl.1 h
  · exact hr.2 h
  · exact hl.2 h

private def burntCnt (lm rm : Mask2) (b : Fin 4 → Bool) (a : Fin 4) : ℕ :=
  (if b (a + 1) then 1 else 0) + (if b (a - 1) then 1 else 0) + (if extBit lm rm a then 1 else 0)

private def canBurn (cfg : SlabCfg) (lm rm : Mask2) (b : Fin 4 → Bool) (a : Fin 4) : Bool :=
  Nat.ble (3 - burntCnt lm rm b a) (cfg a).val

private lemma canBurn_eq_true_iff (cfg : SlabCfg) (lm rm : Mask2) (b : Fin 4 → Bool) (a : Fin 4) :
    canBurn cfg lm rm b a = true ↔ 3 - burntCnt lm rm b a ≤ (cfg a).val := by
  simp [canBurn, Nat.ble_eq]

private lemma canBurn_mono (cfg : SlabCfg) {lm₁ lm₂ rm₁ rm₂ : Mask2} {b₁ b₂ : Fin 4 → Bool}
    (hl : maskLe lm₁ lm₂) (hr : maskLe rm₁ rm₂)
    (hb : ∀ a, b₁ a = true → b₂ a = true) (a : Fin 4)
    (h : canBurn cfg lm₁ rm₁ b₁ a = true) : canBurn cfg lm₂ rm₂ b₂ a = true := by
  simp only [canBurn_eq_true_iff] at h ⊢
  have h1 : (if b₁ (a + 1) then 1 else 0) ≤ (if b₂ (a + 1) then 1 else 0) := by
    cases hq : b₁ (a + 1)
    · simp
    · simp [hb (a + 1) hq]
  have h2 : (if b₁ (a - 1) then 1 else 0) ≤ (if b₂ (a - 1) then 1 else 0) := by
    cases hq : b₁ (a - 1)
    · simp
    · simp [hb (a - 1) hq]
  have h3 : (if extBit lm₁ rm₁ a then 1 else 0) ≤ (if extBit lm₂ rm₂ a then 1 else 0) := by
    cases hq : extBit lm₁ rm₁ a
    · simp
    · simp [extBit_mono hl hr a hq]
  have hcnt : burntCnt lm₁ rm₁ b₁ a ≤ burntCnt lm₂ rm₂ b₂ a := by
    simp only [burntCnt]; omega
  omega

private def IsPrefixClosed (xs : List SlabCfg) (rm : Mask2) (B : ℕ → Fin 4 → Bool) : Prop :=
  ∀ (k : ℕ) (hk : k < xs.length) (a : Fin 4),
    canBurn xs[k]
      (if k = 0 then (true, true) else (B (k - 1) 0, B (k - 1) 2))
      (if k + 1 = xs.length then rm else (B (k + 1) 1, B (k + 1) 3))
      (B k) a = true → B k a = true

private noncomputable def leastBurn (xs : List SlabCfg) (rm : Mask2) (k : ℕ) (a : Fin 4) : Bool :=
  decide (∀ B : ℕ → Fin 4 → Bool, IsPrefixClosed xs rm B → B k a = true)

private lemma leastBurn_le {xs : List SlabCfg} {rm : Mask2} {B : ℕ → Fin 4 → Bool}
    (hB : IsPrefixClosed xs rm B) {k : ℕ} {a : Fin 4}
    (h : leastBurn xs rm k a = true) : B k a = true :=
  (of_decide_eq_true h) B hB

private lemma leastBurn_closed (xs : List SlabCfg) (rm : Mask2) :
    IsPrefixClosed xs rm (leastBurn xs rm) := by
  intro k hk a hcan
  simp only [leastBurn, decide_eq_true_eq]
  intro B hB
  apply hB k hk a
  refine canBurn_mono xs[k] ?_ ?_ (fun a' ha' => leastBurn_le hB ha') a hcan
  · by_cases hk0 : k = 0
    · simp [hk0, maskLe]
    · simp only [hk0, ↓reduceIte, maskLe]
      exact ⟨fun h => leastBurn_le hB h, fun h => leastBurn_le hB h⟩
  · by_cases hk1 : k + 1 = xs.length
    · simp [hk1, maskLe]
    · simp only [hk1, ↓reduceIte, maskLe]
      exact ⟨fun h => leastBurn_le hB h, fun h => leastBurn_le hB h⟩

private lemma leastBurn_mono (xs : List SlabCfg) {rm₁ rm₂ : Mask2} (hr : maskLe rm₁ rm₂)
    {k : ℕ} {a : Fin 4} (h : leastBurn xs rm₁ k a = true) : leastBurn xs rm₂ k a = true := by
  simp only [leastBurn, decide_eq_true_eq]
  intro B hB
  refine leastBurn_le (xs := xs) (rm := rm₁) ?_ h
  intro j hj b hcan
  apply hB j hj b
  refine canBurn_mono xs[j] ⟨id, id⟩ ?_ (fun _ => id) b hcan
  by_cases hj1 : j + 1 = xs.length
  · simp [hj1]; exact hr
  · simp [hj1, maskLe]

private abbrev Resp : Type := Mask2 → Mask2 × Bool

private def RespMono (F : Resp) : Prop :=
  ∀ {r₁ r₂ : Mask2}, maskLe r₁ r₂ →
    maskLe (F r₁).1 (F r₂).1 ∧ ((F r₁).2 = true → (F r₂).2 = true)

private noncomputable def prefixResp (xs : List SlabCfg) (rm : Mask2) : Mask2 × Bool :=
  if xs.length = 0 then ((true, true), true)
  else
    let n := xs.length - 1
    ((leastBurn xs rm n 0, leastBurn xs rm n 2),
      decide (∀ k < xs.length, ∀ a : Fin 4, leastBurn xs rm k a = true))

private lemma prefixResp_nil : prefixResp [] = fun _ => ((true, true), true) := rfl

private lemma prefixResp_mono (xs : List SlabCfg) : RespMono (prefixResp xs) := by
  intro r₁ r₂ hr
  by_cases h0 : xs.length = 0
  · simp [prefixResp, h0, maskLe]
  · simp only [prefixResp, h0, ↓reduceIte, maskLe, decide_eq_true_eq]
    exact ⟨⟨leastBurn_mono xs hr, leastBurn_mono xs hr⟩,
      fun hall k hk a => leastBurn_mono xs hr (hall k hk a)⟩

private def IsSlabClosed (F : Resp) (cfg : SlabCfg) (rm : Mask2) (b : Fin 4 → Bool) : Prop :=
  ∀ a : Fin 4, canBurn cfg (F (b 1, b 3)).1 rm b a = true → b a = true

private noncomputable def leastSlab (F : Resp) (cfg : SlabCfg) (rm : Mask2) (a : Fin 4) : Bool :=
  decide (∀ b : Fin 4 → Bool, IsSlabClosed F cfg rm b → b a = true)

private lemma leastSlab_le {F : Resp} {cfg : SlabCfg} {rm : Mask2} {b : Fin 4 → Bool}
    (hb : IsSlabClosed F cfg rm b) {a : Fin 4}
    (h : leastSlab F cfg rm a = true) : b a = true :=
  (of_decide_eq_true h) b hb

private lemma leastSlab_closed {F : Resp} (hF : RespMono F) (cfg : SlabCfg) (rm : Mask2) :
    IsSlabClosed F cfg rm (leastSlab F cfg rm) := by
  intro a hcan
  simp only [leastSlab, decide_eq_true_eq]
  intro b hb
  apply hb a
  have hmask : maskLe (leastSlab F cfg rm 1, leastSlab F cfg rm 3) (b 1, b 3) :=
    ⟨leastSlab_le hb, leastSlab_le hb⟩
  exact canBurn_mono cfg (hF hmask).1 ⟨id, id⟩ (fun _ => leastSlab_le hb) a hcan

private noncomputable def slabStep (F : Resp) (cfg : SlabCfg) (rm : Mask2) : Mask2 × Bool :=
  let b := leastSlab F cfg rm
  ((b 0, b 2), (F (b 1, b 3)).2 && (b 0 && b 1 && b 2 && b 3))

private lemma slabStep_mono {F : Resp} (hF : RespMono F) (cfg : SlabCfg) :
    RespMono (slabStep F cfg) := by
  intro r₁ r₂ hr
  have hble : ∀ a, leastSlab F cfg r₁ a = true → leastSlab F cfg r₂ a = true := by
    intro a ha
    refine leastSlab_le (F := F) (cfg := cfg) (rm := r₁) ?_ ha
    intro a' hcan
    exact leastSlab_closed hF cfg r₂ a'
      (canBurn_mono cfg ⟨id, id⟩ hr (fun _ => id) a' hcan)
  have hm : maskLe (leastSlab F cfg r₁ 1, leastSlab F cfg r₁ 3)
      (leastSlab F cfg r₂ 1, leastSlab F cfg r₂ 3) := ⟨hble 1, hble 3⟩
  refine ⟨⟨hble 0, hble 2⟩, ?_⟩
  simp only [slabStep, Bool.and_eq_true, and_assoc]
  rintro ⟨hf, h0, h1, h2, h3⟩
  exact ⟨(hF hm).2 hf, hble 0 h0, hble 1 h1, hble 2 h2, hble 3 h3⟩

private lemma prefixResp_append_singleton (xs : List SlabCfg) (cfg : SlabCfg) :
    prefixResp (xs ++ [cfg]) = slabStep (prefixResp xs) cfg := by
  funext rm
  let n := xs.length
  let F := prefixResp xs
  let b := leastSlab F cfg rm
  let Bstar : ℕ → Fin 4 → Bool := fun k a =>
    if k < n then leastBurn xs (b 1, b 3) k a else b a
  have hBstar_closed : IsPrefixClosed (xs ++ [cfg]) rm Bstar := by
    intro k hk a hcan
    have hlen : (xs ++ [cfg]).length = n + 1 := by simp [n]
    by_cases hkn : k < n
    · have hget : (xs ++ [cfg])[k] = xs[k] := List.getElem_append_left hkn
      have hlm : (if k = 0 then (true, true) else (Bstar (k - 1) 0, Bstar (k - 1) 2)) =
          (if k = 0 then (true, true)
            else (leastBurn xs (b 1, b 3) (k - 1) 0, leastBurn xs (b 1, b 3) (k - 1) 2)) := by
        by_cases hk0 : k = 0
        · simp [hk0]
        · have : k - 1 < n := by omega
          simp [hk0, Bstar, this]
      have hrk : (if k + 1 = (xs ++ [cfg]).length then rm
            else (Bstar (k + 1) 1, Bstar (k + 1) 3)) =
          (if k + 1 = n then (b 1, b 3)
            else (leastBurn xs (b 1, b 3) (k + 1) 1, leastBurn xs (b 1, b 3) (k + 1) 3)) := by
        rw [if_neg (show k + 1 ≠ (xs ++ [cfg]).length by omega)]
        by_cases hk1 : k + 1 = n
        · rw [if_pos hk1, hk1]; simp [Bstar]
        · have hlt : k + 1 < n := by omega
          rw [if_neg hk1]; simp [Bstar, hlt]
      have hbk : Bstar k = leastBurn xs (b 1, b 3) k := by funext a'; simp [Bstar, hkn]
      rw [hget, hlm, hrk, hbk] at hcan
      simp only [Bstar, hkn, ↓reduceIte]
      exact leastBurn_closed xs (b 1, b 3) k hkn a hcan
    · have hkeq : k = n := by omega
      subst hkeq
      have hnot : ¬ (n < n) := Nat.lt_irrefl n
      have hget : (xs ++ [cfg])[n] = cfg := by simp [n]
      have hlm : (if n = 0 then (true, true) else (Bstar (n - 1) 0, Bstar (n - 1) 2)) =
          (F (b 1, b 3)).1 := by
        by_cases hn0 : n = 0
        · rw [if_pos hn0]
          have hxl : xs.length = 0 := hn0
          simp [F, prefixResp, hxl]
        · rw [if_neg hn0]
          have hlt : n - 1 < n := by omega
          have hxl : xs.length ≠ 0 := hn0
          change (Bstar (n - 1) 0, Bstar (n - 1) 2) =
            (if xs.length = 0 then ((true, true), true) else _).1
          rw [if_neg hxl]
          simp [Bstar, hlt, n]
      have hrk : (if n + 1 = (xs ++ [cfg]).length then rm
          else (Bstar (n + 1) 1, Bstar (n + 1) 3)) = rm := by simp [hlen]
      have hbn : Bstar n = b := by funext a'; simp [Bstar]
      rw [hget, hlm, hrk, hbn] at hcan
      simp only [Bstar, hnot, ↓reduceIte]
      exact leastSlab_closed (prefixResp_mono xs) cfg rm a hcan
  have hleast_eq : ∀ k, k < n + 1 → ∀ a, leastBurn (xs ++ [cfg]) rm k a = Bstar k a := by
    intro k hk a
    apply Bool.eq_iff_iff.mpr
    refine ⟨leastBurn_le hBstar_closed, fun hBs => ?_⟩
    simp only [leastBurn, decide_eq_true_eq]
    intro B hB
    have hlen : (xs ++ [cfg]).length = n + 1 := by simp [n]
    have hB_pre : IsPrefixClosed xs (B n 1, B n 3) B := by
      intro j hj a' hcan
      apply hB j (by omega) a'
      have hget : (xs ++ [cfg])[j] = xs[j] := List.getElem_append_left hj
      have hne : j + 1 ≠ (xs ++ [cfg]).length := by omega
      rw [hget]
      simp only [hne, ↓reduceIte]
      by_cases hj1 : j + 1 = n
      · rw [if_pos hj1] at hcan
        simpa [hj1, n] using hcan
      · rw [if_neg hj1] at hcan
        exact hcan
    have hB_slab : IsSlabClosed F cfg rm (B n) := by
      intro a' hcan
      have hget : (xs ++ [cfg])[n] = cfg := by simp [n]
      have hlm_le : maskLe (F (B n 1, B n 3)).1
          (if n = 0 then (true, true) else (B (n - 1) 0, B (n - 1) 2)) := by
        by_cases hn0 : n = 0
        · simp [hn0, maskLe]
        · have hxl : xs.length ≠ 0 := hn0
          simp only [F, prefixResp, hn0, hxl, ↓reduceIte, maskLe]
          exact ⟨leastBurn_le hB_pre, leastBurn_le hB_pre⟩
      have hcan' := canBurn_mono cfg hlm_le ⟨id, id⟩ (fun _ => id) a' hcan
      have hstep := hB n (by omega) a'
      simp only [hget, hlen, ↓reduceIte] at hstep
      exact hstep hcan'
    have hb_le : maskLe (b 1, b 3) (B n 1, B n 3) :=
      ⟨leastSlab_le hB_slab, leastSlab_le hB_slab⟩
    by_cases hkn : k < n
    · simp only [Bstar, hkn, ↓reduceIte] at hBs
      exact leastBurn_le hB_pre (leastBurn_mono xs hb_le hBs)
    · have hkeq : k = n := by omega
      subst hkeq
      simp only [Bstar, Nat.lt_irrefl, ↓reduceIte] at hBs
      exact leastSlab_le hB_slab hBs
  have hlen : (xs ++ [cfg]).length = n + 1 := by simp [n]
  have hne0 : (xs ++ [cfg]).length ≠ 0 := by omega
  have hsub : (xs ++ [cfg]).length - 1 = n := by omega
  have hBn : ∀ a, leastBurn (xs ++ [cfg]) rm n a = b a := by
    intro a
    rw [hleast_eq n (by omega) a]
    simp [Bstar]
  simp only [prefixResp, hne0, ↓reduceIte, hsub, slabStep, hBn 0, hBn 2]
  refine Prod.ext rfl ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, hlen]
  constructor
  · intro hall
    have hb_all : ∀ a, b a = true := fun a => hBn a ▸ hall n (by omega) a
    refine ⟨?_, ⟨⟨⟨hb_all 0, hb_all 1⟩, hb_all 2⟩, hb_all 3⟩⟩
    by_cases hn0 : n = 0
    · have hxl : xs.length = 0 := hn0
      simp [F, prefixResp, hxl]
    · have hxl : xs.length ≠ 0 := hn0
      change (if xs.length = 0 then ((true, true), true) else _).2 = true
      rw [if_neg hxl, decide_eq_true_eq]
      intro k hkn a
      have hk1 : k < n + 1 := by omega
      have h1 := hall k hk1 a
      rw [hleast_eq k hk1 a] at h1
      change (if k < n then _ else _) = true at h1
      rwa [if_pos hkn] at h1
  · rintro ⟨hf, ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩⟩ k hk a
    rw [hleast_eq k hk a]
    by_cases hkn : k < n
    · have hn0 : xs.length ≠ 0 := by omega
      simp only [F, prefixResp, hn0, ↓reduceIte, decide_eq_true_eq] at hf
      simp only [Bstar, hkn, ↓reduceIte]
      exact hf k hkn a
    · simp only [Bstar, hkn, ↓reduceIte]
      fin_cases a
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3

private noncomputable def foldResp (xs : List SlabCfg) : Resp :=
  xs.foldl slabStep (fun _ => ((true, true), true))

private lemma prefixResp_eq_foldResp (xs : List SlabCfg) : prefixResp xs = foldResp xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs cfg ih =>
    simp only [prefixResp_append_singleton, ih, foldResp, List.foldl_append, List.foldl_cons,
      List.foldl_nil]

private def cfgEquiv (L R : ℕ) :
    {c : Vtx → ℕ // IsConfig (boxSet L R) c ∧ IsStable 3 (boxSet L R) c} ≃
      (Fin (L + R + 1) → SlabCfg) where
  toFun c k a :=
    ⟨c.1 (-(L : ℤ) + (k.val : ℤ), a),
      c.2.2 (-(L : ℤ) + (k.val : ℤ), a) (mem_boxSet.mpr ⟨by dsimp; omega, by dsimp; omega⟩)⟩
  invFun f :=
    ⟨fun v =>
      if hv : -(L : ℤ) ≤ Prod.fst v ∧ Prod.fst v ≤ (R : ℤ) then
        (f ⟨(Prod.fst v + (L : ℤ)).toNat, by omega⟩ (Prod.snd v)).val
      else 0,
      fun v hv => dif_neg (fun h => hv (mem_boxSet.mpr h)),
      fun v hv => by
        dsimp only
        rw [dif_pos (mem_boxSet.mp hv)]
        exact (f _ _).isLt⟩
  left_inv := by
    rintro ⟨c, hcfg, _⟩
    apply Subtype.ext
    funext ⟨x, a⟩
    dsimp only
    by_cases hv : -(L : ℤ) ≤ x ∧ x ≤ (R : ℤ)
    · rw [dif_pos hv]
      have hxk : -(L : ℤ) + (((x + (L : ℤ)).toNat : ℕ) : ℤ) = x := by omega
      simp only [hxk]
    · rw [dif_neg hv]
      have hnot : ((x, a) : Vtx) ∉ boxSet L R := by rw [mem_boxSet]; exact hv
      exact (hcfg (x, a) hnot).symm
  right_inv := by
    intro f
    funext ⟨k, hk⟩ a
    apply Fin.ext
    dsimp only
    have hv : -(L : ℤ) ≤ -(L : ℤ) + (k : ℤ) ∧ -(L : ℤ) + (k : ℤ) ≤ (R : ℤ) :=
      ⟨by omega, by omega⟩
    rw [dif_pos hv]
    have hk_eq : (-(L : ℤ) + (k : ℤ) + (L : ℤ)).toNat = k := by omega
    simp only [hk_eq]

private lemma isAllowed_iff_foldResp (L R : ℕ)
    (c : {c : Vtx → ℕ // IsConfig (boxSet L R) c ∧ IsStable 3 (boxSet L R) c}) :
    IsAllowed (boxSet L R) c.1 ↔
      (foldResp (List.ofFn (cfgEquiv L R c)) (true, true)).2 = true := by
  let N := L + R + 1
  let f := cfgEquiv L R c
  let xs := List.ofFn f
  have hlen : xs.length = N := List.length_ofFn
  have hne : xs.length ≠ 0 := by omega
  rw [← prefixResp_eq_foldResp]
  unfold prefixResp
  rw [if_neg hne]
  dsimp only
  rw [decide_eq_true_eq]
  have hcnt_eq : ∀ (U : Finset Vtx), U ⊆ boxSet L R →
      let B : ℕ → Fin 4 → Bool := fun k a => decide ((-(L : ℤ) + (k : ℤ), a) ∉ U)
      ∀ (k : ℕ) (hk : k < N) (a : Fin 4),
        let lm : Mask2 := if k = 0 then (true, true) else (B (k - 1) 0, B (k - 1) 2)
        let rk : Mask2 := if k + 1 = N then (true, true) else (B (k + 1) 1, B (k + 1) 3)
        (intNbrs U (-(L : ℤ) + (k : ℤ), a)).card + burntCnt lm rk (B k) a = 3 := by
    intro U hUS B k hk a lm rk
    let x : ℤ := -(L : ℤ) + (k : ℤ)
    have hthird :
        (if thirdNbr (x, a) ∈ U then 1 else 0) + (if extBit lm rk a then 1 else 0) = 1 := by
      fin_cases a
      · simp only [thirdNbr, extBit]
        by_cases hk1 : k + 1 = N
        · have hnot : ((x + 1, (1 : Fin 4)) : Vtx) ∉ U := fun h => by
            have := mem_boxSet.mp (hUS h); simp [x] at this; omega
          simp [rk, hk1, hnot]
        · have hx1 : -(L : ℤ) + ((k + 1 : ℕ) : ℤ) = x + 1 := by push_cast; ring
          simp only [rk, hk1, ↓reduceIte, B, hx1]
          by_cases hm : ((x + 1, (1 : Fin 4)) : Vtx) ∈ U <;> simp [hm]
      · simp only [thirdNbr, extBit]
        by_cases hk0 : k = 0
        · have hnot : ((x - 1, (0 : Fin 4)) : Vtx) ∉ U := fun h => by
            have := mem_boxSet.mp (hUS h); simp [x] at this; omega
          simp [lm, hk0, hnot]
        · have hx1 : -(L : ℤ) + ((k - 1 : ℕ) : ℤ) = x - 1 := by omega
          simp only [lm, hk0, ↓reduceIte, B, hx1]
          by_cases hm : ((x - 1, (0 : Fin 4)) : Vtx) ∈ U <;> simp [hm]
      · simp only [thirdNbr, extBit]
        by_cases hk1 : k + 1 = N
        · have hnot : ((x + 1, (3 : Fin 4)) : Vtx) ∉ U := fun h => by
            have := mem_boxSet.mp (hUS h); simp [x] at this; omega
          simp [rk, hk1, hnot]
        · have hx1 : -(L : ℤ) + ((k + 1 : ℕ) : ℤ) = x + 1 := by push_cast; ring
          simp only [rk, hk1, ↓reduceIte, B, hx1]
          by_cases hm : ((x + 1, (3 : Fin 4)) : Vtx) ∈ U <;> simp [hm]
      · simp only [thirdNbr, extBit]
        by_cases hk0 : k = 0
        · have hnot : ((x - 1, (2 : Fin 4)) : Vtx) ∉ U := fun h => by
            have := mem_boxSet.mp (hUS h); simp [x] at this; omega
          simp [lm, hk0, hnot]
        · have hx1 : -(L : ℤ) + ((k - 1 : ℕ) : ℤ) = x - 1 := by omega
          simp only [lm, hk0, ↓reduceIte, B, hx1]
          by_cases hm : ((x - 1, (2 : Fin 4)) : Vtx) ∈ U <;> simp [hm]
    have hcard : (intNbrs U (x, a)).card =
        (if (x, a + 1) ∈ U then 1 else 0) + (if (x, a - 1) ∈ U then 1 else 0) +
          (if thirdNbr (x, a) ∈ U then 1 else 0) := by
      have hsub : ∀ (p q r : Vtx), p ∉ ({q, r} : Finset Vtx) → q ≠ r →
          (({p, q, r} : Finset Vtx).filter (· ∈ U)).card =
            (if p ∈ U then 1 else 0) + (if q ∈ U then 1 else 0) + (if r ∈ U then 1 else 0) := by
        intro p q r hp hqr
        rw [Finset.card_filter, Finset.sum_insert hp, Finset.sum_pair hqr]
        ring
      fin_cases a
      · exact hsub (x, 1) (x, 3) (x + 1, 1) (by simp) (by simp)
      · exact hsub (x, 2) (x, 0) (x - 1, 0) (by simp) (by simp; omega)
      · exact hsub (x, 3) (x, 1) (x + 1, 3) (by simp) (by simp)
      · exact hsub (x, 0) (x, 2) (x - 1, 2) (by simp) (by simp; omega)
    have h1 : (if (x, a + 1) ∈ U then 1 else 0) + (if B k (a + 1) then 1 else 0) = 1 := by
      by_cases hm : ((x, a + 1) : Vtx) ∈ U <;> simp [B, x, hm]
    have h2 : (if (x, a - 1) ∈ U then 1 else 0) + (if B k (a - 1) then 1 else 0) = 1 := by
      by_cases hm : ((x, a - 1) : Vtx) ∈ U <;> simp [B, x, hm]
    change (intNbrs U (x, a)).card + burntCnt lm rk (B k) a = 3
    rw [hcard]
    simp only [burntCnt]
    omega
  constructor
  · intro hall
    let U : Finset Vtx := (boxSet L R).filter fun v =>
      leastBurn xs (true, true) (v.1 + (L : ℤ)).toNat v.2 = false
    have hUsub : U ⊆ boxSet L R := Finset.filter_subset _ _
    have hBU : ∀ (k : ℕ) (hk : k < N) (a : Fin 4),
        decide ((-(L : ℤ) + (k : ℤ), a) ∉ U) = leastBurn xs (true, true) k a := by
      intro k hk a
      have hmemS : ((-(L : ℤ) + (k : ℤ), a) : Vtx) ∈ boxSet L R :=
        mem_boxSet.mpr ⟨by omega, by omega⟩
      have hto : (-(L : ℤ) + (k : ℤ) + (L : ℤ)).toNat = k := by omega
      simp only [U, Finset.mem_filter, hmemS, true_and, hto]
      cases leastBurn xs (true, true) k a <;> simp
    by_cases hUne : U.Nonempty
    · rcases hall U hUsub hUne with ⟨⟨x, a⟩, huU, hdeg⟩
      have hx : -(L : ℤ) ≤ x ∧ x ≤ (R : ℤ) := mem_boxSet.mp (hUsub huU)
      let k : ℕ := (x + (L : ℤ)).toNat
      have hk : k < N := by omega
      have hxk : -(L : ℤ) + (k : ℤ) = x := by omega
      have hfalse : leastBurn xs (true, true) k a = false := (Finset.mem_filter.mp huU).2
      have hsum := hcnt_eq U hUsub k hk a
      have hlm_eq : (if k = 0 then (true, true)
            else (decide ((-(L : ℤ) + ((k - 1 : ℕ) : ℤ), 0) ∉ U),
              decide ((-(L : ℤ) + ((k - 1 : ℕ) : ℤ), 2) ∉ U))) =
          (if k = 0 then (true, true)
            else (leastBurn xs (true, true) (k - 1) 0,
              leastBurn xs (true, true) (k - 1) 2)) := by
        by_cases hk0 : k = 0
        · simp [hk0]
        · simp [hk0, hBU (k - 1) (by omega)]
      have hrk_eq : (if k + 1 = N then (true, true)
            else (decide ((-(L : ℤ) + ((k + 1 : ℕ) : ℤ), 1) ∉ U),
              decide ((-(L : ℤ) + ((k + 1 : ℕ) : ℤ), 3) ∉ U))) =
          (if k + 1 = xs.length then (true, true)
            else (leastBurn xs (true, true) (k + 1) 1,
              leastBurn xs (true, true) (k + 1) 3)) := by
        rw [hlen]
        by_cases hk1 : k + 1 = N
        · rw [if_pos hk1, if_pos hk1]
        · rw [if_neg hk1, if_neg hk1, hBU (k + 1) (by omega) 1, hBU (k + 1) (by omega) 3]
      have hBk_eq : (fun b : Fin 4 => decide ((-(L : ℤ) + (k : ℤ), b) ∉ U)) =
          leastBurn xs (true, true) k := funext (hBU k hk)
      have hk_xs : k < xs.length := by omega
      have hxs_val : (xs[k] a).val = c.1 (x, a) := by
        have hget : xs[k] = f ⟨k, hk⟩ := List.getElem_ofFn hk_xs
        rw [hget]
        simp only [f, cfgEquiv, Equiv.coe_fn_mk, hxk]
      have hcan : canBurn xs[k]
          (if k = 0 then (true, true)
            else (leastBurn xs (true, true) (k - 1) 0,
              leastBurn xs (true, true) (k - 1) 2))
          (if k + 1 = xs.length then (true, true)
            else (leastBurn xs (true, true) (k + 1) 1,
              leastBurn xs (true, true) (k + 1) 3))
          (leastBurn xs (true, true) k) a = true := by
        rw [canBurn_eq_true_iff, hxs_val]
        dsimp only at hsum
        rw [hlm_eq, hrk_eq, hBk_eq, hxk] at hsum
        omega
      have htrue := leastBurn_closed xs (true, true) k hk_xs a hcan
      rw [hfalse] at htrue
      cases htrue
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      intro k hk a
      have hnot : ((-(L : ℤ) + (k : ℤ), a) : Vtx) ∉ U := by simp [hUne]
      rw [← hBU k (hlen ▸ hk) a, decide_eq_true_eq]
      exact hnot
  · intro hall U hUS ⟨⟨x, a⟩, huU⟩
    by_contra hnone
    push Not at hnone
    let B : ℕ → Fin 4 → Bool := fun k b => decide ((-(L : ℤ) + (k : ℤ), b) ∉ U)
    have hBclosed : IsPrefixClosed xs (true, true) B := by
      intro k hk b hcan
      have hkN : k < N := hlen ▸ hk
      by_cases hmem : ((-(L : ℤ) + (k : ℤ), b) : Vtx) ∈ U
      · have hlt := hnone _ hmem
        have hsum := hcnt_eq U hUS k hkN b
        have hxs_val : (xs[k] b).val = c.1 (-(L : ℤ) + (k : ℤ), b) := by
          have hget : xs[k] = f ⟨k, hkN⟩ := List.getElem_ofFn hk
          rw [hget]
          rfl
        have hsum' : (intNbrs U (-(L : ℤ) + (k : ℤ), b)).card +
            burntCnt (if k = 0 then (true, true) else (B (k - 1) 0, B (k - 1) 2))
              (if k + 1 = N then (true, true) else (B (k + 1) 1, B (k + 1) 3)) (B k) b = 3 :=
          hsum
        have hc1 := (canBurn_eq_true_iff _ _ _ _ _).mp hcan
        rw [hxs_val, hlen] at hc1
        omega
      · simp [B, hmem]
    have hx : -(L : ℤ) ≤ x ∧ x ≤ (R : ℤ) := mem_boxSet.mp (hUS huU)
    let k : ℕ := (x + (L : ℤ)).toNat
    have hk : k < xs.length := by omega
    have hxk : -(L : ℤ) + (k : ℤ) = x := by omega
    have hBtrue := leastBurn_le hBclosed (hall k hk a)
    simp only [B, hxk, decide_eq_true_eq] at hBtrue
    exact hBtrue huU

/-! ## Section 5. Exact `7`-state reduction and closed-form state counts -/

private inductive LState : Type
  | sA | sB1 | sB2 | sC | sD | sE1 | sE2
  deriving DecidableEq

private instance : Fintype LState where
  elems := {.sA, .sB1, .sB2, .sC, .sD, .sE1, .sE2}
  complete s := by cases s <;> simp

private def repResp : LState → Resp
  | .sA => fun _ => ((true, true), true)
  | .sB1 => fun r => if r.1 then ((true, true), true) else ((false, true), false)
  | .sB2 => fun r => if r.2 then ((true, true), true) else ((true, false), false)
  | .sC => fun r => if r.1 && r.2 then ((true, true), true) else ((false, false), false)
  | .sD => fun r => if r.1 || r.2 then ((true, true), true) else ((false, false), false)
  | .sE1 => fun r => if r.2 then ((true, true), true) else ((false, false), false)
  | .sE2 => fun r => if r.1 then ((true, true), true) else ((false, false), false)

private def InCClass (F : Resp) : Prop :=
  F (false, false) = ((false, false), false) ∧
    (F (true, false)).1.2 = false ∧ (F (true, false)).2 = false ∧
    (F (false, true)).1.1 = false ∧ (F (false, true)).2 = false ∧
    F (true, true) = ((true, true), true)

private def MatchesState : Option LState → Resp → Prop
  | none, F => RespMono F ∧ (F (true, true)).2 = false
  | some .sC, F => InCClass F
  | some s, F => F = repResp s

private lemma matchesState_accept {o : Option LState} {F : Resp} (hm : MatchesState o F) :
    (F (true, true)).2 = true ↔ o.isSome = true := by
  cases o with
  | none => simp [hm.2]
  | some s =>
    cases s with
    | sC => simp [MatchesState] at hm; simp [hm.2.2.2.2.2]
    | sA | sB1 | sB2 | sD | sE1 | sE2 => simp [MatchesState] at hm; simp [hm, repResp]

private lemma slabStep_congr_inC {F : Resp} (hF : InCClass F) (cfg : SlabCfg) :
    slabStep F cfg = slabStep (repResp .sC) cfg := by
  rcases hF with ⟨h00, h10_2, h10_b, h01_1, h01_b, h11⟩
  have hclosed_iff : ∀ rm b, IsSlabClosed F cfg rm b ↔ IsSlabClosed (repResp .sC) cfg rm b := by
    intro rm b
    have heq : ∀ a : Fin 4, b a = false →
        extBit (F (b 1, b 3)).1 rm a = extBit (repResp .sC (b 1, b 3)).1 rm a := by
      intro a hba
      cases hb1 : b 1 <;> cases hb3 : b 3
      · simp [h00, repResp]
      · fin_cases a
        · rfl
        · simp [extBit, h01_1, repResp]
        · rfl
        · simp [hb3] at hba
      · fin_cases a
        · rfl
        · simp [hb1] at hba
        · rfl
        · simp [extBit, h10_2, repResp]
      · simp [h11, repResp]
    have hcb : ∀ a : Fin 4, b a = false →
        canBurn cfg (F (b 1, b 3)).1 rm b a = canBurn cfg (repResp .sC (b 1, b 3)).1 rm b a := by
      intro a hba
      simp [canBurn, burntCnt, heq a hba]
    refine ⟨fun h a ha => ?_, fun h a ha => ?_⟩
    · cases hba : b a
      · rw [← hcb a hba] at ha; exact hba ▸ h a ha
      · rfl
    · cases hba : b a
      · rw [hcb a hba] at ha; exact hba ▸ h a ha
      · rfl
  have hls : ∀ rm, leastSlab F cfg rm = leastSlab (repResp .sC) cfg rm := by
    intro rm; funext a; simp only [leastSlab, hclosed_iff]
  have h2 : ∀ r : Mask2, (F r).2 = (repResp .sC r).2 := by
    rintro ⟨r1, r2⟩
    cases r1 <;> cases r2 <;> simp [h00, h10_b, h01_b, h11, repResp]
  funext rm
  simp only [slabStep, hls rm, h2]

/-- Computable `4`-step monotone slab burner (reaches the least fixed point on `Fin 4 → Bool`). -/
private def iterStep (F : Resp) (cfg : SlabCfg) (rm : Mask2) (b : Fin 4 → Bool) (a : Fin 4) :
    Bool :=
  b a || canBurn cfg (F (b 1, b 3)).1 rm b a

private def compSlab (F : Resp) (cfg : SlabCfg) (rm : Mask2) : Fin 4 → Bool :=
  (iterStep F cfg rm)^[4] (fun _ => false)

private lemma compSlab_eq_leastSlab {F : Resp} (hF : RespMono F) (cfg : SlabCfg) (rm : Mask2) :
    compSlab F cfg rm = leastSlab F cfg rm := by
  let g := iterStep F cfg rm
  have hg_self : ∀ b a, b a = true → g b a = true := fun b a h => by simp [g, iterStep, h]
  have hg_le : ∀ n a, (g^[n] (fun _ => false)) a = true → leastSlab F cfg rm a = true := by
    intro n
    induction n with
    | zero => intro a h; cases h
    | succ n ih =>
      intro a h
      rw [Function.iterate_succ_apply'] at h
      simp only [g, iterStep, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih a h
      · refine leastSlab_closed hF cfg rm a ?_
        have hm : maskLe (g^[n] (fun _ => false) 1, g^[n] (fun _ => false) 3)
            (leastSlab F cfg rm 1, leastSlab F cfg rm 3) := ⟨ih 1, ih 3⟩
        exact canBurn_mono cfg (hF hm).1 ⟨id, id⟩ ih a h
  let cnt : (Fin 4 → Bool) → ℕ := fun b => (Finset.univ.filter fun a : Fin 4 => b a = true).card
  have hcnt_le : ∀ b, cnt b ≤ 4 := fun b =>
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have hfix : ∀ n, 4 ≤ cnt (g^[n] (fun _ => false)) + (4 - n) →
      (∀ k ≤ n, g^[k + 1] (fun _ => false) = g^[k] (fun _ => false) →
        IsSlabClosed F cfg rm (g^[n] (fun _ => false))) → True := fun _ _ _ => trivial
  let _ := hfix
  have hiter_fix : IsSlabClosed F cfg rm (g^[4] (fun _ => false)) := by
    by_contra hnot
    have hstep_ne : ∀ k ≤ 4, g^[k + 1] (fun _ => false) ≠ g^[k] (fun _ => false) := by
      intro k hk heq
      have hstay : ∀ m, g^[k + m] (fun _ => false) = g^[k] (fun _ => false) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply' g (k + m), ihm,
            ← Function.iterate_succ_apply' g k, heq]
      have h4 : g^[4] (fun _ => false) = g^[k] (fun _ => false) := by
        have := hstay (4 - k)
        rwa [show k + (4 - k) = 4 by omega] at this
      apply hnot
      rw [h4]
      intro a hcan
      have hga : g (g^[k] (fun _ => false)) a = true := by simp [g, iterStep, hcan]
      rw [← Function.iterate_succ_apply' g k, heq] at hga
      exact hga
    have hcnt_strict :
        ∀ k ≤ 4, cnt (g^[k] (fun _ => false)) < cnt (g^[k + 1] (fun _ => false)) := by
      intro k hk
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · have hne := hstep_ne k hk
        have hex : ∃ a, g^[k + 1] (fun _ => false) a ≠ g^[k] (fun _ => false) a := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨a, ha⟩
        refine ⟨a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases h1 : g^[k] (fun _ => false) a
          · cases h2 : g^[k + 1] (fun _ => false) a
            · exact absurd (h2.trans h1.symm) ha
            · rfl
          · have h2 : g^[k + 1] (fun _ => false) a = true := by
              rw [Function.iterate_succ_apply']; exact hg_self _ a h1
            exact absurd (h2.trans h1.symm) ha
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h1
          have h2 : g^[k + 1] (fun _ => false) a = true := by
            rw [Function.iterate_succ_apply']; exact hg_self _ a h1
          exact ha (h2.trans h1.symm)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [Function.iterate_succ_apply']
        exact hg_self _ a ha
    have h01 : 0 < cnt (g^[1] (fun _ => false)) := by simpa [cnt] using hcnt_strict 0 (by omega)
    have h12 : cnt (g^[1] (fun _ => false)) < cnt (g^[2] (fun _ => false)) :=
      hcnt_strict 1 (by omega)
    have h23 : cnt (g^[2] (fun _ => false)) < cnt (g^[3] (fun _ => false)) :=
      hcnt_strict 2 (by omega)
    have h34 : cnt (g^[3] (fun _ => false)) < cnt (g^[4] (fun _ => false)) :=
      hcnt_strict 3 (by omega)
    have h45 : cnt (g^[4] (fun _ => false)) < cnt (g^[5] (fun _ => false)) :=
      hcnt_strict 4 (by omega)
    have h5le : cnt (g^[5] (fun _ => false)) ≤ 4 := hcnt_le (g^[5] (fun _ => false))
    omega
  funext a
  apply Bool.eq_iff_iff.mpr
  exact ⟨hg_le 4 a, leastSlab_le hiter_fix⟩

private lemma repResp_mono (s : LState) : RespMono (repResp s) := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩
  cases s <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp_all [repResp, maskLe]

private def burnA (a b c d : ℕ) : Bool :=
  if Nat.max a c == 3 then
    if (a == 3) && (c == 3) then true
    else
      let x := if a == 3 then c else a
      if Nat.max b d == 0 then false
      else if Nat.ble 1 (Nat.min b d) then Nat.ble 1 x else Nat.ble 2 x
  else
    (Nat.max b d == 2) && Nat.ble 1 (Nat.min a c) &&
      ((Nat.min b d == 2) || ((Nat.min b d == 1) && (Nat.max a c == 2)) ||
        ((a == 2) && (c == 2)))

private def outSideA (b d x : ℕ) : Bool :=
  (Nat.max b d == 2) && ((x == 2) || ((b == 2) && (d == 2) && Nat.ble 1 x))

private def formA (a b c d : ℕ) : Option LState :=
  if burnA a b c d then some .sA
  else
    let ok1 := burnA (a + 1) b c d
    let ok2 := burnA a b (c + 1) d
    let ok3 := burnA (a + 1) b (c + 1) d
    if !ok3 then none
    else if ok1 && ok2 then some .sD
    else if ok1 then
      if outSideA b d c then some .sB1 else some .sE2
    else if ok2 then
      if outSideA b d a then some .sB2 else some .sE1
    else some .sC

private def formD (a b c d : ℕ) : Option LState :=
  if Nat.ble (Nat.max a c) 1 then none
  else if Nat.max b d == 2 then
    if (a == 2) && (c == 2) then some .sD
    else if (a == 1) && (c == 2) && Nat.ble 3 (b + d) then some .sE1
    else if (a == 2) && (c == 1) && Nat.ble 3 (b + d) then some .sE2
    else if Nat.ble 3 (b + d) || ((a + c == 3) && (b + d == 2)) then some .sC
    else none
  else if (a == 2) && (c == 2) && Nat.ble 1 (b + d) then some .sC
  else none

private def formE1 (a b c d : ℕ) : Option LState :=
  if d == 2 then formD a b c 2
  else if d == 1 then
    if (a == 2) && (c == 2) then (if b == 2 then some .sD else some .sC)
    else if (b == 2) && (a + c == 3) then some .sC
    else none
  else none

private def stepL (s : LState) (cfg : SlabCfg) : Option LState :=
  let a := (cfg 0).val
  let b := (cfg 1).val
  let c := (cfg 2).val
  let d := (cfg 3).val
  match s with
  | .sA => formA a b c d
  | .sB1 => if b == 0 then none else formA a (b - 1) c d
  | .sB2 => if d == 0 then none else formA a b c (d - 1)
  | .sC => if (b == 0) || (d == 0) then none else formA a (b - 1) c (d - 1)
  | .sD => formD a b c d
  | .sE1 => formE1 a b c d
  | .sE2 => formE1 a d c b

private def stepOpt (o : Option LState) (cfg : SlabCfg) : Option LState :=
  o.bind fun s => stepL s cfg

private def compStep (s : LState) (cfg : SlabCfg) (rm : Mask2) : Mask2 × Bool :=
  let b := compSlab (repResp s) cfg rm
  ((b 0, b 2), (repResp s (b 1, b 3)).2 && (b 0 && b 1 && b 2 && b 3))

private lemma compStep_eq_slabStep (s : LState) (cfg : SlabCfg) :
    compStep s cfg = slabStep (repResp s) cfg := by
  funext rm
  simp only [compStep, slabStep, compSlab_eq_leastSlab (repResp_mono s) cfg rm]

private def mkCfg (a b c d : Fin 3) : SlabCfg
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private lemma eq_mkCfg (cfg : SlabCfg) : cfg = mkCfg (cfg 0) (cfg 1) (cfg 2) (cfg 3) := by
  funext i; fin_cases i <;> rfl

private def checkMatch (s : LState) (a b c d : Fin 3) : Bool :=
  let cfg := mkCfg a b c d
  let F := compStep s cfg
  match stepL s cfg with
  | none => !(F (true, true)).2
  | some .sC =>
    (F (false, false) == ((false, false), false)) &&
      !(F (true, false)).1.2 && !(F (true, false)).2 &&
      !(F (false, true)).1.1 && !(F (false, true)).2 &&
      (F (true, true) == ((true, true), true))
  | some t =>
    (F (false, false) == repResp t (false, false)) &&
      (F (true, false) == repResp t (true, false)) &&
      (F (false, true) == repResp t (false, true)) &&
      (F (true, true) == repResp t (true, true))

private lemma checkMatch_sound (s : LState) (a b c d : Fin 3)
    (h : checkMatch s a b c d = true) :
    MatchesState (stepL s (mkCfg a b c d)) (slabStep (repResp s) (mkCfg a b c d)) := by
  let cfg := mkCfg a b c d
  rw [← compStep_eq_slabStep]
  simp only [checkMatch] at h
  cases hs : stepL s cfg with
  | none =>
    rw [hs] at h
    simp only [Bool.not_eq_true'] at h
    refine ⟨?_, h⟩
    rw [compStep_eq_slabStep]
    exact slabStep_mono (repResp_mono s) cfg
  | some t =>
    rw [hs] at h
    cases t with
    | sC =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    | sA | sB1 | sB2 | sD | sE1 | sE2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      funext ⟨r1, r2⟩
      cases r1 <;> cases r2
      · exact h.1.1.1
      · exact h.1.2
      · exact h.1.1.2
      · exact h.2

private lemma checkMatch_all (s : LState) (a b c d : Fin 3) : checkMatch s a b c d = true := by
  cases s <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

private lemma stepOpt_matches {o : Option LState} {F : Resp} (hm : MatchesState o F)
    (cfg : SlabCfg) : MatchesState (stepOpt o cfg) (slabStep F cfg) := by
  cases o with
  | none =>
    rcases hm with ⟨hmono, hfalse⟩
    refine ⟨slabStep_mono hmono cfg, ?_⟩
    simp only [slabStep]
    cases hq : (F (leastSlab F cfg (true, true) 1, leastSlab F cfg (true, true) 3)).2
    · simp
    · have := (hmono (r₂ := (true, true)) (by simp [maskLe])).2 hq
      rw [hfalse] at this; cases this
  | some s =>
    rw [eq_mkCfg cfg]
    have hsound := checkMatch_sound s (cfg 0) (cfg 1) (cfg 2) (cfg 3)
      (checkMatch_all s (cfg 0) (cfg 1) (cfg 2) (cfg 3))
    cases s with
    | sC =>
      rw [slabStep_congr_inC hm]
      exact hsound
    | sA | sB1 | sB2 | sD | sE1 | sE2 =>
      change F = repResp _ at hm
      rw [hm]
      exact hsound

private def foldState (xs : List SlabCfg) : Option LState :=
  xs.foldl stepOpt (some .sA)

private lemma foldState_matches (xs : List SlabCfg) :
    MatchesState (foldState xs) (foldResp xs) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs cfg ih =>
    simp only [foldState, foldResp, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact stepOpt_matches ih cfg

private lemma foldResp_accept_iff (xs : List SlabCfg) :
    (foldResp xs (true, true)).2 = true ↔ (foldState xs).isSome = true :=
  matchesState_accept (foldState_matches xs)

/-! ## Section 6. Exact transition matrices and closed-form counts `b(L, R)` and `a(L, R, 1)` -/

private def transCnt (P : SlabCfg → Bool) (s t : LState) : ℕ :=
  (Finset.univ.filter fun cfg : SlabCfg => P cfg && decide (stepL s cfg = some t)).card

private def pAll (_ : SlabCfg) : Bool := true
private def pRoot0 (cfg : SlabCfg) : Bool :=
  ((cfg 0).val == 2) && Nat.ble (cfg 1).val 1 && Nat.ble (cfg 3).val 1
private def pRoot1 (cfg : SlabCfg) : Bool :=
  Nat.ble (cfg 1).val 1

private def matM : LState → LState → ℕ
  | .sA, .sA => 12 | .sA, .sB1 => 6 | .sA, .sB2 => 6 | .sA, .sC => 14
  | .sA, .sD => 5 | .sA, .sE1 => 1 | .sA, .sE2 => 1
  | .sB1, .sA => 4 | .sB1, .sB1 => 2 | .sB1, .sB2 => 2 | .sB1, .sC => 10
  | .sB1, .sD => 4 | .sB1, .sE1 => 1 | .sB1, .sE2 => 1
  | .sB2, .sA => 4 | .sB2, .sB1 => 2 | .sB2, .sB2 => 2 | .sB2, .sC => 10
  | .sB2, .sD => 4 | .sB2, .sE1 => 1 | .sB2, .sE2 => 1
  | .sC, .sC => 7 | .sC, .sD => 3 | .sC, .sE1 => 1 | .sC, .sE2 => 1
  | .sC, _ => 0
  | .sD, .sC => 13 | .sD, .sD => 5 | .sD, .sE1 => 3 | .sD, .sE2 => 3
  | .sD, _ => 0
  | .sE1, .sC => 10 | .sE1, .sD => 4 | .sE1, .sE1 => 2 | .sE1, .sE2 => 2
  | .sE1, _ => 0
  | .sE2, .sC => 10 | .sE2, .sD => 4 | .sE2, .sE1 => 2 | .sE2, .sE2 => 2
  | .sE2, _ => 0

private def matT0 : LState → LState → ℕ
  | .sA, .sC => 4 | .sA, .sD => 3 | .sA, .sE2 => 1 | .sA, _ => 0
  | .sB1, .sC => 2 | .sB1, .sD => 1 | .sB1, _ => 0
  | .sB2, .sC => 2 | .sB2, .sD => 1 | .sB2, _ => 0
  | .sC, .sC => 1 | .sC, _ => 0
  | .sD, .sC => 3 | .sD, _ => 0
  | .sE1, .sC => 2 | .sE1, _ => 0
  | .sE2, .sC => 2 | .sE2, _ => 0

private def matT1 : LState → LState → ℕ
  | .sC, .sC => 3 | .sC, .sD => 1 | .sC, _ => 0
  | .sD, .sC => 7 | .sD, .sD => 2 | .sD, .sE1 => 1 | .sD, .sE2 => 1 | .sD, _ => 0
  | .sE2, .sC => 4 | .sE2, .sD => 1 | .sE2, _ => 0
  | _, _ => 0

private def slabTupleEquiv : (Fin 3 × Fin 3 × Fin 3 × Fin 3) ≃ SlabCfg where
  toFun q := mkCfg q.1 q.2.1 q.2.2.1 q.2.2.2
  invFun cfg := (cfg 0, cfg 1, cfg 2, cfg 3)
  left_inv _ := rfl
  right_inv cfg := (eq_mkCfg cfg).symm

private def bumpAcc (o : Option LState) (ac : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match o with
  | none => ac
  | some .sA => (ac.1 + 1, ac.2)
  | some .sB1 => (ac.1, ac.2.1 + 1, ac.2.2)
  | some .sB2 => (ac.1, ac.2.1, ac.2.2.1 + 1, ac.2.2.2)
  | some .sC => (ac.1, ac.2.1, ac.2.2.1, ac.2.2.2.1 + 1, ac.2.2.2.2)
  | some .sD => (ac.1, ac.2.1, ac.2.2.1, ac.2.2.2.1, ac.2.2.2.2.1 + 1, ac.2.2.2.2.2)
  | some .sE1 =>
    (ac.1, ac.2.1, ac.2.2.1, ac.2.2.2.1, ac.2.2.2.2.1,
      ac.2.2.2.2.2.1 + 1, ac.2.2.2.2.2.2)
  | some .sE2 =>
    (ac.1, ac.2.1, ac.2.2.1, ac.2.2.2.1, ac.2.2.2.2.1,
      ac.2.2.2.2.2.1, ac.2.2.2.2.2.2 + 1)

private def stepAcc (P : SlabCfg → Bool) (s : LState) (cfg : SlabCfg)
    (ac : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  if P cfg then bumpAcc (stepL s cfg) ac else ac

private def fin3List : List (Fin 3) := [0, 1, 2]

private def rowSum (P : SlabCfg → Bool) (s : LState) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  fin3List.foldl (fun ac a =>
    fin3List.foldl (fun ac b =>
      fin3List.foldl (fun ac c =>
        fin3List.foldl (fun ac d =>
          stepAcc P s (mkCfg a b c d) ac) ac) ac) ac)
    (0, 0, 0, 0, 0, 0, 0)

private def projState (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : LState → ℕ
  | .sA => q.1
  | .sB1 => q.2.1
  | .sB2 => q.2.2.1
  | .sC => q.2.2.2.1
  | .sD => q.2.2.2.2.1
  | .sE1 => q.2.2.2.2.2.1
  | .sE2 => q.2.2.2.2.2.2

private lemma projState_foldl_fin3
    (op : Fin 3 → (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (val : Fin 3 → ℕ) (t : LState)
    (hop : ∀ x ac, projState (op x ac) t = projState ac t + val x)
    (ac : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    projState (fin3List.foldl (fun q x => op x q) ac) t =
      projState ac t + ∑ x : Fin 3, val x := by
  simp only [fin3List, List.foldl_cons, List.foldl_nil, hop, Fin.sum_univ_three]
  ring

private lemma projState_stepAcc (P : SlabCfg → Bool) (s t : LState) (cfg : SlabCfg)
    (ac : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    projState (stepAcc P s cfg ac) t =
      projState ac t + if (P cfg && decide (stepL s cfg = some t)) = true then 1 else 0 := by
  simp only [stepAcc]
  cases P cfg
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    cases hs : stepL s cfg with
    | none => simp [bumpAcc]
    | some u => cases u <;> cases t <;> simp [bumpAcc, projState]

private lemma transCnt_eq_rowSum (P : SlabCfg → Bool) (s t : LState) :
    transCnt P s t = projState (rowSum P s) t := by
  let cell (cfg : SlabCfg) : ℕ := if (P cfg && decide (stepL s cfg = some t)) = true then 1 else 0
  have h1 : transCnt P s t = ∑ q : Fin 3 × Fin 3 × Fin 3 × Fin 3, cell (slabTupleEquiv q) := by
    rw [transCnt, Finset.card_filter]
    exact (Fintype.sum_equiv slabTupleEquiv _ _ fun _ => rfl).symm
  have h2 : ∑ q : Fin 3 × Fin 3 × Fin 3 × Fin 3, cell (slabTupleEquiv q) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, cell (mkCfg a b c d) := by
    simp only [Fintype.sum_prod_type, slabTupleEquiv]; rfl
  have hd : ∀ a b c ac,
      projState (fin3List.foldl (fun q d => stepAcc P s (mkCfg a b c d) q) ac) t =
        projState ac t + ∑ d : Fin 3, cell (mkCfg a b c d) := fun a b c =>
    projState_foldl_fin3 _ _ t (fun d => projState_stepAcc P s t (mkCfg a b c d))
  have hc : ∀ a b ac,
      projState (fin3List.foldl (fun q c =>
        fin3List.foldl (fun q d => stepAcc P s (mkCfg a b c d) q) q) ac) t =
        projState ac t + ∑ c : Fin 3, ∑ d : Fin 3, cell (mkCfg a b c d) := fun a b =>
    projState_foldl_fin3 _ _ t (hd a b)
  have hb : ∀ a ac,
      projState (fin3List.foldl (fun q b =>
        fin3List.foldl (fun q c =>
          fin3List.foldl (fun q d => stepAcc P s (mkCfg a b c d) q) q) q) ac) t =
        projState ac t + ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, cell (mkCfg a b c d) := fun a =>
    projState_foldl_fin3 _ _ t (hc a)
  have ha := projState_foldl_fin3 _ _ t hb (0, 0, 0, 0, 0, 0, 0)
  have h0 : projState (0, 0, 0, 0, 0, 0, 0) t = 0 := by cases t <;> rfl
  rw [h1, h2, rowSum, ha, h0, zero_add]

private lemma transCnt_pAll (s t : LState) : transCnt pAll s t = matM s t := by
  rw [transCnt_eq_rowSum]
  cases s
  · have h : rowSum pAll .sA = (12, 6, 6, 14, 5, 1, 1) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pAll .sB1 = (4, 2, 2, 10, 4, 1, 1) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pAll .sB2 = (4, 2, 2, 10, 4, 1, 1) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pAll .sC = (0, 0, 0, 7, 3, 1, 1) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pAll .sD = (0, 0, 0, 13, 5, 3, 3) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pAll .sE1 = (0, 0, 0, 10, 4, 2, 2) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pAll .sE2 = (0, 0, 0, 10, 4, 2, 2) := rfl
    rw [h]; cases t <;> rfl

private lemma transCnt_pRoot0 (s t : LState) : transCnt pRoot0 s t = matT0 s t := by
  rw [transCnt_eq_rowSum]
  cases s
  · have h : rowSum pRoot0 .sA = (0, 0, 0, 4, 3, 0, 1) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pRoot0 .sB1 = (0, 0, 0, 2, 1, 0, 0) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pRoot0 .sB2 = (0, 0, 0, 2, 1, 0, 0) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pRoot0 .sC = (0, 0, 0, 1, 0, 0, 0) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pRoot0 .sD = (0, 0, 0, 3, 0, 0, 0) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pRoot0 .sE1 = (0, 0, 0, 2, 0, 0, 0) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pRoot0 .sE2 = (0, 0, 0, 2, 0, 0, 0) := rfl
    rw [h]; cases t <;> rfl

private lemma transCnt_pRoot1_sub {s : LState} (hs : s = .sC ∨ s = .sD ∨ s = .sE2) (t : LState) :
    transCnt pRoot1 s t = matT1 s t := by
  rw [transCnt_eq_rowSum]
  rcases hs with rfl | rfl | rfl
  · have h : rowSum pRoot1 .sC = (0, 0, 0, 3, 1, 0, 0) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pRoot1 .sD = (0, 0, 0, 7, 2, 1, 1) := rfl
    rw [h]; cases t <;> rfl
  · have h : rowSum pRoot1 .sE2 = (0, 0, 0, 4, 1, 0, 0) := rfl
    rw [h]; cases t <;> rfl

private def seqStateCnt {n : ℕ} (Ps : Fin n → SlabCfg → Bool) (t : LState) : ℕ :=
  (Finset.univ.filter fun f : Fin n → SlabCfg =>
    (∀ i : Fin n, Ps i (f i) = true) ∧ foldState (List.ofFn f) = some t).card

private lemma seqStateCnt_zero (Ps : Fin 0 → SlabCfg → Bool) (t : LState) :
    seqStateCnt Ps t = if t = .sA then 1 else 0 := by
  simp only [seqStateCnt, List.ofFn_zero, foldState, List.foldl_nil, Option.some.injEq]
  by_cases ht : t = .sA
  · subst ht; simp
  · have : ¬ (.sA = t) := fun h => ht h.symm
    simp [ht, this]

private lemma seqStateCnt_succ {n : ℕ} (Ps : Fin (n + 1) → SlabCfg → Bool) (t : LState) :
    seqStateCnt Ps t =
      ∑ s : LState, seqStateCnt (fun i : Fin n => Ps i.castSucc) s *
        transCnt (Ps (Fin.last n)) s t := by
  let snocF (g : Fin n → SlabCfg) (cfg : SlabCfg) (i : Fin (n + 1)) : SlabCfg :=
    if h : i.val < n then g ⟨i.val, h⟩ else cfg
  let initF (f : Fin (n + 1) → SlabCfg) (i : Fin n) : SlabCfg := f i.castSucc
  have hsnoc_init : ∀ f : Fin (n + 1) → SlabCfg, snocF (initF f) (f (Fin.last n)) = f := by
    intro f; funext ⟨i, hi⟩
    by_cases h : i < n
    · simp [snocF, initF, h, Fin.castSucc]
    · have heq : i = n := by omega
      subst heq; simp [snocF, Fin.last]
  have hsnoc_cast : ∀ (g : Fin n → SlabCfg) (cfg : SlabCfg) (i : Fin n),
      snocF g cfg i.castSucc = g i := fun g cfg ⟨i, hi⟩ => by simp [snocF, hi]
  have hsnoc_last : ∀ (g : Fin n → SlabCfg) (cfg : SlabCfg),
      snocF g cfg (Fin.last n) = cfg := fun g cfg => by simp [snocF, Fin.last]
  have hofFn : ∀ (g : Fin n → SlabCfg) (cfg : SlabCfg),
      List.ofFn (snocF g cfg) = List.ofFn g ++ [cfg] := by
    intro g cfg
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      by_cases hin : i < n
      · rw [List.getElem_append_left (by simp [hin]), List.getElem_ofFn]
        simp [snocF, hin]
      · have hieq : i = n := by simp at hi1; omega
        subst hieq
        simp [snocF]
  have hpred : ∀ (g : Fin n → SlabCfg) (cfg : SlabCfg),
      ((∀ i : Fin (n + 1), Ps i (snocF g cfg i) = true) ∧
        foldState (List.ofFn (snocF g cfg)) = some t) ↔
      ∃ s : LState,
        ((∀ i : Fin n, Ps i.castSucc (g i) = true) ∧ foldState (List.ofFn g) = some s) ∧
        (Ps (Fin.last n) cfg = true ∧ stepL s cfg = some t) := by
    intro g cfg
    rw [hofFn]
    simp only [foldState, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.forall_fin_succ',
      hsnoc_cast, hsnoc_last]
    constructor
    · rintro ⟨⟨hg, hc⟩, hst⟩
      cases hfo : List.foldl stepOpt (some .sA) (List.ofFn g) with
      | none => rw [hfo] at hst; simp [stepOpt] at hst
      | some s =>
        rw [hfo] at hst
        exact ⟨s, ⟨hg, rfl⟩, hc, hst⟩
    · rintro ⟨s, ⟨hg, hfo⟩, hc, hst⟩
      rw [hfo]
      exact ⟨⟨hg, hc⟩, hst⟩
  let A (s : LState) := Finset.univ.filter fun g : Fin n → SlabCfg =>
    (∀ i : Fin n, Ps i.castSucc (g i) = true) ∧ foldState (List.ofFn g) = some s
  let B (s : LState) := Finset.univ.filter fun cfg : SlabCfg =>
    (Ps (Fin.last n) cfg && decide (stepL s cfg = some t)) = true
  have hcard : seqStateCnt Ps t =
      (Finset.univ.biUnion fun s : LState => A s ×ˢ B s).card := by
    rw [seqStateCnt]
    refine Finset.card_bij (fun f _ => (initF f, f (Fin.last n))) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [← hsnoc_init f] at hf
      rcases (hpred _ _).mp hf with ⟨s, hs1, hs2⟩
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩
      · simp [B, hs2.1, hs2.2]
    · intro f₁ _ f₂ _ heq
      rw [Prod.mk.injEq] at heq
      rw [← hsnoc_init f₁, ← hsnoc_init f₂, heq.1, heq.2]
    · intro ⟨g, cfg⟩ hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨s, _, hp⟩
      rcases Finset.mem_product.mp hp with ⟨hg, hc⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hg hc
      have hinit_eq : initF (snocF g cfg) = g := funext (hsnoc_cast g cfg)
      refine ⟨snocF g cfg, ?_, Prod.ext hinit_eq (hsnoc_last g cfg)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hpred g cfg).mpr ⟨s, hg, hc⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset LState)
      (fun s => A s ×ˢ B s) := by
    intro s₁ _ s₂ _ hne
    change Disjoint (A s₁ ×ˢ B s₁) (A s₂ ×ˢ B s₂)
    rw [Finset.disjoint_left]
    rintro ⟨g, cfg⟩ h1 h2
    have e1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.2
    have e2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2.2
    exact hne (Option.some.inj (e1.symm.trans e2))
  rw [hcard, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_product]
  rfl

private lemma sum_lstate (f : LState → ℕ) :
    ∑ s : LState, f s = f .sA + f .sB1 + f .sB2 + f .sC + f .sD + f .sE1 + f .sE2 := by
  have huniv : (Finset.univ : Finset LState) =
      {.sA, .sB1, .sB2, .sC, .sD, .sE1, .sE2} := by
    ext s; cases s <;> simp
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  ring

private def vecV (N : ℕ) : LState → ℕ
  | .sA => 192 * 16 ^ (N - 2)
  | .sB1 => 96 * 16 ^ (N - 2)
  | .sB2 => 96 * 16 ^ (N - 2)
  | .sC => (243 * N - 15) * 16 ^ (N - 2)
  | .sD => (99 * N - 15) * 16 ^ (N - 2)
  | .sE1 => (45 * N - 33) * 16 ^ (N - 2)
  | .sE2 => (45 * N - 33) * 16 ^ (N - 2)

private lemma allSeqCnt_one (t : LState) :
    seqStateCnt (fun _ : Fin 1 => pAll) t = matM .sA t := by
  rw [seqStateCnt_succ, sum_lstate]
  simp [seqStateCnt_zero, transCnt_pAll]

private lemma allSeqCnt_ge_two : ∀ {N : ℕ}, 2 ≤ N → ∀ t : LState,
    seqStateCnt (fun _ : Fin N => pAll) t = vecV N t := by
  intro N hN
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  induction m with
  | zero =>
    intro t
    rw [seqStateCnt_succ, sum_lstate]
    simp only [allSeqCnt_one, transCnt_pAll, vecV, Nat.sub_self, pow_zero]
    cases t <;> norm_num [matM]
  | succ m ih =>
    intro t
    have hstep := seqStateCnt_succ (fun _ : Fin ((m + 2) + 1) => pAll) t
    rw [hstep, sum_lstate]
    simp only [ih (by omega), transCnt_pAll]
    have hpow : 16 ^ (m + 1) = 16 * 16 ^ m := by rw [pow_succ]; ring
    have hsub1 : m + 2 - 2 = m := by omega
    have hsub2 : m + 2 + 1 - 2 = m + 1 := by omega
    have hC : 15 ≤ 243 * (m + 2) := by omega
    have hD : 15 ≤ 99 * (m + 2) := by omega
    have hE : 33 ≤ 45 * (m + 2) := by omega
    cases t <;> simp only [vecV, matM, hsub1, hsub2, hpow] <;> zify [hC, hD, hE,
      (show 15 ≤ 243 * (m + 2 + 1) by omega),
      (show 15 ≤ 99 * (m + 2 + 1) by omega),
      (show 33 ≤ 45 * (m + 2 + 1) by omega)] <;> ring

private lemma sum_vecV {N : ℕ} (hN : 2 ≤ N) :
    ∑ t : LState, vecV N t = 9 * (3 * N + 2) * 16 ^ (N - 1) := by
  have hpow : 16 ^ (N - 1) = 16 * 16 ^ (N - 2) := by
    have : N - 1 = (N - 2) + 1 := by omega
    rw [this, pow_succ]; ring
  rw [sum_lstate, hpow]
  simp only [vecV]
  zify [(show 15 ≤ 243 * N by omega), (show 15 ≤ 99 * N by omega),
    (show 33 ≤ 45 * N by omega)]
  ring

private lemma recurrentCount_boxSet {L R : ℕ} (hL : 2 ≤ L) :
    recurrentCount railGraph 3 (boxSet L R) = 9 * (3 * L + 3 * R + 5) * 16 ^ (L + R) := by
  let S := boxSet L R
  let N := L + R + 1
  have hN : 2 ≤ N := by omega
  let T : Set (Vtx → ℕ) := {c | IsConfig S c ∧ IsRecurrent railGraph 3 S c}
  let A : Finset (Fin N → SlabCfg) :=
    Finset.univ.filter fun f => (foldState (List.ofFn f)).isSome = true
  have hbij : T.ncard = A.card := by
    let e : A ≃ T :=
      { toFun := fun ⟨f, hf⟩ =>
          let c := (cfgEquiv L R).symm f
          ⟨c.1, c.2.1, (isRecurrent_iff_isAllowed L R c.2.1).mpr ⟨c.2.2,
            (isAllowed_iff_foldResp L R c).mpr
              (by
                rw [Equiv.apply_symm_apply, foldResp_accept_iff]
                exact (Finset.mem_filter.mp hf).2)⟩⟩
        invFun := fun ⟨c, hcfg, hrec⟩ =>
          let h := (isRecurrent_iff_isAllowed L R hcfg).mp hrec
          let cs : {c : Vtx → ℕ // IsConfig S c ∧ IsStable 3 S c} := ⟨c, hcfg, h.1⟩
          ⟨cfgEquiv L R cs, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (foldResp_accept_iff _).mp ((isAllowed_iff_foldResp L R cs).mp h.2)⟩⟩
        left_inv := fun ⟨f, _⟩ => by
          apply Subtype.ext; exact Equiv.apply_symm_apply _ f
        right_inv := fun ⟨c, hcfg, hrec⟩ => by
          apply Subtype.ext
          change ((cfgEquiv L R).symm (cfgEquiv L R
            ⟨c, hcfg, ((isRecurrent_iff_isAllowed L R hcfg).mp hrec).1⟩)).1 = c
          rw [Equiv.symm_apply_apply] }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hA_sum : A.card = ∑ t : LState, seqStateCnt (fun _ : Fin N => pAll) t := by
    have hunion : A = Finset.univ.biUnion fun t : LState =>
        Finset.univ.filter fun f : Fin N → SlabCfg =>
          (∀ i : Fin N, pAll (f i) = true) ∧ foldState (List.ofFn f) = some t := by
      ext f
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, pAll,
        implies_true]
      cases foldState (List.ofFn f) <;> simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset LState)
        (fun t => Finset.univ.filter fun f : Fin N → SlabCfg =>
          (∀ i : Fin N, pAll (f i) = true) ∧ foldState (List.ofFn f) = some t) := by
      intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f h1 h2
      have e1 := (Finset.mem_filter.mp h1).2.2
      have e2 := (Finset.mem_filter.mp h2).2.2
      exact hne (Option.some.inj (e1.symm.trans e2))
    rw [hunion, Finset.card_biUnion hdisj]
    rfl
  change T.ncard = _
  rw [hbij, hA_sum, Finset.sum_congr rfl (fun t _ => allSeqCnt_ge_two hN t), sum_vecV hN]
  have h1 : 3 * N + 2 = 3 * L + 3 * R + 5 := by omega
  have h2 : N - 1 = L + R := by omega
  rw [h1, h2]

private def pAval (L R : ℕ) (i : Fin (L + R + 1)) : SlabCfg → Bool :=
  if i.val = L then pRoot0
  else if i.val = L + 1 then pRoot1
  else pAll

private def rightWeight : LState → ℕ
  | .sA => 45
  | .sB1 => 24
  | .sB2 => 24
  | .sC => 12
  | .sD => 24
  | .sE1 => 18
  | .sE2 => 18

private lemma sum_matM_row (s : LState) : ∑ t : LState, matM s t = rightWeight s := by
  rw [sum_lstate]; cases s <;> norm_num [matM, rightWeight]

private lemma matM_eigen_sub {s : LState} (hs : s = .sC ∨ s = .sD ∨ s = .sE1 ∨ s = .sE2) :
    ∑ t : LState, matM s t * rightWeight t = 16 * rightWeight s := by
  rw [sum_lstate]
  rcases hs with rfl | rfl | rfl | rfl <;> norm_num [matM, rightWeight]

private lemma avalancheSeq_sum {L R : ℕ} (hL : 2 ≤ L) (hR : 2 ≤ R) :
    ∑ t : LState, seqStateCnt (pAval L R) t = 108 * (25 * L + 116) * 16 ^ (L + R - 3) := by
  have hpreL : ∀ t : LState,
      seqStateCnt (fun i : Fin L => pAval L R ⟨i.val, by omega⟩) t = vecV L t := by
    intro t
    have heq : (fun i : Fin L => pAval L R ⟨i.val, by omega⟩) = fun _ => pAll := by
      funext ⟨i, hi⟩
      have h1 : i ≠ L := by omega
      have h2 : i ≠ L + 1 := by omega
      simp [pAval, h1, h2]
    rw [heq]
    exact allSeqCnt_ge_two hL t
  have hw0 : ∀ t : LState,
      seqStateCnt (fun i : Fin (L + 1) => pAval L R ⟨i.val, by omega⟩) t =
        (match t with
          | .sC => 720 * L + 960
          | .sD => 768
          | .sE2 => 192
          | _ => 0) * 16 ^ (L - 2) := by
    intro t
    rw [seqStateCnt_succ, sum_lstate]
    have hlast : pAval L R ⟨L, by omega⟩ = pRoot0 := by simp [pAval]
    simp only [Fin.val_castSucc, Fin.val_last, hpreL, hlast, transCnt_pRoot0, vecV]
    have hC : 15 ≤ 243 * L := by omega
    have hD : 15 ≤ 99 * L := by omega
    have hE : 33 ≤ 45 * L := by omega
    cases t <;> simp only [matT0] <;> zify [hC, hD, hE] <;> ring
  have hw1 : ∀ t : LState,
      seqStateCnt (fun i : Fin (L + 2) => pAval L R ⟨i.val, by omega⟩) t =
        (match t with
          | .sC => 2160 * L + 9024
          | .sD => 720 * L + 2688
          | .sE1 => 768
          | .sE2 => 768
          | _ => 0) * 16 ^ (L - 2) := by
    intro t
    rw [seqStateCnt_succ, sum_lstate]
    have hlast : pAval L R ⟨L + 1, by omega⟩ = pRoot1 := by simp [pAval]
    simp only [Fin.val_castSucc, Fin.val_last, hw0, hlast, zero_mul, zero_add, add_zero,
      transCnt_pRoot1_sub (Or.inl rfl), transCnt_pRoot1_sub (Or.inr (Or.inl rfl)),
      transCnt_pRoot1_sub (Or.inr (Or.inr rfl))]
    cases t <;> simp only [matT1] <;> ring
  have htail : ∀ (k : ℕ) (hk : L + 2 + k ≤ L + R + 1),
      let w := seqStateCnt (fun i : Fin (L + 2 + k) => pAval L R ⟨i.val, by omega⟩)
      w .sA = 0 ∧ w .sB1 = 0 ∧ w .sB2 = 0 ∧
        ∑ s : LState, w s * rightWeight s =
          108 * (25 * L + 116) * 16 ^ (L - 1 + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp [hw1], by simp [hw1], by simp [hw1], ?_⟩
      have hpow : 16 ^ (L - 1) = 16 * 16 ^ (L - 2) := by
        have : L - 1 = (L - 2) + 1 := by omega
        rw [this, pow_succ]; ring
      simp only [Nat.add_zero, sum_lstate, hw1, rightWeight, hpow]
      ring
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨hA0, hB10, hB20, hsum⟩
      have hlast : pAval L R ⟨L + 2 + k, by omega⟩ = pAll := by
        have h1 : L + 2 + k ≠ L := by omega
        have h2 : L + 2 + k ≠ L + 1 := by omega
        simp [pAval, h1, h2]
      have hstep : ∀ t : LState,
          seqStateCnt (fun i : Fin (L + 2 + (k + 1)) => pAval L R ⟨i.val, by omega⟩) t =
            ∑ s : LState,
              seqStateCnt (fun i : Fin (L + 2 + k) => pAval L R ⟨i.val, by omega⟩) s *
                matM s t := by
        intro t
        change seqStateCnt (fun i : Fin ((L + 2 + k) + 1) => pAval L R ⟨i.val, by omega⟩) t = _
        rw [seqStateCnt_succ]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Fin.val_castSucc, Fin.val_last, hlast, transCnt_pAll]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstep, sum_lstate]; simp [hA0, hB10, hB20, matM]
      · rw [hstep, sum_lstate]; simp [hA0, hB10, hB20, matM]
      · rw [hstep, sum_lstate]; simp [hA0, hB10, hB20, matM]
      · simp_rw [hstep, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∑ s : LState,
            ∑ t : LState,
              seqStateCnt (fun i : Fin (L + 2 + k) => pAval L R ⟨i.val, by omega⟩) s *
                matM s t * rightWeight t =
            16 * ∑ s : LState,
              seqStateCnt (fun i : Fin (L + 2 + k) => pAval L R ⟨i.val, by omega⟩) s *
                rightWeight s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hfact : ∑ t : LState,
              seqStateCnt (fun i : Fin (L + 2 + k) => pAval L R ⟨i.val, by omega⟩) s *
                matM s t * rightWeight t =
              seqStateCnt (fun i : Fin (L + 2 + k) => pAval L R ⟨i.val, by omega⟩) s *
                ∑ t : LState, matM s t * rightWeight t := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
          rw [hfact]
          cases s with
          | sA => simp [hA0]
          | sB1 => simp [hB10]
          | sB2 => simp [hB20]
          | sC => rw [matM_eigen_sub (Or.inl rfl)]; ring
          | sD => rw [matM_eigen_sub (Or.inr (Or.inl rfl))]; ring
          | sE1 => rw [matM_eigen_sub (Or.inr (Or.inr (Or.inl rfl)))]; ring
          | sE2 => rw [matM_eigen_sub (Or.inr (Or.inr (Or.inr rfl)))]; ring
        rw [hinner, hsum]
        have hpow : 16 ^ (L - 1 + (k + 1)) = 16 * 16 ^ (L - 1 + k) := by
          rw [show L - 1 + (k + 1) = (L - 1 + k) + 1 by omega, pow_succ]; ring
        rw [hpow]; ring
  let k : ℕ := R - 2
  have hk_eq : (L + 2 + k) + 1 = L + R + 1 := by omega
  rcases htail k (by omega) with ⟨_, _, _, hwsum⟩
  have hcast : ∀ (M : ℕ) (hM : M = L + R + 1),
      ∑ t : LState, seqStateCnt (pAval L R) t =
        ∑ t : LState, seqStateCnt (fun i : Fin M => pAval L R ⟨i.val, by omega⟩) t := by
    rintro _ rfl; rfl
  rw [hcast ((L + 2 + k) + 1) hk_eq]
  have hlast : pAval L R ⟨L + 2 + k, by omega⟩ = pAll := by
    have h1 : L + 2 + k ≠ L := by omega
    have h2 : L + 2 + k ≠ L + 1 := by omega
    simp [pAval, h1, h2]
  simp_rw [seqStateCnt_succ, Fin.val_castSucc, Fin.val_last, hlast, transCnt_pAll]
  rw [Finset.sum_comm]
  have hrow : ∑ s : LState, ∑ t : LState,
      seqStateCnt (fun i : Fin (L + 2 + k) => pAval L R ⟨i.val, by omega⟩) s * matM s t =
      ∑ s : LState,
        seqStateCnt (fun i : Fin (L + 2 + k) => pAval L R ⟨i.val, by omega⟩) s *
          rightWeight s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, sum_matM_row]
  rw [hrow, hwsum, show L - 1 + k = L + R - 3 by omega]

private lemma avalancheCount_boxSet {L R : ℕ} (hL : 2 ≤ L) (hR : 2 ≤ R) :
    avalancheCount railGraph 3 (boxSet L R) rootVtx 1 =
      108 * (25 * L + 116) * 16 ^ (L + R - 3) := by
  let S := boxSet L R
  let N := L + R + 1
  let T : Set (Vtx → ℕ) :=
    {c | IsConfig S c ∧ IsRecurrent railGraph 3 S c ∧ HasAvalancheSize railGraph 3 S rootVtx c 1}
  let A : Finset (Fin N → SlabCfg) :=
    Finset.univ.filter fun f =>
      (∀ i : Fin N, pAval L R i (f i) = true) ∧ (foldState (List.ofFn f)).isSome = true
  have hpAval_iff : ∀ c : {c : Vtx → ℕ // IsConfig S c ∧ IsStable 3 S c},
      (∀ i : Fin N, pAval L R i (cfgEquiv L R c i) = true) ↔
        c.1 (0, 0) = 2 ∧ c.1 (0, 1) ≤ 1 ∧ c.1 (0, 3) ≤ 1 ∧ c.1 (1, 1) ≤ 1 := by
    intro c
    have hx0 : -(L : ℤ) + (L : ℤ) = 0 := by omega
    have hx1 : -(L : ℤ) + ((L + 1 : ℕ) : ℤ) = 1 := by push_cast; omega
    constructor
    · intro hall
      have h0 := hall ⟨L, by omega⟩
      have h1 := hall ⟨L + 1, by omega⟩
      have hne : L + 1 ≠ L := by omega
      simp only [pAval, ↓reduceIte, hne, pRoot0, pRoot1, Bool.and_eq_true, beq_iff_eq,
        Nat.ble_eq, cfgEquiv, Equiv.coe_fn_mk, hx0, hx1] at h0 h1
      exact ⟨h0.1.1, h0.1.2, h0.2, h1⟩
    · rintro ⟨hc00, hc01, hc03, hc11⟩ ⟨i, hi⟩
      by_cases hi0 : i = L
      · subst hi0
        simp [pAval, pRoot0, Nat.ble_eq, cfgEquiv, hx0, hc00, hc01, hc03]
      · by_cases hi1 : i = L + 1
        · subst hi1
          simp [pAval, pRoot1, Nat.ble_eq, cfgEquiv, hc11]
        · simp [pAval, hi0, hi1, pAll]
  have hbij : T.ncard = A.card := by
    let e : A ≃ T :=
      { toFun := fun ⟨f, hf⟩ =>
          let c := (cfgEquiv L R).symm f
          let hf' := (Finset.mem_filter.mp hf).2
          have hcf : cfgEquiv L R c = f := Equiv.apply_symm_apply _ f
          ⟨c.1, c.2.1,
            (isRecurrent_iff_isAllowed L R c.2.1).mpr ⟨c.2.2,
              (isAllowed_iff_foldResp L R c).mpr
                (by rw [hcf]; exact (foldResp_accept_iff _).mpr hf'.2)⟩,
            (hasAvalancheSize_one_iff (by omega) c.2.2).mpr
              ((hpAval_iff c).mp (by rw [hcf]; exact hf'.1))⟩
        invFun := fun ⟨c, hcfg, hrec, hav⟩ =>
          let h := (isRecurrent_iff_isAllowed L R hcfg).mp hrec
          let cs : {c : Vtx → ℕ // IsConfig S c ∧ IsStable 3 S c} := ⟨c, hcfg, h.1⟩
          ⟨cfgEquiv L R cs, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hpAval_iff cs).mpr ((hasAvalancheSize_one_iff (by omega) h.1).mp hav),
            (foldResp_accept_iff _).mp ((isAllowed_iff_foldResp L R cs).mp h.2)⟩⟩
        left_inv := fun ⟨f, _⟩ => by
          apply Subtype.ext; exact Equiv.apply_symm_apply _ f
        right_inv := fun ⟨c, hcfg, hrec, _⟩ => by
          apply Subtype.ext
          change ((cfgEquiv L R).symm (cfgEquiv L R
            ⟨c, hcfg, ((isRecurrent_iff_isAllowed L R hcfg).mp hrec).1⟩)).1 = c
          rw [Equiv.symm_apply_apply] }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hA_sum : A.card = ∑ t : LState, seqStateCnt (pAval L R) t := by
    have hunion : A = Finset.univ.biUnion fun t : LState =>
        Finset.univ.filter fun f : Fin N → SlabCfg =>
          (∀ i : Fin N, pAval L R i (f i) = true) ∧ foldState (List.ofFn f) = some t := by
      ext f
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      cases foldState (List.ofFn f) <;> simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset LState)
        (fun t => Finset.univ.filter fun f : Fin N → SlabCfg =>
          (∀ i : Fin N, pAval L R i (f i) = true) ∧ foldState (List.ofFn f) = some t) := by
      intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f h1 h2
      have e1 := (Finset.mem_filter.mp h1).2.2
      have e2 := (Finset.mem_filter.mp h2).2.2
      exact hne (Option.some.inj (e1.symm.trans e2))
    rw [hunion, Finset.card_biUnion hdisj]
    rfl
  change T.ncard = _
  rw [hbij, hA_sum, avalancheSeq_sum hL hR]

private lemma avalancheProb_boxSet {L R : ℕ} (hL : 2 ≤ L) (hR : 2 ≤ R) :
    (avalancheCount railGraph 3 (boxSet L R) rootVtx 1 : ℝ) /
        (recurrentCount railGraph 3 (boxSet L R) : ℝ) =
      (75 * (L : ℝ) + 348) / (1024 * (3 * (L : ℝ) + 3 * (R : ℝ) + 5)) := by
  rw [avalancheCount_boxSet hL hR, recurrentCount_boxSet hL]
  have hpow : (16 : ℝ) ^ (L + R) = (16 : ℝ) ^ 3 * (16 : ℝ) ^ (L + R - 3) := by
    rw [← pow_add, show 3 + (L + R - 3) = L + R by omega]
  have hp_ne : (16 : ℝ) ^ (L + R - 3) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd_pos : (0 : ℝ) < 3 * (L : ℝ) + 3 * (R : ℝ) + 5 := by positivity
  push_cast
  rw [hpow]
  field_simp [hp_ne, hd_pos.ne']
  ring

/-! ## Section 7. Alternating rooted connected exhaustion and non-convergence of `p(1, k)` -/

private def altLR : ℕ → ℕ × ℕ
  | 0 => (2, 2)
  | k + 1 =>
    let p := altLR k
    if k % 2 = 0 then (4 * (p.2 + 1), p.2 + 1) else (p.1 + 1, 4 * (p.1 + 1))

private lemma altLR_step (k : ℕ) :
    (altLR k).1 < (altLR (k + 1)).1 ∧ (altLR k).2 < (altLR (k + 1)).2 ∧
      (altLR k).1 ≤ 4 * (altLR k).2 ∧ (altLR k).2 ≤ 4 * (altLR k).1 := by
  induction k with
  | zero => simp [altLR]
  | succ k ih =>
    rcases ih with ⟨_, _, h12, h21⟩
    by_cases hk : (k + 1) % 2 = 0
    · have hprev : ¬ (k % 2 = 0) := by omega
      have h12' : altLR (k + 1) = ((altLR k).1 + 1, 4 * ((altLR k).1 + 1)) := by
        simp only [altLR, if_neg hprev]
      have h34' : altLR (k + 1 + 1) = (4 * ((altLR (k + 1)).2 + 1), (altLR (k + 1)).2 + 1) := by
        simp only [altLR, if_pos hk]
      rw [h34', h12']
      dsimp only
      omega
    · have hprev : k % 2 = 0 := by omega
      have h12' : altLR (k + 1) = (4 * ((altLR k).2 + 1), (altLR k).2 + 1) := by
        simp only [altLR, if_pos hprev]
      have h34' : altLR (k + 1 + 1) = ((altLR (k + 1)).1 + 1, 4 * ((altLR (k + 1)).1 + 1)) := by
        simp only [altLR, if_neg hk]
      rw [h34', h12']
      dsimp only
      omega

private lemma altLR_ge (k : ℕ) : k + 2 ≤ (altLR k).1 ∧ k + 2 ≤ (altLR k).2 := by
  induction k with
  | zero => simp [altLR]
  | succ k ih =>
    rcases altLR_step k with ⟨h1, h2, _, _⟩
    omega

private noncomputable def altGamma (k : ℕ) : Finset Vtx :=
  boxSet (altLR k).1 (altLR k).2

private lemma altGamma_exhaustion : IsRootedExhaustion railGraph rootVtx altGamma := by
  refine ⟨?_, fun k => root_mem_boxSet _ _, fun k => boxSet_induce_connected _ _, ?_⟩
  · refine monotone_nat_of_le_succ fun k v hv => ?_
    rw [altGamma, mem_boxSet] at hv ⊢
    rcases altLR_step k with ⟨h1, h2, _, _⟩
    omega
  · rintro ⟨x, a⟩
    refine ⟨x.natAbs, ?_⟩
    rw [altGamma, mem_boxSet]
    rcases altLR_ge x.natAbs with ⟨h1, h2⟩
    have h1z : (x.natAbs : ℤ) ≤ ((altLR x.natAbs).1 : ℤ) := by
      exact_mod_cast (by omega : x.natAbs ≤ _)
    have h2z : (x.natAbs : ℤ) ≤ ((altLR x.natAbs).2 : ℤ) := by
      exact_mod_cast (by omega : x.natAbs ≤ _)
    constructor <;> cases abs_cases x <;> omega

private lemma avalancheProb_odd_ge (m : ℕ) :
    (1 : ℝ) / 64 ≤ avalancheProb railGraph 3 rootVtx altGamma 1 (2 * m + 1) := by
  rcases altLR_ge (2 * m + 1) with ⟨hL, hR⟩
  have hrel : (altLR (2 * m + 1)).1 = 4 * (altLR (2 * m + 1)).2 := by
    have hev : (2 * m) % 2 = 0 := by omega
    simp [altLR, hev]
  rw [avalancheProb, altGamma, avalancheProb_boxSet (by omega) (by omega), hrel]
  push_cast
  have hRpos : (3 : ℝ) ≤ ((altLR (2 * m + 1)).2 : ℝ) := by exact_mod_cast (by omega : 3 ≤ _)
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

private lemma avalancheProb_even_le (m : ℕ) :
    avalancheProb railGraph 3 rootVtx altGamma 1 (2 * m + 2) ≤ (1 : ℝ) / 128 := by
  rcases altLR_ge (2 * m + 2) with ⟨hL, hR⟩
  have hrel : (altLR (2 * m + 2)).2 = 4 * (altLR (2 * m + 2)).1 := by
    simp [altLR]
  have hL13 : 13 ≤ (altLR (2 * m + 2)).1 := by
    have hev : (2 * m) % 2 = 0 := by omega
    have hprev := (altLR_ge (2 * m)).2
    have h1 : (altLR (2 * m + 1)).1 = 4 * ((altLR (2 * m)).2 + 1) := by simp [altLR, hev]
    have h2 : (altLR (2 * m + 2)).1 = (altLR (2 * m + 1)).1 + 1 := by simp [altLR]
    omega
  rw [avalancheProb, altGamma, avalancheProb_boxSet (by omega) (by omega), hrel]
  push_cast
  have hLreal : (13 : ℝ) ≤ ((altLR (2 * m + 2)).1 : ℝ) := by exact_mod_cast hL13
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem not_main : ¬ (type_of% @OMA.S_mo_76459.main) := by
  intro hmain
  let _ : railGraph.LocallyFinite := railLocallyFinite
  obtain ⟨p, hp⟩ := hmain Vtx railGraph 3 rootVtx altGamma
    railGraph_connected railGraph_regular railGraph_vertexTransitive altGamma_exhaustion 1
  have hodd_tend : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have heven_tend : Tendsto (fun m : ℕ => 2 * m + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hge : (1 : ℝ) / 64 ≤ p :=
    ge_of_tendsto' (hp.comp hodd_tend) avalancheProb_odd_ge
  have hle : p ≤ (1 : ℝ) / 128 :=
    le_of_tendsto' (hp.comp heven_tend) avalancheProb_even_le
  linarith

end Mo76459Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76459.main) :=
  Mo76459Disproof.not_main
