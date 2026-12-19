import OMAStatements.S_opg_high_girth_low_degree_4_chromatic_graphs

/-! A girth-five Brinkmann witness and a reduction to subquartic equality gadgets and girth-preserving completion. The finite-case work builds on the C7² reduction in #114711; the Brinkmann graph is the classical 21-vertex example. -/
namespace OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R2
open SimpleGraph

private def rows : List Nat := [8356,456,785,1570,3140,6153,12306,1081347,81926,163852,327704,655408,1310816,540737,401664,787072,1574144,1067520,54272,108544,200832]
private def adjacent (i j : Fin 21) : Bool := ((rows[i.val]!).testBit j.val)
private def brinkmann : SimpleGraph (Fin 21) where
  Adj i j := adjacent i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
private instance : DecidableRel brinkmann.Adj := fun i j => inferInstanceAs (Decidable (adjacent i j = true))

theorem regular : brinkmann.IsRegularOfDegree 4 := by
  intro v
  rw [← brinkmann.card_neighborFinset_eq_degree]
  fin_cases v <;> decide

private def search (remaining : List (Fin 21)) (history : List (Fin 21 × Fin 3)) : Bool :=
  match remaining with
  | [] => true
  | v :: tail => ([0,1,2] : List (Fin 3)).any fun color =>
    history.all (fun ⟨u,b⟩ => !(adjacent v u && color == b)) && search tail ((v,color)::history)

private theorem search_of_coloring (c : brinkmann.Coloring (Fin 3)) (remaining : List (Fin 21))
    (h : List (Fin 21 × Fin 3)) (consistent : ∀ t ∈ h, c t.1 = t.2) : search remaining h = true := by
  induction remaining generalizing h with
  | nil => rfl
  | cons v tail ih =>
    simp only [search,List.any_eq_true]
    refine ⟨c v, ?_, ?_⟩
    · have hcol : ∀ x : Fin 3, x ∈ ([0,1,2] : List (Fin 3)) := by decide
      exact hcol _
    rw [Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro t ht
      obtain ⟨u,b⟩ := t
      have eq := consistent (u,b) ht
      change (!(adjacent v u && (c v == b))) = true
      by_cases a : adjacent v u = true
      · have d : c v ≠ b := fun he => c.valid (show brinkmann.Adj v u from a) (he.trans eq.symm)
        simp [a,d]
      · simp_all
    · apply ih
      intro t ht
      rcases List.mem_cons.mp ht with e|e
      · subst t; rfl
      · exact consistent t e

private def order : List (Fin 21) := [0,2,4,5,11,3,9,10,17,1,6,7,12,20,8,16,13,14,18,15,19]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem no3 : ¬ brinkmann.Colorable 3 := by
  rintro ⟨c⟩
  have no : search order [] = false := by decide +kernel
  have ok := search_of_coloring c order [] (by simp)
  simp_all

private theorem color4 : brinkmann.Colorable 4 := by
  let c : Fin 21 → Fin 4 := ![0,1,1,0,0,1,2,2,0,2,3,2,0,1,2,3,2,0,1,0,1]
  have ok : ∀ u v : Fin 21, brinkmann.Adj u v → c u ≠ c v := by decide
  exact ⟨Coloring.mk c (fun {u v} huv => ok u v huv)⟩

theorem chromatic : brinkmann.chromaticNumber = 4 := by
  apply le_antisymm color4.chromaticNumber_le
  by_contra! hlt
  have hle : brinkmann.chromaticNumber ≤ (3 : ℕ∞) := by
    have hfin : brinkmann.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (by simp) color4.chromaticNumber_le
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hm] at hlt ⊢
    have bound : m < 4 := by exact_mod_cast hlt
    exact_mod_cast (show m ≤ 3 by omega)
  exact no3 (brinkmann.chromaticNumber_le_iff_colorable.mp hle)

set_option maxHeartbeats 0 in
private theorem no_tri : ∀ a b : Fin 21, brinkmann.Adj a b → ∀ c, brinkmann.Adj b c → ¬ brinkmann.Adj c a := by decide

set_option maxHeartbeats 0 in
private theorem short4 : ∀ a b : Fin 21, brinkmann.Adj a b → ∀ c, brinkmann.Adj b c → a ≠ c →
    ∀ d, brinkmann.Adj c d → brinkmann.Adj d a → b=d := by decide

theorem girth5 : (5 : ℕ∞) ≤ brinkmann.egirth := by
  apply le_egirth.mpr
  intro v w cyc
  suffices h : 5 ≤ w.length by exact_mod_cast h
  by_contra! lt
  have lo := cyc.three_le_length
  have adj (i : ℕ) (h : i < w.length) := w.adj_getVert_succ h
  have endv := w.getVert_length
  by_cases len : w.length = 3
  · have h0 := adj 0 (by omega)
    have h1 := adj 1 (by omega)
    have h2 := adj 2 (by omega)
    simpa [len] using (show False from (no_tri _ _ h0 _ h1) (by simpa [← len] using h2))
  · have len4 : w.length = 4 := by omega
    have diff (i j : ℕ) (hi : i < 4) (hj : j < 4) (ne : i ≠ j) : w.getVert i ≠ w.getVert j := by
      intro e
      exact ne (cyc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega) e)
    have last : brinkmann.Adj (w.getVert 3) (w.getVert 0) := by
      have h := adj 3 (by omega)
      have e : w.getVert 4 = w.getVert 0 := by rw [←len4]; simp
      exact e ▸ h
    exact diff 1 3 (by decide) (by decide) (by decide) (short4 _ _ (adj 0 (by omega)) _ (adj 1 (by omega))
      (diff 0 2 (by decide) (by decide) (by decide)) _ (adj 2 (by omega)) last)




open scoped Classical

/-- Adding an edge between terminals that receive the same color in every three-coloring
    forces exactly four colors. -/
theorem terminal_chromatic {V : Type} (G : SimpleGraph V) (x y : V) (different : x ≠ y)
    (three : G.Colorable 3) (same : ∀ c : G.Coloring (Fin 3), c x = c y) :
    (G ⊔ edge x y).Colorable 4 ∧ ¬ (G ⊔ edge x y).Colorable 3 := by
  classical
  constructor
  · obtain ⟨c⟩ := three
    let col : V → Fin 4 := fun v => if v=x then 3 else (c v).castSucc
    have top (v : V) : (c v).castSucc ≠ (3 : Fin 4) := by
      intro e
      have q := congrArg Fin.val e
      have h := (c v).isLt
      change (c v).val = 3 at q
      omega
    refine ⟨Coloring.mk col ?_⟩
    intro u v huv
    by_cases ux : u=x
    · have vx : v≠x := fun e => huv.ne (ux.trans e.symm)
      simpa [col,ux,vx] using (top v).symm
    by_cases vx : v=x
    · simpa [col,ux,vx] using top u
    change G.Adj u v ∨ (edge x y).Adj u v at huv
    rcases huv with old|new
    · simpa [col,ux,vx] using c.valid old
    · rcases (edge_adj _ _ _ _).mp new with ⟨(⟨h,_⟩|⟨_,h⟩),_⟩
      · exact (ux h).elim
      · exact (vx h).elim
  · rintro ⟨c⟩
    let old : G.Coloring (Fin 3) := Coloring.mk c (fun {_ _} h => c.valid (show (G ⊔ edge x y).Adj _ _ from Or.inl h))
    have eq := same old
    exact c.valid (show (G ⊔ edge x y).Adj x y from Or.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,different⟩)) eq

def H1 : Prop := ∀ g : ℕ, 6 ≤ g →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
      x ≠ y ∧ G.Colorable 3 ∧ (∀ c : G.Coloring (Fin 3), c x = c y) ∧
      (∀ v, Nat.card ((G ⊔ edge x y).neighborSet v) ≤ 4) ∧ (g : ℕ∞) ≤ (G ⊔ edge x y).egirth

def H2 : Prop := ∀ (g : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ v, Nat.card (G.neighborSet v) ≤ 4) → (g : ℕ∞) ≤ G.egirth → G.Colorable 4 →
    ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W) (_ : DecidableRel F.Adj),
      F.IsRegularOfDegree 4 ∧ (g : ℕ∞) ≤ F.egirth ∧ F.Colorable 4 ∧ Nonempty (G →g F)

private theorem eq_four {V : Type} (G : SimpleGraph V) (yes : G.Colorable 4) (no : ¬ G.Colorable 3) :
    G.chromaticNumber = 4 := by
  apply le_antisymm yes.chromaticNumber_le
  by_contra! hlt
  have hfin : G.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (by simp) yes.chromaticNumber_le
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [←hm] at hlt
  have h : m < 4 := by exact_mod_cast hlt
  apply no
  apply G.chromaticNumber_le_iff_colorable.mp
  rw [←hm]
  exact_mod_cast (show m ≤ 3 by omega)

set_option maxHeartbeats 1500000 in
theorem reduce (seeds : H1) (complete : H2) (g : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 4 ∧ G.chromaticNumber = 4 ∧ (g : ℕ∞) ≤ G.egirth := by
  classical
  by_cases small : g≤5
  · refine ⟨Fin 21,inferInstance,brinkmann,inferInstance,regular,chromatic, ?_⟩
    exact (by exact_mod_cast small : (g : ℕ∞) ≤ 5).trans girth5
  obtain ⟨V,inst,G,x,y,ne,yes,same,deg,girth⟩ := seeds g (by omega)
  letI := inst
  obtain ⟨yes4,no3⟩ := terminal_chromatic G x y ne yes same
  obtain ⟨W,instW,F,dec,reg,large,four,⟨m⟩⟩ := complete g V (G ⊔ edge x y) deg girth yes4
  exact ⟨W,instW,F,dec,reg,eq_four F four (fun h => no3 (Colorable.of_hom m h)),large⟩




theorem main : H1 → H2 → type_of% @OMA.S_opg_high_girth_low_degree_4_chromatic_graphs.main := reduce

end OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R2

