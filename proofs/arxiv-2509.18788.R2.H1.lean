import OMAReductions.R_arxiv_2509_18788_R2
import Mathlib

/-!
Arboreal-gas bunkbed inequality for every finite base forest.
The auxiliary theorem allows arbitrary nonnegative rung activities and a
common positive horizontal activity. Removing a nonterminal leaf multiplies
the gap by A = (1+lam)^2 + r*(1+2*lam), while updating the parent rung by
lam^2*r/A. Removing a terminal leaf multiplies the smaller gap by lam*(1+lam).
Induction on the number of base vertices proves the weighted assertion;
constant rung activity recovers the exact canonical statement.

Credits: Yuanhongde Wang, Open Math & TCS Problems,
arboreal-bunkbed-2509.18788/report.md, DOI 10.5281/zenodo.24922207,
https://github.com/zianyan233/mo-open-problems-notes, CC BY 4.0,
for the forest theorem, layer-cancellation argument, and pendant-path
elimination. This development formalizes these arguments with a weighted
leaf induction. Original conjecture: Ayyer, Linusson and Ravichandran;
canonical Lean statement: @tox5tox5.
-/

namespace Arboreal

open scoped BigOperators

def bunkbed {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Fin 2) :=
  SimpleGraph.fromRel fun x y =>
    (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.2 = y.2 ∧ G.Adj x.1 y.1)

noncomputable def edgeWeight {V : Type} (lam : ℝ) (z : V → ℝ) :
    Sym2 (V × Fin 2) → ℝ := by
  classical
  exact Sym2.lift ⟨fun x y => if x.1 = y.1 then z x.1 else lam, by
    intro x y
    by_cases h : x.1 = y.1
    · simp [h]
    · simp [h, Ne.symm h]⟩

@[simp] theorem edgeWeight_mk {V : Type} [DecidableEq V] (lam : ℝ) (z : V → ℝ)
    (x y : V × Fin 2) :
    edgeWeight lam z s(x, y) = if x.1 = y.1 then z x.1 else lam := by
  classical
  simp [edgeWeight]

def Conn {X : Type} (F : Finset (Sym2 X)) (x y : X) : Prop :=
  (SimpleGraph.fromEdgeSet (F : Set (Sym2 X))).Reachable x y

noncomputable def graphWeight {X : Type} [Fintype X] (H : SimpleGraph X)
    (w : Sym2 X → ℝ) (E : Finset (Sym2 X) → Prop) : ℝ := by
  classical
  exact ∑ F ∈ H.edgeFinset.powerset,
    if (SimpleGraph.fromEdgeSet (F : Set (Sym2 X))).IsAcyclic ∧ E F then
      ∏ e ∈ F, w e else 0

noncomputable def forestWeight {V : Type} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) (z : V → ℝ) (E : Finset (Sym2 (V × Fin 2)) → Prop) : ℝ :=
  graphWeight (bunkbed G) (edgeWeight lam z) E

noncomputable def gap {V : Type} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) (z : V → ℝ) (u v : V) : ℝ :=
  forestWeight G lam z (fun F => Conn F (u, 0) (v, 0)) -
    forestWeight G lam z (fun F => Conn F (u, 0) (v, 1))

def leafGraph {V : Type} (G : SimpleGraph V) (w : Option V) :
    SimpleGraph (Option V) :=
  G.map Option.some ⊔ SimpleGraph.edge none w

def leafFactor (lam r : ℝ) : ℝ := (1 + lam) ^ 2 + r * (1 + 2 * lam)

noncomputable def shiftedRungs {V : Type} [DecidableEq V] (lam : ℝ) (z : Option V → ℝ)
    (w : V) : V → ℝ :=
  Function.update (fun v => z (some v)) w
    (z (some w) + lam ^ 2 * z none / leafFactor lam (z none))

theorem edgeWeight_nonneg {V : Type} {lam : ℝ} (hlam : 0 ≤ lam)
    {z : V → ℝ} (hz : ∀ v, 0 ≤ z v) (e : Sym2 (V × Fin 2)) :
    0 ≤ edgeWeight lam z e := by
  classical
  induction e using Sym2.inductionOn with
  | hf x y => simp only [edgeWeight_mk]; split_ifs <;> first | exact hz _ | exact hlam

theorem leafFactor_pos {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    0 < leafFactor lam r := by
  dsimp [leafFactor]
  positivity

theorem shiftedRungs_nonneg {V : Type} [DecidableEq V] {lam : ℝ} (hlam : 0 < lam)
    {z : Option V → ℝ} (hz : ∀ v, 0 ≤ z v) (w v : V) :
    0 ≤ shiftedRungs lam z w v := by
  classical
  by_cases h : v = w
  · subst v
    simp only [shiftedRungs, Function.update_self]
    exact add_nonneg (hz _) (div_nonneg (mul_nonneg (sq_nonneg _) (hz _))
      (leafFactor_pos hlam (hz _)).le)
  · simp only [shiftedRungs, Function.update_of_ne h]
    exact hz _

end Arboreal

namespace Arboreal

open scoped BigOperators

def sym2Equiv {X Y : Type} (e : X ≃ Y) : Sym2 X ≃ Sym2 Y where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv s := by induction s using Sym2.inductionOn with
    | hf x y => simp
  right_inv s := by induction s using Sym2.inductionOn with
    | hf x y => simp

def forestMapIso {X Y : Type} (e : X ≃ Y) (F : Finset (Sym2 X)) :
    SimpleGraph.fromEdgeSet (F : Set (Sym2 X)) ≃g
      SimpleGraph.fromEdgeSet (F.map (sym2Equiv e).toEmbedding : Set (Sym2 Y)) where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change (s(e a, e b) ∈ F.map (sym2Equiv e).toEmbedding ∧ e a ≠ e b) ↔
      s(a, b) ∈ F ∧ a ≠ b
    exact and_congr (Finset.mem_map' (sym2Equiv e).toEmbedding (a := s(a, b)) (s := F))
      (not_congr e.injective.eq_iff)

theorem graphWeight_iso {X Y : Type} [Fintype X] [Fintype Y]
    {H : SimpleGraph X} {H' : SimpleGraph Y} (e : H ≃g H')
    (w : Sym2 X → ℝ) (w' : Sym2 Y → ℝ)
    (hw : ∀ s, w' (sym2Equiv e.toEquiv s) = w s)
    (E : Finset (Sym2 X) → Prop) (E' : Finset (Sym2 Y) → Prop)
    (hE : ∀ F, E F ↔ E' (F.map (sym2Equiv e.toEquiv).toEmbedding)) :
    graphWeight H w E = graphWeight H' w' E' := by
  classical
  unfold graphWeight
  refine Finset.sum_equiv (sym2Equiv e.toEquiv).finsetCongr ?_ ?_
  · intro F
    simp only [Finset.mem_powerset, Equiv.finsetCongr_apply]
    change (∀ s ∈ F, s ∈ H.edgeFinset) ↔
      (∀ s ∈ F.map (sym2Equiv e.toEquiv).toEmbedding, s ∈ H'.edgeFinset)
    simp only [Finset.forall_mem_map, SimpleGraph.mem_edgeFinset]
    exact forall_congr' fun s => imp_congr_right fun _ => e.map_mem_edgeSet_iff.symm
  · intro F _
    simp only [Equiv.finsetCongr_apply,
      ← (forestMapIso e.toEquiv F).isAcyclic_iff, ← hE F]
    split_ifs
    · simp only [Finset.prod_map, Equiv.coe_toEmbedding, hw]
    · rfl

theorem forestWeight_mono {V : Type} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 ≤ lam) {z : V → ℝ} (hz : ∀ v, 0 ≤ z v)
    {E E' : Finset (Sym2 (V × Fin 2)) → Prop} (h : ∀ F, E F → E' F) :
    forestWeight G lam z E ≤ forestWeight G lam z E' := by
  classical
  unfold forestWeight graphWeight
  refine Finset.sum_le_sum fun F _ => ?_
  have hw : 0 ≤ ∏ e ∈ F, edgeWeight lam z e :=
    Finset.prod_nonneg fun e _ => edgeWeight_nonneg hlam hz e
  by_cases ha : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).IsAcyclic
  · by_cases hE : E F
    · simp [ha, hE, h F hE]
    · simp only [ha, hE, and_false, if_false, true_and]
      split_ifs <;> positivity
  · simp [ha]

theorem gap_self_nonneg {V : Type} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 ≤ lam) {z : V → ℝ} (hz : ∀ v, 0 ≤ z v) (u : V) :
    0 ≤ gap G lam z u u := by
  unfold gap
  exact sub_nonneg.mpr (forestWeight_mono G hlam hz fun F _ => .refl _)

def flipLevel {V : Type} : Equiv.Perm (V × Fin 2) :=
  (Equiv.refl V).prodCongr (Equiv.swap 0 1)

def flipBunkbed {V : Type} (G : SimpleGraph V) : bunkbed G ≃g bunkbed G where
  toEquiv := flipLevel
  map_rel_iff' := by
    intro a b
    simp only [bunkbed, SimpleGraph.fromRel_adj, ne_eq, Equiv.apply_eq_iff_eq]
    simp [flipLevel]

theorem edgeWeight_flip {V : Type} (lam : ℝ) (z : V → ℝ)
    (e : Sym2 (V × Fin 2)) :
    edgeWeight lam z (sym2Equiv (flipLevel (V := V)) e) = edgeWeight lam z e := by
  classical
  induction e using Sym2.inductionOn with
  | hf x y => simp [sym2Equiv, edgeWeight_mk, flipLevel]

theorem forestWeight_flip {V : Type} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) (z : V → ℝ) (x y : V × Fin 2) :
    forestWeight G lam z (fun F => Conn F (flipLevel x) (flipLevel y)) =
      forestWeight G lam z (fun F => Conn F x y) := by
  symm
  apply graphWeight_iso (flipBunkbed G) _ _ (edgeWeight_flip lam z)
  intro F
  exact (SimpleGraph.Iso.reachable_iff (φ := forestMapIso flipLevel F)).symm

theorem forestWeight_conn_symm {V : Type} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) (z : V → ℝ) (x y : V × Fin 2) :
    forestWeight G lam z (fun F => Conn F x y) =
      forestWeight G lam z (fun F => Conn F y x) := by
  congr 1
  funext F
  exact propext SimpleGraph.reachable_comm

theorem gap_symm {V : Type} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) (z : V → ℝ) (u v : V) : gap G lam z u v = gap G lam z v u := by
  unfold gap
  congr 1
  · exact forestWeight_conn_symm G lam z _ _
  · rw [forestWeight_conn_symm G lam z (u, 0) (v, 1)]
    simpa [flipLevel] using forestWeight_flip G lam z (v, 0) (u, 1)

def baseLift {V W : Type} (e : V ≃ W) : (V × Fin 2) ≃ (W × Fin 2) :=
  e.prodCongr (Equiv.refl _)

def bunkbedComapIso {V W : Type} (e : V ≃ W) (G : SimpleGraph W) :
    bunkbed (G.comap e) ≃g bunkbed G where
  toEquiv := baseLift e
  map_rel_iff' := by
    rintro ⟨a, i⟩ ⟨b, j⟩
    simp [bunkbed, SimpleGraph.fromRel_adj, baseLift, e.injective.eq_iff]

theorem edgeWeight_baseLift {V W : Type} (e : V ≃ W) (lam : ℝ) (z : W → ℝ)
    (s : Sym2 (V × Fin 2)) :
    edgeWeight lam z (sym2Equiv (baseLift e) s) = edgeWeight lam (z ∘ e) s := by
  classical
  induction s using Sym2.inductionOn with
  | hf x y => simp [sym2Equiv, baseLift, e.injective.eq_iff]

theorem gap_comap {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W)
    (G : SimpleGraph W) (lam : ℝ) (z : W → ℝ) (u v : V) :
    gap (G.comap e) lam (z ∘ e) u v = gap G lam z (e u) (e v) := by
  unfold gap forestWeight
  congr 1 <;>
    apply graphWeight_iso (bunkbedComapIso e G) _ _ (edgeWeight_baseLift e lam z) <;>
    intro F <;>
    exact (SimpleGraph.Iso.reachable_iff (φ := forestMapIso (baseLift e) F)).symm

end Arboreal

namespace Arboreal

@[simp] theorem flipLevel_zero {V : Type} (w : V) : flipLevel (w, 0) = (w, 1) := by
  simp [flipLevel]

@[simp] theorem flipLevel_one {V : Type} (w : V) : flipLevel (w, 1) = (w, 0) := by
  simp [flipLevel]

@[simp] theorem sym2Equiv_flip_rung {V : Type} (w : V) :
    sym2Equiv (flipLevel (V := V)) s((w, 0), (w, 1)) = s((w, 0), (w, 1)) := by
  simp [sym2Equiv, Sym2.eq_swap]

def rungForestFlipIso {V : Type} (F : Finset (Sym2 (V × Fin 2))) (w : V) :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2))) ⊔
      SimpleGraph.edge (w, 0) (w, 1)) ≃g
    (SimpleGraph.fromEdgeSet
      (F.map (sym2Equiv (flipLevel (V := V))).toEmbedding : Set (Sym2 (V × Fin 2))) ⊔
      SimpleGraph.edge (w, 0) (w, 1)) where
  toEquiv := flipLevel
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.sup_adj, SimpleGraph.adj_edge]
    apply or_congr (forestMapIso flipLevel F).map_adj_iff
    apply and_congr _ (not_congr flipLevel.injective.eq_iff)
    change s((w, 0), (w, 1)) = sym2Equiv flipLevel s(a, b) ↔ _
    rw [← sym2Equiv_flip_rung w, Equiv.apply_eq_iff_eq]
    rw [sym2Equiv_flip_rung]

theorem forestWeight_join_symm {V : Type} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) (z : V → ℝ) (w v : V) :
    forestWeight G lam z (fun F =>
      ¬ Conn F (w, 0) (w, 1) ∧
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2))) ⊔
        SimpleGraph.edge (w, 0) (w, 1)).Reachable (w, 0) (v, 0)) =
    forestWeight G lam z (fun F =>
      ¬ Conn F (w, 0) (w, 1) ∧
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2))) ⊔
        SimpleGraph.edge (w, 0) (w, 1)).Reachable (w, 0) (v, 1)) := by
  classical
  apply graphWeight_iso (flipBunkbed G) _ _ (edgeWeight_flip lam z)
  intro F
  have hr := SimpleGraph.Iso.reachable_iff (φ := forestMapIso flipLevel F)
    (u := (w, 1)) (v := (w, 0))
  change Conn (F.map (sym2Equiv flipLevel).toEmbedding)
    (flipLevel (w, 1)) (flipLevel (w, 0)) ↔ Conn F (w, 1) (w, 0) at hr
  simp only [flipLevel_one, flipLevel_zero] at hr
  have hfirst : ¬ Conn F (w, 0) (w, 1) ↔
      ¬ Conn (F.map (sym2Equiv flipLevel).toEmbedding) (w, 0) (w, 1) := by
    unfold Conn at hr ⊢
    rw [hr, SimpleGraph.reachable_comm]
  apply and_congr hfirst
  have hreach := SimpleGraph.Iso.reachable_iff (φ := rungForestFlipIso F w)
    (u := (w, 0)) (v := (v, 0))
  change (SimpleGraph.fromEdgeSet
      (F.map (sym2Equiv flipLevel).toEmbedding : Set (Sym2 (V × Fin 2))) ⊔
      SimpleGraph.edge (w, 0) (w, 1)).Reachable (flipLevel (w, 0)) (flipLevel (v, 0)) ↔
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2))) ⊔
      SimpleGraph.edge (w, 0) (w, 1)).Reachable (w, 0) (v, 0) at hreach
  simp only [flipLevel_zero] at hreach
  rw [← hreach]
  have hedge : (SimpleGraph.fromEdgeSet
      (F.map (sym2Equiv flipLevel).toEmbedding : Set (Sym2 (V × Fin 2))) ⊔
      SimpleGraph.edge (w, 0) (w, 1)).Adj (w, 0) (w, 1) := by
    simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  exact ⟨fun h => hedge.reachable.trans h, fun h => hedge.reachable.symm.trans h⟩

end Arboreal

namespace ArborealGadget

open SimpleGraph

theorem reachable_sup_edge_iff {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (G ⊔ edge u v).Reachable x y ↔
      G.Reachable x y ∨
      (G.Reachable x u ∧ G.Reachable v y) ∨
      (G.Reachable x v ∧ G.Reachable u y) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons x z y h p ih =>
      rcases h with h | h
      · rcases ih with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl (h.reachable.trans h')
        · exact Or.inr (Or.inl ⟨h.reachable.trans h₁, h₂⟩)
        · exact Or.inr (Or.inr ⟨h.reachable.trans h₁, h₂⟩)
      · rw [edge_adj] at h
        rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h' | ⟨_, h'⟩ | ⟨_, h'⟩
          · exact Or.inr (Or.inl ⟨Reachable.refl _, h'⟩)
          · exact Or.inr (Or.inl ⟨Reachable.refl _, h'⟩)
          · exact Or.inl h'
        · rcases ih with h' | ⟨_, h'⟩ | ⟨_, h'⟩
          · exact Or.inr (Or.inr ⟨Reachable.refl _, h'⟩)
          · exact Or.inl h'
          · exact Or.inr (Or.inr ⟨Reachable.refl _, h'⟩)
  · have uv : (G ⊔ edge u v).Reachable u v := by
      by_cases h : u = v
      · subst v; exact Reachable.refl _
      · exact Adj.reachable (Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, h⟩))
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact h.mono le_sup_left
    · exact (h₁.mono le_sup_left).trans (uv.trans (h₂.mono le_sup_left))
    · exact (h₁.mono le_sup_left).trans (uv.symm.trans (h₂.mono le_sup_left))

theorem reachable_of_isolated_iff {V : Type*} (G : SimpleGraph V) (x y : V)
    (hx : ∀ z, ¬ G.Adj x z) : G.Reachable x y ↔ x = y := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | cons h p => exact (hx _ h).elim
  · rintro rfl; exact Reachable.refl _

theorem reachable_to_isolated_iff {V : Type*} (G : SimpleGraph V) (x y : V)
    (hy : ∀ z, ¬ G.Adj y z) : G.Reachable x y ↔ x = y := by
  rw [reachable_comm, reachable_of_isolated_iff G y x hy, eq_comm]

def optionalEdge {V : Type*} (a : Bool) (x y : V) : SimpleGraph V :=
  if a then edge x y else ⊥

def gadget {V : Type*} (G : SimpleGraph V) (u v x y : V) (a b c : Bool) :
    SimpleGraph V :=
  ((G ⊔ optionalEdge a u x) ⊔ optionalEdge b x y) ⊔ optionalEdge c y v

section Gadget

variable {V : Type*} (G : SimpleGraph V) (u v x y : V)
    (hx : ∀ z, ¬ G.Adj x z) (hy : ∀ z, ¬ G.Adj y z)
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)

include hx hy hxy hux huy hvx hvy

theorem reachable_old_iff (a b c : Bool) (p q : V)
    (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y) :
    (gadget G u v x y a b c).Reachable p q ↔
      G.Reachable p q ∨ (a = true ∧ b = true ∧ c = true ∧
        ((G.Reachable p u ∧ G.Reachable v q) ∨
         (G.Reachable p v ∧ G.Reachable u q))) := by
  have xr (z) := reachable_of_isolated_iff G x z hx
  have yr (z) := reachable_of_isolated_iff G y z hy
  have rx (z) := reachable_to_isolated_iff G z x hx
  have ry (z) := reachable_to_isolated_iff G z y hy
  cases a <;> cases b <;> cases c <;>
    simp [gadget, optionalEdge, reachable_sup_edge_iff, xr, yr, rx, ry,
      hxy, hux, huy, hvx, hvy, hpx, hpy, hqx, hqy, Ne.symm hxy,
      Ne.symm hux, Ne.symm huy, Ne.symm hvx, Ne.symm hvy,
      Ne.symm hpx, Ne.symm hpy, Ne.symm hqx, Ne.symm hqy, and_assoc, or_assoc]

theorem reachable_left_iff (a b c : Bool) (p : V) (hpx : p ≠ x) (hpy : p ≠ y) :
    (gadget G u v x y a b c).Reachable x p ↔
      (a = true ∧ G.Reachable u p) ∨
      (b = true ∧ c = true ∧ G.Reachable v p) := by
  have xr (z) := reachable_of_isolated_iff G x z hx
  have yr (z) := reachable_of_isolated_iff G y z hy
  have rx (z) := reachable_to_isolated_iff G z x hx
  have ry (z) := reachable_to_isolated_iff G z y hy
  cases a <;> cases b <;> cases c <;>
    simp [gadget, optionalEdge, reachable_sup_edge_iff, xr, yr, rx, ry,
      hxy, hux, huy, hvx, hvy, hpx, hpy, Ne.symm hxy,
      Ne.symm hux, Ne.symm huy, Ne.symm hvx, Ne.symm hvy,
      Ne.symm hpx, Ne.symm hpy, and_assoc, or_assoc] <;> tauto

theorem reachable_right_iff (a b c : Bool) (p : V) (hpx : p ≠ x) (hpy : p ≠ y) :
    (gadget G u v x y a b c).Reachable y p ↔
      (c = true ∧ G.Reachable v p) ∨
      (b = true ∧ a = true ∧ G.Reachable u p) := by
  have xr (z) := reachable_of_isolated_iff G x z hx
  have yr (z) := reachable_of_isolated_iff G y z hy
  have rx (z) := reachable_to_isolated_iff G z x hx
  have ry (z) := reachable_to_isolated_iff G z y hy
  cases a <;> cases b <;> cases c <;>
    simp [gadget, optionalEdge, reachable_sup_edge_iff, xr, yr, rx, ry,
      hxy, hux, huy, hvx, hvy, hpx, hpy, Ne.symm hxy,
      Ne.symm hux, Ne.symm huy, Ne.symm hvx, Ne.symm hvy,
      Ne.symm hpx, Ne.symm hpy, and_assoc, or_assoc, or_comm] <;> tauto

theorem isAcyclic_gadget_iff (huv : u ≠ v) (a b c : Bool) :
    (gadget G u v x y a b c).IsAcyclic ↔
      G.IsAcyclic ∧ (a = true ∧ b = true ∧ c = true → ¬ G.Reachable u v) := by
  have xr (z) := reachable_of_isolated_iff G x z hx
  have yr (z) := reachable_of_isolated_iff G y z hy
  have rx (z) := reachable_to_isolated_iff G z x hx
  have ry (z) := reachable_to_isolated_iff G z y hy
  have ax (z) : ¬ G.Adj z x := fun h => hx z h.symm
  have ay (z) : ¬ G.Adj z y := fun h => hy z h.symm
  cases a <;> cases b <;> cases c <;>
    simp [gadget, optionalEdge, isAcyclic_sup_fromEdgeSet_iff,
      reachable_sup_edge_iff, edge_adj, hx, hy, ax, ay,
      xr, yr, rx, ry, hxy, hux, huy, hvx, hvy, huv,
      Ne.symm hxy, Ne.symm hux, Ne.symm huy, Ne.symm hvx, Ne.symm hvy,
      Ne.symm huv, and_assoc, or_assoc, reachable_comm]

end Gadget

end ArborealGadget

namespace Arboreal

open SimpleGraph

private theorem reachable_map_witness {X Y : Type*} (G : SimpleGraph X) (f : X ↪ Y)
    {u v : Y} (p : (G.map f).Walk u v) :
    ∀ a, f a = u → ∃ b, f b = v ∧ G.Reachable a b := by
  induction p with
  | nil => intro a ha; exact ⟨a, ha, Reachable.refl _⟩
  | @cons u v w h p ih =>
    intro a ha
    obtain ⟨a', b', hab, ha', hb'⟩ := (map_adj f G _ _).mp h
    obtain ⟨c, hc, hbc⟩ := ih b' hb'
    have haa : a = a' := f.injective (ha.trans ha'.symm)
    subst a'
    exact ⟨c, hc, hab.reachable.trans hbc⟩

theorem reachable_map_iff {X Y : Type*} (G : SimpleGraph X) (f : X ↪ Y) (a b : X) :
    (G.map f).Reachable (f a) (f b) ↔ G.Reachable a b := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨c, hc, hac⟩ := reachable_map_witness G f p a rfl
    exact f.injective hc ▸ hac
  · intro h
    exact h.map (SimpleGraph.Embedding.map f G).toHom

private theorem map_walk_support_range {X Y : Type*} (G : SimpleGraph X) (f : X ↪ Y)
    {u v : Y} (p : (G.map f).Walk u v) :
    u ∈ Set.range f → ∀ z ∈ p.support, z ∈ Set.range f := by
  induction p with
  | nil => simpa
  | @cons u v w h p ih =>
    intro hu z hz
    obtain ⟨a, b, _, _, hb⟩ := (map_adj f G _ _).mp h
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih ⟨b, hb⟩ z hz

theorem isAcyclic_map_iff {X Y : Type*} (G : SimpleGraph X) (f : X ↪ Y) :
    (G.map f).IsAcyclic ↔ G.IsAcyclic := by
  constructor
  · exact IsAcyclic.of_map f
  · intro h v p hp
    have hv : v ∈ Set.range f := by
      cases p with
      | nil => exact (hp.ne_nil rfl).elim
      | cons hadj p =>
        obtain ⟨a, b, _, ha, _⟩ := (map_adj f G _ _).mp hadj
        exact ⟨a, ha⟩
    have hs := map_walk_support_range G f p hv
    have hi : ((G.map f).induce (Set.range f)).IsAcyclic :=
      (SimpleGraph.Embedding.map f G).isoInduceRange.isAcyclic_iff.mp h
    apply hi (p.induce (Set.range f) hs)
    apply Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce (Set.range f)).toHom)
    simpa using hp

end Arboreal

namespace Arboreal

open SimpleGraph

def liftVertex {V : Type} : (V × Fin 2) ↪ (Option V × Fin 2) where
  toFun p := (some p.1, p.2)
  inj' := by
    rintro ⟨u, i⟩ ⟨v, j⟩ h
    simpa using h

@[simp] theorem liftVertex_apply {V : Type} (p : V × Fin 2) :
    liftVertex p = (some p.1, p.2) := rfl

theorem bunkbed_adj_iff {V : Type} (G : SimpleGraph V) (x y : V × Fin 2) :
    (bunkbed G).Adj x y ↔
      (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.2 = y.2 ∧ G.Adj x.1 y.1) := by
  rw [bunkbed, fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁.symm, Ne.symm h₂⟩
      · exact Or.inr ⟨h₁.symm, h₂.symm⟩
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simpa using h

theorem liftGraph_isolated {V : Type} (G : SimpleGraph (V × Fin 2))
    (i : Fin 2) (p : Option V × Fin 2) : ¬ (G.map liftVertex).Adj (none, i) p := by
  intro h
  obtain ⟨a, b, _, ha, _⟩ := (map_adj liftVertex G _ _).mp h
  have : some a.1 = none := congrArg Prod.fst ha
  contradiction

@[simp] theorem liftGraph_adj_old {V : Type} (G : SimpleGraph (V × Fin 2))
    (a b : V) (i j : Fin 2) :
    (G.map liftVertex).Adj (some a, i) (some b, j) ↔ G.Adj (a, i) (b, j) := by
  exact map_adj_apply (f := liftVertex) (G := G) (a := (a, i)) (b := (b, j))

@[simp] theorem liftGraph_adj_none_left {V : Type} (G : SimpleGraph (V × Fin 2))
    (i : Fin 2) (p : Option V × Fin 2) : ¬ (G.map liftVertex).Adj (none, i) p :=
  liftGraph_isolated G i p

@[simp] theorem liftGraph_adj_none_right {V : Type} (G : SimpleGraph (V × Fin 2))
    (i : Fin 2) (p : Option V × Fin 2) : ¬ (G.map liftVertex).Adj p (none, i) :=
  fun h => liftGraph_isolated G i p h.symm

@[simp] theorem map_some_adj {V : Type} (G : SimpleGraph V) (a b : V) :
    (G.map Option.some).Adj (some a) (some b) ↔ G.Adj a b := by
  exact map_adj_apply (f := ⟨Option.some, fun _ _ h => Option.some.inj h⟩)
    (G := G) (a := a) (b := b)

@[simp] theorem map_some_none_left {V : Type} (G : SimpleGraph V) (a : Option V) :
    ¬ (G.map Option.some).Adj none a := by
  simp [map_adj']

@[simp] theorem map_some_none_right {V : Type} (G : SimpleGraph V) (a : Option V) :
    ¬ (G.map Option.some).Adj a none := by
  simp [map_adj']

set_option maxHeartbeats 1000000 in
theorem bunkbed_leafGraph {V : Type} (G : SimpleGraph V) (w : V) :
    bunkbed (leafGraph G (some w)) =
      ArborealGadget.gadget ((bunkbed G).map liftVertex)
        (some w, 0) (some w, 1) (none, 0) (none, 1) true true true := by
  ext ⟨ox, i⟩ ⟨oy, j⟩
  cases ox <;> cases oy <;> fin_cases i <;> fin_cases j <;>
    simp [bunkbed_adj_iff, leafGraph, ArborealGadget.gadget,
      ArborealGadget.optionalEdge, edge_adj, Prod.mk.injEq, Ne.symm,
      or_comm, or_left_comm, or_assoc, eq_comm]

theorem fromEdgeSet_map {X Y : Type*} (f : X ↪ Y) (F : Finset (Sym2 X)) :
    SimpleGraph.fromEdgeSet ((F.map f.sym2Map : Finset (Sym2 Y)) : Set (Sym2 Y)) =
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 X))).map f := by
  ext x y
  classical
  rw [SimpleGraph.fromEdgeSet_adj, map_adj]
  constructor
  · rintro ⟨h, hxy⟩
    obtain ⟨e, he, heq⟩ := Finset.mem_map.mp h
    induction e using Sym2.inductionOn with
    | hf u v =>
      change s(f u, f v) = s(x, y) at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u, v, ⟨he, fun huv => hxy (congrArg f huv)⟩, rfl, rfl⟩
      · exact ⟨v, u, ⟨by simpa [Sym2.eq_swap] using he,
          fun hvu => hxy (congrArg f hvu)⟩, rfl, rfl⟩
  · rintro ⟨u, v, ⟨he, huv⟩, rfl, rfl⟩
    exact ⟨Finset.mem_map.mpr ⟨s(u, v), he, rfl⟩, f.injective.ne huv⟩

@[simp] theorem edgeWeight_lift {V : Type} (lam : ℝ) (z : Option V → ℝ)
    (e : Sym2 (V × Fin 2)) :
    edgeWeight lam z (liftVertex.sym2Map e) =
      edgeWeight lam (fun v => z (some v)) e := by
  classical
  induction e using Sym2.inductionOn with
  | hf p q => simp [Function.Embedding.sym2Map_apply]

theorem edgeWeight_prod_lift {V : Type} (lam : ℝ) (z : Option V → ℝ)
    (F : Finset (Sym2 (V × Fin 2))) :
    (∏ e ∈ F.map liftVertex.sym2Map, edgeWeight lam z e) =
      ∏ e ∈ F, edgeWeight lam (fun v => z (some v)) e := by
  classical
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl fun e _ => edgeWeight_lift lam z e

end Arboreal

namespace Arboreal

open SimpleGraph

theorem edgeFinset_map_any {X Y : Type*} (G : SimpleGraph X) (f : X ↪ Y)
    [Fintype G.edgeSet] [Fintype (G.map f).edgeSet] :
    (G.map f).edgeFinset = G.edgeFinset.map f.sym2Map := by
  apply Finset.coe_injective
  simp only [Finset.coe_map, coe_edgeFinset, edgeSet_map]

theorem powerset_map {X Y : Type*} (f : X ↪ Y) (F : Finset X) :
    (F.map f).powerset = F.powerset.map (Finset.mapEmbedding f).toEmbedding := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨s, hs, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp ht)
    exact Finset.mem_map.mpr ⟨s, Finset.mem_powerset.mpr hs, rfl⟩
  · intro ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hs))

theorem graphWeight_map {X Y : Type} [Fintype X] [Fintype Y]
    (G : SimpleGraph X) (f : X ↪ Y) (w : Sym2 Y → ℝ)
    (E : Finset (Sym2 Y) → Prop) :
    graphWeight (G.map f) w E =
      graphWeight G (fun e => w (f.sym2Map e)) (fun F => E (F.map f.sym2Map)) := by
  classical
  unfold graphWeight
  rw [edgeFinset_map_any, powerset_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun F _ => ?_
  change (if (fromEdgeSet ((F.map f.sym2Map : Finset (Sym2 Y)) : Set (Sym2 Y))).IsAcyclic ∧
      E (F.map f.sym2Map) then ∏ e ∈ F.map f.sym2Map, w e else 0) = _
  rw [fromEdgeSet_map, isAcyclic_map_iff, Finset.prod_map]

theorem Conn_map {X Y : Type} (f : X ↪ Y) (F : Finset (Sym2 X)) (a b : X) :
    Conn (F.map f.sym2Map) (f a) (f b) ↔ Conn F a b := by
  unfold Conn
  rw [fromEdgeSet_map, reachable_map_iff]

theorem graphWeight_lift {V : Type} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) (z : Option V → ℝ)
    (E : Finset (Sym2 (Option V × Fin 2)) → Prop) :
    graphWeight ((bunkbed G).map liftVertex) (edgeWeight lam z) E =
      forestWeight G lam (fun v => z (some v))
        (fun F => E (F.map liftVertex.sym2Map)) := by
  rw [graphWeight_map]
  simp only [edgeWeight_lift, forestWeight]

end Arboreal

namespace Arboreal

open scoped BigOperators

def optionalInsert {X : Type*} [DecidableEq X] (b : Bool) (e : X) (F : Finset X) :
    Finset X := if b then insert e F else F

lemma sum_powerset_bool {X : Type*} [DecidableEq X] (A : Finset X) (e : X)
    (he : e ∉ A) (f : Finset X → ℝ) :
    (∑ F ∈ (insert e A).powerset, f F) =
      ∑ F ∈ A.powerset, ∑ b : Bool, f (optionalInsert b e F) := by
  rw [Finset.sum_powerset_insert he]
  simp only [Fintype.sum_bool, optionalInsert, Bool.false_eq_true, if_false, if_true,
    Finset.sum_add_distrib]
  exact add_comm _ _

lemma sum_powerset_three {X : Type*} [DecidableEq X] (A : Finset X) (e0 er e1 : X)
    (h0 : e0 ∉ A) (hr : er ∉ A) (h1 : e1 ∉ A)
    (h0r : e0 ≠ er) (h01 : e0 ≠ e1) (hr1 : er ≠ e1)
    (f : Finset X → ℝ) :
    (∑ F ∈ (insert e1 (insert er (insert e0 A))).powerset, f F) =
      ∑ F ∈ A.powerset, ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        f (optionalInsert c e1 (optionalInsert b er (optionalInsert a e0 F))) := by
  rw [sum_powerset_bool _ e1 (by simp [h1, Ne.symm hr1, Ne.symm h01])]
  rw [sum_powerset_bool _ er (by simp [hr, Ne.symm h0r])]
  rw [sum_powerset_bool _ e0 h0]

lemma prod_optionalInsert {X : Type*} [DecidableEq X] (b : Bool) (e : X)
    (F : Finset X) (he : e ∉ F) (w : X → ℝ) :
    (∏ x ∈ optionalInsert b e F, w x) = (if b then w e else 1) * ∏ x ∈ F, w x := by
  cases b <;> simp [optionalInsert, he]

noncomputable def subsetWeight {X : Type*} [DecidableEq X]
    (A : Finset X) (w : X → ℝ) (P : Finset X → Prop) : ℝ := by
  classical
  exact ∑ F ∈ A.powerset, if P F then ∏ e ∈ F, w e else 0

lemma subsetWeight_update {X : Type*} [DecidableEq X]
    (A : Finset X) (e : X) (he : e ∈ A) (w : X → ℝ)
    (P : Finset X → Prop) (t : ℝ) [DecidablePred P] :
    subsetWeight A (Function.update w e (w e + t)) P =
      subsetWeight A w P + t *
        (∑ F ∈ (A.erase e).powerset, if P (insert e F) then ∏ x ∈ F, w x else 0) := by
  classical
  have ha : insert e (A.erase e) = A := Finset.insert_erase he
  conv_lhs => rw [subsetWeight, ← ha, Finset.sum_powerset_insert (Finset.notMem_erase e A)]
  conv_rhs => lhs; rw [subsetWeight, ← ha, Finset.sum_powerset_insert (Finset.notMem_erase e A)]
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F hF
  have hnot : e ∉ F := fun h => (Finset.mem_erase.mp ((Finset.mem_powerset.mp hF) h)).1 rfl
  have hw : (∏ x ∈ F, Function.update w e (w e+t) x) = ∏ x ∈ F, w x := by
    apply Finset.prod_congr rfl
    intro x hx
    exact Function.update_of_ne (by intro h; subst x; exact hnot hx) _ _
  rw [Finset.prod_insert hnot, Function.update_self, hw, Finset.prod_insert hnot]
  split_ifs <;> ring

noncomputable def connIndicator {X : Type*} (G : SimpleGraph X) (p q : X) : ℝ := by
  classical
  exact if G.IsAcyclic ∧ G.Reachable p q then 1 else 0

noncomputable def joinIndicator {X : Type*} (G : SimpleGraph X) (u v p q : X) : ℝ := by
  classical
  exact if G.IsAcyclic ∧ ¬ G.Reachable u v ∧ (G ⊔ SimpleGraph.edge u v).Reachable p q
    then 1 else 0

lemma gadget_old_indicator {X : Type*} (G : SimpleGraph X) (u v x y p q : X)
    (hx : ∀ z, ¬ G.Adj x z) (hy : ∀ z, ¬ G.Adj y z)
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (huv : u ≠ v) (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y)
    (a b c : Bool) :
    connIndicator (ArborealGadget.gadget G u v x y a b c) p q =
      if a && b && c then joinIndicator G u v p q else connIndicator G p q := by
  classical
  have ha := ArborealGadget.isAcyclic_gadget_iff G u v x y hx hy hxy hux huy hvx hvy huv a b c
  have hr := ArborealGadget.reachable_old_iff G u v x y hx hy hxy hux huy hvx hvy
    a b c p q hpx hpy hqx hqy
  simp only [connIndicator, ha, hr, joinIndicator,
    ArborealGadget.reachable_sup_edge_iff]
  cases a <;> cases b <;> cases c <;> simp only [Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, if_false, if_true,
    false_and, and_false, true_and, and_true, false_implies, true_implies, or_false]
  congr 1
  apply propext
  tauto

lemma gadget_old_weighted {X : Type*} (G : SimpleGraph X) (u v x y p q : X)
    (hx : ∀ z, ¬ G.Adj x z) (hy : ∀ z, ¬ G.Adj y z)
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (huv : u ≠ v) (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y)
    (lam r : ℝ) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      (if a then lam else 1) * (if b then r else 1) * (if c then lam else 1) *
        connIndicator (ArborealGadget.gadget G u v x y a b c) p q) =
      leafFactor lam r * connIndicator G p q + lam^2*r * joinIndicator G u v p q := by
  simp_rw [gadget_old_indicator G u v x y p q hx hy hxy hux huy hvx hvy huv
    hpx hpy hqx hqy]
  simp only [Fintype.sum_bool, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
    Bool.false_eq_true, if_false, if_true, leafFactor]
  ring

lemma reachable_added_left {X : Type*} (G : SimpleGraph X) (u v p : X) :
    (G ⊔ SimpleGraph.edge u v).Reachable u p ↔ G.Reachable u p ∨ G.Reachable v p := by
  rw [ArborealGadget.reachable_sup_edge_iff]
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)

lemma gadget_left_indicator {X : Type*} (G : SimpleGraph X) (u v x y p : X)
    (hx : ∀ z, ¬ G.Adj x z) (hy : ∀ z, ¬ G.Adj y z)
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (huv : u ≠ v) (hpx : p ≠ x) (hpy : p ≠ y) (a b c : Bool) :
    connIndicator (ArborealGadget.gadget G u v x y a b c) x p =
      if a && b && c then joinIndicator G u v u p
      else if a then connIndicator G u p
      else if b && c then connIndicator G v p else 0 := by
  classical
  have ha := ArborealGadget.isAcyclic_gadget_iff G u v x y hx hy hxy hux huy hvx hvy huv a b c
  have hr := ArborealGadget.reachable_left_iff G u v x y hx hy hxy hux huy hvx hvy a b c p hpx hpy
  simp only [connIndicator, ha, hr, joinIndicator, reachable_added_left]
  cases a <;> cases b <;> cases c <;> simp only [Bool.and_false, Bool.and_true,
    Bool.false_eq_true, if_false, if_true, false_and, and_false, true_and, and_true,
    false_implies, true_implies, or_false, false_or]
  congr 1
  exact propext and_assoc

lemma gadget_left_weighted {X : Type*} (G : SimpleGraph X) (u v x y p : X)
    (hx : ∀ z, ¬ G.Adj x z) (hy : ∀ z, ¬ G.Adj y z)
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (huv : u ≠ v) (hpx : p ≠ x) (hpy : p ≠ y) (lam r : ℝ) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      (if a then lam else 1) * (if b then r else 1) * (if c then lam else 1) *
        connIndicator (ArborealGadget.gadget G u v x y a b c) x p) =
      lam*(1+lam+r) * connIndicator G u p + lam*r * connIndicator G v p +
        lam^2*r * joinIndicator G u v u p := by
  simp_rw [gadget_left_indicator G u v x y p hx hy hxy hux huy hvx hvy huv hpx hpy]
  simp only [Fintype.sum_bool, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, if_false, if_true]
  ring

lemma fromEdges_insert {X : Type*} [DecidableEq X] (F : Finset (Sym2 X)) (u v : X) :
    SimpleGraph.fromEdgeSet ((insert s(u,v) F : Finset (Sym2 X)) : Set (Sym2 X)) =
      SimpleGraph.fromEdgeSet (F : Set (Sym2 X)) ⊔ SimpleGraph.edge u v := by
  rw [Finset.coe_insert, ← Set.singleton_union, SimpleGraph.fromEdgeSet_union]
  exact sup_comm _ _

lemma joinIndicator_eq_insert {X : Type*} [DecidableEq X]
    (F : Finset (Sym2 X)) (u v p q : X) (huv : u ≠ v) (he : s(u,v) ∉ F) :
    joinIndicator (SimpleGraph.fromEdgeSet (F : Set (Sym2 X))) u v p q =
      connIndicator (SimpleGraph.fromEdgeSet ((insert s(u,v) F : Finset (Sym2 X)) : Set (Sym2 X))) p q := by
  classical
  have hn : ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 X))).Adj u v := by
    simp [SimpleGraph.fromEdgeSet_adj, he]
  rw [fromEdges_insert]
  simp only [connIndicator, joinIndicator, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff,
    huv, hn, or_self, imp_false]
  congr 1
  exact propext and_assoc.symm

lemma joinIndicator_eq_zero_of_mem {X : Type*} [DecidableEq X]
    (F : Finset (Sym2 X)) (u v p q : X) (huv : u ≠ v) (he : s(u,v) ∈ F) :
    joinIndicator (SimpleGraph.fromEdgeSet (F : Set (Sym2 X))) u v p q = 0 := by
  classical
  have ha : (SimpleGraph.fromEdgeSet (F : Set (Sym2 X))).Adj u v :=
    ⟨he, huv⟩
  simp [joinIndicator, ha.reachable]

lemma join_sum_erase {X : Type*} [DecidableEq X] (A : Finset (Sym2 X))
    (w : Sym2 X → ℝ) (u v p q : X) (huv : u ≠ v) (he : s(u,v) ∈ A) :
    (∑ F ∈ A.powerset, (∏ e ∈ F, w e) *
      joinIndicator (SimpleGraph.fromEdgeSet (F : Set (Sym2 X))) u v p q) =
    ∑ F ∈ (A.erase s(u,v)).powerset, (∏ e ∈ F, w e) *
      connIndicator (SimpleGraph.fromEdgeSet ((insert s(u,v) F : Finset (Sym2 X)) : Set (Sym2 X))) p q := by
  classical
  conv_lhs => rw [← Finset.insert_erase he, Finset.sum_powerset_insert
    (Finset.notMem_erase s(u,v) A)]
  have hz : (∑ F ∈ (A.erase s(u,v)).powerset, (∏ e ∈ insert s(u,v) F, w e) *
      joinIndicator (SimpleGraph.fromEdgeSet ((insert s(u,v) F : Finset (Sym2 X)) : Set (Sym2 X))) u v p q) = 0 := by
    apply Finset.sum_eq_zero
    intro F _
    rw [joinIndicator_eq_zero_of_mem _ u v p q huv (Finset.mem_insert_self _ _), mul_zero]
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro F hF
  rw [joinIndicator_eq_insert F u v p q huv]
  exact fun h => (Finset.mem_erase.mp ((Finset.mem_powerset.mp hF) h)).1 rfl

lemma graphWeight_conn_eq {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj] (w : Sym2 X → ℝ)
    (p q : X) :
    graphWeight H w (fun F => Conn F p q) =
      ∑ F ∈ H.edgeFinset.powerset, (∏ e ∈ F, w e) *
        connIndicator (SimpleGraph.fromEdgeSet (F : Set (Sym2 X))) p q := by
  classical
  unfold graphWeight connIndicator Conn
  refine Finset.sum_congr (congrArg Finset.powerset (by ext e; simp)) ?_
  intro F _
  split_ifs <;> simp

lemma graphWeight_conn_update {X : Type} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (w : Sym2 X → ℝ) (u v p q : X) (he : H.Adj u v) (t : ℝ) :
    graphWeight H (Function.update w s(u,v) (w s(u,v)+t)) (fun F => Conn F p q) =
      graphWeight H w (fun F => Conn F p q) + t *
        (∑ F ∈ H.edgeFinset.powerset, (∏ e ∈ F, w e) *
          joinIndicator (SimpleGraph.fromEdgeSet (F : Set (Sym2 X))) u v p q) := by
  classical
  have he' : s(u,v) ∈ H.edgeFinset := by simpa using he
  rw [graphWeight_conn_eq, graphWeight_conn_eq]
  rw [join_sum_erase _ w u v p q he.ne he']
  have h := subsetWeight_update H.edgeFinset s(u,v) he' w
    (fun F => (SimpleGraph.fromEdgeSet (F : Set (Sym2 X))).IsAcyclic ∧ Conn F p q) t
  simp only [subsetWeight, connIndicator, Conn, mul_ite, mul_one, mul_zero] at h ⊢
  convert! h using 1 <;> congr 3 <;> funext F <;> congr 1

noncomputable def observable {X : Type} [Fintype X] (H : SimpleGraph X)
    (w : Sym2 X → ℝ) (O : SimpleGraph X → ℝ) : ℝ := by
  classical
  exact ∑ F ∈ H.edgeFinset.powerset, (∏ e ∈ F, w e) *
    O (SimpleGraph.fromEdgeSet (F : Set (Sym2 X)))

lemma fromEdges_optionalInsert {X : Type*} [DecidableEq X]
    (a : Bool) (u v : X) (F : Finset (Sym2 X)) :
    SimpleGraph.fromEdgeSet (optionalInsert a s(u,v) F : Set (Sym2 X)) =
      SimpleGraph.fromEdgeSet (F : Set (Sym2 X)) ⊔ ArborealGadget.optionalEdge a u v := by
  cases a with
  | false => simp only [optionalInsert, ArborealGadget.optionalEdge, Bool.false_eq_true,
      if_false, sup_bot_eq]
  | true => exact fromEdges_insert F u v

lemma observable_gadget {X : Type} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (w : Sym2 X → ℝ) (O : SimpleGraph X → ℝ)
    (u v x y : X) (hux : u ≠ x) (hxy : x ≠ y) (hvy : v ≠ y)
    (h0 : s(u,x) ∉ H.edgeFinset) (hr : s(x,y) ∉ H.edgeFinset) (h1 : s(y,v) ∉ H.edgeFinset)
    (h0r : s(u,x) ≠ s(x,y)) (h01 : s(u,x) ≠ s(y,v)) (hr1 : s(x,y) ≠ s(y,v)) :
    observable (ArborealGadget.gadget H u v x y true true true) w O =
      ∑ F ∈ H.edgeFinset.powerset, (∏ e ∈ F, w e) *
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
          (if a then w s(u,x) else 1) * (if b then w s(x,y) else 1) *
            (if c then w s(y,v) else 1) *
              O (ArborealGadget.gadget (SimpleGraph.fromEdgeSet (F : Set (Sym2 X)))
                u v x y a b c)) := by
  classical
  have edges : (ArborealGadget.gadget H u v x y true true true).edgeFinset =
      insert s(y,v) (insert s(x,y) (insert s(u,x) H.edgeFinset)) := by
    ext e
    simp only [SimpleGraph.edgeFinset, Set.mem_toFinset, ArborealGadget.gadget,
      ArborealGadget.optionalEdge, if_true, SimpleGraph.edgeSet_sup,
      SimpleGraph.edgeSet_edge_of_ne hux, SimpleGraph.edgeSet_edge_of_ne hxy,
      SimpleGraph.edgeSet_edge_of_ne (Ne.symm hvy), Set.mem_union, Set.mem_singleton_iff,
      Finset.mem_insert, SimpleGraph.mem_edgeFinset]
    tauto
  unfold observable
  rw [edges, sum_powerset_three _ _ _ _ h0 hr h1 h0r h01 hr1]
  apply Finset.sum_congr rfl
  intro F hF
  have hF0 : s(u,x) ∉ F := fun h => h0 ((Finset.mem_powerset.mp hF) h)
  have hFr : s(x,y) ∉ F := fun h => hr ((Finset.mem_powerset.mp hF) h)
  have hF1 : s(y,v) ∉ F := fun h => h1 ((Finset.mem_powerset.mp hF) h)
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  have hr' : s(x,y) ∉ optionalInsert a s(u,x) F := by cases a <;> simp [optionalInsert, hFr, Ne.symm h0r]
  have h1' : s(y,v) ∉ optionalInsert b s(x,y) (optionalInsert a s(u,x) F) := by
    cases a <;> cases b <;> simp [optionalInsert, hF1, Ne.symm hr1, Ne.symm h01]
  rw [prod_optionalInsert c _ _ h1', prod_optionalInsert b _ _ hr',
    prod_optionalInsert a _ _ hF0]
  simp only [fromEdges_optionalInsert, ArborealGadget.gadget]
  ring

lemma observable_conn {X : Type} [Fintype X] (H : SimpleGraph X) (w : Sym2 X → ℝ)
    (p q : X) : observable H w (fun G => connIndicator G p q) =
      graphWeight H w (fun F => Conn F p q) := by
  classical
  unfold observable graphWeight connIndicator Conn
  apply Finset.sum_congr rfl
  intro F _
  split_ifs <;> simp_all

lemma subgraph_from_subset {X : Type} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (F : Finset (Sym2 X))
    (hF : F ∈ H.edgeFinset.powerset) :
    SimpleGraph.fromEdgeSet (F : Set (Sym2 X)) ≤ H := by
  intro a b hab
  have he := (Finset.mem_powerset.mp hF) hab.1
  simpa using he

lemma gadget_fresh_edges {X : Type} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (u v x y : X)
    (hx : ∀ z, ¬ H.Adj x z) (hy : ∀ z, ¬ H.Adj y z)
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) :
    s(u,x) ∉ H.edgeFinset ∧ s(x,y) ∉ H.edgeFinset ∧ s(y,v) ∉ H.edgeFinset ∧
      s(u,x) ≠ s(x,y) ∧ s(u,x) ≠ s(y,v) ∧ s(x,y) ≠ s(y,v) := by
  constructor
  · intro h
    have ha : H.Adj u x := by simpa using h
    exact hx u ha.symm
  constructor
  · intro h
    exact hx y (by simpa using h)
  constructor
  · intro h
    exact hy v (by simpa using h)
  constructor
  · simp [Sym2.eq_iff, hux, huy]
  constructor
  · simp [Sym2.eq_iff, huy, hxy]
  · simp [Sym2.eq_iff, hxy, Ne.symm hvx]

lemma graphWeight_gadget_old {X : Type} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (w : Sym2 X → ℝ) (u v x y p q : X)
    (hx : ∀ z, ¬ H.Adj x z) (hy : ∀ z, ¬ H.Adj y z)
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (huv : u ≠ v) (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y)
    (lam r : ℝ) (hw0 : w s(u,x) = lam) (hwr : w s(x,y) = r) (hw1 : w s(y,v) = lam) :
    graphWeight (ArborealGadget.gadget H u v x y true true true) w (fun F => Conn F p q) =
      leafFactor lam r * graphWeight H w (fun F => Conn F p q) +
        lam^2*r * observable H w (fun G => joinIndicator G u v p q) := by
  classical
  obtain ⟨h0, hr, h1, h0r, h01, hr1⟩ := gadget_fresh_edges H u v x y hx hy hxy hux huy hvx
  rw [← observable_conn, observable_gadget H w (fun G => connIndicator G p q)
    u v x y hux hxy hvy h0 hr h1 h0r h01 hr1, hw0, hwr, hw1]
  rw [← observable_conn]
  unfold observable
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr (congrArg Finset.powerset (by ext e; simp))
  intro F hF
  have hsub : SimpleGraph.fromEdgeSet (F : Set (Sym2 X)) ≤ H := by
    intro a b hab
    have he := (Finset.mem_powerset.mp hF) hab.1
    simpa using he
  rw [gadget_old_weighted _ u v x y p q (fun z hz => hx z (hsub hz))
    (fun z hz => hy z (hsub hz)) hxy hux huy hvx hvy huv hpx hpy hqx hqy]
  ring

lemma graphWeight_gadget_left {X : Type} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (w : Sym2 X → ℝ) (u v x y p : X)
    (hx : ∀ z, ¬ H.Adj x z) (hy : ∀ z, ¬ H.Adj y z)
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (huv : u ≠ v) (hpx : p ≠ x) (hpy : p ≠ y)
    (lam r : ℝ) (hw0 : w s(u,x) = lam) (hwr : w s(x,y) = r) (hw1 : w s(y,v) = lam) :
    graphWeight (ArborealGadget.gadget H u v x y true true true) w (fun F => Conn F x p) =
      lam*(1+lam+r) * graphWeight H w (fun F => Conn F u p) +
        lam*r * graphWeight H w (fun F => Conn F v p) +
        lam^2*r * observable H w (fun G => joinIndicator G u v u p) := by
  classical
  obtain ⟨h0, hr, h1, h0r, h01, hr1⟩ := gadget_fresh_edges H u v x y hx hy hxy hux huy hvx
  rw [← observable_conn, observable_gadget H w (fun G => connIndicator G x p)
    u v x y hux hxy hvy h0 hr h1 h0r h01 hr1, hw0, hwr, hw1]
  rw [← observable_conn, ← observable_conn]
  unfold observable
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr (congrArg Finset.powerset (by ext e; simp))
  intro F hF
  have hsub : SimpleGraph.fromEdgeSet (F : Set (Sym2 X)) ≤ H := by
    intro a b hab
    have he := (Finset.mem_powerset.mp hF) hab.1
    simpa using he
  rw [gadget_left_weighted _ u v x y p (fun z hz => hx z (hsub hz))
    (fun z hz => hy z (hsub hz)) hxy hux huy hvx hvy huv hpx hpy]
  ring

end Arboreal

namespace Arboreal

theorem exists_vertex_at_most_one_neighbor {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ u : V, ∀ v w, G.Adj u v → G.Adj u w → v = w := by
  classical
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hs : ∀ w, G.Adj u w → w = p.snd := by
    intro w hadj
    apply hG.eq_snd_of_adj_start hp hadj
    by_contra hn
    have h := hmax w v (p.cons hadj.symm) (hp.cons hn)
    simp only [SimpleGraph.Walk.length_cons] at h
    omega
  exact ⟨u, fun v w hv hw => (hs v hv).trans (hs w hw).symm⟩

@[simp] theorem leafGraph_adj_some_some {V : Type} (G : SimpleGraph V)
    (w : Option V) (u v : V) : (leafGraph G w).Adj (some u) (some v) ↔ G.Adj u v := by
  simp [leafGraph, SimpleGraph.map_adj', SimpleGraph.edge_adj]
  exact G.ne_of_adj

@[simp] theorem leafGraph_adj_none_some {V : Type} (G : SimpleGraph V)
    (w : Option V) (v : V) : (leafGraph G w).Adj none (some v) ↔ w = some v := by
  simp [leafGraph, SimpleGraph.map_adj', SimpleGraph.edge_adj, eq_comm]

@[simp] theorem leafGraph_adj_some_none {V : Type} (G : SimpleGraph V)
    (w : Option V) (v : V) : (leafGraph G w).Adj (some v) none ↔ w = some v := by
  rw [SimpleGraph.adj_comm, leafGraph_adj_none_some]

theorem exists_leaf_decomposition {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ l : V, ∃ w : Option {v : V // v ≠ l},
      G.comap (Equiv.optionSubtypeNe l) = leafGraph (G.induce {v | v ≠ l}) w := by
  classical
  obtain ⟨l, hl⟩ := exists_vertex_at_most_one_neighbor G hG
  by_cases hn : ∃ w, G.Adj l w
  · obtain ⟨w, hw⟩ := hn
    refine ⟨l, some ⟨w, hw.ne'⟩, ?_⟩
    ext a b
    cases a with
    | none =>
      cases b with
      | none => simp
      | some b =>
        simp only [SimpleGraph.comap_adj, Equiv.optionSubtypeNe_none,
          Equiv.optionSubtypeNe_some, leafGraph_adj_none_some, Option.some.injEq]
        exact ⟨fun hb => Subtype.ext (hl w b hw hb), fun hb => by cases hb; exact hw⟩
    | some a =>
      cases b with
      | none =>
        simp only [SimpleGraph.comap_adj, Equiv.optionSubtypeNe_none,
          Equiv.optionSubtypeNe_some, leafGraph_adj_some_none, Option.some.injEq]
        exact ⟨fun ha => Subtype.ext (hl w a hw ha.symm), fun ha => by cases ha; exact hw.symm⟩
      | some b => simp
  · refine ⟨l, none, ?_⟩
    ext a b
    cases a with
    | none =>
      cases b with
      | none => simp
      | some b => simp [show ¬ G.Adj l b from fun h => hn ⟨b, h⟩]
    | some a =>
      cases b with
      | none => simp [show ¬ G.Adj a l from fun h => hn ⟨a, h.symm⟩]
      | some b => simp

theorem exists_leaf_of_ne_bot {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (hne : G ≠ ⊥) :
    ∃ l w : V, G.Adj l w ∧ ∀ v, G.Adj l v → v = w := by
  classical
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  haveI : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hnil : ¬ p.Nil := by
    intro hn
    have h := hmax a b (.cons hab .nil) (by simp [hab.ne])
    have hz : p.length = 0 := by simpa using hn
    simpa [hz] using h
  refine ⟨u, p.snd, p.adj_snd hnil, ?_⟩
  intro w hadj
  apply hG.eq_snd_of_adj_start hp hadj
  by_contra hn
  have h := hmax w v (p.cons hadj.symm) (hp.cons hn)
  simp only [SimpleGraph.Walk.length_cons] at h
  omega

theorem comap_optionSubtypeNe_eq_leafGraph {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (l w : V) (hw : G.Adj l w)
    (hl : ∀ v, G.Adj l v → v = w) :
    G.comap (Equiv.optionSubtypeNe l) =
      leafGraph (G.induce {v | v ≠ l}) (some ⟨w, hw.ne'⟩) := by
  ext a b
  cases a with
  | none =>
    cases b with
    | none => simp
    | some b =>
      simp only [SimpleGraph.comap_adj, Equiv.optionSubtypeNe_none,
        Equiv.optionSubtypeNe_some, leafGraph_adj_none_some, Option.some.injEq]
      exact ⟨fun hb => Subtype.ext (hl b hb).symm, fun hb => by cases hb; exact hw⟩
  | some a =>
    cases b with
    | none =>
      simp only [SimpleGraph.comap_adj, Equiv.optionSubtypeNe_none,
        Equiv.optionSubtypeNe_some, leafGraph_adj_some_none, Option.some.injEq]
      exact ⟨fun ha => Subtype.ext (hl a ha.symm).symm, fun ha => by cases ha; exact hw.symm⟩
    | some b => simp

theorem conn_bot_base_eq {V : Type} [Fintype V]
    (F : Finset (Sym2 (V × Fin 2)))
    (hF : ∀ e ∈ F, e ∈ (bunkbed (⊥ : SimpleGraph V)).edgeSet)
    {a b : V × Fin 2} (h : Conn F a b) : a.1 = b.1 := by
  classical
  have ha : ∀ x y, (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).Adj x y →
      x.1 = y.1 := by
    intro x y hxy
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    have hm : s(x, y) ∈ F := hxy.1
    have hb : (bunkbed (⊥ : SimpleGraph V)).Adj x y := by
      simpa using hF _ hm
    simp only [bunkbed, SimpleGraph.fromRel_adj, SimpleGraph.bot_adj, and_false, or_false] at hb
    rcases hb.2 with h | h
    · exact h.1
    · exact h.1.symm
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hxy _ ih => exact (ha _ _ hxy).trans ih

theorem forestWeight_bot_conn_eq_zero {V : Type} [Fintype V]
    (lam : ℝ) (z : V → ℝ) {u v : V} (huv : u ≠ v) (i j : Fin 2) :
    forestWeight (⊥ : SimpleGraph V) lam z (fun F => Conn F (u, i) (v, j)) = 0 := by
  classical
  unfold forestWeight graphWeight
  apply Finset.sum_eq_zero
  intro F hF
  apply if_neg
  intro h
  exact huv (conn_bot_base_eq F (fun e he => by
    simpa using Finset.mem_powerset.mp hF he) h.2)

theorem gap_bot_nonneg {V : Type} [Fintype V] {lam : ℝ} (hlam : 0 ≤ lam)
    {z : V → ℝ} (hz : ∀ v, 0 ≤ z v) (u v : V) :
    0 ≤ gap (⊥ : SimpleGraph V) lam z u v := by
  by_cases h : u = v
  · subst v; exact gap_self_nonneg _ hlam hz u
  · simp [gap, forestWeight_bot_conn_eq_zero lam z h]

end Arboreal

namespace Arboreal

open scoped BigOperators

lemma graphWeight_congr_weight {X : Type} [Fintype X] (H : SimpleGraph X)
    (w w' : Sym2 X → ℝ) (E : Finset (Sym2 X) → Prop)
    (hw : ∀ a b, H.Adj a b → w s(a,b) = w' s(a,b)) :
    graphWeight H w E = graphWeight H w' E := by
  classical
  unfold graphWeight
  apply Finset.sum_congr rfl
  intro F hF
  split_ifs
  · apply Finset.prod_congr rfl
    intro e he
    have heH := (Finset.mem_powerset.mp hF) he
    induction e using Sym2.inductionOn with
    | hf a b => exact hw a b (by simpa using heH)
  · rfl

lemma edgeWeight_update_rung {V : Type} [DecidableEq V] (lam : ℝ) (z : V → ℝ)
    (w : V) (t : ℝ) (a b : V × Fin 2) (hab : a ≠ b) :
    Function.update (edgeWeight lam z) s((w,0),(w,1)) (z w+t) s(a,b) =
      edgeWeight lam (Function.update z w (z w+t)) s(a,b) := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  by_cases habase : a = b
  · subst b
    fin_cases i <;> fin_cases j <;>
      simp_all [edgeWeight_mk, Function.update_apply, Sym2.eq_iff]
  · have he : s((a,i),(b,j)) ≠ s((w,0),(w,1)) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact habase ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
      · exact habase ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
    simp [Function.update_of_ne he, edgeWeight_mk, habase]

lemma graphWeight_update_rung {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) (z : V → ℝ) (w : V) (t : ℝ)
    (E : Finset (Sym2 (V × Fin 2)) → Prop) :
    graphWeight (bunkbed G)
      (Function.update (edgeWeight lam z) s((w,0),(w,1)) (z w+t)) E =
      forestWeight G lam (Function.update z w (z w+t)) E := by
  apply graphWeight_congr_weight
  intro a b hab
  exact edgeWeight_update_rung lam z w t a b hab.ne

lemma update_pullback {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X ↪ Y) (w : Y → ℝ) (e : X) (t : ℝ) :
    (fun a => Function.update w (f e) (w (f e)+t) (f a)) =
      Function.update (fun a => w (f a)) e (w (f e)+t) := by
  funext a
  by_cases ha : a = e
  · subst a; simp
  · simp [Function.update_of_ne ha, Function.update_of_ne (f.injective.ne ha)]

lemma graphWeight_lift_conn {V : Type} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) (z : Option V → ℝ) (a b : V × Fin 2) :
    graphWeight ((bunkbed G).map liftVertex) (edgeWeight lam z)
      (fun F => Conn F (liftVertex a) (liftVertex b)) =
      forestWeight G lam (fun v => z (some v)) (fun F => Conn F a b) := by
  rw [graphWeight_lift]
  congr 1
  funext F
  exact propext (Conn_map liftVertex F a b)

lemma graphWeight_lift_update_conn {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) (z : Option V → ℝ) (w : V) (t : ℝ)
    (a b : V × Fin 2) :
    graphWeight ((bunkbed G).map liftVertex)
      (Function.update (edgeWeight lam z) s((some w,0),(some w,1)) (z (some w)+t))
      (fun F => Conn F (liftVertex a) (liftVertex b)) =
      forestWeight G lam (Function.update (fun v => z (some v)) w (z (some w)+t))
        (fun F => Conn F a b) := by
  classical
  rw [graphWeight_map]
  have hw := update_pullback (liftVertex (V := V)).sym2Map (edgeWeight lam z)
    s((w,0),(w,1)) t
  have he : (liftVertex (V := V)).sym2Map s((w,0),(w,1)) = s((some w,0),(some w,1)) := rfl
  have hew : edgeWeight lam z (liftVertex.sym2Map s((w,0),(w,1))) = z (some w) := by simp
  rw [hew, he] at hw
  simp only [edgeWeight_lift] at hw
  rw [hw, graphWeight_update_rung]
  congr 1
  funext F
  exact propext (Conn_map liftVertex F a b)

lemma observable_join {X : Type} [Fintype X] (H : SimpleGraph X) (w : Sym2 X → ℝ)
    (u v p q : X) :
    observable H w (fun G => joinIndicator G u v p q) =
      graphWeight H w (fun F => ¬ Conn F u v ∧
        (SimpleGraph.fromEdgeSet (F : Set (Sym2 X)) ⊔ SimpleGraph.edge u v).Reachable p q) := by
  classical
  unfold observable graphWeight joinIndicator Conn
  apply Finset.sum_congr rfl
  intro F _
  simp only [mul_ite, mul_one, mul_zero]
  congr 1

lemma graphWeight_lift_join {V : Type} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) (z : Option V → ℝ) (u v p q : V × Fin 2) :
    observable ((bunkbed G).map liftVertex) (edgeWeight lam z)
      (fun H => joinIndicator H (liftVertex u) (liftVertex v) (liftVertex p) (liftVertex q)) =
      forestWeight G lam (fun v => z (some v)) (fun F => ¬ Conn F u v ∧
        (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2))) ⊔
          SimpleGraph.edge u v).Reachable p q) := by
  rw [observable_join, graphWeight_lift]
  congr 1
  funext F
  apply propext
  simp only [Conn, fromEdgeSet_map, ArborealGadget.reachable_sup_edge_iff,
    reachable_map_iff]

lemma graphWeight_conn_update_observable {X : Type} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (w : Sym2 X → ℝ)
    (u v p q : X) (he : H.Adj u v) (t : ℝ) :
    graphWeight H (Function.update w s(u,v) (w s(u,v)+t)) (fun F => Conn F p q) =
      graphWeight H w (fun F => Conn F p q) +
        t * observable H w (fun G => joinIndicator G u v p q) := by
  classical
  rw [graphWeight_conn_update H w u v p q he t]
  congr 2
  unfold observable
  apply Finset.sum_congr (congrArg Finset.powerset (by ext e; simp))
  intro F _
  rfl

private lemma factor_update (A B W J : ℝ) (hA : A ≠ 0) :
    A*W+B*J = A*(W+(B/A)*J) := by
  field_simp

set_option maxHeartbeats 500000 in
lemma leaf_old_conn {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) (z : Option V → ℝ) (w : V)
    (hA : leafFactor lam (z none) ≠ 0) (a b : V × Fin 2) :
    forestWeight (leafGraph G (some w)) lam z
      (fun F => Conn F (liftVertex a) (liftVertex b)) =
      leafFactor lam (z none) *
        forestWeight G lam (shiftedRungs lam z w) (fun F => Conn F a b) := by
  classical
  let H := (bunkbed G).map liftVertex
  have he : H.Adj (some w,0) (some w,1) := by
    simp [H, liftGraph_adj_old, bunkbed_adj_iff]
  have hu := graphWeight_conn_update_observable H (edgeWeight lam z)
    (some w,0) (some w,1) (liftVertex a) (liftVertex b) he
    (lam^2*z none/leafFactor lam (z none))
  simp only [edgeWeight_mk, if_true] at hu
  dsimp only [H] at hu
  rw [graphWeight_lift_update_conn] at hu
  unfold forestWeight
  rw [bunkbed_leafGraph]
  rw [graphWeight_gadget_old _ _ (some w,0) (some w,1) (none,0) (none,1)
    (liftVertex a) (liftVertex b)
    (liftGraph_isolated _ 0) (liftGraph_isolated _ 1)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) lam (z none)
    (by simp) (by simp) (by simp)]
  change _ = leafFactor lam (z none) * forestWeight G lam (shiftedRungs lam z w) _
  rw [show shiftedRungs lam z w = Function.update (fun v => z (some v)) w
    (z (some w)+lam^2*z none/leafFactor lam (z none)) from rfl, hu]
  exact factor_update _ _ _ _ hA

lemma leaf_left_conn {V : Type} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) (z : Option V → ℝ) (w v : V) (i : Fin 2) :
    forestWeight (leafGraph G (some w)) lam z (fun F => Conn F (none,0) (some v,i)) =
      lam*(1+lam+z none)*forestWeight G lam (fun a => z (some a)) (fun F => Conn F (w,0) (v,i)) +
      lam*z none*forestWeight G lam (fun a => z (some a)) (fun F => Conn F (w,1) (v,i)) +
      lam^2*z none*forestWeight G lam (fun a => z (some a)) (fun F =>
        ¬ Conn F (w,0) (w,1) ∧
          (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2))) ⊔
            SimpleGraph.edge (w,0) (w,1)).Reachable (w,0) (v,i)) := by
  classical
  unfold forestWeight
  rw [bunkbed_leafGraph]
  rw [graphWeight_gadget_left _ _ (some w,0) (some w,1) (none,0) (none,1) (some v,i)
    (liftGraph_isolated _ 0) (liftGraph_isolated _ 1)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) lam (z none) (by simp) (by simp) (by simp)]
  have h0 := graphWeight_lift_conn G lam z (w,0) (v,i)
  have h1 := graphWeight_lift_conn G lam z (w,1) (v,i)
  have hj := graphWeight_lift_join G lam z (w,0) (w,1) (w,0) (v,i)
  simp only [liftVertex_apply] at h0 h1 hj
  rw [h0, h1, hj]
  rfl

lemma gap_leaf_old {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) (z : Option V → ℝ) (w u v : V)
    (hA : leafFactor lam (z none) ≠ 0) :
    gap (leafGraph G (some w)) lam z (some u) (some v) =
      leafFactor lam (z none) * gap G lam (shiftedRungs lam z w) u v := by
  unfold gap
  have h0 := leaf_old_conn G lam z w hA (u,0) (v,0)
  have h1 := leaf_old_conn G lam z w hA (u,0) (v,1)
  simp only [liftVertex_apply] at h0 h1
  rw [h0, h1]
  ring

lemma gap_leaf_left {V : Type} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) (z : Option V → ℝ) (w v : V) :
    gap (leafGraph G (some w)) lam z none (some v) =
      lam*(1+lam)*gap G lam (fun a => z (some a)) w v := by
  unfold gap
  rw [leaf_left_conn G lam z w v 0, leaf_left_conn G lam z w v 1]
  have hf0 := forestWeight_flip G lam (fun a => z (some a)) (w,0) (v,1)
  have hf1 := forestWeight_flip G lam (fun a => z (some a)) (w,0) (v,0)
  simp only [flipLevel_zero, flipLevel_one] at hf0 hf1
  rw [hf0, hf1, forestWeight_join_symm G lam (fun a => z (some a)) w v]
  ring

end Arboreal

namespace Arboreal

theorem gap_acyclic : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.IsAcyclic → ∀ (lam : ℝ), 0 < lam → ∀ (z : V → ℝ), (∀ v, 0 ≤ z v) →
      ∀ u v : V, 0 ≤ gap G lam z u v := by
  classical
  suffices hh : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), G.IsAcyclic → ∀ (lam : ℝ), 0 < lam →
      ∀ (z : V → ℝ), (∀ v, 0 ≤ z v) → ∀ u v : V, 0 ≤ gap G lam z u v by
    intro V _ _
    exact hh (Fintype.card V) V rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hcard G hG lam hlam z hz u v
    by_cases hbot : G = ⊥
    · subst G
      exact gap_bot_nonneg hlam.le hz u v
    obtain ⟨l,w,hw,hl⟩ := exists_leaf_of_ne_bot G hG hbot
    let W := {a : V // a ≠ l}
    let e : Option W ≃ V := Equiv.optionSubtypeNe l
    let G' : SimpleGraph W := G.induce {a | a ≠ l}
    let w' : W := ⟨w,hw.ne'⟩
    have hsmall : Fintype.card W < n := by
      rw [← hcard]
      exact Fintype.card_subtype_lt (x := l) (by simp)
    have hi : ∀ (z' : W → ℝ), (∀ a, 0 ≤ z' a) → ∀ a b : W,
        0 ≤ gap G' lam z' a b := by
      intro z' hz' a b
      exact ih (Fintype.card W) hsmall W rfl G' (hG.induce _) lam hlam z' hz' a b
    have he : G.comap e = leafGraph G' (some w') :=
      comap_optionSubtypeNe_eq_leafGraph G l w hw hl
    have hz' : ∀ a : Option W, 0 ≤ (z ∘ e) a := fun a => hz (e a)
    have hA := leafFactor_pos hlam (hz' none)
    have hg : ∀ a b : Option W, 0 ≤ gap (G.comap e) lam (z ∘ e) a b := by
      intro a b
      rw [he]
      cases a with
      | none =>
        cases b with
        | none => exact gap_self_nonneg _ hlam.le hz' none
        | some b =>
          rw [gap_leaf_left]
          exact mul_nonneg (by positivity) (hi _ (fun a => hz' (some a)) w' b)
      | some a =>
        cases b with
        | none =>
          rw [gap_symm, gap_leaf_left]
          exact mul_nonneg (by positivity) (hi _ (fun b => hz' (some b)) w' a)
        | some b =>
          rw [gap_leaf_old _ _ _ _ _ _ hA.ne']
          exact mul_nonneg hA.le (hi _ (shiftedRungs_nonneg hlam hz' w') a b)
    simpa only [gap_comap, Equiv.apply_symm_apply] using hg (e.symm u) (e.symm v)

end Arboreal

namespace Arboreal

theorem uniform_forestWeight {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) (E : Finset (Sym2 (V × Fin 2)) → Prop) :
    forestWeight G lam (fun _ => lam) E = OMA.S_arxiv_2509_18788.forestWeight G lam E := by
  classical
  have hw : edgeWeight lam (fun _ : V => lam) = fun _ => lam := by
    funext e
    induction e using Sym2.inductionOn with
    | hf a b => simp
  unfold forestWeight graphWeight OMA.S_arxiv_2509_18788.forestWeight
  rw [hw]
  apply Finset.sum_congr rfl
  intro F _
  simp

end Arboreal

theorem OMA.solution : OMA.R_arxiv_2509_18788_R2.H1 := by
  intro V _ _ G hG lam hlam u v
  have h := Arboreal.gap_acyclic V G hG lam hlam (fun _ => lam) (fun _ => hlam.le) u v
  unfold Arboreal.gap at h
  rw [Arboreal.uniform_forestWeight, Arboreal.uniform_forestWeight] at h
  exact sub_nonneg.mp h
