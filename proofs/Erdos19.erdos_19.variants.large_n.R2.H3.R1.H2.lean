import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R2_H3_R1
import Mathlib

-- Proof of Erdos19.erdos_19.variants.large_n.R2.H3.R1.H2 (saving full completion given branch reduction)
-- Adapted from https://github.com/plby/lean-proofs (Apache-2.0), src/latest/ErdosProblems/Erdos19/SavingFullCompletion.lean and dependencies.

section
open Finset
namespace Erdos76
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]
def monochromaticTriangles (G : SimpleGraph α) : Finset (Finset α) :=
  G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3
@[simp] lemma mem_monochromaticTriangles {G : SimpleGraph α} {t : Finset α} :
    t ∈ monochromaticTriangles G ↔ G.IsNClique 3 t ∨ Gᶜ.IsNClique 3 t := by
  simp [monochromaticTriangles]
end
end Erdos76
end

section
open Filter Finset
open scoped BigOperators
namespace Erdos76
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]
def fractionalEdgeLoad (G : SimpleGraph α) (w : Finset α → ℝ) (e : Sym2 α) : ℝ :=
  ∑ t ∈ (G.cliqueFinset 3).filter (fun t ↦ e ∈ t.sym2), w t
def IsFractionalPacking (G : SimpleGraph α) (w : Finset α → ℝ) : Prop :=
  (∀ t ∈ G.cliqueFinset 3, 0 ≤ w t) ∧
    ∀ e ∈ G.edgeFinset, fractionalEdgeLoad G w e ≤ 1
def fractionalSize (G : SimpleGraph α) (w : Finset α → ℝ) : ℝ :=
  ∑ t ∈ G.cliqueFinset 3, w t
def fractionalCoveredSize (G : SimpleGraph α) (w : Finset α → ℝ) : ℝ :=
  3 * fractionalSize G w
@[simp] lemma fractionalEdgeLoad_zero (G : SimpleGraph α) (e : Sym2 α) :
    fractionalEdgeLoad G (fun _ ↦ 0) e = 0 := by
  simp [fractionalEdgeLoad]
@[simp] lemma fractionalSize_zero (G : SimpleGraph α) :
    fractionalSize G (fun _ ↦ 0) = 0 := by
  simp [fractionalSize]
def GruslysLetzterFractional : Prop :=
  ∀ n : ℕ, 26 ≤ n → ∀ G : SimpleGraph (Fin n),
    ∃ wR wB : Finset (Fin n) → ℝ,
      IsFractionalPacking G wR ∧ IsFractionalPacking Gᶜ wB ∧
        (((n - 1) ^ 2 / 4 : ℕ) : ℝ) ≤
          fractionalCoveredSize G wR + fractionalCoveredSize Gᶜ wB
lemma GruslysLetzterFractional.apply (h : GruslysLetzterFractional)
    (n : ℕ) (hn : 26 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ wR wB : Finset (Fin n) → ℝ,
      IsFractionalPacking G wR ∧ IsFractionalPacking Gᶜ wB ∧
        (((n - 1) ^ 2 / 4 : ℕ) : ℝ) ≤
          fractionalCoveredSize G wR + fractionalCoveredSize Gᶜ wB :=
  h n hn G
end
end Erdos76
end

section
open Finset
open scoped BigOperators
namespace Erdos76
noncomputable section
open scoped Classical
structure FiniteHypergraph (V E : Type*) where
  vertexSet : Finset V
  support : E → Finset V
  support_subset_vertexSet : ∀ e, support e ⊆ vertexSet
namespace FiniteHypergraph
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
def IsBounded (H : FiniteHypergraph V E) (k : ℕ) : Prop :=
  ∀ e, (H.support e).card ≤ k
def IsUniform (H : FiniteHypergraph V E) (k : ℕ) : Prop :=
  ∀ e, (H.support e).card = k
def totalWeight (_H : FiniteHypergraph V E) (w : E → ℝ) : ℝ :=
  ∑ e, w e
def vertexLoad (H : FiniteHypergraph V E) (w : E → ℝ) (v : V) : ℝ :=
  ∑ e with v ∈ H.support e, w e
def pairLoad (H : FiniteHypergraph V E) (w : E → ℝ) (x y : V) : ℝ :=
  ∑ e with x ∈ H.support e ∧ y ∈ H.support e, w e
def IsMatching (H : FiniteHypergraph V E) (M : Finset E) : Prop :=
  (M : Set E).Pairwise fun e f ↦ Disjoint (H.support e) (H.support f)
omit [DecidableEq E] [DecidableEq V] in
@[simp] lemma totalWeight_zero (H : FiniteHypergraph V E) :
    H.totalWeight (fun _ : E ↦ (0 : ℝ)) = 0 := by
  classical
  simp [totalWeight]
omit [DecidableEq E] in
@[simp] lemma vertexLoad_zero (H : FiniteHypergraph V E) (v : V) :
    H.vertexLoad (fun _ ↦ 0) v = 0 := by
  classical
  simp [vertexLoad]
omit [DecidableEq E] in
@[simp] lemma pairLoad_zero (H : FiniteHypergraph V E) (x y : V) :
    H.pairLoad (fun _ ↦ 0) x y = 0 := by
  classical
  simp [pairLoad]
end FiniteHypergraph
end
end Erdos76
end

section
open Finset
open scoped BigOperators
namespace Erdos76
noncomputable section
open scoped Classical
namespace FiniteHypergraph
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
def supportSet (H : FiniteHypergraph V E) : Finset (Finset V) :=
  univ.image H.support
abbrev SupportIndex (H : FiniteHypergraph V E) := ↑H.supportSet
def collectParallel (H : FiniteHypergraph V E) :
    FiniteHypergraph V H.SupportIndex where
  vertexSet := H.vertexSet
  support s := s.1
  support_subset_vertexSet s := by
    obtain ⟨e, _, he⟩ := mem_image.mp s.2
    simpa [← he] using H.support_subset_vertexSet e
omit [DecidableEq E] in
@[simp] lemma collectParallel_vertexSet (H : FiniteHypergraph V E) :
    H.collectParallel.vertexSet = H.vertexSet := by
  classical
  exact rfl
omit [DecidableEq E] in
@[simp] lemma collectParallel_support (H : FiniteHypergraph V E) (s : H.SupportIndex) :
    H.collectParallel.support s = s.1 := by
  classical
  exact rfl
def supportRepresentative (H : FiniteHypergraph V E) (s : H.SupportIndex) : E :=
  Classical.choose (mem_image.mp s.2)
omit [DecidableEq E] in
@[simp] lemma support_supportRepresentative (H : FiniteHypergraph V E)
    (s : H.SupportIndex) : H.support (H.supportRepresentative s) = s.1 := by
  classical
  exact (Classical.choose_spec (mem_image.mp s.2)).2
omit [DecidableEq E] in
lemma supportRepresentative_injective (H : FiniteHypergraph V E) :
    Function.Injective H.supportRepresentative := by
  classical
  intro s t hst
  apply Subtype.ext
  rw [← support_supportRepresentative H s, ← support_supportRepresentative H t, hst]
def liftCollected (H : FiniteHypergraph V E) (M : Finset H.SupportIndex) : Finset E :=
  M.image H.supportRepresentative
@[simp] lemma card_liftCollected (H : FiniteHypergraph V E) (M : Finset H.SupportIndex) :
    (H.liftCollected M).card = M.card := by
  rw [liftCollected, card_image_iff]
  exact (H.supportRepresentative_injective).injOn
def Conflicts (H : FiniteHypergraph V E) (e f : E) : Prop :=
  e ≠ f ∧ ¬Disjoint (H.support e) (H.support f)
omit [DecidableEq E] [DecidableEq V] [Fintype E] in
lemma Conflicts.symm {H : FiniteHypergraph V E} {e f : E}
    (h : H.Conflicts e f) : H.Conflicts f e := by
  classical
  exact ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩
def collisionCount (H : FiniteHypergraph V E) (S : Finset E) : ℕ :=
  ∑ e ∈ S, (S.filter fun f ↦ H.Conflicts e f).card
def collisionScore (H : FiniteHypergraph V E) (S : Finset E) : ℝ :=
  ∑ e ∈ S, ∑ f ∈ S, if H.Conflicts e f then 1 else 0
omit [DecidableEq E] [DecidableEq V] [Fintype E] in
@[simp] lemma collisionScore_eq_collisionCount (H : FiniteHypergraph V E) (S : Finset E) :
    H.collisionScore S = H.collisionCount S := by
  classical
  simp [collisionScore, collisionCount, sum_boole, Nat.cast_sum]
end FiniteHypergraph
namespace FiniteNibble
variable {E : Type*} [DecidableEq E]
section Hypergraph
variable {V : Type*} [DecidableEq V] [Fintype E]
end Hypergraph
end FiniteNibble
namespace FiniteHypergraph
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
def edgeDegree (H : FiniteHypergraph V E) (v : V) : ℕ :=
  ((Finset.univ : Finset E).filter fun e ↦ v ∈ H.support e).card
def edgePairDegree (H : FiniteHypergraph V E) (u v : V) : ℕ :=
  ((Finset.univ : Finset E).filter fun e ↦ u ∈ H.support e ∧ v ∈ H.support e).card
def conflictDegree (H : FiniteHypergraph V E) (e : E) : ℕ :=
  ((Finset.univ : Finset E).filter fun f ↦ H.Conflicts e f).card
omit [DecidableEq E] in
lemma conflictDegree_le_card_mul {H : FiniteHypergraph V E} {D : ℕ}
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) (e : E) :
    H.conflictDegree e ≤ (H.support e).card * D := by
  classical
  let A : V → Finset E := fun v ↦
    (Finset.univ : Finset E).filter fun f ↦ v ∈ H.support f
  have hsub :
      ((Finset.univ : Finset E).filter fun f ↦ H.Conflicts e f) ⊆
        (H.support e).biUnion A := by
    intro f hf
    have hconf : H.Conflicts e f := (mem_filter.mp hf).2
    obtain ⟨_, hnd⟩ := hconf
    obtain ⟨v, hve, hvf⟩ := not_disjoint_iff.mp hnd
    exact mem_biUnion.mpr ⟨v, hve, by simp [A, hvf]⟩
  calc
    H.conflictDegree e ≤ ((H.support e).biUnion A).card := card_le_card hsub
    _ ≤ ∑ v ∈ H.support e, (A v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ H.support e, D := by
      exact sum_le_sum fun v hv ↦ hdeg v (H.support_subset_vertexSet e hv)
    _ = (H.support e).card * D := by simp
omit [DecidableEq E] in
@[simp] lemma vertexLoad_const_eq_edgeDegree_div (H : FiniteHypergraph V E)
    (D : ℕ) (v : V) :
    H.vertexLoad (fun _ ↦ ((D : ℝ)⁻¹)) v = (H.edgeDegree v : ℝ) / (D : ℝ) := by
  classical
  simp [vertexLoad, edgeDegree, div_eq_mul_inv]
omit [DecidableEq E] [DecidableEq V] in
@[simp] lemma totalWeight_const_inv (H : FiniteHypergraph V E) (D : ℕ) :
    H.totalWeight (fun _ ↦ ((D : ℝ)⁻¹)) =
      (Fintype.card E : ℝ) / (D : ℝ) := by
  classical
  simp [totalWeight, div_eq_mul_inv]
end FiniteHypergraph
end
end Erdos76
end

section
open Finset
open scoped BigOperators
namespace Erdos76
noncomputable section
open scoped Classical
namespace FiniteHypergraph
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
def conflictGraph (H : FiniteHypergraph V E) : SimpleGraph E where
  Adj := H.Conflicts
  symm.symm := by
    intro e f h
    exact h.symm
  loopless.irrefl := by
    intro e h
    exact h.1 rfl
abbrev EdgeColoring (H : FiniteHypergraph V E) (q : ℕ) :=
  H.conflictGraph.Coloring (Fin q)
def EdgeColoring.colorClass {H : FiniteHypergraph V E} {q : ℕ}
    (c : H.EdgeColoring q) (i : Fin q) : Finset E :=
  (univ : Finset E).filter fun e ↦ c e = i
def EdgeColoring.restrictedColorClass {H : FiniteHypergraph V E} {q : ℕ}
    (c : H.EdgeColoring q) (S : Finset E) (i : Fin q) : Finset E :=
  S.filter fun e ↦ c e = i
omit [DecidableEq E] [DecidableEq V] in
@[simp] lemma EdgeColoring.mem_colorClass {H : FiniteHypergraph V E} {q : ℕ}
    (c : H.EdgeColoring q) (i : Fin q) (e : E) :
    e ∈ c.colorClass i ↔ c e = i := by
  classical
  simp [EdgeColoring.colorClass]
omit [DecidableEq E] [DecidableEq V] [Fintype E] in
@[simp] lemma EdgeColoring.mem_restrictedColorClass {H : FiniteHypergraph V E} {q : ℕ}
    (c : H.EdgeColoring q) (S : Finset E) (i : Fin q) (e : E) :
    e ∈ c.restrictedColorClass S i ↔ e ∈ S ∧ c e = i := by
  classical
  simp [EdgeColoring.restrictedColorClass]
end FiniteHypergraph
end
end Erdos76
end

section
open Finset
open scoped BigOperators
namespace Erdos76
noncomputable section
open scoped Classical
namespace PippengerSpencerEdgeColoring
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
abbrev IncidentEdges (H : FiniteHypergraph V E) (v : V) :=
  {e : E // v ∈ H.support e}
omit [DecidableEq E] in
lemma card_incidentEdges (H : FiniteHypergraph V E) (v : V) :
    Fintype.card (IncidentEdges H v) = H.edgeDegree v := by
  classical
  simpa [IncidentEdges, FiniteHypergraph.edgeDegree] using
    (Fintype.card_subtype (fun e : E ↦ v ∈ H.support e))
def incidenceSlot (H : FiniteHypergraph V E) (D : ℕ)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) (v : ↑H.vertexSet) :
    IncidentEdges H v.1 ↪ Fin D where
  toFun e :=
    ⟨(Fintype.equivFin (IncidentEdges H v.1) e).1,
      lt_of_lt_of_le (Fintype.equivFin (IncidentEdges H v.1) e).2
        (by simpa [card_incidentEdges] using hdeg v.1 v.2)⟩
  inj' := by
    intro e f hef
    have hval :
        ((Fintype.equivFin (IncidentEdges H v.1) e).1) =
          ((Fintype.equivFin (IncidentEdges H v.1) f).1) :=
      congrArg (fun i : Fin D ↦ i.1) hef
    exact (Fintype.equivFin (IncidentEdges H v.1)).injective
      (Fin.ext hval)
abbrev PrivateVertex (H : FiniteHypergraph V E) (k q : ℕ) :=
  ↑H.vertexSet × (Fin k × ZMod q)
abbrev GadgetEdge (H : FiniteHypergraph V E) (D q : ℕ) :=
  ↑H.vertexSet × (Fin D × ZMod q)
def gadgetSupport (H : FiniteHypergraph V E) (k q : ℕ)
    (g : GadgetEdge H D q) : Finset (PrivateVertex H k q) :=
  (Finset.univ : Finset (Fin k)).image fun j ↦
    (g.1, (j, g.2.2 + (j.1 : ZMod q) * (g.2.1.1 : ZMod q)))
omit [DecidableEq E] [Fintype E] in
lemma mem_gadgetSupport_iff (H : FiniteHypergraph V E) (k q : ℕ)
    (g : GadgetEdge H D q) (z : PrivateVertex H k q) :
    z ∈ gadgetSupport H k q g ↔
      z.1 = g.1 ∧ z.2.2 = g.2.2 + (z.2.1.1 : ZMod q) * (g.2.1.1 : ZMod q) := by
  classical
  rcases z with ⟨zv, ⟨j, y⟩⟩
  simp only [gadgetSupport, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have hcol : i = j := Fin.ext (congrArg (fun x : PrivateVertex H k q ↦ x.2.1.1) hi)
    subst i
    exact ⟨(congrArg (fun x : PrivateVertex H k q ↦ x.1) hi).symm,
      (congrArg (fun x : PrivateVertex H k q ↦ x.2.2) hi).symm⟩
  · rintro ⟨howner, hvalue⟩
    refine ⟨j, ?_⟩
    apply Prod.ext
    · exact howner.symm
    · apply Prod.ext
      · rfl
      · exact hvalue.symm
omit [DecidableEq E] [Fintype E] in
lemma card_gadgetSupport (H : FiniteHypergraph V E) (k q : ℕ)
    (g : GadgetEdge H D q) : (gadgetSupport H k q g).card = k := by
  classical
  rw [gadgetSupport, card_image_iff.mpr]
  · simp
  · intro i _ j _ hij
    exact Fin.ext (congrArg (fun z : PrivateVertex H k q ↦ z.2.1.1) hij)
def selectedRow (H : FiniteHypergraph V E) (D q : ℕ)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (v : ↑H.vertexSet) (e : IncidentEdges H v.1) : GadgetEdge H D q :=
  (v, (incidenceSlot H D hdeg v e, 0))
def IsSelectedRow (H : FiniteHypergraph V E) (D q : ℕ)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (g : GadgetEdge H D q) : Prop :=
  ∃ e : IncidentEdges H g.1.1, selectedRow H D q hdeg g.1 e = g
abbrev RemainingRow (H : FiniteHypergraph V E) (D q : ℕ)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) :=
  {g : GadgetEdge H D q // ¬ IsSelectedRow H D q hdeg g}
abbrev CompletionEdge (H : FiniteHypergraph V E) (D k q : ℕ)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) :=
  RemainingRow H D q hdeg ⊕ (E × Fin k)
def tradeSupport (H : FiniteHypergraph V E) (D k q : ℕ)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (e : E) (c : Fin k) : Finset (PrivateVertex H k q) :=
  (H.support e).attach.image fun v : ↑(H.support e) ↦
    let v' : ↑H.vertexSet := ⟨v.1, H.support_subset_vertexSet e v.2⟩
    let e' : IncidentEdges H v.1 := ⟨e, v.2⟩
    (v', (c, (c.1 : ZMod q) * ((incidenceSlot H D hdeg v' e').1 : ZMod q)))
omit [DecidableEq E] in
lemma mem_tradeSupport_iff (H : FiniteHypergraph V E) (D k q : ℕ)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) (e : E) (c : Fin k)
    (z : PrivateVertex H k q) :
    z ∈ tradeSupport H D k q hdeg e c ↔
      ∃ hz : z.1.1 ∈ H.support e, z.2.1 = c ∧
        z.2.2 = (c.1 : ZMod q) *
          ((incidenceSlot H D hdeg z.1 ⟨e, hz⟩).1 : ZMod q) := by
  classical
  rcases z with ⟨zv, ⟨j, y⟩⟩
  simp only [tradeSupport, mem_image]
  constructor
  · rintro ⟨v, hv, hz⟩
    have howner : (⟨v.1, H.support_subset_vertexSet e v.2⟩ : ↑H.vertexSet) = zv :=
      congrArg (fun x : PrivateVertex H k q ↦ x.1) hz
    cases howner
    refine ⟨v.2, ?_⟩
    exact ⟨(congrArg (fun x : PrivateVertex H k q ↦ x.2.1) hz).symm,
      (congrArg (fun x : PrivateVertex H k q ↦ x.2.2) hz).symm⟩
  · rintro ⟨hv, hc, hz⟩
    let v : ↑(H.support e) := ⟨zv.1, hv⟩
    refine ⟨v, by simp [v], ?_⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact hc.symm
      · simpa [hc] using hz.symm
omit [DecidableEq E] in
lemma card_tradeSupport (H : FiniteHypergraph V E) (D k q : ℕ)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) (e : E) {c : Fin k} :
    (tradeSupport H D k q hdeg e c).card = (H.support e).card := by
  classical
  rw [tradeSupport, card_image_of_injective]
  · exact card_attach
  · intro u v huv
    exact Subtype.ext (congrArg (fun z : PrivateVertex H k q ↦ z.1.1) huv)
def regularCompletion (H : FiniteHypergraph V E) (D k q : ℕ)
    [NeZero q] (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) :
    FiniteHypergraph (PrivateVertex H k q) (CompletionEdge H D k q hdeg) where
  vertexSet := Finset.univ
  support
    | Sum.inl g => gadgetSupport H k q g.1
    | Sum.inr ec => tradeSupport H D k q hdeg ec.1 ec.2
  support_subset_vertexSet _ := by simp
omit [DecidableEq E] in
@[simp] lemma regularCompletion_vertexSet (H : FiniteHypergraph V E) (D k q : ℕ)
    [NeZero q] (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) :
    (regularCompletion H D k q hdeg).vertexSet = Finset.univ := by
  classical
  exact rfl
omit [DecidableEq E] in
lemma regularCompletion_isUniform {H : FiniteHypergraph V E} {D k q : ℕ}
    [NeZero q] (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (hunif : H.IsUniform k) :
    (regularCompletion H D k q hdeg).IsUniform k := by
  classical
  rintro (g | ⟨e, c⟩)
  · exact card_gadgetSupport H k q g.1
  · rw [regularCompletion, card_tradeSupport, hunif]
def rowThrough (H : FiniteHypergraph V E) (D k q : ℕ)
    (z : PrivateVertex H k q) (s : Fin D) : GadgetEdge H D q :=
  (z.1, (s, z.2.2 - (z.2.1.1 : ZMod q) * (s.1 : ZMod q)))
omit [DecidableEq E] [Fintype E] in
lemma mem_gadgetSupport_rowThrough (H : FiniteHypergraph V E) (D k q : ℕ)
    (z : PrivateVertex H k q) (s : Fin D) :
    z ∈ gadgetSupport H k q (rowThrough H D k q z s) := by
  classical
  rw [mem_gadgetSupport_iff]
  constructor
  · rfl
  · dsimp [rowThrough]
    ring
omit [DecidableEq E] [Fintype E] in
lemma rowThrough_eq_of_mem {H : FiniteHypergraph V E} {D k q : ℕ}
    {z : PrivateVertex H k q} {g : GadgetEdge H D q}
    (hz : z ∈ gadgetSupport H k q g) :
    rowThrough H D k q z g.2.1 = g := by
  classical
  rw [mem_gadgetSupport_iff] at hz
  apply Prod.ext
  · exact hz.1
  · apply Prod.ext
    · rfl
    · dsimp [rowThrough]
      rw [hz.2]
      ring
omit [DecidableEq E] in
lemma mem_tradeSupport_of_selected_rowThrough {H : FiniteHypergraph V E} {D k q : ℕ}
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z : PrivateVertex H k q) (s : Fin D)
    (hs : IsSelectedRow H D q hdeg (rowThrough H D k q z s)) :
    z ∈ tradeSupport H D k q hdeg hs.choose.1 z.2.1 := by
  classical
  rw [mem_tradeSupport_iff]
  let e : IncidentEdges H z.1.1 := hs.choose
  have hrow : selectedRow H D q hdeg z.1 e = rowThrough H D k q z s := hs.choose_spec
  have hslope : incidenceSlot H D hdeg z.1 e = s :=
    congrArg (fun g : GadgetEdge H D q ↦ g.2.1) hrow
  have hintercept : (0 : ZMod q) =
      z.2.2 - (z.2.1.1 : ZMod q) * (s.1 : ZMod q) :=
    congrArg (fun g : GadgetEdge H D q ↦ g.2.2) hrow
  refine ⟨e.2, rfl, ?_⟩
  rw [show (⟨hs.choose.1, e.2⟩ : IncidentEdges H z.1.1) = e from rfl, hslope]
  rw [sub_eq_zero.mp hintercept.symm]
def completionIncidenceSlope {H : FiniteHypergraph V E} (D k q : ℕ) [NeZero q]
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z : PrivateVertex H k q)
    (a : IncidentEdges (regularCompletion H D k q hdeg) z) : Fin D := by
  rcases a with ⟨a, ha⟩
  cases a with
  | inl g => exact g.1.2.1
  | inr ec =>
      change z ∈ tradeSupport H D k q hdeg ec.1 ec.2 at ha
      exact incidenceSlot H D hdeg z.1
        ⟨ec.1, (mem_tradeSupport_iff H D k q hdeg ec.1 ec.2 z).mp ha |>.choose⟩
omit [DecidableEq E] in
@[simp] lemma completionIncidenceSlope_inl {H : FiniteHypergraph V E} (D k q : ℕ)
    [NeZero q] (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z : PrivateVertex H k q) (g : RemainingRow H D q hdeg)
    (hz : z ∈ gadgetSupport H k q g.1) :
    completionIncidenceSlope D k q hdeg z ⟨Sum.inl g, hz⟩ = g.1.2.1 := by
  classical
  rfl
omit [DecidableEq E] in
@[simp] lemma completionIncidenceSlope_inr {H : FiniteHypergraph V E} (D k q : ℕ)
    [NeZero q] (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z : PrivateVertex H k q) (e : E) (c : Fin k)
    (hz : z ∈ tradeSupport H D k q hdeg e c) (he : z.1.1 ∈ H.support e) :
    completionIncidenceSlope D k q hdeg z ⟨Sum.inr (e, c), hz⟩ =
      incidenceSlot H D hdeg z.1 ⟨e, he⟩ := by
  classical
  unfold completionIncidenceSlope
  congr 2
def completionIncidenceOfSlope {H : FiniteHypergraph V E} (D k q : ℕ) [NeZero q]
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z : PrivateVertex H k q) (s : Fin D) :
    IncidentEdges (regularCompletion H D k q hdeg) z :=
  let g := rowThrough H D k q z s
  if hs : IsSelectedRow H D q hdeg g then
    ⟨Sum.inr (hs.choose.1, z.2.1), mem_tradeSupport_of_selected_rowThrough hdeg z s hs⟩
  else
    ⟨Sum.inl ⟨g, hs⟩, mem_gadgetSupport_rowThrough H D k q z s⟩
omit [DecidableEq E] in
lemma completionIncidenceOfSlope_val_neg {H : FiniteHypergraph V E} (D k q : ℕ)
    [NeZero q] (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z : PrivateVertex H k q) (s : Fin D)
    (hs : ¬IsSelectedRow H D q hdeg (rowThrough H D k q z s)) :
    (completionIncidenceOfSlope D k q hdeg z s).1 =
      Sum.inl (⟨rowThrough H D k q z s, hs⟩ : RemainingRow H D q hdeg) := by
  classical
  simp [completionIncidenceOfSlope, hs]
omit [DecidableEq E] in
lemma completionIncidenceOfSlope_val_pos {H : FiniteHypergraph V E} (D k q : ℕ)
    [NeZero q] (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z : PrivateVertex H k q) (s : Fin D)
    (hs : IsSelectedRow H D q hdeg (rowThrough H D k q z s)) :
    (completionIncidenceOfSlope D k q hdeg z s).1 =
      Sum.inr (hs.choose.1, z.2.1) := by
  classical
  simp [completionIncidenceOfSlope, hs]
omit [DecidableEq E] in
lemma completionIncidenceSlope_ofSlope {H : FiniteHypergraph V E} (D k q : ℕ)
    [NeZero q] (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z : PrivateVertex H k q) (s : Fin D) :
    completionIncidenceSlope D k q hdeg z
        (completionIncidenceOfSlope D k q hdeg z s) = s := by
  classical
  by_cases hs : IsSelectedRow H D q hdeg (rowThrough H D k q z s)
  · have hval := completionIncidenceOfSlope_val_pos D k q hdeg z s hs
    have hmem : z ∈ tradeSupport H D k q hdeg hs.choose.1 z.2.1 :=
      mem_tradeSupport_of_selected_rowThrough hdeg z s hs
    have hslope := congrArg (fun g : GadgetEdge H D q ↦ g.2.1) hs.choose_spec
    rw [show completionIncidenceOfSlope D k q hdeg z s =
        ⟨Sum.inr (hs.choose.1, z.2.1), hmem⟩ from Subtype.ext hval]
    rw [completionIncidenceSlope_inr]
    · convert hslope using 1
      · congr 2
      · rfl
    · simpa [rowThrough] using hs.choose.2
  · have hval := completionIncidenceOfSlope_val_neg D k q hdeg z s hs
    have hmem := mem_gadgetSupport_rowThrough H D k q z s
    rw [show completionIncidenceOfSlope D k q hdeg z s =
        ⟨Sum.inl (⟨rowThrough H D k q z s, hs⟩ : RemainingRow H D q hdeg), hmem⟩ from
          Subtype.ext hval]
    exact completionIncidenceSlope_inl D k q hdeg z _ hmem
def completionIncidenceEquivSlope {H : FiniteHypergraph V E} (D k q : ℕ) [NeZero q]
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z : PrivateVertex H k q) :
    IncidentEdges (regularCompletion H D k q hdeg) z ≃ Fin D where
  toFun := completionIncidenceSlope D k q hdeg z
  invFun := completionIncidenceOfSlope D k q hdeg z
  left_inv := by
    rintro ⟨a, ha⟩
    cases a with
    | inl g =>
        have hgmem : z ∈ gadgetSupport H k q g.1 := ha
        have hrow : rowThrough H D k q z g.1.2.1 = g.1 := rowThrough_eq_of_mem hgmem
        have hnsel : ¬IsSelectedRow H D q hdeg (rowThrough H D k q z g.1.2.1) := by
          simpa [hrow] using g.2
        have haeq :
            (⟨Sum.inl g, ha⟩ : IncidentEdges (regularCompletion H D k q hdeg) z) =
              ⟨Sum.inl g, hgmem⟩ := Subtype.ext rfl
        rw [haeq, completionIncidenceSlope_inl]
        apply Subtype.ext
        rw [completionIncidenceOfSlope_val_neg D k q hdeg z _ hnsel]
        exact congrArg Sum.inl (Subtype.ext hrow)
    | inr ec =>
        rcases ec with ⟨e, c⟩
        have ht := (mem_tradeSupport_iff H D k q hdeg e c z).mp ha
        let he : z.1.1 ∈ H.support e := ht.choose
        have hc : z.2.1 = c := ht.choose_spec.1
        have hzval : z.2.2 = (c.1 : ZMod q) *
            ((incidenceSlot H D hdeg z.1 ⟨e, he⟩).1 : ZMod q) := ht.choose_spec.2
        let s : Fin D := incidenceSlot H D hdeg z.1 ⟨e, he⟩
        have hrow : selectedRow H D q hdeg z.1 ⟨e, he⟩ =
            rowThrough H D k q z s := by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · dsimp [selectedRow, rowThrough, s]
              rw [hzval, hc]
              ring
        have hsel : IsSelectedRow H D q hdeg (rowThrough H D k q z s) :=
          ⟨⟨e, he⟩, hrow⟩
        have hslope_a : completionIncidenceSlope D k q hdeg z ⟨Sum.inr (e, c), ha⟩ = s := by
          rw [completionIncidenceSlope_inr D k q hdeg z e c ha he]
        rw [hslope_a]
        apply Subtype.ext
        rw [completionIncidenceOfSlope_val_pos D k q hdeg z s hsel]
        apply congrArg Sum.inr
        apply Prod.ext
        · have hchosen := hsel.choose_spec
          let e2 : IncidentEdges H z.1.1 :=
            ⟨hsel.choose.1, by simpa [rowThrough] using hsel.choose.2⟩
          have hslope : incidenceSlot H D hdeg z.1 e2 = s := by
            have hx := congrArg (fun g : GadgetEdge H D q ↦ g.2.1) hchosen
            change incidenceSlot H D hdeg z.1 _ = s at hx
            have heq : e2 = hsel.choose := Subtype.ext rfl
            rw [heq]
            exact hx
          have he2 : e2 = (⟨e, he⟩ : IncidentEdges H z.1.1) := by
            apply (incidenceSlot H D hdeg z.1).injective
            simpa [s] using hslope
          exact congrArg Subtype.val he2
        · exact hc
  right_inv := completionIncidenceSlope_ofSlope D k q hdeg z
omit [DecidableEq E] in
lemma edgeDegree_regularCompletion {H : FiniteHypergraph V E} {D k q : ℕ} [NeZero q]
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z : PrivateVertex H k q) :
    (regularCompletion H D k q hdeg).edgeDegree z = D := by
  classical
  rw [← card_incidentEdges]
  simpa using Fintype.card_congr (completionIncidenceEquivSlope D k q hdeg z)
lemma fin_natCast_zmod_injective {n q : ℕ} [NeZero q] (hnq : n ≤ q) :
    Function.Injective (fun i : Fin n ↦ (i.1 : ZMod q)) := by
  intro i j hij
  apply Fin.ext
  rw [ZMod.natCast_eq_natCast_iff'] at hij
  simpa [Nat.mod_eq_of_lt (lt_of_lt_of_le i.2 hnq),
    Nat.mod_eq_of_lt (lt_of_lt_of_le j.2 hnq)] using hij
omit [DecidableEq E] [Fintype E] in
lemma gadgetEdge_eq_of_pair_mem {H : FiniteHypergraph V E} {D k q : ℕ}
    [NeZero q] [Fact q.Prime] (hkq : k ≤ q) (hDq : D ≤ q)
    {z z' : PrivateVertex H k q} (hzz' : z ≠ z')
    {g g' : GadgetEdge H D q}
    (hzg : z ∈ gadgetSupport H k q g) (hz'g : z' ∈ gadgetSupport H k q g)
    (hzg' : z ∈ gadgetSupport H k q g') (hz'g' : z' ∈ gadgetSupport H k q g') :
    g = g' := by
  classical
  rw [mem_gadgetSupport_iff] at hzg hz'g hzg' hz'g'
  have hcol : z.2.1 ≠ z'.2.1 := by
    intro hc
    apply hzz'
    apply Prod.ext
    · exact hzg.1.trans hz'g.1.symm
    · apply Prod.ext
      · exact hc
      · rw [hzg.2, hz'g.2, hc]
  have hcastcol : (z.2.1.1 : ZMod q) ≠ (z'.2.1.1 : ZMod q) :=
    (fin_natCast_zmod_injective hkq).ne hcol
  have hdiffg : z.2.2 - z'.2.2 =
      ((z.2.1.1 : ZMod q) - (z'.2.1.1 : ZMod q)) * (g.2.1.1 : ZMod q) := by
    rw [hzg.2, hz'g.2]
    ring
  have hdiffg' : z.2.2 - z'.2.2 =
      ((z.2.1.1 : ZMod q) - (z'.2.1.1 : ZMod q)) * (g'.2.1.1 : ZMod q) := by
    rw [hzg'.2, hz'g'.2]
    ring
  have hmul :
      ((z.2.1.1 : ZMod q) - (z'.2.1.1 : ZMod q)) *
          ((g.2.1.1 : ZMod q) - (g'.2.1.1 : ZMod q)) = 0 := by
    calc
      _ = ((z.2.1.1 : ZMod q) - (z'.2.1.1 : ZMod q)) * (g.2.1.1 : ZMod q) -
          ((z.2.1.1 : ZMod q) - (z'.2.1.1 : ZMod q)) * (g'.2.1.1 : ZMod q) := by ring
      _ = (z.2.2 - z'.2.2) - (z.2.2 - z'.2.2) := by rw [← hdiffg, ← hdiffg']
      _ = 0 := sub_self _
  have hslopeCast : (g.2.1.1 : ZMod q) = (g'.2.1.1 : ZMod q) := by
    rcases mul_eq_zero.mp hmul with hzero | hzero
    · exact (sub_ne_zero.mpr hcastcol) hzero |>.elim
    · exact sub_eq_zero.mp hzero
  have hslope : g.2.1 = g'.2.1 := (fin_natCast_zmod_injective hDq) hslopeCast
  apply Prod.ext
  · exact hzg.1.symm.trans hzg'.1
  · apply Prod.ext
    · exact hslope
    · calc
        g.2.2 = z.2.2 - (z.2.1.1 : ZMod q) * (g.2.1.1 : ZMod q) := by
          rw [hzg.2]
          ring
        _ = z.2.2 - (z.2.1.1 : ZMod q) * (g'.2.1.1 : ZMod q) := by rw [hslope]
        _ = g'.2.2 := by
          rw [hzg'.2]
          ring
omit [DecidableEq E] in
lemma eq_of_mem_tradeSupport_of_same_owner {H : FiniteHypergraph V E} {D k q : ℕ}
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    {e : E} {c : Fin k} {z z' : PrivateVertex H k q}
    (hz : z ∈ tradeSupport H D k q hdeg e c)
    (hz' : z' ∈ tradeSupport H D k q hdeg e c) (howner : z.1 = z'.1) :
    z = z' := by
  classical
  rcases z with ⟨zv, ⟨j, y⟩⟩
  rcases z' with ⟨zv', ⟨j', y'⟩⟩
  simp only at howner
  cases howner
  rw [mem_tradeSupport_iff] at hz hz'
  rcases hz with ⟨hze, hzc, hzval⟩
  rcases hz' with ⟨hz'e, hz'c, hz'val⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact hzc.trans hz'c.symm
    · rw [hzval, hz'val]
abbrev PairEdges (H : FiniteHypergraph V E) (u v : V) :=
  {e : E // u ∈ H.support e ∧ v ∈ H.support e}
omit [DecidableEq E] in
lemma card_pairEdges (H : FiniteHypergraph V E) (u v : V) :
    Fintype.card (PairEdges H u v) = H.edgePairDegree u v := by
  classical
  simpa [PairEdges, FiniteHypergraph.edgePairDegree] using
    (Fintype.card_subtype (fun e : E ↦ u ∈ H.support e ∧ v ∈ H.support e))
omit [DecidableEq E] in
lemma edgePairDegree_regularCompletion_le_one_same_owner
    {H : FiniteHypergraph V E} {D k q : ℕ} [NeZero q] [Fact q.Prime]
    (hkq : k ≤ q) (hDq : D ≤ q)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    {z z' : PrivateVertex H k q} (hzz' : z ≠ z') (howner : z.1 = z'.1) :
    (regularCompletion H D k q hdeg).edgePairDegree z z' ≤ 1 := by
  classical
  rw [← card_pairEdges, Fintype.card_le_one_iff]
  intro a b
  apply Subtype.ext
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  cases a with
  | inl ga =>
      cases b with
      | inl gb =>
          apply congrArg Sum.inl
          apply Subtype.ext
          exact gadgetEdge_eq_of_pair_mem hkq hDq hzz' ha.1 ha.2 hb.1 hb.2
      | inr eb =>
          exact (hzz' (eq_of_mem_tradeSupport_of_same_owner hdeg hb.1 hb.2 howner)).elim
  | inr ea =>
      exact (hzz' (eq_of_mem_tradeSupport_of_same_owner hdeg ha.1 ha.2 howner)).elim
omit [DecidableEq E] [Fintype E] in
lemma owner_eq_of_pair_mem_gadgetSupport {H : FiniteHypergraph V E} {D k q : ℕ}
    {z z' : PrivateVertex H k q} {g : GadgetEdge H D q}
    (hz : z ∈ gadgetSupport H k q g) (hz' : z' ∈ gadgetSupport H k q g) :
    z.1 = z'.1 := by
  classical
  rw [mem_gadgetSupport_iff] at hz hz'
  exact hz.1.trans hz'.1.symm
def pairProjection {H : FiniteHypergraph V E} (D k q : ℕ) [NeZero q]
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z z' : PrivateVertex H k q) (howner : z.1 ≠ z'.1)
    (a : PairEdges (regularCompletion H D k q hdeg) z z') :
    PairEdges H z.1.1 z'.1.1 := by
  rcases a with ⟨a, ha⟩
  cases a with
  | inl g =>
      exact (howner (owner_eq_of_pair_mem_gadgetSupport ha.1 ha.2)).elim
  | inr ec =>
      rcases ec with ⟨e, c⟩
      have hz := (mem_tradeSupport_iff H D k q hdeg e c z).mp ha.1
      have hz' := (mem_tradeSupport_iff H D k q hdeg e c z').mp ha.2
      exact ⟨e, hz.choose, hz'.choose⟩
omit [DecidableEq E] in
lemma pairProjection_injective {H : FiniteHypergraph V E} (D k q : ℕ) [NeZero q]
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (z z' : PrivateVertex H k q) (howner : z.1 ≠ z'.1) :
    Function.Injective (pairProjection D k q hdeg z z' howner) := by
  classical
  intro a b hab
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  cases a with
  | inl ga => exact (howner (owner_eq_of_pair_mem_gadgetSupport ha.1 ha.2)).elim
  | inr ea =>
      cases b with
      | inl gb => exact (howner (owner_eq_of_pair_mem_gadgetSupport hb.1 hb.2)).elim
      | inr eb =>
          rcases ea with ⟨e, c⟩
          rcases eb with ⟨f, d⟩
          have he : e = f := by
            have hval := congrArg Subtype.val hab
            simpa [pairProjection] using hval
          have hc := (mem_tradeSupport_iff H D k q hdeg e c z).mp ha.1 |>.choose_spec.1
          have hd := (mem_tradeSupport_iff H D k q hdeg f d z).mp hb.1 |>.choose_spec.1
          apply Subtype.ext
          apply congrArg Sum.inr
          apply Prod.ext
          · exact he
          · exact hc.symm.trans hd
omit [DecidableEq E] in
lemma edgePairDegree_regularCompletion_le_of_owner_ne
    {H : FiniteHypergraph V E} {D k q : ℕ} [NeZero q]
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    {z z' : PrivateVertex H k q} (howner : z.1 ≠ z'.1) :
    (regularCompletion H D k q hdeg).edgePairDegree z z' ≤
      H.edgePairDegree z.1.1 z'.1.1 := by
  classical
  rw [← card_pairEdges, ← card_pairEdges]
  exact Fintype.card_le_of_injective _ (pairProjection_injective D k q hdeg z z' howner)
def zeroColumn {k : ℕ} (hk : 0 < k) : Fin k := ⟨0, hk⟩
def distinguishedVertex (H : FiniteHypergraph V E) {k q : ℕ} (hk : 0 < k)
    (v : ↑H.vertexSet) : PrivateVertex H k q :=
  (v, (zeroColumn hk, 0))
def originalEdgeEmbedding (H : FiniteHypergraph V E) (D q : ℕ) {k : ℕ} (hk : 0 < k)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) :
    E ↪ CompletionEdge H D k q hdeg where
  toFun e := Sum.inr (e, zeroColumn hk)
  inj' := by intro e f hef; simpa using hef
omit [DecidableEq E] in
lemma distinguishedVertex_mem_originalEdge {H : FiniteHypergraph V E}
    {D k q : ℕ} (hk : 0 < k)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    {e : E} {v : V} (hve : v ∈ H.support e) :
    distinguishedVertex H hk ⟨v, H.support_subset_vertexSet e hve⟩ ∈
      tradeSupport H D k q hdeg e (zeroColumn hk) := by
  classical
  rw [mem_tradeSupport_iff]
  refine ⟨hve, rfl, ?_⟩
  simp [distinguishedVertex, zeroColumn]
def restrict_originalEdgeColoring {H : FiniteHypergraph V E}
    {D k q r : ℕ} [NeZero q] (hk : 0 < k)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (c : (regularCompletion H D k q hdeg).EdgeColoring r) :
    H.EdgeColoring r := by
  refine SimpleGraph.Coloring.mk
    (fun e ↦ c (originalEdgeEmbedding H D q hk hdeg e)) ?_
  intro e f hef
  have hembed : originalEdgeEmbedding H D q hk hdeg e ≠
      originalEdgeEmbedding H D q hk hdeg f :=
    (originalEdgeEmbedding H D q hk hdeg).injective.ne hef.1
  apply c.valid
  refine ⟨hembed, ?_⟩
  intro hdis
  apply hef.2
  rw [Finset.disjoint_left]
  intro v hve hvf
  let ve : ↑H.vertexSet := ⟨v, H.support_subset_vertexSet e hve⟩
  let vf : ↑H.vertexSet := ⟨v, H.support_subset_vertexSet f hvf⟩
  have hve' : distinguishedVertex H hk ve ∈
      tradeSupport H D k q hdeg e (zeroColumn hk) :=
    distinguishedVertex_mem_originalEdge hk hdeg hve
  have hvf' : distinguishedVertex H hk vf ∈
      tradeSupport H D k q hdeg f (zeroColumn hk) :=
    distinguishedVertex_mem_originalEdge hk hdeg hvf
  change Disjoint (tradeSupport H D k q hdeg e (zeroColumn hk))
    (tradeSupport H D k q hdeg f (zeroColumn hk)) at hdis
  have hvtx : distinguishedVertex (q := q) H hk ve = distinguishedVertex H hk vf := by
    simp [distinguishedVertex, ve, vf]
  exact (Finset.disjoint_left.mp hdis) hve' (hvtx.symm ▸ hvf')
end PippengerSpencerEdgeColoring
open PippengerSpencerEdgeColoring
def NearRegularPippengerSpencerEdgeColoring : Prop :=
  ∀ k : ℕ, 0 < k → ∀ epsilon : ℝ, 0 < epsilon →
    ∃ delta : ℝ, 0 < delta ∧ ∃ D₀ : ℕ,
      ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E],
        ∀ (H : FiniteHypergraph V E) (D : ℕ),
          D₀ ≤ D → H.IsUniform k →
          (∀ v ∈ H.vertexSet, (1 - delta) * (D : ℝ) ≤ (H.edgeDegree v : ℝ)) →
          (∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) →
          (∀ u ∈ H.vertexSet, ∀ v ∈ H.vertexSet, u ≠ v →
            (H.edgePairDegree u v : ℝ) < delta * (D : ℝ)) →
          ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (1 + epsilon) * (D : ℝ) ∧
            Nonempty (H.EdgeColoring q)
end
end Erdos76
end

section
open MeasureTheory ProbabilityTheory
namespace Erdos19
noncomputable section
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
lemma integral_uniform_fintype (f : Ω → ℝ) :
    letI : MeasurableSpace Ω := ⊤
    ∫ x, f x ∂(PMF.uniformOfFintype Ω).toMeasure =
      (∑ x, f x) / Fintype.card Ω := by
  let : MeasurableSpace Ω := ⊤
  rw [integral_fintype Integrable.of_finite]
  have hx (x : Ω) :
      (PMF.uniformOfFintype Ω).toMeasure.real {x} =
        (1 : ℝ) / Fintype.card Ω := by
    rw [Measure.real_def, PMF.toMeasure_uniformOfFintype_apply]
    · simp
    · exact MeasurableSpace.measurableSet_top
  simp_rw [hx]
  simp only [smul_eq_mul]
  rw [← Finset.mul_sum]
  ring
lemma finite_hoeffding_mgf (f : Ω → ℝ) {a b t : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc a b) :
    (∑ x, Real.exp (t * (f x - (∑ y, f y) / Fintype.card Ω))) /
        Fintype.card Ω ≤
      Real.exp (((‖b - a‖₊ : ℝ) / 2) ^ 2 * t ^ 2 / 2) := by
  let : MeasurableSpace Ω := ⊤
  let μ := (PMF.uniformOfFintype Ω).toMeasure
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := μ)
    (X := f) measurable_from_top.aemeasurable
    (ae_of_all μ hf)
  have hmgf := hsub.mgf_le t
  rw [mgf, integral_uniform_fintype] at hmgf
  rw [integral_uniform_fintype] at hmgf
  simpa [μ] using hmgf
noncomputable def finiteAverage {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card A
lemma finiteAverage_finSucc {K : Type*} [Fintype K] [Nonempty K]
    (n : ℕ) (f : (Fin (n + 1) → K) → ℝ) :
    finiteAverage f = finiteAverage (fun a : K ↦
      finiteAverage (fun tail : Fin n → K ↦
        f ((Fin.succFunEquiv K n).symm (tail, a)))) := by
  classical
  unfold finiteAverage
  have hsum :
      (∑ x : Fin (n + 1) → K, f x) =
        ∑ a : K, ∑ tail : Fin n → K,
          f ((Fin.succFunEquiv K n).symm (tail, a)) := by
    calc
      (∑ x : Fin (n + 1) → K, f x) =
          ∑ p : (Fin n → K) × K,
            f ((Fin.succFunEquiv K n).symm p) := by
        exact ((Fin.succFunEquiv K n).symm.sum_comp f).symm
      _ = ∑ tail : Fin n → K, ∑ a : K,
          f ((Fin.succFunEquiv K n).symm (tail, a)) :=
        Fintype.sum_prod_type _
      _ = ∑ a : K, ∑ tail : Fin n → K,
          f ((Fin.succFunEquiv K n).symm (tail, a)) := by
        rw [Finset.sum_comm]
  rw [hsum]
  simp only [Fintype.card_fun, Fintype.card_fin, pow_succ,
    Nat.cast_pow, Nat.cast_mul]
  have hK : (Fintype.card K : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  field_simp [hK]
  rw [← Finset.sum_div]
  field_simp [hK]
lemma succFunEquiv_symm_eq_lastCases {K : Type*} (n : ℕ)
    (tail : Fin n → K) (a : K) :
    (Fin.succFunEquiv K n).symm (tail, a) = Fin.lastCases a tail := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.lastCases_last]
    change Fin.append tail (fun _ : Fin 1 ↦ a) (Fin.last n) = a
    rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) by ext; simp]
    exact Fin.append_right tail (fun _ : Fin 1 ↦ a) 0
  · rw [Fin.lastCases_castSucc]
    change Fin.append tail (fun _ : Fin 1 ↦ a) (Fin.castAdd 1 j) = tail j
    exact Fin.append_left tail (fun _ : Fin 1 ↦ a) j
def RealCoordinateLipschitzFin {K : Type*} {n : ℕ}
    (f : (Fin n → K) → ℝ) (c : ℝ) : Prop :=
  ∀ x y i, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c
lemma abs_finiteAverage_sub_le {A : Type*} [Fintype A] [Nonempty A]
    {f g : A → ℝ} {c : ℝ} (h : ∀ x, |f x - g x| ≤ c) :
    |finiteAverage f - finiteAverage g| ≤ c := by
  classical
  let x0 : A := Classical.choice (inferInstance : Nonempty A)
  have hc : 0 ≤ c := (abs_nonneg (f x0 - g x0)).trans (h x0)
  unfold finiteAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div]
  have hcard : |(Fintype.card A : ℝ)| = Fintype.card A := by
    rw [abs_of_nonneg]
    positivity
  rw [hcard]
  have hsum : abs (∑ x : A, (f x - g x)) ≤ ∑ _x : A, c := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _hx ↦ h x)
  have hcardpos : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast Fintype.card_pos
  calc
    abs (∑ x : A, (f x - g x)) / Fintype.card A ≤
        (∑ _x : A, c) / Fintype.card A :=
      div_le_div_of_nonneg_right hsum hcardpos.le
    _ = c := by
      simp [hcardpos.ne']
lemma RealCoordinateLipschitzFin.section
    {K : Type*} {n : ℕ} {f : (Fin (n + 1) → K) → ℝ} {c : ℝ}
    (h : RealCoordinateLipschitzFin f c) (a : K) :
    RealCoordinateLipschitzFin
      (fun tail : Fin n → K ↦ f (Fin.lastCases a tail)) c := by
  intro x y i hxy
  apply h (Fin.lastCases a x) (Fin.lastCases a y) i.castSucc
  intro j hj
  revert hj
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · intro _hj
    simp
  · intro hj
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    apply hxy k
    intro hki
    subst k
    exact hj rfl
lemma RealCoordinateLipschitzFin.sectionAverage_abs_sub_le
    {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    {f : (Fin (n + 1) → K) → ℝ} {c : ℝ}
    (h : RealCoordinateLipschitzFin f c) (a b : K) :
    |finiteAverage (fun tail : Fin n → K ↦ f (Fin.lastCases a tail)) -
      finiteAverage (fun tail : Fin n → K ↦ f (Fin.lastCases b tail))| ≤ c := by
  apply abs_finiteAverage_sub_le
  intro tail
  apply h (Fin.lastCases a tail) (Fin.lastCases b tail) (Fin.last n)
  intro j hj
  revert hj
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · intro hj
    exact (hj rfl).elim
  · intro _hj
    simp
lemma finiteAverage_neg {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) :
    finiteAverage (fun x ↦ -f x) = -finiteAverage f := by
  classical
  unfold finiteAverage
  rw [Finset.sum_neg_distrib]
  ring
lemma finiteAverage_const_mul {A : Type*} [Fintype A] [Nonempty A]
    (a : ℝ) (f : A → ℝ) :
    finiteAverage (fun x ↦ a * f x) = a * finiteAverage f := by
  classical
  unfold finiteAverage
  rw [← Finset.mul_sum]
  ring
lemma finite_boundedDifferences_mgf
    {K : Type*} [Fintype K] [Nonempty K]
    (n : ℕ) (f : (Fin n → K) → ℝ) {c t : ℝ}
    (hc : 0 ≤ c) (hLip : RealCoordinateLipschitzFin f c) :
    finiteAverage (fun x ↦ Real.exp (t * (finiteAverage f - f x))) ≤
      Real.exp (n * c ^ 2 * t ^ 2 / 2) := by
  induction n with
  | zero =>
      have hfun : ∀ x y : Fin 0 → K, x = y := fun x y ↦ Subsingleton.elim _ _
      let x0 : Fin 0 → K := Fin.elim0
      simp [hfun _ x0, finiteAverage]
  | succ n ih =>
      classical
      let sect : K → (Fin n → K) → ℝ := fun a tail ↦
        f (Fin.lastCases a tail)
      let m : K → ℝ := fun a ↦ finiteAverage (sect a)
      have havg : finiteAverage f = finiteAverage m := by
        rw [finiteAverage_finSucc n f]
        apply congrArg finiteAverage
        funext a
        apply congrArg finiteAverage
        funext tail
        rw [succFunEquiv_symm_eq_lastCases]
      have hsection (a : K) : RealCoordinateLipschitzFin (sect a) c := by
        exact hLip.section a
      have hinner (a : K) :
          finiteAverage (fun tail : Fin n → K ↦
            Real.exp (t * (m a - sect a tail))) ≤
            Real.exp (n * c ^ 2 * t ^ 2 / 2) := by
        exact ih (sect a) (hsection a)
      let a0 : K := Classical.choice (inferInstance : Nonempty K)
      have hmabs (a : K) : |m a - m a0| ≤ c := by
        exact hLip.sectionAverage_abs_sub_le a a0
      have hmrange (a : K) :
          -m a ∈ Set.Icc (-m a0 - c) (-m a0 + c) := by
        have habs := (abs_le.mp (hmabs a))
        constructor <;> linarith
      have hHoeff := finite_hoeffding_mgf (fun a : K ↦ -m a)
        (t := t) hmrange
      have hcenter (a : K) :
          -m a - (∑ y : K, -m y) / Fintype.card K =
            finiteAverage f - m a := by
        rw [show (∑ y : K, -m y) / Fintype.card K = -finiteAverage m by
          simpa [finiteAverage] using finiteAverage_neg m]
        rw [havg]
        ring
      have hHoeff' :
          finiteAverage (fun a : K ↦
            Real.exp (t * (finiteAverage f - m a))) ≤
            Real.exp (c ^ 2 * t ^ 2 / 2) := by
        simp_rw [hcenter] at hHoeff
        have hnorm : (‖(-m a0 + c) - (-m a0 - c)‖₊ : ℝ) = 2 * c := by
          rw [show (-m a0 + c) - (-m a0 - c) = 2 * c by ring]
          simp [hc]
        calc
          finiteAverage (fun a : K ↦
              Real.exp (t * (finiteAverage f - m a))) ≤
              Real.exp (((‖(-m a0 + c) - (-m a0 - c)‖₊ : ℝ) / 2) ^ 2 *
                t ^ 2 / 2) := hHoeff
          _ = Real.exp (c ^ 2 * t ^ 2 / 2) := by
            rw [hnorm]
            ring_nf
      rw [finiteAverage_finSucc n
        (fun x ↦ Real.exp (t * (finiteAverage f - f x)))]
      simp_rw [succFunEquiv_symm_eq_lastCases]
      change finiteAverage (fun a : K ↦ finiteAverage (fun tail : Fin n → K ↦
        Real.exp (t * (finiteAverage f - sect a tail)))) ≤ _
      have hfactor (a : K) :
          finiteAverage (fun tail : Fin n → K ↦
            Real.exp (t * (finiteAverage f - sect a tail))) =
            Real.exp (t * (finiteAverage f - m a)) *
              finiteAverage (fun tail : Fin n → K ↦
                Real.exp (t * (m a - sect a tail))) := by
        rw [← finiteAverage_const_mul]
        apply congrArg finiteAverage
        funext tail
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [hfactor]
      calc
        finiteAverage (fun a : K ↦
            Real.exp (t * (finiteAverage f - m a)) *
              finiteAverage (fun tail : Fin n → K ↦
                Real.exp (t * (m a - sect a tail)))) ≤
            finiteAverage (fun a : K ↦
              Real.exp (t * (finiteAverage f - m a)) *
                Real.exp (n * c ^ 2 * t ^ 2 / 2)) := by
          unfold finiteAverage
          apply div_le_div_of_nonneg_right
          · apply Finset.sum_le_sum
            intro a _ha
            exact mul_le_mul_of_nonneg_left (hinner a) (Real.exp_pos _).le
          · positivity
        _ = Real.exp (n * c ^ 2 * t ^ 2 / 2) *
            finiteAverage (fun a : K ↦
              Real.exp (t * (finiteAverage f - m a))) := by
          unfold finiteAverage
          rw [← Finset.sum_mul]
          ring
        _ ≤ Real.exp (n * c ^ 2 * t ^ 2 / 2) *
            Real.exp (c ^ 2 * t ^ 2 / 2) := by
          exact mul_le_mul_of_nonneg_left hHoeff' (Real.exp_pos _).le
        _ = Real.exp ((↑(n + 1) : ℝ) * c ^ 2 * t ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
def finiteLowerTail {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (f : (Fin n → K) → ℝ) (ε : ℝ) : Finset (Fin n → K) :=
  Finset.univ.filter fun x ↦ ε ≤ finiteAverage f - f x
lemma finite_boundedDifferences_lowerTail
    {K : Type*} [Fintype K] [Nonempty K]
    (n : ℕ) (f : (Fin n → K) → ℝ) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε)
    (hn : 0 < n) (hLip : RealCoordinateLipschitzFin f c) :
    ((finiteLowerTail f ε).card : ℝ) / Fintype.card (Fin n → K) ≤
      Real.exp (-ε ^ 2 / (2 * n * c ^ 2)) := by
  classical
  let q : ℝ := Fintype.card (Fin n → K)
  let u : ℝ := ε / (n * c ^ 2)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * c ^ 2 := mul_pos hnR (sq_pos_of_pos hc)
  have hu : 0 ≤ u := div_nonneg hε hden.le
  have hterm (x : Fin n → K) (hx : x ∈ finiteLowerTail f ε) :
      Real.exp (u * ε) ≤ Real.exp (u * (finiteAverage f - f x)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hu
    exact (Finset.mem_filter.mp hx).2
  have hsubset : finiteLowerTail f ε ⊆ Finset.univ := Finset.subset_univ _
  have hsum :
      (finiteLowerTail f ε).card * Real.exp (u * ε) ≤
        ∑ x : Fin n → K, Real.exp (u * (finiteAverage f - f x)) := by
    calc
      (finiteLowerTail f ε).card * Real.exp (u * ε) =
          ∑ _x ∈ finiteLowerTail f ε, Real.exp (u * ε) := by simp
      _ ≤ ∑ x ∈ finiteLowerTail f ε,
          Real.exp (u * (finiteAverage f - f x)) := by
        apply Finset.sum_le_sum
        intro x hx
        exact hterm x hx
      _ ≤ ∑ x : Fin n → K,
          Real.exp (u * (finiteAverage f - f x)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
        intro x _hx _hnot
        exact (Real.exp_pos _).le
  have hmgf := finite_boundedDifferences_mgf n f (t := u) hc.le hLip
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hprobMul :
      (((finiteLowerTail f ε).card : ℝ) / q) * Real.exp (u * ε) ≤
        Real.exp (n * c ^ 2 * u ^ 2 / 2) := by
    calc
      (((finiteLowerTail f ε).card : ℝ) / q) * Real.exp (u * ε) =
          ((finiteLowerTail f ε).card * Real.exp (u * ε)) / q := by ring
      _ ≤ (∑ x : Fin n → K,
          Real.exp (u * (finiteAverage f - f x))) / q :=
        div_le_div_of_nonneg_right hsum hq.le
      _ ≤ Real.exp (n * c ^ 2 * u ^ 2 / 2) := by
        simpa [q, finiteAverage] using hmgf
  calc
    ((finiteLowerTail f ε).card : ℝ) / Fintype.card (Fin n → K) =
        (((finiteLowerTail f ε).card : ℝ) / q) := rfl
    _ ≤ Real.exp (n * c ^ 2 * u ^ 2 / 2) / Real.exp (u * ε) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr hprobMul
    _ = Real.exp (-ε ^ 2 / (2 * n * c ^ 2)) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [u]
      field_simp
      ring
end
end Erdos19
end

section
namespace Erdos19
open scoped ENat
universe u v
lemma exists_avoiding_of_sum_ncard_lt_card {Ω I : Type*}
    [Fintype Ω] [Fintype I] (bad : I → Set Ω)
    (hbad : (∑ i : I, (bad i).ncard) < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i, ω ∉ bad i := by
  by_contra hnone
  push Not at hnone
  have hunion : (⋃ i, bad i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨i, hi⟩ := hnone ω
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hcover : Fintype.card Ω ≤ ∑ i : I, (bad i).ncard := by
    calc
      Fintype.card Ω = (Set.univ : Set Ω).ncard := by simp
      _ = (⋃ i, bad i).ncard := by rw [hunion]
      _ ≤ ∑ i : I, (bad i).ncard := Set.ncard_iUnion_le_of_fintype bad
  omega
lemma finiteAverage_comp_equiv
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (f : B → ℝ) :
    finiteAverage (fun a ↦ f (e a)) = finiteAverage f := by
  unfold finiteAverage
  rw [e.sum_comp, Fintype.card_congr e]
lemma finset_card_mul_le_of_bipartite_degrees {A B : Type*}
    (S : Finset A) (T : Finset B) (R : A → B → Prop) [DecidableRel R]
    (q k : ℕ)
    (hleft : ∀ b ∈ T, q ≤ (S.filter fun a ↦ R a b).card)
    (hright : ∀ a ∈ S, (T.filter fun b ↦ R a b).card ≤ k) :
    T.card * q ≤ S.card * k := by
  classical
  calc
    T.card * q = ∑ _b ∈ T, q := by simp
    _ ≤ ∑ b ∈ T, (S.filter fun a ↦ R a b).card := by
      apply Finset.sum_le_sum
      intro b hb
      exact hleft b hb
    _ = ∑ b ∈ T, ∑ a ∈ S, if R a b then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      simp
    _ = ∑ a ∈ S, ∑ b ∈ T, if R a b then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ a ∈ S, (T.filter fun b ↦ R a b).card := by
      apply Finset.sum_congr rfl
      intro a _
      simp
    _ ≤ ∑ _a ∈ S, k := by
      apply Finset.sum_le_sum
      intro a ha
      exact hright a ha
    _ = S.card * k := by simp
lemma matching_verts_ncard_generic {V : Type*} [Finite V]
    {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite V
  let _ : Fintype M.verts := Fintype.ofFinite M.verts
  let _ : Fintype M.edgeSet := Fintype.ofFinite M.edgeSet
  have hfiber (y : M.edgeSet) :
      ((Finset.univ : Finset M.verts).filter (fun x ↦ hM.toEdge x = y)).card = 2 := by
    rcases y with ⟨⟨u, v⟩, huv⟩
    have hadj : M.Adj u v := SimpleGraph.Subgraph.mem_edgeSet.mp huv
    have hpre := hM.toEdge_preimage_singleton hadj
    have hfilter :
        (Finset.univ : Finset M.verts).filter
            (fun x ↦ hM.toEdge x = ⟨s(u, v), huv⟩) =
          {⟨u, hadj.fst_mem⟩, ⟨v, hadj.snd_mem⟩} := by
      ext w
      have hw := Set.ext_iff.mp hpre w
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_insert_iff] using hw
    rw [hfilter]
    simp [Subtype.ext_iff, hadj.ne]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset M.verts))
    (t := (Finset.univ : Finset M.edgeSet))
    (f := hM.toEdge) (fun _ _ ↦ Finset.mem_univ _)
  calc
    M.verts.ncard = Fintype.card M.verts := (Set.fintypeCard_eq_ncard _).symm
    _ = (Finset.univ : Finset M.verts).card := by simp
    _ = ∑ y ∈ (Finset.univ : Finset M.edgeSet),
        ((Finset.univ : Finset M.verts).filter (fun x ↦ hM.toEdge x = y)).card := hsum
    _ = ∑ _y ∈ (Finset.univ : Finset M.edgeSet), 2 := by
      apply Finset.sum_congr rfl
      intro y _
      exact hfiber y
    _ = 2 * Fintype.card M.edgeSet := by simp [Nat.mul_comm]
    _ = 2 * M.edgeSet.ncard := by rw [Set.fintypeCard_eq_ncard]
lemma maximum_matching_unmatched_pairwise_not_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (hmax : ∀ N : G.Subgraph, N.IsMatching →
      N.edgeSet.ncard ≤ M.edgeSet.ncard) :
    M.vertsᶜ.Pairwise fun v w ↦ ¬ G.Adj v w := by
  classical
  let := Fintype.ofFinite V
  intro v hv w hw hvw hadj
  let P := G.subgraphOfAdj hadj
  have hP : P.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hadj
  have hsupports : Disjoint M.support P.support := by
    rw [hM.support_eq_verts, show P.support = {v, w} by
      simp [P]]
    rw [Set.disjoint_left]
    intro x hxM hxpair
    rcases hxpair with (rfl | rfl)
    · exact hv hxM
    · exact hw hxM
  let N := M ⊔ P
  have hN : N.IsMatching := hM.sup hP hsupports
  have hnew : s(v, w) ∉ M.edgeSet := by
    intro hedge
    have hMadj : M.Adj v w := SimpleGraph.Subgraph.mem_edgeSet.mp hedge
    exact hv (M.edge_vert hMadj)
  have hNcard : N.edgeSet.ncard = M.edgeSet.ncard + 1 := by
    rw [show N.edgeSet = M.edgeSet ∪ P.edgeSet from
      SimpleGraph.Subgraph.edgeSet_sup]
    rw [show P.edgeSet = {s(v, w)} by
      simp [P]]
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hnew]
  have := hmax N hN
  omega
def AgreeAwayFrom {A K : Type*} (f g : A → K) (x : A) : Prop :=
  ∀ y, y ≠ x → f y = g y
lemma AgreeAwayFrom.symm {A K : Type*} {f g : A → K} {x : A}
    (h : AgreeAwayFrom f g x) : AgreeAwayFrom g f x := by
  intro y hy
  exact (h y hy).symm
def cliqueGraph {V : Type u} (s : Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ∈ s ∧ y ∈ s
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩
structure Configuration (n : ℕ) (V : Type u) [Fintype V] where
  blocks : Fin n → Finset V
  card_blocks : ∀ i, (blocks i).card = n
  edge_disjoint : Pairwise fun i j ↦
    Disjoint (cliqueGraph (blocks i : Set V)) (cliqueGraph (blocks j : Set V))
  covers : ∀ v, ∃ i, v ∈ blocks i
namespace Configuration
variable {n : ℕ} {V : Type u} [Fintype V]
end Configuration
structure IndexedHypergraph (X : Type u) (E : Type*) where
  edge : E → Set X
namespace IndexedHypergraph
variable {X : Type u} {E : Type*}
def IsLinear (H : IndexedHypergraph X E) : Prop :=
  ∀ ⦃e f : E⦄, e ≠ f → (H.edge e ∩ H.edge f).Subsingleton
structure EdgeColoring (H : IndexedHypergraph X E) (κ : Type*) where
  color : E → κ
  valid : ∀ ⦃e f : E⦄, e ≠ f → (H.edge e ∩ H.edge f).Nonempty → color e ≠ color f
instance {H : IndexedHypergraph X E} {κ : Type*} : CoeFun (H.EdgeColoring κ) fun _ ↦ E → κ :=
  ⟨EdgeColoring.color⟩
def EdgeColorable (H : IndexedHypergraph X E) (k : ℕ) : Prop :=
  Nonempty (H.EdgeColoring (Fin k))
def neighborSet (H : IndexedHypergraph X E) (e : E) : Set E :=
  {f | e ≠ f ∧ (H.edge e ∩ H.edge f).Nonempty}
end IndexedHypergraph
abbrev SetHypergraph (X : Type u) := Set (Set X)
namespace SetHypergraph
variable {X : Type u}
noncomputable instance instFintypeEdges [Fintype X] (H : SetHypergraph X) : Fintype H :=
  Fintype.ofFinite H
structure EdgeColoring (H : SetHypergraph X) (κ : Type*) where
  color : H → κ
  valid : ∀ ⦃e f : H⦄, e ≠ f → (e.1 ∩ f.1).Nonempty → color e ≠ color f
instance {H : SetHypergraph X} {κ : Type*} : CoeFun (H.EdgeColoring κ) fun _ ↦ H → κ :=
  ⟨EdgeColoring.color⟩
def IsLinear (H : SetHypergraph X) : Prop :=
  H.Pairwise fun e f ↦ (e ∩ f).Subsingleton
def incidentEdges (H : SetHypergraph X) (x : X) : Set H :=
  {e | x ∈ e.1}
noncomputable instance instFintypeIncidentEdges [Fintype X]
    (H : SetHypergraph X) (x : X) : Fintype (H.incidentEdges x) :=
  Fintype.ofFinite (H.incidentEdges x)
lemma edge_vertex_incidence_bound [Finite X] (H : SetHypergraph X)
    (S : Finset H) (bad : Finset X)
    [DecidableRel fun (x : X) (e : H) ↦ x ∈ e.1]
    (q k : ℕ)
    (hedge : ∀ e ∈ S, q ≤ (bad.filter fun x ↦ x ∈ e.1).card)
    (hvertex : ∀ x ∈ bad, (S.filter fun e ↦ x ∈ e.1).card ≤ k) :
    S.card * q ≤ bad.card * k := by
  classical
  let := Fintype.ofFinite X
  exact finset_card_mul_le_of_bipartite_degrees bad S
    (fun x e ↦ x ∈ e.1) q k hedge hvertex
lemma sum_incident_ncard_sub_one_le [Fintype X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (x : X) :
    (∑ e : H.incidentEdges x, (e.1.1.ncard - 1)) ≤ Fintype.card X - 1 := by
  classical
  let Fiber (e : H.incidentEdges x) := (e.1.1 \ {x} : Set X)
  let code (p : Σ e : H.incidentEdges x, Fiber e) : (Set.univ \ {x} : Set X) :=
    ⟨p.2.1, ⟨Set.mem_univ _, p.2.2.2⟩⟩
  have code_injective : Function.Injective code := by
    intro p q hcode
    have hpoint : p.2.1 = q.2.1 := congrArg Subtype.val hcode
    have hedge : p.1.1 = q.1.1 := by
      apply Subtype.ext
      by_contra hpq
      have hsub : (p.1.1.1 ∩ q.1.1.1).Subsingleton :=
        hlinear p.1.1.2 q.1.1.2 hpq
      have hxmem : x ∈ p.1.1.1 ∩ q.1.1.1 := ⟨p.1.2, q.1.2⟩
      have hypmem : p.2.1 ∈ p.1.1.1 ∩ q.1.1.1 := by
        refine ⟨p.2.2.1, ?_⟩
        rw [hpoint]
        exact q.2.2.1
      exact p.2.2.2 (hsub hypmem hxmem)
    have hindex : p.1 = q.1 := Subtype.ext hedge
    apply Sigma.ext hindex
    exact (Subtype.heq_iff_coe_eq (fun z ↦ by rw [hindex])).2 hpoint
  let embedding : (Σ e : H.incidentEdges x, Fiber e) ↪
      (Set.univ \ {x} : Set X) := ⟨code, code_injective⟩
  have hcard := Fintype.card_le_of_embedding embedding
  have hdiff (e : H.incidentEdges x) :
      (e.1.1 \ {x}).ncard = e.1.1.ncard - 1 := by
    have hex : x ∈ e.1.1 := e.2
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hex)]
    simp
  calc
    (∑ e : H.incidentEdges x, (e.1.1.ncard - 1)) =
        ∑ e : H.incidentEdges x, Fintype.card (Fiber e) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Set.fintypeCard_eq_ncard, hdiff]
    _ = Fintype.card (Σ e : H.incidentEdges x, Fiber e) := by
      rw [Fintype.card_sigma]
    _ ≤ Fintype.card (Set.univ \ {x} : Set X) := hcard
    _ = (Set.univ \ {x} : Set X).ncard := Set.fintypeCard_eq_ncard _
    _ = Fintype.card X - 1 := by
      rw [Set.ncard_sdiff (show ({x} : Set X) ⊆ Set.univ by simp)]
      simp
lemma incidentEdges_ncard_mul_sub_one_le [Fintype X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (x : X) (r : ℕ)
    (hsize : ∀ e ∈ H.incidentEdges x, r ≤ e.1.ncard) :
    (H.incidentEdges x).ncard * (r - 1) ≤ Fintype.card X - 1 := by
  classical
  calc
    (H.incidentEdges x).ncard * (r - 1) =
        ∑ _e ∈ (H.incidentEdges x).toFinset, (r - 1) := by
      rw [Set.ncard_eq_toFinset_card']
      simp
    _ ≤ ∑ e ∈ (H.incidentEdges x).toFinset, (e.1.ncard - 1) := by
      apply Finset.sum_le_sum
      intro e he
      exact Nat.sub_le_sub_right (hsize e (Set.mem_toFinset.mp he)) 1
    _ = ∑ e : H.incidentEdges x, (e.1.1.ncard - 1) := by
      exact Finset.sum_subtype (H.incidentEdges x).toFinset
        (fun e ↦ Set.mem_toFinset) (fun e ↦ e.1.ncard - 1)
    _ ≤ Fintype.card X - 1 := H.sum_incident_ncard_sub_one_le hlinear x
lemma incidentSubfamily_ncard_mul_sub_one_le [Fintype X]
    (H : SetHypergraph X) (hlinear : H.IsLinear) (S : Set H) (x : X) (r : ℕ)
    (hincident : S ⊆ H.incidentEdges x)
    (hsize : ∀ e ∈ S, r ≤ e.1.ncard) :
    S.ncard * (r - 1) ≤ Fintype.card X - 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have hfin : S.toFinset ⊆ (H.incidentEdges x).toFinset := by
    intro e he
    exact Set.mem_toFinset.mpr (hincident (Set.mem_toFinset.mp he))
  calc
    S.ncard * (r - 1) = ∑ _e ∈ S.toFinset, (r - 1) := by
      rw [Set.ncard_eq_toFinset_card']
      simp
    _ ≤ ∑ e ∈ S.toFinset, (e.1.ncard - 1) := by
      apply Finset.sum_le_sum
      intro e he
      exact Nat.sub_le_sub_right (hsize e (Set.mem_toFinset.mp he)) 1
    _ ≤ ∑ e ∈ (H.incidentEdges x).toFinset, (e.1.ncard - 1) :=
      Finset.sum_le_sum_of_subset hfin
    _ = ∑ e : H.incidentEdges x, (e.1.1.ncard - 1) := by
      exact Finset.sum_subtype (H.incidentEdges x).toFinset
        (fun e ↦ Set.mem_toFinset) (fun e ↦ e.1.ncard - 1)
    _ ≤ Fintype.card X - 1 := H.sum_incident_ncard_sub_one_le hlinear x
def neighborEdges (H : SetHypergraph X) (e : H) : Set H :=
  {f | e ≠ f ∧ (e.1 ∩ f.1).Nonempty}
noncomputable instance instFintypeNeighborEdges [Fintype X]
    (H : SetHypergraph X) (e : H) : Fintype (H.neighborEdges e) :=
  Fintype.ofFinite (H.neighborEdges e)
def commonNeighborEdges (H : SetHypergraph X) (e f : H) : Set H :=
  H.neighborEdges e ∩ H.neighborEdges f
def IsUseful (H : SetHypergraph X) (n : ℕ) (e f : H) : Prop :=
  e ≠ f ∧ (e.1 ∩ f.1).Nonempty ∧ (H.commonNeighborEdges e f).ncard ≤ n - 2
lemma IsUseful.symm {H : SetHypergraph X} {n : ℕ} {e f : H}
    (h : H.IsUseful n e f) : H.IsUseful n f e := by
  refine ⟨h.1.symm, ?_, ?_⟩
  · simpa [Set.inter_comm] using h.2.1
  · simpa [commonNeighborEdges, Set.inter_comm] using h.2.2
def EdgeColorable (H : SetHypergraph X) (k : ℕ) : Prop :=
  Nonempty (H.EdgeColoring (Fin k))
lemma EdgeColorable.mono {H : SetHypergraph X} {k l : ℕ}
    (hcolor : H.EdgeColorable k) (hkl : k ≤ l) : H.EdgeColorable l := by
  obtain ⟨c⟩ := hcolor
  refine ⟨{ color := fun e ↦ Fin.castLE hkl (c e), valid := ?_ }⟩
  intro e f hef hinter hsame
  exact c.valid hef hinter (Fin.castLE_injective hkl hsame)
def IsMatching (H : SetHypergraph X) (M : Set H) : Prop :=
  M.Pairwise fun (e f : H) ↦ Disjoint e.1 f.1
def coveredVertices (H : SetHypergraph X) (M : Set H) : Set X :=
  ⋃ e ∈ M, e.1
def IsCoverBoundedColoring (H : SetHypergraph X) {K : Type*}
    (color : H → K) (A : ℕ) : Prop :=
  ∀ k : K,
    ({e : H | color e = k} : Set H).ncard ≤ 1 ∨
      (H.coveredVertices {e : H | color e = k}).ncard ≤ A
theorem edgeColorable_union (A B : SetHypergraph X) {k l : ℕ}
    (hA : A.EdgeColorable k) (hB : B.EdgeColorable l) :
    (A ∪ B).EdgeColorable (k + l) := by
  classical
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  let color (e : ↥(A ∪ B)) : Fin (k + l) :=
    if heA : e.1 ∈ A then
      finSumFinEquiv (Sum.inl (cA ⟨e.1, heA⟩))
    else
      finSumFinEquiv (Sum.inr (cB ⟨e.1, e.2.resolve_left heA⟩))
  refine ⟨{ color := color, valid := ?_ }⟩
  intro e f hef hinter hsame
  by_cases heA : e.1 ∈ A
  · by_cases hfA : f.1 ∈ A
    · have hsubne : (⟨e.1, heA⟩ : A) ≠ ⟨f.1, hfA⟩ := by
        intro h
        apply hef
        apply Subtype.ext
        exact congrArg (fun z : A ↦ z.1) h
      have hca := cA.valid hsubne hinter
      apply hca
      have hsum :
          (Sum.inl (cA ⟨e.1, heA⟩) : Fin k ⊕ Fin l) =
            Sum.inl (cA ⟨f.1, hfA⟩) :=
        finSumFinEquiv.injective (by simpa [color, heA, hfA] using hsame)
      exact Sum.inl_injective hsum
    · have hsum :
          (Sum.inl (cA ⟨e.1, heA⟩) : Fin k ⊕ Fin l) =
            Sum.inr (cB ⟨f.1, f.2.resolve_left hfA⟩) :=
        finSumFinEquiv.injective (by simpa [color, heA, hfA] using hsame)
      exact Sum.inl_ne_inr hsum
  · by_cases hfA : f.1 ∈ A
    · have hsum :
          (Sum.inr (cB ⟨e.1, e.2.resolve_left heA⟩) : Fin k ⊕ Fin l) =
            Sum.inl (cA ⟨f.1, hfA⟩) :=
        finSumFinEquiv.injective (by simpa [color, heA, hfA] using hsame)
      exact Sum.inr_ne_inl hsum
    · have hsubne :
          (⟨e.1, e.2.resolve_left heA⟩ : B) ≠
            ⟨f.1, f.2.resolve_left hfA⟩ := by
        intro h
        apply hef
        apply Subtype.ext
        exact congrArg (fun z : B ↦ z.1) h
      have hcb := cB.valid hsubne hinter
      apply hcb
      have hsum :
          (Sum.inr (cB ⟨e.1, e.2.resolve_left heA⟩) : Fin k ⊕ Fin l) =
            Sum.inr (cB ⟨f.1, f.2.resolve_left hfA⟩) :=
        finSumFinEquiv.injective (by simpa [color, heA, hfA] using hsame)
      exact Sum.inr_injective hsum
def OrderedPairsInSet (s : Set X) :=
  {p : X × X // p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2}
noncomputable instance instFintypeOrderedPairsInSet [Fintype X] (s : Set X) :
    Fintype (OrderedPairsInSet s) := by
  letI : Finite (OrderedPairsInSet s) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite (OrderedPairsInSet s)
lemma card_orderedPairsInSet [Fintype X] (s : Set X) :
    Fintype.card (OrderedPairsInSet s) =
      s.ncard * (s.ncard - 1) := by
  classical
  let pairEquiv :
      OrderedPairsInSet s ≃ Σ x : s, {y : s // y ≠ x} :=
    { toFun := fun p ↦
        ⟨⟨p.1.1, p.2.1⟩,
          ⟨⟨p.1.2, p.2.2.1⟩,
            fun h ↦ p.2.2.2 (congrArg Subtype.val h).symm⟩⟩
      invFun := fun p ↦
        ⟨(p.1.1, p.2.1.1), p.1.2, p.2.1.2,
          fun h ↦ p.2.2 (Subtype.ext h.symm)⟩
      left_inv := by
        intro p
        apply Subtype.ext
        rfl
      right_inv := by
        intro p
        apply Sigma.ext rfl
        exact heq_of_eq (Subtype.ext rfl) }
  calc
    Fintype.card (OrderedPairsInSet s) = Fintype.card (Σ x : s, {y : s // y ≠ x}) :=
      Fintype.card_congr pairEquiv
    _ = ∑ x : s, Fintype.card {y : s // y ≠ x} := Fintype.card_sigma
    _ = ∑ _x : s, (Fintype.card s - 1) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.card_subtype_compl (fun y : s ↦ y = x)]
      simp
    _ = Fintype.card s * (Fintype.card s - 1) := by simp
    _ = s.ncard * (s.ncard - 1) := by rw [Set.fintypeCard_eq_ncard]
lemma sum_ncard_mul_sub_one_le [Fintype X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) :
    (∑ e : H, e.1.ncard * (e.1.ncard - 1)) ≤
      Fintype.card X * (Fintype.card X - 1) := by
  classical
  let Fiber (s : Set X) := OrderedPairsInSet s
  let code (p : Σ e : H, Fiber e.1) : Fiber (Set.univ : Set X) :=
    ⟨p.2.1, by simp only [Set.mem_univ, ne_eq, true_and]; exact p.2.2.2.2⟩
  have code_injective : Function.Injective code := by
    intro p q hcode
    have hpairs : p.2.1 = q.2.1 := congrArg Subtype.val hcode
    have hedge : p.1 = q.1 := by
      apply Subtype.ext
      by_contra hpq
      have hsub : (p.1.1 ∩ q.1.1).Subsingleton :=
        hlinear p.1.2 q.1.2 hpq
      have hfirst : p.2.1.1 ∈ p.1.1 ∩ q.1.1 := by
        refine ⟨p.2.2.1, ?_⟩
        have hq := q.2.2.1
        rw [← congrArg Prod.fst hpairs] at hq
        exact hq
      have hsecond : p.2.1.2 ∈ p.1.1 ∩ q.1.1 := by
        refine ⟨p.2.2.2.1, ?_⟩
        have hq := q.2.2.2.1
        rw [← congrArg Prod.snd hpairs] at hq
        exact hq
      exact p.2.2.2.2 (hsub hfirst hsecond)
    apply Sigma.ext hedge
    exact (Subtype.heq_iff_coe_eq (fun z ↦ by rw [hedge])).2 hpairs
  let embedding : (Σ e : H, Fiber e.1) ↪ Fiber (Set.univ : Set X) :=
    ⟨code, code_injective⟩
  have hcard := Fintype.card_le_of_embedding embedding
  calc
    (∑ e : H, e.1.ncard * (e.1.ncard - 1)) =
        ∑ e : H, Fintype.card (Fiber e.1) := by
      apply Finset.sum_congr rfl
      intro e _
      exact (card_orderedPairsInSet e.1).symm
    _ = Fintype.card (Σ e : H, Fiber e.1) := by rw [Fintype.card_sigma]
    _ ≤ Fintype.card (Fiber (Set.univ : Set X)) := hcard
    _ = (Set.univ : Set X).ncard * ((Set.univ : Set X).ncard - 1) :=
      card_orderedPairsInSet Set.univ
    _ = Fintype.card X * (Fintype.card X - 1) := by simp
end SetHypergraph
namespace IndexedHypergraph
variable {X : Type u} {E : Type*}
end IndexedHypergraph
namespace Configuration
variable {n : ℕ} {V : Type u} [Fintype V]
end Configuration
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
lemma exists_matching_maximizing {V : Type*} [Finite V]
    (G : SimpleGraph V) (score : G.Subgraph → ℕ) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      ∀ N : G.Subgraph, N.IsMatching → score N ≤ score M := by
  classical
  let := Fintype.ofFinite V
  let matchings : Finset G.Subgraph := Finset.univ.filter Subgraph.IsMatching
  have hbottom : (⊥ : G.Subgraph).IsMatching := by
    intro v hv
    simp at hv
  have hnonempty : matchings.Nonempty := by
    exact ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbottom⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image matchings score hnonempty
  exact ⟨M, (Finset.mem_filter.mp hM).2,
    fun N hN ↦ hmax N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)⟩
lemma matching_delete_endpoints {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) {a b : V} (hab : M.Adj a b) :
    (M.deleteVerts {a, b}).IsMatching := by
  intro x hx
  change x ∈ M.verts ∧ x ∉ ({a, b} : Set V) at hx
  obtain ⟨y, hxy, huniq⟩ := hM hx.1
  have hy : y ∉ ({a, b} : Set V) := by
    intro hy
    rcases hy with (rfl | rfl)
    · have hxb : x = b := hM.eq_of_adj_right hxy hab.symm
      exact hx.2 (by simp [hxb])
    · have hxa : x = a := hM.eq_of_adj_right hxy hab
      exact hx.2 (by simp [hxa])
  refine ⟨y, ?_, ?_⟩
  · exact Subgraph.deleteVerts_adj.mpr ⟨hx.1, hx.2, hxy.snd_mem, hy, hxy⟩
  · intro z hz
    exact huniq z (Subgraph.deleteVerts_adj.mp hz).2.2.2.2
theorem exists_matching_covering_of_neighbor_ncard_ge
    {V : Type*} [Finite V] (G : SimpleGraph V) (U : Set V)
    (hdegree : ∀ u ∈ U, U.ncard ≤ (G.neighborSet u).ncard) :
    ∃ M : G.Subgraph, M.IsMatching ∧ U ⊆ M.verts := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨M, hM, hmax⟩ := exists_matching_maximizing G
    (fun N ↦ (N.verts ∩ U).ncard)
  refine ⟨M, hM, ?_⟩
  intro u hu
  by_contra huM
  have improve (N : G.Subgraph) (hN : N.IsMatching)
      (hkeep : M.verts ∩ U ⊆ N.verts) (hnew : u ∈ N.verts) : False := by
    have hsub : insert u (M.verts ∩ U) ⊆ N.verts ∩ U := by
      intro x hx
      rcases hx with (rfl | hx)
      · exact ⟨hnew, hu⟩
      · exact ⟨hkeep hx, hx.2⟩
    have hnot : u ∉ M.verts ∩ U := fun h ↦ huM h.1
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_insert_of_notMem hnot] at hcard
    have hbound := hmax N hN
    omega
  have hmates (v : V) (huv : G.Adj u v) : ∃ w, w ∈ U ∧ M.Adj v w := by
    let P : G.Subgraph := G.subgraphOfAdj huv
    have hP : P.IsMatching := Subgraph.IsMatching.subgraphOfAdj huv
    have hPverts : P.verts = {u, v} := by simp [P]
    have hPcover : P.support = {u, v} := by simp [P]
    have hvM : v ∈ M.verts := by
      by_contra hvM
      have hdisjoint : Disjoint M.support P.support := by
        rw [hM.support_eq_verts, hPcover, Set.disjoint_left]
        intro x hx hxP
        rcases hxP with (rfl | rfl)
        · exact huM hx
        · exact hvM hx
      have hN : (M ⊔ P).IsMatching := hM.sup hP hdisjoint
      apply improve (M ⊔ P) hN
      · intro x hx
        exact Or.inl hx.1
      · apply Or.inr
        rw [hPverts]
        exact Or.inl rfl
    obtain ⟨w, hvw, _⟩ := hM hvM
    by_cases hwU : w ∈ U
    · exact ⟨w, hwU, hvw⟩
    · exfalso
      let M' : G.Subgraph := M.deleteVerts {v, w}
      have hM' : M'.IsMatching := matching_delete_endpoints M hM hvw
      have hdisjoint : Disjoint M'.support P.support := by
        rw [hM'.support_eq_verts, hPcover, Set.disjoint_left]
        intro x hx hxP
        change x ∈ M.verts ∧ x ∉ ({v, w} : Set V) at hx
        rcases hxP with (rfl | rfl)
        · exact huM hx.1
        · exact hx.2 (Or.inl rfl)
      have hN : (M' ⊔ P).IsMatching := hM'.sup hP hdisjoint
      apply improve (M' ⊔ P) hN
      · intro x hx
        by_cases hxv : x = v
        · apply Or.inr
          rw [hPverts]
          exact Or.inr hxv
        · apply Or.inl
          refine ⟨hx.1, ?_⟩
          intro hxpair
          rcases hxpair with (hxv' | hxw)
          · exact hxv hxv'
          · exact hwU (hxw ▸ hx.2)
      · apply Or.inr
        rw [hPverts]
        exact Or.inl rfl
  have hm : ∀ v : G.neighborSet u, ∃ w, w ∈ U ∧ M.Adj v.1 w := by
    intro v
    exact hmates v.1 v.2
  choose mate hmateU hmateAdj using hm
  let f : G.neighborSet u → (U \ {u} : Set V) := fun v ↦
    ⟨mate v, hmateU v, fun h ↦ huM (h ▸ (hmateAdj v).snd_mem)⟩
  have hf : Function.Injective f := by
    intro v w h
    have hsame : mate v = mate w := congrArg Subtype.val h
    have hvw : M.Adj v.1 (mate w) := by
      rw [← hsame]
      exact hmateAdj v
    exact Subtype.ext (hM.eq_of_adj_right hvw (hmateAdj w))
  let _ : Fintype (G.neighborSet u) := Fintype.ofFinite _
  let _ : Fintype (U \ {u} : Set V) := Fintype.ofFinite _
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Set.fintypeCard_eq_ncard] at hcard
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hu), Set.ncard_singleton] at hcard
  have hpos : 0 < U.ncard := (Set.ncard_pos (Set.toFinite U)).mpr ⟨u, hu⟩
  have hdeg := hdegree u hu
  omega
theorem exists_matching_covering_with_buffer
    {V : Type*} [Finite V] (G : SimpleGraph V) (A B : Set V) (d : ℕ)
    (hdisjoint : Disjoint A B) (hbuffer : d ≤ B.ncard)
    (hmissing : ∀ u ∈ A, ((A ∪ B) \ G.neighborSet u).ncard ≤ d) :
    ∃ M : G.Subgraph, M.IsMatching ∧ A ⊆ M.verts ∧ M.verts ⊆ A ∪ B ∧
      ∀ x y, M.Adj x y → x ∈ A ∨ y ∈ A := by
  classical
  let := Fintype.ofFinite V
  let J : SimpleGraph V := {
    Adj := fun x y ↦ G.Adj x y ∧ x ∈ A ∪ B ∧ y ∈ A ∪ B ∧ (x ∈ A ∨ y ∈ A)
    symm := ⟨by
      intro x y h
      exact ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
    loopless := ⟨by
      intro x h
      exact h.1.ne rfl⟩ }
  have hdegree : ∀ u ∈ A, A.ncard ≤ (J.neighborSet u).ncard := by
    intro u hu
    have heq : J.neighborSet u = (A ∪ B) ∩ G.neighborSet u := by
      ext v
      change (G.Adj u v ∧ u ∈ A ∪ B ∧ v ∈ A ∪ B ∧ (u ∈ A ∨ v ∈ A)) ↔
        v ∈ A ∪ B ∧ G.Adj u v
      constructor
      · exact fun h ↦ ⟨h.2.2.1, h.1⟩
      · exact fun h ↦ ⟨h.2, Or.inl hu, h.1, Or.inl hu⟩
    rw [heq]
    have hcard := Set.ncard_inter_add_ncard_sdiff_eq_ncard (A ∪ B) (G.neighborSet u)
    rw [Set.ncard_union_eq hdisjoint] at hcard
    have hmiss := hmissing u hu
    omega
  obtain ⟨M, hM, hcover⟩ := exists_matching_covering_of_neighbor_ncard_ge J A hdegree
  let N : G.Subgraph := {
    verts := M.verts
    Adj := M.Adj
    adj_sub := fun h ↦ (M.adj_sub h).1
    edge_vert := M.edge_vert
    symm := M.symm }
  refine ⟨N, hM, hcover, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hxy, _⟩ := hM hx
    exact (M.adj_sub hxy).2.1
  · intro x y hxy
    exact (M.adj_sub hxy).2.2.2
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
theorem exists_matching_rotation_with_edge_control {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    {u v w : V} (hu : u ∉ M.verts) (hvw : M.Adj v w) (huv : G.Adj u v) :
    ∃ N : G.Subgraph, N.IsMatching ∧
      N.verts = insert u (M.verts \ {w}) ∧ N.edgeSet.ncard = M.edgeSet.ncard ∧
      N.edgeSet ⊆ M.edgeSet ∪ {s(u, v)} ∧
      (∀ x y, M.Adj x y → x ≠ v → x ≠ w → y ≠ v → y ≠ w → N.Adj x y) := by
  classical
  let := Fintype.ofFinite V
  let R := M.deleteVerts {v, w}
  let P := G.subgraphOfAdj huv
  have hR : R.IsMatching := matching_delete_endpoints M hM hvw
  have hP : P.IsMatching := Subgraph.IsMatching.subgraphOfAdj huv
  have hPv : P.verts = {u, v} := by simp [P]
  have hRP : Disjoint R.support P.support := by
    rw [hR.support_eq_verts, hP.support_eq_verts, hPv, Set.disjoint_left]
    intro x hx hxP
    change x ∈ M.verts ∧ x ∉ ({v, w} : Set V) at hx
    rcases hxP with (rfl | rfl)
    · exact hu hx.1
    · exact hx.2 (Or.inl rfl)
  let N := R ⊔ P
  have hN : N.IsMatching := hR.sup hP hRP
  have hverts : N.verts = insert u (M.verts \ {w}) := by
    ext x
    change (x ∈ M.verts ∧ x ∉ ({v, w} : Set V)) ∨ x ∈ P.verts ↔ _
    rw [hPv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff, not_or]
    constructor
    · rintro (hx | hx)
      · exact Or.inr ⟨hx.1, hx.2.2⟩
      · rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨hvw.fst_mem, hvw.ne⟩
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · by_cases hxv : x = v
        · exact Or.inr (Or.inr hxv)
        · exact Or.inl ⟨hx.1, hxv, hx.2⟩
  have hcard : N.verts.ncard = M.verts.ncard := by
    rw [hverts, Set.ncard_insert_of_notMem (fun hx ↦ hu hx.1),
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr hvw.snd_mem), Set.ncard_singleton]
    have hpos := (Set.ncard_pos (Set.toFinite M.verts)).mpr
      (show M.verts.Nonempty from ⟨w, hvw.snd_mem⟩)
    omega
  refine ⟨N, hN, hverts, ?_, ?_, ?_⟩
  · rw [matching_verts_ncard_generic N hN, matching_verts_ncard_generic M hM] at hcard
    omega
  · have hRedge : R.edgeSet ⊆ M.edgeSet :=
      Subgraph.edgeSet_mono (show R ≤ M from Subgraph.deleteVerts_le)
    have hPedge : P.edgeSet = {s(u, v)} := by simp [P]
    change (R ⊔ P).edgeSet ⊆ _
    rw [Subgraph.edgeSet_sup, hPedge]
    exact Set.union_subset_union_left _ hRedge
  · intro x y hxy hxv hxw hyv hyw
    change R.Adj x y ∨ P.Adj x y
    left
    exact Subgraph.deleteVerts_adj.mpr
      ⟨hxy.fst_mem, fun h ↦ h.elim hxv hxw,
        hxy.snd_mem, fun h ↦ h.elim hyv hyw, hxy⟩
theorem exists_matching_rotation {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    {u v w : V} (hu : u ∉ M.verts) (hvw : M.Adj v w) (huv : G.Adj u v) :
    ∃ N : G.Subgraph, N.IsMatching ∧
      N.verts = insert u (M.verts \ {w}) ∧ N.edgeSet.ncard = M.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨N, hN, hNv, hNc, _, _⟩ := exists_matching_rotation_with_edge_control M hM hu hvw huv
  exact ⟨N, hN, hNv, hNc⟩
theorem exists_matching_maximizing_edges_and_coverage {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) (U : Set V) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) ∧
      (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard = M.edgeSet.ncard →
        (N.verts ∩ U).ncard ≤ (M.verts ∩ U).ncard) := by
  classical
  let := Fintype.ofFinite V
  let score (N : G.Subgraph) :=
    (Fintype.card V + 1) * N.edgeSet.ncard + (N.verts ∩ U).ncard
  obtain ⟨M, hM, hscore⟩ := exists_matching_maximizing G score
  have hcover : (M.verts ∩ U).ncard ≤ Fintype.card V := by
    have hs := Set.ncard_le_ncard (Set.subset_univ (M.verts ∩ U))
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using hs
  refine ⟨M, hM, ?_, ?_⟩
  · intro N hN
    have hs := hscore N hN
    dsimp only [score] at hs
    by_contra hlarge
    have hm : M.edgeSet.ncard + 1 ≤ N.edgeSet.ncard := by omega
    have hp := Nat.mul_le_mul_left (Fintype.card V + 1) hm
    nlinarith only [hp, hs, hcover]
  · intro N hN hcard
    have hs := hscore N hN
    dsimp only [score] at hs
    rw [hcard] at hs
    omega
end Erdos19
end

section
open Finset
namespace Erdos19
namespace Vizing
noncomputable section
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
abbrev PartialColoring (V : Type u) (K : Type*) := Sym2 V → Option K
def IsProper (G : SimpleGraph V) {K : Type*} (C : PartialColoring V K) : Prop :=
  ∀ ⦃u v w : V⦄ ⦃a : K⦄, G.Adj u v → G.Adj u w →
    C s(u, v) = some a → C s(u, w) = some a → v = w
def Missing (G : SimpleGraph V) {K : Type*} (C : PartialColoring V K)
    (v : V) (a : K) : Prop :=
  ∀ w, G.Adj v w → C s(v, w) ≠ some a
def coloredEdges (G : SimpleGraph V) {K : Type*} (C : PartialColoring V K) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ (C e).isSome
@[simp] lemma mem_coloredEdges (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (e : Sym2 V) :
    e ∈ coloredEdges G C ↔ e ∈ G.edgeSet ∧ (C e).isSome := by
  simp [coloredEdges]
omit [Fintype V] in
lemma missing_iff_not_exists (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (v : V) (a : K) :
    Missing G C v a ↔ ¬ ∃ w, G.Adj v w ∧ C s(v, w) = some a := by
  simp only [Missing, not_exists, not_and]
def bichromGraph (G : SimpleGraph V) {K : Type*} (C : PartialColoring V K)
    (a b : K) : SimpleGraph V :=
  SimpleGraph.fromRel fun v w ↦
    G.Adj v w ∧ (C s(v, w) = some a ∨ C s(v, w) = some b)
omit [Fintype V] in
@[simp] lemma bichromGraph_adj (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (a b : K) (v w : V) :
    (bichromGraph G C a b).Adj v w ↔
      G.Adj v w ∧ (C s(v, w) = some a ∨ C s(v, w) = some b) := by
  simp only [bichromGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (h | h)⟩
    · exact h
    · exact ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩
  · intro h
    exact ⟨h.1.ne, Or.inl h⟩
lemma bichromGraph_degree_le_two (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (hC : IsProper G C) (a b : K) (v : V) :
    (bichromGraph G C a b).degree v ≤ 2 := by
  let f : (bichromGraph G C a b).neighborFinset v → Fin 2 := fun w ↦
    if C s(v, w.1) = some a then 0 else 1
  have hf : Function.Injective f := by
    intro w z hwz
    apply Subtype.ext
    have hw := (bichromGraph_adj G C a b v w.1).1
      ((bichromGraph G C a b).mem_neighborFinset v w.1 |>.1 w.2)
    have hz := (bichromGraph_adj G C a b v z.1).1
      ((bichromGraph G C a b).mem_neighborFinset v z.1 |>.1 z.2)
    by_cases hwa : C s(v, w.1) = some a
    · have hza : C s(v, z.1) = some a := by
        by_contra hn
        have hw0 : f w = 0 := by simp [f, hwa]
        have hz1 : f z = 1 := by simp [f, hn]
        omega
      exact hC hw.1 hz.1 hwa hza
    · have hwb : C s(v, w.1) = some b := hw.2.resolve_left hwa
      have hza : ¬ C s(v, z.1) = some a := by
        by_contra hz'
        have hw1 : f w = 1 := by simp [f, hwa]
        have hz0 : f z = 0 := by simp [f, hz']
        omega
      have hzb : C s(v, z.1) = some b := hz.2.resolve_left hza
      exact hC hw.1 hz.1 hwb hzb
  simpa only [SimpleGraph.degree, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf
lemma bichromGraph_degree_le_one_of_missing (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (hC : IsProper G C) {a b : K} {v : V}
    (ha : Missing G C v a) :
    (bichromGraph G C a b).degree v ≤ 1 := by
  by_contra hdeg
  have htwo : 2 ≤ (bichromGraph G C a b).degree v := by omega
  obtain ⟨w, hw, z, hz, hwz⟩ :=
    Finset.one_lt_card.1 (by simpa only [SimpleGraph.degree, Nat.lt_iff_add_one_le] using htwo)
  have hwB := (bichromGraph_adj G C a b v w).1
    ((bichromGraph G C a b).mem_neighborFinset v w |>.1 hw)
  have hzB := (bichromGraph_adj G C a b v z).1
    ((bichromGraph G C a b).mem_neighborFinset v z |>.1 hz)
  have hwc : C s(v, w) = some b := hwB.2.resolve_left (ha w hwB.1)
  have hzc : C s(v, z) = some b := hzB.2.resolve_left (ha z hzB.1)
  exact hwz (hC hwB.1 hzB.1 hwc hzc)
lemma not_three_endpoints {H : SimpleGraph V} (hconn : H.Connected)
    (hmax : ∀ v, H.degree v ≤ 2) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : H.degree x ≤ 1) (hy : H.degree y ≤ 1) (hz : H.degree z ≤ 1) : False := by
  let S : Finset V := {x, y, z}
  have hScard : S.card = 3 := by simp [S, hxy, hxz, hyz]
  have hpoint : ∀ v ∈ (univ : Finset V),
      H.degree v + (if v ∈ S then 1 else 0) ≤ 2 := by
    intro v _
    by_cases hv : v ∈ S
    · simp only [S, mem_insert, mem_singleton] at hv
      rcases hv with (rfl | rfl | rfl)
      · rw [if_pos (by simp [S])]
        omega
      · rw [if_pos (by simp [S])]
        omega
      · rw [if_pos (by simp [S])]
        omega
    · simp [hv, hmax v]
  have hsum := Finset.sum_le_sum hpoint
  have hindicator : (∑ v : V, if v ∈ S then 1 else 0) = S.card := by simp
  have hconst : (∑ _v : V, 2) = 2 * Fintype.card V := by simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib, hindicator, hconst, hScard] at hsum
  have hupper : (∑ v, H.degree v) + 3 ≤ 2 * Fintype.card V := hsum
  have hlower : Fintype.card V ≤ H.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] using
      hconn.card_vert_le_card_edgeSet_add_one
  have hhandshake := H.sum_degrees_eq_twice_card_edges
  omega
omit [Fintype V] in
lemma bichrom_component_not_three_missing [Finite V] (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (hC : IsProper G C) {a b : K}
    (Q : (bichromGraph G C a b).ConnectedComponent)
    {x y z : V} (hxQ : x ∈ Q.supp) (hyQ : y ∈ Q.supp) (hzQ : z ∈ Q.supp)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : Missing G C x a) (hy : Missing G C y b)
    (hz : Missing G C z b) : False := by
  classical
  let := Fintype.ofFinite V
  let B := bichromGraph G C a b
  let xx : Q := ⟨x, hxQ⟩
  let yy : Q := ⟨y, hyQ⟩
  let zz : Q := ⟨z, hzQ⟩
  have hdegree (v : Q) : Q.toSimpleGraph.degree v = B.degree v.1 := by
    convert B.degree_induce_of_neighborSet_subset (fun w hw => Q.mem_supp_of_adj_mem_supp v.2 hw) <;>
      rfl
  have hBcomm : bichromGraph G C a b = bichromGraph G C b a := by
    ext v w
    simp only [bichromGraph_adj]
    tauto
  apply not_three_endpoints Q.connected_toSimpleGraph
      (fun v ↦ (hdegree v).trans_le
        (bichromGraph_degree_le_two G C hC a b v.1))
      (x := xx) (y := yy) (z := zz)
      (by simpa [xx, yy] using hxy) (by simpa [xx, zz] using hxz)
      (by simpa [yy, zz] using hyz)
  · rw [hdegree]
    exact bichromGraph_degree_le_one_of_missing G C hC hx
  · rw [hdegree]
    change (bichromGraph G C a b).degree y ≤ 1
    have hd := bichromGraph_degree_le_one_of_missing G C hC (a := b) (b := a) hy
    exact (congrArg (fun H : SimpleGraph V ↦ H.degree y) hBcomm).trans_le hd
  · rw [hdegree]
    change (bichromGraph G C a b).degree z ≤ 1
    have hd := bichromGraph_degree_le_one_of_missing G C hC (a := b) (b := a) hz
    exact (congrArg (fun H : SimpleGraph V ↦ H.degree z) hBcomm).trans_le hd
def Touches (S : Set V) (e : Sym2 V) : Prop := ∃ v, v ∈ S ∧ v ∈ e
omit [Fintype V] in
@[simp] lemma touches_s (S : Set V) (u v : V) :
    Touches S s(u, v) ↔ u ∈ S ∨ v ∈ S := by
  constructor
  · rintro ⟨w, hwS, hw⟩
    rcases Sym2.mem_iff.mp hw with (rfl | rfl)
    · exact Or.inl hwS
    · exact Or.inr hwS
  · rintro (hu | hv)
    · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
    · exact ⟨v, hv, Sym2.mem_mk_right u v⟩
def swapOption {K : Type*} [DecidableEq K] (a b : K) (o : Option K) : Option K :=
  o.map (Equiv.swap a b)
lemma swapOption_injective {K : Type*} [DecidableEq K] (a b : K) :
    Function.Injective (swapOption a b) := by
  exact Option.map_injective (Equiv.swap a b).injective
@[simp] lemma swapOption_none {K : Type*} [DecidableEq K] (a b : K) :
    swapOption a b none = none := rfl
@[simp] lemma swapOption_some_left {K : Type*} [DecidableEq K] (a b : K) :
    swapOption a b (some a) = some b := by simp [swapOption]
@[simp] lemma swapOption_some_right {K : Type*} [DecidableEq K] (a b : K) :
    swapOption a b (some b) = some a := by simp [swapOption]
lemma swapOption_fixed {K : Type*} [DecidableEq K] {a b : K} {o : Option K}
    (ha : o ≠ some a) (hb : o ≠ some b) : swapOption a b o = o := by
  rcases o with (_ | k)
  · rfl
  · simp only [swapOption, Option.map_some, Option.some.injEq]
    exact Equiv.swap_apply_of_ne_of_ne (by simpa using ha) (by simpa using hb)
def kempeSwapOn (G : SimpleGraph V) {K : Type*} [DecidableEq K] (C : PartialColoring V K)
    (a b : K) (Q : (bichromGraph G C a b).ConnectedComponent) :
    PartialColoring V K := fun e ↦
  if Touches Q.supp e then swapOption a b (C e) else C e
omit [Fintype V] in
lemma kempeSwapOn_incident_of_mem [Finite V] (G : SimpleGraph V) {K : Type*} [DecidableEq K]
    (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) {v w : V}
    (hv : v ∈ Q.supp) :
    kempeSwapOn G C a b Q s(v, w) = swapOption a b (C s(v, w)) := by
  classical
  let := Fintype.ofFinite V
  simp [kempeSwapOn, hv]
omit [Fintype V] in
lemma kempeSwapOn_incident_of_not_mem [Finite V] (G : SimpleGraph V) {K : Type*}
    [DecidableEq K] (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) {v w : V}
    (hv : v ∉ Q.supp) (hvw : G.Adj v w) :
    kempeSwapOn G C a b Q s(v, w) = C s(v, w) := by
  classical
  let := Fintype.ofFinite V
  rw [kempeSwapOn]
  split_ifs with ht
  · rw [touches_s] at ht
    have hw : w ∈ Q.supp := ht.resolve_left hv
    apply swapOption_fixed
    · intro hc
      have hB : (bichromGraph G C a b).Adj w v :=
        (bichromGraph_adj G C a b w v).2
          ⟨hvw.symm, Or.inl (by simpa [Sym2.eq_swap] using hc)⟩
      exact hv (Q.mem_supp_of_adj_mem_supp hw hB)
    · intro hc
      have hB : (bichromGraph G C a b).Adj w v :=
        (bichromGraph_adj G C a b w v).2
          ⟨hvw.symm, Or.inr (by simpa [Sym2.eq_swap] using hc)⟩
      exact hv (Q.mem_supp_of_adj_mem_supp hw hB)
  · rfl
omit [Fintype V] in
lemma kempeSwapOn_proper [Finite V] (G : SimpleGraph V) {K : Type*} [DecidableEq K]
    (C : PartialColoring V K) (hC : IsProper G C) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) :
    IsProper G (kempeSwapOn G C a b Q) := by
  classical
  let := Fintype.ofFinite V
  intro u v w k huv huw hvcolor hwcolor
  by_cases hu : u ∈ Q.supp
  · rw [kempeSwapOn_incident_of_mem G C a b Q hu] at hvcolor hwcolor
    have hold : C s(u, v) = C s(u, w) :=
      swapOption_injective a b (hvcolor.trans hwcolor.symm)
    rcases hval : C s(u, v) with (_ | l)
    · simp [hval] at hvcolor
    · exact hC huv huw hval (hold ▸ hval)
  · rw [kempeSwapOn_incident_of_not_mem G C a b Q hu huv] at hvcolor
    rw [kempeSwapOn_incident_of_not_mem G C a b Q hu huw] at hwcolor
    exact hC huv huw hvcolor hwcolor
lemma coloredEdges_kempeSwapOn (G : SimpleGraph V) {K : Type*} [DecidableEq K]
    (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) :
    coloredEdges G (kempeSwapOn G C a b Q) = coloredEdges G C := by
  ext e
  simp only [mem_coloredEdges, and_congr_right_iff]
  intro _
  rw [kempeSwapOn]
  split_ifs
  · rcases C e with (_ | k) <;> simp [swapOption]
  · rfl
omit [Fintype V] in
lemma missing_kempeSwapOn_of_not_mem [Finite V] (G : SimpleGraph V) {K : Type*}
    [DecidableEq K] (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) {v : V} {k : K}
    (hv : v ∉ Q.supp) (hk : Missing G C v k) :
    Missing G (kempeSwapOn G C a b Q) v k := by
  classical
  let := Fintype.ofFinite V
  intro w hvw
  rw [kempeSwapOn_incident_of_not_mem G C a b Q hv hvw]
  exact hk w hvw
structure Fan (G : SimpleGraph V) {K : Type*} (C : PartialColoring V K)
    (x y : V) (n : ℕ) where
  vert : Fin (n + 1) → V
  injective : Function.Injective vert
  first : vert 0 = y
  adj : ∀ i, G.Adj x (vert i)
  step : ∀ i : Fin n, ∃ a : K,
    C s(x, vert i.succ) = some a ∧ Missing G C (vert i.castSucc) a
namespace Fan
variable {G : SimpleGraph V} {K : Type*} {C : PartialColoring V K} {x y : V}
def singleton (hxy : G.Adj x y) : Fan G C x y 0 where
  vert _ := y
  injective := fun i j _ ↦ Fin.eq_zero i |>.trans (Fin.eq_zero j).symm
  first := rfl
  adj _ := hxy
  step i := Fin.elim0 i
omit [Fintype V] in
lemma center_ne (F : Fan G C x y n) (i : Fin (n + 1)) : x ≠ F.vert i :=
  (F.adj i).ne
omit [Fintype V] in
lemma edge_injective [Finite V] (F : Fan G C x y n) :
    Function.Injective (fun i ↦ s(x, F.vert i)) := by
  classical
  let := Fintype.ofFinite V
  intro i j hij
  apply F.injective
  rw [Sym2.eq_iff] at hij
  rcases hij with (h | h)
  · exact h.2
  · exact (F.center_ne j h.1).elim
def snoc (F : Fan G C x y n) (z : V) (hz : z ∉ Set.range F.vert)
    (hxz : G.Adj x z) (a : K) (hcolor : C s(x, z) = some a)
    (hmissing : Missing G C (F.vert (Fin.last n)) a) :
    Fan G C x y (n + 1) where
  vert := Fin.lastCases z F.vert
  injective := by
    intro i j
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;>
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · intro _
      rfl
    · intro h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (hz ⟨j, h.symm⟩).elim
    · intro h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (hz ⟨i, h⟩).elim
    · intro h
      simp only [Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (F.injective h)
  first := by
    change Fin.lastCases z F.vert (Fin.castSucc (0 : Fin (n + 1))) = y
    simpa only [Fin.lastCases_castSucc] using F.first
  adj := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.lastCases_last] using hxz
    · simpa only [Fin.lastCases_castSucc] using F.adj j
  step := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · refine ⟨a, ?_, ?_⟩
      · simpa only [Fin.succ_last, Fin.lastCases_last] using hcolor
      · simpa only [Fin.lastCases_castSucc] using hmissing
    · obtain ⟨b, hb, hmiss⟩ := F.step j
      refine ⟨b, ?_, ?_⟩
      · simpa only [Fin.succ_castSucc, Fin.lastCases_castSucc] using hb
      · simpa only [Fin.lastCases_castSucc] using hmiss
end Fan
omit [Fintype V] in
lemma exists_maximal_fan [Finite V] (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) {x y : V} (hxy : G.Adj x y) :
    ∃ n, ∃ F : Fan G C x y n,
      ∀ z, G.Adj x z → z ∉ Set.range F.vert →
        ∀ a, C s(x, z) = some a → ¬Missing G C (F.vert (Fin.last n)) a := by
  classical
  let := Fintype.ofFinite V
  let sizes : Finset ℕ := (range (Fintype.card V + 1)).filter fun n ↦
    Nonempty (Fan G C x y n)
  have hsizes : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_filter]
    exact ⟨mem_range.2 (Nat.zero_lt_succ _), ⟨Fan.singleton (C := C) hxy⟩⟩
  let n := sizes.max' hsizes
  have hnmem : n ∈ sizes := max'_mem sizes hsizes
  have hnfan : Nonempty (Fan G C x y n) := (mem_filter.1 hnmem).2
  let F := hnfan.some
  refine ⟨n, F, ?_⟩
  intro z hxz hz a hcolor hmissing
  let F' := F.snoc z hz hxz a hcolor hmissing
  have hinjcard : n + 2 ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective F'.vert F'.injective
  have hsuccmem : n + 1 ∈ sizes := by
    rw [mem_filter]
    exact ⟨mem_range.2 (by omega), ⟨F'⟩⟩
  have hle : n + 1 ≤ n := by
    simpa only [n] using le_max' sizes (n + 1) hsuccmem
  omega
end
end Vizing
end Erdos19
end

section
namespace Erdos19.Vizing
open Finset
variable {V K : Type*} [Fintype V]
omit [Fintype V] in
theorem proper_of_star_recoloring (G : SimpleGraph V) (C D : PartialColoring V K)
    (hC : IsProper G C) (x : V)
    (houtside : ∀ u v, u ≠ x → v ≠ x → D s(u, v) = C s(u, v))
    (hcenter : ∀ v w a, G.Adj x v → G.Adj x w →
      D s(x, v) = some a → D s(x, w) = some a → v = w)
    (hlocal : ∀ v a, D s(x, v) = some a → C s(x, v) = some a ∨ Missing G C v a) :
    IsProper G D := by
  intro u v w a huv huw hvc hwc
  by_cases hux : u = x
  · subst u
    exact hcenter v w a huv huw hvc hwc
  · by_cases hvx : v = x
    · subst v
      by_cases hwx : w = x
      · exact hwx.symm
      · rw [houtside u w hux hwx] at hwc
        have hxc : D s(x, u) = some a := by simpa only [Sym2.eq_swap] using hvc
        rcases hlocal u a hxc with hold | hmiss
        · apply hC huv huw _ hwc
          simpa only [Sym2.eq_swap] using hold
        · exact (hmiss w huw hwc).elim
    · by_cases hwx : w = x
      · subst w
        rw [houtside u v hux hvx] at hvc
        have hxc : D s(x, u) = some a := by simpa only [Sym2.eq_swap] using hwc
        rcases hlocal u a hxc with hold | hmiss
        · apply hC huv huw hvc
          simpa only [Sym2.eq_swap] using hold
        · exact (hmiss v huv hvc).elim
      · rw [houtside u v hux hvx] at hvc
        rw [houtside u w hux hwx] at hwc
        exact hC huv huw hvc hwc
namespace Fan
variable {G : SimpleGraph V} {C : PartialColoring V K} {x y : V} {n : ℕ}
noncomputable def recolorWith (F : Fan G C x y n) (values : Fin (n + 1) → Option K) :
    PartialColoring V K := Function.extend (fun i ↦ s(x, F.vert i)) values C
omit [Fintype V] in
theorem recolorWith_spoke [Finite V] (F : Fan G C x y n) (values : Fin (n + 1) → Option K)
    (i : Fin (n + 1)) : F.recolorWith values s(x, F.vert i) = values i := by
  classical
  let := Fintype.ofFinite V
  exact F.edge_injective.extend_apply values C i
omit [Fintype V] in
theorem recolorWith_outside (F : Fan G C x y n) (values : Fin (n + 1) → Option K)
    (u v : V) (hux : u ≠ x) (hvx : v ≠ x) :
    F.recolorWith values s(u, v) = C s(u, v) := by
  apply Function.extend_apply'
  rintro ⟨i, hi⟩
  rcases Sym2.eq_iff.mp hi with hi | hi
  · exact hux hi.1.symm
  · exact hvx hi.1.symm
omit [Fintype V] in
theorem recolorWith_nonspoke [Finite V] (F : Fan G C x y n) (values : Fin (n + 1) → Option K)
    (v : V) (hv : v ∉ Set.range F.vert) : F.recolorWith values s(x, v) = C s(x, v) := by
  classical
  let := Fintype.ofFinite V
  apply Function.extend_apply'
  rintro ⟨i, hi⟩
  rcases Sym2.eq_iff.mp hi with hi | hi
  · exact hv ⟨i, hi.2⟩
  · exact F.center_ne i hi.2.symm
omit [Fintype V] in
theorem recolorWith_proper [Finite V] (F : Fan G C x y n) (values : Fin (n + 1) → Option K)
    (hC : IsProper G C)
    (hinj : ∀ i j a, values i = some a → values j = some a → i = j)
    (hmissing : ∀ i a, values i = some a → Missing G C (F.vert i) a)
    (havoid : ∀ i v a, v ∉ Set.range F.vert → G.Adj x v →
      values i = some a → C s(x, v) ≠ some a) : IsProper G (F.recolorWith values) := by
  classical
  let := Fintype.ofFinite V
  apply proper_of_star_recoloring G C (F.recolorWith values) hC x
  · exact F.recolorWith_outside values
  · intro v w a hxv hxw hvc hwc
    by_cases hv : v ∈ Set.range F.vert
    · obtain ⟨i, rfl⟩ := hv
      rw [F.recolorWith_spoke] at hvc
      by_cases hw : w ∈ Set.range F.vert
      · obtain ⟨j, rfl⟩ := hw
        rw [F.recolorWith_spoke] at hwc
        exact congrArg F.vert (hinj i j a hvc hwc)
      · rw [F.recolorWith_nonspoke values w hw] at hwc
        exact (havoid i w a hw hxw hvc hwc).elim
    · rw [F.recolorWith_nonspoke values v hv] at hvc
      by_cases hw : w ∈ Set.range F.vert
      · obtain ⟨j, rfl⟩ := hw
        rw [F.recolorWith_spoke] at hwc
        exact (havoid j v a hv hxv hwc hvc).elim
      · rw [F.recolorWith_nonspoke values w hw] at hwc
        exact hC hxv hxw hvc hwc
  · intro v a hvc
    by_cases hv : v ∈ Set.range F.vert
    · obtain ⟨i, rfl⟩ := hv
      rw [F.recolorWith_spoke] at hvc
      exact Or.inr (hmissing i a hvc)
    · exact Or.inl ((F.recolorWith_nonspoke values v hv).symm.trans hvc)
end Fan
end Erdos19.Vizing
end

section
namespace Erdos19.Vizing.Fan
open Finset
variable {V K : Type*} [Fintype V] {G : SimpleGraph V}
  {C : PartialColoring V K} {x y : V} {n : ℕ}
def rotationValues (F : Fan G C x y n) (a : K) : Fin (n + 1) → Option K :=
  Fin.lastCases (some a) (fun i : Fin n ↦ C s(x, F.vert i.succ))
omit [Fintype V] in
@[simp] theorem rotationValues_last (F : Fan G C x y n) (a : K) :
    F.rotationValues a (Fin.last n) = some a := Fin.lastCases_last ..
omit [Fintype V] in
@[simp] theorem rotationValues_castSucc (F : Fan G C x y n) (a : K) (i : Fin n) :
    F.rotationValues a i.castSucc = C s(x, F.vert i.succ) := Fin.lastCases_castSucc ..
omit [Fintype V] in
theorem rotationValues_isSome [Finite V] (F : Fan G C x y n) (a : K) (i : Fin (n + 1)) :
    (F.rotationValues a i).isSome := by
  classical
  let := Fintype.ofFinite V
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · obtain ⟨b, hb, _⟩ := F.step j
    simp [hb]
omit [Fintype V] in
theorem rotation_proper [Finite V] (F : Fan G C x y n) (hC : IsProper G C) (a : K)
    (hax : Missing G C x a) (halast : Missing G C (F.vert (Fin.last n)) a) :
    IsProper G (F.recolorWith (F.rotationValues a)) := by
  classical
  let := Fintype.ofFinite V
  apply F.recolorWith_proper _ hC
  · intro i j b
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;>
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · intro _ _
      rfl
    · intro hi hj
      simp only [rotationValues_last, Option.some.injEq] at hi
      rw [← hi] at hj
      exact (hax (F.vert j.succ) (F.adj j.succ)
        (by simpa only [rotationValues_castSucc] using hj)).elim
    · intro hi hj
      simp only [rotationValues_last, Option.some.injEq] at hj
      rw [← hj] at hi
      exact (hax (F.vert i.succ) (F.adj i.succ)
        (by simpa only [rotationValues_castSucc] using hi)).elim
    · intro hi hj
      simp only [rotationValues_castSucc] at hi hj
      have hverts := hC (F.adj i.succ) (F.adj j.succ) hi hj
      exact congrArg Fin.castSucc (Fin.succ_inj.mp (F.injective hverts))
  · intro i b
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro h
      have hab : a = b := Option.some.inj (by simpa using h)
      exact hab ▸ halast
    · intro h
      obtain ⟨b₀, hb₀, hmissing⟩ := F.step j
      have hb : b₀ = b := Option.some.inj (hb₀.symm.trans
        (by simpa only [rotationValues_castSucc] using h))
      exact hb ▸ hmissing
  · intro i v b hv hxv
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro h hcolor
      have hab : a = b := Option.some.inj (by simpa using h)
      exact hax v hxv (hab ▸ hcolor)
    · intro h hcolor
      have hspoke : C s(x, F.vert j.succ) = some b := by
        simpa only [rotationValues_castSucc] using h
      exact hv ⟨j.succ, hC (F.adj j.succ) hxv hspoke hcolor⟩
theorem recolorWith_increases (F : Fan G C x y n)
    (values : Fin (n + 1) → Option K) (hvalues : ∀ i, (values i).isSome)
    (hzero : C s(x, y) = none) :
    (coloredEdges G C).card < (coloredEdges G (F.recolorWith values)).card := by
  classical
  have hsub : coloredEdges G C ⊆ coloredEdges G (F.recolorWith values) := by
    intro e he
    obtain ⟨heG, heC⟩ := (mem_coloredEdges G C e).mp he
    apply (mem_coloredEdges G (F.recolorWith values) e).mpr
    refine ⟨heG, ?_⟩
    by_cases hspoke : ∃ i, s(x, F.vert i) = e
    · obtain ⟨i, rfl⟩ := hspoke
      rw [F.recolorWith_spoke]
      exact hvalues i
    · have hsame : F.recolorWith values e = C e := Function.extend_apply' values C e hspoke
      simpa only [hsame] using heC
  have hnew : s(x, F.vert 0) ∈ coloredEdges G (F.recolorWith values) := by
    apply (mem_coloredEdges G (F.recolorWith values) _).mpr
    refine ⟨F.adj 0, ?_⟩
    rw [F.recolorWith_spoke]
    exact hvalues 0
  have hold : s(x, F.vert 0) ∉ coloredEdges G C := by
    simp [mem_coloredEdges, F.first, hzero]
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hold (heq.symm ▸ hnew)⟩
theorem exists_rotation_improvement (F : Fan G C x y n) (hC : IsProper G C)
    (hzero : C s(x, y) = none) (a : K) (hax : Missing G C x a)
    (halast : Missing G C (F.vert (Fin.last n)) a) :
    ∃ D : PartialColoring V K, IsProper G D ∧ (coloredEdges G C).card < (coloredEdges G D).card :=
  ⟨F.recolorWith (F.rotationValues a), F.rotation_proper hC a hax halast,
    F.recolorWith_increases _ (F.rotationValues_isSome a) hzero⟩
def initialSegment (F : Fan G C x y n) (j : Fin (n + 1)) : Fan G C x y j.val where
  vert i := F.vert (Fin.castLE (Nat.succ_le_of_lt j.isLt) i)
  injective := by
    intro i k hik
    apply Fin.ext
    exact congrArg (fun t : Fin (n + 1) ↦ t.val) (F.injective hik)
  first := by simpa using F.first
  adj i := F.adj _
  step i := F.step ⟨i.val, i.isLt.trans_le (Nat.le_of_lt_succ j.isLt)⟩
omit [Fintype V] in
@[simp] theorem initialSegment_last (F : Fan G C x y n) (j : Fin (n + 1)) :
    (F.initialSegment j).vert (Fin.last j.val) = F.vert j := by
  apply congrArg F.vert
  exact Fin.ext rfl
end Erdos19.Vizing.Fan
end

section
namespace Erdos19.Vizing
variable {V K : Type*} [Fintype V] [DecidableEq K]
omit [Fintype V] in
theorem missing_kempeSwapOn_right_of_mem [Finite V] (G : SimpleGraph V)
    (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) {v : V}
    (hv : v ∈ Q.supp) (hb : Missing G C v b) :
    Missing G (kempeSwapOn G C a b Q) v a := by
  classical
  let := Fintype.ofFinite V
  intro w hvw
  rw [kempeSwapOn_incident_of_mem G C a b Q hv]
  intro h
  have hsame : swapOption a b (C s(v, w)) = swapOption a b (some b) := by simpa using h
  exact hb w hvw (swapOption_injective a b hsame)
omit [Fintype V] in
theorem missing_kempeSwapOn_fixed [Finite V] (G : SimpleGraph V)
    (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) {v : V} {k : K}
    (hka : k ≠ a) (hkb : k ≠ b) (hk : Missing G C v k) :
    Missing G (kempeSwapOn G C a b Q) v k := by
  classical
  let := Fintype.ofFinite V
  by_cases hv : v ∈ Q.supp
  · intro w hvw
    rw [kempeSwapOn_incident_of_mem G C a b Q hv]
    intro h
    have hfixed : swapOption a b (some k) = some k :=
      swapOption_fixed (by simpa using hka) (by simpa using hkb)
    exact hk w hvw (swapOption_injective a b (h.trans hfixed.symm))
  · exact missing_kempeSwapOn_of_not_mem G C a b Q hv hk
omit [DecidableEq K] [Fintype V] in
theorem exists_component_avoiding_center [Finite V] (G : SimpleGraph V)
    (C : PartialColoring V K) (hC : IsProper G C) (a b : K) (x u v : V)
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hax : Missing G C x a) (hbu : Missing G C u b) (hbv : Missing G C v b) :
    ∃ Q : (bichromGraph G C a b).ConnectedComponent,
      x ∉ Q.supp ∧ (u ∈ Q.supp ∨ v ∈ Q.supp) := by
  classical
  let := Fintype.ofFinite V
  let B := bichromGraph G C a b
  let Qx := B.connectedComponentMk x
  by_cases hu : u ∈ Qx.supp
  · have hv : v ∉ Qx.supp := fun hv ↦
      bichrom_component_not_three_missing G C hC Qx (by rfl) hu hv hxu hxv huv hax hbu hbv
    refine ⟨B.connectedComponentMk v, ?_, Or.inr (by rfl)⟩
    intro hx
    apply hv
    change B.connectedComponentMk x = B.connectedComponentMk v at hx
    change B.connectedComponentMk v = B.connectedComponentMk x
    exact hx.symm
  · refine ⟨B.connectedComponentMk u, ?_, Or.inl (by rfl)⟩
    intro hx
    apply hu
    change B.connectedComponentMk x = B.connectedComponentMk u at hx
    change B.connectedComponentMk u = B.connectedComponentMk x
    exact hx.symm
namespace Fan
variable {G : SimpleGraph V} {C : PartialColoring V K} {x y : V} {n : ℕ}
def afterKempe (F : Fan G C x y n) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) (hx : x ∉ Q.supp)
    (hax : Missing G C x a)
    (hbeta : ∀ i : Fin n, C s(x, F.vert i.succ) = some b → F.vert i.castSucc ∉ Q.supp) :
    Fan G (kempeSwapOn G C a b Q) x y n where
  vert := F.vert
  injective := F.injective
  first := F.first
  adj := F.adj
  step i := by
    obtain ⟨k, hk, hmissing⟩ := F.step i
    refine ⟨k, ?_, ?_⟩
    · rw [kempeSwapOn_incident_of_not_mem G C a b Q hx (F.adj i.succ)]
      exact hk
    · have hka : k ≠ a := by
        intro h
        exact hax (F.vert i.succ) (F.adj i.succ) (h ▸ hk)
      by_cases hkb : k = b
      · subst k
        exact missing_kempeSwapOn_of_not_mem G C a b Q (hbeta i hk) hmissing
      · exact missing_kempeSwapOn_fixed G C a b Q hka hkb hmissing
end Fan
end Erdos19.Vizing
end

section
namespace Erdos19.Vizing
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]
theorem exists_improvement_of_missing_neighbors (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K)
    (hC : IsProper G C) (x y : V) (hxy : G.Adj x y) (hzero : C s(x, y) = none)
    (hxmissing : ∃ a, Missing G C x a)
    (hneighmissing : ∀ v, G.Adj x v → ∃ a, Missing G C v a) :
    ∃ C' : PartialColoring V K, IsProper G C' ∧
      (coloredEdges G C).card < (coloredEdges G C').card := by
  classical
  obtain ⟨a, hax⟩ := hxmissing
  obtain ⟨n, F, hmax⟩ := exists_maximal_fan G C hxy
  obtain ⟨b, hblast⟩ := hneighmissing (F.vert (Fin.last n)) (F.adj _)
  by_cases hbx : Missing G C x b
  · exact F.exists_rotation_improvement hC hzero b hbx hblast
  · obtain ⟨z, hxz, hzb⟩ := Classical.not_not.mp
      ((missing_iff_not_exists G C x b).not.mp hbx)
    have hz : z ∈ Set.range F.vert := by
      by_contra hz
      exact hmax z hxz hz b hzb hblast
    obtain ⟨j, rfl⟩ := hz
    have hj : j ≠ 0 := by
      intro hj
      have hnone : C s(x, F.vert j) = none := by simpa [hj, F.first] using hzero
      rw [hnone] at hzb
      contradiction
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    have hbprev : Missing G C (F.vert k.castSucc) b := by
      obtain ⟨b₀, hb₀, hmissing⟩ := F.step k
      have hb : b₀ = b := Option.some.inj (hb₀.symm.trans hzb)
      exact hb ▸ hmissing
    have hdistinct : F.vert k.castSucc ≠ F.vert (Fin.last n) := by
      intro h
      have hi := F.injective h
      have hval := congrArg (fun i : Fin (n + 1) ↦ i.val) hi
      have hk := k.isLt
      change k.val = n at hval
      omega
    obtain ⟨Q, hxQ, hQ⟩ := exists_component_avoiding_center G C hC a b x
      (F.vert k.castSucc) (F.vert (Fin.last n)) (F.center_ne _) (F.center_ne _)
      hdistinct hax hbprev hblast
    let C₁ := kempeSwapOn G C a b Q
    have hC₁ : IsProper G C₁ := kempeSwapOn_proper G C hC a b Q
    have hax₁ : Missing G C₁ x a := missing_kempeSwapOn_of_not_mem G C a b Q hxQ hax
    have hzero₁ : C₁ s(x, y) = none := by
      change kempeSwapOn G C a b Q s(x, y) = none
      rw [kempeSwapOn_incident_of_not_mem G C a b Q hxQ hxy]
      exact hzero
    by_cases hprevQ : F.vert k.castSucc ∈ Q.supp
    · let P := F.initialSegment k.castSucc
      have hbeta : ∀ i : Fin k.val, C s(x, P.vert i.succ) = some b →
          P.vert i.castSucc ∉ Q.supp := by
        intro i hi
        have hverts := hC (P.adj i.succ) (F.adj k.succ) hi hzb
        have hidx := F.injective hverts
        have hval := congrArg (fun j : Fin (n + 1) ↦ j.val) hidx
        change i.val + 1 = k.val + 1 at hval
        have hiLt := i.isLt
        omega
      let P₁ := P.afterKempe a b Q hxQ hax hbeta
      have hlast : Missing G C₁ (P₁.vert (Fin.last k.val)) a := by
        have h := missing_kempeSwapOn_right_of_mem G C a b Q hprevQ hbprev
        change Missing G (kempeSwapOn G C a b Q)
          ((F.initialSegment k.castSucc).vert (Fin.last k.castSucc.val)) a
        rw [Fan.initialSegment_last]
        exact h
      obtain ⟨C₂, hC₂, himprove⟩ := P₁.exists_rotation_improvement hC₁ hzero₁ a hax₁ hlast
      exact ⟨C₂, hC₂, by simpa only [coloredEdges_kempeSwapOn] using himprove⟩
    · have hlastQ : F.vert (Fin.last n) ∈ Q.supp := hQ.resolve_left hprevQ
      have hbeta : ∀ i : Fin n, C s(x, F.vert i.succ) = some b →
          F.vert i.castSucc ∉ Q.supp := by
        intro i hi
        have heq : i = k := Fin.succ_inj.mp (F.injective
          (hC (F.adj i.succ) (F.adj k.succ) hi hzb))
        simpa only [heq] using hprevQ
      let F₁ := F.afterKempe a b Q hxQ hax hbeta
      have hlast : Missing G C₁ (F₁.vert (Fin.last n)) a :=
        missing_kempeSwapOn_right_of_mem G C a b Q hlastQ hblast
      obtain ⟨C₂, hC₂, himprove⟩ := F₁.exists_rotation_improvement hC₁ hzero₁ a hax₁ hlast
      exact ⟨C₂, hC₂, by simpa only [coloredEdges_kempeSwapOn] using himprove⟩
end Erdos19.Vizing
end

section
namespace Erdos19.Vizing
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]
end Erdos19.Vizing
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
theorem exists_maximum_matching_covering {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) (U : Set V)
    (hdegree : ∀ u ∈ U, U.ncard ≤ (G.neighborSet u).ncard) :
    ∃ M : G.Subgraph, M.IsMatching ∧ U ⊆ M.verts ∧
      ∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨M, hM, hmax, hcover⟩ := exists_matching_maximizing_edges_and_coverage G U
  refine ⟨M, hM, ?_, hmax⟩
  intro u hu
  by_contra huM
  have hmates : ∀ v : G.neighborSet u, ∃ w, w ∈ U ∧ M.Adj v.1 w := by
    intro v
    have hvM : v.1 ∈ M.verts := by
      by_contra hv
      exact (maximum_matching_unmatched_pairwise_not_adj M hM hmax
        huM hv v.2.ne) v.2
    obtain ⟨w, hvw, _⟩ := hM hvM
    refine ⟨w, ?_, hvw⟩
    by_contra hwU
    obtain ⟨N, hN, hNv, hNc⟩ := exists_matching_rotation M hM huM hvw v.2
    have hsub : insert u (M.verts ∩ U) ⊆ N.verts ∩ U := by
      intro x hx
      rcases hx with rfl | hx
      · exact ⟨by rw [hNv]; exact Or.inl rfl, hu⟩
      · refine ⟨?_, hx.2⟩
        rw [hNv]
        exact Or.inr ⟨hx.1, fun hxw ↦ hwU (hxw ▸ hx.2)⟩
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_insert_of_notMem (fun hx ↦ huM hx.1)] at hcard
    have hmaxcover := hcover N hN hNc
    omega
  choose mate hmateU hmateAdj using hmates
  let f : G.neighborSet u → (U \ {u} : Set V) := fun v ↦
    ⟨mate v, hmateU v, fun h ↦ huM (h ▸ (hmateAdj v).snd_mem)⟩
  have hinj : Function.Injective f := by
    intro v w h
    have hsame : mate v = mate w := congrArg Subtype.val h
    have hvw : M.Adj v.1 (mate w) := by rw [← hsame]; exact hmateAdj v
    exact Subtype.ext (hM.eq_of_adj_right hvw (hmateAdj w))
  let _ : Fintype (G.neighborSet u) := Fintype.ofFinite _
  let _ : Fintype (U \ {u} : Set V) := Fintype.ofFinite _
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Set.fintypeCard_eq_ncard] at hcard
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hu), Set.ncard_singleton] at hcard
  have hpos := (Set.ncard_pos (Set.toFinite U)).mpr (show U.Nonempty from ⟨u, hu⟩)
  have hdeg := hdegree u hu
  omega
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} {G : _root_.SimpleGraph V}
noncomputable def matchingPartnerFun (M : G.Subgraph) (hM : M.IsMatching) (x : V) : V :=
  if hx : x ∈ M.verts then Classical.choose (hM hx) else x
theorem matchingPartnerFun_adj (M : G.Subgraph) (hM : M.IsMatching)
    {x : V} (hx : x ∈ M.verts) : M.Adj x (matchingPartnerFun M hM x) := by
  rw [matchingPartnerFun, dif_pos hx]
  exact (Classical.choose_spec (hM hx)).1
theorem matchingPartnerFun_of_not_mem (M : G.Subgraph) (hM : M.IsMatching)
    {x : V} (hx : x ∉ M.verts) : matchingPartnerFun M hM x = x := by
  rw [matchingPartnerFun, dif_neg hx]
theorem matchingPartnerFun_involutive (M : G.Subgraph) (hM : M.IsMatching) :
    Function.Involutive (matchingPartnerFun M hM) := by
  intro x
  by_cases hx : x ∈ M.verts
  · have hxy := matchingPartnerFun_adj M hM hx
    have hyz := matchingPartnerFun_adj M hM hxy.snd_mem
    exact hM.eq_of_adj_right hyz.symm hxy
  · rw [matchingPartnerFun_of_not_mem M hM hx, matchingPartnerFun_of_not_mem M hM hx]
noncomputable def matchingPartner (M : G.Subgraph) (hM : M.IsMatching) : V ≃ V :=
  { toFun := matchingPartnerFun M hM
    invFun := matchingPartnerFun M hM
    left_inv := matchingPartnerFun_involutive M hM
    right_inv := matchingPartnerFun_involutive M hM }
@[simp] theorem matchingPartner_apply_apply (M : G.Subgraph) (hM : M.IsMatching) (x : V) :
    matchingPartner M hM (matchingPartner M hM x) = x :=
  matchingPartnerFun_involutive M hM x
theorem matchingPartner_adj (M : G.Subgraph) (hM : M.IsMatching)
    {x : V} (hx : x ∈ M.verts) : M.Adj x (matchingPartner M hM x) :=
  matchingPartnerFun_adj M hM hx
@[simp] theorem matchingPartner_mem_iff (M : G.Subgraph) (hM : M.IsMatching) (x : V) :
    matchingPartner M hM x ∈ M.verts ↔ x ∈ M.verts := by
  constructor
  · intro hx
    have h := (matchingPartner_adj M hM hx).snd_mem
    simpa only [matchingPartner_apply_apply] using h
  · intro hx
    exact (matchingPartner_adj M hM hx).snd_mem
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V : Type*} {G : _root_.SimpleGraph V}
def trimMatching (M : G.Subgraph) (U : Set V) : G.Subgraph where
  verts := {v | ∃ w, M.Adj v w ∧ (v ∈ U ∨ w ∈ U)}
  Adj v w := M.Adj v w ∧ (v ∈ U ∨ w ∈ U)
  adj_sub := fun {_ _} h ↦ M.adj_sub h.1
  edge_vert := fun {_ _} h ↦ ⟨_, h.1, h.2⟩
  symm := ⟨by
    intro v w h
    exact ⟨h.1.symm, h.2.symm⟩⟩
theorem trimMatching_verts_subset (M : G.Subgraph) (hM : M.IsMatching) (U : Set V) :
    (trimMatching M U).verts ⊆ U ∪ matchingPartner M hM '' U := by
  rintro v ⟨w, hvw, hvU | hwU⟩
  · exact Or.inl hvU
  · right
    refine ⟨w, hwU, ?_⟩
    exact hM.eq_of_adj_left (matchingPartner_adj M hM hvw.snd_mem) hvw.symm
theorem trimMatching_verts_ncard_le [Finite V] (M : G.Subgraph) (hM : M.IsMatching)
    (U : Set V) : (trimMatching M U).verts.ncard ≤ 2 * U.ncard := by
  classical
  let := Fintype.ofFinite V
  have himage : (matchingPartner M hM '' U).ncard ≤ U.ncard := Set.ncard_image_le
  have hsub := Set.ncard_le_ncard (trimMatching_verts_subset M hM U)
  have hunion := Set.ncard_union_le U (matchingPartner M hM '' U)
  omega
theorem matching_verts_ncard_le_of_edges_meet [Finite V] (M : G.Subgraph)
    (hM : M.IsMatching) (U : Set V) (hmeet : ∀ u v, M.Adj u v → u ∈ U ∨ v ∈ U) :
    M.verts.ncard ≤ 2 * U.ncard := by
  classical
  let := Fintype.ofFinite V
  have hsub : M.verts ⊆ (trimMatching M U).verts := by
    intro v hv
    obtain ⟨w, hvw, _⟩ := hM hv
    exact ⟨w, hvw, hmeet v w hvw⟩
  exact (Set.ncard_le_ncard hsub).trans (trimMatching_verts_ncard_le M hM U)
end Erdos19
end

section
namespace Erdos19
variable {V : Type*} {G H : SimpleGraph V}
def liftSubgraph (hHG : H ≤ G) (M : H.Subgraph) : G.Subgraph where
  verts := M.verts
  Adj := M.Adj
  adj_sub := fun h ↦ hHG h.adj_sub
  edge_vert := M.edge_vert
  symm := M.symm
@[simp] theorem liftSubgraph_verts (hHG : H ≤ G) (M : H.Subgraph) :
    (liftSubgraph hHG M).verts = M.verts := rfl
@[simp] theorem liftSubgraph_adj (hHG : H ≤ G) (M : H.Subgraph) (x y : V) :
    (liftSubgraph hHG M).Adj x y ↔ M.Adj x y := Iff.rfl
@[simp] theorem liftSubgraph_edgeSet (hHG : H ≤ G) (M : H.Subgraph) :
    (liftSubgraph hHG M).edgeSet = M.edgeSet := rfl
@[simp] theorem liftSubgraph_isMatching (hHG : H ≤ G) (M : H.Subgraph) :
    (liftSubgraph hHG M).IsMatching ↔ M.IsMatching := Iff.rfl
@[simp] theorem liftSubgraph_spanningCoe (hHG : H ≤ G) (M : H.Subgraph) :
    (liftSubgraph hHG M).spanningCoe = M.spanningCoe := rfl
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V : Type*} [Fintype V]
omit [Fintype V] in
theorem missing_neighbors_after_edge_use [Finite V] (G used : _root_.SimpleGraph V)
    (X : Set V) (v : V) :
    (X \ (G \ used).neighborSet v).ncard ≤
      (X \ G.neighborSet v).ncard + (used.neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  have hsub : X \ (G \ used).neighborSet v ⊆
      (X \ G.neighborSet v) ∪ used.neighborSet v := by
    intro w hw
    by_cases hG : G.Adj v w
    · right
      by_contra hused
      exact hw.2 ⟨hG, hused⟩
    · exact Or.inl ⟨hw.1, hG⟩
  exact (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
omit [Fintype V] in
theorem exists_buffered_matching_repair [Finite V] (G used : _root_.SimpleGraph V)
    (A B : Set V) (missing load : ℕ) (hAB : Disjoint A B)
    (hB : missing + load ≤ B.ncard)
    (hmissing : ∀ u ∈ A, ((A ∪ B) \ G.neighborSet u).ncard ≤ missing)
    (hload : ∀ u ∈ A, (used.neighborSet u).ncard ≤ load) :
    ∃ M : G.Subgraph, M.IsMatching ∧ A ⊆ M.verts ∧ M.verts ⊆ A ∪ B ∧
      M.verts.ncard ≤ 2 * A.ncard ∧ Disjoint used M.spanningCoe ∧
      ∀ u v, M.Adj u v → u ∈ A ∨ v ∈ A := by
  classical
  let := Fintype.ofFinite V
  let Q := G \ used
  have hQmissing : ∀ u ∈ A, ((A ∪ B) \ Q.neighborSet u).ncard ≤ missing + load := by
    intro u hu
    exact (missing_neighbors_after_edge_use G used (A ∪ B) u).trans
      (Nat.add_le_add (hmissing u hu) (hload u hu))
  obtain ⟨M, hM, hcover, hverts, hmeet⟩ :=
    exists_matching_covering_with_buffer Q A B (missing + load) hAB hB hQmissing
  have hQG : Q ≤ G := sdiff_le
  let N := liftSubgraph hQG M
  refine ⟨N, hM, hcover, hverts, matching_verts_ncard_le_of_edges_meet M hM A hmeet, ?_, hmeet⟩
  apply _root_.SimpleGraph.disjoint_left.mpr
  intro u v huv hMuv
  have hQ : Q.Adj u v := M.adj_sub hMuv
  exact hQ.2 huv
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V I : Type*} [Fintype V]
omit [Fintype V] in
theorem exists_disjoint_block_matching_repair [Finite V] (G used : _root_.SimpleGraph V)
    (A B : I → Set V) (missing load : ℕ)
    (hblocks : Pairwise fun i j ↦ Disjoint (A i ∪ B i) (A j ∪ B j))
    (hAB : ∀ i, Disjoint (A i) (B i))
    (hbuffer : ∀ i, missing + load ≤ (B i).ncard)
    (hmissing : ∀ i u, u ∈ A i → ((A i ∪ B i) \ G.neighborSet u).ncard ≤ missing)
    (hload : ∀ i u, u ∈ A i → (used.neighborSet u).ncard ≤ load) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (⋃ i, A i) ⊆ M.verts ∧
      M.verts ⊆ ⋃ i, A i ∪ B i ∧
      M.verts.ncard ≤ 2 * (⋃ i, A i).ncard ∧ Disjoint used M.spanningCoe ∧
      ∀ u v, M.Adj u v → u ∈ (⋃ i, A i) ∨ v ∈ (⋃ i, A i) := by
  classical
  let := Fintype.ofFinite V
  have hex (i : I) := exists_buffered_matching_repair G used (A i) (B i) missing load
    (hAB i) (hbuffer i) (hmissing i) (hload i)
  choose M hM hcover hverts hcard hdis hmeet using hex
  let N := ⨆ i, M i
  have hN : N.IsMatching := by
    apply Subgraph.IsMatching.iSup hM
    intro i j hij
    exact (hblocks hij).mono
      ((M i).support_subset_verts.trans (hverts i))
      ((M j).support_subset_verts.trans (hverts j))
  have hNmeet : ∀ u v, N.Adj u v → u ∈ (⋃ i, A i) ∨ v ∈ (⋃ i, A i) := by
    intro u v huv
    obtain ⟨i, hi⟩ := Subgraph.iSup_adj.mp huv
    exact (hmeet i u v hi).elim
      (fun h ↦ Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩))
      (fun h ↦ Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩))
  refine ⟨N, hN, ?_, ?_, matching_verts_ncard_le_of_edges_meet N hN _ hNmeet, ?_, hNmeet⟩
  · intro v hv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    rw [show N.verts = ⋃ i, (M i).verts from Subgraph.verts_iSup]
    exact Set.mem_iUnion.mpr ⟨i, hcover i hi⟩
  · intro v hv
    rw [show N.verts = ⋃ i, (M i).verts from Subgraph.verts_iSup] at hv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨i, hverts i hi⟩
  · apply _root_.SimpleGraph.disjoint_left.mpr
    intro u v huv hNuv
    obtain ⟨i, hi⟩ := Subgraph.iSup_adj.mp hNuv
    exact _root_.SimpleGraph.disjoint_left.mp (hdis i) u v huv hi
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
omit [Fintype V] in
theorem matching_neighbor_ncard [Finite V] (G : _root_.SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsMatching) (v : V) :
    (M.spanningCoe.neighborSet v).ncard = if v ∈ M.verts then 1 else 0 := by
  classical
  let := Fintype.ofFinite V
  by_cases hv : v ∈ M.verts
  · rw [if_pos hv]
    have hsmall : (M.spanningCoe.neighborSet v).ncard ≤ 1 := by
      apply Set.ncard_le_one_iff_subsingleton.mpr
      intro x hx y hy
      exact hM.eq_of_adj_left hx hy
    obtain ⟨w, hw, _⟩ := hM hv
    have hpos : 0 < (M.spanningCoe.neighborSet v).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩
    omega
  · rw [if_neg hv]
    have hempty : M.spanningCoe.neighborSet v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hv (show M.Adj v w from hw).fst_mem
    rw [hempty, Set.ncard_empty]
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]
omit [Fintype V] in
theorem matching_family_degree [Finite V] (G : _root_.SimpleGraph V) (M : I → G.Subgraph)
    (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe)) (v : V) :
    ((⨆ i, (M i).spanningCoe).neighborSet v).ncard =
      ∑ i : I, if v ∈ (M i).verts then 1 else 0 := by
  classical
  let := Fintype.ofFinite V
  rw [neighborSet_iSup, Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) (fun i j hij ↦
    disjoint_neighborSet.mpr (hdis hij) v)]
  simp only [finsum_eq_sum_of_fintype, matching_neighbor_ncard G _ (hM _)]
end Erdos19
end

section
namespace Erdos19.SetHypergraph
universe u
variable {X : Type u}
def EdgeColoring.restrict {H J : SetHypergraph X} {K : Type*}
    (c : J.EdgeColoring K) (hHJ : H ⊆ J) : H.EdgeColoring K where
  color e := c ⟨e.1, hHJ e.2⟩
  valid := by
    intro e f hef hinter hsame
    apply c.valid (e := ⟨e.1, hHJ e.2⟩) (f := ⟨f.1, hHJ f.2⟩)
      (fun h ↦ hef (Subtype.ext (congrArg (fun z : J ↦ z.1) h))) hinter
    exact hsame
def twoGraph (H : SetHypergraph X) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ({x, y} : Set X) ∈ H
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, by simpa only [Set.pair_comm] using h.2⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩
@[simp]
lemma twoGraph_adj (H : SetHypergraph X) (x y : X) :
    H.twoGraph.Adj x y ↔ x ≠ y ∧ ({x, y} : Set X) ∈ H := Iff.rfl
lemma eq_pair_of_ncard_eq_two [Finite X] {e : Set X} {x y : X}
    (he : e.ncard = 2) (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) :
    e = {x, y} := by
  classical
  let := Fintype.ofFinite X
  have hsub : ({x, y} : Set X) ⊆ e := by
    intro z hz
    rcases hz with (rfl | rfl)
    · exact hx
    · exact hy
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [he, Set.ncard_pair hxy])).symm
lemma incidentEdges_ncard_le_card_pred [Fintype X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (hsize : ∀ e : H, 2 ≤ e.1.ncard) (x : X) :
    (H.incidentEdges x).ncard ≤ Fintype.card X - 1 := by
  simpa using H.incidentEdges_ncard_mul_sub_one_le hlinear x 2
    (fun e _ ↦ hsize e)
noncomputable def incidentExcess [Fintype X] (H : SetHypergraph X) (x : X) : ℕ :=
  ∑ e : H.incidentEdges x, (e.1.1.ncard - 2)
lemma twoGraph_neighbor_ncard [Fintype X] (H : SetHypergraph X) (x : X) :
    (H.twoGraph.neighborSet x).ncard =
      Fintype.card {e : H.incidentEdges x // e.1.1.ncard = 2} := by
  classical
  let I := {e : H.incidentEdges x // e.1.1.ncard = 2}
  let f : H.twoGraph.neighborSet x → I := fun y ↦ by
    have hy : x ≠ y.1 ∧ ({x, y.1} : Set X) ∈ H :=
      (H.twoGraph_adj x y.1).mp y.2
    exact ⟨⟨⟨{x, y.1}, hy.2⟩, Or.inl rfl⟩, Set.ncard_pair hy.1⟩
  have hinj : Function.Injective f := by
    intro y z h
    have hp : ({x, y.1} : Set X) = {x, z.1} :=
      congrArg (fun e : I ↦ e.1.1.1) h
    have hy : y.1 ∈ ({x, z.1} : Set X) := hp ▸ (by simp)
    rcases hy with hy | hy
    · exact (y.2.1 hy.symm).elim
    · exact Subtype.ext hy
  have hsurj : Function.Surjective f := by
    intro e
    have hcard : e.1.1.1.ncard = 2 := e.2
    obtain ⟨y, hy, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by omega :
      1 < e.1.1.1.ncard) x
    have hepair : e.1.1.1 = {x, y} :=
      eq_pair_of_ncard_eq_two hcard hyx.symm e.1.2 hy
    have hpair : ({x, y} : Set X) ∈ H := hepair ▸ e.1.1.2
    refine ⟨⟨y, hyx.symm, hpair⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact hepair.symm
  let _ : Fintype (H.twoGraph.neighborSet x) := Fintype.ofFinite _
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  simpa only [Set.fintypeCard_eq_ncard] using hcard
noncomputable def largeDegree [Fintype X] (H : SetHypergraph X) (x : X) : ℕ :=
  Fintype.card {e : H.incidentEdges x // 3 ≤ e.1.1.ncard}
lemma largeDegree_eq_sum [Fintype X] (H : SetHypergraph X) (x : X) :
    H.largeDegree x = ∑ e : H.incidentEdges x, if 3 ≤ e.1.1.ncard then 1 else 0 := by
  classical
  simp [largeDegree, Fintype.card_subtype]
lemma twoGraph_degree_add_largeDegree [Fintype X] (H : SetHypergraph X)
    (hsize : ∀ e : H, 2 ≤ e.1.ncard) (x : X) :
    (H.twoGraph.neighborSet x).ncard + H.largeDegree x =
      (H.incidentEdges x).ncard := by
  classical
  have htwo : Fintype.card {e : H.incidentEdges x // e.1.1.ncard = 2} =
      ∑ e : H.incidentEdges x, if e.1.1.ncard = 2 then 1 else 0 := by
    simp [Fintype.card_subtype]
  rw [H.twoGraph_neighbor_ncard, htwo, H.largeDegree_eq_sum, ← Finset.sum_add_distrib]
  calc
    (∑ e : H.incidentEdges x,
        ((if e.1.1.ncard = 2 then 1 else 0) + (if 3 ≤ e.1.1.ncard then 1 else 0))) =
        ∑ _e : H.incidentEdges x, 1 := by
          apply Finset.sum_congr rfl
          intro e _
          have he := hsize e.1
          split_ifs <;> omega
    _ = (H.incidentEdges x).ncard := by simp [Set.fintypeCard_eq_ncard]
lemma largeDegree_le_incidentExcess [Fintype X] (H : SetHypergraph X) (x : X) :
    H.largeDegree x ≤ H.incidentExcess x := by
  classical
  rw [H.largeDegree_eq_sum]
  unfold incidentExcess
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> omega
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]
def colorCovered (H : SetHypergraph V) (c : H.EdgeColoring I) (i : I) : Set V :=
  {v | ∃ e : H, c.color e = i ∧ v ∈ e.1}
omit [Fintype V] in
theorem colorCovered_count [Finite V] (H : SetHypergraph V) (c : H.EdgeColoring I) (v : V) :
    (∑ i : I, if v ∈ H.colorCovered c i then 1 else 0) = (H.incidentEdges v).ncard := by
  classical
  let := Fintype.ofFinite V
  let f : H.incidentEdges v → {i : I // v ∈ H.colorCovered c i} :=
    fun e ↦ ⟨c.color e.1, e.1, rfl, e.2⟩
  have hf : Function.Injective f := by
    intro e g heq
    apply Subtype.ext
    by_contra hne
    have hcolor : c.color e.1 = c.color g.1 := congrArg Subtype.val heq
    exact c.valid hne ⟨v, e.2, g.2⟩ hcolor
  have hs : Function.Surjective f := by
    rintro ⟨i, e, hei, hv⟩
    exact ⟨⟨e, hv⟩, Subtype.ext hei⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hf, hs⟩)
  calc
    (∑ i : I, if v ∈ H.colorCovered c i then 1 else 0) =
        Fintype.card {i : I // v ∈ H.colorCovered c i} := by simp [Fintype.card_subtype]
    _ = Fintype.card (H.incidentEdges v) := hcard.symm
    _ = (H.incidentEdges v).ncard := Set.fintypeCard_eq_ncard _
end Erdos19.SetHypergraph
end

section
namespace Erdos19
open Finset
open scoped Classical
theorem ncard_eq_sum_indicator {V : Type*} [Fintype V] (S : Set V) :
    S.ncard = ∑ v : V, if v ∈ S then 1 else 0 := by
  classical
  rw [← Set.fintypeCard_eq_ncard S]
  simp [Fintype.card_subtype]
namespace SetHypergraph
variable {V I : Type*} [Fintype V] [Fintype I]
omit [Fintype I] [Fintype V] in
theorem colorCovered_eq_coveredVertices (H : SetHypergraph V) (c : H.EdgeColoring I) (i : I) :
    H.colorCovered c i = H.coveredVertices {e | c.color e = i} := by
  ext v
  simp [colorCovered, coveredVertices]
end SetHypergraph
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]
omit [Fintype V] in
theorem matching_family_load_at_required_vertex [Finite V] (G : _root_.SimpleGraph V)
    (M : I → G.Subgraph) (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe)
    (A : I → Set V) (U Y : Set V) (hUY : Disjoint U Y)
    (hverts : ∀ i, (M i).verts ⊆ A i ∪ Y) (a : ℕ)
    (hrequests : ∀ v, (∑ i : I, if v ∈ A i then 1 else 0) ≤ a) (v : V) (hv : v ∈ U) :
    ((⨆ i, (M i).spanningCoe).neighborSet v).ncard ≤ a := by
  classical
  let := Fintype.ofFinite V
  rw [matching_family_degree G M hM hdis]
  apply le_trans _ (hrequests v)
  apply sum_le_sum
  intro i _
  by_cases hvM : v ∈ (M i).verts
  · have hvA : v ∈ A i := (hverts i hvM).resolve_right (Set.disjoint_left.mp hUY hv)
    simp only [hvM, hvA, ↓reduceIte, le_refl]
  · simp only [hvM, ↓reduceIte, Nat.zero_le]
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V I : Type*} [Fintype V]
omit [Fintype V] in
theorem exists_reservoir_repair_family [Finite V] (G used : _root_.SimpleGraph V)
    (U Y : Set V) (hUY : Disjoint U Y) (X : I → Set V)
    (hX : Pairwise fun i j ↦ Disjoint (X i) (X j)) (hXcover : ∀ v, ∃ i, v ∈ X i)
    (missing initialLoad requests : ℕ)
    (hused : ∀ u ∈ U, (used.neighborSet u).ncard ≤ initialLoad) (m : ℕ) :
    ∀ (A : Fin m → Set V) (B : Fin m → I → Set V),
      (∀ i, A i ⊆ U) → (∀ i j, B i j ⊆ Y) → (∀ i j, B i j ⊆ X j) →
      (∀ i j, missing + initialLoad + requests ≤ (B i j).ncard) →
      (∀ i j u, u ∈ A i ∩ X j →
        (((A i ∩ X j) ∪ B i j) \ G.neighborSet u).ncard ≤ missing) →
      (∀ v, (∑ i : Fin m, if v ∈ A i then 1 else 0) ≤ requests) →
      ∃ M : Fin m → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ A i ⊆ (M i).verts ∧
          (M i).verts ⊆ A i ∪ ⋃ j, B i j ∧
          (M i).verts.ncard ≤ 2 * (A i).ncard ∧ Disjoint used (M i).spanningCoe) ∧
        Pairwise fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe := by
  classical
  let := Fintype.ofFinite V
  induction m with
  | zero =>
    intro A B _ _ _ _ _ _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro A B hAU hBY hBX hBsize hmissing hrequests
    let A₀ : Fin m → Set V := fun i ↦ A i.castSucc
    let B₀ : Fin m → I → Set V := fun i ↦ B i.castSucc
    have hrequests₀ : ∀ v, (∑ i : Fin m, if v ∈ A₀ i then 1 else 0) ≤ requests := by
      intro v
      have h := hrequests v
      rw [Fin.sum_univ_castSucc] at h
      dsimp only [A₀]
      omega
    obtain ⟨M, hM, hdis⟩ := ih A₀ B₀ (fun i ↦ hAU i.castSucc)
      (fun i ↦ hBY i.castSucc) (fun i ↦ hBX i.castSucc)
      (fun i ↦ hBsize i.castSucc) (fun i ↦ hmissing i.castSucc) hrequests₀
    let P := ⨆ i : Fin m, (M i).spanningCoe
    let used' := used ⊔ P
    let A' : I → Set V := fun j ↦ A (Fin.last m) ∩ X j
    let B' : I → Set V := B (Fin.last m)
    have hMverts : ∀ i, (M i).verts ⊆ A₀ i ∪ Y := by
      intro i v hv
      rcases (hM i).2.2.1 hv with hv | hv
      · exact Or.inl hv
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
        exact Or.inr (hBY i.castSucc j hj)
    have hPload : ∀ u ∈ U, (P.neighborSet u).ncard ≤ requests := by
      intro u hu
      exact matching_family_load_at_required_vertex G M (fun i ↦ (hM i).1) hdis A₀ U Y
        hUY hMverts requests hrequests₀ u hu
    have hblocks : Pairwise fun j k ↦ Disjoint (A' j ∪ B' j) (A' k ∪ B' k) := by
      intro j k hjk
      apply (hX hjk).mono
      · exact Set.union_subset Set.inter_subset_right (hBX _ j)
      · exact Set.union_subset Set.inter_subset_right (hBX _ k)
    have hAB : ∀ j, Disjoint (A' j) (B' j) := by
      intro j
      exact hUY.mono (Set.inter_subset_left.trans (hAU _))
        (hBY _ j)
    have hbuffer : ∀ j, missing + (initialLoad + requests) ≤ (B' j).ncard := by
      intro j
      have hsize := hBsize (Fin.last m) j
      change missing + (initialLoad + requests) ≤ (B (Fin.last m) j).ncard
      omega
    have hmiss : ∀ j u, u ∈ A' j →
        ((A' j ∪ B' j) \ G.neighborSet u).ncard ≤ missing := by
      exact hmissing (Fin.last m)
    have hload : ∀ j u, u ∈ A' j →
        (used'.neighborSet u).ncard ≤ initialLoad + requests := by
      intro j u hu
      have huU := hAU (Fin.last m) hu.1
      change ((used ⊔ P).neighborSet u).ncard ≤ _
      rw [neighborSet_sup]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hused u huU) (hPload u huU))
    obtain ⟨N, hN, hcoverN, hvertsN, hcardN, hdisN, _⟩ :=
      exists_disjoint_block_matching_repair G used' A' B' missing (initialLoad + requests)
        hblocks hAB hbuffer hmiss hload
    have hAunion : (⋃ j, A' j) = A (Fin.last m) := by
      ext v
      constructor
      · intro hv
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
        exact hj.1
      · intro hv
        obtain ⟨j, hj⟩ := hXcover v
        exact Set.mem_iUnion.mpr ⟨j, hv, hj⟩
    rw [hAunion] at hcoverN hcardN
    have hNverts : N.verts ⊆ A (Fin.last m) ∪ ⋃ j, B (Fin.last m) j := by
      intro v hv
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hvertsN hv)
      rcases hj with hj | hj
      · exact Or.inl hj.1
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)
    have husedN : Disjoint used N.spanningCoe := hdisN.mono_left le_sup_left
    have hMN : ∀ i, Disjoint (M i).spanningCoe N.spanningCoe := by
      intro i
      exact hdisN.mono_left ((le_iSup (fun j ↦ (M j).spanningCoe) i).trans le_sup_right)
    refine ⟨Fin.snoc M N, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simpa only [Fin.snoc_last] using ⟨hN, hcoverN, hNverts, hcardN, husedN⟩
      | cast i =>
        simpa only [Fin.snoc_castSucc, A₀, B₀] using hM i
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (hij rfl).elim
        | cast j => simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (hMN j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hMN i
        | cast j =>
          simpa only [Fin.snoc_castSucc] using
            hdis (fun heq ↦ hij (congrArg Fin.castSucc heq))
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V : Type*}
noncomputable def pairCode (e : Set V) (he : e.ncard = 2) : Sym2 V :=
  Classical.choose (show ∃ q : Sym2 V, (q : Set V) = e from by
    obtain ⟨x, y, _, hxy⟩ := Set.ncard_eq_two.mp he
    exact ⟨s(x, y), by simpa only [Sym2.coe_mk] using hxy.symm⟩)
theorem coe_pairCode (e : Set V) (he : e.ncard = 2) :
    (pairCode e he : Set V) = e := by
  unfold pairCode
  exact Classical.choose_spec (p := fun q : Sym2 V ↦ (q : Set V) = e) _
theorem pairCode_eq_pair {e : Set V} (he : e.ncard = 2) (x y : V)
    (hxy : e = {x, y}) : pairCode e he = s(x, y) := by
  apply SetLike.coe_injective
  rw [coe_pairCode, hxy, Sym2.coe_mk]
theorem exists_pair_at [Finite V] {e : Set V} (he : e.ncard = 2) {x : V} (hx : x ∈ e) :
    ∃ y, x ≠ y ∧ e = {x, y} := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨y, hy, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < e.ncard) x
  exact ⟨y, hyx.symm, SetHypergraph.eq_pair_of_ncard_eq_two he hyx.symm hx hy⟩
namespace SetHypergraph
theorem pairCode_mem_twoGraph (H : SetHypergraph V) (e : H) (he : e.1.ncard = 2) :
    pairCode e.1 he ∈ H.twoGraph.edgeSet := by
  obtain ⟨x, y, hxy, hexy⟩ := Set.ncard_eq_two.mp he
  rw [pairCode_eq_pair he x y hexy]
  have hadj : H.twoGraph.Adj x y := ⟨hxy, hexy ▸ e.2⟩
  simpa only [mem_edgeSet] using hadj
noncomputable def pairLabel {K : Type*} (H : SetHypergraph V)
    (c : H.twoGraph.EdgeLabeling K) (e : H) (he : e.1.ncard = 2) : K :=
  c ⟨pairCode e.1 he, H.pairCode_mem_twoGraph e he⟩
theorem pairLabel_eq_get {K : Type*} (H : SetHypergraph V)
    (c : H.twoGraph.EdgeLabeling K) (e : H) (he : e.1.ncard = 2)
    (x y : V) (hxy : H.twoGraph.Adj x y) (hexy : e.1 = {x, y}) :
    H.pairLabel c e he = c.get x y hxy := by
  unfold pairLabel EdgeLabeling.get
  congr 1
  exact Subtype.ext (pairCode_eq_pair he x y hexy)
end SetHypergraph
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V I : Type*} {G : _root_.SimpleGraph V}
def matchingEdges (M : G.Subgraph) : SetHypergraph V :=
  {e | ∃ x y, M.Adj x y ∧ e = {x, y}}
theorem matchingEdges_pair_iff (M : G.Subgraph) (x y : V) :
    ({x, y} : Set V) ∈ matchingEdges M ↔ M.Adj x y := by
  constructor
  · rintro ⟨u, v, huv, heq⟩
    rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    · exact huv.symm
  · intro h
    exact ⟨x, y, h, rfl⟩
theorem matchingEdges_size (M : G.Subgraph) {e : Set V} (he : e ∈ matchingEdges M) :
    e.ncard = 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := he
  exact Set.ncard_pair hxy.adj_sub.ne
theorem matchingEdges_vertex_mem (M : G.Subgraph) {e : Set V}
    (he : e ∈ matchingEdges M) {v : V} (hv : v ∈ e) : v ∈ M.verts := by
  obtain ⟨x, y, hxy, rfl⟩ := he
  rcases hv with rfl | rfl
  · exact hxy.fst_mem
  · exact hxy.snd_mem
theorem matchingEdges_intersect_eq [Finite V] (M : G.Subgraph) (hM : M.IsMatching)
    {e f : Set V} (he : e ∈ matchingEdges M) (hf : f ∈ matchingEdges M)
    (hinter : (e ∩ f).Nonempty) : e = f := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨v, hve, hvf⟩ := hinter
  obtain ⟨x, _, hex⟩ := exists_pair_at (matchingEdges_size M he) hve
  obtain ⟨y, _, hfy⟩ := exists_pair_at (matchingEdges_size M hf) hvf
  have hx : M.Adj v x := (matchingEdges_pair_iff M v x).mp (hex ▸ he)
  have hy : M.Adj v y := (matchingEdges_pair_iff M v y).mp (hfy ▸ hf)
  have hxy := hM.eq_of_adj_left hx hy
  rw [hex, hfy, hxy]
def matchingFamilyHypergraph (M : I → G.Subgraph) : SetHypergraph V :=
  ⋃ i, matchingEdges (M i)
theorem matchingFamily_pair_iff (M : I → G.Subgraph) (x y : V) :
    ({x, y} : Set V) ∈ matchingFamilyHypergraph M ↔ ∃ i, (M i).Adj x y := by
  simp only [matchingFamilyHypergraph, Set.mem_iUnion, matchingEdges_pair_iff]
theorem matchingFamily_subset (H : SetHypergraph V) (M : I → H.twoGraph.Subgraph) :
    matchingFamilyHypergraph M ⊆ H := by
  intro e he
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
  obtain ⟨x, y, hxy, rfl⟩ := hi
  exact hxy.adj_sub.2
theorem exists_matching_family_hypergraph_coloring [Finite V]
    (M : I → G.Subgraph) (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) :
    ∃ c : (matchingFamilyHypergraph M).EdgeColoring I,
      (∀ (e : matchingFamilyHypergraph M) i, e.1 ∈ matchingEdges (M i) → c e = i) ∧
      (∀ i, (matchingFamilyHypergraph M).coveredVertices {e | c e = i} = (M i).verts) := by
  classical
  let := Fintype.ofFinite V
  let H := matchingFamilyHypergraph M
  have hex (e : H) : ∃ i, e.1 ∈ matchingEdges (M i) := Set.mem_iUnion.mp e.2
  choose color hcolor using hex
  have hproper : ∀ {e f : H}, e ≠ f → (e.1 ∩ f.1).Nonempty → color e ≠ color f := by
    intro e f hef hinter heq
    apply hef
    apply Subtype.ext
    apply matchingEdges_intersect_eq (M (color e)) (hM _) (hcolor e) _ hinter
    simpa only [heq] using hcolor f
  let c : H.EdgeColoring I := ⟨color, @hproper⟩
  have hindex (e : H) (i : I) (he : e.1 ∈ matchingEdges (M i)) : c e = i := by
    by_contra hne
    obtain ⟨x, y, hxy, hexy⟩ := he
    have hother : (M (c e)).Adj x y := (matchingEdges_pair_iff _ x y).mp (hexy ▸ hcolor e)
    exact _root_.SimpleGraph.disjoint_left.mp (hdis hne) x y hother hxy
  refine ⟨c, hindex, ?_⟩
  intro i
  ext v
  constructor
  · intro hv
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hei, hve⟩ := Set.mem_iUnion.mp he
    have heM : e.1 ∈ matchingEdges (M i) := by
      simpa only [show color e = i from hei] using hcolor e
    exact matchingEdges_vertex_mem _ heM hve
  · intro hv
    obtain ⟨w, hvw, _⟩ := hM i hv
    have heM : ({v, w} : Set V) ∈ matchingEdges (M i) :=
      (matchingEdges_pair_iff _ v w).mpr hvw
    let e : H := ⟨{v, w}, Set.mem_iUnion.mpr ⟨i, heM⟩⟩
    exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨hindex e i heM, Or.inl rfl⟩⟩
end Erdos19
end

section
namespace Erdos19.SetHypergraph
variable {V P : Type*}
noncomputable def unionColoring (L M : SetHypergraph V)
    (cL : L.EdgeColoring P) (cM : M.EdgeColoring P)
    (hcross : ∀ e : L, ∀ f : M, (e.1 ∩ f.1).Nonempty → cL.color e ≠ cM.color f) :
    (L ∪ M).EdgeColoring P := by
  classical
  let c : ↥(L ∪ M) → P := fun e ↦
    if he : e.1 ∈ L then cL ⟨e.1, he⟩ else cM ⟨e.1, e.2.resolve_left he⟩
  refine ⟨c, ?_⟩
  intro e f hef hinter hsame
  by_cases he : e.1 ∈ L
  · by_cases hf : f.1 ∈ L
    · have hne : (⟨e.1, he⟩ : L) ≠ ⟨f.1, hf⟩ :=
        fun h ↦ hef (Subtype.ext (congrArg (fun z : L ↦ z.1) h))
      exact cL.valid hne hinter (by simpa [c, he, hf] using hsame)
    · exact hcross ⟨e.1, he⟩ ⟨f.1, f.2.resolve_left hf⟩ hinter
        (by simpa [c, he, hf] using hsame)
  · by_cases hf : f.1 ∈ L
    · have hinter' : (f.1 ∩ e.1).Nonempty := by simpa only [Set.inter_comm] using hinter
      exact hcross ⟨f.1, hf⟩ ⟨e.1, e.2.resolve_left he⟩ hinter'
        (by simpa [c, he, hf] using hsame.symm)
    · have hne : (⟨e.1, e.2.resolve_left he⟩ : M) ≠ ⟨f.1, f.2.resolve_left hf⟩ :=
        fun h ↦ hef (Subtype.ext (congrArg (fun z : M ↦ z.1) h))
      exact cM.valid hne hinter (by simpa [c, he, hf] using hsame)
@[simp] theorem unionColoring_left (L M : SetHypergraph V)
    (cL : L.EdgeColoring P) (cM : M.EdgeColoring P)
    (hcross : ∀ e : L, ∀ f : M, (e.1 ∩ f.1).Nonempty → cL.color e ≠ cM.color f)
    (e : L) : (L.unionColoring M cL cM hcross).color ⟨e.1, Or.inl e.2⟩ = cL.color e := by
  simp only [unionColoring, dif_pos e.2]
theorem unionColoring_right (L M : SetHypergraph V)
    (cL : L.EdgeColoring P) (cM : M.EdgeColoring P)
    (hcross : ∀ e : L, ∀ f : M, (e.1 ∩ f.1).Nonempty → cL.color e ≠ cM.color f)
    (e : M) (he : e.1 ∉ L) :
    (L.unionColoring M cL cM hcross).color ⟨e.1, Or.inr e.2⟩ = cM.color e := by
  simp only [unionColoring, dif_neg he]
theorem unionColoring_covered_subset (L M : SetHypergraph V)
    (cL : L.EdgeColoring P) (cM : M.EdgeColoring P)
    (hcross : ∀ e : L, ∀ f : M, (e.1 ∩ f.1).Nonempty → cL.color e ≠ cM.color f)
    (a : P) :
    (L ∪ M).coveredVertices {e | (L.unionColoring M cL cM hcross).color e = a} ⊆
      L.coveredVertices {e | cL.color e = a} ∪ M.coveredVertices {e | cM.color e = a} := by
  intro v hv
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
  obtain ⟨hcolor, hve⟩ := Set.mem_iUnion.mp he
  by_cases heL : e.1 ∈ L
  · left
    apply Set.mem_iUnion.mpr ⟨⟨e.1, heL⟩, ?_⟩
    apply Set.mem_iUnion.mpr ⟨?_, hve⟩
    simpa only [Set.mem_ofPred_eq, unionColoring, dif_pos heL] using hcolor
  · right
    apply Set.mem_iUnion.mpr ⟨⟨e.1, e.2.resolve_left heL⟩, ?_⟩
    apply Set.mem_iUnion.mpr ⟨?_, hve⟩
    simpa only [Set.mem_ofPred_eq, unionColoring, dif_neg heL] using hcolor
end Erdos19.SetHypergraph
end

section
namespace Erdos19
namespace SetHypergraph
variable {V : Type*} [Fintype V]
end SetHypergraph
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open Finset
variable {V C D : Type*}
def EdgeColoring.mapEmbedding {H : SetHypergraph V} (c : H.EdgeColoring C) (j : C ↪ D) :
    H.EdgeColoring D where
  color e := j (c.color e)
  valid := fun {_ _} hne hinter heq ↦ c.valid hne hinter (j.injective heq)
theorem IsCoverBoundedColoring.mapEmbedding {H : SetHypergraph V}
    (c : H.EdgeColoring C) (A : ℕ) (hc : H.IsCoverBoundedColoring c A) (j : C ↪ D) :
    H.IsCoverBoundedColoring (c.mapEmbedding j) A := by
  intro a
  by_cases hex : ∃ b : C, j b = a
  · obtain ⟨b, rfl⟩ := hex
    have hclass : ({e : H | (c.mapEmbedding j).color e = j b} : Set H) =
        {e : H | c.color e = b} := by
      ext e
      exact j.injective.eq_iff
    simpa only [hclass] using hc b
  · left
    have hclass : ({e : H | (c.mapEmbedding j).color e = a} : Set H) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro e he
      exact hex ⟨c.color e, he⟩
    simp only [hclass, Set.ncard_empty, Nat.zero_le]
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
variable {V I : Type*} [Fintype V]
omit [Fintype V] in
theorem unionColoring_covered_eq_of_disjoint (J K : SetHypergraph V)
    (cJ : J.EdgeColoring I) (cK : K.EdgeColoring I) (hJK : Disjoint J K)
    (hcross : ∀ e : J, ∀ f : K, (e.1 ∩ f.1).Nonempty → cJ e ≠ cK f) (i : I) :
    (J ∪ K).coveredVertices {e | (J.unionColoring K cJ cK hcross) e = i} =
      J.coveredVertices {e | cJ e = i} ∪ K.coveredVertices {e | cK e = i} := by
  apply Set.Subset.antisymm (J.unionColoring_covered_subset K cJ cK hcross i)
  intro v hv
  rcases hv with hv | hv
  · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hei, hve⟩ := Set.mem_iUnion.mp he
    refine Set.mem_iUnion.mpr ⟨⟨e.1, Or.inl e.2⟩, Set.mem_iUnion.mpr ⟨?_, hve⟩⟩
    exact (J.unionColoring_left K cJ cK hcross e).trans hei
  · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hei, hve⟩ := Set.mem_iUnion.mp he
    refine Set.mem_iUnion.mpr ⟨⟨e.1, Or.inr e.2⟩, Set.mem_iUnion.mpr ⟨?_, hve⟩⟩
    exact (J.unionColoring_right K cJ cK hcross e
      (fun heJ ↦ Set.disjoint_left.mp hJK heJ e.2)).trans hei
omit [Fintype V] in
theorem twoGraph_sdiff (H J : SetHypergraph V) : (H \ J).twoGraph = H.twoGraph \ J.twoGraph := by
  ext x y
  change (x ≠ y ∧ (({x, y} : Set V) ∈ H ∧ {x, y} ∉ J)) ↔
    ((x ≠ y ∧ ({x, y} : Set V) ∈ H) ∧ ¬(x ≠ y ∧ ({x, y} : Set V) ∈ J))
  tauto
omit [Fintype V] in
theorem extend_coloring_by_indexed_matching_family [Finite V] {P : Type*}
    (J : SetHypergraph V) {G : _root_.SimpleGraph V} (M : P → G.Subgraph)
    (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe)
    (hnew : Disjoint J (matchingFamilyHypergraph M)) (color : J.EdgeColoring I)
    (index : P ↪ I)
    (havoid : ∀ i, Disjoint (J.coveredVertices {e | color e = index i}) (M i).verts) :
    ∃ c : (J ∪ matchingFamilyHypergraph M).EdgeColoring I,
      (∀ e : J, c ⟨e.1, Or.inl e.2⟩ = color e) ∧
      (∀ i, (J ∪ matchingFamilyHypergraph M).coveredVertices {e | c e = index i} =
        J.coveredVertices {e | color e = index i} ∪ (M i).verts) ∧
      (∀ a, J.coveredVertices {e | color e = a} ⊆
        (J ∪ matchingFamilyHypergraph M).coveredVertices {e | c e = a}) ∧
      ∀ e : matchingFamilyHypergraph M, c ⟨e.1, Or.inr e.2⟩ ∈ Set.range index := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨cM, _, hcoverM⟩ := exists_matching_family_hypergraph_coloring M hM hdis
  let cM' := cM.mapEmbedding index
  have hcoverIndex (i : P) :
      (matchingFamilyHypergraph M).coveredVertices {e | cM' e = index i} = (M i).verts := by
    have hclass : ({e : matchingFamilyHypergraph M | cM' e = index i} :
        Set (matchingFamilyHypergraph M)) = {e | cM e = i} := by
      ext e
      exact index.injective.eq_iff
    rw [hclass, hcoverM i]
  have hcross : ∀ e : J, ∀ f : matchingFamilyHypergraph M,
      (e.1 ∩ f.1).Nonempty → color e ≠ cM' f := by
    intro e f hinter heq
    obtain ⟨v, hve, hvf⟩ := hinter
    apply Set.disjoint_left.mp (havoid (cM f))
      (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨heq, hve⟩⟩)
    rw [← hcoverM (cM f)]
    exact Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨rfl, hvf⟩⟩
  let c := J.unionColoring (matchingFamilyHypergraph M) color cM' hcross
  refine ⟨c, J.unionColoring_left _ _ _ _, ?_, ?_, ?_⟩
  · intro i
    rw [unionColoring_covered_eq_of_disjoint J _ color cM' hnew hcross (index i), hcoverIndex i]
  · intro a
    rw [unionColoring_covered_eq_of_disjoint J _ color cM' hnew hcross a]
    exact Set.subset_union_left
  · intro e
    refine ⟨cM e, ?_⟩
    exact (J.unionColoring_right _ color cM' hcross e
      (fun heJ ↦ Set.disjoint_left.mp hnew heJ e.2)).symm
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
variable {V I C : Type*} [Fintype V]
open scoped Classical
omit [Fintype V] in
theorem exists_extension_covering_active_colors [Finite V] (H J : SetHypergraph V) (hJH : J ⊆ H)
    (color : J.EdgeColoring C) (p : ℕ) (index : Fin p ↪ C)
    (U Y : Set V) (hUY : Disjoint U Y) (X : I → Set V)
    (hX : Pairwise fun i j ↦ Disjoint (X i) (X j)) (hXcover : ∀ v, ∃ i, v ∈ X i)
    (missing requests : ℕ) (B : Fin p → I → Set V)
    (hBY : ∀ i j, B i j ⊆ Y) (hBX : ∀ i j, B i j ⊆ X j)
    (hBavoid : ∀ i j, Disjoint (B i j) (J.coveredVertices {e | color e = index i}))
    (hBsize : ∀ i j, missing + requests ≤ (B i j).ncard)
    (hmissing : ∀ i j u, u ∈ (U \ J.coveredVertices {e | color e = index i}) ∩ X j →
      ((((U \ J.coveredVertices {e | color e = index i}) ∩ X j) ∪ B i j) \
        (H \ J).twoGraph.neighborSet u).ncard ≤ missing)
    (hrequests : ∀ v, (∑ i : Fin p,
      if v ∈ U \ J.coveredVertices {e | color e = index i} then 1 else 0) ≤ requests) :
    ∃ J' : SetHypergraph V, ∃ color' : J'.EdgeColoring C,
      J ⊆ J' ∧ J' ⊆ H ∧
      (∀ e : J, ∀ he : e.1 ∈ J', color' ⟨e.1, he⟩ = color e) ∧
      (∀ i, U ⊆ J'.coveredVertices {e | color' e = index i}) ∧
      ∀ a, J.coveredVertices {e | color e = a} ⊆ J'.coveredVertices {e | color' e = a} := by
  classical
  let := Fintype.ofFinite V
  let G := (H \ J).twoGraph
  let A : Fin p → Set V := fun i ↦ U \ J.coveredVertices {e | color e = index i}
  have hused : ∀ u ∈ U, ((⊥ : _root_.SimpleGraph V).neighborSet u).ncard ≤ 0 := by
    intro u _
    simp
  have hrequestsA : ∀ v, (∑ i : Fin p, if v ∈ A i then 1 else 0) ≤ requests := by
    intro v
    apply le_trans _ (hrequests v)
    apply Finset.sum_le_sum
    intro i _
    by_cases hv : v ∈ A i
    · have hv' : v ∈ U \ J.coveredVertices {e | color e = index i} := hv
      simp only [if_pos hv, if_pos hv', le_refl]
    · simp only [if_neg hv, Nat.zero_le]
  obtain ⟨M, hM, hdis⟩ := exists_reservoir_repair_family G ⊥ U Y hUY X hX hXcover
    missing 0 requests hused p A B (fun _ ↦ Set.sdiff_subset) hBY hBX
    (by simpa only [Nat.add_zero] using hBsize) hmissing (by
      intro v
      convert! hrequestsA v using 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hv : v ∈ A i <;> simp only [hv, ↓reduceIte])
  have hnewSubset : matchingFamilyHypergraph M ⊆ H \ J := by
    intro e he
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
    obtain ⟨x, y, hxy, rfl⟩ := hi
    exact hxy.adj_sub.2
  have hnew : Disjoint J (matchingFamilyHypergraph M) :=
    Set.disjoint_left.mpr (fun _ heJ heM ↦ (hnewSubset heM).2 heJ)
  have havoid : ∀ i, Disjoint (J.coveredVertices {e | color e = index i}) (M i).verts := by
    intro i
    apply Set.disjoint_left.mpr
    intro v hvC hvM
    rcases (hM i).2.2.1 hvM with hv | hv
    · exact hv.2 hvC
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
      exact Set.disjoint_left.mp (hBavoid i j) hj hvC
  obtain ⟨color', hagree, hcoverage, hold, _⟩ := J.extend_coloring_by_indexed_matching_family
    M (fun i ↦ (hM i).1) hdis hnew color index havoid
  refine ⟨J ∪ matchingFamilyHypergraph M, color', Set.subset_union_left,
    Set.union_subset hJH (hnewSubset.trans Set.sdiff_subset), ?_, ?_, hold⟩
  · intro e _
    exact hagree e
  · intro i v hv
    rw [hcoverage i]
    by_cases hvC : v ∈ J.coveredVertices {e | color e = index i}
    · exact Or.inl hvC
    · exact Or.inr ((hM i).2.1 ⟨hv, hvC⟩)
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]
theorem sum_edge_weight_add_sdiff (H J : SetHypergraph V) (hJH : J ⊆ H)
    (weight : Set V → ℕ) :
    (∑ e : J, weight e.1) + (∑ e : ↥(H \ J), weight e.1) = ∑ e : H, weight e.1 := by
  classical
  let left : {e : H // e.1 ∈ J} ≃ J :=
    { toFun := fun e ↦ ⟨e.1.1, e.2⟩
      invFun := fun e ↦ ⟨⟨e.1, hJH e.2⟩, e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let right : {e : H // e.1 ∉ J} ≃ ↥(H \ J) :=
    { toFun := fun e ↦ ⟨e.1.1, e.1.2, e.2⟩
      invFun := fun e ↦ ⟨⟨e.1, e.2.1⟩, e.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← left.sum_comp (fun e ↦ weight e.1), ← right.sum_comp (fun e ↦ weight e.1)]
  exact Fintype.sum_subtype_add_sum_subtype (fun e : H ↦ e.1 ∈ J) (fun e ↦ weight e.1)
theorem incident_degree_eq_sum (H : SetHypergraph V) (v : V) :
    (H.incidentEdges v).ncard = ∑ e : H, if v ∈ e.1 then 1 else 0 :=
  ncard_eq_sum_indicator (H.incidentEdges v)
omit [Fintype V] in
theorem incident_degree_add_sdiff [Finite V] (H J : SetHypergraph V) (hJH : J ⊆ H) (v : V) :
    (J.incidentEdges v).ncard + ((H \ J).incidentEdges v).ncard =
      (H.incidentEdges v).ncard := by
  classical
  let := Fintype.ofFinite V
  simp only [incident_degree_eq_sum]
  exact H.sum_edge_weight_add_sdiff J hJH (fun e ↦ if v ∈ e then 1 else 0)
end Erdos19.SetHypergraph
end

section
namespace Erdos19.Vizing
open Finset
open scoped Classical
variable {V K : Type*} [Fintype V] [Fintype K]
omit [Fintype V] in
theorem exists_missing_of_colored_neighbors [Finite V] (G : SimpleGraph V) (C : PartialColoring V K)
    (v : V) (S : Finset V)
    (hS : ∀ w a, G.Adj v w → C s(v, w) = some a → w ∈ S)
    (hcard : S.card < Fintype.card K) : ∃ a, Missing G C v a := by
  classical
  let := Fintype.ofFinite V
  by_contra hnone
  have hpresent : ∀ a : K, ∃ w, G.Adj v w ∧ C s(v, w) = some a := by
    intro a
    have hmissing : ¬Missing G C v a := fun h ↦ hnone ⟨a, h⟩
    exact Classical.not_not.mp ((missing_iff_not_exists G C v a).not.mp hmissing)
  choose f hf using hpresent
  let select : K → S := fun a ↦ ⟨f a, hS (f a) a (hf a).1 (hf a).2⟩
  have hinj : Function.Injective select := by
    intro a b hab
    have hfval : f a = f b := congrArg Subtype.val hab
    have hcol : C s(v, f a) = some b := hfval ▸ (hf b).2
    exact Option.some.inj ((hf a).2.symm.trans hcol)
  have hle := Fintype.card_le_of_injective select hinj
  have hle' : Fintype.card K ≤ S.card := by simpa only [Fintype.card_coe] using hle
  exact (Nat.not_lt_of_ge hle') hcard
theorem exists_missing_of_degree_lt (G : SimpleGraph V) (C : PartialColoring V K)
    (v : V) (hdegree : G.degree v < Fintype.card K) : ∃ a, Missing G C v a := by
  apply exists_missing_of_colored_neighbors G C v (G.neighborFinset v)
  · intro w _ hvw _
    exact (G.mem_neighborFinset v w).mpr hvw
  · simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hdegree
theorem exists_missing_of_uncolored (G : SimpleGraph V) (C : PartialColoring V K)
    (v w : V) (hvw : G.Adj v w) (hzero : C s(v, w) = none)
    (hdegree : G.degree v ≤ Fintype.card K) : ∃ a, Missing G C v a := by
  classical
  apply exists_missing_of_colored_neighbors G C v ((G.neighborFinset v).erase w)
  · intro z a hvz hcolor
    apply mem_erase.mpr
    refine ⟨?_, (G.mem_neighborFinset v z).mpr hvz⟩
    intro hzw
    subst z
    rw [hzero] at hcolor
    contradiction
  · have hw : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
    have hpos : 0 < (G.neighborFinset v).card := card_pos.mpr ⟨w, hw⟩
    rw [card_erase_of_mem hw]
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos ⊢
    omega
end Erdos19.Vizing
end

section
namespace Erdos19.Vizing
open Finset
open scoped Classical
variable {V K : Type*} [Fintype V]
noncomputable def maskToGraph (H : SimpleGraph V) (C : PartialColoring V K) :
    PartialColoring V K := fun e ↦ if e ∈ H.edgeSet then C e else none
omit [Fintype V] in
@[simp] theorem maskToGraph_of_mem (H : SimpleGraph V) (C : PartialColoring V K)
    (e : Sym2 V) (he : e ∈ H.edgeSet) : maskToGraph H C e = C e := by simp [maskToGraph, he]
omit [Fintype V] in
@[simp] theorem maskToGraph_of_not_mem (H : SimpleGraph V) (C : PartialColoring V K)
    (e : Sym2 V) (he : e ∉ H.edgeSet) : maskToGraph H C e = none := by simp [maskToGraph, he]
omit [Fintype V] in
theorem maskToGraph_proper [Finite V] (G H : SimpleGraph V) (C : PartialColoring V K)
    (hC : IsProper H C) : IsProper G (maskToGraph H C) := by
  classical
  let := Fintype.ofFinite V
  intro u v w a _ _ hvc hwc
  have huv : H.Adj u v := by
    by_contra h
    have he : s(u, v) ∉ H.edgeSet := h
    simp only [maskToGraph_of_not_mem H C _ he] at hvc
    contradiction
  have huw : H.Adj u w := by
    by_contra h
    have he : s(u, w) ∉ H.edgeSet := h
    simp only [maskToGraph_of_not_mem H C _ he] at hwc
    contradiction
  rw [maskToGraph_of_mem H C _ huv] at hvc
  rw [maskToGraph_of_mem H C _ huw] at hwc
  exact hC huv huw hvc hwc
theorem complete_of_coloredEdges_card_ge (G : SimpleGraph V) (C : PartialColoring V K)
    (hcard : G.edgeFinset.card ≤ (coloredEdges G C).card) :
    ∀ x y, G.Adj x y → ∃ a, C s(x, y) = some a := by
  classical
  have hsub : coloredEdges G C ⊆ G.edgeFinset := filter_subset _ _
  have heq : coloredEdges G C = G.edgeFinset := eq_of_subset_of_card_le hsub hcard
  intro x y hxy
  have he : s(x, y) ∈ coloredEdges G C := by
    rw [heq]
    simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hxy
  have hsome := ((mem_coloredEdges G C _).mp he).2
  cases hc : C s(x, y) with
  | none => simp [hc] at hsome
  | some a => exact ⟨a, rfl⟩
theorem edge_card_le_colored_add_one (G : SimpleGraph V) (C : PartialColoring V K)
    (e : Sym2 V) (hother : ∀ f, f ∈ G.edgeSet → f ≠ e → (C f).isSome) :
    G.edgeFinset.card ≤ (coloredEdges G C).card + 1 := by
  classical
  have hsub : G.edgeFinset ⊆ insert e (coloredEdges G C) := by
    intro f hf
    by_cases hfe : f = e
    · exact mem_insert.mpr (Or.inl hfe)
    · have hfG : f ∈ G.edgeSet := by simpa only [SimpleGraph.mem_edgeFinset] using hf
      exact mem_insert_of_mem ((mem_coloredEdges G C f).mpr ⟨hfG, hother f hfG hfe⟩)
  exact (card_le_card hsub).trans (card_insert_le _ _)
theorem exists_complete_extension_of_single_uncolored [Fintype K]
    (G : SimpleGraph V) (C : PartialColoring V K) (hC : IsProper G C)
    (x y : V) (hxy : G.Adj x y) (hzero : C s(x, y) = none)
    (hother : ∀ f, f ∈ G.edgeSet → f ≠ s(x, y) → (C f).isSome)
    (hdegree : ∀ v, G.degree v ≤ Fintype.card K)
    (hlow : ∀ z, G.Adj x z → z ≠ y → G.degree z < Fintype.card K) :
    ∃ C' : PartialColoring V K, IsProper G C' ∧
      ∀ u v, G.Adj u v → ∃ a, C' s(u, v) = some a := by
  classical
  have hxmiss := exists_missing_of_uncolored G C x y hxy hzero (hdegree x)
  have hymiss := exists_missing_of_uncolored G C y x hxy.symm
    (by simpa only [Sym2.eq_swap] using hzero) (hdegree y)
  have hneighbors : ∀ z, G.Adj x z → ∃ a, Missing G C z a := by
    intro z hxz
    by_cases hzy : z = y
    · exact hzy ▸ hymiss
    · exact exists_missing_of_degree_lt G C z (hlow z hxz hzy)
  obtain ⟨C', hC', hmore⟩ := exists_improvement_of_missing_neighbors G C hC x y hxy hzero
    hxmiss hneighbors
  have hcards := edge_card_le_colored_add_one G C s(x, y) hother
  exact ⟨C', hC', complete_of_coloredEdges_card_ge G C' (by omega)⟩
end Erdos19.Vizing
end

section
namespace Erdos19.Vizing
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]
def HasMatchingDegreeCore (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ x y z, G.degree x = D → G.Adj x y → G.Adj x z →
    G.degree y = D → G.degree z = D → y = z
theorem HasMatchingDegreeCore.mono {G H : SimpleGraph V} {D : ℕ}
    (hcore : HasMatchingDegreeCore G D) (hdegree : ∀ v, G.degree v ≤ D) (hHG : H ≤ G) :
    HasMatchingDegreeCore H D := by
  have hhigh : ∀ v, H.degree v = D → G.degree v = D := by
    intro v hv
    have hle : H.degree v ≤ G.degree v := H.degree_le_of_le hHG
    have hupper := hdegree v
    omega
  intro x y z hx hxy hxz hy hz
  exact hcore x y z (hhigh x hx) (hHG hxy) (hHG hxz) (hhigh y hy) (hhigh z hz)
theorem exists_edge_with_low_other_neighbors (G : SimpleGraph V) (D : ℕ) (hD : 0 < D)
    (hdegree : ∀ v, G.degree v ≤ D) (hcore : HasMatchingDegreeCore G D) (hG : G ≠ ⊥) :
    ∃ x y, G.Adj x y ∧ ∀ z, G.Adj x z → z ≠ y → G.degree z < D := by
  classical
  by_cases hhigh : ∃ x, G.degree x = D
  · obtain ⟨x, hx⟩ := hhigh
    by_cases hneighbor : ∃ y, G.Adj x y ∧ G.degree y = D
    · obtain ⟨y, hxy, hy⟩ := hneighbor
      refine ⟨x, y, hxy, ?_⟩
      intro z hxz hzy
      by_contra hlt
      have hz : G.degree z = D := Nat.le_antisymm (hdegree z) (Nat.le_of_not_gt hlt)
      exact hzy (hcore x z y hx hxz hxy hz hy)
    · have hpos : 0 < (G.neighborFinset x).card := by
        simpa only [SimpleGraph.card_neighborFinset_eq_degree, hx] using hD
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      have hxy : G.Adj x y := by simpa only [SimpleGraph.mem_neighborFinset] using hy
      refine ⟨x, y, hxy, ?_⟩
      intro z hxz _
      by_contra hlt
      exact hneighbor ⟨z, hxz, Nat.le_antisymm (hdegree z) (Nat.le_of_not_gt hlt)⟩
  · obtain ⟨x, y, hxy⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hG
    refine ⟨x, y, hxy, ?_⟩
    intro z _ _
    by_contra hlt
    exact hhigh ⟨z, Nat.le_antisymm (hdegree z) (Nat.le_of_not_gt hlt)⟩
theorem exists_complete_coloring_of_matching_core (D : ℕ) (hD : 0 < D)
    (G : SimpleGraph V) (hdegree : ∀ v, G.degree v ≤ D)
    (hcore : HasMatchingDegreeCore G D) :
    ∃ C : PartialColoring V (Fin D), IsProper G C ∧
      ∀ x y, G.Adj x y → ∃ a, C s(x, y) = some a := by
  classical
  have hmain : ∀ m : ℕ, ∀ G : SimpleGraph V, G.edgeFinset.card = m →
      (∀ v, G.degree v ≤ D) → HasMatchingDegreeCore G D →
      ∃ C : PartialColoring V (Fin D), IsProper G C ∧
        ∀ x y, G.Adj x y → ∃ a, C s(x, y) = some a := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro G hcard hdegree hcore
      by_cases hG : G = ⊥
      · refine ⟨fun _ ↦ none, ?_, ?_⟩
        · intro u v w a _ _ hc _
          contradiction
        · intro x y hxy
          simp [hG] at hxy
      · obtain ⟨x, y, hxy, hlow⟩ := exists_edge_with_low_other_neighbors G D hD hdegree hcore hG
        let removed : Finset (Sym2 V) := {s(x, y)}
        let H := G.deleteEdges (removed : Set (Sym2 V))
        let : DecidableRel H.Adj := fun u v ↦ Classical.propDecidable (H.Adj u v)
        have hHG : H ≤ G := G.deleteEdges_le _
        have hHdegree : ∀ v, H.degree v ≤ D := fun v ↦
          (H.degree_le_of_le hHG).trans (hdegree v)
        have hHcore : HasMatchingDegreeCore H D := hcore.mono hdegree hHG
        have hHedges : H.edgeFinset = G.edgeFinset.erase s(x, y) := by
          ext e
          simp [H, removed, and_comm]
        have hmem : s(x, y) ∈ G.edgeFinset := by
          simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hxy
        have hHlt : H.edgeFinset.card < m := by
          rw [← hcard, hHedges]
          exact card_erase_lt_of_mem hmem
        obtain ⟨C₀, hC₀, hcomplete₀⟩ := ih H.edgeFinset.card hHlt H rfl hHdegree hHcore
        let C := maskToGraph H C₀
        have hC : IsProper G C := maskToGraph_proper G H C₀ hC₀
        have hzero : C s(x, y) = none := by
          apply maskToGraph_of_not_mem
          simp [H, removed, SimpleGraph.edgeSet_deleteEdges]
        have hother : ∀ e, e ∈ G.edgeSet → e ≠ s(x, y) → (C e).isSome := by
          intro e he hne
          have heH : e ∈ H.edgeSet := by
            simp [H, removed, SimpleGraph.edgeSet_deleteEdges, he, hne]
          change (maskToGraph H C₀ e).isSome
          rw [maskToGraph_of_mem H C₀ e heH]
          induction e using Sym2.inductionOn with
          | hf u v =>
            obtain ⟨a, ha⟩ := hcomplete₀ u v heH
            simp [ha]
        exact exists_complete_extension_of_single_uncolored G C hC x y hxy hzero hother
          (by simpa only [Fintype.card_fin] using hdegree)
          (by simpa only [Fintype.card_fin] using hlow)
  exact hmain G.edgeFinset.card G rfl hdegree hcore
theorem exists_edgeLabeling_of_matching_core (G : SimpleGraph V) (D : ℕ) (hD : 0 < D)
    (hdegree : ∀ v, G.degree v ≤ D) (hcore : HasMatchingDegreeCore G D) :
    ∃ c : G.EdgeLabeling (Fin D), ∀ x y z (hxy : G.Adj x y) (hxz : G.Adj x z),
      c.get x y hxy = c.get x z hxz → y = z := by
  obtain ⟨C, hC, hcomplete⟩ := exists_complete_coloring_of_matching_core D hD G hdegree hcore
  let c : G.EdgeLabeling (Fin D) := fun e ↦ (C e.val).getD ⟨0, hD⟩
  refine ⟨c, ?_⟩
  intro x y z hxy hxz hsame
  obtain ⟨a, ha⟩ := hcomplete x y hxy
  obtain ⟨b, hb⟩ := hcomplete x z hxz
  have hab : a = b := by simpa only [c, SimpleGraph.EdgeLabeling.get, ha, hb,
    Option.getD_some] using hsame
  exact hC hxy hxz ha (hab ▸ hb)
end Erdos19.Vizing
end

section
namespace Erdos19.SetHypergraph
open _root_.SimpleGraph
open scoped Classical
variable {V C : Type*} [Fintype V]
omit [Fintype V] in
theorem exists_edgeColoring_of_pair_labeling [Finite V] (H : SetHypergraph V)
    (hpair : ∀ e : H, e.1.ncard = 2) (label : H.twoGraph.EdgeLabeling C)
    (hlabel : ∀ x y z (hxy : H.twoGraph.Adj x y) (hxz : H.twoGraph.Adj x z),
      label.get x y hxy = label.get x z hxz → y = z) :
    Nonempty (H.EdgeColoring C) := by
  classical
  let := Fintype.ofFinite V
  refine ⟨⟨fun e ↦ H.pairLabel label e (hpair e), ?_⟩⟩
  intro e f hef hinter heq
  obtain ⟨x, hxe, hxf⟩ := hinter
  obtain ⟨y, hxy, hexy⟩ := exists_pair_at (hpair e) hxe
  obtain ⟨z, hxz, hfxz⟩ := exists_pair_at (hpair f) hxf
  have hE : H.twoGraph.Adj x y := ⟨hxy, hexy ▸ e.2⟩
  have hF : H.twoGraph.Adj x z := ⟨hxz, hfxz ▸ f.2⟩
  have hget : label.get x y hE = label.get x z hF := by
    simpa only [H.pairLabel_eq_get label e (hpair e) x y hE hexy,
      H.pairLabel_eq_get label f (hpair f) x z hF hfxz] using heq
  have hyz := hlabel x y z hE hF hget
  apply hef
  apply Subtype.ext
  rw [hexy, hfxz, hyz]
theorem edgeColorable_pairs_of_matching_core (H : SetHypergraph V)
    (hpair : ∀ e : H, e.1.ncard = 2) (D : ℕ) (hD : 0 < D)
    (hdegree : ∀ v, H.twoGraph.degree v ≤ D)
    (hcore : Vizing.HasMatchingDegreeCore H.twoGraph D) : H.EdgeColorable D := by
  classical
  obtain ⟨label, hlabel⟩ := Vizing.exists_edgeLabeling_of_matching_core H.twoGraph D hD
    hdegree hcore
  exact H.exists_edgeColoring_of_pair_labeling hpair label hlabel
end Erdos19.SetHypergraph
end

section
namespace Erdos19
theorem exists_codegree_parameter (delta : ℝ) (hdelta : 0 < delta) :
    ∃ M D₁ : ℕ, ∀ D : ℕ, D₁ ≤ D → 0 < D →
      ∃ L : ℕ, 0 < L ∧ (L : ℝ) < delta * D ∧ D ≤ L * M := by
  obtain ⟨M, hM⟩ := exists_nat_ge (4 / delta)
  refine ⟨M, M, ?_⟩
  intro D hD₁ hD
  have hdeltaD : 4 ≤ delta * (D : ℝ) := by
    have hratio : 4 / delta ≤ (D : ℝ) := hM.trans (by exact_mod_cast hD₁)
    have h := (div_le_iff₀ hdelta).mp hratio
    nlinarith only [h]
  let L := ⌊delta * (D : ℝ) / 2⌋₊
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hLhi : (L : ℝ) ≤ delta * D / 2 := Nat.floor_le (by positivity)
  have hLfloor : delta * (D : ℝ) / 2 < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLlo : delta * (D : ℝ) / 4 ≤ (L : ℝ) := by nlinarith only [hLfloor, hdeltaD]
  have hL : 0 < L := by
    have hpos : (0 : ℝ) < L := by nlinarith only [hLlo, hdeltaD]
    exact_mod_cast hpos
  have hLsmall : (L : ℝ) < delta * D := by
    nlinarith only [hLhi, hdeltaD]
  have hMdelta : 4 ≤ delta * (M : ℝ) := by
    have h := (div_le_iff₀ hdelta).mp hM
    nlinarith only [h]
  have hprod := mul_le_mul_of_nonneg_left hLlo (Nat.cast_nonneg M)
  have hprod' := mul_le_mul_of_nonneg_right hMdelta hDreal.le
  have hDM : (D : ℝ) ≤ L * M := by nlinarith only [hprod, hprod']
  exact ⟨L, hL, hLsmall, by exact_mod_cast hDM⟩
end Erdos19
end

section
namespace Erdos19
theorem scaled_floor_le_div (n c d : ℕ) (hd : 0 < d) :
    c * (n / (c * d)) ≤ n / d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  have h := Nat.mul_div_le n (c * d)
  nlinarith only [h]
end Erdos19
end

section
namespace Erdos19
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]
theorem incident_degree_add_excess_le (H : SetHypergraph V) (hlinear : H.IsLinear)
    (hmin : ∀ e : H, 2 ≤ e.1.ncard) (v : V) :
    (H.incidentEdges v).ncard + H.incidentExcess v ≤ Fintype.card V - 1 := by
  classical
  calc
    _ = (∑ _e : H.incidentEdges v, 1) +
        ∑ e : H.incidentEdges v, (e.1.1.ncard - 2) := by
      simp [incidentExcess, Set.fintypeCard_eq_ncard]
    _ = ∑ e : H.incidentEdges v, (1 + (e.1.1.ncard - 2)) := sum_add_distrib.symm
    _ = ∑ e : H.incidentEdges v, (e.1.1.ncard - 1) := by
      apply sum_congr rfl
      intro e _
      have he := hmin e.1
      omega
    _ ≤ Fintype.card V - 1 := H.sum_incident_ncard_sub_one_le hlinear v
theorem twice_incident_degree_le_card_add_pair_degree (H : SetHypergraph V)
    (hlinear : H.IsLinear) (hmin : ∀ e : H, 2 ≤ e.1.ncard) (v : V) :
    2 * (H.incidentEdges v).ncard ≤
      Fintype.card V - 1 + (H.twoGraph.neighborSet v).ncard := by
  have hsplit := H.twoGraph_degree_add_largeDegree hmin v
  have hexcess := H.incident_degree_add_excess_le hlinear hmin v
  have hlarge := H.largeDegree_le_incidentExcess v
  omega
omit [Fintype V] in
theorem pair_degree_le_incident_degree [Finite V] (H J : SetHypergraph V)
    (hpairs : ∀ e ∈ H, e.ncard = 2 → e ∈ J) (v : V) :
    (H.twoGraph.neighborSet v).ncard ≤ (J.incidentEdges v).ncard := by
  classical
  let := Fintype.ofFinite V
  let f : H.twoGraph.neighborSet v → J.incidentEdges v := fun w ↦
    ⟨⟨{v, w.1}, hpairs _ w.2.2 (Set.ncard_pair w.2.1)⟩, Or.inl rfl⟩
  have hinj : Function.Injective f := by
    intro w z h
    have hpair : ({v, w.1} : Set V) = {v, z.1} :=
      congrArg (fun e : J.incidentEdges v ↦ e.1.1) h
    have hw : w.1 ∈ ({v, z.1} : Set V) := hpair ▸ (by simp)
    rcases hw with hw | hw
    · exact (w.2.1 hw.symm).elim
    · exact Subtype.ext hw
  let _ : Fintype (H.twoGraph.neighborSet v) := Fintype.ofFinite _
  simpa only [Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective f hinj
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
omit [Fintype V] in
theorem incident_degree_lower_of_one_color_exception [Finite V] (J : SetHypergraph V) (m : ℕ)
    (c : J.EdgeColoring (Fin m)) (v : V) (bad : Fin m)
    (hcover : ∀ a, a ≠ bad → v ∈ J.colorCovered c a) :
    m ≤ (J.incidentEdges v).ncard + 1 := by
  classical
  let := Fintype.ofFinite V
  have hpoint (a : Fin m) : 1 ≤ (if v ∈ J.colorCovered c a then 1 else 0) +
      (if a = bad then 1 else 0 : ℕ) := by
    by_cases ha : a = bad
    · simp only [ha, ↓reduceIte]; omega
    · simp only [hcover a ha, ha, ↓reduceIte, Nat.add_zero, le_refl]
  have hsum := sum_le_sum (fun a (_ : a ∈ (univ : Finset (Fin m))) ↦ hpoint a)
  simpa only [sum_add_distrib, colorCovered_count, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, sum_ite_eq', mem_univ, ↓reduceIte] using hsum
omit [Fintype V] in
theorem incident_degree_eq_of_full_color_coverage [Finite V] (J : SetHypergraph V) (m : ℕ)
    (c : J.EdgeColoring (Fin m)) (v : V)
    (hcover : ∀ a, v ∈ J.colorCovered c a) : (J.incidentEdges v).ncard = m := by
  classical
  let := Fintype.ofFinite V
  rw [← J.colorCovered_count c v]
  simp only [hcover, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
theorem edgeColorable_of_almost_saturated_partial_coloring (H J : SetHypergraph V)
    (hJH : J ⊆ H) (hlinear : H.IsLinear) (hmin : ∀ e : H, 2 ≤ e.1.ncard)
    (hpair : ∀ e ∈ H, e ∉ J → e.ncard = 2) (m D : ℕ) (hD : 0 < D)
    (hvertices : Fintype.card V = m + D) (color : J.EdgeColoring (Fin m))
    (U Z : Set V)
    (hcover : ∀ v ∈ U, m ≤ (J.incidentEdges v).ncard + if v ∈ Z then 1 else 0)
    (houtside : ∀ v, v ∉ U → (H \ J).twoGraph.degree v < D)
    (hindependent : ∀ x ∈ Z, ∀ y ∈ Z, ¬H.twoGraph.Adj x y) :
    H.EdgeColorable (m + D) := by
  classical
  let K : SetHypergraph V := H \ J
  let G := K.twoGraph
  have hdegreeCard (v : V) : G.degree v = (G.neighborSet v).ncard := by
    rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  have hcounts (v : V) : G.degree v ≤ D ∧ (v ∉ Z → G.degree v < D) := by
    by_cases hvU : v ∈ U
    · have hsplit := H.incident_degree_add_sdiff J hJH v
      have htotal := H.incidentEdges_ncard_le_card_pred hlinear hmin v
      rw [hvertices] at htotal
      have hpairs := K.pair_degree_le_incident_degree K (fun _ he _ ↦ he) v
      have hc := hcover v hvU
      rw [hdegreeCard]
      change (J.incidentEdges v).ncard + (K.incidentEdges v).ncard = _ at hsplit
      change (G.neighborSet v).ncard ≤ (K.incidentEdges v).ncard at hpairs
      by_cases hvZ : v ∈ Z
      · rw [if_pos hvZ] at hc
        exact ⟨by omega, fun h ↦ (h hvZ).elim⟩
      · rw [if_neg hvZ] at hc
        exact ⟨by omega, fun _ ↦ by omega⟩
    · have h := houtside v hvU
      exact ⟨h.le, fun _ ↦ h⟩
  have hcore : Vizing.HasMatchingDegreeCore G D := by
    intro x y z hx hxy _ hy _
    have hxZ : x ∈ Z := by
      by_contra hxnot
      have h := (hcounts x).2 hxnot
      omega
    have hyZ : y ∈ Z := by
      by_contra hynot
      have h := (hcounts y).2 hynot
      omega
    exact (hindependent x hxZ y hyZ ⟨hxy.1, hxy.2.1⟩).elim
  have hKcolor : K.EdgeColorable D := K.edgeColorable_pairs_of_matching_core
    (fun e ↦ hpair e.1 e.2.1 e.2.2) D hD (fun v ↦ (hcounts v).1) hcore
  have hcolor := J.edgeColorable_union K ⟨color⟩ hKcolor
  have hunion : J ∪ K = H := by
    ext e
    constructor
    · rintro (he | he)
      · exact hJH he
      · exact he.1
    · intro he
      by_cases heJ : e ∈ J
      · exact Or.inl heJ
      · exact Or.inr ⟨he, heJ⟩
  simpa only [hunion] using hcolor
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
variable {V I : Type*} [Fintype V]
open scoped Classical
theorem edgeColorable_of_buffered_partial_coloring (H J : SetHypergraph V)
    (hJH : J ⊆ H) (hlinear : H.IsLinear) (hmin : ∀ e : H, 2 ≤ e.1.ncard)
    (hpair : ∀ e ∈ H, e ∉ J → e.ncard = 2)
    (m D : ℕ) (hD : 0 < D) (hvertices : Fintype.card V = m + D)
    (color : J.EdgeColoring (Fin m)) (p : ℕ) (index : Fin p ↪ Fin m) (bad : Fin m)
    (U Y Z : Set V) (hUY : Disjoint U Y) (X : I → Set V)
    (hX : Pairwise fun i j ↦ Disjoint (X i) (X j)) (hXcover : ∀ v, ∃ i, v ∈ X i)
    (missing requests : ℕ) (B : Fin p → I → Set V)
    (hBY : ∀ i j, B i j ⊆ Y) (hBX : ∀ i j, B i j ⊆ X j)
    (hBavoid : ∀ i j, Disjoint (B i j) (J.coveredVertices {e | color e = index i}))
    (hBsize : ∀ i j, missing + requests ≤ (B i j).ncard)
    (hmissing : ∀ i j u, u ∈ (U \ J.coveredVertices {e | color e = index i}) ∩ X j →
      ((((U \ J.coveredVertices {e | color e = index i}) ∩ X j) ∪ B i j) \
        (H \ J).twoGraph.neighborSet u).ncard ≤ missing)
    (hrequests : ∀ v, (∑ i : Fin p,
      if v ∈ U \ J.coveredVertices {e | color e = index i} then 1 else 0) ≤ requests)
    (hinactive : ∀ a, a ∉ Set.range index → ∀ v ∈ U,
      v ∉ Z ∨ a ≠ bad → v ∈ J.coveredVertices {e | color e = a})
    (houtside : ∀ v, v ∉ U → (H \ J).twoGraph.degree v < D)
    (hindependent : ∀ x ∈ Z, ∀ y ∈ Z, ¬H.twoGraph.Adj x y) :
    H.EdgeColorable (m + D) := by
  classical
  obtain ⟨J', color', hJJ', hJ'H, _, hactive, hold⟩ :=
    H.exists_extension_covering_active_colors J hJH color p index U Y hUY X hX hXcover
      missing requests B hBY hBX hBavoid hBsize hmissing hrequests
  have hcolorCover (v : V) (hv : v ∈ U) (a : Fin m) (ha : v ∉ Z ∨ a ≠ bad) :
      v ∈ J'.coveredVertices {e | color' e = a} := by
    by_cases hactiveA : a ∈ Set.range index
    · obtain ⟨i, rfl⟩ := hactiveA
      exact hactive i hv
    · exact hold a (hinactive a hactiveA v hv ha)
  have hcover : ∀ v ∈ U, m ≤ (J'.incidentEdges v).ncard + if v ∈ Z then 1 else 0 := by
    intro v hv
    by_cases hvZ : v ∈ Z
    · rw [if_pos hvZ]
      apply J'.incident_degree_lower_of_one_color_exception m color' v bad
      intro a ha
      rw [J'.colorCovered_eq_coveredVertices color' a]
      exact hcolorCover v hv a (Or.inr ha)
    · rw [if_neg hvZ, Nat.add_zero]
      apply le_of_eq
      symm
      apply J'.incident_degree_eq_of_full_color_coverage m color' v
      intro a
      rw [J'.colorCovered_eq_coveredVertices color' a]
      exact hcolorCover v hv a (Or.inl hvZ)
  have houtside' : ∀ v, v ∉ U → (H \ J').twoGraph.degree v < D := by
    intro v hv
    have hgraph : (H \ J').twoGraph ≤ (H \ J).twoGraph := by
      intro x y hxy
      exact ⟨hxy.1, hxy.2.1, fun heJ ↦ hxy.2.2 (hJJ' heJ)⟩
    exact (_root_.SimpleGraph.degree_le_of_le hgraph).trans_lt (houtside v hv)
  exact H.edgeColorable_of_almost_saturated_partial_coloring J' hJ'H hlinear hmin
    (fun e he hnot ↦ hpair e he (fun heJ ↦ hnot (hJJ' heJ))) m D hD hvertices color'
    U Z hcover houtside' hindependent
end Erdos19.SetHypergraph
end

section
namespace Erdos19
open Finset
theorem exists_uniform_sample_close_means
    {K I : Type*} [Fintype K] [Nonempty K] [Fintype I]
    (n : ℕ) (hn : 0 < n) (F : I → (Fin n → K) → ℝ)
    (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (hLip : ∀ i, RealCoordinateLipschitzFin (F i) c)
    (hprob : 2 * Fintype.card I * Real.exp (-t ^ 2 / (2 * n * c ^ 2)) < 1) :
    ∃ z : Fin n → K, ∀ i, |F i z - finiteAverage (F i)| < t := by
  classical
  let G : I × Bool → (Fin n → K) → ℝ := fun i ↦
    if i.2 then F i.1 else fun z ↦ -F i.1 z
  let bad : I × Bool → Set (Fin n → K) := fun i ↦ ↑(finiteLowerTail (G i) t)
  let p := Real.exp (-t ^ 2 / (2 * n * c ^ 2))
  let q : ℝ := Fintype.card (Fin n → K)
  have hq : 0 < q := by
    dsimp only [q]
    exact_mod_cast Fintype.card_pos
  have hGLip : ∀ i, RealCoordinateLipschitzFin (G i) c := by
    rintro ⟨i, b⟩
    cases b
    · intro x y j hxy
      simpa only [G, Bool.false_eq_true, ↓reduceIte, neg_sub_neg, abs_sub_comm] using
        hLip i x y j hxy
    · simpa only [G, ↓reduceIte] using hLip i
  have hbad : ∀ i, ((bad i).ncard : ℝ) ≤ p * q := by
    intro i
    have htail := finite_boundedDifferences_lowerTail n (G i) hc ht hn (hGLip i)
    have hmul := (div_le_iff₀ hq).mp htail
    simpa only [bad, Set.ncard_coe_finset] using hmul
  have hsum : (∑ i : I × Bool, ((bad i).ncard : ℝ)) ≤
      (2 * Fintype.card I * p) * q := by
    calc
      (∑ i : I × Bool, ((bad i).ncard : ℝ)) ≤ ∑ _i : I × Bool, p * q :=
        sum_le_sum (fun i _ ↦ hbad i)
      _ = (2 * Fintype.card I * p) * q := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
          nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring
  have htotal : (∑ i : I × Bool, (bad i).ncard) < Fintype.card (Fin n → K) := by
    have hstrict : (∑ i : I × Bool, ((bad i).ncard : ℝ)) < q := by
      exact hsum.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hprob hq)
    dsimp only [q] at hstrict
    exact_mod_cast hstrict
  obtain ⟨z, hz⟩ := exists_avoiding_of_sum_ncard_lt_card bad htotal
  refine ⟨z, ?_⟩
  intro i
  have hlo : finiteAverage (F i) - F i z < t := by
    have h := hz (i, true)
    simpa only [bad, mem_coe, finiteLowerTail, mem_filter, mem_univ, true_and,
      G, ↓reduceIte, not_le] using h
  have hhi : F i z - finiteAverage (F i) < t := by
    have h := hz (i, false)
    simpa only [bad, mem_coe, finiteLowerTail, mem_filter, mem_univ, true_and,
      G, Bool.false_eq_true, ↓reduceIte, finiteAverage_neg, sub_neg_eq_add, not_le,
      sub_eq_add_neg, add_comm, neg_neg] using h
  exact abs_lt.mpr ⟨by linarith, hhi⟩
end Erdos19
end

section
namespace Erdos19
open Finset
theorem finiteAverage_finset_sum {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Finset I) (F : I → Ω → ℝ) :
    finiteAverage (fun z ↦ ∑ i ∈ S, F i z) = ∑ i ∈ S, finiteAverage (F i) := by
  unfold finiteAverage
  rw [sum_comm, sum_div]
theorem finiteAverage_eval_indicator {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    [Nonempty K] [DecidableEq K] (v : V) (a : K) :
    finiteAverage (fun z : V → K ↦ if z v = a then (1 : ℝ) else 0) =
      1 / Fintype.card K := by
  classical
  let E := Equiv.funSplitAt v K
  have h := finiteAverage_comp_equiv E
    (fun p : K × ({w : V // w ≠ v} → K) ↦ if p.1 = a then (1 : ℝ) else 0)
  change finiteAverage (fun z : V → K ↦ if z v = a then (1 : ℝ) else 0) = _ at h
  rw [h]
  have hrest : (Fintype.card ({w : V // w ≠ v} → K) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card ({w : V // w ≠ v} → K) ≠ 0)
  have hinner (x : K) :
      (∑ _z : ({w : V // w ≠ v} → K), if x = a then (1 : ℝ) else 0) =
        if x = a then (Fintype.card ({w : V // w ≠ v} → K) : ℝ) else 0 := by
    by_cases hxa : x = a <;> simp only [hxa, ↓reduceIte, sum_const,
      card_univ, nsmul_eq_mul, mul_one, mul_zero]
  have hsum : (∑ p : K × ({w : V // w ≠ v} → K), if p.1 = a then (1 : ℝ) else 0) =
      (Fintype.card ({w : V // w ≠ v} → K) : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hinner]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  rw [finiteAverage, hsum, Fintype.card_prod, Nat.cast_mul]
  field_simp
def uniformBinCount {V K : Type*} [DecidableEq K]
    (S : Finset V) (a : K) (z : V → K) : ℝ :=
  ∑ v ∈ S, if z v = a then 1 else 0
theorem uniformBinCount_eq_card {V K : Type*} [DecidableEq K]
    (S : Finset V) (a : K) (z : V → K) :
    uniformBinCount S a z = ((S.filter fun v ↦ z v = a).card : ℝ) := by
  simp [uniformBinCount]
theorem finiteAverage_uniformBinCount {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    [Nonempty K] [DecidableEq K] (S : Finset V) (a : K) :
    finiteAverage (uniformBinCount S a) = (S.card : ℝ) / Fintype.card K := by
  change finiteAverage (fun z : V → K ↦ ∑ v ∈ S, if z v = a then (1 : ℝ) else 0) = _
  rw [finiteAverage_finset_sum]
  simp only [finiteAverage_eval_indicator, sum_const, nsmul_eq_mul]
  ring
theorem uniformBinCount_coordinate_bound {V K : Type*} [DecidableEq K]
    (S : Finset V) (a : K) :
    ∀ x y : V → K, ∀ i : V, (∀ j, j ≠ i → x j = y j) →
      |uniformBinCount S a x - uniformBinCount S a y| ≤ 1 := by
  classical
  intro x y i hxy
  by_cases hi : i ∈ S
  · have heq : (∑ j ∈ S.erase i, if x j = a then (1 : ℝ) else 0) =
        ∑ j ∈ S.erase i, if y j = a then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [hxy j (mem_erase.mp hj).1]
    unfold uniformBinCount
    rw [← S.sum_erase_add (fun j ↦ if x j = a then (1 : ℝ) else 0) hi,
      ← S.sum_erase_add (fun j ↦ if y j = a then (1 : ℝ) else 0) hi, heq]
    by_cases hx : x i = a <;> by_cases hy : y i = a <;> simp [hx, hy]
  · have heq : uniformBinCount S a x = uniformBinCount S a y := by
      apply sum_congr rfl
      intro j hj
      rw [hxy j (fun hji ↦ hi (hji ▸ hj))]
    simp only [heq, sub_self, abs_zero]
    norm_num
theorem uniformBinCount_lipschitz {K : Type*} [DecidableEq K]
    {n : ℕ} (S : Finset (Fin n)) (a : K) :
    RealCoordinateLipschitzFin (uniformBinCount S a) 1 :=
  uniformBinCount_coordinate_bound S a
theorem exists_balanced_partition {I K : Type*} [Fintype I] [Fintype K]
    [Nonempty K] [DecidableEq K] (n : ℕ) (hn : 0 < n)
    (S : I → Finset (Fin n)) (t : ℝ) (ht : 0 ≤ t)
    (hprob : 2 * Fintype.card I * Fintype.card K * Real.exp (-t ^ 2 / (2 * n)) < 1) :
    ∃ z : Fin n → K, ∀ i a,
      |(((S i).filter fun v ↦ z v = a).card : ℝ) -
          (S i).card / Fintype.card K| < t := by
  classical
  obtain ⟨z, hz⟩ := exists_uniform_sample_close_means n hn
    (fun i : I × K ↦ uniformBinCount (S i.1) i.2) 1 t (by norm_num) ht
    (fun i ↦ uniformBinCount_lipschitz _ _) (by
      simpa only [Fintype.card_prod, Nat.cast_mul, one_pow, mul_one, mul_assoc] using hprob)
  refine ⟨z, ?_⟩
  intro i a
  simpa only [uniformBinCount_eq_card, finiteAverage_uniformBinCount] using hz (i, a)
end Erdos19
end

section
open Filter Finset
open scoped BigOperators Topology
namespace Erdos76
namespace PippengerSpencerParameters
noncomputable section
theorem tendsto_exp_tail_mul_polynomial (c C : ℝ) (r : ℕ) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ 2 * Real.exp (-c * x) * (C * x ^ r + 1))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ r * Real.exp (-c * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r : ℝ) c hc
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-c * x)) atTop (𝓝 0) := by
    simpa using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) c hc)
  convert (hpow.const_mul (2 * C)).add (hexp.const_mul 2) using 1
  · ext x
    ring
  · norm_num
theorem exists_exp_tail_mul_polynomial_le_one (c C : ℝ) (r : ℕ) (hc : 0 < c) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      2 * Real.exp (-c * (D : ℝ)) * (C * (D : ℝ) ^ r + 1) ≤ 1 := by
  have hnat :
      Tendsto
        (fun D : ℕ ↦ 2 * Real.exp (-c * (D : ℝ)) * (C * (D : ℝ) ^ r + 1))
        atTop (𝓝 0) :=
    (tendsto_exp_tail_mul_polynomial c C r hc).comp tendsto_natCast_atTop_atTop
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp ((tendsto_order.1 hnat).2 1 zero_lt_one)
  exact ⟨D₀, fun D hD ↦ (hD₀ D hD).le⟩
end
end PippengerSpencerParameters
end Erdos76
end

section
namespace Erdos19
theorem eventually_exists_balanced_partition (k C d : ℕ) (hk : 0 < k)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (I : Type*) [Fintype I],
      Fintype.card I ≤ C * n ^ d → ∀ S : I → Finset (Fin n),
      ∃ z : Fin n → Fin k, ∀ i a,
        |(((S i).filter fun v ↦ z v = a).card : ℝ) - (S i).card / k| < eta * n := by
  classical
  let c := eta ^ 2 / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨N₀, hN₀⟩ :=
    Erdos76.PippengerSpencerParameters.exists_exp_tail_mul_polynomial_le_one
      c ((C : ℝ) * k) d hc
  refine ⟨max N₀ 1, ?_⟩
  intro n hn I _ hI S
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hIReal : (Fintype.card I : ℝ) ≤ C * (n : ℝ) ^ d := by exact_mod_cast hI
  have hexp : -(eta * (n : ℝ)) ^ 2 / (2 * n) = -c * n := by
    dsimp only [c]
    field_simp
  have hprob : 2 * Fintype.card I * Fintype.card (Fin k) *
      Real.exp (-(eta * (n : ℝ)) ^ 2 / (2 * n)) < 1 := by
    rw [Fintype.card_fin, hexp]
    calc
      (2 : ℝ) * Fintype.card I * k * Real.exp (-c * n) ≤
          2 * Real.exp (-c * n) * ((C : ℝ) * k * (n : ℝ) ^ d) := by
        have hm := mul_le_mul_of_nonneg_right hIReal
          (show 0 ≤ (2 : ℝ) * k * Real.exp (-c * n) by positivity)
        nlinarith only [hm]
      _ < 2 * Real.exp (-c * n) * ((C : ℝ) * k * (n : ℝ) ^ d + 1) := by
        apply mul_lt_mul_of_pos_left (lt_add_one _)
        positivity
      _ ≤ 1 := hN₀ n ((le_max_left _ _).trans hn)
  obtain ⟨z, hz⟩ := exists_balanced_partition n hnpos S (eta * n) (by positivity) hprob
  exact ⟨z, by simpa only [Fintype.card_fin] using hz⟩
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V K : Type*}
def insideBlocks (G : _root_.SimpleGraph V) (z : V → K) : _root_.SimpleGraph V where
  Adj u v := G.Adj u v ∧ z u = z v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩
theorem insideBlocks_le (G : _root_.SimpleGraph V) (z : V → K) : insideBlocks G z ≤ G :=
  fun _ _ h ↦ h.1
noncomputable def blockVertices [Fintype V] (z : V → K) (a : K) : Finset V := by
  classical
  exact univ.filter fun v ↦ z v = a
theorem insideBlocks_neighbor_ncard [Fintype V] (G : _root_.SimpleGraph V)
    (z : V → K) (v : V) :
    ((insideBlocks G z).neighborSet v).ncard =
      ((G.neighborSet v).toFinset.filter fun w ↦ z w = z v).card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext w
  constructor
  · intro hw
    have hm : w ∈ (insideBlocks G z).neighborSet v := Set.mem_toFinset.mp hw
    have h : (insideBlocks G z).Adj v w := hm
    exact mem_filter.mpr ⟨Set.mem_toFinset.mpr h.1, h.2.symm⟩
  · intro hw
    obtain ⟨hG, hz⟩ := mem_filter.mp hw
    have hG' : w ∈ G.neighborSet v := Set.mem_toFinset.mp hG
    apply Set.mem_toFinset.mpr
    exact ⟨hG', hz.symm⟩
theorem insideBlocks_missing_on_block (G : _root_.SimpleGraph V) (z : V → K)
    (a : K) (X : Set V) (hX : ∀ v ∈ X, z v = a) (u : V) (hu : z u = a) :
    X \ (insideBlocks G z).neighborSet u = X \ G.neighborSet u := by
  ext v
  constructor
  · rintro ⟨hv, hnot⟩
    exact ⟨hv, fun h ↦ hnot ⟨h, hu.trans (hX v hv).symm⟩⟩
  · rintro ⟨hv, hnot⟩
    exact ⟨hv, fun h ↦ hnot h.1⟩
theorem eventually_exists_balanced_block_reservoir (k : ℕ) (hk : 0 < k)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : _root_.SimpleGraph (Fin n),
      ∀ Y : Finset (Fin n), ∃ z : Fin n → Fin k,
        (∀ a, |((blockVertices z a).card : ℝ) - (n : ℝ) / k| < eta * n) ∧
        (∀ v, |(((insideBlocks G z).neighborSet v).ncard : ℝ) -
          (G.neighborSet v).ncard / k| < eta * n) ∧
        (∀ a, |((Y.filter fun v ↦ z v = a).card : ℝ) - (Y.card : ℝ) / k| < eta * n) := by
  classical
  obtain ⟨N, hN⟩ := eventually_exists_balanced_partition k 3 1 hk eta heta
  refine ⟨max N 1, ?_⟩
  intro n hn G Y
  have hnpos : 1 ≤ n := (le_max_right _ _).trans hn
  let S : Fin n ⊕ Bool → Finset (Fin n) := fun i ↦
    match i with
    | Sum.inl v => (G.neighborSet v).toFinset
    | Sum.inr b => if b then Y else univ
  have hI : Fintype.card (Fin n ⊕ Bool) ≤ 3 * n ^ 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, pow_one]
    omega
  obtain ⟨z, hz⟩ := hN n ((le_max_left _ _).trans hn) (Fin n ⊕ Bool) hI S
  refine ⟨z, ?_, ?_, ?_⟩
  · intro a
    have hblock : (S (Sum.inr false)).filter (fun v ↦ z v = a) = blockVertices z a := by
      ext v
      simp [S, blockVertices]
    have hsize : (S (Sum.inr false)).card = n := by simp [S]
    have h := hz (Sum.inr false) a
    rw [hblock, hsize] at h
    exact h
  · intro v
    have hS : S (Sum.inl v) = (G.neighborSet v).toFinset := by
      dsimp only [S]
    have hsize : (S (Sum.inl v)).card = (G.neighborSet v).ncard :=
      (Set.ncard_eq_toFinset_card' _).symm
    have hcount : ((insideBlocks G z).neighborSet v).ncard =
        ((S (Sum.inl v)).filter fun w ↦ z w = z v).card := by
      rw [hS]
      convert! insideBlocks_neighbor_ncard G z v using 1
      congr 1
      ext w
      simp only [mem_filter, Set.mem_toFinset]
    have h := hz (Sum.inl v) (z v)
    rw [← hcount, hsize] at h
    exact h
  · intro a
    simpa only [S, ↓reduceIte] using hz (Sum.inr true) a
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V C : Type*} [Fintype V] [Fintype C]
omit [Fintype V] in
theorem covered_color_count [Finite V] (H : SetHypergraph V) (c : H.EdgeColoring C) (v : V) :
    (∑ a : C, if v ∈ H.coveredVertices {e | c e = a} then 1 else 0) =
      (H.incidentEdges v).ncard := by
  classical
  let := Fintype.ofFinite V
  simpa only [H.colorCovered_eq_coveredVertices c] using H.colorCovered_count c v
omit [Fintype V] in
theorem all_color_absences [Finite V] (H : SetHypergraph V) (c : H.EdgeColoring C) (v : V) :
    (∑ a : C, if v ∈ H.coveredVertices {e | c e = a} then 0 else 1) =
      Fintype.card C - (H.incidentEdges v).ncard := by
  classical
  let := Fintype.ofFinite V
  have hsum : (∑ a : C, if v ∈ H.coveredVertices {e | c e = a} then 1 else 0) +
      (∑ a : C, if v ∈ H.coveredVertices {e | c e = a} then 0 else 1) = Fintype.card C := by
    rw [← sum_add_distrib]
    have hpoint (a : C) : (if v ∈ H.coveredVertices {e | c e = a} then 1 else 0) +
        (if v ∈ H.coveredVertices {e | c e = a} then 0 else 1 : ℕ) = 1 := by
      split_ifs <;> rfl
    simp only [hpoint, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [H.covered_color_count c v] at hsum
  omega
omit [Fintype C] [Fintype V] in
theorem special_palette_incident_lower [Finite C] [Finite V] (H : SetHypergraph V) (c :
  H.EdgeColoring C)
    (S : Finset C) (bad : C) (v : V)
    (hcover : ∀ a ∈ S, a ≠ bad → v ∈ H.coveredVertices {e | c e = a}) :
    S.card ≤ (H.incidentEdges v).ncard + 1 := by
  classical
  let := Fintype.ofFinite C
  let := Fintype.ofFinite V
  have hpoint (a : C) (ha : a ∈ S) : 1 ≤
      (if v ∈ H.coveredVertices {e | c e = a} then 1 else 0) + (if a = bad then 1 else 0 : ℕ) := by
    by_cases hab : a = bad
    · simp only [hab, ↓reduceIte]; omega
    · simp only [hcover a ha hab, hab, ↓reduceIte, Nat.add_zero, le_refl]
  have hsum := sum_le_sum hpoint
  have hpart : (∑ a ∈ S, if v ∈ H.coveredVertices {e | c e = a} then 1 else 0) ≤
      (H.incidentEdges v).ncard := by
    rw [← H.covered_color_count c v]
    exact sum_le_sum_of_subset (subset_univ _)
  have hbad : (∑ a ∈ S, if a = bad then 1 else 0 : ℕ) ≤ 1 := by
    rw [sum_ite_eq']
    split_ifs <;> omega
  simp only [sum_const, smul_eq_mul, mul_one, sum_add_distrib] at hsum
  omega
omit [Fintype V] in
theorem active_absences_le_all [Finite V] (H : SetHypergraph V) (c : H.EdgeColoring C)
    (p : ℕ) (index : Fin p ↪ C) (v : V) :
    (∑ i : Fin p, if v ∈ H.coveredVertices {e | c e = index i} then 0 else 1) ≤
      Fintype.card C - (H.incidentEdges v).ncard := by
  classical
  let := Fintype.ofFinite V
  rw [← H.all_color_absences c v]
  calc
    _ = ∑ a ∈ univ.map index, if v ∈ H.coveredVertices {e | c e = a} then 0 else 1 := by
      rw [sum_map]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
omit [Fintype V] in
theorem active_requests_le_of_incident_lower [Finite V] (H : SetHypergraph V)
    (m p : ℕ) (c : H.EdgeColoring (Fin m)) (index : Fin p ↪ Fin m) (U : Set V) (q : ℕ)
    (hdegree : ∀ v ∈ U, m ≤ (H.incidentEdges v).ncard + q) :
    ∀ v, (∑ i : Fin p, if v ∈ U \ H.coveredVertices {e | c e = index i} then 1 else 0) ≤ q := by
  classical
  let := Fintype.ofFinite V
  intro v
  by_cases hvU : v ∈ U
  · have hsum := H.active_absences_le_all c p index v
    have hd := hdegree v hvU
    simp only [Fintype.card_fin] at hsum
    have hpoint (i : Fin p) :
        (if v ∈ U \ H.coveredVertices {e | c e = index i} then 1 else 0 : ℕ) =
        (if v ∈ H.coveredVertices {e | c e = index i} then 0 else 1) := by
      by_cases hv : v ∈ H.coveredVertices {e | c e = index i} <;> simp [hvU, hv]
    simp_rw [hpoint]
    omega
  · have hpoint (i : Fin p) : v ∉ U \ H.coveredVertices {e | c e = index i} :=
      fun h ↦ hvU h.1
    simp only [hpoint, ↓reduceIte, sum_const_zero, Nat.zero_le]
omit [Fintype V] in
theorem graph_degree_le_colored_incidence_add_residual [Finite V] (H J : SetHypergraph V)
    (hJH : J ⊆ H) (R : _root_.SimpleGraph V) (hrest : (H \ J).twoGraph ≤ R) (v : V) :
    (H.twoGraph.neighborSet v).ncard ≤ (J.incidentEdges v).ncard + (R.neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  have hsub : J.twoGraph.neighborSet v ⊆ H.twoGraph.neighborSet v :=
    fun _ h ↦ ⟨h.1, hJH h.2⟩
  have hsplit := Set.ncard_sdiff_add_ncard_of_subset hsub
  have hrestCount : (H.twoGraph.neighborSet v \ J.twoGraph.neighborSet v).ncard ≤
      (R.neighborSet v).ncard := by
    apply Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro w hw
    apply hrest
    rw [H.twoGraph_sdiff J]
    exact hw
  have hJcount := J.pair_degree_le_incident_degree J (fun _ he _ ↦ he) v
  omega
end Erdos19.SetHypergraph
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V I : Type*} [Fintype V]
omit [Fintype V] in
theorem missing_neighbors_after_reservoir_use [Finite V] (G used : _root_.SimpleGraph V)
    (X : Set V) (v : V) :
    (X \ (G \ used).neighborSet v).ncard ≤
      (X \ G.neighborSet v).ncard + ((G ⊓ used).neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  have hsub : X \ (G \ used).neighborSet v ⊆
      (X \ G.neighborSet v) ∪ (G ⊓ used).neighborSet v := by
    intro w hw
    by_cases hG : G.Adj v w
    · right
      refine ⟨hG, ?_⟩
      by_contra hused
      exact hw.2 ⟨hG, hused⟩
    · exact Or.inl ⟨hw.1, hG⟩
  exact (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
namespace SetHypergraph
open scoped Classical
theorem edgeColorable_of_block_reservoir_coloring (H J : SetHypergraph V)
    (hJH : J ⊆ H) (hlinear : H.IsLinear) (hmin : ∀ e : H, 2 ≤ e.1.ncard)
    (hpair : ∀ e ∈ H, e ∉ J → e.ncard = 2)
    (m D : ℕ) (hD : 0 < D) (hvertices : Fintype.card V = m + D)
    (color : J.EdgeColoring (Fin m)) (p : ℕ) (index : Fin p ↪ Fin m) (bad : Fin m)
    (U Y Z : Set V) (hUY : Disjoint U Y) (z : V → I)
    (used : _root_.SimpleGraph V)
    (hrest : (H \ J).twoGraph = insideBlocks H.twoGraph z \ used)
    (missing load requests : ℕ)
    (hmissing : ∀ v ∈ U, (H.twoGraph.neighborSet v)ᶜ.ncard ≤ missing)
    (hload : ∀ v ∈ U,
      ((insideBlocks H.twoGraph z ⊓ used).neighborSet v).ncard ≤ load)
    (hrequestDegree : ∀ v ∈ U,
      m + ((insideBlocks H.twoGraph z).neighborSet v).ncard ≤
        (H.twoGraph.neighborSet v).ncard + requests)
    (B : Fin p → I → Set V)
    (hBY : ∀ i j, B i j ⊆ Y) (hBX : ∀ i j v, v ∈ B i j → z v = j)
    (hBavoid : ∀ i j, Disjoint (B i j) (J.coveredVertices {e | color e = index i}))
    (hBsize : ∀ i j, missing + load + requests ≤ (B i j).ncard)
    (hinactive : ∀ a, a ∉ Set.range index → ∀ v ∈ U,
      v ∉ Z ∨ a ≠ bad → v ∈ J.coveredVertices {e | color e = a})
    (houtside : ∀ v, v ∉ U → ((insideBlocks H.twoGraph z).neighborSet v).ncard < D)
    (hindependent : ∀ x ∈ Z, ∀ y ∈ Z, ¬H.twoGraph.Adj x y) :
    H.EdgeColorable (m + D) := by
  classical
  let R := insideBlocks H.twoGraph z
  let X : I → Set V := fun j ↦ {v | z v = j}
  have hresLe : (H \ J).twoGraph ≤ R := by rw [hrest]; exact sdiff_le
  have hinc : ∀ v ∈ U, m ≤ (J.incidentEdges v).ncard + requests := by
    intro v hv
    have h := H.graph_degree_le_colored_incidence_add_residual J hJH R hresLe v
    have h' := hrequestDegree v hv
    change m + (R.neighborSet v).ncard ≤ _ at h'
    omega
  have hrequests := J.active_requests_le_of_incident_lower m p color index U requests hinc
  apply H.edgeColorable_of_buffered_partial_coloring J hJH hlinear hmin hpair
    m D hD hvertices color p index bad U Y Z hUY X
    (fun i j hij ↦ Set.disjoint_left.mpr (fun _ hi hj ↦ hij (hi.symm.trans hj)))
    (fun v ↦ ⟨z v, rfl⟩) (missing + load) requests B hBY hBX hBavoid hBsize
    ?_ hrequests hinactive ?_ hindependent
  · intro i j u hu
    let T := ((U \ J.coveredVertices {e | color e = index i}) ∩ X j) ∪ B i j
    have hT : ∀ v ∈ T, z v = j := by
      intro v hv
      exact hv.elim (fun h ↦ h.2) (hBX i j v)
    have hlocal : (T \ R.neighborSet u).ncard ≤ missing := by
      rw [insideBlocks_missing_on_block H.twoGraph z j T hT u hu.2]
      exact (Set.ncard_le_ncard (show T \ H.twoGraph.neighborSet u ⊆
        (H.twoGraph.neighborSet u)ᶜ from fun _ h ↦ h.2)).trans (hmissing u hu.1.1)
    rw [hrest]
    exact (missing_neighbors_after_reservoir_use R used T u).trans
      (Nat.add_le_add hlocal (hload u hu.1.1))
  · intro v hv
    exact (_root_.SimpleGraph.degree_le_of_le hresLe).trans_lt (by
      rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
      exact houtside v hv)
end SetHypergraph
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V : Type*}
def graphPairs (G : _root_.SimpleGraph V) : SetHypergraph V :=
  matchingEdges (⊤ : G.Subgraph)
theorem graphPairs_pair_iff (G : _root_.SimpleGraph V) (x y : V) :
    ({x, y} : Set V) ∈ graphPairs G ↔ G.Adj x y :=
  matchingEdges_pair_iff _ x y
theorem graphPairs_size (G : _root_.SimpleGraph V) (e : graphPairs G) : e.1.ncard = 2 :=
  matchingEdges_size _ e.2
theorem graphPairs_twoGraph (G : _root_.SimpleGraph V) : (graphPairs G).twoGraph = G := by
  ext x y
  rw [SetHypergraph.twoGraph_adj, graphPairs_pair_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
namespace SetHypergraph
theorem pair_neighbor_ncard_eq_incident [Finite V] (H : SetHypergraph V)
    (hpair : ∀ e : H, e.1.ncard = 2) (v : V) :
    (H.twoGraph.neighborSet v).ncard = (H.incidentEdges v).ncard := by
  classical
  let := Fintype.ofFinite V
  rw [H.twoGraph_neighbor_ncard]
  let equiv : {e : H.incidentEdges v // e.1.1.ncard = 2} ≃ H.incidentEdges v :=
    { toFun := Subtype.val
      invFun := fun e ↦ ⟨e, hpair e.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa only [Set.fintypeCard_eq_ncard] using Fintype.card_congr equiv
theorem twoGraph_inter (H J : SetHypergraph V) : (H ∩ J).twoGraph = H.twoGraph ⊓ J.twoGraph := by
  ext x y
  change (x ≠ y ∧ (({x, y} : Set V) ∈ H ∧ {x, y} ∈ J)) ↔
    ((x ≠ y ∧ ({x, y} : Set V) ∈ H) ∧ (x ≠ y ∧ ({x, y} : Set V) ∈ J))
  tauto
theorem graph_pair_inter_incident_degree [Finite V] (H : SetHypergraph V)
    (G : _root_.SimpleGraph V) (v : V) :
    ((H ∩ graphPairs G).incidentEdges v).ncard =
      ((H.twoGraph ⊓ G).neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  rw [← (H ∩ graphPairs G).pair_neighbor_ncard_eq_incident
    (fun e ↦ graphPairs_size G ⟨e.1, e.2.2⟩), twoGraph_inter, graphPairs_twoGraph]
end SetHypergraph
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
def outsideReservoir (H J : SetHypergraph V) (R : _root_.SimpleGraph V) : SetHypergraph V :=
  H \ (J ∪ graphPairs R)
omit [Fintype V] in
theorem incident_degree_reservoir_partition [Finite V] (H J : SetHypergraph V) (hJH : J ⊆ H)
    (R : _root_.SimpleGraph V) (v : V) :
    (J.incidentEdges v).ncard + ((H.outsideReservoir J R).incidentEdges v).ncard +
      (((H \ J).twoGraph ⊓ R).neighborSet v).ncard = (H.incidentEdges v).ncard := by
  classical
  let := Fintype.ofFinite V
  let K := H \ J
  let P := K ∩ graphPairs R
  have hsplit := H.incident_degree_add_sdiff J hJH v
  have hsplit' := K.incident_degree_add_sdiff P Set.inter_subset_left v
  have hrest : K \ P = H.outsideReservoir J R := by
    ext e
    change ((e ∈ H ∧ e ∉ J) ∧ ¬((e ∈ H ∧ e ∉ J) ∧ e ∈ graphPairs R)) ↔
      (e ∈ H ∧ ¬(e ∈ J ∨ e ∈ graphPairs R))
    tauto
  rw [hrest] at hsplit'
  have hpair := K.graph_pair_inter_incident_degree R v
  change (P.incidentEdges v).ncard = _ at hpair
  rw [hpair] at hsplit'
  dsimp only [K, P] at hsplit'
  omega
omit [Fintype V] in
theorem reservoir_degree_split [Finite V] (H J : SetHypergraph V) (R : _root_.SimpleGraph V)
    (hR : R ≤ H.twoGraph) (v : V) :
    (((H \ J).twoGraph ⊓ R).neighborSet v).ncard +
      ((J.twoGraph ⊓ R).neighborSet v).ncard = (R.neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  have hrest : ((H \ J).twoGraph ⊓ R).neighborSet v = R.neighborSet v \ J.twoGraph.neighborSet
    v := by
    ext w
    constructor
    · rintro ⟨hH, hR⟩
      exact ⟨hR, fun hJ ↦ hH.2.2 hJ.2⟩
    · rintro ⟨hRv, hJ⟩
      have hH := hR hRv
      exact ⟨⟨hH.1, hH.2, fun heJ ↦ hJ ⟨hH.1, heJ⟩⟩, hRv⟩
  rw [hrest, neighborSet_inf]
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (R.neighborSet v) (J.twoGraph.neighborSet v)
  rw [Set.inter_comm] at h
  omega
theorem outsideReservoir_degree_budget (H J : SetHypergraph V) (hJH : J ⊆ H)
    (hlinear : H.IsLinear) (hmin : ∀ e : H, 2 ≤ e.1.ncard)
    (R : _root_.SimpleGraph V) (hR : R ≤ H.twoGraph) (v : V) (load : ℕ)
    (hload : ((J.twoGraph ⊓ R).neighborSet v).ncard ≤ load) :
    2 * (((H.outsideReservoir J R).incidentEdges v).ncard + (J.incidentEdges v).ncard +
      (R.neighborSet v).ncard) ≤ Fintype.card V - 1 + (H.twoGraph.neighborSet v).ncard + 2 *
        load := by
  have hsplit := H.incident_degree_reservoir_partition J hJH R v
  have hres := H.reservoir_degree_split J R hR v
  have hbudget := H.twice_incident_degree_le_card_add_pair_degree hlinear hmin v
  omega
omit [Fintype V] in
theorem remaining_after_outsideReservoir_subset_pairs (H J : SetHypergraph V)
    (R : _root_.SimpleGraph V) : H \ (J ∪ H.outsideReservoir J R) ⊆ graphPairs R := by
  intro e he
  by_contra heR
  have heJ : e ∉ J := fun h ↦ he.2 (Or.inl h)
  exact he.2 (Or.inr ⟨he.1, fun h ↦ h.elim heJ heR⟩)
omit [Fintype V] in
theorem remaining_after_outsideReservoir_graph [Finite V] (H J : SetHypergraph V)
    (R : _root_.SimpleGraph V) (hR : R ≤ H.twoGraph) :
    (H \ (J ∪ H.outsideReservoir J R)).twoGraph = R \ J.twoGraph := by
  classical
  let := Fintype.ofFinite V
  ext x y
  constructor
  · intro h
    have hpair := H.remaining_after_outsideReservoir_subset_pairs J R h.2
    exact ⟨(graphPairs_pair_iff R x y).mp hpair,
      fun hJ ↦ h.2.2 (Or.inl hJ.2)⟩
  · rintro ⟨hRv, hJ⟩
    have hH := hR hRv
    refine ⟨hH.1, hH.2, ?_⟩
    rintro (heJ | heK)
    · exact hJ ⟨hH.1, heJ⟩
    · exact heK.2 (Or.inr ((graphPairs_pair_iff R x y).mpr hRv))
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V I : Type*} [Fintype V]
theorem edgeColorable_of_buffered_outside_reservoir (H J : SetHypergraph V)
    (hJH : J ⊆ H) (hlinear : H.IsLinear) (hmin : ∀ e : H, 2 ≤ e.1.ncard)
    (m D : ℕ) (hD : 0 < D) (hvertices : Fintype.card V = m + D)
    (color : J.EdgeColoring (Fin m)) (palette : Finset (Fin m)) (bad : Fin m)
    (U Y Z : Set V) (hUY : Disjoint U Y) (z : V → I)
    (cK : (H.outsideReservoir J (insideBlocks H.twoGraph z)).EdgeColoring palette)
    (hcross : ∀ e : H.outsideReservoir J (insideBlocks H.twoGraph z), ∀ f : J,
      (e.1 ∩ f.1).Nonempty → (cK e).1 ≠ color f)
    (A missing load requests : ℕ)
    (hold : ∀ a ∈ palette, (J.coveredVertices {e | color e = a}).ncard ≤ A)
    (hmissing : ∀ v ∈ U, (H.twoGraph.neighborSet v)ᶜ.ncard ≤ missing)
    (hload : ∀ v ∈ U,
      ((J.twoGraph ⊓ insideBlocks H.twoGraph z).neighborSet v).ncard ≤ load)
    (hrequestDegree : ∀ v ∈ U,
      m + ((insideBlocks H.twoGraph z).neighborSet v).ncard ≤
        (H.twoGraph.neighborSet v).ncard + requests)
    (hbuffer : ∀ j a, A + missing + load + requests ≤
      ((Y ∩ {v | z v = j}) \
        (H.outsideReservoir J (insideBlocks H.twoGraph z)).coveredVertices {e | cK e = a}).ncard)
    (hinactive : ∀ a, a ∉ palette → ∀ v ∈ U,
      v ∉ Z ∨ a ≠ bad → v ∈ J.coveredVertices {e | color e = a})
    (houtside : ∀ v, v ∉ U → ((insideBlocks H.twoGraph z).neighborSet v).ncard < D)
    (hindependent : ∀ x ∈ Z, ∀ y ∈ Z, ¬H.twoGraph.Adj x y) :
    H.EdgeColorable (m + D) := by
  classical
  let R := insideBlocks H.twoGraph z
  let K := H.outsideReservoir J R
  let cK' : K.EdgeColoring (Fin m) := cK.mapEmbedding ⟨Subtype.val, Subtype.val_injective⟩
  have hcross' : ∀ e : J, ∀ f : K, (e.1 ∩ f.1).Nonempty → color e ≠ cK' f := by
    intro e f hinter heq
    exact hcross f e (by simpa only [Set.inter_comm] using hinter) heq.symm
  let J₁ := J ∪ K
  let c₁ := J.unionColoring K color cK' hcross'
  have hJK : Disjoint J K := Set.disjoint_left.mpr
    (fun _ heJ heK ↦ heK.2 (Or.inl heJ))
  have hJ₁H : J₁ ⊆ H := Set.union_subset hJH (fun _ h ↦ h.1)
  have hcover (a : Fin m) : J₁.coveredVertices {e | c₁ e = a} =
      J.coveredVertices {e | color e = a} ∪ K.coveredVertices {e | cK' e = a} :=
    J.unionColoring_covered_eq_of_disjoint K color cK' hJK hcross' a
  let equiv : palette ≃ Fin palette.card := Fintype.equivFinOfCardEq (by simp)
  let index : Fin palette.card ↪ Fin m :=
    ⟨fun i ↦ (equiv.symm i).1, fun _ _ h ↦ equiv.symm.injective (Subtype.ext h)⟩
  have hrange (a : Fin m) : a ∈ Set.range index ↔ a ∈ palette := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (equiv.symm i).2
    · intro ha
      refine ⟨equiv ⟨a, ha⟩, ?_⟩
      change (equiv.symm (equiv ⟨a, ha⟩)).1 = a
      rw [equiv.symm_apply_apply]
  have hKcover (i : Fin palette.card) :
      K.coveredVertices {e | cK' e = index i} = K.coveredVertices {e | cK e = equiv.symm i} := by
    congr 1
    ext e
    exact Subtype.val_injective.eq_iff
  let B : Fin palette.card → I → Set V := fun i j ↦
    (Y ∩ {v | z v = j}) \ J₁.coveredVertices {e | c₁ e = index i}
  have hBsize (i : Fin palette.card) (j : I) :
      missing + load + requests ≤ (B i j).ncard := by
    have hnew := hbuffer j (equiv.symm i)
    have hold' := hold (index i) ((hrange _).mp ⟨i, rfl⟩)
    let T := (Y ∩ {v | z v = j}) \ K.coveredVertices {e | cK e = equiv.symm i}
    have hcount := Set.ncard_le_ncard_sdiff_add_ncard T
      (J.coveredVertices {e | color e = index i})
    have hB : T \ J.coveredVertices {e | color e = index i} = B i j := by
      dsimp only [B, T]
      rw [hcover, hKcover]
      ext v
      simp only [Set.mem_sdiff, Set.mem_union]
      tauto
    rw [hB] at hcount
    change A + missing + load + requests ≤ T.ncard at hnew
    omega
  apply H.edgeColorable_of_block_reservoir_coloring J₁ hJ₁H hlinear hmin
    (fun e he hnot ↦ graphPairs_size R
      ⟨e, H.remaining_after_outsideReservoir_subset_pairs J R ⟨he, hnot⟩⟩)
    m D hD hvertices c₁ palette.card index bad U Y Z hUY z J.twoGraph
    (H.remaining_after_outsideReservoir_graph J R (insideBlocks_le _ _))
    missing load requests hmissing ?_ hrequestDegree B
    (fun _ _ _ h ↦ h.1.1) (fun _ _ _ h ↦ h.1.2)
    (fun _ _ ↦ Set.disjoint_left.mpr (fun _ h h' ↦ h.2 h')) hBsize ?_ houtside hindependent
  · intro v hv
    simpa only [inf_comm] using hload v hv
  · intro a ha v hv hbad
    rw [hcover]
    exact Or.inl (hinactive a (fun h ↦ ha ((hrange a).mpr h)) v hv hbad)
end Erdos19.SetHypergraph
end

section
namespace Erdos19
theorem reservoir_high_degree_bound (n k f e q r x j h : ℕ)
    (hk : 2 ≤ k) (hf : k * f ≤ n) (hq : q ≤ n)
    (hres : q ≤ k * (r + e)) (hbudget : 2 * (x + j + r) ≤ n + q + 1)
    (hj : h ≤ j + 1) : x + h + f ≤ n + e + 2 := by
  have hbudget' := Nat.mul_le_mul_left k hbudget
  have hj' := Nat.mul_le_mul_left (2 * k) hj
  have hq' := Nat.mul_le_mul_left (k - 2) hq
  have hdiff : k - 2 + 2 = k := Nat.sub_add_cancel hk
  have hf' := Nat.mul_le_mul_left 2 hf
  apply Nat.le_of_mul_le_mul_left (c := 2 * k) _ (by omega)
  nlinarith only [hbudget', hj', hq', hdiff, hf', hres]
theorem reservoir_low_degree_bound (n k f e q r x j h slack deficit : ℕ)
    (hk : 4 ≤ k) (hf : k * f ≤ n) (hq : q + deficit ≤ n)
    (hres : q ≤ k * (r + e)) (hbudget : 2 * (x + j + r) ≤ n + q + 1)
    (hdeficit : 4 * (h + slack) ≤ deficit) :
    x + h + f + slack ≤ n + e + 1 := by
  have hbudget' := Nat.mul_le_mul_left k hbudget
  have hq' := Nat.mul_le_mul_left (k - 2) hq
  have hd' := Nat.mul_le_mul_left (k - 2) hdeficit
  have hdiff : k - 2 + 2 = k := Nat.sub_add_cancel (by omega : 2 ≤ k)
  have hroom := Nat.mul_le_mul_right (h + slack) (show 2 * k ≤ 4 * (k - 2) by omega)
  have hf' := Nat.mul_le_mul_left 2 hf
  have hj : 0 ≤ 2 * k * j := Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left (c := 2 * k) _ (by omega)
  nlinarith only [hbudget', hq', hd', hdiff, hroom, hf', hres, hj]
theorem saving_palette_arithmetic (n h f e : ℕ)
    (hroom : 2 * (h + f) ≤ n) (hslack : 8 * e ≤ f) :
    let fresh := f - 8 * e
    let m := n - fresh
    let D := n - h - f + 2 * e
    fresh ≤ n ∧ h ≤ m ∧ m + fresh = n ∧ n ≤ 2 * D ∧ D ≤ n ∧
      m - h = D + 6 * e := by
  dsimp only
  omega
theorem saving_approximate_palette_slack (n L D e : ℕ) (hL : 0 < L)
    (hD : D ≤ n) (he : e = n / L) (hn : L ≤ n) :
    (1 + 1 / (2 * (L : ℝ))) * D ≤ (D + 6 * e : ℕ) := by
  have hepos : 1 ≤ e := by rw [he]; exact (Nat.le_div_iff_mul_le hL).mpr (by simpa using hn)
  have hfloor := Nat.lt_mul_div_succ n hL
  rw [← he] at hfloor
  have hdouble := Nat.mul_le_mul_left L (show e + 1 ≤ 2 * e by omega)
  have hbound : D ≤ 2 * L * e := by nlinarith only [hD, hfloor, hdouble]
  have hboundR : (D : ℝ) ≤ 2 * L * e := by exact_mod_cast hbound
  have hden : (0 : ℝ) < 2 * L := by positivity
  have hdiv : (D : ℝ) / (2 * L) ≤ e := (div_le_iff₀ hden).mpr (by
    simpa only [mul_comm (e : ℝ)] using hboundR)
  push_cast
  rw [add_mul, one_mul, one_div_mul_eq_div]
  have heR : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  linarith only [hdiv, heR]
theorem reservoir_degree_upper (n k e q r : ℕ) (hk : 0 < k)
    (hq : q ≤ n) (hupper : k * r ≤ q + k * e) : r ≤ n / k + e := by
  have hfloor := Nat.lt_mul_div_succ n hk
  by_contra hnot
  have hr : n / k + e + 1 ≤ r := by omega
  have hr' := Nat.mul_le_mul_left k hr
  nlinarith only [hfloor, hupper, hq, hr']
theorem reservoir_request_bound (n k e delta q r m : ℕ) (hk : 0 < k)
    (hq : q ≤ n) (hupper : k * r ≤ q + k * e)
    (hnear : n ≤ q + delta) (hslack : 8 * e ≤ n / k)
    (hm : m + (n / k - 8 * e) = n) : m + r ≤ q + (delta + 9 * e) := by
  have hbound := reservoir_degree_upper n k e q r hk hq hupper
  omega
theorem reservoir_outside_degree_bound (n k e delta q r : ℕ) (hk : 0 < k)
    (hupper : k * r ≤ q + k * e) (hfar : q + delta + 1 ≤ n)
    (hdelta : 9 * k * e + k ≤ delta) (hslack : 8 * e ≤ n / k) :
    r < n / k - 8 * e := by
  have hfloor := Nat.lt_mul_div_succ n hk
  have hsub := Nat.sub_add_cancel hslack
  have hsub' := congrArg (fun a ↦ k * a) hsub
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  nlinarith only [hfloor, hupper, hfar, hdelta, hsub']
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open _root_.SimpleGraph
open scoped Classical
theorem outsideReservoir_degree_bounds (n k e d₀ dY slack : ℕ)
    (hk : 4 ≤ k) (he : 2 ≤ e)
    (H J : SetHypergraph (Fin n)) (hJH : J ⊆ H)
    (hlinear : H.IsLinear) (hmin : ∀ e : H, 2 ≤ e.1.ncard)
    (R : _root_.SimpleGraph (Fin n)) (hR : R ≤ H.twoGraph)
    (hres : ∀ v, (H.twoGraph.neighborSet v).ncard ≤ k * ((R.neighborSet v).ncard + e))
    (hload : ∀ v, ((J.twoGraph ⊓ R).neighborSet v).ncard ≤ 1)
    (m : ℕ) (color : J.EdgeColoring (Fin m)) (S : Finset (Fin m)) (bad : Fin m)
    (hcover : ∀ v, (H.twoGraph.neighborSet v)ᶜ.ncard ≤ d₀ →
      ∀ a ∈ S, a ≠ bad → v ∈ J.coveredVertices {e | color e = a})
    (hroom : S.card + n / k ≤ n) (hsmall : 4 * S.card ≤ d₀)
    (hYroom : 4 * (S.card + slack) ≤ dY) :
    (∀ v, ((H.outsideReservoir J R).incidentEdges v).ncard ≤ n - S.card - n / k + 2 * e) ∧
    ∀ v, dY ≤ (H.twoGraph.neighborSet v)ᶜ.ncard →
      ((H.outsideReservoir J R).incidentEdges v).ncard ≤
        (n - S.card - n / k + 2 * e) - slack := by
  have hn (v : Fin n) : 0 < n := Nat.zero_lt_of_lt v.isLt
  have hsum (v : Fin n) : (H.twoGraph.neighborSet v).ncard +
      (H.twoGraph.neighborSet v)ᶜ.ncard = n := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Set.ncard_add_ncard_compl (H.twoGraph.neighborSet v)
  have hbudget (v : Fin n) :
      2 * (((H.outsideReservoir J R).incidentEdges v).ncard +
        (J.incidentEdges v).ncard + (R.neighborSet v).ncard) ≤
        n + (H.twoGraph.neighborSet v).ncard + 1 := by
    have h := H.outsideReservoir_degree_budget J hJH hlinear hmin R hR v 1 (hload v)
    simp only [Fintype.card_fin] at h
    have := hn v
    omega
  constructor
  · intro v
    by_cases hv : (H.twoGraph.neighborSet v)ᶜ.ncard ≤ d₀
    · have hspecial := J.special_palette_incident_lower color S bad v (hcover v hv)
      have h := reservoir_high_degree_bound n k (n / k) e _ _ _ _ S.card
        (by omega) (Nat.mul_div_le n k) (by have := hsum v; omega)
        (hres v) (hbudget v) hspecial
      omega
    · have h := reservoir_low_degree_bound n k (n / k) e _ _ _ _ S.card 0 d₀
        hk (Nat.mul_div_le n k) (by have := hsum v; omega) (hres v) (hbudget v)
        (by simpa only [Nat.add_zero] using hsmall)
      omega
  · intro v hv
    have h := reservoir_low_degree_bound n k (n / k) e _ _ _ _ S.card slack dY
      hk (Nat.mul_div_le n k) (by have := hsum v; omega) (hres v) (hbudget v) hYroom
    omega
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
open scoped Classical
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
noncomputable def forbiddenByColoring (H : SetHypergraph V) (color : H.EdgeColoring C)
    (U : Set V) (palette : Finset C) : Finset C :=
  palette.filter fun a ↦ ∃ e : H, color.color e = a ∧ (U ∩ e.1).Nonempty
theorem card_meeting_family_le (H : SetHypergraph V) (hlinear : H.IsLinear)
    (U : Set V) (S : Finset H) (r : ℕ) (hr : 2 ≤ r)
    (hmin : ∀ e ∈ S, r ≤ e.1.ncard)
    (hmeet : ∀ e ∈ S, (U ∩ e.1).Nonempty) :
    S.card ≤ U.ncard * ((Fintype.card V - 1) / (r - 1)) := by
  classical
  have hcount := H.edge_vertex_incidence_bound S U.toFinset 1
    ((Fintype.card V - 1) / (r - 1))
  have he : ∀ e ∈ S, 1 ≤ (U.toFinset.filter fun v ↦ v ∈ e.1).card := by
    intro e he
    obtain ⟨v, hvU, hve⟩ := hmeet e he
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨Set.mem_toFinset.mpr hvU, hve⟩⟩
  have hv : ∀ v ∈ U.toFinset,
      (S.filter fun e ↦ v ∈ e.1).card ≤ (Fintype.card V - 1) / (r - 1) := by
    intro v _
    apply (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).mpr
    have h := H.incidentSubfamily_ncard_mul_sub_one_le hlinear
      ((S.filter fun e ↦ v ∈ e.1) : Set H) v r
      (fun e he ↦ (mem_filter.mp he).2)
      (fun e he ↦ hmin e (mem_filter.mp he).1)
    simpa only [Set.ncard_coe_finset] using h
  have h := hcount he hv
  simpa only [Nat.mul_one, Set.ncard_eq_toFinset_card'] using h
omit [Fintype C] in
theorem forbiddenByColoring_card_le (H : SetHypergraph V) (hlinear : H.IsLinear)
    (color : H.EdgeColoring C) (U : Set V) (palette : Finset C)
    (r : ℕ) (hr : 2 ≤ r)
    (hmin : ∀ e : H, color.color e ∈ palette → r ≤ e.1.ncard) :
    (H.forbiddenByColoring color U palette).card ≤
      U.ncard * ((Fintype.card V - 1) / (r - 1)) := by
  classical
  let S := (univ : Finset H).filter fun e ↦
    color.color e ∈ palette ∧ (U ∩ e.1).Nonempty
  have hsub : H.forbiddenByColoring color U palette ⊆ S.image color.color := by
    intro a ha
    obtain ⟨hap, e, he, hmeet⟩ := mem_filter.mp ha
    refine mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ?_, hmeet⟩, he⟩
    simpa only [he] using hap
  have hcount := H.card_meeting_family_le hlinear U S r hr
    (fun e he ↦ hmin e (mem_filter.mp he).2.1)
    (fun e he ↦ (mem_filter.mp he).2.2)
  exact (card_le_card hsub).trans (card_image_le.trans hcount)
noncomputable def forbiddenReservedColors (H : SetHypergraph V) (color : H.EdgeColoring C)
    (U : Set V) (palette : Finset C) : Finset palette :=
  univ.filter fun a ↦ ∃ e : H, color.color e = a.1 ∧ (U ∩ e.1).Nonempty
omit [Fintype C] in
theorem forbiddenReservedColors_card_le [Finite C] (H : SetHypergraph V) (hlinear : H.IsLinear)
    (color : H.EdgeColoring C) (U : Set V) (palette : Finset C)
    (r : ℕ) (hr : 2 ≤ r)
    (hmin : ∀ e : H, color.color e ∈ palette → r ≤ e.1.ncard) :
    (H.forbiddenReservedColors color U palette).card ≤
      U.ncard * ((Fintype.card V - 1) / (r - 1)) := by
  classical
  let := Fintype.ofFinite C
  have himage : (H.forbiddenReservedColors color U palette).image Subtype.val =
      H.forbiddenByColoring color U palette := by
    ext a
    constructor
    · intro ha
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨a'.2, (mem_filter.mp ha').2⟩
    · intro ha
      obtain ⟨hap, hmeet⟩ := mem_filter.mp ha
      exact mem_image.mpr ⟨⟨a, hap⟩, mem_filter.mpr ⟨mem_univ _, hmeet⟩, rfl⟩
  have hcard := card_image_of_injective (H.forbiddenReservedColors color U palette)
    Subtype.val_injective
  rw [himage] at hcard
  rw [← hcard]
  exact H.forbiddenByColoring_card_le hlinear color U palette r hr hmin
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
theorem exists_rank_separation_for_forbidden_colors (R : ℕ) (hR : 0 < R)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ ell : ℕ, 2 ≤ ell ∧ ∀ n : ℕ, ∀ L : SetHypergraph (Fin n), L.IsLinear →
      ∀ m : ℕ, ∀ color : L.EdgeColoring (Fin m), ∀ palette : Finset (Fin m),
        (∀ e : L, color e ∈ palette → ell * R ≤ e.1.ncard) →
        ∀ S : Set (Fin n), S.ncard ≤ R →
          ((L.forbiddenReservedColors color S palette).card : ℝ) ≤ delta * n := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1 (1 / delta))
  have hkpos : 1 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk)
  have hdk : 1 ≤ delta * (k : ℝ) := by
    have h := (div_le_iff₀ hdelta).mp ((le_max_right _ _).trans hk)
    nlinarith only [h]
  let ell := k + 2
  have hlarge : 2 ≤ ell * R := by dsimp only [ell]; nlinarith only [hR]
  have hden : k * R ≤ ell * R - 1 := by
    have h : k * R + 1 ≤ ell * R := by dsimp only [ell]; nlinarith only [hR]
    omega
  refine ⟨ell, by dsimp only [ell]; omega, ?_⟩
  intro n L hL m color palette hmin S hS
  let F := L.forbiddenReservedColors color S palette
  have hcount := L.forbiddenReservedColors_card_le hL color S palette (ell * R) hlarge hmin
  simp only [Fintype.card_fin] at hcount
  have hsize := Nat.mul_le_mul_right ((n - 1) / (ell * R - 1)) hS
  have hcard : F.card ≤ R * ((n - 1) / (ell * R - 1)) := hcount.trans hsize
  have hq := Nat.mul_div_le (n - 1) (ell * R - 1)
  have hqscale := Nat.mul_le_mul_right ((n - 1) / (ell * R - 1)) hden
  have hcardscale := Nat.mul_le_mul_left k hcard
  have hscaled : k * F.card ≤ n := by
    have hnsub := Nat.sub_le n 1
    nlinarith only [hq, hqscale, hcardscale, hnsub]
  have hscaledR : (k : ℝ) * F.card ≤ n := by exact_mod_cast hscaled
  have hmul := mul_le_mul_of_nonneg_left hscaledR hdelta.le
  have hunit := mul_le_mul_of_nonneg_right hdk (Nat.cast_nonneg F.card)
  change (F.card : ℝ) ≤ delta * n
  nlinarith only [hmul, hunit]
end Erdos19.SetHypergraph
end

section
namespace Erdos19
open Finset Erdos76 Erdos76.FiniteHypergraph
variable {V E A : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
  [DecidableEq A]
omit [DecidableEq E] [Fintype E] in
theorem matching_sum_inter_card_le (K : FiniteHypergraph V E) (S : Finset E)
    (hS : K.IsMatching S) (P : Finset V) :
    (∑ e ∈ S, (K.support e ∩ P).card) ≤ P.card := by
  classical
  have hdisjoint : (S : Set E).PairwiseDisjoint (fun e ↦ K.support e ∩ P) := by
    intro e he f hf hef
    exact (hS he hf hef).mono inter_subset_left inter_subset_left
  rw [← card_biUnion hdisjoint]
  apply card_le_card
  intro x hx
  obtain ⟨e, _, he⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp he).2
omit [DecidableEq V] [DecidableEq E] in
theorem coloring_fiber_isMatching (K : FiniteHypergraph V E)
    (c : K.conflictGraph.Coloring A) (a : A) :
    K.IsMatching (univ.filter fun e ↦ c e = a) := by
  classical
  intro e he f hf hef
  by_contra hdisjoint
  exact c.valid ⟨hef, hdisjoint⟩ ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
def coloringOfSupportExtension (H K : FiniteHypergraph V E)
    (hsub : ∀ e, H.support e ⊆ K.support e) (c : K.conflictGraph.Coloring A) :
    H.conflictGraph.Coloring A :=
  SimpleGraph.Coloring.mk c (by
    intro e f hef hsame
    apply c.valid ⟨hef.1, ?_⟩ hsame
    intro hdisjoint
    exact hef.2 (hdisjoint.mono (hsub e) (hsub f)))
omit [DecidableEq E] in
theorem coloring_covered_buffer_le_pool (H K : FiniteHypergraph V E)
    (B P : Finset V) (hdemand : ∀ e, (H.support e ∩ B).card ≤ (K.support e ∩ P).card)
    (c : K.conflictGraph.Coloring A) (a : A) :
    ((univ.filter fun e ↦ c e = a).biUnion fun e ↦ H.support e ∩ B).card ≤ P.card := by
  classical
  calc
    _ ≤ ∑ e ∈ univ.filter (fun e ↦ c e = a), (H.support e ∩ B).card := card_biUnion_le
    _ ≤ ∑ e ∈ univ.filter (fun e ↦ c e = a), (K.support e ∩ P).card :=
      sum_le_sum fun e _ ↦ hdemand e
    _ ≤ P.card := matching_sum_inter_card_le K _ (coloring_fiber_isMatching K c a) P
omit [DecidableEq E] in
theorem coloring_uncovered_buffer_ge (H K : FiniteHypergraph V E)
    (B P : Finset V) (hdemand : ∀ e, (H.support e ∩ B).card ≤ (K.support e ∩ P).card)
    (c : K.conflictGraph.Coloring A) (a : A) :
    B.card - P.card ≤
      (B \ ((univ.filter fun e ↦ c e = a).biUnion fun e ↦ H.support e ∩ B)).card := by
  classical
  have hsub : ((univ.filter fun e ↦ c e = a).biUnion fun e ↦ H.support e ∩ B) ⊆ B := by
    intro x hx
    obtain ⟨e, _, he⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp he).2
  rw [card_sdiff_of_subset hsub]
  exact Nat.sub_le_sub_left (coloring_covered_buffer_le_pool H K B P hdemand c a) B.card
end Erdos19
end

section
namespace Erdos19.PoolPadding
open Finset Erdos76 Erdos76.FiniteHypergraph
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
def realVertices (H : FiniteHypergraph V E) (p : ℕ) : Finset (V ⊕ Fin p) :=
  H.vertexSet.image Sum.inl
def dummyVertices (V : Type*) [DecidableEq V] (p : ℕ) : Finset (V ⊕ Fin p) :=
  univ.image Sum.inr
def withPool (H : FiniteHypergraph V E) (p : ℕ) : FiniteHypergraph (V ⊕ Fin p) E where
  vertexSet := realVertices H p ∪ dummyVertices V p
  support e := (H.support e).image Sum.inl
  support_subset_vertexSet := by
    intro e x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact mem_union_left _ (mem_image.mpr ⟨v, H.support_subset_vertexSet e hv, rfl⟩)
omit [DecidableEq E] [Fintype E] in
@[simp] theorem card_realVertices (H : FiniteHypergraph V E) (p : ℕ) :
    (realVertices H p).card = H.vertexSet.card := by
  classical
  exact card_image_of_injective _ Sum.inl_injective
omit [DecidableEq E] [Fintype E] in
@[simp] theorem card_dummyVertices (p : ℕ) :
    (dummyVertices V p).card = p := by
  classical
  rw [dummyVertices, card_image_of_injective _ Sum.inr_injective]
  simp
omit [DecidableEq E] [Fintype E] in
theorem disjoint_real_dummy (H : FiniteHypergraph V E) (p : ℕ) :
    Disjoint (realVertices H p) (dummyVertices V p) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v, _, rfl⟩ := mem_image.mp hx
  obtain ⟨w, _, heq⟩ := mem_image.mp hy
  exact Sum.inr_ne_inl heq
omit [DecidableEq E] [Fintype E] in
@[simp] theorem vertexSet_card [Finite E] (H : FiniteHypergraph V E) (p : ℕ) :
    (withPool H p).vertexSet.card = H.vertexSet.card + p := by
  classical
  let := Fintype.ofFinite E
  rw [withPool, card_union_of_disjoint (disjoint_real_dummy H p),
    card_realVertices, card_dummyVertices]
omit [DecidableEq E] [Fintype E] in
@[simp] theorem mem_support_inl (H : FiniteHypergraph V E) (p : ℕ) (e : E) (v : V) :
    Sum.inl v ∈ (withPool H p).support e ↔ v ∈ H.support e := by
  classical
  simp [withPool]
omit [DecidableEq E] [Fintype E] in
@[simp] theorem not_mem_support_inr (H : FiniteHypergraph V E) (p : ℕ) (e : E) (v : Fin p) :
    Sum.inr v ∉ (withPool H p).support e := by
  classical
  simp [withPool]
omit [DecidableEq E] [Fintype E] in
@[simp] theorem mem_real_inl (H : FiniteHypergraph V E) (p : ℕ) (v : V) :
    Sum.inl v ∈ realVertices H p ↔ v ∈ H.vertexSet := by
  classical
  simp [realVertices]
omit [DecidableEq E] [Fintype E] in
@[simp] theorem not_mem_real_inr (H : FiniteHypergraph V E) (p : ℕ) (v : Fin p) :
    Sum.inr v ∉ realVertices H p := by
  classical
  simp [realVertices]
omit [DecidableEq E] [Fintype E] in
theorem support_subset_real (H : FiniteHypergraph V E) (p : ℕ) (e : E) :
    (withPool H p).support e ⊆ realVertices H p := by
  classical
  exact image_subset_image (H.support_subset_vertexSet e)
omit [DecidableEq E] [Fintype E] in
theorem support_disjoint_dummy [Finite E] (H : FiniteHypergraph V E) (p : ℕ) (e : E) :
    Disjoint ((withPool H p).support e) (dummyVertices V p) := by
  classical
  let := Fintype.ofFinite E
  exact (disjoint_real_dummy H p).mono_left (support_subset_real H p e)
omit [DecidableEq E] [Fintype E] in
@[simp] theorem support_card (H : FiniteHypergraph V E) (p : ℕ) (e : E) :
    ((withPool H p).support e).card = (H.support e).card := by
  classical
  exact card_image_of_injective _ Sum.inl_injective
omit [DecidableEq E] in
@[simp] theorem edgeDegree_inl (H : FiniteHypergraph V E) (p : ℕ) (v : V) :
    (withPool H p).edgeDegree (Sum.inl v) = H.edgeDegree v := by
  classical
  simp [edgeDegree]
omit [DecidableEq E] in
@[simp] theorem edgeDegree_inr (H : FiniteHypergraph V E) (p : ℕ) (v : Fin p) :
    (withPool H p).edgeDegree (Sum.inr v) = 0 := by
  classical
  simp [edgeDegree]
omit [DecidableEq E] in
@[simp] theorem edgePairDegree_inl_inl (H : FiniteHypergraph V E) (p : ℕ) (u v : V) :
    (withPool H p).edgePairDegree (Sum.inl u) (Sum.inl v) = H.edgePairDegree u v := by
  classical
  simp [edgePairDegree]
omit [DecidableEq E] in
@[simp] theorem edgePairDegree_inr_left (H : FiniteHypergraph V E) (p : ℕ)
    (u : Fin p) (v : V ⊕ Fin p) :
    (withPool H p).edgePairDegree (Sum.inr u) v = 0 := by
  classical
  simp [edgePairDegree]
omit [DecidableEq E] in
@[simp] theorem edgePairDegree_inr_right (H : FiniteHypergraph V E) (p : ℕ)
    (u : V ⊕ Fin p) (v : Fin p) :
    (withPool H p).edgePairDegree u (Sum.inr v) = 0 := by
  classical
  simp [edgePairDegree]
def restrictColoring (H : FiniteHypergraph V E) (p : ℕ) {A : Type*}
    (c : (withPool H p).conflictGraph.Coloring A) : H.conflictGraph.Coloring A :=
  SimpleGraph.Coloring.mk c (by
    intro e f hef
    apply c.valid
    refine ⟨hef.1, ?_⟩
    obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hef.2
    exact Finset.not_disjoint_iff.mpr
      ⟨Sum.inl v, (mem_support_inl H p e v).mpr hv, (mem_support_inl H p f v).mpr hv'⟩)
end Erdos19.PoolPadding
end

section
namespace Erdos19.BufferPadding
open Finset Erdos76 Erdos76.FiniteHypergraph
variable {V E I : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
def poolSize (p : I → ℕ) : ℕ := Fintype.card (Σ i : I, Fin (p i))
omit [DecidableEq I] in
@[simp] theorem poolSize_eq_sum (p : I → ℕ) : poolSize p = ∑ i : I, p i := by
  classical
  simp [poolSize]
noncomputable def slotCode (p : I → ℕ) : (Σ i : I, Fin (p i)) ≃ Fin (poolSize p) :=
  Fintype.equivFin _
def buffer (p : I → ℕ) (B : Finset V) : Finset (V ⊕ Fin (poolSize p)) :=
  B.image Sum.inl
noncomputable def pool (p : I → ℕ) (i : I) : Finset (V ⊕ Fin (poolSize p)) :=
  univ.image fun j : Fin (p i) ↦ Sum.inr (slotCode p ⟨i, j⟩)
omit [DecidableEq I] in
@[simp] theorem buffer_card (p : I → ℕ) (B : Finset V) : (buffer p B).card = B.card := by
  classical
  exact card_image_of_injective _ Sum.inl_injective
omit [DecidableEq I] in
@[simp] theorem pool_card (p : I → ℕ) (i : I) :
    (pool (V := V) p i).card = p i := by
  classical
  rw [pool, card_image_of_injective]
  · simp
  · intro j k h
    have hpair := (slotCode p).injective (Sum.inr_injective h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hpair).2
omit [DecidableEq I] in
theorem buffers_disjoint (p : I → ℕ) (B : I → Finset V)
    (hB : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    Pairwise fun i j ↦ Disjoint (buffer p (B i)) (buffer p (B j)) := by
  classical
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  obtain ⟨w, hw, hweq⟩ := mem_image.mp hy
  have hwv : w = v := Sum.inl_injective hweq
  exact disjoint_left.mp (hB hij) hv (hwv ▸ hw)
omit [DecidableEq I] in
theorem pools_disjoint (p : I → ℕ) :
    Pairwise fun i j ↦ Disjoint (pool (V := V) p i) (pool p j) := by
  classical
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨v, _, rfl⟩ := mem_image.mp hx
  obtain ⟨w, _, hweq⟩ := mem_image.mp hy
  have hpair := (slotCode p).injective (Sum.inr_injective hweq)
  exact hij (congrArg Sigma.fst hpair).symm
omit [DecidableEq E] [DecidableEq I] [Fintype E] in
theorem pool_subset_dummy (p : I → ℕ) (i : I) :
    pool p i ⊆ PoolPadding.dummyVertices V (poolSize p) := by
  classical
  intro x hx
  obtain ⟨v, _, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨slotCode p ⟨i, v⟩, mem_univ _, rfl⟩
omit [DecidableEq E] [DecidableEq I] [Fintype E] in
theorem pool_subset_vertexSet [Finite E] (H : FiniteHypergraph V E) (p : I → ℕ) (i : I) :
    pool p i ⊆ (PoolPadding.withPool H (poolSize p)).vertexSet := by
  classical
  let := Fintype.ofFinite E
  exact (pool_subset_dummy p i).trans subset_union_right
omit [DecidableEq E] [DecidableEq I] [Fintype E] in
theorem support_disjoint_pool [Finite E] (H : FiniteHypergraph V E) (p : I → ℕ) (e : E) (i : I) :
    Disjoint ((PoolPadding.withPool H (poolSize p)).support e) (pool p i) := by
  classical
  let := Fintype.ofFinite E
  exact (PoolPadding.support_disjoint_dummy H (poolSize p) e).mono_right (pool_subset_dummy p i)
omit [DecidableEq E] [DecidableEq I] [Fintype E] in
theorem support_inter_buffer (H : FiniteHypergraph V E) (p : I → ℕ) (B : Finset V) (e : E) :
    (PoolPadding.withPool H (poolSize p)).support e ∩ buffer p B =
      (H.support e ∩ B).image Sum.inl := by
  classical
  exact (image_inter (H.support e) B Sum.inl_injective).symm
omit [DecidableEq E] [DecidableEq I] [Fintype E] in
@[simp] theorem support_inter_buffer_card [Finite E] (H : FiniteHypergraph V E)
    (p : I → ℕ) (B : Finset V) (e : E) :
    ((PoolPadding.withPool H (poolSize p)).support e ∩ buffer p B).card =
      (H.support e ∩ B).card := by
  classical
  let := Fintype.ofFinite E
  rw [support_inter_buffer, card_image_of_injective _ Sum.inl_injective]
omit [DecidableEq E] [DecidableEq I] [Fintype E] in
theorem uncovered_buffer_card [Finite E] (H : FiniteHypergraph V E) (p : I → ℕ)
    (B : Finset V) (S : Finset E) :
    (buffer p B \ (S.biUnion fun e ↦
      (PoolPadding.withPool H (poolSize p)).support e ∩ buffer p B)).card =
      (B \ S.biUnion (fun e ↦ H.support e ∩ B)).card := by
  classical
  let := Fintype.ofFinite E
  simp_rw [support_inter_buffer]
  rw [← Finset.biUnion_image]
  change (B.image Sum.inl \ (S.biUnion fun e ↦ H.support e ∩ B).image Sum.inl).card = _
  rw [← image_sdiff _ _ Sum.inl_injective, card_image_of_injective _ Sum.inl_injective]
end Erdos19.BufferPadding
end

section
namespace Erdos19
open Finset Erdos76 Erdos76.FiniteHypergraph
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
omit [DecidableEq E] in
theorem sum_pairDegree_le_rank_mul_degree (H : FiniteHypergraph V E)
    (R : ℕ) (hbound : H.IsBounded R) (v : V) (P : Finset V) :
    (∑ d ∈ P, H.edgePairDegree v d) ≤ R * H.edgeDegree v := by
  classical
  have hpair (d : V) : H.edgePairDegree v d =
      ∑ e : E, if v ∈ H.support e ∧ d ∈ H.support e then 1 else 0 := by
    unfold edgePairDegree
    rw [card_eq_sum_ones, sum_filter]
  have hcount : (∑ d ∈ P, H.edgePairDegree v d) =
      ∑ e ∈ univ.filter (fun e ↦ v ∈ H.support e), (P ∩ H.support e).card := by
    simp_rw [hpair]
    rw [sum_comm, sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases hv : v ∈ H.support e
    · simp [hv]
    · simp [hv]
  rw [hcount]
  calc
    _ ≤ ∑ _e ∈ univ.filter (fun e ↦ v ∈ H.support e), R := by
      apply sum_le_sum
      intro e _
      exact (card_le_card inter_subset_right).trans (hbound e)
    _ = R * H.edgeDegree v := by simp [edgeDegree, Nat.mul_comm]
omit [DecidableEq E] in
theorem high_pairDegree_card_mul_le (H : FiniteHypergraph V E)
    (R L : ℕ) (hbound : H.IsBounded R) (v : V) (P : Finset V) :
    (P.filter fun d ↦ L ≤ H.edgePairDegree v d).card * L ≤ R * H.edgeDegree v := by
  classical
  calc
    _ = ∑ _d ∈ P.filter (fun d ↦ L ≤ H.edgePairDegree v d), L := by simp
    _ ≤ ∑ d ∈ P.filter (fun d ↦ L ≤ H.edgePairDegree v d), H.edgePairDegree v d :=
      sum_le_sum fun d hd ↦ (mem_filter.mp hd).2
    _ ≤ ∑ d ∈ P, H.edgePairDegree v d :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ R * H.edgeDegree v := sum_pairDegree_le_rank_mul_degree H R hbound v P
omit [DecidableEq E] in
theorem high_degree_card_mul_le (H : FiniteHypergraph V E) (D : ℕ) (P : Finset V) :
    (P.filter fun d ↦ D ≤ H.edgeDegree d).card * D ≤ ∑ d ∈ P, H.edgeDegree d := by
  classical
  calc
    _ = ∑ _d ∈ P.filter (fun d ↦ D ≤ H.edgeDegree d), D := by simp
    _ ≤ ∑ d ∈ P.filter (fun d ↦ D ≤ H.edgeDegree d), H.edgeDegree d :=
      sum_le_sum fun d hd ↦ (mem_filter.mp hd).2
    _ ≤ ∑ d ∈ P, H.edgeDegree d :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
omit [DecidableEq E] in
theorem exists_dummy_with_degree_and_pairDegree_slack (H : FiniteHypergraph V E)
    (R D L M : ℕ) (hbound : H.IsBounded R) (hD : 0 < D) (hL : 0 < L)
    (S P : Finset V) (hdeg : ∀ x ∈ S, H.edgeDegree x ≤ D)
    (hload : (∑ d ∈ P, H.edgeDegree d) ≤ M)
    (hroom : M / D + S.card + S.card * (R * D / L) < P.card) :
    ∃ d ∈ P, d ∉ S ∧ H.edgeDegree d < D ∧
      ∀ x ∈ S, H.edgePairDegree x d < L := by
  classical
  let full := P.filter fun d ↦ D ≤ H.edgeDegree d
  let high : V → Finset V := fun x ↦ P.filter fun d ↦ L ≤ H.edgePairDegree x d
  let blocked := (full ∪ S) ∪ S.biUnion high
  have hfull : full.card ≤ M / D :=
    (Nat.le_div_iff_mul_le hD).mpr ((high_degree_card_mul_le H D P).trans hload)
  have hhigh : ∀ x ∈ S, (high x).card ≤ R * D / L := by
    intro x hx
    apply (Nat.le_div_iff_mul_le hL).mpr
    exact (high_pairDegree_card_mul_le H R L hbound x P).trans
      (Nat.mul_le_mul_left R (hdeg x hx))
  have hblocked : blocked.card < P.card := by
    calc
      blocked.card ≤ (full ∪ S).card + (S.biUnion high).card := card_union_le _ _
      _ ≤ (full.card + S.card) + ∑ x ∈ S, (high x).card :=
        Nat.add_le_add (card_union_le _ _) card_biUnion_le
      _ ≤ (M / D + S.card) + ∑ _x ∈ S, R * D / L := by
        exact Nat.add_le_add (Nat.add_le_add_right hfull _) (sum_le_sum hhigh)
      _ = M / D + S.card + S.card * (R * D / L) := by simp
      _ < P.card := hroom
  obtain ⟨d, hdP, hd⟩ := exists_mem_notMem_of_card_lt_card hblocked
  have hdS : d ∉ S := fun h ↦ hd (mem_union_left _ (mem_union_right _ h))
  have hddeg : H.edgeDegree d < D := by
    by_contra h
    exact hd (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hdP, by omega⟩)))
  refine ⟨d, hdP, hdS, hddeg, ?_⟩
  intro x hx
  by_contra h
  exact hd (mem_union_right _ (mem_biUnion.mpr
    ⟨x, hx, mem_filter.mpr ⟨hdP, by omega⟩⟩))
end Erdos19
end

section
namespace Erdos19
open Finset Erdos76 Erdos76.FiniteHypergraph
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
def insertToEdge (H : FiniteHypergraph V E) (e : E) (d : V)
    (hd : d ∈ H.vertexSet) : FiniteHypergraph V E where
  vertexSet := H.vertexSet
  support f := if f = e then insert d (H.support f) else H.support f
  support_subset_vertexSet f := by
    by_cases hf : f = e
    · simpa only [if_pos hf] using insert_subset hd (H.support_subset_vertexSet f)
    · simpa only [if_neg hf] using H.support_subset_vertexSet f
omit [Fintype E] in
@[simp] theorem insertToEdge_support_self (H : FiniteHypergraph V E) (e : E) (d : V)
    (hd : d ∈ H.vertexSet) : (insertToEdge H e d hd).support e = insert d (H.support e) := by
  simp [insertToEdge]
omit [Fintype E] in
theorem insertToEdge_support_other (H : FiniteHypergraph V E) (e f : E) (d : V)
    (hd : d ∈ H.vertexSet) (hfe : f ≠ e) :
    (insertToEdge H e d hd).support f = H.support f := by
  simp [insertToEdge, hfe]
omit [Fintype E] in
theorem insertToEdge_mem_support (H : FiniteHypergraph V E) (e f : E) (d x : V)
    (hd : d ∈ H.vertexSet) : x ∈ (insertToEdge H e d hd).support f ↔
      x ∈ H.support f ∨ (f = e ∧ x = d) := by
  by_cases hf : f = e <;> simp [insertToEdge, hf, or_comm]
theorem insertToEdge_edgeDegree (H : FiniteHypergraph V E) (e : E) (d x : V)
    (hd : d ∈ H.vertexSet) (hfresh : d ∉ H.support e) :
    (insertToEdge H e d hd).edgeDegree x = H.edgeDegree x + if x = d then 1 else 0 := by
  classical
  by_cases hxd : x = d
  · subst x
    have hfilter : (univ.filter fun f ↦ d ∈ (insertToEdge H e d hd).support f) =
        insert e (univ.filter fun f ↦ d ∈ H.support f) := by
      ext f
      simp [insertToEdge_mem_support, or_comm]
    unfold edgeDegree
    rw [hfilter, card_insert_of_notMem (by simp [hfresh])]
    simp
  · have hfilter : (univ.filter fun f ↦ x ∈ (insertToEdge H e d hd).support f) =
        (univ.filter fun f ↦ x ∈ H.support f) := by
      ext f
      simp [insertToEdge_mem_support, hxd]
    simp only [edgeDegree, hfilter, if_neg hxd, add_zero]
theorem insertToEdge_pool_load (H : FiniteHypergraph V E) (e : E) (d : V)
    (hd : d ∈ H.vertexSet) (hfresh : d ∉ H.support e) (P : Finset V) :
    (∑ x ∈ P, (insertToEdge H e d hd).edgeDegree x) =
      (∑ x ∈ P, H.edgeDegree x) + if d ∈ P then 1 else 0 := by
  simp_rw [insertToEdge_edgeDegree H e d _ hd hfresh]
  rw [sum_add_distrib]
  simp
theorem insertToEdge_pairDegree_le_add_one (H : FiniteHypergraph V E)
    (e : E) (d x y : V) (hd : d ∈ H.vertexSet) :
    (insertToEdge H e d hd).edgePairDegree x y ≤ H.edgePairDegree x y + 1 := by
  classical
  unfold edgePairDegree
  have hsub : (univ.filter fun f ↦ x ∈ (insertToEdge H e d hd).support f ∧
      y ∈ (insertToEdge H e d hd).support f) ⊆
      insert e (univ.filter fun f ↦ x ∈ H.support f ∧ y ∈ H.support f) := by
    intro f hf
    by_cases hfe : f = e
    · exact mem_insert.mpr (Or.inl hfe)
    · apply mem_insert_of_mem
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simpa only [insertToEdge_support_other H e f d hd hfe] using (mem_filter.mp hf).2
  exact (card_le_card hsub).trans (card_insert_le _ _)
theorem insertToEdge_pairDegree_eq_of_ne (H : FiniteHypergraph V E)
    (e : E) (d x y : V) (hd : d ∈ H.vertexSet) (hxd : x ≠ d) (hyd : y ≠ d) :
    (insertToEdge H e d hd).edgePairDegree x y = H.edgePairDegree x y := by
  classical
  unfold edgePairDegree
  congr 1
  ext f
  simp [insertToEdge_mem_support, hxd, hyd]
theorem insertToEdge_pairDegree_eq_of_not_mem (H : FiniteHypergraph V E)
    (e : E) (d y : V) (hd : d ∈ H.vertexSet) (hyd : y ≠ d) (hy : y ∉ H.support e) :
    (insertToEdge H e d hd).edgePairDegree d y = H.edgePairDegree d y := by
  classical
  unfold edgePairDegree
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and]
  by_cases hfe : f = e
  · subst f
    simp [insertToEdge, hyd, hy]
  · simp [insertToEdge, hfe]
omit [DecidableEq E] in
theorem edgePairDegree_symm (H : FiniteHypergraph V E) (x y : V) :
    H.edgePairDegree x y = H.edgePairDegree y x := by
  classical
  simp only [edgePairDegree, and_comm]
theorem insertToEdge_preserves_degree_and_pairDegree (H : FiniteHypergraph V E)
    (e : E) (d : V) (hd : d ∈ H.vertexSet) (hfresh : d ∉ H.support e)
    (D L : ℕ) (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (hddeg : H.edgeDegree d < D)
    (hpair : ∀ x ∈ H.vertexSet, ∀ y ∈ H.vertexSet, x ≠ y → H.edgePairDegree x y ≤ L)
    (hslack : ∀ x ∈ H.support e, H.edgePairDegree x d < L) :
    (∀ v ∈ (insertToEdge H e d hd).vertexSet,
      (insertToEdge H e d hd).edgeDegree v ≤ D) ∧
    (∀ x ∈ (insertToEdge H e d hd).vertexSet,
      ∀ y ∈ (insertToEdge H e d hd).vertexSet, x ≠ y →
        (insertToEdge H e d hd).edgePairDegree x y ≤ L) := by
  constructor
  · intro v hv
    rw [insertToEdge_edgeDegree H e d v hd hfresh]
    by_cases hvd : v = d
    · simpa [hvd] using Nat.succ_le_of_lt hddeg
    · simpa only [if_neg hvd, add_zero] using hdeg v hv
  · have hleft : ∀ y ∈ H.vertexSet, y ≠ d →
        (insertToEdge H e d hd).edgePairDegree d y ≤ L := by
      intro y hy hyd
      by_cases hye : y ∈ H.support e
      · have hcodeg : H.edgePairDegree d y < L := by
          rw [edgePairDegree_symm]
          exact hslack y hye
        exact (insertToEdge_pairDegree_le_add_one H e d d y hd).trans (by omega)
      · rw [insertToEdge_pairDegree_eq_of_not_mem H e d y hd hyd hye]
        exact hpair d hd y hy hyd.symm
    intro x hx y hy hxy
    by_cases hxd : x = d
    · subst x
      exact hleft y hy hxy.symm
    · by_cases hyd : y = d
      · subst y
        rw [edgePairDegree_symm]
        exact hleft x hx hxd
      · rw [insertToEdge_pairDegree_eq_of_ne H e d x y hd hxd hyd]
        exact hpair x hx y hy hxy
omit [Fintype E] in
theorem insertToEdge_support_card [Finite E] (H : FiniteHypergraph V E)
    (e f : E) (d : V) (hd : d ∈ H.vertexSet) (hfresh : d ∉ H.support e) :
    ((insertToEdge H e d hd).support f).card =
      (H.support f).card + if f = e then 1 else 0 := by
  classical
  let := Fintype.ofFinite E
  by_cases hfe : f = e
  · subst f
    simp [insertToEdge_support_self, card_insert_of_notMem hfresh]
  · simp only [insertToEdge_support_other H e f d hd hfe, if_neg hfe, add_zero]
omit [Fintype E] in
theorem insertToEdge_support_inter_card [Finite E] (H : FiniteHypergraph V E)
    (e f : E) (d : V) (hd : d ∈ H.vertexSet) (hfresh : d ∉ H.support e) (P : Finset V) :
    ((insertToEdge H e d hd).support f ∩ P).card =
      (H.support f ∩ P).card + if f = e ∧ d ∈ P then 1 else 0 := by
  classical
  let := Fintype.ofFinite E
  by_cases hfe : f = e
  · subst f
    rw [insertToEdge_support_self]
    by_cases hdP : d ∈ P
    · rw [insert_inter_of_mem hdP, card_insert_of_notMem (by simp [hfresh])]
      simp [hdP]
    · rw [insert_inter_of_notMem hdP]
      simp [hdP]
  · simp only [insertToEdge_support_other H e f d hd hfe, hfe, false_and,
      if_false, add_zero]
omit [Fintype E] in
theorem support_subset_insertToEdge [Finite E] (H : FiniteHypergraph V E)
    (e f : E) (d : V) (hd : d ∈ H.vertexSet) :
    H.support f ⊆ (insertToEdge H e d hd).support f := by
  classical
  let := Fintype.ofFinite E
  intro x hx
  exact (insertToEdge_mem_support H e f d x hd).mpr (Or.inl hx)
end Erdos19
end

section
namespace Erdos19
open Finset Erdos76 Erdos76.FiniteHypergraph
theorem exists_augmentation_by_requests {V E I : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq I]
    (R D L : ℕ) (hD : 0 < D) (hL : 0 < L)
    (P : I → Finset V) (hdisjoint : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (M : I → ℕ)
    (hroom : ∀ i, M i / D + R + R * (R * D / L) < (P i).card)
    (requests : List (E × I)) :
    ∀ H : FiniteHypergraph V E,
      (∀ i, P i ⊆ H.vertexSet) →
      (∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) →
      (∀ x ∈ H.vertexSet, ∀ y ∈ H.vertexSet, x ≠ y → H.edgePairDegree x y ≤ L) →
      (∀ e, (H.support e).card + (requests.map Prod.fst).count e ≤ R) →
      (∀ i, (∑ d ∈ P i, H.edgeDegree d) + (requests.map Prod.snd).count i ≤ M i) →
      ∃ K : FiniteHypergraph V E,
        K.vertexSet = H.vertexSet ∧ (∀ e, H.support e ⊆ K.support e) ∧
        K.IsBounded R ∧ (∀ v ∈ K.vertexSet, K.edgeDegree v ≤ D) ∧
        (∀ x ∈ K.vertexSet, ∀ y ∈ K.vertexSet, x ≠ y → K.edgePairDegree x y ≤ L) ∧
        ∀ e i, (K.support e ∩ P i).card =
          (H.support e ∩ P i).card + requests.count (e, i) := by
  classical
  induction requests with
  | nil =>
    intro H _ hdeg hpair hrank _
    refine ⟨H, rfl, fun _ ↦ Subset.rfl, ?_, hdeg, hpair, ?_⟩
    · intro e
      simpa using hrank e
    · intro e i
      simp
  | cons request rest ih =>
    intro H hpool hdeg hpair hrank hload
    rcases request with ⟨e, i⟩
    have hbound : H.IsBounded R := fun f ↦ (Nat.le_add_right _ _).trans (hrank f)
    have hScard : (H.support e).card ≤ R := hbound e
    have hlocalroom : M i / D + (H.support e).card +
        (H.support e).card * (R * D / L) < (P i).card := by
      have hmul := Nat.mul_le_mul_right (R * D / L) hScard
      exact (Nat.add_le_add (Nat.add_le_add_left hScard _) hmul).trans_lt (hroom i)
    have hcurrentload : (∑ d ∈ P i, H.edgeDegree d) ≤ M i :=
      (Nat.le_add_right _ _).trans (hload i)
    obtain ⟨d, hdP, hfresh, hddeg, hdslack⟩ :=
      exists_dummy_with_degree_and_pairDegree_slack H R D L (M i) hbound hD hL
        (H.support e) (P i) (fun x hx ↦ hdeg x (H.support_subset_vertexSet e hx))
        hcurrentload hlocalroom
    have hd : d ∈ H.vertexSet := hpool i hdP
    let H' := insertToEdge H e d hd
    obtain ⟨hdeg', hpair'⟩ :=
      insertToEdge_preserves_degree_and_pairDegree H e d hd hfresh D L hdeg hddeg hpair hdslack
    have hpoolmem : ∀ j, d ∈ P j ↔ j = i := by
      intro j
      constructor
      · intro hdj
        by_contra hji
        exact (Finset.disjoint_left.mp (hdisjoint hji) hdj) hdP
      · rintro rfl
        exact hdP
    have hrank' : ∀ f, (H'.support f).card + (rest.map Prod.fst).count f ≤ R := by
      intro f
      rw [insertToEdge_support_card H e f d hd hfresh]
      have h := hrank f
      by_cases hfe : f = e
      · subst f
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · simpa [List.count_cons, hfe, Ne.symm hfe] using h
    have hload' : ∀ j, (∑ x ∈ P j, H'.edgeDegree x) +
        (rest.map Prod.snd).count j ≤ M j := by
      intro j
      rw [insertToEdge_pool_load H e d hd hfresh]
      have h := hload j
      by_cases hji : j = i
      · subst j
        simpa [hdP, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · have hdnot : d ∉ P j := fun hmem ↦ hji ((hpoolmem j).mp hmem)
        simpa [List.count_cons, hdnot, hji, Ne.symm hji] using h
    obtain ⟨K, hKvertices, hKsupport, hKrank, hKdeg, hKpair, hKcount⟩ :=
      ih H' hpool hdeg' hpair' hrank' hload'
    refine ⟨K, hKvertices, ?_, hKrank, hKdeg, hKpair, ?_⟩
    · intro f
      exact (support_subset_insertToEdge H e f d hd).trans (hKsupport f)
    · intro f j
      rw [hKcount f j, insertToEdge_support_inter_card H e f d hd hfresh]
      by_cases hfe : f = e
      · subst f
        by_cases hji : j = i
        · subst j
          simp [hdP, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        · have hdnot : d ∉ P j := fun hmem ↦ hji ((hpoolmem j).mp hmem)
          simp [hdnot, Ne.symm hji]
      · simp [hfe, Ne.symm hfe]
end Erdos19
end

section
namespace Erdos19
open Finset Erdos76 Erdos76.FiniteHypergraph
theorem count_map_fst_eq_sum_count {E I : Type*} [DecidableEq E] [Fintype I]
    [DecidableEq I] (requests : List (E × I)) (e : E) :
    (requests.map Prod.fst).count e = ∑ i : I, requests.count (e, i) := by
  induction requests with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨f, j⟩
    by_cases hfe : f = e
    · subst f
      simp [List.count_cons, ih, sum_add_distrib]
    · simp [ih, hfe]
theorem count_map_snd_eq_sum_count {E I : Type*} [Fintype E] [DecidableEq E]
    [DecidableEq I] (requests : List (E × I)) (i : I) :
    (requests.map Prod.snd).count i = ∑ e : E, requests.count (e, i) := by
  induction requests with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨f, j⟩
    by_cases hji : j = i
    · subst j
      simp [List.count_cons, ih, sum_add_distrib]
    · simp [ih, hji]
theorem exists_requests_of_demands {E I : Type*} [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (a : E → I → ℕ) :
    ∃ requests : List (E × I),
      (∀ e i, requests.count (e, i) = a e i) ∧
      (∀ e, (requests.map Prod.fst).count e = ∑ i : I, a e i) ∧
      (∀ i, (requests.map Prod.snd).count i = ∑ e : E, a e i) := by
  classical
  let weights : (E × I) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun p ↦ a p.1 p.2)
  let requests := weights.toMultiset.toList
  have hcount : ∀ e i, requests.count (e, i) = a e i := by
    intro e i
    calc
      requests.count (e, i) = (requests : Multiset (E × I)).count (e, i) := by
        simp only [Multiset.count, Multiset.coe_countP, List.count]
        apply List.countP_congr
        intro p _
        simp only [beq_iff_eq, decide_eq_true_eq]
        exact eq_comm
      _ = weights.toMultiset.count (e, i) := by rw [Multiset.coe_toList]
      _ = a e i := by rw [Finsupp.count_toMultiset]; rfl
  refine ⟨requests, hcount, ?_, ?_⟩
  · intro e
    rw [count_map_fst_eq_sum_count]
    exact sum_congr rfl fun i _ ↦ hcount e i
  · intro i
    rw [count_map_snd_eq_sum_count]
    exact sum_congr rfl fun e _ ↦ hcount e i
theorem exists_augmentation_of_demands {V E I : Type*}
    [DecidableEq V] [Fintype E] [Fintype I]
    (H : FiniteHypergraph V E) (R D L : ℕ) (hD : 0 < D) (hL : 0 < L)
    (P : I → Finset V) (hdisjoint : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hpool : ∀ i, P i ⊆ H.vertexSet) (M : I → ℕ) (a : E → I → ℕ)
    (hroom : ∀ i, M i / D + R + R * (R * D / L) < (P i).card)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (hpair : ∀ x ∈ H.vertexSet, ∀ y ∈ H.vertexSet, x ≠ y → H.edgePairDegree x y ≤ L)
    (hrank : ∀ e, (H.support e).card + ∑ i : I, a e i ≤ R)
    (hload : ∀ i, (∑ d ∈ P i, H.edgeDegree d) + ∑ e : E, a e i ≤ M i) :
    ∃ K : FiniteHypergraph V E,
      K.vertexSet = H.vertexSet ∧ (∀ e, H.support e ⊆ K.support e) ∧
      K.IsBounded R ∧ (∀ v ∈ K.vertexSet, K.edgeDegree v ≤ D) ∧
      (∀ x ∈ K.vertexSet, ∀ y ∈ K.vertexSet, x ≠ y → K.edgePairDegree x y ≤ L) ∧
      ∀ e i, (K.support e ∩ P i).card = (H.support e ∩ P i).card + a e i := by
  classical
  obtain ⟨requests, hcount, hfst, hsnd⟩ := exists_requests_of_demands a
  obtain ⟨K, hKvertices, hKsupport, hKrank, hKdeg, hKpair, hKcount⟩ :=
    exists_augmentation_by_requests R D L hD hL P hdisjoint M hroom requests H hpool hdeg hpair
      (by simpa only [hfst] using hrank) (by simpa only [hsnd] using hload)
  refine ⟨K, hKvertices, hKsupport, hKrank, hKdeg, hKpair, ?_⟩
  intro e i
  simpa only [hcount] using hKcount e i
end Erdos19
end

section
namespace Erdos19
open Finset Erdos76 Erdos76.FiniteHypergraph
variable {V E I : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
omit [DecidableEq I] in
theorem sum_inter_card_le_of_disjoint (S : Finset V) (B : I → Finset V)
    (hB : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    (∑ i : I, (S ∩ B i).card) ≤ S.card := by
  classical
  have hd : ((univ : Finset I) : Set I).PairwiseDisjoint (fun i ↦ S ∩ B i) := by
    intro i _ j _ hij
    exact (hB hij).mono inter_subset_right inter_subset_right
  rw [← card_biUnion hd]
  apply card_le_card
  intro x hx
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp hi).1
omit [DecidableEq E] in
theorem sum_support_inter_card_eq_sum_degree (H : FiniteHypergraph V E) (B : Finset V) :
    (∑ e : E, (H.support e ∩ B).card) = ∑ v ∈ B, H.edgeDegree v := by
  classical
  have hdegree (v : V) : H.edgeDegree v =
      ∑ e : E, if v ∈ H.support e then 1 else 0 := by
    unfold edgeDegree
    rw [card_eq_sum_ones, sum_filter]
  simp_rw [hdegree]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [inter_comm]
  simp
end Erdos19
end

section
namespace Erdos19
open Finset Erdos76 Erdos76.FiniteHypergraph
variable {V E I : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]
omit [DecidableEq E] [DecidableEq I] [Fintype I] in
theorem exists_capacity_augmentation_of_demand_bound [Finite I]
    (H : FiniteHypergraph V E) (r D L : ℕ) (hD : 0 < D) (hL : 0 < L)
    (B P : I → Finset V) (T : I → ℕ)
    (hB : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hP : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hpool : ∀ i, P i ⊆ H.vertexSet)
    (hunused : ∀ e i, Disjoint (H.support e) (P i))
    (hbound : H.IsBounded r)
    (hdeg : ∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D)
    (hpair : ∀ x ∈ H.vertexSet, ∀ y ∈ H.vertexSet, x ≠ y → H.edgePairDegree x y ≤ L)
    (hloadBound : ∀ i, (∑ e : E, (H.support e ∩ B i).card) ≤ T i)
    (hroom : ∀ i, T i / D + 2 * r +
      (2 * r) * ((2 * r) * D / L) < (P i).card) :
    ∃ K : FiniteHypergraph V E,
      K.vertexSet = H.vertexSet ∧ (∀ e, H.support e ⊆ K.support e) ∧
      K.IsBounded (2 * r) ∧ (∀ v ∈ K.vertexSet, K.edgeDegree v ≤ D) ∧
      (∀ x ∈ K.vertexSet, ∀ y ∈ K.vertexSet, x ≠ y → K.edgePairDegree x y ≤ L) ∧
      ∀ e i, (K.support e ∩ P i).card = (H.support e ∩ B i).card := by
  classical
  let := Fintype.ofFinite I
  let a : E → I → ℕ := fun e i ↦ (H.support e ∩ B i).card
  let M : I → ℕ := T
  have hrank : ∀ e, (H.support e).card + ∑ i : I, a e i ≤ 2 * r := by
    intro e
    have hsum := sum_inter_card_le_of_disjoint (H.support e) B hB
    have hr := hbound e
    dsimp [a]
    omega
  have hzero : ∀ i v, v ∈ P i → H.edgeDegree v = 0 := by
    intro i v hv
    unfold edgeDegree
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro e _ he
    exact (Finset.disjoint_left.mp (hunused e i) he) hv
  have hload : ∀ i, (∑ d ∈ P i, H.edgeDegree d) + ∑ e : E, a e i ≤ M i := by
    intro i
    have hpzero : (∑ d ∈ P i, H.edgeDegree d) = 0 := sum_eq_zero (hzero i)
    rw [hpzero, zero_add]
    exact hloadBound i
  obtain ⟨K, hKv, hKs, hKr, hKd, hKp, hKcount⟩ :=
    exists_augmentation_of_demands H (2 * r) D L hD hL P hP hpool M a hroom
      hdeg hpair hrank hload
  refine ⟨K, hKv, hKs, hKr, hKd, hKp, ?_⟩
  intro e i
  simpa only [disjoint_iff_inter_eq_empty.mp (hunused e i), card_empty, zero_add, a] using
    hKcount e i
end Erdos19
end

section
namespace Erdos19
open Finset
theorem card_permutations_agree_le {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset A) (g : A → A) :
    Fintype.card {p : Equiv.Perm A // ∀ x ∈ S, p x = g x} ≤
      (Fintype.card A - S.card).factorial := by
  classical
  let P := {p : Equiv.Perm A // ∀ x ∈ S, p x = g x}
  by_cases hP : Nonempty P
  · obtain ⟨p₀⟩ := hP
    have hg : Set.InjOn g S := by
      intro x hx y hy hxy
      apply p₀.val.injective
      rw [p₀.property x hx, p₀.property y hy, hxy]
    have himage : (S.image g).card = S.card := card_image_of_injOn hg
    let restrict : P → ({x : A // x ∉ S} ↪ {y : A // y ∉ S.image g}) :=
      fun p ↦
        { toFun := fun x ↦ ⟨p.val x.val, by
            intro h
            obtain ⟨y, hy, heq⟩ := mem_image.mp h
            have hxy : y = x.val := p.val.injective ((p.property y hy).trans heq)
            exact x.property (hxy ▸ hy)⟩
          inj' := fun x y h ↦ Subtype.ext (p.val.injective (congrArg Subtype.val h)) }
    have hinj : Function.Injective restrict := by
      intro p q hpq
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases hx : x ∈ S
      · exact (p.property x hx).trans (q.property x hx).symm
      · exact congrArg Subtype.val
          (congrArg (fun f : {x : A // x ∉ S} ↪ {y : A // y ∉ S.image g} ↦
            f ⟨x, hx⟩) hpq)
    have hdom : Fintype.card {x : A // x ∉ S} = Fintype.card A - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hcod : Fintype.card {y : A // y ∉ S.image g} = Fintype.card A - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, himage]
    calc
      Fintype.card P ≤ Fintype.card ({x : A // x ∉ S} ↪ {y : A // y ∉ S.image g}) :=
        Fintype.card_le_of_injective restrict hinj
      _ = (Fintype.card A - S.card).factorial := by
        rw [Fintype.card_embedding_eq, hdom, hcod, Nat.descFactorial_self]
  · have : IsEmpty P := not_nonempty_iff.mp hP
    change Fintype.card P ≤ _
    simp only [Fintype.card_eq_zero, Nat.zero_le]
theorem card_permutations_mem_le {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset A) (F : A → Finset A) (f : ℕ) (hF : ∀ x ∈ S, (F x).card ≤ f) :
    Fintype.card {p : Equiv.Perm A // ∀ x ∈ S, p x ∈ F x} ≤
      f ^ S.card * (Fintype.card A - S.card).factorial := by
  classical
  let P := {p : Equiv.Perm A // ∀ x ∈ S, p x ∈ F x}
  let L := (x : S) → ↥(F x.val)
  let assign : P → L := fun p x ↦ ⟨p.val x.val, p.property x.val x.property⟩
  have hfiber : ∀ a : L, Fintype.card {p : P // assign p = a} ≤
      (Fintype.card A - S.card).factorial := by
    intro a
    let g : A → A := fun x ↦ if hx : x ∈ S then (a ⟨x, hx⟩).val else x
    let forget : {p : P // assign p = a} →
        {p : Equiv.Perm A // ∀ x ∈ S, p x = g x} := fun p ↦
      ⟨p.val.val, by
        intro x hx
        have h := congrArg (fun b : L ↦ (b ⟨x, hx⟩).val) p.property
        simpa only [assign, g, dif_pos hx] using h⟩
    have hinj : Function.Injective forget := by
      intro p q hpq
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : {p : Equiv.Perm A // ∀ x ∈ S, p x = g x} ↦ z.val) hpq
    exact (Fintype.card_le_of_injective forget hinj).trans
      (card_permutations_agree_le S g)
  have hL : Fintype.card L ≤ f ^ S.card := by
    change Fintype.card ((x : S) → ↥(F x.val)) ≤ _
    rw [Fintype.card_pi]
    calc
      ∏ x : S, Fintype.card ↥(F x.val) ≤ ∏ _x : S, f := by
        apply prod_le_prod (fun _ _ ↦ Nat.zero_le _)
        intro x _
        simpa only [Fintype.card_coe] using hF x.val x.property
      _ = f ^ S.card := by simp
  calc
    Fintype.card P = ∑ a : L, Fintype.card {p : P // assign p = a} := by
      rw [← Fintype.card_sigma]
      exact (Fintype.card_congr (Equiv.sigmaFiberEquiv assign)).symm
    _ ≤ ∑ _a : L, (Fintype.card A - S.card).factorial :=
      sum_le_sum fun a _ ↦ hfiber a
    _ = Fintype.card L * (Fintype.card A - S.card).factorial := by simp
    _ ≤ f ^ S.card * (Fintype.card A - S.card).factorial := Nat.mul_le_mul_right _ hL
theorem card_permutations_hits_le {A : Type*} [Fintype A] [DecidableEq A]
    (T : Finset A) (F : A → Finset A) (f s : ℕ)
    (hF : ∀ x ∈ T, (F x).card ≤ f) :
    Fintype.card {p : Equiv.Perm A // s ≤ (T.filter fun x ↦ p x ∈ F x).card} ≤
      T.card.choose s * (f ^ s * (Fintype.card A - s).factorial) := by
  classical
  let P := {p : Equiv.Perm A // s ≤ (T.filter fun x ↦ p x ∈ F x).card}
  let I := ↥(T.powersetCard s)
  have hwitness : ∀ p : P, ∃ S : I, ∀ x ∈ S.val, p.val x ∈ F x := by
    intro p
    obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq p.property
    refine ⟨⟨S, mem_powersetCard.mpr ⟨hsub.trans (filter_subset _ _), hcard⟩⟩, ?_⟩
    intro x hx
    exact (mem_filter.mp (hsub hx)).2
  choose witness hwitness using hwitness
  let W := (S : I) × {p : Equiv.Perm A // ∀ x ∈ S.val, p x ∈ F x}
  let encode : P → W := fun p ↦ ⟨witness p, p.val, hwitness p⟩
  have hinj : Function.Injective encode := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun z : W ↦ z.2.val) hpq
  have hcount : ∀ S : I, Fintype.card {p : Equiv.Perm A // ∀ x ∈ S.val, p x ∈ F x} ≤
      f ^ s * (Fintype.card A - s).factorial := by
    intro S
    have hS := mem_powersetCard.mp S.property
    simpa only [hS.2] using card_permutations_mem_le S.val F f
      (fun x hx ↦ hF x (hS.1 hx))
  calc
    Fintype.card P ≤ Fintype.card W := Fintype.card_le_of_injective encode hinj
    _ = ∑ S : I, Fintype.card {p : Equiv.Perm A // ∀ x ∈ S.val, p x ∈ F x} :=
      Fintype.card_sigma
    _ ≤ ∑ _S : I, f ^ s * (Fintype.card A - s).factorial :=
      sum_le_sum fun S _ ↦ hcount S
    _ = T.card.choose s * (f ^ s * (Fintype.card A - s).factorial) := by
      simp [I]
theorem card_permutations_hits_mul_factorial_le {A : Type*} [Fintype A] [DecidableEq A]
    (T : Finset A) (F : A → Finset A) (f s : ℕ)
    (hF : ∀ x ∈ T, (F x).card ≤ f) :
    Fintype.card {p : Equiv.Perm A // s ≤ (T.filter fun x ↦ p x ∈ F x).card} *
        s.factorial ≤ f ^ s * (Fintype.card A).factorial := by
  classical
  have h := card_permutations_hits_le T F f s hF
  by_cases hs : s ≤ Fintype.card A
  · have hchoose := Nat.choose_le_choose s (card_le_univ T)
    calc
      _ ≤ (T.card.choose s * (f ^ s * (Fintype.card A - s).factorial)) * s.factorial :=
        Nat.mul_le_mul_right _ h
      _ ≤ ((Fintype.card A).choose s * (f ^ s * (Fintype.card A - s).factorial)) *
          s.factorial := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hchoose)
      _ = f ^ s * ((Fintype.card A).choose s * s.factorial *
          (Fintype.card A - s).factorial) := by ring
      _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hs]
  · have hsmall : T.card < s := (card_le_univ T).trans_lt (Nat.lt_of_not_ge hs)
    have hzero : Fintype.card
        {p : Equiv.Perm A // s ≤ (T.filter fun x ↦ p x ∈ F x).card} = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa only [Nat.choose_eq_zero_of_lt hsmall, zero_mul] using h
    rw [hzero, zero_mul]
    exact Nat.zero_le _
theorem exists_permutation_few_hits {A I : Type*} [Finite A] [DecidableEq A]
    [Fintype I] (T : I → Finset A) (F : I → A → Finset A) (f s : ℕ)
    (hF : ∀ i x, x ∈ T i → (F i x).card ≤ f)
    (hsmall : Fintype.card I * f ^ s < s.factorial) :
    ∃ p : Equiv.Perm A, ∀ i, ((T i).filter fun x ↦ p x ∈ F i x).card < s := by
  classical
  let := Fintype.ofFinite A
  let bad : I → Finset (Equiv.Perm A) := fun i ↦
    univ.filter fun p ↦ s ≤ ((T i).filter fun x ↦ p x ∈ F i x).card
  have hbad : ∀ i, (bad i).card * s.factorial ≤ f ^ s * (Fintype.card A).factorial := by
    intro i
    simpa only [bad, ← Fintype.card_subtype] using
      card_permutations_hits_mul_factorial_le (T i) (F i) f s (hF i)
  by_contra hnone
  push Not at hnone
  have hcover : (univ : Finset (Equiv.Perm A)) ⊆ univ.biUnion bad := by
    intro p _
    obtain ⟨i, hi⟩ := hnone p
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hcard : (Fintype.card A).factorial ≤ ∑ i : I, (bad i).card := by
    calc
      (Fintype.card A).factorial = (univ : Finset (Equiv.Perm A)).card := by
        rw [card_univ, Fintype.card_perm]
      _ ≤ (univ.biUnion bad).card := card_le_card hcover
      _ ≤ ∑ i : I, (bad i).card := card_biUnion_le
  have hsum : (∑ i : I, (bad i).card) * s.factorial ≤
      (Fintype.card I * f ^ s) * (Fintype.card A).factorial := by
    calc
      _ = ∑ i : I, (bad i).card * s.factorial := sum_mul ..
      _ ≤ ∑ _i : I, f ^ s * (Fintype.card A).factorial := sum_le_sum fun i _ ↦ hbad i
      _ = _ := by simp [mul_assoc]
  have hle := (Nat.mul_le_mul_right s.factorial hcard).trans hsum
  have hlt := Nat.mul_lt_mul_of_pos_right hsmall (Nat.factorial_pos (Fintype.card A))
  exact (Nat.not_lt_of_ge (by simpa only [mul_comm] using hle)) hlt
theorem exists_permutation_few_forbidden {A E I : Type*}
    [Finite A] [DecidableEq A] [Fintype I]
    (T : I → Finset E) (c : E → A) (hc : ∀ i, Set.InjOn c (T i))
    (F : E → Finset A) (f s : ℕ) (hF : ∀ i e, e ∈ T i → (F e).card ≤ f)
    (hsmall : Fintype.card I * f ^ s < s.factorial) :
    ∃ p : Equiv.Perm A, ∀ i,
      ((T i).filter fun e ↦ p (c e) ∈ F e).card < s := by
  classical
  let := Fintype.ofFinite A
  let C : I → Finset A := fun i ↦ (T i).image c
  have hex : ∀ i (a : ↥(C i)), ∃ e, e ∈ T i ∧ c e = a.val := by
    intro i a
    exact mem_image.mp a.property
  choose pre hpre using hex
  let L : I → A → Finset A := fun i a ↦
    if ha : a ∈ C i then F (pre i ⟨a, ha⟩) else ∅
  have hL : ∀ i a, a ∈ C i → (L i a).card ≤ f := by
    intro i a ha
    simpa only [L, dif_pos ha] using hF i (pre i ⟨a, ha⟩) (hpre i ⟨a, ha⟩).1
  have hLc : ∀ i e, e ∈ T i → L i (c e) = F e := by
    intro i e he
    have ha : c e ∈ C i := mem_image_of_mem c he
    have hpre_eq : pre i ⟨c e, ha⟩ = e :=
      hc i (hpre i ⟨c e, ha⟩).1 he (hpre i ⟨c e, ha⟩).2
    simp only [L, dif_pos ha, hpre_eq]
  obtain ⟨p, hp⟩ := exists_permutation_few_hits C L f s hL hsmall
  refine ⟨p, ?_⟩
  intro i
  have himage : (((T i).filter fun e ↦ p (c e) ∈ F e).image c) =
      (C i).filter (fun a ↦ p a ∈ L i a) := by
    ext a
    constructor
    · intro ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      obtain ⟨he, hforbid⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_image_of_mem c he, (hLc i e he).symm ▸ hforbid⟩
    · intro ha
      obtain ⟨ha, hforbid⟩ := mem_filter.mp ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hLc i e he ▸ hforbid⟩, rfl⟩
  have hinj : Set.InjOn c ((T i).filter fun e ↦ p (c e) ∈ F e) :=
    (hc i).mono (filter_subset _ _)
  rw [← card_image_of_injOn hinj, himage]
  exact hp i
end Erdos19
end

section
namespace Erdos19
open Finset
private theorem exists_partial_coloring_avoiding {E A : Type*}
    [Fintype E] [Fintype A] [Nonempty A]
    (G : SimpleGraph E) [DecidableRel G.Adj] (F : E → Finset A)
    (hsize : ∀ e, (univ.filter (G.Adj e)).card + (F e).card < Fintype.card A)
    (S : Finset E) :
    ∃ c : E → A, (∀ e ∈ S, c e ∉ F e) ∧
      ∀ e ∈ S, ∀ f ∈ S, G.Adj e f → c e ≠ c f := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary A, by simp, by simp⟩
  | @insert e S heS ih =>
    obtain ⟨c, hcF, hc⟩ := ih
    let N := S.filter (G.Adj e)
    let used := N.image c ∪ F e
    have hused : used.card < Fintype.card A := by
      calc
        used.card ≤ (N.image c).card + (F e).card := card_union_le _ _
        _ ≤ N.card + (F e).card := Nat.add_le_add_right card_image_le _
        _ ≤ (univ.filter (G.Adj e)).card + (F e).card := by
          apply Nat.add_le_add_right
          apply card_le_card
          exact filter_subset_filter _ (subset_univ S)
        _ < Fintype.card A := hsize e
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card (show used.card < univ.card by
      simpa using hused)
    have haF : a ∉ F e := fun h ↦ ha (mem_union_right _ h)
    have hac : ∀ f ∈ S, G.Adj e f → a ≠ c f := by
      intro f hf hef heq
      apply ha
      exact mem_union_left _ (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, hef⟩, heq.symm⟩)
    refine ⟨Function.update c e a, ?_, ?_⟩
    · intro f hf
      by_cases hfe : f = e
      · simpa [hfe] using haF
      · have hfS : f ∈ S := (mem_insert.mp hf).resolve_left hfe
        simpa [Function.update_of_ne hfe] using hcF f hfS
    · intro f hf g hg hfg
      by_cases hfe : f = e
      · have hge : g ≠ e := fun h ↦ hfg.ne (hfe.trans h.symm)
        have hgS : g ∈ S := (mem_insert.mp hg).resolve_left hge
        have hadj : G.Adj e g := hfe ▸ hfg
        simpa [hfe, Function.update_of_ne hge] using hac g hgS hadj
      · have hfS : f ∈ S := (mem_insert.mp hf).resolve_left hfe
        by_cases hge : g = e
        · have hadj : G.Adj e f := hge ▸ hfg.symm
          simpa [hge, Function.update_of_ne hfe] using (hac f hfS hadj).symm
        · have hgS : g ∈ S := (mem_insert.mp hg).resolve_left hge
          simpa [Function.update_of_ne hfe, Function.update_of_ne hge] using
            hc f hfS g hgS hfg
theorem exists_coloring_avoiding_of_degree_add_forbidden_lt {E A : Type*}
    [Fintype E] [Fintype A] [Nonempty A]
    (G : SimpleGraph E) [DecidableRel G.Adj] (F : E → Finset A)
    (hsize : ∀ e, (univ.filter (G.Adj e)).card + (F e).card < Fintype.card A) :
    ∃ c : G.Coloring A, ∀ e, c e ∉ F e := by
  classical
  obtain ⟨c, hcF, hc⟩ := exists_partial_coloring_avoiding G F hsize univ
  refine ⟨SimpleGraph.Coloring.mk c (fun {e f} h ↦ hc e (mem_univ _) f (mem_univ _) h), ?_⟩
  exact fun e ↦ hcF e (mem_univ _)
end Erdos19
end

section
namespace Erdos19
theorem div_exp_pow_le_factorial (s : ℕ) :
    ((s : ℝ) / Real.exp 1) ^ s ≤ (s.factorial : ℝ) := by
  have hfact : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hexp : Real.exp (s : ℝ) = Real.exp 1 ^ s := by
    simpa only [mul_one] using Real.exp_nat_mul 1 s
  have h := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp (s : ℝ)
    (show (0 : ℝ) ≤ s by positivity) s)
  rw [hexp] at h
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos (Real.exp_pos 1) s)).mpr
  simpa only [mul_comm] using h
theorem twice_pow_lt_factorial {f s : ℕ} (hs : 0 < s) (hfs : 8 * f ≤ s) :
    (2 * f) ^ s < s.factorial := by
  by_cases hf : f = 0
  · simpa [hf, Nat.ne_of_gt hs] using Nat.factorial_pos s
  have hfpos : (0 : ℝ) < f := by exact_mod_cast Nat.pos_of_ne_zero hf
  have hfsR : (8 : ℝ) * f ≤ s := by exact_mod_cast hfs
  have hbase : (2 : ℝ) * f < (s : ℝ) / Real.exp 1 := by
    apply (lt_div_iff₀ (Real.exp_pos 1)).mpr
    have hmul := mul_lt_mul_of_pos_left Real.exp_one_lt_three
      (show (0 : ℝ) < 2 * f by positivity)
    nlinarith
  have hpow : ((2 : ℝ) * f) ^ s < (s.factorial : ℝ) :=
    (pow_lt_pow_left₀ hbase (by positivity) (Nat.ne_of_gt hs)).trans_le
      (div_exp_pow_le_factorial s)
  exact_mod_cast hpow
theorem square_le_two_pow {s : ℕ} (hs : 4 ≤ s) : s ^ 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc
      (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ]; omega
theorem mul_pow_lt_factorial_of_square_bound {m f s : ℕ}
    (hs : 4 ≤ s) (hm : m ≤ s ^ 2) (hf : 8 * f ≤ s) :
    m * f ^ s < s.factorial := by
  calc
    m * f ^ s ≤ 2 ^ s * f ^ s :=
      Nat.mul_le_mul_right _ (hm.trans (square_le_two_pow hs))
    _ = (2 * f) ^ s := (mul_pow _ _ _).symm
    _ < s.factorial := twice_pow_lt_factorial (by omega) hf
end Erdos19
end

section
namespace Erdos19
theorem buffer_capacity_room (n D b r L M s t : ℕ) (hs : 2 ≤ s) (ht : 0 < t)
    (hns : s ≤ n) (hDpos : 0 < D) (hDlow : n ≤ 2 * D) (hDhigh : D ≤ n)
    (hbuffer : n / t ≤ b) (hDM : D ≤ L * M)
    (hpool : 2 * r + (2 * r) * (2 * r * M) + 1 ≤ n / (16 * s * t)) :
    b * (D - n / s) / D + 2 * r + (2 * r) * ((2 * r) * D / L) <
      b - n / (16 * s * t) := by
  let q := n / (16 * s * t)
  let d := n / s
  let load := b * (D - d) / D
  have hspos : 0 < s := by omega
  have hdpos : 1 ≤ d := (Nat.le_div_iff_mul_le hspos).mpr (by simpa using hns)
  have hfloor := Nat.lt_mul_div_succ n hspos
  have hDscale : D ≤ 2 * s * d := by
    have hscale := Nat.mul_le_mul_left s (show d + 1 ≤ 2 * d by omega)
    change n < s * (d + 1) at hfloor
    nlinarith only [hDhigh, hfloor, hscale]
  have hdD : d ≤ D := by
    have hdscale := Nat.mul_le_mul_right d hs
    have hdiv : s * d ≤ n := Nat.mul_div_le n s
    omega
  have hbq : 4 * s * q ≤ b := by
    have h := scaled_floor_le_div n (16 * s) t ht
    change (16 * s) * q ≤ n / t at h
    nlinarith only [h, hbuffer]
  have hload : load + 2 * q ≤ b := by
    have hdiv : D * load ≤ b * (D - d) := Nat.mul_div_le (b * (D - d)) D
    have hscale := Nat.mul_le_mul_left (2 * q) hDscale
    have hbufferScale := Nat.mul_le_mul_right d hbq
    have hsum := Nat.sub_add_cancel hdD
    have hsumScale := congrArg (fun z ↦ b * z) hsum
    apply Nat.le_of_mul_le_mul_left (c := D) _ hDpos
    nlinarith only [hdiv, hscale, hbufferScale, hsumScale]
  have hdiv : (2 * r) * D / L ≤ 2 * r * M := by
    apply Nat.div_le_of_le_mul
    have h := Nat.mul_le_mul_left (2 * r) hDM
    nlinarith only [h]
  have hterm := Nat.mul_le_mul_left (2 * r) hdiv
  change 2 * r + (2 * r) * (2 * r * M) + 1 ≤ q at hpool
  change load + 2 * r + (2 * r) * ((2 * r) * D / L) < b - q
  omega
end Erdos19
end

section
namespace Erdos19
open Finset
theorem exists_distinguished_palette_index {C : Type*}
    (S : Finset C) (bad : C) (hbad : bad ∈ S) :
    ∃ p : ℕ, ∃ index : Unit ⊕ Fin p ↪ C,
      p + 1 = S.card ∧ index (Sum.inl ()) = bad ∧
      (∀ x, index x ∈ S) ∧ (∀ i, index (Sum.inr i) ≠ bad) ∧
      ∀ c ∈ S, ∃ x, index x = c := by
  classical
  let P := S.erase bad
  let p := Fintype.card P
  let e : P ≃ Fin p := Fintype.equivFin P
  let good : Fin p → C := fun i ↦ (e.symm i).1
  have hgood (i : Fin p) : good i ∈ S ∧ good i ≠ bad := by
    have h := mem_erase.mp (e.symm i).2
    exact ⟨h.2, h.1⟩
  have hgoodInj : Function.Injective good := by
    intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  let index : Unit ⊕ Fin p ↪ C :=
    { toFun := Sum.elim (fun _ ↦ bad) good
      inj' := by
        intro x y hxy
        rcases x with x | x <;> rcases y with y | y
        · exact congrArg Sum.inl (Subsingleton.elim _ _)
        · exact ((hgood y).2 hxy.symm).elim
        · exact ((hgood x).2 hxy).elim
        · exact congrArg Sum.inr (hgoodInj hxy) }
  have hp : p + 1 = S.card := by
    dsimp only [p]
    rw [Fintype.card_coe]
    exact card_erase_add_one hbad
  refine ⟨p, index, hp, rfl, ?_, fun i ↦ (hgood i).2, ?_⟩
  · intro x
    rcases x with x | x
    · exact hbad
    · exact (hgood x).1
  · intro c hc
    by_cases hcb : c = bad
    · exact ⟨Sum.inl (), hcb.symm⟩
    · let x : P := ⟨c, mem_erase.mpr ⟨hcb, hc⟩⟩
      refine ⟨Sum.inr (e x), ?_⟩
      change (e.symm (e x)).1 = c
      rw [e.symm_apply_apply]
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V : Type*} [Fintype V]
omit [Fintype V] in
theorem exists_matching_avoiding_with_independent_remainder [Finite V] (G : _root_.SimpleGraph V)
    (C : Set V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ Disjoint M.verts C ∧
      ∀ x y, x ∉ C → y ∉ C → x ∉ M.verts → y ∉ M.verts → ¬G.Adj x y := by
  classical
  let := Fintype.ofFinite V
  let Q : _root_.SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ x ∉ C ∧ y ∉ C
      symm := ⟨by intro x y h; exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨by intro x h; exact h.1.ne rfl⟩ }
  have hQG : Q ≤ G := fun _ _ h ↦ h.1
  obtain ⟨M, hM, _, hmax⟩ := exists_maximum_matching_covering Q ∅
    (fun u hu ↦ (Set.notMem_empty u hu).elim)
  refine ⟨liftSubgraph hQG M, hM, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro v hv hvC
    obtain ⟨w, hvw, _⟩ := hM hv
    exact (M.adj_sub hvw).2.1 hvC
  · intro x y hxC hyC hxM hyM hxy
    apply maximum_matching_unmatched_pairwise_not_adj M hM hmax hxM hyM hxy.ne
    exact ⟨hxy, hxC, hyC⟩
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
omit [Fintype V] in
theorem exists_buffered_matching_family [Finite V] (G used : _root_.SimpleGraph V)
    (U Y : Set V) (hUY : Disjoint U Y) (d load : ℕ)
    (hmissing : ∀ u ∈ U, (G.neighborSet u)ᶜ.ncard ≤ d)
    (hused : ∀ u ∈ U, (used.neighborSet u).ncard ≤ load) (m : ℕ) :
    ∀ C : Fin m → Set V, (∀ i, d + load + m ≤ (Y \ C i).ncard) →
    ∃ M : Fin m → G.Subgraph,
      (∀ i, (M i).IsMatching ∧ U \ C i ⊆ (M i).verts ∧
        (M i).verts ⊆ (U ∪ Y) \ C i ∧
        (M i).verts.ncard ≤ 2 * (U \ C i).ncard ∧ Disjoint used (M i).spanningCoe) ∧
      Pairwise fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe := by
  classical
  let := Fintype.ofFinite V
  induction m with
  | zero =>
    intro C _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro C hbuffer
    let C₀ : Fin m → Set V := fun i ↦ C i.castSucc
    obtain ⟨M, hM, hdis⟩ := ih C₀ (fun i ↦ by
      dsimp only [C₀]
      have := hbuffer i.castSucc
      omega)
    let P := ⨆ i : Fin m, (M i).spanningCoe
    let used' := used ⊔ P
    let A := U \ C (Fin.last m)
    let B := Y \ C (Fin.last m)
    have hPdegree (v : V) : (P.neighborSet v).ncard ≤ m := by
      rw [matching_family_degree G M (fun i ↦ (hM i).1) hdis v]
      calc
        _ ≤ ∑ _i : Fin m, 1 := by
          apply sum_le_sum
          intro i _
          split_ifs <;> omega
        _ = m := by simp
    have hload : ∀ u ∈ A, (used'.neighborSet u).ncard ≤ load + m := by
      intro u hu
      have hcard : (used'.neighborSet u).ncard ≤
          (used.neighborSet u).ncard + (P.neighborSet u).ncard := by
        change ((used ⊔ P).neighborSet u).ncard ≤ _
        rw [neighborSet_sup]
        exact Set.ncard_union_le _ _
      exact hcard.trans (Nat.add_le_add (hused u hu.1) (hPdegree u))
    have hmiss : ∀ u ∈ A, ((A ∪ B) \ G.neighborSet u).ncard ≤ d := by
      intro u hu
      exact (Set.ncard_le_ncard (show (A ∪ B) \ G.neighborSet u ⊆
        (G.neighborSet u)ᶜ from fun _ h ↦ h.2)).trans (hmissing u hu.1)
    have hAB : Disjoint A B := hUY.mono Set.sdiff_subset Set.sdiff_subset
    have hB : d + (load + m) ≤ B.ncard := by
      have h := hbuffer (Fin.last m)
      change d + load + (m + 1) ≤ B.ncard at h
      omega
    obtain ⟨N, hN, hAN, hNB, hNcard, hdisN, _⟩ :=
      exists_buffered_matching_repair G used' A B d (load + m) hAB hB hmiss hload
    have hNverts : N.verts ⊆ (U ∪ Y) \ C (Fin.last m) := by
      intro v hv
      rcases hNB hv with hv | hv
      · exact ⟨Or.inl hv.1, hv.2⟩
      · exact ⟨Or.inr hv.1, hv.2⟩
    have husedN : Disjoint used N.spanningCoe := hdisN.mono_left le_sup_left
    have hMN : ∀ i, Disjoint (M i).spanningCoe N.spanningCoe := by
      intro i
      exact hdisN.mono_left ((le_iSup (fun j ↦ (M j).spanningCoe) i).trans le_sup_right)
    refine ⟨Fin.snoc M N, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simpa only [Fin.snoc_last] using ⟨hN, hAN, hNverts, hNcard, husedN⟩
      | cast i =>
        simpa only [Fin.snoc_castSucc, C₀] using hM i
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (hij rfl).elim
        | cast j => simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (hMN j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hMN i
        | cast j =>
          simpa only [Fin.snoc_castSucc] using
            hdis (fun heq ↦ hij (congrArg Fin.castSucc heq))
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
omit [Fintype V] in
theorem exists_special_palette_initialization [Finite V] (H J : SetHypergraph V) (hJH : J ⊆ H)
    (hlarge : ∀ e : J, 3 ≤ e.1.ncard) (m : ℕ) (color : J.EdgeColoring (Fin m))
    (S : Finset (Fin m)) (bad : Fin m) (hbad : bad ∈ S)
    (R : _root_.SimpleGraph V) (U Y : Set V) (hUY : Disjoint U Y) (d : ℕ)
    (hmissing : ∀ u ∈ U, ((H.twoGraph \ R).neighborSet u)ᶜ.ncard ≤ d)
    (hbuffer : ∀ a ∈ S, a ≠ bad →
      d + S.card ≤ (Y \ J.coveredVertices {e | color e = a}).ncard) :
    ∃ J₀ : SetHypergraph V, ∃ c₀ : J₀.EdgeColoring (Fin m),
      J ⊆ J₀ ∧ J₀ ⊆ H ∧
      (∀ e : J, ∀ he : e.1 ∈ J₀, c₀ ⟨e.1, he⟩ = color e) ∧
      (∀ e : J₀, c₀ e ∉ S → e.1 ∈ J) ∧
      (∀ a, a ∉ S → J₀.coveredVertices {e | c₀ e = a} =
        J.coveredVertices {e | color e = a}) ∧
      (∀ a ∈ S, a ≠ bad → U ⊆ J₀.coveredVertices {e | c₀ e = a}) ∧
      (∀ v, ((J₀.twoGraph ⊓ R).neighborSet v).ncard ≤ 1) ∧
      ∃ Z : Set V, (∀ x ∈ Z, ∀ y ∈ Z, ¬H.twoGraph.Adj x y) ∧
        ∀ v, v ∉ Z → v ∈ J₀.coveredVertices {e | c₀ e = bad} := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨p, index, hp, hindexBad, hindexMem, hindexNe, hindexSurj⟩ :=
    exists_distinguished_palette_index S bad hbad
  let Cbad := J.coveredVertices {e | color e = bad}
  obtain ⟨Mbad, hMbad, hbadAvoid, hbadIndependent⟩ :=
    exists_matching_avoiding_with_independent_remainder H.twoGraph Cbad
  let G := H.twoGraph \ R
  let C : Fin p → Set V := fun i ↦ J.coveredVertices {e | color e = index (Sum.inr i)}
  have hbadLoad : ∀ u ∈ U, (Mbad.spanningCoe.neighborSet u).ncard ≤ 1 := by
    intro u _
    rw [matching_neighbor_ncard H.twoGraph Mbad hMbad]
    split_ifs <;> omega
  have hbuffer' : ∀ i, d + 1 + p ≤ (Y \ C i).ncard := by
    intro i
    have h := hbuffer (index (Sum.inr i)) (hindexMem _) (hindexNe i)
    change d + S.card ≤ (Y \ C i).ncard at h
    omega
  obtain ⟨M, hM, hdis⟩ := exists_buffered_matching_family G Mbad.spanningCoe U Y hUY
    d 1 hmissing hbadLoad p C hbuffer'
  have hGQ : G ≤ H.twoGraph := sdiff_le
  let family : Unit ⊕ Fin p → H.twoGraph.Subgraph :=
    Sum.elim (fun _ ↦ Mbad) (fun i ↦ liftSubgraph hGQ (M i))
  have hfamily : ∀ i, (family i).IsMatching := by
    intro i
    rcases i with i | i
    · exact hMbad
    · exact (hM i).1
  have hfamilyDis : Pairwise fun i j ↦ Disjoint (family i).spanningCoe (family j).spanningCoe := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j
    · exact (hij (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    · exact (hM j).2.2.2.2
    · exact (hM i).2.2.2.2.symm
    · exact hdis (fun h ↦ hij (congrArg Sum.inr h))
  have hnew : Disjoint J (matchingFamilyHypergraph family) := by
    apply Set.disjoint_left.mpr
    intro e heJ heM
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp heM
    have hsize := matchingEdges_size (family i) hi
    have hlargeE := hlarge ⟨e, heJ⟩
    change 3 ≤ e.ncard at hlargeE
    omega
  have havoid : ∀ i, Disjoint (J.coveredVertices {e | color e = index i}) (family i).verts := by
    intro i
    rcases i with i | i
    · have hi : i = () := Subsingleton.elim _ _
      subst i
      rw [hindexBad]
      exact hbadAvoid.symm
    · apply Set.disjoint_left.mpr
      intro v hvC hvM
      exact ((hM i).2.2.1 hvM).2 hvC
  obtain ⟨c₀, hagree, hcoverage, hold, hnewColors⟩ :=
    J.extend_coloring_by_indexed_matching_family family hfamily hfamilyDis hnew color index havoid
  let J₀ := J ∪ matchingFamilyHypergraph family
  have hJ₀H : J₀ ⊆ H := Set.union_subset hJH (matchingFamily_subset H family)
  have hnonSpecial : ∀ e : J₀, c₀ e ∉ S → e.1 ∈ J := by
    intro e he
    by_contra heJ
    have hmem := hnewColors ⟨e.1, e.2.resolve_left heJ⟩
    obtain ⟨i, hi⟩ := hmem
    exact he (hi ▸ hindexMem i)
  have hRgraph : J₀.twoGraph ⊓ R ≤ Mbad.spanningCoe := by
    intro x y hxy
    rcases hxy.1.2 with heJ | heM
    · have hsize := hlarge ⟨{x, y}, heJ⟩
      change 3 ≤ ({x, y} : Set V).ncard at hsize
      rw [Set.ncard_pair hxy.1.1] at hsize
      omega
    · obtain ⟨i, hi⟩ := (matchingFamily_pair_iff family x y).mp heM
      rcases i with i | i
      · exact hi
      · have hG : G.Adj x y := (M i).adj_sub hi
        exact (hG.2 hxy.2).elim
  refine ⟨J₀, c₀, Set.subset_union_left, hJ₀H, ?_, hnonSpecial, ?_, ?_, ?_, ?_⟩
  · intro e _
    exact hagree e
  · intro a ha
    apply Set.Subset.antisymm _ (hold a)
    intro v hv
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hea, hve⟩ := Set.mem_iUnion.mp he
    have heJ : e.1 ∈ J := hnonSpecial e
      (fun h ↦ ha ((show c₀ e = a from hea) ▸ h))
    exact Set.mem_iUnion.mpr ⟨⟨e.1, heJ⟩, Set.mem_iUnion.mpr
      ⟨(hagree ⟨e.1, heJ⟩).symm.trans hea, hve⟩⟩
  · intro a ha hne
    obtain ⟨i, hi⟩ := hindexSurj a ha
    rcases i with i | i
    · have hiUnit : i = () := Subsingleton.elim _ _
      subst i
      exact (hne (hi.symm.trans hindexBad)).elim
    · intro v hv
      rw [← hi, hcoverage (Sum.inr i)]
      by_cases hvC : v ∈ C i
      · exact Or.inl hvC
      · exact Or.inr ((hM i).2.1 ⟨hv, hvC⟩)
  · intro v
    have hcard := Set.ncard_le_ncard (show (J₀.twoGraph ⊓ R).neighborSet v ⊆
      Mbad.spanningCoe.neighborSet v from fun _ h ↦ hRgraph h)
    have hone : (Mbad.spanningCoe.neighborSet v).ncard ≤ 1 := by
      rw [matching_neighbor_ncard H.twoGraph Mbad hMbad]
      split_ifs <;> omega
    exact hcard.trans hone
  · let Z := (Cbad ∪ Mbad.verts)ᶜ
    refine ⟨Z, ?_, ?_⟩
    · intro x hx y hy
      exact hbadIndependent x y (fun h ↦ hx (Or.inl h)) (fun h ↦ hy (Or.inl h))
        (fun h ↦ hx (Or.inr h)) (fun h ↦ hy (Or.inr h))
    · intro v hv
      have hmem : v ∈ Cbad ∪ Mbad.verts := by
        by_contra h
        exact hv h
      have h := hcoverage (Sum.inl ())
      rw [hindexBad] at h
      rw [h]
      exact hmem
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
variable {V C : Type*} [Fintype V]
omit [Fintype V] in
theorem coveredVertices_eq_of_singleton_family [Finite V] (H : SetHypergraph V)
    (S : Set H) (hS : S.ncard ≤ 1) (e : H) (he : e ∈ S) :
    H.coveredVertices S = e.1 := by
  classical
  let := Fintype.ofFinite V
  ext v
  constructor
  · intro hv
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hfS, hvf⟩ := Set.mem_iUnion.mp hf
    exact ((Set.ncard_le_one_iff_subsingleton.mp hS) hfS he) ▸ hvf
  · intro hv
    exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he, hv⟩⟩
omit [Fintype V] in
theorem exists_singleton_class_of_large_trace [Finite V] (H : SetHypergraph V)
    (c : H → C) (A : ℕ) (hbounded : H.IsCoverBoundedColoring c A)
    (Y : Set V) (hA : 2 * A ≤ Y.ncard + 1) (a : C)
    (ha : Y.ncard + 1 < 2 * (Y ∩ H.coveredVertices {e | c e = a}).ncard) :
    ∃ e : H, c e = a ∧ H.coveredVertices {f | c f = a} = e.1 := by
  classical
  let := Fintype.ofFinite V
  have hsmall : ({e : H | c e = a} : Set H).ncard ≤ 1 := by
    rcases hbounded a with hs | hc
    · exact hs
    · have htrace := (Set.ncard_le_ncard
        (show Y ∩ H.coveredVertices {e | c e = a} ⊆ H.coveredVertices {e | c e = a}
          from Set.inter_subset_right)).trans hc
      omega
  have hpos : 0 < (Y ∩ H.coveredVertices {e | c e = a}).ncard := by omega
  obtain ⟨v, _, hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
  obtain ⟨hea, _⟩ := Set.mem_iUnion.mp he
  exact ⟨e, hea, H.coveredVertices_eq_of_singleton_family _ hsmall e hea⟩
omit [Fintype V] in
theorem linear_edge_trace_sum_le [Finite V] (H : SetHypergraph V) (hlinear : H.IsLinear)
    (Y : Set V) (e f : H) (hef : e ≠ f) :
    (Y ∩ e.1).ncard + (Y ∩ f.1).ncard ≤ Y.ncard + 1 := by
  classical
  let := Fintype.ofFinite V
  have hsub : (Y ∩ e.1) ∪ (Y ∩ f.1) ⊆ Y := Set.union_subset
    Set.inter_subset_left Set.inter_subset_left
  have hinter : ((Y ∩ e.1) ∩ (Y ∩ f.1)).Subsingleton := by
    intro v hv w hw
    exact hlinear e.2 f.2 (fun h ↦ hef (Subtype.ext h))
      ⟨hv.1.2, hv.2.2⟩ ⟨hw.1.2, hw.2.2⟩
  have hcard := Set.ncard_union_add_ncard_inter (Y ∩ e.1) (Y ∩ f.1)
  have hunion := Set.ncard_le_ncard hsub
  have hi := Set.ncard_le_one_iff_subsingleton.mpr hinter
  omega
omit [Fintype V] in
theorem large_trace_colors_subsingleton [Finite V] (H : SetHypergraph V) (hlinear : H.IsLinear)
    (c : H → C) (A : ℕ) (hbounded : H.IsCoverBoundedColoring c A)
    (Y : Set V) (hA : 2 * A ≤ Y.ncard + 1) :
    ({a : C | Y.ncard + 1 <
      2 * (Y ∩ H.coveredVertices {e | c e = a}).ncard} : Set C).Subsingleton := by
  classical
  let := Fintype.ofFinite V
  intro a ha b hb
  obtain ⟨e, hea, heCover⟩ := H.exists_singleton_class_of_large_trace c A hbounded Y hA a ha
  obtain ⟨f, hfb, hfCover⟩ := H.exists_singleton_class_of_large_trace c A hbounded Y hA b hb
  by_contra hab
  have hef : e ≠ f := fun h ↦ hab (hea.symm.trans ((congrArg c h).trans hfb))
  have hsum := H.linear_edge_trace_sum_le hlinear Y e f hef
  change Y.ncard + 1 < 2 * (Y ∩ H.coveredVertices {e | c e = a}).ncard at ha
  change Y.ncard + 1 < 2 * (Y ∩ H.coveredVertices {e | c e = b}).ncard at hb
  rw [heCover] at ha
  rw [hfCover] at hb
  omega
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
variable {V C : Type*} [Fintype V]
omit [Fintype V] in
theorem buffer_lower_of_small_trace [Finite V] (Y T : Set V) (d : ℕ)
    (hY : 2 * d + 1 ≤ Y.ncard) (htrace : 2 * (Y ∩ T).ncard ≤ Y.ncard + 1) :
    d ≤ (Y \ T).ncard := by
  classical
  let := Fintype.ofFinite V
  have hcount := Set.ncard_inter_add_ncard_sdiff_eq_ncard Y T
  omega
omit [Fintype V] in
theorem exists_exceptional_color_with_buffer [Finite V] (J : SetHypergraph V) (hlinear : J.IsLinear)
    (color : J → C) (A : ℕ) (hbounded : J.IsCoverBoundedColoring color A)
    (Y : Set V) (hA : 2 * A ≤ Y.ncard + 1) (S : Finset C) (hS : S.Nonempty)
    (d : ℕ) (hY : 2 * (d + S.card) + 1 ≤ Y.ncard) :
    ∃ bad ∈ S, ∀ a ∈ S, a ≠ bad →
      d + S.card ≤ (Y \ J.coveredVertices {e | color e = a}).ncard := by
  classical
  let := Fintype.ofFinite V
  let exceptional : Set C := {a | Y.ncard + 1 <
    2 * (Y ∩ J.coveredVertices {e | color e = a}).ncard}
  have hsingleton : exceptional.Subsingleton :=
    J.large_trace_colors_subsingleton hlinear color A hbounded Y hA
  by_cases hex : ∃ a ∈ S, a ∈ exceptional
  · obtain ⟨bad, hbadS, hbad⟩ := hex
    refine ⟨bad, hbadS, ?_⟩
    intro a _ hne
    have hnot : a ∉ exceptional := fun h ↦ hne (hsingleton h hbad)
    have htrace : 2 * (Y ∩ J.coveredVertices {e | color e = a}).ncard ≤ Y.ncard + 1 :=
      Nat.le_of_not_gt hnot
    exact buffer_lower_of_small_trace Y _ (d + S.card) hY htrace
  · obtain ⟨bad, hbad⟩ := hS
    refine ⟨bad, hbad, ?_⟩
    intro a ha _
    have hnot : a ∉ exceptional := fun h ↦ hex ⟨a, ha, h⟩
    have htrace : 2 * (Y ∩ J.coveredVertices {e | color e = a}).ncard ≤ Y.ncard + 1 :=
      Nat.le_of_not_gt hnot
    exact buffer_lower_of_small_trace Y _ (d + S.card) hY htrace
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
variable {V P : Type*}
def rankAtLeast (H : SetHypergraph V) (R : ℕ) : SetHypergraph V :=
  {e | e ∈ H ∧ R ≤ e.ncard}
theorem rankAtLeast_linear (H : SetHypergraph V) (hlinear : H.IsLinear) (R : ℕ) :
    (H.rankAtLeast R).IsLinear :=
  fun {_e} he {_f} hf hne ↦ hlinear he.1 hf.1 hne
def HasControlledMediumPalette (H : SetHypergraph V) (color : H.EdgeColoring P)
    (palette : Finset P) (R A B : ℕ) : Prop :=
  (∀ e : H, e.1.ncard < R → color.color e ∈ palette) ∧
  (∀ a ∈ palette, (H.coveredVertices {e | color.color e = a}).ncard ≤ B) ∧
  (∀ a, a ∉ palette → ({e : H | color.color e = a} : Set H).ncard ≤ 1 ∨
    (H.coveredVertices {e | color.color e = a}).ncard ≤ A)
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
open scoped Classical
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
noncomputable def largeCoverageColors (H : SetHypergraph V) (c : H → C) (A : ℕ) : Finset C :=
  univ.filter fun a ↦ A < (H.coveredVertices {e | c e = a}).ncard
omit [DecidableEq C] [Fintype C] [Fintype V] in
theorem exists_singleton_edge_of_large_coverage [Finite V] (H : SetHypergraph V) (c : H → C)
    (A : ℕ) (hbounded : H.IsCoverBoundedColoring c A) (a : C)
    (ha : A < (H.coveredVertices {e | c e = a}).ncard) :
    ∃ e : H, c e = a ∧ A < e.1.ncard ∧ H.coveredVertices {f | c f = a} = e.1 := by
  classical
  let := Fintype.ofFinite V
  have hsmall : ({e : H | c e = a} : Set H).ncard ≤ 1 :=
    (hbounded a).resolve_right (Nat.not_le.mpr ha)
  obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show
    0 < (H.coveredVertices {e | c e = a}).ncard by omega)
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
  obtain ⟨hea, _⟩ := Set.mem_iUnion.mp he
  have hcover := H.coveredVertices_eq_of_singleton_family _ hsmall e hea
  exact ⟨e, hea, by simpa only [hcover] using ha, hcover⟩
omit [DecidableEq C] in
theorem largeCoverageColors_pair_budget (H : SetHypergraph V) (hlinear : H.IsLinear)
    (c : H → C) (A : ℕ) (hbounded : H.IsCoverBoundedColoring c A) :
    (H.largeCoverageColors c A).card * A * (A + 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  let T := H.largeCoverageColors c A
  have hex (a : T) := H.exists_singleton_edge_of_large_coverage c A hbounded a.1
    (mem_filter.mp a.2).2
  choose edge hedge hsize hcover using hex
  have hinj : Function.Injective edge := by
    intro a b hab
    apply Subtype.ext
    exact (hedge a).symm.trans ((congrArg c hab).trans (hedge b))
  let incl : T ↪ H := ⟨edge, hinj⟩
  have hweight (a : T) : A * (A + 1) ≤ (edge a).1.ncard * ((edge a).1.ncard - 1) := by
    have h1 : A + 1 ≤ (edge a).1.ncard := hsize a
    have h2 : A ≤ (edge a).1.ncard - 1 := by omega
    simpa only [Nat.mul_comm A (A + 1)] using Nat.mul_le_mul h1 h2
  calc
    _ = ∑ _a : T, A * (A + 1) := by simp [T, Nat.mul_assoc]
    _ ≤ ∑ a : T, (edge a).1.ncard * ((edge a).1.ncard - 1) :=
      sum_le_sum (fun a _ ↦ hweight a)
    _ = ∑ e ∈ univ.map incl, e.1.ncard * (e.1.ncard - 1) := by rw [sum_map]; rfl
    _ ≤ ∑ e : H, e.1.ncard * (e.1.ncard - 1) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := H.sum_ncard_mul_sub_one_le hlinear
omit [DecidableEq C] in
theorem largeCoverageColors_card_le_constant (n w : ℕ) (hw : 0 < w) (hn : w ≤ n)
    (H : SetHypergraph (Fin n)) (hlinear : H.IsLinear) (c : H → C)
    (hbounded : H.IsCoverBoundedColoring c (n / w)) :
    (H.largeCoverageColors c (n / w)).card ≤ 4 * w ^ 2 := by
  classical
  let A := n / w
  have hA : 0 < A := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hn)
  have hfloor := Nat.lt_mul_div_succ n hw
  have hnscale : n ≤ 2 * w * A := by
    have hscale := Nat.mul_le_mul_left w (show A + 1 ≤ 2 * A by omega)
    change n < w * (A + 1) at hfloor
    nlinarith only [hfloor, hscale]
  have hbudget := H.largeCoverageColors_pair_budget hlinear c A hbounded
  simp only [Fintype.card_fin] at hbudget
  have hnsub := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hsquare := Nat.mul_self_le_mul_self hnscale
  have hweight : (H.largeCoverageColors c A).card * A ^ 2 ≤
      (H.largeCoverageColors c A).card * A * (A + 1) := by
    have h := Nat.mul_le_mul_left ((H.largeCoverageColors c A).card * A)
      (Nat.le_succ A)
    nlinarith only [h]
  apply Nat.le_of_mul_le_mul_left (c := A ^ 2) _ (pow_pos hA 2)
  nlinarith only [hweight, hbudget, hnsub, hsquare]
end Erdos19.SetHypergraph
end

section
namespace Erdos19
theorem mul_floor_le_div_of_den_le (n a c d : ℕ) (hd : 0 < d) (hden : c * d ≤ a) :
    c * (n / a) ≤ n / d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  have h := Nat.mul_le_mul_right (n / a) hden
  have hf := Nat.mul_div_le n a
  nlinarith only [h, hf]
theorem saving_special_count_bound (n s B C h : ℕ) (hs : 0 < s)
    (hB : 2048 * s ≤ B) (hn : 2048 * s * C ≤ n) (hh : h ≤ n / B + C) :
    h ≤ n / (1024 * s) := by
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 1024 * s)).mpr
  have hfloor := Nat.mul_div_le n B
  have hden := Nat.mul_le_mul_right (n / B) hB
  have hscale := Nat.mul_le_mul_left (2048 * s) hh
  nlinarith only [hfloor, hden, hscale, hn]
structure SavingNumericalBounds (n s k t w H L h : ℕ) : Prop where
  degreeError : 2 ≤ n / L
  freshPositive : 8 * (n / L) < n / k
  paletteRoom : 2 * (h + n / k) ≤ n
  specialSmall : 4 * h ≤ n / (32 * s)
  bufferDegreeRoom : 4 * (h + n / (1024 * s)) ≤ n / (4 * s)
  highSubset : n / H ≤ n / (32 * s)
  highLowDisjoint : n / (32 * s) < n / (4 * s)
  initialMissing : n / (32 * s) + n / k + n / L ≤ n / (16 * s)
  finalDegreeRoom : 9 * k * (n / L) + k ≤ n / H
  repairBuffer : n / w + 2 * (n / H) + 9 * (n / L) + 1 ≤ n / (16 * (1024 * s) * t)
  traceRoom : 2 * (n / w) ≤ n / (4 * s) + 1
  specialBuffer : 2 * (n / (16 * s) + h) + 1 ≤ n / (4 * s)
  blockRoom : k * (n / t + n / L) ≤ n / (4 * s)
theorem saving_numerical_bounds (n s k t w H L h : ℕ) (hs : 0 < s) (ht : 0 < t)
    (hk : 128 * s ≤ k) (htk : 8 * s * k ≤ t)
    (hw : 8 * (16 * (1024 * s) * t) ≤ w)
    (hH : 256 * (16 * (1024 * s) * t) ≤ H)
    (hL : 100 * k * H ≤ L) (htL : t ≤ L)
    (hn : max (2 * L) (max H (32 * s)) ≤ n)
    (hh : h ≤ n / (1024 * s)) : SavingNumericalBounds n s k t w H L h := by
  have hkpos : 0 < k := by omega
  have hsbuf : 0 < 16 * (1024 * s) * t := by positivity
  have hHpos : 0 < H := by omega
  have hLpos : 0 < L := by have := Nat.mul_pos hkpos hHpos; nlinarith only [hL, this]
  have hH32 : 32 * s ≤ H := by
    have ht1 : 1 ≤ t := ht
    have hprod := Nat.mul_le_mul_left (16 * (1024 * s)) ht1
    nlinarith only [hH, hprod]
  have hkL : k ≤ L := by
    have hprod := Nat.mul_le_mul_left k (show 1 ≤ 100 * H by omega)
    nlinarith only [hL, hprod]
  have he : 2 ≤ n / L := (Nat.le_div_iff_mul_le hLpos).mpr (by omega)
  have hd₀ : 1 ≤ n / (32 * s) :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 32 * s)).mpr (by omega)
  have hdelta : 1 ≤ n / H := (Nat.le_div_iff_mul_le hHpos).mpr (by omega)
  have hfScale : 16 * (n / L) ≤ n / k :=
    mul_floor_le_div_of_den_le n L 16 k hkpos (by
      have hp := Nat.mul_le_mul_left k (show 16 ≤ 100 * H by omega)
      nlinarith only [hL, hp])
  have hh4 : 4 * h ≤ n := by
    have hfloor := Nat.mul_div_le n (1024 * s)
    have hscale := Nat.mul_le_mul_left (1024 * s) hh
    have hsmall := Nat.mul_le_mul_right h (show 4 ≤ 1024 * s by omega)
    omega
  have hf4 : 4 * (n / k) ≤ n := by
    have hf := Nat.mul_div_le n k
    have hk4 := Nat.mul_le_mul_right (n / k) (show 4 ≤ k by omega)
    omega
  have hhSmall := mul_floor_le_div_of_den_le n (1024 * s) 4 (32 * s)
    (by positivity) (by omega)
  have hySlack := mul_floor_le_div_of_den_le n (1024 * s) 8 (4 * s)
    (by positivity) (by omega)
  have hd₀Scale := mul_floor_le_div_of_den_le n (32 * s) 8 (4 * s)
    (by positivity) (by omega)
  have hfInitial := mul_floor_le_div_of_den_le n k 4 (32 * s)
    (by positivity) (by omega)
  have heF : n / L ≤ n / k := Nat.div_le_div_left hkL hkpos
  have hd₀Initial := mul_floor_le_div_of_den_le n (32 * s) 2 (16 * s)
    (by positivity) (by omega)
  have hfinal := mul_floor_le_div_of_den_le n L (100 * k) H hHpos hL
  have heDelta := mul_floor_le_div_of_den_le n L 9 H hHpos (by
    have hp := Nat.mul_le_mul_right H (show 9 ≤ 100 * k by omega)
    exact hp.trans hL)
  have hA := mul_floor_le_div_of_den_le n w 8 (16 * (1024 * s) * t) hsbuf hw
  have hdeltaBuf := mul_floor_le_div_of_den_le n H 256 (16 * (1024 * s) * t) hsbuf hH
  have htrace := mul_floor_le_div_of_den_le n w 2 (4 * s) (by positivity) (by
    have hp := Nat.mul_le_mul_left (16 * (1024 * s)) (show 1 ≤ t from ht)
    nlinarith only [hw, hp])
  have hdInit := mul_floor_le_div_of_den_le n (16 * s) 4 (4 * s)
    (by positivity) (by omega)
  have hhInit := mul_floor_le_div_of_den_le n (1024 * s) 2 (16 * s)
    (by positivity) (by omega)
  have hblock := mul_floor_le_div_of_den_le n t (2 * k) (4 * s)
    (by positivity) (by nlinarith only [htk])
  have heT : n / L ≤ n / t := Nat.div_le_div_left htL ht
  have heTscale := Nat.mul_le_mul_left k heT
  refine ⟨he, by omega, by omega, by omega, by omega,
    Nat.div_le_div_left hH32 (by positivity), by omega, by omega, ?_, by omega,
    by omega, by omega, ?_⟩
  · have hke := Nat.mul_le_mul_left k (show 1 ≤ n / L by omega)
    nlinarith only [hfinal, hke]
  · nlinarith only [hblock, heTscale]
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open Finset
open scoped Classical
theorem exists_lifted_controlled_saving_palette (n w B m R : ℕ)
    (hw : 0 < w) (hB : 0 < B) (hnw : w ≤ n) (hnB : B ≤ n)
    (H : SetHypergraph (Fin n)) (hlinear : H.IsLinear)
    (color : H.EdgeColoring (Fin (n - n / B)))
    (palette : Finset (Fin (n - n / B))) (hcard : palette.card = n / B)
    (hcontrol : H.HasControlledMediumPalette color palette R (16 * (n / (16 * w))) (n / w))
    (hm : n - n / B ≤ m) :
    ∃ c : H.EdgeColoring (Fin m), ∃ S : Finset (Fin m), S.Nonempty ∧
      S.card ≤ n / B + 4 * w ^ 2 ∧ H.IsCoverBoundedColoring c (n / w) ∧
      (∀ a, a ∉ S → (H.coveredVertices {e | c e = a}).ncard ≤ n / w) ∧
      ∀ e : H, c e ∉ S → R ≤ e.1.ncard := by
  classical
  have h16 : 16 * (n / (16 * w)) ≤ n / w :=
    mul_floor_le_div_of_den_le n (16 * w) 16 w hw le_rfl
  have hbounded : H.IsCoverBoundedColoring color (n / w) := by
    intro a
    by_cases ha : a ∈ palette
    · exact Or.inr (hcontrol.2.1 a ha)
    · rcases hcontrol.2.2 a ha with hsingle | hsmall
      · exact Or.inl hsingle
      · exact Or.inr (hsmall.trans h16)
  let j : Fin (n - n / B) ↪ Fin m :=
    ⟨Fin.castLE hm, fun _ _ h ↦ Fin.ext (congrArg (fun z : Fin m ↦ z.val) h)⟩
  let c := color.mapEmbedding j
  have hbounded' : H.IsCoverBoundedColoring c (n / w) := hbounded.mapEmbedding color _ j
  let P := palette.map j
  let S := P ∪ H.largeCoverageColors c (n / w)
  have hpos : 0 < palette.card := by
    rw [hcard]
    exact (Nat.le_div_iff_mul_le hB).mpr (by simpa using hnB)
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    exact ⟨j a, mem_union_left _ (mem_map.mpr ⟨a, ha, rfl⟩)⟩
  have hsize : S.card ≤ n / B + 4 * w ^ 2 := by
    have hsum := card_union_le P (H.largeCoverageColors c (n / w))
    have hheavy := H.largeCoverageColors_card_le_constant n w hw hnw hlinear c hbounded'
    have hP : P.card = n / B := by simpa only [P, card_map] using hcard
    dsimp only [S]
    omega
  refine ⟨c, S, hS, hsize, hbounded', ?_, ?_⟩
  · intro a ha
    by_contra h
    exact ha (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
  · intro e he
    by_contra h
    have hmem := hcontrol.1 e (Nat.lt_of_not_ge h)
    apply he
    exact mem_union_left _ (mem_map.mpr ⟨color e, hmem, rfl⟩)
end Erdos19.SetHypergraph
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem balanced_real_to_integer_bounds (n k L a b : ℕ) (hk : 0 < k) (hL : 0 < L)
    (hn : L ≤ n) (hbal : |(a : ℝ) - (b : ℝ) / k| < (1 / (100 * (L : ℝ))) * n) :
    b ≤ k * (a + n / L) ∧ k * a ≤ b + k * (n / L) := by
  have hepos : 1 ≤ n / L := (Nat.le_div_iff_mul_le hL).mpr (by simpa using hn)
  have hfloor := Nat.lt_mul_div_succ n hL
  have hscale := Nat.mul_le_mul_left L (show n / L + 1 ≤ 2 * (n / L) by omega)
  have hnscale : n ≤ 2 * L * (n / L) := by nlinarith only [hfloor, hscale]
  have hnR : (n : ℝ) ≤ 2 * L * (n / L : ℕ) := by exact_mod_cast hnscale
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have herror : (1 / (100 * (L : ℝ))) * n ≤ (n / L : ℕ) := by
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 100 * L)).mpr
    have hnonneg : (0 : ℝ) ≤ (n / L : ℕ) := Nat.cast_nonneg _
    nlinarith only [hnR, mul_nonneg hLr.le hnonneg]
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hbal
  have hl : (b : ℝ) / k ≤ a + (n / L : ℕ) := by linarith only [hlo, herror]
  have hu : (a : ℝ) - (n / L : ℕ) ≤ (b : ℝ) / k := by linarith only [hhi, herror]
  have hl' := (div_le_iff₀ hkr).mp hl
  have hu' := (le_div_iff₀ hkr).mp hu
  constructor
  · exact_mod_cast (show (b : ℝ) ≤ k * (a + (n / L : ℕ)) by nlinarith only [hl'])
  · exact_mod_cast (show (k : ℝ) * a ≤ b + k * (n / L : ℕ) by nlinarith only [hu'])
theorem eventually_exists_integer_block_reservoir (k L : ℕ) (hk : 0 < k) (hL : 0 < L) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : _root_.SimpleGraph (Fin n),
      ∀ Y : Set (Fin n), ∃ z : Fin n → Fin k,
        (∀ v, (G.neighborSet v).ncard ≤
          k * (((insideBlocks G z).neighborSet v).ncard + n / L)) ∧
        (∀ v, k * ((insideBlocks G z).neighborSet v).ncard ≤
          (G.neighborSet v).ncard + k * (n / L)) ∧
        ∀ a, Y.ncard ≤ k * ((Y.toFinset.filter fun v ↦ z v = a).card + n / L) := by
  classical
  obtain ⟨N, hN⟩ := eventually_exists_balanced_block_reservoir k hk
    (1 / (100 * (L : ℝ))) (by positivity)
  refine ⟨max N L, ?_⟩
  intro n hn G Y
  have hnL : L ≤ n := (le_max_right _ _).trans hn
  obtain ⟨z, _, hdegree, hY⟩ := hN n ((le_max_left _ _).trans hn) G Y.toFinset
  refine ⟨z, ?_, ?_, ?_⟩
  · intro v
    exact (balanced_real_to_integer_bounds n k L _ _ hk hL hnL (hdegree v)).1
  · intro v
    exact (balanced_real_to_integer_bounds n k L _ _ hk hL hnL (hdegree v)).2
  · intro a
    have h := (balanced_real_to_integer_bounds n k L _ _ hk hL hnL (hY a)).1
    simpa only [← Set.ncard_eq_toFinset_card'] using h
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open Finset
variable {X : Type*} [Fintype X]
noncomputable def missingOrderedPairs (H : SetHypergraph X) : Finset (X × X) := by
  classical
  exact univ.filter fun p ↦ p.1 ≠ p.2 ∧ ¬H.twoGraph.Adj p.1 p.2
end Erdos19.SetHypergraph
end

section
namespace Erdos19
open Finset
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V T : Type*} (G : _root_.SimpleGraph V) (left right : T → V)
  (hadj : ∀ i, G.Adj (left i) (right i))
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
variable {V J : Type*} (X : Set V) (active : X → Finset J)
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V : Type*} [Fintype V]
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
inductive IsMatchingPacking (G : _root_.SimpleGraph V) (A : ℕ → Set V) :
    ℕ → _root_.SimpleGraph V → Prop
  | nil : IsMatchingPacking G A 0 ⊥
  | snoc {i : ℕ} {U : _root_.SimpleGraph V} (previous : IsMatchingPacking G A i U)
      (M : G.Subgraph) (matching : M.IsMatching) (covers : M.verts = A i)
      (disjoint : Disjoint U M.spanningCoe) :
      IsMatchingPacking G A (i + 1) (U ⊔ M.spanningCoe)
namespace IsMatchingPacking
variable {G U : _root_.SimpleGraph V} {A : ℕ → Set V} {i : ℕ}
end IsMatchingPacking
end Erdos19
end

section
namespace Erdos19
end Erdos19
end

section
namespace Erdos19
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
end Erdos19
end

section
namespace Erdos19
end Erdos19
end

section
namespace Erdos19
open Finset
end Erdos19
end

section
namespace Erdos19
open Finset
end Erdos19
end

section
namespace Erdos19
end Erdos19
end

section
namespace Erdos19
open Finset
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open Finset
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V I : Type*} (G : _root_.SimpleGraph V) (X : Set V)
end Erdos19
end

section
namespace Erdos19
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
variable {V I : Type*} (X : Set V) (active : X → Finset I)
end Erdos19
end

section
namespace Erdos19
open scoped Classical
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
def degreeOutliers {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) (a : ℕ) : Set V :=
  {v | (G.neighborSet v).ncard + a < Fintype.card V}
namespace SetHypergraph
theorem sum_twoGraph_nonneighbors (n : ℕ) (H : SetHypergraph (Fin n)) :
    (∑ v : Fin n, (H.twoGraph.neighborSet v)ᶜ.ncard) = H.missingOrderedPairs.card + n := by
  classical
  have hper (p : Fin n × Fin n) : (if ¬H.twoGraph.Adj p.1 p.2 then 1 else 0 : ℕ) =
      (if p.1 ≠ p.2 ∧ ¬H.twoGraph.Adj p.1 p.2 then 1 else 0) +
        (if p.1 = p.2 then 1 else 0) := by
    by_cases heq : p.1 = p.2
    · simp [heq]
    · simp [heq]
  calc
    (∑ v : Fin n, (H.twoGraph.neighborSet v)ᶜ.ncard) =
        ∑ v : Fin n, ∑ w : Fin n, if ¬H.twoGraph.Adj v w then 1 else 0 := by
      simp only [ncard_eq_sum_indicator, Set.mem_compl_iff, mem_neighborSet]
    _ = ∑ p : Fin n × Fin n, if ¬H.twoGraph.Adj p.1 p.2 then 1 else 0 := by
      rw [Fintype.sum_prod_type]
    _ = (∑ p : Fin n × Fin n, if p.1 ≠ p.2 ∧ ¬H.twoGraph.Adj p.1 p.2 then 1 else 0) +
        ∑ p : Fin n × Fin n, if p.1 = p.2 then 1 else 0 := by
      simp only [hper, sum_add_distrib]
    _ = H.missingOrderedPairs.card + n := by
      have hdiag : (∑ p : Fin n × Fin n, if p.1 = p.2 then 1 else 0 : ℕ) = n := by
        rw [Fintype.sum_prod_type]
        simp
      rw [hdiag]
      simp [missingOrderedPairs]
end SetHypergraph
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem sum_nonneighbors_le_outliers_bound {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (d : ℕ) :
    (∑ v : V, (G.neighborSet v)ᶜ.ncard) ≤
      (degreeOutliers G d).ncard * Fintype.card V + Fintype.card V * d := by
  have hlocal (v : V) : (G.neighborSet v)ᶜ.ncard ≤
      (if v ∈ degreeOutliers G d then Fintype.card V else 0) + d := by
    by_cases hv : v ∈ degreeOutliers G d
    · rw [if_pos hv]
      have h := Set.ncard_le_ncard (Set.subset_univ (G.neighborSet v)ᶜ)
      simp only [Set.ncard_univ, Nat.card_eq_fintype_card] at h
      omega
    · rw [if_neg hv]
      have hdegree : Fintype.card V ≤ (G.neighborSet v).ncard + d := Nat.le_of_not_lt hv
      have hsum := Set.ncard_add_ncard_compl (G.neighborSet v)
      rw [Nat.card_eq_fintype_card] at hsum
      omega
  have hcount : (∑ v : V, if v ∈ degreeOutliers G d then Fintype.card V else 0) =
      (degreeOutliers G d).ncard * Fintype.card V := by
    rw [ncard_eq_sum_indicator, sum_mul]
    apply sum_congr rfl
    intro v _
    split_ifs <;> simp
  calc
    _ ≤ ∑ v : V, ((if v ∈ degreeOutliers G d then Fintype.card V else 0) + d) :=
      sum_le_sum (fun v _ ↦ hlocal v)
    _ = _ := by rw [sum_add_distrib, hcount]; simp
namespace SetHypergraph
theorem low_degree_buffer_card_lower (n s : ℕ) (hn : 0 < n)
    (H : SetHypergraph (Fin n)) (hmissing : n ^ 2 ≤ s * H.missingOrderedPairs.card) :
    n / (4 * s) ≤ (degreeOutliers H.twoGraph (n / (4 * s))).ncard := by
  let q := n / (4 * s)
  let y := (degreeOutliers H.twoGraph q).ncard
  have hsum := sum_nonneighbors_le_outliers_bound H.twoGraph q
  rw [H.sum_twoGraph_nonneighbors n, Fintype.card_fin] at hsum
  change H.missingOrderedPairs.card + n ≤ y * n + n * q at hsum
  change q ≤ y
  by_contra hnot
  have hy : y ≤ q := by omega
  have hytimes := Nat.mul_le_mul_right n hy
  have hbound : H.missingOrderedPairs.card + n ≤ 2 * n * q := by
    nlinarith only [hsum, hytimes]
  have hscale := Nat.mul_le_mul_left s hbound
  have hfloor : (4 * s) * q ≤ n := Nat.mul_div_le n (4 * s)
  have hfloorScale := Nat.mul_le_mul_left n hfloor
  have hn2 : 0 < n ^ 2 := pow_pos hn _
  nlinarith only [hmissing, hscale, hfloorScale, hn2]
end SetHypergraph
end Erdos19
end

section
variable [Fact Erdos76.NearRegularPippengerSpencerEdgeColoring]
section
namespace Erdos19
theorem nearRegularPippengerSpencerEdgeColoring :
    Erdos76.NearRegularPippengerSpencerEdgeColoring :=
  Fact.out
open Erdos76 Erdos76.FiniteHypergraph
open Erdos76.PippengerSpencerEdgeColoring
theorem uniform_approximate_edgeColoring (k : ℕ) (hk : 0 < k)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ D₀ : ℕ,
      ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E],
        ∀ (H : FiniteHypergraph V E) (D : ℕ),
          D₀ ≤ D → H.IsUniform k →
          (∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) →
          (∀ u ∈ H.vertexSet, ∀ v ∈ H.vertexSet, u ≠ v →
            (H.edgePairDegree u v : ℝ) < delta * (D : ℝ)) →
          ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (1 + epsilon) * (D : ℝ) ∧
            Nonempty (H.EdgeColoring q) := by
  classical
  obtain ⟨delta, hdelta, D₀, hround⟩ :=
    nearRegularPippengerSpencerEdgeColoring k hk epsilon hepsilon
  obtain ⟨D₁, hD₁⟩ := exists_nat_gt (1 / delta)
  refine ⟨delta / 2, div_pos hdelta (by norm_num), max D₀ D₁, ?_⟩
  intro V E _ _ _ H D hDlarge hunif hdeg hpair
  have hD₀ : D₀ ≤ D := (le_max_left _ _).trans hDlarge
  have hD₁le : D₁ ≤ D := (le_max_right _ _).trans hDlarge
  have hratio : 1 / delta < (D : ℝ) := hD₁.trans_le (by exact_mod_cast hD₁le)
  have hdeltaD : 1 < delta * (D : ℝ) := by
    have h := (div_lt_iff₀ hdelta).mp hratio
    nlinarith
  have hDposR : (0 : ℝ) < D := by nlinarith
  obtain ⟨q, hqge, hqprime⟩ := Nat.exists_infinite_primes (max k D)
  let : Fact q.Prime := ⟨hqprime⟩
  let : NeZero q := ⟨hqprime.ne_zero⟩
  have hkq : k ≤ q := (le_max_left _ _).trans hqge
  have hDq : D ≤ q := (le_max_right _ _).trans hqge
  let HC := regularCompletion H D k q hdeg
  obtain ⟨r, hrpos, hrle, ⟨c⟩⟩ := hround
    (PrivateVertex H k q) (CompletionEdge H D k q hdeg) HC D hD₀
    (regularCompletion_isUniform hdeg hunif)
    (by
      intro z hz
      rw [edgeDegree_regularCompletion hdeg]
      nlinarith [mul_nonneg (le_of_lt hdelta) (Nat.cast_nonneg D)])
    (by
      intro z hz
      exact (edgeDegree_regularCompletion hdeg z).le)
    (by
      intro z hz z' hz' hzz'
      by_cases howner : z.1 = z'.1
      · have hle := edgePairDegree_regularCompletion_le_one_same_owner
          hkq hDq hdeg hzz' howner
        have hleR : ((HC.edgePairDegree z z' : ℕ) : ℝ) ≤ (1 : ℝ) := by
          exact_mod_cast hle
        exact hleR.trans_lt hdeltaD
      · have hle := edgePairDegree_regularCompletion_le_of_owner_ne hdeg howner
        have howners : z.1.1 ≠ z'.1.1 := by
          intro hv
          exact howner (Subtype.ext hv)
        have horiginal := hpair z.1.1 z.1.2 z'.1.1 z'.1.2 howners
        have hsmall : (delta / 2) * (D : ℝ) < delta * (D : ℝ) := by
          nlinarith
        exact (Nat.cast_le.mpr hle).trans_lt (horiginal.trans hsmall))
  exact ⟨r, hrpos, hrle, ⟨restrict_originalEdgeColoring hk hdeg c⟩⟩
end Erdos19
end

section
namespace Erdos19
open Erdos76 Erdos76.FiniteHypergraph
namespace Uniformization
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
def padded (H : FiniteHypergraph V E) (r : ℕ) : FiniteHypergraph (V ⊕ (E × ℕ)) E where
  vertexSet := H.vertexSet.image Sum.inl ∪
    ((Finset.univ : Finset E) ×ˢ Finset.range r).image Sum.inr
  support e := (H.support e).image Sum.inl ∪
    (Finset.range (r - (H.support e).card)).image (fun i ↦ Sum.inr (e, i))
  support_subset_vertexSet := by
    intro e x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨v, H.support_subset_vertexSet e hv, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(e, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega)
@[simp]
lemma mem_padded_support_inl (H : FiniteHypergraph V E) (r : ℕ) (e : E) (v : V) :
    Sum.inl v ∈ (padded H r).support e ↔ v ∈ H.support e := by
  simp [padded]
@[simp]
lemma mem_padded_support_inr (H : FiniteHypergraph V E) (r : ℕ) (e f : E) (i : ℕ) :
    Sum.inr (f, i) ∈ (padded H r).support e ↔
      e = f ∧ i < r - (H.support e).card := by
  simp [padded, and_assoc, and_comm]
@[simp]
lemma mem_padded_vertexSet_inl (H : FiniteHypergraph V E) (r : ℕ) (v : V) :
    Sum.inl v ∈ (padded H r).vertexSet ↔ v ∈ H.vertexSet := by
  simp [padded]
lemma padded_isUniform (H : FiniteHypergraph V E) (r : ℕ) (hbound : H.IsBounded r) :
    (padded H r).IsUniform r := by
  intro e
  have hd : Disjoint ((H.support e).image (Sum.inl : V → V ⊕ (E × ℕ)))
      ((Finset.range (r - (H.support e).card)).image (fun i ↦ Sum.inr (e, i))) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hy
    cases heq
  change (((H.support e).image Sum.inl) ∪
    (Finset.range (r - (H.support e).card)).image (fun i ↦ Sum.inr (e, i))).card = r
  rw [Finset.card_union_of_disjoint hd]
  rw [Finset.card_image_of_injective _ (by intro a b h; exact Sum.inl.inj h)]
  rw [Finset.card_image_of_injective _ (by
    intro a b h
    exact congrArg Prod.snd (Sum.inr.inj h))]
  rw [Finset.card_range]
  exact Nat.add_sub_of_le (hbound e)
@[simp]
lemma padded_edgeDegree_inl (H : FiniteHypergraph V E) (r : ℕ) (v : V) :
    (padded H r).edgeDegree (Sum.inl v) = H.edgeDegree v := by
  simp [edgeDegree]
@[simp]
lemma padded_edgePairDegree_inl (H : FiniteHypergraph V E) (r : ℕ) (u v : V) :
    (padded H r).edgePairDegree (Sum.inl u) (Sum.inl v) = H.edgePairDegree u v := by
  simp [edgePairDegree]
lemma padded_edgeDegree_inr_le_one (H : FiniteHypergraph V E) (r : ℕ) (e : E) (i : ℕ) :
    (padded H r).edgeDegree (Sum.inr (e, i)) ≤ 1 := by
  unfold edgeDegree
  calc
    ((Finset.univ : Finset E).filter fun f ↦
        Sum.inr (e, i) ∈ (padded H r).support f).card ≤ ({e} : Finset E).card := by
          apply Finset.card_le_card
          intro f hf
          have h := (mem_padded_support_inr H r f e i).mp (Finset.mem_filter.mp hf).2
          exact Finset.mem_singleton.mpr h.1
    _ = 1 := Finset.card_singleton e
omit [DecidableEq E] in
lemma pairDegree_le_degree_left (H : FiniteHypergraph V E) (u v : V) :
    H.edgePairDegree u v ≤ H.edgeDegree u := by
  classical
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩
omit [DecidableEq E] in
lemma pairDegree_le_degree_right (H : FiniteHypergraph V E) (u v : V) :
    H.edgePairDegree u v ≤ H.edgeDegree v := by
  classical
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩
def restrictColoring (H : FiniteHypergraph V E) (r q : ℕ)
    (c : (padded H r).EdgeColoring q) : H.EdgeColoring q :=
  SimpleGraph.Coloring.mk c (by
    intro e f hef
    apply c.valid
    refine ⟨hef.1, ?_⟩
    obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hef.2
    exact Finset.not_disjoint_iff.mpr
      ⟨Sum.inl v, (mem_padded_support_inl H r e v).mpr hv,
        (mem_padded_support_inl H r f v).mpr hv'⟩)
end Uniformization
end Erdos19
end

section
namespace Erdos19
open Erdos76 Erdos76.FiniteHypergraph Uniformization
theorem bounded_approximate_edgeColoring (r : ℕ) (hr : 0 < r)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ D₀ : ℕ,
      ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E],
        ∀ (H : FiniteHypergraph V E) (D : ℕ),
          D₀ ≤ D → H.IsBounded r →
          (∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) →
          (∀ u ∈ H.vertexSet, ∀ v ∈ H.vertexSet, u ≠ v →
            (H.edgePairDegree u v : ℝ) < delta * (D : ℝ)) →
          ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (1 + epsilon) * (D : ℝ) ∧
            Nonempty (H.EdgeColoring q) := by
  classical
  obtain ⟨delta, hdelta, D₀, hround⟩ :=
    uniform_approximate_edgeColoring r hr epsilon hepsilon
  obtain ⟨D₁, hD₁⟩ := exists_nat_gt (1 / delta)
  refine ⟨delta / 2, div_pos hdelta (by norm_num), max D₀ D₁, ?_⟩
  intro V E _ _ _ H D hDlarge hbound hdeg hpair
  have hD₀ : D₀ ≤ D := (le_max_left _ _).trans hDlarge
  have hD₁le : D₁ ≤ D := (le_max_right _ _).trans hDlarge
  have hratio : 1 / delta < (D : ℝ) := hD₁.trans_le (by exact_mod_cast hD₁le)
  have hdeltaD : 1 < delta * (D : ℝ) := by
    have h := (div_lt_iff₀ hdelta).mp hratio
    nlinarith
  have hDposR : (0 : ℝ) < D := by nlinarith
  have hDpos : 0 < D := by exact_mod_cast hDposR
  have hsmall : (delta / 2) * (D : ℝ) < delta * (D : ℝ) := by nlinarith
  have hpdeg : ∀ v ∈ (padded H r).vertexSet, (padded H r).edgeDegree v ≤ D := by
    intro v hv
    rcases v with v | ⟨e, i⟩
    · rw [padded_edgeDegree_inl]
      exact hdeg v ((mem_padded_vertexSet_inl H r v).mp hv)
    · exact (padded_edgeDegree_inr_le_one H r e i).trans hDpos
  have hppair : ∀ u ∈ (padded H r).vertexSet, ∀ v ∈ (padded H r).vertexSet,
      u ≠ v → ((padded H r).edgePairDegree u v : ℝ) < delta * (D : ℝ) := by
    intro u hu v hv huv
    rcases u with u | ⟨e, i⟩
    · rcases v with v | ⟨f, j⟩
      · rw [padded_edgePairDegree_inl]
        exact (hpair u ((mem_padded_vertexSet_inl H r u).mp hu)
          v ((mem_padded_vertexSet_inl H r v).mp hv)
          (fun h ↦ huv (congrArg Sum.inl h))).trans hsmall
      · have hle := (pairDegree_le_degree_right (padded H r) (Sum.inl u)
          (Sum.inr (f, j))).trans (padded_edgeDegree_inr_le_one H r f j)
        have hleR : ((padded H r).edgePairDegree (Sum.inl u) (Sum.inr (f, j)) : ℝ) ≤ 1 := by
          exact_mod_cast hle
        exact hleR.trans_lt hdeltaD
    · have hle := (pairDegree_le_degree_left (padded H r) (Sum.inr (e, i)) v).trans
        (padded_edgeDegree_inr_le_one H r e i)
      have hleR : ((padded H r).edgePairDegree (Sum.inr (e, i)) v : ℝ) ≤ 1 := by
        exact_mod_cast hle
      exact hleR.trans_lt hdeltaD
  obtain ⟨q, hq, hqbound, ⟨c⟩⟩ := hround (V ⊕ (E × ℕ)) E (padded H r) D hD₀
    (padded_isUniform H r hbound) hpdeg hppair
  exact ⟨q, hq, hqbound, ⟨restrictColoring H r q c⟩⟩
end Erdos19
end

section
namespace Erdos19
open Finset Erdos76 Erdos76.FiniteHypergraph
theorem card_filter_injective_preimage_le {A B : Type*} [Fintype A]
    [DecidableEq B] (j : A → B) (hj : Function.Injective j)
    (S : Finset B) : (univ.filter fun a ↦ j a ∈ S).card ≤ S.card := by
  classical
  rw [← card_image_of_injective _ hj]
  apply card_le_card
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp ha).2
theorem exists_edgeColoring_avoiding_sparse {V E A B : Type*}
    [Finite E]
    [Finite A] [Fintype B]
    (H : FiniteHypergraph V E) (r f s : ℕ) (hbound : H.IsBounded r)
    (c : H.conflictGraph.Coloring A) (F : E → Finset (A ⊕ B))
    (hF : ∀ e, (F e).card ≤ f)
    (hsmall : H.vertexSet.card * f ^ s < s.factorial)
    (hreserve : r * s + f < Fintype.card B) :
    ∃ d : H.conflictGraph.Coloring (A ⊕ B), ∀ e, d e ∉ F e := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite A
  let I := ↥H.vertexSet
  let T : I → Finset E := fun v ↦ univ.filter fun e ↦ v.val ∈ H.support e
  have hc : ∀ v : I, Set.InjOn c (T v) := by
    intro v e he g hg hcg
    by_contra hne
    apply c.valid ⟨hne, ?_⟩ hcg
    exact not_disjoint_iff.mpr
      ⟨v.val, (mem_filter.mp he).2, (mem_filter.mp hg).2⟩
  let Fmain : E → Finset A := fun e ↦ univ.filter fun a ↦ Sum.inl a ∈ F e
  have hFmain : ∀ e, (Fmain e).card ≤ f := by
    intro e
    exact (card_filter_injective_preimage_le Sum.inl Sum.inl_injective (F e)).trans (hF e)
  obtain ⟨p, hp⟩ := exists_permutation_few_forbidden T c hc Fmain f s
    (fun _ e _ ↦ hFmain e) (by simpa [I] using hsmall)
  let bad : E → Prop := fun e ↦ Sum.inl (p (c e)) ∈ F e
  let EB := {e : E // bad e}
  let HB : FiniteHypergraph V EB :=
    { vertexSet := H.vertexSet
      support := fun e ↦ H.support e.val
      support_subset_vertexSet := fun e ↦ H.support_subset_vertexSet e.val }
  have hdeg : ∀ v ∈ HB.vertexSet, HB.edgeDegree v ≤ s := by
    intro v hv
    have htail : ((T ⟨v, hv⟩).filter bad).card < s := by
      simpa only [Fmain, mem_filter, mem_univ, true_and, bad] using hp ⟨v, hv⟩
    have hinc : HB.edgeDegree v ≤ ((T ⟨v, hv⟩).filter bad).card := by
      unfold edgeDegree
      rw [← card_image_of_injective _ (@Subtype.val_injective E bad)]
      apply card_le_card
      intro e he
      obtain ⟨g, hg, rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2⟩,
        g.property⟩
    exact hinc.trans htail.le
  let Fres : EB → Finset B := fun e ↦ univ.filter fun b ↦ Sum.inr b ∈ F e.val
  have hFres : ∀ e : EB, (Fres e).card ≤ f := by
    intro e
    exact (card_filter_injective_preimage_le Sum.inr Sum.inr_injective (F e.val)).trans
      (hF e.val)
  have hBpos : 0 < Fintype.card B := (Nat.zero_le _).trans_lt hreserve
  have : Nonempty B := Fintype.card_pos_iff.mp hBpos
  have hsize : ∀ e : EB,
      (univ.filter (HB.conflictGraph.Adj e)).card + (Fres e).card < Fintype.card B := by
    intro e
    have hconf : HB.conflictDegree e ≤ r * s :=
      (HB.conflictDegree_le_card_mul hdeg e).trans (Nat.mul_le_mul_right s (hbound e.val))
    exact (Nat.add_le_add hconf (hFres e)).trans_lt hreserve
  obtain ⟨bcolor, hbcolor⟩ := exists_coloring_avoiding_of_degree_add_forbidden_lt
    HB.conflictGraph Fres hsize
  let paint : E → A ⊕ B := fun e ↦
    if he : bad e then Sum.inr (bcolor ⟨e, he⟩) else Sum.inl (p (c e))
  have hproper : ∀ {e g : E}, H.Conflicts e g → paint e ≠ paint g := by
    intro e g heg
    by_cases he : bad e
    · by_cases hg : bad g
      · have hconf : HB.Conflicts ⟨e, he⟩ ⟨g, hg⟩ :=
          ⟨fun h ↦ heg.1 (congrArg Subtype.val h), heg.2⟩
        simpa only [paint, dif_pos he, dif_pos hg, ne_eq, Sum.inr.injEq] using
          bcolor.valid hconf
      · simp only [paint, dif_pos he, dif_neg hg, ne_eq, reduceCtorEq, not_false_eq_true]
    · by_cases hg : bad g
      · simp only [paint, dif_neg he, dif_pos hg, ne_eq, reduceCtorEq, not_false_eq_true]
      · have hne : p (c e) ≠ p (c g) := fun h ↦ c.valid heg (p.injective h)
        simpa only [paint, dif_neg he, dif_neg hg, ne_eq, Sum.inl.injEq] using hne
  refine ⟨SimpleGraph.Coloring.mk paint hproper, ?_⟩
  intro e
  change paint e ∉ F e
  by_cases he : bad e
  · have h := hbcolor ⟨e, he⟩
    simpa only [Fres, mem_filter, mem_univ, true_and, paint, dif_pos he] using h
  · simpa only [paint, dif_neg he] using he
theorem exists_edgeColoring_avoiding_sparse_palette {V E P : Type*}
    [Finite E] [Fintype P]
    (H : FiniteHypergraph V E) (r f s q : ℕ) (hbound : H.IsBounded r)
    (c : H.EdgeColoring q) (F : E → Finset P) (hF : ∀ e, (F e).card ≤ f)
    (hsmall : H.vertexSet.card * f ^ s < s.factorial)
    (hpalette : q + (r * s + f + 1) ≤ Fintype.card P) :
    ∃ d : H.conflictGraph.Coloring P, ∀ e, d e ∉ F e := by
  classical
  let t := r * s + f + 1
  have hjcard : Fintype.card (Fin q ⊕ Fin t) ≤ Fintype.card P := by
    simpa only [Fintype.card_sum, Fintype.card_fin, t] using hpalette
  obtain ⟨j : (Fin q ⊕ Fin t) ↪ P⟩ := Function.Embedding.nonempty_of_card_le hjcard
  let F' : E → Finset (Fin q ⊕ Fin t) := fun e ↦ univ.filter fun a ↦ j a ∈ F e
  have hF' : ∀ e, (F' e).card ≤ f := fun e ↦
    (card_filter_injective_preimage_le j j.injective (F e)).trans (hF e)
  obtain ⟨d, hd⟩ := exists_edgeColoring_avoiding_sparse H r f s hbound c F' hF' hsmall
    (by simpa only [Fintype.card_fin, t] using Nat.lt_succ_self (r * s + f))
  refine ⟨SimpleGraph.Coloring.mk (fun e ↦ j (d e))
    (fun {e g} h heq ↦ d.valid h (j.injective heq)), ?_⟩
  intro e
  change j (d e) ∉ F e
  simpa only [F', mem_filter, mem_univ, true_and] using hd e
end Erdos19
end

section
namespace Erdos19
open Erdos76 Erdos76.FiniteHypergraph
theorem bounded_approximate_coloring_avoiding_sparse
    (r C : ℕ) (hr : 0 < r) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ D₀ : ℕ,
      ∀ (V E P : Type) [DecidableEq V] [Fintype E] [DecidableEq E]
        [Fintype P] [DecidableEq P],
        ∀ (H : FiniteHypergraph V E) (D : ℕ) (F : E → Finset P),
          D₀ ≤ D → H.IsBounded r → H.vertexSet.card ≤ C * D →
          (∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) →
          (∀ u ∈ H.vertexSet, ∀ v ∈ H.vertexSet, u ≠ v →
            (H.edgePairDegree u v : ℝ) < delta * (D : ℝ)) →
          (∀ e, ((F e).card : ℝ) ≤ delta * (D : ℝ)) →
          (1 + epsilon) * (D : ℝ) ≤ Fintype.card P →
          ∃ c : H.conflictGraph.Coloring P, ∀ e, c e ∉ F e := by
  classical
  obtain ⟨delta₀, hdelta₀, D₀, hround⟩ :=
    bounded_approximate_edgeColoring r hr (epsilon / 4) (by positivity)
  let theta : ℝ := epsilon / (8 * ((r : ℝ) + 1))
  have htheta : 0 < theta := by dsimp [theta]; positivity
  have htheta_eq : theta * (8 * ((r : ℝ) + 1)) = epsilon := by
    dsimp [theta]
    exact div_mul_cancel₀ _ (by positivity)
  let delta : ℝ := min delta₀ (theta / 16)
  have hdelta : 0 < delta := lt_min hdelta₀ (by positivity)
  have hdelta₀le : delta ≤ delta₀ := min_le_left _ _
  have hdeltatheta : delta ≤ theta / 16 := min_le_right _ _
  let threshold : ℝ := max (4 / theta)
    (max ((C : ℝ) / theta ^ 2) (8 * ((r : ℝ) + 1) / epsilon))
  obtain ⟨D₁, hD₁⟩ := exists_nat_ge threshold
  refine ⟨delta, hdelta, max D₀ D₁, ?_⟩
  intro V E P _ _ _ _ _ H D F hDlarge hbound hvertices hdegree hpair hF hpalette
  have hD₀ : D₀ ≤ D := (le_max_left _ _).trans hDlarge
  have hD₁le : D₁ ≤ D := (le_max_right _ _).trans hDlarge
  have hDreal : threshold ≤ (D : ℝ) := hD₁.trans (by exact_mod_cast hD₁le)
  have hDnonneg : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hDtheta : 4 / theta ≤ (D : ℝ) := (le_max_left _ _).trans hDreal
  have hDC : (C : ℝ) / theta ^ 2 ≤ (D : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hDreal)
  have hDepsilon : 8 * ((r : ℝ) + 1) / epsilon ≤ (D : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hDreal)
  have hfour : 4 ≤ theta * (D : ℝ) := by
    have h := (div_le_iff₀ htheta).mp hDtheta
    nlinarith
  have hC : (C : ℝ) ≤ (D : ℝ) * theta ^ 2 :=
    (div_le_iff₀ (pow_pos htheta 2)).mp hDC
  have hrounding : (r : ℝ) + 1 ≤ epsilon * (D : ℝ) / 8 := by
    have h := (div_le_iff₀ hepsilon).mp hDepsilon
    nlinarith
  let s : ℕ := ⌈theta * (D : ℝ)⌉₊
  let f : ℕ := ⌊delta * (D : ℝ)⌋₊
  have hslo : theta * (D : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hshi : (s : ℝ) ≤ theta * (D : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg htheta.le hDnonneg)).le
  have hfhi : (f : ℝ) ≤ delta * (D : ℝ) :=
    Nat.floor_le (mul_nonneg hdelta.le hDnonneg)
  have hs4 : 4 ≤ s := by exact_mod_cast hfour.trans hslo
  have hsize : H.vertexSet.card ≤ s ^ 2 := by
    have hsq : (theta * (D : ℝ)) ^ 2 ≤ (s : ℝ) ^ 2 := by
      gcongr
    have hprod := mul_le_mul_of_nonneg_right hC hDnonneg
    have hverticesR : (H.vertexSet.card : ℝ) ≤ (C : ℝ) * D := by
      exact_mod_cast hvertices
    have hfinal : (H.vertexSet.card : ℝ) ≤ (s : ℝ) ^ 2 := by
      nlinarith only [hsq, hprod, hverticesR]
    exact_mod_cast hfinal
  have h8f : 8 * f ≤ s := by
    have hprod := mul_le_mul_of_nonneg_right hdeltatheta hDnonneg
    have hfinal : (8 : ℝ) * f ≤ s := by
      nlinarith only [hprod, hfhi, hslo, hfour]
    exact_mod_cast hfinal
  have hsmall : H.vertexSet.card * f ^ s < s.factorial :=
    mul_pow_lt_factorial_of_square_bound hs4 hsize h8f
  have hFNat : ∀ e, (F e).card ≤ f := by
    intro e
    exact Nat.le_floor (hF e)
  have hpair₀ : ∀ u ∈ H.vertexSet, ∀ v ∈ H.vertexSet, u ≠ v →
      (H.edgePairDegree u v : ℝ) < delta₀ * (D : ℝ) := by
    intro u hu v hv huv
    exact (hpair u hu v hv huv).trans_le
      (mul_le_mul_of_nonneg_right hdelta₀le hDnonneg)
  obtain ⟨q, _, hq, ⟨c⟩⟩ := hround V E H D hD₀ hbound hdegree hpair₀
  have hrtheta : (r : ℝ) * theta ≤ epsilon / 8 := by
    nlinarith only [htheta_eq, htheta]
  have hthetale : theta ≤ epsilon / 8 := by
    have hnonneg : 0 ≤ (r : ℝ) * theta := mul_nonneg (Nat.cast_nonneg _) htheta.le
    nlinarith only [htheta_eq, hnonneg]
  have hdeltaeps : delta ≤ epsilon / 8 := by
    nlinarith only [hdeltatheta, hthetale, htheta]
  have htotal : q + (r * s + f + 1) ≤ Fintype.card P := by
    have hrshi := mul_le_mul_of_nonneg_left hshi (Nat.cast_nonneg r)
    have hrthetaD := mul_le_mul_of_nonneg_right hrtheta hDnonneg
    have hdeltaD := mul_le_mul_of_nonneg_right hdeltaeps hDnonneg
    have htotalR : (q : ℝ) + ((r : ℝ) * s + f + 1) ≤ (Fintype.card P : ℝ) := by
      nlinarith only [hq, hrshi, hfhi, hrthetaD, hdeltaD, hrounding, hpalette,
        mul_nonneg hepsilon.le hDnonneg]
    exact_mod_cast htotalR
  exact exists_edgeColoring_avoiding_sparse_palette H r f s q hbound c F hFNat hsmall htotal
end Erdos19
end

section
namespace Erdos19
open Finset Erdos76 Erdos76.FiniteHypergraph
theorem bounded_approximate_capacity_coloring_of_demand_bound
    (r C : ℕ) (hr : 0 < r) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ D₀ : ℕ,
      ∀ (V E I A : Type) [DecidableEq V] [Fintype E] [DecidableEq E]
        [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A],
        ∀ (H : FiniteHypergraph V E) (D L : ℕ)
          (B P : I → Finset V) (T : I → ℕ) (F : E → Finset A),
          D₀ ≤ D → 0 < L → (L : ℝ) < delta * (D : ℝ) →
          H.IsBounded r → H.vertexSet.card ≤ C * D →
          (∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) →
          (∀ x ∈ H.vertexSet, ∀ y ∈ H.vertexSet, x ≠ y → H.edgePairDegree x y ≤ L) →
          (Pairwise fun i j ↦ Disjoint (B i) (B j)) →
          (Pairwise fun i j ↦ Disjoint (P i) (P j)) →
          (∀ i, P i ⊆ H.vertexSet) → (∀ e i, Disjoint (H.support e) (P i)) →
          (∀ i, (∑ e : E, (H.support e ∩ B i).card) ≤ T i) →
          (∀ i, T i / D + 2 * r +
            (2 * r) * ((2 * r) * D / L) < (P i).card) →
          (∀ e, ((F e).card : ℝ) ≤ delta * (D : ℝ)) →
          (1 + epsilon) * (D : ℝ) ≤ Fintype.card A →
          ∃ c : H.conflictGraph.Coloring A, (∀ e, c e ∉ F e) ∧
            ∀ i a, (B i).card - (P i).card ≤
              (B i \ ((univ.filter fun e ↦ c e = a).biUnion fun e ↦ H.support e ∩ B i)).card := by
  classical
  obtain ⟨delta, hdelta, D₀, hcolor⟩ :=
    bounded_approximate_coloring_avoiding_sparse (2 * r) C (by omega) epsilon hepsilon
  refine ⟨delta, hdelta, max D₀ 1, ?_⟩
  intro V E I A _ _ _ _ _ _ _ H D L B P T F hDlarge hL hLsmall hbound hvertices
    hdeg hpair hB hP hpool hunused hloadBound hroom hF hpalette
  have hD₀ : D₀ ≤ D := (le_max_left _ _).trans hDlarge
  have hD : 0 < D := (by norm_num : 0 < (1 : ℕ)).trans_le
    ((le_max_right _ _).trans hDlarge)
  obtain ⟨K, hKv, hKs, hKr, hKd, hKp, hKcapacity⟩ :=
    exists_capacity_augmentation_of_demand_bound H r D L hD hL B P T hB hP hpool hunused hbound
      hdeg hpair hloadBound hroom
  have hKvertices : K.vertexSet.card ≤ C * D := by simpa only [hKv] using hvertices
  have hKcodegree : ∀ x ∈ K.vertexSet, ∀ y ∈ K.vertexSet, x ≠ y →
      (K.edgePairDegree x y : ℝ) < delta * (D : ℝ) := by
    intro x hx y hy hxy
    have hle : (K.edgePairDegree x y : ℝ) ≤ L := by exact_mod_cast hKp x hx y hy hxy
    exact hle.trans_lt hLsmall
  obtain ⟨c, hcF⟩ := hcolor V E A K D F hD₀ hKr hKvertices hKd hKcodegree hF hpalette
  refine ⟨coloringOfSupportExtension H K hKs c, ?_, ?_⟩
  · intro e
    exact hcF e
  · intro i a
    exact coloring_uncovered_buffer_ge H K (B i) (P i)
      (fun e ↦ (hKcapacity e i).symm.le) c a
end Erdos19
end

section
namespace Erdos19
open Finset Erdos76 Erdos76.FiniteHypergraph
theorem bounded_approximate_buffered_coloring (r C : ℕ) (hr : 0 < r)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ D₀ : ℕ,
      ∀ (V E I A : Type) [DecidableEq V] [Fintype E] [DecidableEq E]
        [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A],
        ∀ (H : FiniteHypergraph V E) (D L : ℕ) (B : I → Finset V)
          (p T : I → ℕ) (F : E → Finset A),
          D₀ ≤ D → 0 < L → (L : ℝ) < delta * D →
          H.IsBounded r → H.vertexSet.card + (∑ i : I, p i) ≤ C * D →
          (∀ v ∈ H.vertexSet, H.edgeDegree v ≤ D) →
          (∀ x ∈ H.vertexSet, ∀ y ∈ H.vertexSet, x ≠ y → H.edgePairDegree x y ≤ L) →
          (Pairwise fun i j ↦ Disjoint (B i) (B j)) →
          (∀ i, (∑ e : E, (H.support e ∩ B i).card) ≤ T i) →
          (∀ i, T i / D + 2 * r + (2 * r) * ((2 * r) * D / L) < p i) →
          (∀ e, ((F e).card : ℝ) ≤ delta * D) →
          (1 + epsilon) * (D : ℝ) ≤ Fintype.card A →
          ∃ c : H.conflictGraph.Coloring A, (∀ e, c e ∉ F e) ∧
            ∀ i a, (B i).card - p i ≤
              (B i \ ((univ.filter fun e ↦ c e = a).biUnion
                fun e ↦ H.support e ∩ B i)).card := by
  classical
  obtain ⟨delta, hdelta, D₀, hcolor⟩ :=
    bounded_approximate_capacity_coloring_of_demand_bound r C hr epsilon hepsilon
  refine ⟨delta, hdelta, D₀, ?_⟩
  intro V E I A _ _ _ _ _ _ _ H D L B p T F hD hL hLsmall hbound hvertices
    hdegree hpair hB htotal hroom hF hpalette
  let q := BufferPadding.poolSize p
  let K := PoolPadding.withPool H q
  let B' : I → Finset (V ⊕ Fin q) := fun i ↦ BufferPadding.buffer p (B i)
  let P : I → Finset (V ⊕ Fin q) := BufferPadding.pool p
  have hKbound : K.IsBounded r := by
    intro e
    simpa only [K, PoolPadding.support_card] using hbound e
  have hKvertices : K.vertexSet.card ≤ C * D := by
    simpa only [K, q, PoolPadding.vertexSet_card, BufferPadding.poolSize_eq_sum] using hvertices
  have hKdegree : ∀ v ∈ K.vertexSet, K.edgeDegree v ≤ D := by
    intro v hv
    rcases v with v | v
    · have hv' : v ∈ H.vertexSet := by
        simpa [K, PoolPadding.withPool, PoolPadding.realVertices, PoolPadding.dummyVertices] using
          hv
      simpa only [K, PoolPadding.edgeDegree_inl] using hdegree v hv'
    · simp only [K, PoolPadding.edgeDegree_inr, Nat.zero_le]
  have hKpair : ∀ x ∈ K.vertexSet, ∀ y ∈ K.vertexSet, x ≠ y → K.edgePairDegree x y ≤ L := by
    intro x hx y hy hxy
    rcases x with x | x <;> rcases y with y | y
    · have hx' : x ∈ H.vertexSet := by
        simpa [K, PoolPadding.withPool, PoolPadding.realVertices, PoolPadding.dummyVertices] using
          hx
      have hy' : y ∈ H.vertexSet := by
        simpa [K, PoolPadding.withPool, PoolPadding.realVertices, PoolPadding.dummyVertices] using
          hy
      simpa only [K, PoolPadding.edgePairDegree_inl_inl] using
        hpair x hx' y hy' (fun h ↦ hxy (congrArg Sum.inl h))
    · simp only [K, PoolPadding.edgePairDegree_inr_right, Nat.zero_le]
    · simp only [K, PoolPadding.edgePairDegree_inr_left, Nat.zero_le]
    · simp only [K, PoolPadding.edgePairDegree_inr_left, Nat.zero_le]
  have hB' : Pairwise fun i j ↦ Disjoint (B' i) (B' j) :=
    BufferPadding.buffers_disjoint p B hB
  have hP : Pairwise fun i j ↦ Disjoint (P i) (P j) := BufferPadding.pools_disjoint p
  have hpool : ∀ i, P i ⊆ K.vertexSet := BufferPadding.pool_subset_vertexSet H p
  have hunused : ∀ e i, Disjoint (K.support e) (P i) :=
    BufferPadding.support_disjoint_pool H p
  have htotal' : ∀ i, (∑ e : E, (K.support e ∩ B' i).card) ≤ T i := by
    intro i
    simpa only [K, B', q, BufferPadding.support_inter_buffer_card] using htotal i
  have hroom' : ∀ i, T i / D + 2 * r + (2 * r) * ((2 * r) * D / L) < (P i).card := by
    intro i
    change T i / D + 2 * r + (2 * r) * ((2 * r) * D / L) <
      (BufferPadding.pool (V := V) p i).card
    rw [BufferPadding.pool_card]
    exact hroom i
  obtain ⟨c, hcF, hbuffer⟩ := hcolor (V ⊕ Fin q) E I A K D L B' P T F hD hL hLsmall
    hKbound hKvertices hKdegree hKpair hB' hP hpool hunused htotal' hroom' hF hpalette
  refine ⟨PoolPadding.restrictColoring H q c, hcF, ?_⟩
  intro i a
  change (B i).card - p i ≤
    (B i \ ((univ.filter fun e ↦ c e = a).biUnion fun e ↦ H.support e ∩ B i)).card
  simpa only [B', P, K, q, BufferPadding.buffer_card, BufferPadding.pool_card,
    BufferPadding.uncovered_buffer_card] using hbuffer i a
theorem buffered_coloring_total_demand_of_low_degree
    {V E I : Type*} [DecidableEq V] [Fintype E]
    (H : FiniteHypergraph V E) (B : I → Finset V) (d : I → ℕ)
    (hlow : ∀ i v, v ∈ B i → H.edgeDegree v ≤ d i) :
    ∀ i, (∑ e : E, (H.support e ∩ B i).card) ≤ (B i).card * d i := by
  classical
  intro i
  rw [sum_support_inter_card_eq_sum_degree]
  calc
    _ ≤ ∑ _v ∈ B i, d i := sum_le_sum (hlow i)
    _ = _ := by simp
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open Finset Erdos76 Erdos76.FiniteHypergraph
variable {X : Type*} [Fintype X]
noncomputable def finiteModel (H : SetHypergraph X) : FiniteHypergraph X H := by
  classical
  exact
    { vertexSet := univ
      support := fun e ↦ e.val.toFinset
      support_subset_vertexSet := fun _ ↦ subset_univ _ }
@[simp] theorem finiteModel_mem_support (H : SetHypergraph X) (e : H) (x : X) :
    x ∈ H.finiteModel.support e ↔ x ∈ e.val := by
  classical
  simp [finiteModel]
@[simp] theorem finiteModel_support_card (H : SetHypergraph X) (e : H) :
    (H.finiteModel.support e).card = e.val.ncard := by
  classical
  exact (Set.ncard_eq_toFinset_card' e.val).symm
@[simp] theorem finiteModel_vertex_card (H : SetHypergraph X) :
    H.finiteModel.vertexSet.card = Fintype.card X := by
  classical
  simp [finiteModel]
theorem finiteModel_edgeDegree [DecidableEq X] (H : SetHypergraph X) (x : X) :
    H.finiteModel.edgeDegree x = (H.incidentEdges x).ncard := by
  classical
  unfold edgeDegree
  simp only [finiteModel_mem_support]
  rw [← Fintype.card_subtype]
  exact @Set.fintypeCard_eq_ncard H (H.incidentEdges x)
    (Subtype.fintype (fun e : H ↦ x ∈ e.val))
theorem finiteModel_edgePairDegree_le_one [DecidableEq X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) {x y : X} (hxy : x ≠ y) :
    H.finiteModel.edgePairDegree x y ≤ 1 := by
  classical
  unfold edgePairDegree
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨hxe, hye⟩ := (mem_filter.mp he).2
  obtain ⟨hxf, hyf⟩ := (mem_filter.mp hf).2
  by_contra hef
  have hsets : e.val ≠ f.val := fun h ↦ hef (Subtype.ext h)
  have hinter := hlinear e.property f.property hsets
  exact hxy (hinter
    ⟨(H.finiteModel_mem_support e x).mp hxe, (H.finiteModel_mem_support f x).mp hxf⟩
    ⟨(H.finiteModel_mem_support e y).mp hye, (H.finiteModel_mem_support f y).mp hyf⟩)
def edgeColoringOfFiniteModel [DecidableEq X] (H : SetHypergraph X) {P : Type*}
    (c : H.finiteModel.conflictGraph.Coloring P) : H.EdgeColoring P where
  color := c
  valid := by
    intro e f hef hinter
    obtain ⟨x, hxe, hxf⟩ := hinter
    apply c.valid ⟨hef, ?_⟩
    exact not_disjoint_iff.mpr
      ⟨x, (H.finiteModel_mem_support e x).mpr hxe,
        (H.finiteModel_mem_support f x).mpr hxf⟩
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset Erdos76 Erdos76.FiniteHypergraph
open scoped Classical
theorem eventually_bounded_rank_buffered_lists (R s t : ℕ)
    (hR : 0 < R) (hs : 2 ≤ s) (ht : 0 < t)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ H : SetHypergraph (Fin n), H.IsLinear → (∀ e : H, e.1.ncard ≤ R) →
      ∀ D : ℕ, n ≤ 2 * D → D ≤ n → (∀ v, (H.incidentEdges v).ncard ≤ D) →
      ∀ (I P : Type) [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P],
      ∀ B : I → Finset (Fin n),
        (Pairwise fun i j ↦ Disjoint (B i) (B j)) → (∀ i, n / t ≤ (B i).card) →
        (∀ i v, v ∈ B i → (H.incidentEdges v).ncard ≤ D - n / s) →
        ∀ F : H → Finset P, (∀ e, ((F e).card : ℝ) ≤ delta * n) →
          (1 + epsilon) * (D : ℝ) ≤ Fintype.card P →
          ∃ c : H.EdgeColoring P, (∀ e, c e ∉ F e) ∧
            ∀ i a, n / (16 * s * t) ≤
              (B i \ (H.coveredVertices {e | c e = a}).toFinset).card := by
  classical
  obtain ⟨delta, hdelta, D₀, hround⟩ :=
    bounded_approximate_buffered_coloring R 4 hR epsilon hepsilon
  obtain ⟨M, D₁, hcodegree⟩ := exists_codegree_parameter delta hdelta
  let Dmin := max D₀ (max D₁ 1)
  let overhead := 2 * R + (2 * R) * (2 * R * M)
  let N := max s (max (2 * Dmin) ((16 * s * t) * (overhead + 1)))
  refine ⟨delta / 2, by positivity, N, ?_⟩
  intro n hn H hlinear hmax D hDlow hDhigh hdegree I P _ _ _ _ B hB hBsize hlow F hF hpalette
  let q := n / (16 * s * t)
  let p : I → ℕ := fun i ↦ (B i).card - q
  let T : I → ℕ := fun i ↦ (B i).card * (D - n / s)
  have hspos : 0 < s := by omega
  have hDmin : Dmin ≤ D := by
    have h : 2 * Dmin ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    omega
  have hD₀ : D₀ ≤ D := (le_max_left _ _).trans hDmin
  have hD₁ : D₁ ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hDmin
  have hDpos : 0 < D := ((le_max_right _ _).trans (le_max_right _ _)).trans hDmin
  have hns : s ≤ n := (le_max_left _ _).trans hn
  have hq : overhead + 1 ≤ q := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 16 * s * t)).mpr
    have h : (16 * s * t) * (overhead + 1) ≤ n :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    simpa only [Nat.mul_comm] using h
  have hqB : ∀ i, q ≤ (B i).card := by
    intro i
    have h := scaled_floor_le_div n (16 * s) t ht
    change (16 * s) * q ≤ n / t at h
    have hsize := hBsize i
    nlinarith only [h, hsize, hs]
  obtain ⟨L, hL, hLsmall, hDM⟩ := hcodegree D hD₁ hDpos
  have hbound : H.finiteModel.IsBounded R := by
    intro e
    simpa only [H.finiteModel_support_card] using hmax e
  have hsumB : (∑ i : I, (B i).card) ≤ n := by
    have h := sum_inter_card_le_of_disjoint (univ : Finset (Fin n)) B hB
    simpa only [univ_inter, card_univ, Fintype.card_fin] using h
  have hvertices : H.finiteModel.vertexSet.card + (∑ i : I, p i) ≤ 4 * D := by
    have hsum : (∑ i : I, p i) ≤ ∑ i : I, (B i).card :=
      sum_le_sum (fun i _ ↦ Nat.sub_le _ _)
    rw [H.finiteModel_vertex_card, Fintype.card_fin]
    omega
  have hdegree' : ∀ v ∈ H.finiteModel.vertexSet, H.finiteModel.edgeDegree v ≤ D := by
    intro v _
    simpa only [H.finiteModel_edgeDegree] using hdegree v
  have hpair : ∀ u ∈ H.finiteModel.vertexSet, ∀ v ∈ H.finiteModel.vertexSet, u ≠ v →
      H.finiteModel.edgePairDegree u v ≤ L := by
    intro u _ v _ huv
    exact (H.finiteModel_edgePairDegree_le_one hlinear huv).trans hL
  have htotal : ∀ i, (∑ e : H, (H.finiteModel.support e ∩ B i).card) ≤ T i := by
    apply buffered_coloring_total_demand_of_low_degree
    intro i v hv
    simpa only [H.finiteModel_edgeDegree] using hlow i v hv
  have hroom : ∀ i, T i / D + 2 * R + (2 * R) * ((2 * R) * D / L) < p i := by
    intro i
    exact buffer_capacity_room n D (B i).card R L M s t hs ht hns hDpos hDlow hDhigh
      (hBsize i) hDM hq
  have hF' : ∀ e, ((F e).card : ℝ) ≤ delta * D := by
    intro e
    have hDlowR : (n : ℝ) ≤ 2 * D := by exact_mod_cast hDlow
    have hmul := mul_le_mul_of_nonneg_left hDlowR hdelta.le
    exact (hF e).trans (by nlinarith only [hmul])
  obtain ⟨c, hcF, hcBuffer⟩ := hround (Fin n) H I P H.finiteModel D L B p T F
    hD₀ hL hLsmall hbound hvertices hdegree' hpair hB htotal hroom hF' hpalette
  refine ⟨H.edgeColoringOfFiniteModel c, hcF, ?_⟩
  intro i a
  have hcap := hcBuffer i a
  have hp : (B i).card - p i = q := by dsimp only [p]; have := hqB i; omega
  rw [hp] at hcap
  have hset : B i \ ((univ.filter fun e ↦ c e = a).biUnion
        fun e ↦ H.finiteModel.support e ∩ B i) =
      B i \ (H.coveredVertices {e | (H.edgeColoringOfFiniteModel c) e = a}).toFinset := by
    ext v
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hv, hnot⟩
      refine ⟨hv, ?_⟩
      intro hcov
      have hcov' := Set.mem_toFinset.mp hcov
      obtain ⟨e, he⟩ := Set.mem_iUnion.mp hcov'
      obtain ⟨hea, hve⟩ := Set.mem_iUnion.mp he
      apply hnot
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hea⟩,
        mem_inter.mpr ⟨(H.finiteModel_mem_support e v).mpr hve, hv⟩⟩
    · rintro ⟨hv, hnot⟩
      refine ⟨hv, ?_⟩
      intro hcov
      obtain ⟨e, he, hve⟩ := mem_biUnion.mp hcov
      apply hnot
      apply Set.mem_toFinset.mpr
      exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨(mem_filter.mp he).2,
        (H.finiteModel_mem_support e v).mp (mem_inter.mp hve).1⟩⟩
  simpa only [hset] using hcap
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
open scoped Classical
theorem eventually_buffered_coloring_around_large_palette (R s t : ℕ)
    (hR : 0 < R) (hs : 2 ≤ s) (ht : 0 < t) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ ell N : ℕ, 2 ≤ ell ∧ ∀ n : ℕ, N ≤ n →
      ∀ L K : SetHypergraph (Fin n), L.IsLinear → K.IsLinear →
      ∀ m : ℕ, ∀ color : L.EdgeColoring (Fin m), ∀ palette : Finset (Fin m),
        (∀ e : L, color e ∈ palette → ell * R ≤ e.1.ncard) →
        (∀ e : K, e.1.ncard ≤ R) → ∀ D : ℕ, n ≤ 2 * D → D ≤ n →
        (∀ v, (K.incidentEdges v).ncard ≤ D) →
        ∀ (I : Type) [Fintype I] [DecidableEq I], ∀ B : I → Finset (Fin n),
          (Pairwise fun i j ↦ Disjoint (B i) (B j)) → (∀ i, n / t ≤ (B i).card) →
          (∀ i v, v ∈ B i → (K.incidentEdges v).ncard ≤ D - n / s) →
          (1 + epsilon) * (D : ℝ) ≤ palette.card →
          ∃ c : K.EdgeColoring palette,
            (∀ e : K, ∀ f : L, (e.1 ∩ f.1).Nonempty → (c e).1 ≠ color f) ∧
            ∀ i a, n / (16 * s * t) ≤
              (B i \ (K.coveredVertices {e | c e = a}).toFinset).card := by
  classical
  obtain ⟨delta, hdelta, N, hN⟩ :=
    eventually_bounded_rank_buffered_lists R s t hR hs ht epsilon hepsilon
  obtain ⟨ell, hell, hsep⟩ := exists_rank_separation_for_forbidden_colors R hR delta hdelta
  refine ⟨ell, N, hell, ?_⟩
  intro n hn L K hL hK m color palette hmin hmax D hDlow hDhigh hdegree I _ _ B
    hB hBsize hlow hpalette
  let F : K → Finset palette := fun e ↦ L.forbiddenReservedColors color e.1 palette
  have hF : ∀ e, ((F e).card : ℝ) ≤ delta * n :=
    fun e ↦ hsep n L hL m color palette hmin e.1 (hmax e)
  obtain ⟨c, hcF, hbuffer⟩ := hN n hn K hK hmax D hDlow hDhigh hdegree I palette B
    hB hBsize hlow F hF (by simpa only [Fintype.card_coe] using hpalette)
  refine ⟨c, ?_, hbuffer⟩
  intro e f hinter heq
  exact hcF e (mem_filter.mpr ⟨mem_univ _, f, heq.symm, hinter⟩)
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem eventually_complete_saved_palette_with_blocks (r s t L : ℕ)
    (hr : 3 ≤ r) (hs : 2 ≤ s) (ht : 0 < t) (hL : 0 < L) :
    ∃ ell N : ℕ, 2 ≤ ell ∧ ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, 4 ≤ k → ∀ H : SetHypergraph (Fin n), H.IsLinear →
      (∀ e : H, 2 ≤ e.1.ncard) →
      ∀ m : ℕ, ∀ color : (H.rankAtLeast r).EdgeColoring (Fin m),
      ∀ S : Finset (Fin m), S.Nonempty → ∀ A d₀ dY d delta : ℕ,
      (H.rankAtLeast r).IsCoverBoundedColoring color A →
      (∀ a, a ∉ S → ((H.rankAtLeast r).coveredVertices {e | color e = a}).ncard ≤ A) →
      (∀ e : H.rankAtLeast r, color e ∉ S → ell * r ≤ e.1.ncard) →
      2 ≤ n / L → 8 * (n / L) < n / k →
      m + (n / k - 8 * (n / L)) = n → 2 * (S.card + n / k) ≤ n →
      4 * S.card ≤ d₀ → 4 * (S.card + n / s) ≤ dY →
      delta ≤ d₀ → d₀ < dY → d₀ + n / k + n / L ≤ d →
      9 * k * (n / L) + k ≤ delta →
      A + 2 * delta + 9 * (n / L) + 1 ≤ n / (16 * s * t) →
      ∀ Y : Set (Fin n), (∀ v ∈ Y, dY ≤ (H.twoGraph.neighborSet v)ᶜ.ncard) →
      2 * A ≤ Y.ncard + 1 → 2 * (d + S.card) + 1 ≤ Y.ncard →
      ∀ z : Fin n → Fin k,
      (∀ v, (H.twoGraph.neighborSet v).ncard ≤
        k * (((insideBlocks H.twoGraph z).neighborSet v).ncard + n / L)) →
      (∀ v, k * ((insideBlocks H.twoGraph z).neighborSet v).ncard ≤
        (H.twoGraph.neighborSet v).ncard + k * (n / L)) →
      (∀ a, n / t ≤ (Y.toFinset.filter fun v ↦ z v = a).card) → H.EdgeColorable n := by
  classical
  have heps : (0 : ℝ) < 1 / (2 * L) := by positivity
  obtain ⟨ell, N, hell, hcoloring⟩ := eventually_buffered_coloring_around_large_palette
    r s t (by omega) hs ht (1 / (2 * L)) heps
  refine ⟨ell, max N L, hell, ?_⟩
  intro n hn k hk H hlinear hmin m color S hS A d₀ dY d delta hbounded hold hlarge
    he hf hm hroom hsmall hYroom hdeltad hd₀Y hd hdelta hbufferRoom Y hY htrace hinit
    z hresLow hresUp hblocks
  let e := n / L
  let f := n / k
  let fresh := f - 8 * e
  let D := n - S.card - f + 2 * e
  let J := H.rankAtLeast r
  let R := insideBlocks H.twoGraph z
  let U₀ : Set (Fin n) := {v | (H.twoGraph.neighborSet v)ᶜ.ncard ≤ d₀}
  let U : Set (Fin n) := {v | (H.twoGraph.neighborSet v)ᶜ.ncard ≤ delta}
  have hsum (v : Fin n) : (H.twoGraph.neighborSet v).ncard +
      (H.twoGraph.neighborSet v)ᶜ.ncard = n := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Set.ncard_add_ncard_compl (H.twoGraph.neighborSet v)
  have hUsub : U ⊆ U₀ := fun _ hv ↦ hv.trans hdeltad
  have hUY₀ : Disjoint U₀ Y := Set.disjoint_left.mpr (by
    intro v hv hvY
    have hy := hY v hvY
    change (H.twoGraph.neighborSet v)ᶜ.ncard ≤ d₀ at hv
    omega)
  have hUY : Disjoint U Y := hUY₀.mono_left hUsub
  have hJH : J ⊆ H := fun _ h ↦ h.1
  obtain ⟨bad, hbad, hbadBuffer⟩ := J.exists_exceptional_color_with_buffer
    (H.rankAtLeast_linear hlinear r) color A hbounded Y htrace S hS d hinit
  have hmissing₀ : ∀ u ∈ U₀, ((H.twoGraph \ R).neighborSet u)ᶜ.ncard ≤ d := by
    intro u hu
    have h := missing_neighbors_after_edge_use H.twoGraph R Set.univ u
    have huniv (T : Set (Fin n)) : Set.univ \ T = Tᶜ := by ext v; simp
    simp only [huniv] at h
    have hRupper := reservoir_degree_upper n k e _ _ (by omega)
      (by have := hsum u; omega) (hresUp u)
    change (H.twoGraph.neighborSet u)ᶜ.ncard ≤ d₀ at hu
    change (R.neighborSet u).ncard ≤ f + e at hRupper
    omega
  obtain ⟨J₀, c₀, hJJ₀, hJ₀H, hagree, hnonSpecial, hsame, hspecial, hload, Z,
    hindependent, hbadCover⟩ := H.exists_special_palette_initialization J hJH
      (fun e ↦ hr.trans e.2.2) m color S bad hbad R U₀ Y hUY₀ d hmissing₀ hbadBuffer
  let K := H.outsideReservoir J₀ R
  have hJ₀linear : J₀.IsLinear := fun {_} he {_} hf hne ↦ hlinear (hJ₀H he) (hJ₀H hf) hne
  have hKlinear : K.IsLinear := fun {_} he {_} hf hne ↦ hlinear he.1 hf.1 hne
  have hKmax : ∀ x : K, x.1.ncard ≤ r := by
    intro x
    by_contra hx
    exact x.2.2 (Or.inl (hJJ₀ ⟨x.2.1, by omega⟩))
  have hdeg := H.outsideReservoir_degree_bounds n k e d₀ dY (n / s) hk he J₀ hJ₀H
    hlinear hmin R (insideBlocks_le _ _) hresLow hload m c₀ S bad
    (fun v hv a ha hne ↦ hspecial a ha hne hv) (by omega) hsmall hYroom
  have hpal := saving_palette_arithmetic n S.card f e hroom (Nat.le_of_lt hf)
  dsimp only at hpal
  have hmEq : m = n - fresh := by dsimp only [fresh, f, e]; omega
  have hDlow : n ≤ 2 * D := hpal.2.2.2.1
  have hDhigh : D ≤ n := hpal.2.2.2.2.1
  have hp : m - S.card = D + 6 * e := by
    have h := hpal.2.2.2.2.2
    change n - fresh - S.card = D + 6 * e at h
    omega
  let palette : Finset (Fin m) := univ \ S
  have hpaletteCard : palette.card = m - S.card := by
    simp only [palette, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hpaletteSize : (1 + 1 / (2 * (L : ℝ))) * D ≤ palette.card := by
    rw [hpaletteCard, hp]
    exact saving_approximate_palette_slack n L D e hL hDhigh rfl ((le_max_right _ _).trans hn)
  have hactiveRank : ∀ x : J₀, c₀ x ∈ palette → ell * r ≤ x.1.ncard := by
    intro x hx
    have hnot : c₀ x ∉ S := (mem_sdiff.mp hx).2
    have hxJ := hnonSpecial x hnot
    have heq := hagree ⟨x.1, hxJ⟩ x.2
    exact hlarge ⟨x.1, hxJ⟩ (by simpa only [← heq] using hnot)
  let blocks : Fin k → Finset (Fin n) := fun a ↦ Y.toFinset.filter fun v ↦ z v = a
  have hblockDis : Pairwise fun i j ↦ Disjoint (blocks i) (blocks j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    exact hij ((mem_filter.mp hvi).2.symm.trans (mem_filter.mp hvj).2)
  obtain ⟨cK, hcross, hbuffer⟩ := hcoloring n ((le_max_left _ _).trans hn) J₀ K
    hJ₀linear hKlinear m c₀ palette hactiveRank hKmax D hDlow hDhigh hdeg.1
    (Fin k) blocks hblockDis hblocks
    (fun _ v hv ↦ hdeg.2 v (hY v (Set.mem_toFinset.mp (mem_filter.mp hv).1))) hpaletteSize
  have hfresh : 0 < fresh := by dsimp only [fresh, f, e]; omega
  have hanswer : H.EdgeColorable (m + fresh) := by
    apply H.edgeColorable_of_buffered_outside_reservoir J₀ hJ₀H hlinear hmin m fresh
      hfresh (by simpa only [Fintype.card_fin] using hm.symm) c₀ palette bad U Y Z hUY z
      cK hcross A delta 1 (delta + 9 * e) ?_ (fun _ hv ↦ hv) (fun v _ ↦ hload v)
      ?_ ?_ ?_ ?_ hindependent
    · intro a ha
      have hnot := (mem_sdiff.mp ha).2
      rw [hsame a hnot]
      exact hold a hnot
    · intro v hv
      apply reservoir_request_bound n k e delta _ _ m (by omega)
        (by have := hsum v; omega) (hresUp v) ?_ (Nat.le_of_lt hf) hm
      have := hsum v
      change (H.twoGraph.neighborSet v)ᶜ.ncard ≤ delta at hv
      omega
    · intro j a
      have hb := hbuffer j a
      have hset : ((Y ∩ {v | z v = j}) \ K.coveredVertices {x | cK x = a}).toFinset =
          blocks j \ (K.coveredVertices {x | cK x = a}).toFinset := by
        ext v
        simp only [Set.mem_toFinset, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          mem_sdiff, blocks, mem_filter]
      rw [Set.ncard_eq_toFinset_card', hset]
      exact (by dsimp only [e]; omega : A + delta + 1 + (delta + 9 * e) ≤ n / (16 * s * t)).trans hb
    · intro a ha v hv hex
      have haS : a ∈ S := by
        by_contra h
        exact ha (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      rcases hex with hvZ | hne
      · by_cases hab : a = bad
        · subst a
          exact hbadCover v hvZ
        · exact hspecial a haS hab (hUsub hv)
      · exact hspecial a haS hne (hUsub hv)
    · intro v hv
      apply reservoir_outside_degree_bound n k e delta _ _ (by omega) (hresUp v)
        ?_ hdelta (Nat.le_of_lt hf)
      have := hsum v
      change ¬(H.twoGraph.neighborSet v)ᶜ.ncard ≤ delta at hv
      omega
  simpa only [show m + fresh = n from hm] using hanswer
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
open _root_.SimpleGraph
open scoped Classical
def mediumMinimumSize (a b : ℕ) : ℕ := 16 * a * (16 * b ^ 4) + 1
theorem eventually_edgeColorable_of_many_missing_pairs
    (eventually_colorable_or_controlled_saving : ∀ B₀ : ℕ, ∃ b : ℕ, 655360 < b ∧ B₀ ≤ b ∧
      ∀ a u ell : ℕ, 512 ≤ a → 0 < u →
      ∃ R N : ℕ, ell * mediumMinimumSize a b ≤ R ∧ mediumMinimumSize a b < R ∧
        ∀ n : ℕ, N ≤ n → ∀ H : SetHypergraph (Fin n), H.IsLinear →
          (∀ e : H, 2 ≤ e.1.ncard) →
          H.EdgeColorable n ∨
          (∃ color : (H.rankAtLeast (mediumMinimumSize a b)).EdgeColoring
              (Fin (n - n / (4 * b ^ 4))),
            ∃ palette : Finset (Fin (n - n / (4 * b ^ 4))),
              palette.card = n / (4 * b ^ 4) ∧
              (H.rankAtLeast (mediumMinimumSize a b)).HasControlledMediumPalette
                color palette R (16 * (n / u)) (n / a)))
    (s : ℕ) (hs : 0 < s) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : SetHypergraph (Fin n), H.IsLinear →
      (∀ e : H, 2 ≤ e.1.ncard) → n ^ 2 ≤ s * H.missingOrderedPairs.card →
      H.EdgeColorable n := by
  classical
  obtain ⟨b, hb, hbs, hsaving⟩ := eventually_colorable_or_controlled_saving (2048 * s)
  have hbpos : 0 < b := by omega
  have hbpow : b ≤ b ^ 4 := Nat.le_self_pow (by omega) b
  let B := 4 * b ^ 4
  let k := 64 * b ^ 4
  let t := 64 * s * k
  let Q := 16 * (1024 * s) * t
  let w := 8 * Q
  let high := 256 * Q
  let L := 100 * k * high + t
  let r := mediumMinimumSize w b
  have hBpos : 0 < B := by dsimp only [B]; positivity
  have hkpos : 0 < k := by dsimp only [k]; positivity
  have htpos : 0 < t := by dsimp only [t]; positivity
  have hQpos : 0 < Q := by dsimp only [Q]; positivity
  have hwpos : 0 < w := by dsimp only [w]; positivity
  have hhighpos : 0 < high := by dsimp only [high]; positivity
  have hLpos : 0 < L := by dsimp only [L]; positivity
  have hBlarge : 2048 * s ≤ B := by dsimp only [B]; omega
  have hklarge : 128 * s ≤ k := by dsimp only [k]; omega
  have hk4 : 4 ≤ k := by omega
  have hBk : B ≤ k := by dsimp only [B, k]; omega
  have htlarge : 8 * s * k ≤ t :=
    Nat.mul_le_mul_right k (Nat.mul_le_mul_right s (by norm_num : 8 ≤ 64))
  have hwlarge : 512 ≤ w := by
    have hp := Nat.mul_le_mul hs htpos
    dsimp only [w, Q]
    nlinarith only [hp]
  have hr : 3 ≤ r := by
    have hp : 0 < b ^ 4 := pow_pos hbpos _
    dsimp only [r, mediumMinimumSize]
    nlinarith only [hp, hwlarge]
  obtain ⟨ell, N₀, _, hcomplete⟩ := eventually_complete_saved_palette_with_blocks r
    (1024 * s) t L hr (by omega) htpos hLpos
  obtain ⟨R, N₁, hR, _, hsave⟩ := hsaving w (16 * w) ell hwlarge (by positivity)
  obtain ⟨N₂, hpartition⟩ := eventually_exists_integer_block_reservoir k L hkpos hLpos
  let N := N₀ + N₁ + N₂ + 2 * L + high + 32 * s + w + B + 2048 * s * (4 * w ^ 2) + 1
  refine ⟨N, ?_⟩
  intro n hn H hlinear hmin hmissing
  have hn₀ : N₀ ≤ n := by dsimp only [N] at hn; omega
  have hn₁ : N₁ ≤ n := by dsimp only [N] at hn; omega
  have hn₂ : N₂ ≤ n := by dsimp only [N] at hn; omega
  have hnw : w ≤ n := by dsimp only [N] at hn; omega
  have hnB : B ≤ n := by dsimp only [N] at hn; omega
  have hnC : 2048 * s * (4 * w ^ 2) ≤ n := by dsimp only [N] at hn; omega
  have hnparams : max (2 * L) (max high (32 * s)) ≤ n := by dsimp only [N] at hn; omega
  have hnpos : 0 < n := hwpos.trans_le hnw
  rcases hsave n hn₁ H hlinear hmin with hdone | ⟨old, oldPalette, holdCard, holdControl⟩
  · exact hdone
  let fresh := n / k - 8 * (n / L)
  let m := n - fresh
  have hm : n - n / B ≤ m := by
    have hf : fresh ≤ n / B := (Nat.sub_le _ _).trans (Nat.div_le_div_left hBk hBpos)
    exact Nat.sub_le_sub_left hf n
  obtain ⟨color, S, hS, hSsize, hbounded, hnormal, hlarge⟩ :=
    (H.rankAtLeast r).exists_lifted_controlled_saving_palette n w B m R hwpos hBpos hnw hnB
      (H.rankAtLeast_linear hlinear r) old oldPalette holdCard holdControl hm
  have hScount : S.card ≤ n / (1024 * s) :=
    saving_special_count_bound n s B (4 * w ^ 2) S.card hs hBlarge hnC hSsize
  have hnum : SavingNumericalBounds n s k t w high L S.card :=
    saving_numerical_bounds n s k t w high L S.card hs htpos hklarge htlarge le_rfl le_rfl
      (by dsimp only [L]; omega) (by dsimp only [L]; omega) hnparams hScount
  let Y := degreeOutliers H.twoGraph (n / (4 * s))
  have hYsize : n / (4 * s) ≤ Y.ncard :=
    H.low_degree_buffer_card_lower n s hnpos hmissing
  have hY : ∀ v ∈ Y, n / (4 * s) ≤ (H.twoGraph.neighborSet v)ᶜ.ncard := by
    intro v hv
    have hsum := Set.ncard_add_ncard_compl (H.twoGraph.neighborSet v)
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    change (H.twoGraph.neighborSet v).ncard + n / (4 * s) < Fintype.card (Fin n) at hv
    simp only [Fintype.card_fin] at hv
    omega
  obtain ⟨z, hzLow, hzUp, hzY⟩ := hpartition n hn₂ H.twoGraph Y
  have hblocks : ∀ a, n / t ≤ (Y.toFinset.filter fun v ↦ z v = a).card := by
    intro a
    have hl := hnum.blockRoom.trans (hYsize.trans (hzY a))
    have h := Nat.le_of_mul_le_mul_left hl hkpos
    omega
  apply hcomplete n hn₀ k hk4 H hlinear hmin m color S hS (n / w) (n / (32 * s))
    (n / (4 * s)) (n / (16 * s)) (n / high) hbounded hnormal
    (fun e he ↦ hR.trans (hlarge e he)) hnum.degreeError hnum.freshPositive ?_
    hnum.paletteRoom hnum.specialSmall hnum.bufferDegreeRoom hnum.highSubset
    hnum.highLowDisjoint hnum.initialMissing hnum.finalDegreeRoom hnum.repairBuffer
    Y hY (hnum.traceRoom.trans (Nat.add_le_add_right hYsize 1))
    (hnum.specialBuffer.trans hYsize) z hzLow hzUp hblocks
  exact Nat.sub_add_cancel ((Nat.sub_le _ _).trans (Nat.div_le_self n k))
end Erdos19.SetHypergraph
end

end


theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R2_H3_R1.H2 := by
  intro hPS_raw hbranch_raw s hs
  have hPS : Erdos76.NearRegularPippengerSpencerEdgeColoring := by
    intro k hk ε hε
    obtain ⟨δ, hδ, D₀, hD⟩ := hPS_raw k hk ε hε
    refine ⟨δ, hδ, D₀, ?_⟩
    intro V E _ _ _ H D hD₀ hunif hlow hhigh hpair
    obtain ⟨q, hqpos, hqle, c, hc⟩ :=
      hD V E H.vertexSet H.support H.support_subset_vertexSet D hD₀ hunif hlow hhigh hpair
    refine ⟨q, hqpos, hqle, ⟨SimpleGraph.Coloring.mk c ?_⟩⟩
    intro e f hadj
    exact hc e f hadj.1 (Finset.not_disjoint_iff_nonempty_inter.mp hadj.2)
  haveI : Fact Erdos76.NearRegularPippengerSpencerEdgeColoring := ⟨hPS⟩
  have hbranch : ∀ B₀ : ℕ, ∃ b : ℕ, 655360 < b ∧ B₀ ≤ b ∧
      ∀ a u ell : ℕ, 512 ≤ a → 0 < u →
      ∃ R N : ℕ, ell * Erdos19.SetHypergraph.mediumMinimumSize a b ≤ R ∧
        Erdos19.SetHypergraph.mediumMinimumSize a b < R ∧
        ∀ n : ℕ, N ≤ n → ∀ H : Erdos19.SetHypergraph (Fin n), H.IsLinear →
          (∀ e : H, 2 ≤ e.1.ncard) →
          H.EdgeColorable n ∨
          (∃ color : (H.rankAtLeast (Erdos19.SetHypergraph.mediumMinimumSize a b)).EdgeColoring
              (Fin (n - n / (4 * b ^ 4))),
            ∃ palette : Finset (Fin (n - n / (4 * b ^ 4))),
              palette.card = n / (4 * b ^ 4) ∧
              (H.rankAtLeast (Erdos19.SetHypergraph.mediumMinimumSize a b)).HasControlledMediumPalette
                color palette R (16 * (n / u)) (n / a)) := by
    intro B₀
    obtain ⟨b, hb1, hb2, hinner⟩ := hbranch_raw B₀
    refine ⟨b, hb1, hb2, ?_⟩
    intro a u ell ha hu
    obtain ⟨R, N, hR1, hR2, hN⟩ := hinner a u ell ha hu
    refine ⟨R, N, hR1, hR2, ?_⟩
    intro n hn Hset hlin hsize
    classical
    let H : Finset (Finset (Fin n)) := Finset.univ.filter fun A => (A : Set (Fin n)) ∈ Hset
    have hmemH (A : Finset (Fin n)) : A ∈ H ↔ (A : Set (Fin n)) ∈ Hset := by simp [H]
    have hlinH : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 := by
      intro A hA B hB hne
      have hneS : (A : Set (Fin n)) ≠ (B : Set (Fin n)) := fun h => hne (Finset.coe_injective h)
      have hsub := hlin ((hmemH A).mp hA) ((hmemH B).mp hB) hneS
      rw [Finset.card_le_one]
      intro x hx y hy
      exact hsub (by simp [Finset.mem_inter.mp hx]) (by simp [Finset.mem_inter.mp hy])
    have hsizeH : ∀ A ∈ H, 2 ≤ A.card := by
      intro A hA
      have := hsize ⟨(A : Set (Fin n)), (hmemH A).mp hA⟩
      rwa [Set.ncard_coe_finset] at this
    rcases hN n hn H hlinH hsizeH with ⟨c, hc⟩ | ⟨c, hc, P, hPcard, hPsmall, hPcov, hPout⟩
    · left
      refine ⟨⟨fun e => c e.1.toFinset, ?_⟩⟩
      intro e f hef hinter
      have he : e.1.toFinset ∈ H := by rw [hmemH, Set.coe_toFinset]; exact e.2
      have hf : f.1.toFinset ∈ H := by rw [hmemH, Set.coe_toFinset]; exact f.2
      have hne : e.1.toFinset ≠ f.1.toFinset := by
        intro heq; apply hef; apply Subtype.ext
        simpa [Set.coe_toFinset] using congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) heq
      have hint : (e.1.toFinset ∩ f.1.toFinset).Nonempty := by
        obtain ⟨x, hx1, hx2⟩ := hinter
        exact ⟨x, Finset.mem_inter.mpr ⟨Set.mem_toFinset.mpr hx1, Set.mem_toFinset.mpr hx2⟩⟩
      exact hc _ he _ hf hne hint
    · right
      let r := Erdos19.SetHypergraph.mediumMinimumSize a b
      let J := H.filter fun A => r ≤ A.card
      let Jset := Hset.rankAtLeast r
      have hmemJ (e : Jset) : e.1.toFinset ∈ J := by
        rw [Finset.mem_filter, hmemH, Set.coe_toFinset]
        exact ⟨e.2.1, by simpa [Set.ncard_eq_toFinset_card'] using e.2.2⟩
      let col : Jset.EdgeColoring (Fin (n - n / (4 * b ^ 4))) :=
        ⟨fun e => c e.1.toFinset, by
          intro e f hef hinter
          have hne : e.1.toFinset ≠ f.1.toFinset := by
            intro heq; apply hef; apply Subtype.ext
            simpa [Set.coe_toFinset] using congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) heq
          have hint : (e.1.toFinset ∩ f.1.toFinset).Nonempty := by
            obtain ⟨x, hx1, hx2⟩ := hinter
            exact ⟨x, Finset.mem_inter.mpr ⟨Set.mem_toFinset.mpr hx1, Set.mem_toFinset.mpr hx2⟩⟩
          exact hc _ (hmemJ e) _ (hmemJ f) hne hint⟩
      have hcovEq (x : Fin (n - n / (4 * b ^ 4))) :
          (Jset.coveredVertices {e | col.color e = x}).ncard =
            ((J.filter fun A => c A = x).biUnion id).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext v
        simp only [Erdos19.SetHypergraph.coveredVertices, Set.mem_setOf_eq, Finset.coe_biUnion,
          Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, id_eq]
        constructor
        · rintro ⟨e, hec, hv⟩
          exact ⟨e.1.toFinset, ⟨hmemJ e, hec⟩, Set.mem_toFinset.mpr hv⟩
        · rintro ⟨A, ⟨hAJ, hAc⟩, hv⟩
          have hAH : (A : Set (Fin n)) ∈ Hset := (hmemH A).mp (Finset.mem_filter.mp hAJ).1
          have hAr : r ≤ (A : Set (Fin n)).ncard := by
            rw [Set.ncard_coe_finset]; exact (Finset.mem_filter.mp hAJ).2
          refine ⟨⟨(A : Set (Fin n)), hAH, hAr⟩, ?_, hv⟩
          simpa [col] using hAc
      have hfibEq (x : Fin (n - n / (4 * b ^ 4))) :
          ({e : Jset | col.color e = x} : Set Jset).ncard = (J.filter fun A => c A = x).card := by
        have hbij : ({e : Jset | col.color e = x} : Set Jset).ncard =
            ((J.filter fun A => c A = x) : Set (Finset (Fin n))).ncard := by
          apply Set.ncard_congr (fun e _ => e.1.toFinset)
          · intro e he
            exact Finset.mem_filter.mpr ⟨hmemJ e, he⟩
          · intro e1 _ e2 _ heq
            apply Subtype.ext
            simpa [Set.coe_toFinset] using congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) heq
          · intro A hA
            have hAJ := (Finset.mem_filter.mp hA).1
            have hAc := (Finset.mem_filter.mp hA).2
            have hAH : (A : Set (Fin n)) ∈ Hset := (hmemH A).mp (Finset.mem_filter.mp hAJ).1
            have hAr : r ≤ (A : Set (Fin n)).ncard := by
              rw [Set.ncard_coe_finset]; exact (Finset.mem_filter.mp hAJ).2
            refine ⟨⟨(A : Set (Fin n)), hAH, hAr⟩, ?_, by simp⟩
            simpa [col] using hAc
        rw [hbij, Set.ncard_coe_finset]
      refine ⟨col, P, hPcard, ?_, ?_, ?_⟩
      · intro e he
        exact hPsmall e.1.toFinset (hmemJ e) (by simpa [Set.ncard_eq_toFinset_card'] using he)
      · intro x hx
        rw [hcovEq x]
        exact hPcov x hx
      · intro x hx
        rw [hfibEq x, hcovEq x]
        exact hPout x hx
  obtain ⟨N, hN⟩ := Erdos19.SetHypergraph.eventually_edgeColorable_of_many_missing_pairs hbranch s hs
  refine ⟨max N 1, ?_⟩
  intro n hn H hlin hsize hmiss
  have hnpos : 0 < n := (le_max_right N 1).trans hn
  let Hset : Erdos19.SetHypergraph (Fin n) := {A : Set (Fin n) | ∃ B ∈ H, (B : Set (Fin n)) = A}
  have hlinS : Hset.IsLinear := by
    intro A hA B hB hne
    rcases hA with ⟨A₀, hA₀, rfl⟩
    rcases hB with ⟨B₀, hB₀, rfl⟩
    have hne₀ : A₀ ≠ B₀ := fun h => hne (by subst h; rfl)
    have hinter : ((A₀ : Set (Fin n)) ∩ (B₀ : Set (Fin n))) = ((A₀ ∩ B₀ : Finset (Fin n)) : Set (Fin n)) := by
      simp [Finset.coe_inter]
    rw [hinter]
    intro x hx y hy
    exact Finset.card_le_one.mp (hlin A₀ hA₀ B₀ hB₀ hne₀) x hx y hy
  have hsizeS : ∀ e : Hset, 2 ≤ e.1.ncard := by
    rintro ⟨A, B, hB, rfl⟩
    rw [Set.ncard_coe_finset]
    exact hsize B hB
  have hmissS : Hset.missingOrderedPairs.card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin n)) ∉ H)).card := by
    congr 1
    ext p
    simp only [Erdos19.SetHypergraph.missingOrderedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Erdos19.SetHypergraph.twoGraph_adj, not_and, Hset, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hne, hnot⟩
      refine ⟨hne, fun hmem => hnot hne ⟨{p.1, p.2}, hmem, by simp⟩⟩
    · rintro ⟨hne, hnot⟩
      refine ⟨hne, fun _ ⟨B, hB, hBeq⟩ => hnot ?_⟩
      have : B = {p.1, p.2} := by
        ext x
        have hx := congrArg (fun S : Set (Fin n) => x ∈ S) hBeq
        simpa using hx
      exact this ▸ hB
  obtain ⟨col⟩ := hN n ((le_max_left N 1).trans hn) Hset hlinS hsizeS (hmissS ▸ hmiss)
  classical
  refine ⟨fun A => if hA : A ∈ H then col.color ⟨(A : Set (Fin n)), ⟨A, hA, rfl⟩⟩ else ⟨0, hnpos⟩, ?_⟩
  intro A hA B hB hAB hinter
  simp only [dif_pos hA, dif_pos hB]
  apply col.valid
  · intro heq
    apply hAB
    have := congrArg Subtype.val heq
    exact Finset.coe_injective this
  · obtain ⟨x, hx⟩ := hinter
    exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
