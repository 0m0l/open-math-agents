import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R2
import Mathlib

-- Proof of Erdos19.erdos_19.variants.large_n.R2.H2 (near-complete case, given Pippenger-Spencer)
-- Adapted from https://github.com/plby/lean-proofs (Apache-2.0), src/latest/ErdosProblems/Erdos19/NearCompleteColoring.lean and dependencies.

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
def IsFractionalMatching (H : FiniteHypergraph V E) (w : E → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ ∀ v ∈ H.vertexSet, H.vertexLoad w v ≤ 1
def PairCodegreeLT (H : FiniteHypergraph V E) (w : E → ℝ) (δ : ℝ) : Prop :=
  ∀ x y, x ≠ y → H.pairLoad w x y < δ
def IsMatching (H : FiniteHypergraph V E) (M : Finset E) : Prop :=
  (M : Set E).Pairwise fun e f ↦ Disjoint (H.support e) (H.support f)
omit [DecidableEq E] in
lemma IsFractionalMatching.nonneg {H : FiniteHypergraph V E} {w : E → ℝ}
    (hw : H.IsFractionalMatching w) (e : E) : 0 ≤ w e := by
  classical
  exact hw.1 e
omit [DecidableEq E] in
lemma IsFractionalMatching.vertexLoad_le_one
    {H : FiniteHypergraph V E} {w : E → ℝ}
    (hw : H.IsFractionalMatching w) {v : V} (hv : v ∈ H.vertexSet) :
    H.vertexLoad w v ≤ 1 := by
  classical
  exact hw.2 v hv
omit [DecidableEq E] in
lemma totalWeight_nonneg {H : FiniteHypergraph V E} {w : E → ℝ}
    (hw : H.IsFractionalMatching w) : 0 ≤ H.totalWeight w := by
  classical
  exact sum_nonneg fun e _ ↦ hw.nonneg e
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
omit [DecidableEq E] in
lemma isFractionalMatching_zero (H : FiniteHypergraph V E) :
    H.IsFractionalMatching (fun _ ↦ 0) := by
  classical
  constructor
  · simp
  · intro v hv
    simp
omit [DecidableEq E] [DecidableEq V] [Fintype E] in
lemma empty_isMatching (H : FiniteHypergraph V E) : H.IsMatching ∅ := by
  classical
  simp [IsMatching]
end FiniteHypergraph
def KahnWeightedMatching : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ζ : ℝ, 0 < ζ → ∃ δ : ℝ, 0 < δ ∧
    ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E],
      ∀ (H : FiniteHypergraph V E) (w : E → ℝ),
        H.IsUniform k → H.IsFractionalMatching w → H.PairCodegreeLT w δ →
          ∃ M : Finset E, H.IsMatching M ∧
            H.totalWeight w ≤ (M.card : ℝ) + ζ * H.vertexSet.card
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
namespace Erdos19
open Finset
theorem saturated_colors_card_le {E A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset E) (c : E → A) (q : ℕ) (hq : 0 < q) :
    ((univ : Finset A).filter fun a ↦ q ≤ (S.filter fun e ↦ c e = a).card).card ≤ S.card / q := by
  classical
  let T := (univ : Finset A).filter fun a ↦ q ≤ (S.filter fun e ↦ c e = a).card
  apply (Nat.le_div_iff_mul_le hq).mpr
  calc
    T.card * q = ∑ _a ∈ T, q := by simp
    _ ≤ ∑ a ∈ T, (S.filter fun e ↦ c e = a).card := by
      exact sum_le_sum (fun a ha ↦ (mem_filter.mp ha).2)
    _ ≤ ∑ a : A, (S.filter fun e ↦ c e = a).card := sum_le_sum_of_subset (subset_univ _)
    _ = S.card := by simpa using sum_card_fiberwise_eq_card_filter S univ c
private theorem exists_partial_list_coloring_with_quota {E A : Type*}
    [Fintype E] [Finite A] [DecidableEq A] [Nonempty A]
    (G : SimpleGraph E) [DecidableRel G.Adj] (L : E → Finset A) (q : ℕ) (hq : 0 < q)
    (hroom : ∀ e, (univ.filter (G.Adj e)).card + Fintype.card E / q < (L e).card)
    (S : Finset E) :
    ∃ c : E → A, (∀ e ∈ S, c e ∈ L e) ∧
      (∀ e ∈ S, ∀ f ∈ S, G.Adj e f → c e ≠ c f) ∧
      (∀ a, (S.filter fun e ↦ c e = a).card ≤ q) := by
  classical
  let := Fintype.ofFinite A
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary A, by simp, by simp, by simp⟩
  | @insert e S heS ih =>
    obtain ⟨c, hL, hc, hquota⟩ := ih
    let N := S.filter (G.Adj e)
    let T := (univ : Finset A).filter fun a ↦ q ≤ (S.filter fun v ↦ c v = a).card
    let used := N.image c ∪ T
    have hT : T.card ≤ Fintype.card E / q :=
      (saturated_colors_card_le S c q hq).trans (Nat.div_le_div_right (card_le_univ S))
    have hN : N.card ≤ (univ.filter (G.Adj e)).card :=
      card_le_card (filter_subset_filter _ (subset_univ S))
    have hused : used.card < (L e).card := by
      change (N.image c ∪ T).card < (L e).card
      have hu := card_union_le (N.image c) T
      have hi := card_image_le (f := c) (s := N)
      have hr := hroom e
      omega
    obtain ⟨a, haL, haused⟩ := exists_mem_notMem_of_card_lt_card hused
    have haT : a ∉ T := fun h ↦ haused (mem_union_right _ h)
    have hac : ∀ f ∈ S, G.Adj e f → a ≠ c f := by
      intro f hf hef heq
      exact haused (mem_union_left _ (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, hef⟩, heq.symm⟩))
    let next := Function.update c e a
    refine ⟨next, ?_, ?_, ?_⟩
    · intro f hf
      by_cases hfe : f = e
      · simpa only [next, hfe, Function.update_self] using haL
      · have hfS : f ∈ S := (mem_insert.mp hf).resolve_left hfe
        simpa only [next, Function.update_of_ne hfe] using hL f hfS
    · intro f hf g hg hfg
      by_cases hfe : f = e
      · have hge : g ≠ e := fun h ↦ hfg.ne (hfe.trans h.symm)
        have hgS : g ∈ S := (mem_insert.mp hg).resolve_left hge
        have hadj : G.Adj e g := hfe ▸ hfg
        simpa only [next, hfe, Function.update_self, Function.update_of_ne hge] using hac g hgS hadj
      · have hfS : f ∈ S := (mem_insert.mp hf).resolve_left hfe
        by_cases hge : g = e
        · have hadj : G.Adj e f := hge ▸ hfg.symm
          simpa only [next, hge, Function.update_self, Function.update_of_ne hfe] using
            (hac f hfS hadj).symm
        · have hgS : g ∈ S := (mem_insert.mp hg).resolve_left hge
          simpa only [next, Function.update_of_ne hfe, Function.update_of_ne hge] using
            hc f hfS g hgS hfg
    · intro b
      have hfilter : (S.filter fun v ↦ next v = b) = (S.filter fun v ↦ c v = b) := by
        apply filter_congr
        intro v hv
        have hve : v ≠ e := fun h ↦ heS (h ▸ hv)
        simp only [next, Function.update_of_ne hve]
      rw [filter_insert, hfilter]
      rw [show next e = a by simp [next]]
      by_cases hab : a = b
      · rw [if_pos hab, card_insert_of_notMem (fun h ↦ heS (mem_filter.mp h).1)]
        have hsmall : (S.filter fun v ↦ c v = a).card < q := by
          simpa only [T, mem_filter, mem_univ, true_and, not_le] using haT
        subst b
        omega
      · rw [if_neg hab]
        exact hquota b
theorem exists_list_coloring_with_quota {E A : Type*}
    [Fintype E] [Finite A] [DecidableEq A] [Nonempty A]
    (G : SimpleGraph E) [DecidableRel G.Adj] (L : E → Finset A) (q : ℕ) (hq : 0 < q)
    (hroom : ∀ e, (univ.filter (G.Adj e)).card + Fintype.card E / q < (L e).card) :
    ∃ c : G.Coloring A, (∀ e, c e ∈ L e) ∧
      ∀ a, ((univ : Finset E).filter fun e ↦ c e = a).card ≤ q := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨c, hL, hc, hquota⟩ := exists_partial_list_coloring_with_quota G L q hq hroom univ
  refine ⟨SimpleGraph.Coloring.mk c (fun {e f} h ↦ hc e (mem_univ _) f (mem_univ _) h), ?_, hquota⟩
  exact fun e ↦ hL e (mem_univ _)
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
abbrev ActiveRequest {I J : Type*} (active : I → Finset J) :=
  {p : I × J // p.2 ∈ active p.1}
theorem exists_balanced_request_assignment {I J Y : Type*}
    [Fintype I] [Fintype J] [Finite Y] [Nonempty Y] [DecidableEq Y]
    (active : I → Finset J) (lists : ActiveRequest active → Finset Y)
    (q : ℕ) (hq : 0 < q)
    (hroom : ∀ e, (active e.1.1).card + Fintype.card I +
      (Fintype.card I * Fintype.card J) / q < (lists e).card) :
    ∃ partner : ActiveRequest active → Y,
      (∀ e, partner e ∈ lists e) ∧
      (∀ e f, e ≠ f → (e.1.1 = f.1.1 ∨ e.1.2 = f.1.2) → partner e ≠ partner f) ∧
      (∀ y, ((univ : Finset (ActiveRequest active)).filter fun e ↦ partner e = y).card ≤ q) := by
  classical
  let := Fintype.ofFinite Y
  let E := ActiveRequest active
  let G : _root_.SimpleGraph E :=
    { Adj e f := e ≠ f ∧ (e.1.1 = f.1.1 ∨ e.1.2 = f.1.2)
      symm.symm :=
        fun _ _ h ↦ ⟨Ne.symm h.1, h.2.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩
      loopless.irrefl := fun _ h ↦ h.1 rfl }
  have hrow : ∀ i : I, ({e : E | e.1.1 = i} : Set E).ncard ≤ (active i).card := by
    intro i
    let code : {e : E // e.1.1 = i} → active i := fun e ↦
      ⟨e.1.1.2, by have h := e.1.2; rw [e.2] at h; exact h⟩
    have hinj : Function.Injective code := by
      intro e f h
      have hcol : e.1.1.2 = f.1.1.2 := congrArg Subtype.val h
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (e.2.trans f.2.symm) hcol
    have hcard := Fintype.card_le_of_injective code hinj
    have hcount : Fintype.card {e : E // e.1.1 = i} = ({e : E | e.1.1 = i} : Set E).ncard :=
      Set.fintypeCard_eq_ncard _
    simpa only [hcount, Fintype.card_coe] using hcard
  have hcol : ∀ j : J, ({e : E | e.1.2 = j} : Set E).ncard ≤ Fintype.card I := by
    intro j
    let code : {e : E // e.1.2 = j} → I := fun e ↦ e.1.1.1
    have hinj : Function.Injective code := by
      intro e f h
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext h (e.2.trans f.2.symm)
    have hcount : Fintype.card {e : E // e.1.2 = j} = ({e : E | e.1.2 = j} : Set E).ncard :=
      Set.fintypeCard_eq_ncard _
    simpa only [hcount] using Fintype.card_le_of_injective code hinj
  have hdegree : ∀ e : E, (G.neighborSet e).ncard ≤ (active e.1.1).card + Fintype.card I := by
    intro e
    have hsub : G.neighborSet e ⊆ {f : E | f.1.1 = e.1.1} ∪ {f : E | f.1.2 = e.1.2} := by
      intro f hf
      exact hf.2.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
    exact ((Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)).trans
      (Nat.add_le_add (hrow _) (hcol _))
  have hEcard : Fintype.card E ≤ Fintype.card I * Fintype.card J := by
    have h := Fintype.card_le_of_injective (Subtype.val : E → I × J) Subtype.val_injective
    simpa only [Fintype.card_prod] using h
  have hroom' : ∀ e : E, (univ.filter (G.Adj e)).card + Fintype.card E / q < (lists e).card := by
    intro e
    have hd : (univ.filter (G.Adj e)).card ≤ (active e.1.1).card + Fintype.card I := by
      simpa only [← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree,
        ← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hdegree e
    have hquot := Nat.div_le_div_right hEcard (c := q)
    exact (Nat.add_le_add hd hquot).trans_lt (hroom e)
  obtain ⟨color, hlist, hquota⟩ := exists_list_coloring_with_quota G lists q hq hroom'
  exact ⟨color, hlist, fun e f hef hsame ↦ color.valid ⟨hef, hsame⟩, hquota⟩
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem exists_outlier_partners {V : Type*} [Finite V] [Nonempty V]
    (G : _root_.SimpleGraph V) (X : Set V) (m : ℕ) (C : Fin m → Set V)
    (active : X → Finset (Fin m)) (D a q : ℕ) (hq : 0 < q)
    (hactive : ∀ u : X, (active u).Nonempty → (G.neighborSet u.1).ncard = D + (active u).card)
    (hclasses : ∀ i, (C i).ncard ≤ a)
    (hmargin : 2 * X.ncard + a + (X.ncard * m) / q < D) :
    ∃ partner : ActiveRequest active → V,
      (∀ e, G.Adj e.1.1.1 (partner e) ∧ partner e ∉ X ∧ partner e ∉ C e.1.2) ∧
      (∀ e f, e ≠ f → (e.1.1 = f.1.1 ∨ e.1.2 = f.1.2) → partner e ≠ partner f) ∧
      (∀ v, ({e : ActiveRequest active | partner e = v} : Set (ActiveRequest active)).ncard ≤
        q) := by
  classical
  let := Fintype.ofFinite V
  let lists (e : ActiveRequest active) := (G.neighborSet e.1.1.1 \ (X ∪ C e.1.2)).toFinset
  have hroom : ∀ e : ActiveRequest active,
      (active e.1.1).card + Fintype.card X + (Fintype.card X * Fintype.card (Fin m)) / q <
        (lists e).card := by
    intro e
    have hdegree := hactive e.1.1 ⟨e.1.2, e.2⟩
    have hcount := Set.ncard_le_ncard_sdiff_add_ncard (G.neighborSet e.1.1.1) (X ∪ C e.1.2)
    have hunion := Set.ncard_union_le X (C e.1.2)
    have hclass := hclasses e.1.2
    have hlist : (lists e).card = (G.neighborSet e.1.1.1 \ (X ∪ C e.1.2)).ncard := by
      simp only [lists, Set.toFinset_card, Set.fintypeCard_eq_ncard]
    rw [Set.fintypeCard_eq_ncard, Fintype.card_fin, hlist]
    omega
  obtain ⟨partner, hlist, hproper, hquota⟩ :=
    exists_balanced_request_assignment active lists q hq hroom
  refine ⟨partner, ?_, hproper, ?_⟩
  · intro e
    have h := Set.mem_toFinset.mp (hlist e)
    exact ⟨h.1, fun hx ↦ h.2 (Or.inl hx), fun hc ↦ h.2 (Or.inr hc)⟩
  · intro v
    simpa only [← Set.ncard_coe_finset, coe_filter, coe_univ, mem_univ, Set.mem_univ, true_and]
      using hquota v
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V T : Type*} (G : _root_.SimpleGraph V) (left right : T → V)
  (hadj : ∀ i, G.Adj (left i) (right i))
def pairingSubgraph : G.Subgraph := ⨆ i, G.subgraphOfAdj (hadj i)
theorem pairingSubgraph_verts :
    (pairingSubgraph G left right hadj).verts = Set.range left ∪ Set.range right := by
  ext v
  simp only [pairingSubgraph, Subgraph.verts_iSup, Set.mem_iUnion, subgraphOfAdj_verts,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨i, h | h⟩
    · exact Or.inl ⟨i, h.symm⟩
    · exact Or.inr ⟨i, h.symm⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨i, Or.inl hi.symm⟩
    · exact ⟨i, Or.inr hi.symm⟩
theorem pairingSubgraph_adj (x y : V) :
    (pairingSubgraph G left right hadj).Adj x y ↔
      ∃ i, (left i = x ∧ right i = y) ∨ (left i = y ∧ right i = x) := by
  simp only [pairingSubgraph, Subgraph.iSup_adj, subgraphOfAdj_adj, Sym2.eq_iff]
theorem pairingSubgraph_isMatching
    (hleft : Function.Injective left) (hright : Function.Injective right)
    (hdis : Disjoint (Set.range left) (Set.range right)) :
    (pairingSubgraph G left right hadj).IsMatching := by
  apply Subgraph.IsMatching.iSup (fun i ↦ Subgraph.IsMatching.subgraphOfAdj (hadj i))
  intro i j hij
  rw [Subgraph.IsMatching.support_eq_verts (Subgraph.IsMatching.subgraphOfAdj (hadj i)),
    Subgraph.IsMatching.support_eq_verts (Subgraph.IsMatching.subgraphOfAdj (hadj j)),
    subgraphOfAdj_verts, subgraphOfAdj_verts]
  apply Set.disjoint_left.mpr
  rintro v (hvi | hvi) (hvj | hvj)
  · exact hij (hleft (hvi.symm.trans hvj))
  · exact Set.disjoint_left.mp hdis ⟨i, hvi.symm⟩ ⟨j, hvj.symm⟩
  · exact Set.disjoint_left.mp hdis ⟨j, hvj.symm⟩ ⟨i, hvi.symm⟩
  · exact hij (hright (hvi.symm.trans hvj))
end Erdos19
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
lemma exists_injective_mem_of_card_le {I A : Type*} [Fintype I] [Finite A]
    (S : I → Finset A) (hcard : ∀ i, Fintype.card I ≤ (S i).card) :
    ∃ f : I → A, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  let := Fintype.ofFinite A
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective S).mp
  intro T
  by_cases hT : T.Nonempty
  · obtain ⟨i, hi⟩ := hT
    calc
      T.card ≤ Fintype.card I := Finset.card_le_univ T
      _ ≤ (S i).card := hcard i
      _ ≤ (T.biUnion S).card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem S hi)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]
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
lemma exists_capacity_partition_with_at_most_one_small
    {S : Type*} [Fintype S] [DecidableEq S] (weight : S → ℕ) (A : ℕ) :
    ∃ P : Finpartition (Finset.univ : Finset S),
      (∀ p ∈ P.parts,
        p.card ≤ 1 ∨ (∑ x ∈ p, weight x) ≤ A) ∧
      (P.parts.filter fun p ↦ (∑ x ∈ p, weight x) ≤ A / 2).card ≤ 1 := by
  classical
  let Good (P : Finpartition (Finset.univ : Finset S)) : Prop :=
    ∀ p ∈ P.parts, p.card ≤ 1 ∨ (∑ x ∈ p, weight x) ≤ A
  have hbot : Good (⊥ : Finpartition (Finset.univ : Finset S)) := by
    intro p hp
    left
    rw [Finpartition.mem_bot_iff] at hp
    obtain ⟨x, _hx, rfl⟩ := hp
    simp
  let candidates :=
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset S))).filter Good
  have hcandidates : candidates.Nonempty := by
    refine ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩⟩
  obtain ⟨P, hPcand, hminimal⟩ :=
    Finset.exists_min_image candidates (fun Q ↦ Q.parts.card) hcandidates
  have hPgood : Good P := (Finset.mem_filter.mp hPcand).2
  refine ⟨P, hPgood, ?_⟩
  let small := P.parts.filter fun p ↦ (∑ x ∈ p, weight x) ≤ A / 2
  by_contra hsmall
  change ¬small.card ≤ 1 at hsmall
  have hsmallTwo : 2 ≤ small.card := by omega
  have hsmallNonempty : small.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hpSmall⟩ := hsmallNonempty
  have hpSmallMem : p ∈ small := hpSmall
  have herasePos : 0 < (small.erase p).card := by
    rw [Finset.card_erase_of_mem hpSmallMem]
    omega
  obtain ⟨q, hqErase⟩ := Finset.card_pos.mp herasePos
  have hqSmall : q ∈ small := Finset.mem_of_mem_erase hqErase
  have hpq : p ≠ q := by
    exact fun hpqeq ↦ (Finset.ne_of_mem_erase hqErase) hpqeq.symm
  have hpP : p ∈ P.parts := (Finset.mem_filter.mp hpSmallMem).1
  have hqP : q ∈ P.parts := (Finset.mem_filter.mp hqSmall).1
  have hpWeight : (∑ x ∈ p, weight x) ≤ A / 2 :=
    (Finset.mem_filter.mp hpSmallMem).2
  have hqWeight : (∑ x ∈ q, weight x) ≤ A / 2 :=
    (Finset.mem_filter.mp hqSmall).2
  have hpqDisjoint : Disjoint p q := P.disjoint hpP hqP hpq
  let mergedParts : Finset (Finset S) :=
    insert (p ∪ q) ((P.parts.erase p).erase q)
  have hpartsSubset : ∀ t ∈ mergedParts, t ⊆ (Finset.univ : Finset S) := by
    intro t _ht
    exact Finset.subset_univ t
  have hunionNonempty : (p ∪ q).Nonempty := by
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hpP
    exact ⟨x, Finset.mem_union_left q hx⟩
  have hexistsUnique :
      ∀ x ∈ (Finset.univ : Finset S), ∃! t ∈ mergedParts, x ∈ t := by
    intro x _hx
    by_cases hxpq : x ∈ p ∨ x ∈ q
    · have hpqMerged : p ∪ q ∈ mergedParts := by
        dsimp only [mergedParts]
        exact Finset.mem_insert_self (p ∪ q) ((P.parts.erase p).erase q)
      refine ⟨p ∪ q,
        ⟨hpqMerged, Finset.mem_union.mpr hxpq⟩, ?_⟩
      intro t ht
      have htmem := ht.1
      have hxt := ht.2
      rcases Finset.mem_insert.mp htmem with ht | ht
      · exact ht
      · have htEraseQ : t ∈ (P.parts.erase p).erase q := ht
        have htEraseP : t ∈ P.parts.erase p := Finset.mem_of_mem_erase htEraseQ
        have htP : t ∈ P.parts := Finset.mem_of_mem_erase htEraseP
        have htnp : t ≠ p := Finset.ne_of_mem_erase htEraseP
        have htnq : t ≠ q := Finset.ne_of_mem_erase htEraseQ
        rcases hxpq with hxp | hxq
        · exact (Finset.disjoint_left.mp (P.disjoint htP hpP htnp) hxt hxp).elim
        · exact (Finset.disjoint_left.mp (P.disjoint htP hqP htnq) hxt hxq).elim
    · let t := P.part x
      have htP : t ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
      have hxt : x ∈ t := P.mem_part (Finset.mem_univ x)
      have htnp : t ≠ p := by
        intro htp
        apply hxpq
        left
        simpa [htp] using hxt
      have htnq : t ≠ q := by
        intro htq
        apply hxpq
        right
        simpa [htq] using hxt
      have htMerged : t ∈ mergedParts := by
        apply Finset.mem_insert.mpr
        right
        exact Finset.mem_erase.mpr ⟨htnq, Finset.mem_erase.mpr ⟨htnp, htP⟩⟩
      refine ⟨t, ⟨htMerged, hxt⟩, ?_⟩
      intro u hu
      have humem := hu.1
      have hxu := hu.2
      rcases Finset.mem_insert.mp humem with hu | hu
      · subst u
        exact (hxpq (Finset.mem_union.mp hxu)).elim
      · have huEraseQ : u ∈ (P.parts.erase p).erase q := hu
        have huP : u ∈ P.parts :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huEraseQ)
        exact P.eq_of_mem_parts huP htP hxu hxt
  have hmergedEmpty : ∅ ∉ mergedParts := by
    intro hempty
    rcases Finset.mem_insert.mp hempty with hempty | hempty
    · apply hunionNonempty.ne_empty
      exact hempty.symm
    · have hemptyP : ∅ ∈ P.parts :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hempty)
      exact P.empty_notMem_parts hemptyP
  let Q : Finpartition (Finset.univ : Finset S) :=
    Finpartition.ofExistsUnique mergedParts hpartsSubset hexistsUnique hmergedEmpty
  have hQgood : Good Q := by
    intro t ht
    change t ∈ mergedParts at ht
    rcases Finset.mem_insert.mp ht with ht | ht
    · right
      subst t
      rw [Finset.sum_union hpqDisjoint]
      omega
    · have htP : t ∈ P.parts :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
      exact hPgood t htP
  have hqMem : q ∈ P.parts.erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, hqP⟩
  have hunionNotMem : p ∪ q ∉ (P.parts.erase p).erase q := by
    intro hu
    have huEraseP : p ∪ q ∈ P.parts.erase p := Finset.mem_of_mem_erase hu
    have huP : p ∪ q ∈ P.parts := Finset.mem_of_mem_erase huEraseP
    have hunionNeP : p ∪ q ≠ p := Finset.ne_of_mem_erase huEraseP
    obtain ⟨x, hxp⟩ := P.nonempty_of_mem_parts hpP
    exact Finset.disjoint_left.mp (P.disjoint huP hpP hunionNeP)
      (Finset.mem_union_left q hxp) hxp
  have hQcard : Q.parts.card < P.parts.card := by
    change mergedParts.card < P.parts.card
    rw [Finset.card_insert_of_notMem hunionNotMem,
      Finset.card_erase_of_mem hqMem, Finset.card_erase_of_mem hpP]
    have hPtwo : 2 ≤ P.parts.card := by
      have hqEraseP : q ∈ P.parts.erase p := hqMem
      rw [Finset.mem_erase] at hqEraseP
      exact Finset.one_lt_card.mpr ⟨p, hpP, q, hqEraseP.2, hpq⟩
    omega
  have hQcand : Q ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQgood⟩
  have hminQ := hminimal Q hQcand
  omega
lemma exists_capacity_partition_card_bound
    {S : Type*} [Fintype S] [DecidableEq S] (weight : S → ℕ) (A : ℕ) :
    ∃ P : Finpartition (Finset.univ : Finset S),
      (∀ p ∈ P.parts,
        p.card ≤ 1 ∨ (∑ x ∈ p, weight x) ≤ A) ∧
      (P.parts.card - 1) * (A / 2 + 1) ≤ ∑ x : S, weight x := by
  classical
  obtain ⟨P, hcapacity, hsmall⟩ :=
    exists_capacity_partition_with_at_most_one_small weight A
  let isSmall : Finset S → Prop :=
    fun p ↦ (∑ x ∈ p, weight x) ≤ A / 2
  let small := P.parts.filter isSmall
  let large := P.parts.filter fun p ↦ ¬isSmall p
  have hsmall' : small.card ≤ 1 := by
    simpa only [small, isSmall] using hsmall
  have hsplit : small.card + large.card = P.parts.card := by
    simpa only [small, large] using
      (Finset.card_filter_add_card_filter_not (s := P.parts) isSmall)
  have hlargeCard : P.parts.card - 1 ≤ large.card := by omega
  have hlargeWeight : ∀ p ∈ large, A / 2 + 1 ≤ ∑ x ∈ p, weight x := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    change ¬(∑ x ∈ p, weight x) ≤ A / 2 at hp'
    omega
  refine ⟨P, hcapacity, ?_⟩
  calc
    (P.parts.card - 1) * (A / 2 + 1) ≤
        large.card * (A / 2 + 1) :=
      Nat.mul_le_mul_right _ hlargeCard
    _ = ∑ _p ∈ large, (A / 2 + 1) := by simp
    _ ≤ ∑ p ∈ large, ∑ x ∈ p, weight x := by
      apply Finset.sum_le_sum
      intro p hp
      exact hlargeWeight p hp
    _ ≤ ∑ p ∈ P.parts, ∑ x ∈ p, weight x := by
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ x ∈ P.parts.biUnion id, weight x := by
      symm
      simpa only [id_eq] using
        (Finset.sum_biUnion (f := weight) P.supIndep.pairwiseDisjoint)
    _ = ∑ x : S, weight x := by
      rw [P.biUnion_parts]
lemma card_fun_restrict_eq {A K : Type*} [Fintype A] [Fintype K]
    (S : Finset A) (g : S → K) :
    Nat.card {f : A → K // ∀ x : S, f x.1 = g x} =
      Fintype.card K ^ (Fintype.card A - S.card) := by
  classical
  let B := {x : A // x ∉ S}
  let cylinderEquiv : {f : A → K // ∀ x : S, f x.1 = g x} ≃ (B → K) := {
    toFun f x := f.1 x.1
    invFun h :=
      ⟨fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else h ⟨x, hx⟩, by
        intro x
        simp [x.2]⟩
    left_inv f := by
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ S
      · simpa [hx] using (f.2 ⟨x, hx⟩).symm
      · simp [hx]
    right_inv h := by
      funext x
      simp [x.2]
  }
  have hB : Fintype.card B = Fintype.card A - S.card := by
    dsimp only [B]
    rw [Fintype.card_subtype_compl (fun x : A ↦ x ∈ S)]
    have hmem : Fintype.card {x : A // x ∈ S} = S.card := by
      simp
    rw [hmem]
  calc
    Nat.card {f : A → K // ∀ x : S, f x.1 = g x} = Nat.card (B → K) :=
      Nat.card_congr cylinderEquiv
    _ = Fintype.card K ^ Fintype.card B := by
      simp [Nat.card_eq_fintype_card]
    _ = Fintype.card K ^ (Fintype.card A - S.card) := by rw [hB]
lemma card_eventFinset_eq_mul_of_restriction
    {A K : Type*} [Fintype A] [Fintype K]
    (S : Finset A) (P : (S → K) → Prop) (E : Set (A → K))
    (hE : ∀ f, f ∈ E ↔ P (fun x : S ↦ f x.1)) :
    E.ncard =
      Set.ncard {g : S → K | P g} *
        Fintype.card K ^ (Fintype.card A - S.card) := by
  classical
  let : Fintype (A → K) := Fintype.ofFinite _
  let : Fintype (S → K) := Fintype.ofFinite _
  let L := {g : S → K // P g}
  let Fiber (g : L) := {f : A → K // ∀ x : S, f x.1 = g.1 x}
  let equiv : E ≃ Σ g : L, Fiber g := {
    toFun f := by
      let g : S → K := fun x ↦ f.1 x.1
      exact ⟨⟨g, (hE f.1).mp f.2⟩, ⟨f.1, fun _x ↦ rfl⟩⟩
    invFun z := ⟨z.2.1, (hE z.2.1).mpr (by
      have hrest : (fun x : S ↦ z.2.1 x.1) = z.1.1 := by
        funext x
        exact z.2.2 x
      rw [hrest]
      exact z.1.2)⟩
    left_inv f := by rfl
    right_inv z := by
      rcases z with ⟨⟨g, hg⟩, ⟨f, hf⟩⟩
      have hgf : (fun x : S ↦ f x.1) = g := by
        funext x
        exact hf x
      subst g
      rfl
  }
  have hfiber (g : L) :
      Fintype.card (Fiber g) =
        Fintype.card K ^ (Fintype.card A - S.card) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_fun_restrict_eq S g.1
  have hlocal : Fintype.card L = Set.ncard {g : S → K | P g} :=
    Set.fintypeCard_eq_ncard _
  calc
    E.ncard = Fintype.card E := (Set.fintypeCard_eq_ncard E).symm
    _ = Fintype.card (Σ g : L, Fiber g) := Fintype.card_congr equiv
    _ = ∑ g : L, Fintype.card (Fiber g) := Fintype.card_sigma
    _ = ∑ _g : L,
        Fintype.card K ^ (Fintype.card A - S.card) := by
      apply Finset.sum_congr rfl
      intro g _hg
      exact hfiber g
    _ = Set.ncard {g : S → K | P g} *
        Fintype.card K ^ (Fintype.card A - S.card) := by
      simp [hlocal]
lemma eventRatio_eq_of_restriction
    {A K : Type*} [Finite A] [Finite K] [Nonempty K]
    (S : Finset A) [Fintype (A → K)] [Fintype (S → K)]
    (P : (S → K) → Prop) (E : Set (A → K))
    (hE : ∀ f, f ∈ E ↔ P (fun x : S ↦ f x.1)) :
    (E.ncard : ℝ) / Fintype.card (A → K) =
      (Set.ncard {g : S → K | P g} : ℝ) /
        Fintype.card (S → K) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite K
  have hcard := card_eventFinset_eq_mul_of_restriction S P E hE
  have hS : S.card ≤ Fintype.card A := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have hpow :
      Fintype.card K ^ S.card *
          Fintype.card K ^ (Fintype.card A - S.card) =
        Fintype.card K ^ Fintype.card A := by
    rw [← pow_add]
    congr 1
    omega
  have hcardFull :
      Fintype.card (A → K) = Fintype.card K ^ Fintype.card A := by
    calc
      Fintype.card (A → K) = Nat.card (A → K) :=
        (Nat.card_eq_fintype_card :
          Nat.card (A → K) = Fintype.card (A → K)).symm
      _ = Nat.card K ^ Nat.card A := Nat.card_fun
      _ = Fintype.card K ^ Fintype.card A := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcardLocal :
      Fintype.card (S → K) = Fintype.card K ^ S.card := by
    calc
      Fintype.card (S → K) = Nat.card (S → K) :=
        (Nat.card_eq_fintype_card :
          Nat.card (S → K) = Fintype.card (S → K)).symm
      _ = Nat.card K ^ Nat.card S := Nat.card_fun
      _ = Fintype.card K ^ S.card := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_coe S ▸ rfl
  have hK : (Fintype.card K : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  rw [hcard, hcardFull, hcardLocal]
  push_cast
  have hpowReal :
      (Fintype.card K : ℝ) ^ S.card *
          (Fintype.card K : ℝ) ^ (Fintype.card A - S.card) =
        (Fintype.card K : ℝ) ^ Fintype.card A := by
    exact_mod_cast hpow
  rw [← hpowReal]
  field_simp [hK]
lemma ncard_setOf_comp_equiv
    {A B : Type*} [Finite A] [Finite B]
    (e : A ≃ B) (P : B → Prop) :
    Set.ncard {a : A | P (e a)} = Set.ncard {b : B | P b} := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let restrictedEquiv : {a : A // P (e a)} ≃ {b : B // P b} := {
    toFun a := ⟨e a.1, a.2⟩
    invFun b := ⟨e.symm b.1, by simpa using b.2⟩
    left_inv a := by ext; simp
    right_inv b := by ext; simp
  }
  calc
    Set.ncard {a : A | P (e a)} = Fintype.card {a : A // P (e a)} :=
      (Set.fintypeCard_eq_ncard _).symm
    _ = Fintype.card {b : B // P b} := Fintype.card_congr restrictedEquiv
    _ = Set.ncard {b : B | P b} := Set.fintypeCard_eq_ncard _
lemma finiteAverage_comp_equiv
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (f : B → ℝ) :
    finiteAverage (fun a ↦ f (e a)) = finiteAverage f := by
  unfold finiteAverage
  rw [e.sum_comp, Fintype.card_congr e]
lemma exists_maximum_matching {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      ∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite V
  let matchings : Finset G.Subgraph :=
    Finset.univ.filter SimpleGraph.Subgraph.IsMatching
  have hbottom : (⊥ : G.Subgraph).IsMatching := by
    intro v hv
    simp at hv
  have hnonempty : matchings.Nonempty := by
    refine ⟨⊥, ?_⟩
    simp [matchings, hbottom]
  obtain ⟨M, hMmem, hmax⟩ :=
    Finset.exists_max_image matchings (fun N ↦ N.edgeSet.ncard) hnonempty
  refine ⟨M, (Finset.mem_filter.mp hMmem).2, ?_⟩
  intro N hN
  exact hmax N (by simp [matchings, hN])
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
def earlierNeighborSet (H : IndexedHypergraph X E) (rank : E → ℕ) (e : E) : Set E :=
  {f | rank f < rank e ∧ (H.edge e ∩ H.edge f).Nonempty}
theorem edgeColorable_of_earlierNeighbor_ncard_lt [Finite E]
    (H : IndexedHypergraph X E) {k : ℕ} (hk : 0 < k)
    (rank : E → ℕ) (hrank : Function.Injective rank)
    (hearlier : ∀ e, (H.earlierNeighborSet rank e).ncard < k) :
    H.EdgeColorable k := by
  classical
  let := Fintype.ofFinite E
  let fallback : Fin k := ⟨0, hk⟩
  have aux : ∀ m : ℕ, ∃ c : E → Fin k,
      ∀ ⦃e f : E⦄, rank e < m → rank f < m → e ≠ f →
        (H.edge e ∩ H.edge f).Nonempty → c e ≠ c f := by
    intro m
    induction m with
    | zero =>
        exact ⟨fun _ ↦ fallback, by omega⟩
    | succ m ih =>
        obtain ⟨c, hc⟩ := ih
        by_cases hex : ∃ e, rank e = m
        · obtain ⟨e, he⟩ := hex
          let adjacent : Finset E := Finset.univ.filter fun f ↦
            rank f < m ∧ (H.edge e ∩ H.edge f).Nonempty
          let used : Finset (Fin k) := adjacent.image c
          have hadjacent : (adjacent : Set E) ⊆ H.earlierNeighborSet rank e := by
            intro f hf
            have hf' := (Finset.mem_filter.mp hf).2
            exact ⟨by simpa [he] using hf'.1, hf'.2⟩
          have hused : used.card < k := by
            apply (show used.card ≤ (H.earlierNeighborSet rank e).ncard from ?_).trans_lt
              (hearlier e)
            calc
              used.card ≤ adjacent.card := Finset.card_image_le
              _ = (adjacent : Set E).ncard := by simp
              _ ≤ (H.earlierNeighborSet rank e).ncard :=
                Set.ncard_le_ncard hadjacent
          obtain ⟨a, _, ha⟩ :=
            Finset.exists_mem_notMem_of_card_lt_card
              (s := used) (t := Finset.univ) (by simpa using hused)
          let c' : E → Fin k := Function.update c e a
          refine ⟨c', ?_⟩
          intro x y hx hy hxy hinter
          have hxle : rank x ≤ m := Nat.lt_succ_iff.mp hx
          have hyle : rank y ≤ m := Nat.lt_succ_iff.mp hy
          rcases hxle.eq_or_lt with hxm | hxm
          · have hxe : x = e := hrank (hxm.trans he.symm)
            subst x
            have hym : rank y < m := by
              exact hyle.lt_of_ne (fun hym ↦ hxy (hrank (he.trans hym.symm)))
            have hyadj : y ∈ adjacent :=
              Finset.mem_filter.mpr ⟨by simp, hym, hinter⟩
            have hcy : c y ∈ used := Finset.mem_image.mpr ⟨y, hyadj, rfl⟩
            have hay : a ≠ c y := fun hay ↦ ha (hay ▸ hcy)
            simpa [c', hxy, hxy.symm] using hay
          · rcases hyle.eq_or_lt with hym | hym
            · have hye : y = e := hrank (hym.trans he.symm)
              subst y
              have hinter' : (H.edge e ∩ H.edge x).Nonempty := by
                simpa [Set.inter_comm] using hinter
              have hxadj : x ∈ adjacent :=
                Finset.mem_filter.mpr ⟨by simp, hxm, hinter'⟩
              have hcx : c x ∈ used := Finset.mem_image.mpr ⟨x, hxadj, rfl⟩
              have hax : a ≠ c x := fun hax ↦ ha (hax ▸ hcx)
              simpa [c', hxy, hxy.symm] using hax.symm
            · have hxe : x ≠ e := fun h ↦ by subst x; omega
              have hye : y ≠ e := fun h ↦ by subst y; omega
              simpa [c', hxe, hye] using hc hxm hym hxy hinter
        · refine ⟨c, ?_⟩
          intro e f he hf hef hinter
          have he' : rank e < m :=
            (Nat.lt_succ_iff.mp he).lt_of_ne fun hem ↦ hex ⟨e, hem⟩
          have hf' : rank f < m :=
            (Nat.lt_succ_iff.mp hf).lt_of_ne fun hfm ↦ hex ⟨f, hfm⟩
          exact hc he' hf' hef hinter
  let bound : ℕ := ∑ e : E, (rank e + 1)
  have hbelow (e : E) : rank e < bound := by
    have hterm : rank e + 1 ≤ bound := by
      simpa [bound] using
        (Finset.single_le_sum (f := fun f : E ↦ rank f + 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e))
    exact (Nat.lt_succ_self (rank e)).trans_le hterm
  obtain ⟨c, hc⟩ := aux bound
  refine ⟨{ color := c, valid := ?_ }⟩
  intro e f hef hinter
  exact hc (hbelow e) (hbelow f) hef hinter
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
lemma incidentEdges_ncard_le [Fintype X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (x : X) :
    (H.incidentEdges x).ncard ≤ Fintype.card X := by
  classical
  let _ : Fintype (H.incidentEdges x) := Fintype.ofFinite (H.incidentEdges x)
  let hasOther (e : H.incidentEdges x) : Prop :=
    ∃ y, y ∈ e.1.1 ∧ y ≠ x
  let representative (e : H.incidentEdges x) : X :=
    if he : hasOther e then Classical.choose he else x
  have representative_mem (e : H.incidentEdges x) : representative e ∈ e.1.1 := by
    simp only [representative]
    split
    next he => exact (Classical.choose_spec he).1
    next _ => exact e.2
  have representative_ne (e : H.incidentEdges x) (he : hasOther e) :
      representative e ≠ x := by
    simp only [representative, dif_pos he]
    exact (Classical.choose_spec he).2
  have edge_eq_singleton (e : H.incidentEdges x) (he : ¬hasOther e) :
      e.1.1 = {x} := by
    ext y
    constructor
    · intro hy
      have hyx : y = x := by
        by_contra hyx
        exact he ⟨y, hy, hyx⟩
      simp [hyx]
    · intro hy
      have hyx : y = x := by simpa using hy
      subst y
      exact e.2
  have representative_injective : Function.Injective representative := by
    intro e f href
    apply Subtype.ext
    apply Subtype.ext
    by_cases he : hasOther e
    · by_cases hf : hasOther f
      · by_contra hef
        have hsub : (e.1.1 ∩ f.1.1).Subsingleton :=
          hlinear e.1.2 f.1.2 hef
        have hxmem : x ∈ e.1.1 ∩ f.1.1 := ⟨e.2, f.2⟩
        have hrmem : representative e ∈ e.1.1 ∩ f.1.1 := by
          refine ⟨representative_mem e, ?_⟩
          rw [href]
          exact representative_mem f
        exact (representative_ne e he) (hsub hrmem hxmem)
      · have hfx : representative f = x := by simp [representative, hf]
        exfalso
        exact (representative_ne e he) (href.trans hfx)
    · by_cases hf : hasOther f
      · have hex : representative e = x := by simp [representative, he]
        exfalso
        exact (representative_ne f hf) (href.symm.trans hex)
      · exact (edge_eq_singleton e he).trans (edge_eq_singleton f hf).symm
  let embedding : H.incidentEdges x ↪ X :=
    ⟨representative, representative_injective⟩
  have hcard := Fintype.card_le_of_embedding embedding
  simpa only [Set.fintypeCard_eq_ncard] using hcard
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
lemma sum_neighbor_ncard_sub_one_le [Fintype X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (e : H) :
    (∑ f : H.neighborEdges e, (f.1.1.ncard - 1)) ≤
      e.1.ncard * (Fintype.card X - e.1.ncard) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (H.neighborEdges e) := Fintype.ofFinite (H.neighborEdges e)
  let _ (f : H.neighborEdges e) : Fintype ((f.1.1 \ e.1) : Set X) :=
    Fintype.ofFinite ((f.1.1 \ e.1) : Set X)
  let meetingPoint (f : H.neighborEdges e) : X := Classical.choose f.2.2
  have meetingPoint_mem_left (f : H.neighborEdges e) : meetingPoint f ∈ e.1 :=
    (Classical.choose_spec f.2.2).1
  have meetingPoint_mem_right (f : H.neighborEdges e) : meetingPoint f ∈ f.1.1 :=
    (Classical.choose_spec f.2.2).2
  let code (p : Σ f : H.neighborEdges e, ((f.1.1 \ e.1) : Set X)) :
      (e.1 : Set X) × (e.1ᶜ : Set X) :=
    (⟨meetingPoint p.1, meetingPoint_mem_left p.1⟩, ⟨p.2.1, p.2.2.2⟩)
  have code_injective : Function.Injective code := by
    intro p q hcode
    have hpoint : meetingPoint p.1 = meetingPoint q.1 :=
      congrArg (fun z : (e.1 : Set X) × (e.1ᶜ : Set X) ↦ z.1.1) hcode
    have houtside : p.2.1 = q.2.1 :=
      congrArg (fun z : (e.1 : Set X) × (e.1ᶜ : Set X) ↦ z.2.1) hcode
    have hedge : p.1.1 = q.1.1 := by
      apply Subtype.ext
      by_contra hpq
      have hsub : (p.1.1.1 ∩ q.1.1.1).Subsingleton :=
        hlinear p.1.1.2 q.1.1.2 hpq
      have hmeet : meetingPoint p.1 ∈ p.1.1.1 ∩ q.1.1.1 := by
        refine ⟨meetingPoint_mem_right p.1, ?_⟩
        rw [hpoint]
        exact meetingPoint_mem_right q.1
      have hout : p.2.1 ∈ p.1.1.1 ∩ q.1.1.1 := by
        refine ⟨p.2.2.1, ?_⟩
        rw [houtside]
        exact q.2.2.1
      have heq := hsub hmeet hout
      exact p.2.2.2 (heq ▸ meetingPoint_mem_left p.1)
    have hneighbor : p.1 = q.1 := Subtype.ext hedge
    apply Sigma.ext hneighbor
    exact (Subtype.heq_iff_coe_eq (fun x ↦ by rw [hneighbor])).2 houtside
  let embedding :
      (Σ f : H.neighborEdges e, ((f.1.1 \ e.1) : Set X)) ↪
        (e.1 : Set X) × (e.1ᶜ : Set X) :=
    ⟨code, code_injective⟩
  have hcard := Fintype.card_le_of_embedding embedding
  have hdiff (f : H.neighborEdges e) :
      (f.1.1 \ e.1).ncard = f.1.1.ncard - 1 := by
    have hinter_nonempty : (f.1.1 ∩ e.1).Nonempty := by
      simpa [Set.inter_comm] using f.2.2
    have hinter_subsingleton : (f.1.1 ∩ e.1).Subsingleton :=
      hlinear f.1.2 e.2 (by
        intro hsets
        exact f.2.1.symm (Subtype.ext hsets))
    have hinter_card : (f.1.1 ∩ e.1).ncard = 1 := by
      have hpos : 0 < (f.1.1 ∩ e.1).ncard :=
        (Set.ncard_pos).2 hinter_nonempty
      have hle : (f.1.1 ∩ e.1).ncard ≤ 1 :=
        Set.ncard_le_one_iff_subsingleton.mpr hinter_subsingleton
      omega
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard f.1.1 e.1
    omega
  calc
    (∑ f : H.neighborEdges e, (f.1.1.ncard - 1)) =
        ∑ f : H.neighborEdges e, (f.1.1 \ e.1).ncard := by
      apply Finset.sum_congr rfl
      intro f _
      exact (hdiff f).symm
    _ = ∑ f : H.neighborEdges e,
        Fintype.card ((f.1.1 \ e.1) : Set X) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Set.fintypeCard_eq_ncard]
    _ = Fintype.card (Σ f : H.neighborEdges e, ((f.1.1 \ e.1) : Set X)) := by
      rw [Fintype.card_sigma]
    _ ≤ Fintype.card ((e.1 : Set X) × (e.1ᶜ : Set X)) := hcard
    _ = e.1.ncard * (Fintype.card X - e.1.ncard) := by
      rw [Fintype.card_prod, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard,
        Set.ncard_compl]
      simp
lemma ncard_mul_le_pairBudget [Fintype X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (e : H) (S : Set H)
    (hS : S ⊆ H.neighborEdges e) (q : ℕ)
    (hweight : ∀ f ∈ S, q ≤ f.1.ncard - 1) :
    S.ncard * q ≤ e.1.ncard * (Fintype.card X - e.1.ncard) := by
  classical
  have htotal := H.sum_neighbor_ncard_sub_one_le hlinear e
  calc
    S.ncard * q = ∑ _f ∈ S.toFinset, q := by
      rw [Set.ncard_eq_toFinset_card' S]
      simp
    _ ≤ ∑ f ∈ S.toFinset, (f.1.ncard - 1) := by
      apply Finset.sum_le_sum
      intro f hf
      exact hweight f (Set.mem_toFinset.mp hf)
    _ ≤ ∑ f ∈ (H.neighborEdges e).toFinset, (f.1.ncard - 1) := by
      exact Finset.sum_le_sum_of_subset (Set.toFinset_mono hS)
    _ = ∑ f : H.neighborEdges e, (f.1.1.ncard - 1) := by
      exact Finset.sum_subtype (H.neighborEdges e).toFinset
        (fun f ↦ Set.mem_toFinset) (fun f ↦ f.1.ncard - 1)
    _ ≤ e.1.ncard * (Fintype.card X - e.1.ncard) := htotal
lemma two_family_pairBudget [Fintype X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (e : H) (S T : Set H)
    (hS : S ⊆ H.neighborEdges e) (hT : T ⊆ H.neighborEdges e)
    (hST : Disjoint S T) (qS qT : ℕ)
    (hweightS : ∀ f ∈ S, qS ≤ f.1.ncard - 1)
    (hweightT : ∀ f ∈ T, qT ≤ f.1.ncard - 1) :
    S.ncard * qS + T.ncard * qT ≤
      e.1.ncard * (Fintype.card X - e.1.ncard) := by
  classical
  have htotal := H.sum_neighbor_ncard_sub_one_le hlinear e
  have hfinDisjoint : Disjoint S.toFinset T.toFinset := by
    rw [Finset.disjoint_left]
    intro f hfS hfT
    exact Set.disjoint_left.mp hST (Set.mem_toFinset.mp hfS)
      (Set.mem_toFinset.mp hfT)
  have hunion : S.toFinset ∪ T.toFinset ⊆
      (H.neighborEdges e).toFinset := by
    intro f hf
    rcases Finset.mem_union.mp hf with hfS | hfT
    · exact Set.mem_toFinset.mpr (hS (Set.mem_toFinset.mp hfS))
    · exact Set.mem_toFinset.mpr (hT (Set.mem_toFinset.mp hfT))
  calc
    S.ncard * qS + T.ncard * qT =
        (∑ _f ∈ S.toFinset, qS) + ∑ _f ∈ T.toFinset, qT := by
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      simp
    _ ≤ (∑ f ∈ S.toFinset, (f.1.ncard - 1)) +
        ∑ f ∈ T.toFinset, (f.1.ncard - 1) := by
      apply Nat.add_le_add
      · apply Finset.sum_le_sum
        intro f hf
        exact hweightS f (Set.mem_toFinset.mp hf)
      · apply Finset.sum_le_sum
        intro f hf
        exact hweightT f (Set.mem_toFinset.mp hf)
    _ = ∑ f ∈ S.toFinset ∪ T.toFinset, (f.1.ncard - 1) := by
      rw [Finset.sum_union hfinDisjoint]
    _ ≤ ∑ f ∈ (H.neighborEdges e).toFinset, (f.1.ncard - 1) :=
      Finset.sum_le_sum_of_subset hunion
    _ = ∑ f : H.neighborEdges e, (f.1.1.ncard - 1) := by
      exact Finset.sum_subtype (H.neighborEdges e).toFinset
        (fun f ↦ Set.mem_toFinset) (fun f ↦ f.1.ncard - 1)
    _ ≤ e.1.ncard * (Fintype.card X - e.1.ncard) := htotal
def earlierNeighborEdges (H : SetHypergraph X) (rank : H → ℕ) (e : H) : Set H :=
  {f | rank f < rank e ∧ (e.1 ∩ f.1).Nonempty}
lemma earlierNeighborEdges_ncard_le_card_add_div [Fintype X]
    (H : SetHypergraph X) (hlinear : H.IsLinear)
    (rank : H → ℕ)
    (horder : ∀ ⦃e f : H⦄, rank f < rank e → e.1.ncard ≤ f.1.ncard)
    (r : ℕ) (hr : 2 ≤ r) (hmin : ∀ e : H, r ≤ e.1.ncard)
    (e : H) :
    (H.earlierNeighborEdges rank e).ncard ≤
      Fintype.card X + Fintype.card X / (r - 1) := by
  classical
  let S := H.earlierNeighborEdges rank e
  let s := e.1.ncard
  have hs : r ≤ s := hmin e
  have hsubset : S ⊆ H.neighborEdges e := by
    intro f hf
    exact ⟨fun hef ↦ (ne_of_lt hf.1) (congrArg rank hef.symm), hf.2⟩
  have hweight : ∀ f ∈ S, s - 1 ≤ f.1.ncard - 1 := by
    intro f hf
    exact Nat.sub_le_sub_right (horder hf.1) 1
  have hpairs := H.ncard_mul_le_pairBudget hlinear e S hsubset (s - 1) hweight
  have hden : 0 < s - 1 := by omega
  have hmul : S.ncard * (s - 1) ≤ s * Fintype.card X := by
    exact hpairs.trans (Nat.mul_le_mul_left s (Nat.sub_le _ _))
  have hquot : S.ncard ≤ s * Fintype.card X / (s - 1) :=
    (Nat.le_div_iff_mul_le hden).2 hmul
  have hsSucc : s = (s - 1) + 1 := by omega
  have hidentity :
      s * Fintype.card X / (s - 1) =
        Fintype.card X + Fintype.card X / (s - 1) := by
    calc
      s * Fintype.card X / (s - 1) =
          ((s - 1) * Fintype.card X + Fintype.card X) / (s - 1) := by
        apply congrArg (fun z : ℕ ↦ z / (s - 1))
        calc
          s * Fintype.card X =
              ((s - 1) + 1) * Fintype.card X :=
            congrArg (fun z : ℕ ↦ z * Fintype.card X) hsSucc
          _ = (s - 1) * Fintype.card X + Fintype.card X := by
            rw [Nat.add_mul, one_mul]
      _ = (Fintype.card X + (s - 1) * Fintype.card X) / (s - 1) := by
        rw [Nat.add_comm]
      _ = Fintype.card X / (s - 1) + Fintype.card X :=
        Nat.add_mul_div_left _ _ hden
      _ = Fintype.card X + Fintype.card X / (s - 1) := Nat.add_comm _ _
  have hdenMono : Fintype.card X / (s - 1) ≤
      Fintype.card X / (r - 1) := by
    apply Nat.div_le_div_left
    · omega
    · omega
  rw [hidentity] at hquot
  exact hquot.trans (Nat.add_le_add_left hdenMono _)
lemma exists_rank_ordered_by_ncard [Finite X] (H : SetHypergraph X) :
    ∃ rank : H → ℕ, Function.Injective rank ∧
      ∀ ⦃e f : H⦄, rank f < rank e → e.1.ncard ≤ f.1.ncard := by
  classical
  let := Fintype.ofFinite X
  let tie : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
  let key : H → (OrderDual ℕ ×ₗ Fin (Fintype.card H)) := fun e ↦
    toLex ((e.1.ncard : OrderDual ℕ), tie e)
  have key_injective : Function.Injective key := by
    intro e f hef
    apply tie.injective
    exact congrArg (fun z : OrderDual ℕ ×ₗ Fin (Fintype.card H) ↦ (ofLex z).2) hef
  let predecessors (e : H) : Set H := {f | key f < key e}
  have predecessors_ssubset {e f : H} (hef : key e < key f) :
      predecessors e ⊂ predecessors f := by
    constructor
    · intro g hg
      exact hg.trans hef
    · intro hsubset
      have he_mem_f : e ∈ predecessors f := hef
      have he_mem_e := hsubset he_mem_f
      exact (lt_irrefl (key e)) he_mem_e
  let rank : H → ℕ := fun e ↦ (predecessors e).ncard
  have rank_injective : Function.Injective rank := by
    intro e f hef
    by_contra hne
    have hkeyne : key e ≠ key f := fun h ↦ hne (key_injective h)
    rcases lt_or_gt_of_ne hkeyne with hlt | hgt
    · have hc := Set.ncard_lt_ncard (predecessors_ssubset hlt)
      exact (Nat.ne_of_lt hc) hef
    · have hc := Set.ncard_lt_ncard (predecessors_ssubset hgt)
      exact (Nat.ne_of_lt hc) hef.symm
  refine ⟨rank, rank_injective, ?_⟩
  intro e f hrank
  have hfe : key f < key e := by
    rcases lt_trichotomy (key f) (key e) with hlt | heq | hgt
    · exact hlt
    · have hfeq : f = e := key_injective heq
      subst f
      exfalso
      exact (Nat.lt_irrefl _) hrank
    · have hc := Set.ncard_lt_ncard (predecessors_ssubset hgt)
      exfalso
      exact (Nat.not_lt_of_ge hc.le) hrank
  rcases Prod.Lex.lt_iff.mp hfe with hcard | htie
  · exact hcard.le
  · have hcardeq : f.1.ncard = e.1.ncard := htie.1
    exact hcardeq.symm.le
def asIndexed (H : SetHypergraph X) : IndexedHypergraph X H where
  edge e := e.1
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
def matchingPart (H : SetHypergraph X) (M : Set H) (p : Finset M) : Set H :=
  Subtype.val '' (↑p : Set M)
lemma matchingPart_subset (H : SetHypergraph X) (M : Set H) (p : Finset M) :
    H.matchingPart M p ⊆ M := by
  rintro e ⟨e', _he', rfl⟩
  exact e'.2
lemma IsMatching.matchingPart {H : SetHypergraph X} {M : Set H}
    (hM : H.IsMatching M) (p : Finset M) :
    H.IsMatching (H.matchingPart M p) :=
  hM.mono (H.matchingPart_subset M p)
lemma IsMatching.coveredVertices_ncard_eq_sum [Finite X]
    {H : SetHypergraph X} {M : Set H} (hM : H.IsMatching M) :
    (H.coveredVertices M).ncard = ∑ᶠ e ∈ M, e.1.ncard := by
  classical
  let := Fintype.ofFinite X
  have hpairwise : M.PairwiseDisjoint (fun e : H ↦ e.1) := by
    intro e he f hf hef
    exact hM he hf hef
  calc
    (H.coveredVertices M).ncard = (⋃ e ∈ M, e.1).ncard := rfl
    _ = ∑ᶠ e ∈ M, e.1.ncard :=
      M.toFinite.ncard_biUnion (fun _ _ ↦ Set.toFinite _) hpairwise
lemma IsMatching.coveredVertices_matchingPart_ncard_eq_sum [Finite X]
    {H : SetHypergraph X} {M : Set H} (hM : H.IsMatching M) (p : Finset M) :
    (H.coveredVertices (H.matchingPart M p)).ncard =
      ∑ e ∈ p, e.1.1.ncard := by
  classical
  let := Fintype.ofFinite X
  have hpMatching := hM.matchingPart p
  have hcover := hpMatching.coveredVertices_ncard_eq_sum
  let Mp := H.matchingPart M p
  have hMpFinite : Mp.Finite := Mp.toFinite
  rw [finsum_mem_eq_finite_toFinset_sum
    (fun e : H ↦ e.1.ncard) hMpFinite] at hcover
  rw [hcover]
  let embed : M ↪ H := ⟨Subtype.val, Subtype.val_injective⟩
  have htoFinset : hMpFinite.toFinset = p.map embed := by
    ext e
    constructor
    · intro he
      have heMp : e ∈ Mp := hMpFinite.mem_toFinset.mp he
      obtain ⟨e', he'p, he'e⟩ := heMp
      exact Finset.mem_map.mpr ⟨e', he'p, he'e⟩
    · intro he
      obtain ⟨e', he'p, he'e⟩ := Finset.mem_map.mp he
      apply hMpFinite.mem_toFinset.mpr
      exact ⟨e', he'p, he'e⟩
  rw [htoFinset, Finset.sum_map]
  rfl
lemma IsMatching.exists_cover_bounded_partition [Finite X]
    {H : SetHypergraph X} {M : Set H} [Fintype M]
    (hM : H.IsMatching M) (A : ℕ) :
    ∃ P : Finpartition (Finset.univ : Finset M),
      (∀ p ∈ P.parts,
        p.card ≤ 1 ∨ (H.coveredVertices (H.matchingPart M p)).ncard ≤ A) ∧
      (P.parts.card - 1) * (A / 2 + 1) ≤
        (H.coveredVertices M).ncard := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨P, hcapacity, hcard⟩ :=
    exists_capacity_partition_card_bound
      (fun e : M ↦ e.1.1.ncard) A
  have hcapacity' : ∀ p ∈ P.parts,
      p.card ≤ 1 ∨ (H.coveredVertices (H.matchingPart M p)).ncard ≤ A := by
    intro p hp
    rcases hcapacity p hp with hpSmall | hpWeight
    · exact Or.inl hpSmall
    · right
      rw [hM.coveredVertices_matchingPart_ncard_eq_sum]
      exact hpWeight
  have hcover := hM.coveredVertices_ncard_eq_sum
  rw [finsum_mem_eq_finite_toFinset_sum
    (fun e : H ↦ e.1.ncard) M.toFinite] at hcover
  have hfinEq : M.toFinite.toFinset = M.toFinset := by
    ext e
    simp
  rw [hfinEq] at hcover
  have htotal : (∑ e : M, e.1.1.ncard) = (H.coveredVertices M).ncard := by
    calc
      (∑ e : M, e.1.1.ncard) =
          ∑ e ∈ M.toFinset, e.1.ncard := by
        symm
        exact Finset.sum_subtype M.toFinset (fun e ↦ Set.mem_toFinset)
          (fun e : H ↦ e.1.ncard)
      _ = (H.coveredVertices M).ncard := hcover.symm
  refine ⟨P, hcapacity', ?_⟩
  exact hcard.trans_eq htotal
lemma IsMatching.exists_cover_bounded_partition_refined [Finite X]
    {H : SetHypergraph X} {M : Set H} [Fintype M]
    (hM : H.IsMatching M) (A : ℕ) :
    ∃ P : Finpartition (Finset.univ : Finset M),
      (∀ p ∈ P.parts,
        p.card ≤ 1 ∨ (H.coveredVertices (H.matchingPart M p)).ncard ≤ A) ∧
      ((H.coveredVertices M).ncard ≤ A → P.parts.card ≤ 1) ∧
      (P.parts.card - 1) * (A / 2 + 1) ≤
        (H.coveredVertices M).ncard := by
  classical
  let := Fintype.ofFinite X
  by_cases hcover : (H.coveredVertices M).ncard ≤ A
  · by_cases hMnonempty : Nonempty M
    · have huniv : (Finset.univ : Finset M) ≠ ∅ :=
        Finset.univ_nonempty.ne_empty
      let P : Finpartition (Finset.univ : Finset M) :=
        Finpartition.indiscrete huniv
      have hparts : P.parts = {(Finset.univ : Finset M)} := rfl
      have hmatchingPart :
          H.matchingPart M (Finset.univ : Finset M) = M := by
        ext e
        constructor
        · intro he
          exact H.matchingPart_subset M Finset.univ he
        · intro he
          exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
      refine ⟨P, ?_, ?_, ?_⟩
      · intro p hp
        right
        have hp' : p = (Finset.univ : Finset M) := by
          simpa only [hparts, Finset.mem_singleton] using hp
        subst p
        simpa only [hmatchingPart] using hcover
      · intro _
        simp [hparts]
      · simp [hparts]
    · let : IsEmpty M := ⟨fun e ↦ hMnonempty ⟨e⟩⟩
      have hMcard : Fintype.card M = 0 := Fintype.card_eq_zero
      let P : Finpartition (Finset.univ : Finset M) := ⊥
      have hpartsCard : P.parts.card = 0 := by
        change ((⊥ : Finpartition (Finset.univ : Finset M)).parts).card = 0
        rw [Finpartition.card_bot]
        simp
      refine ⟨P, ?_, ?_, ?_⟩
      · intro p hp
        exfalso
        have hpos : 0 < P.parts.card := Finset.card_pos.mpr ⟨p, hp⟩
        omega
      · intro _
        rw [hpartsCard]
        simp
      · rw [hpartsCard]
        simp
  · obtain ⟨P, hcapacity, hcard⟩ := hM.exists_cover_bounded_partition A
    exact ⟨P, hcapacity, fun h ↦ (hcover h).elim, hcard⟩
lemma edgeColoring_iff_colorClasses_matching {H : SetHypergraph X}
    {κ : Type*} (color : H → κ) :
    (∀ ⦃e f : H⦄, e ≠ f → (e.1 ∩ f.1).Nonempty → color e ≠ color f) ↔
      ∀ a : κ, H.IsMatching {e | color e = a} := by
  constructor
  · intro hvalid a e he f hf hef
    rw [Set.disjoint_left]
    intro x hxe hxf
    exact (hvalid hef ⟨x, hxe, hxf⟩) (he.trans hf.symm)
  · intro hmatching e f hef hinter hsame
    obtain ⟨x, hxe, hxf⟩ := hinter
    have hdisjoint := hmatching (color e) (show color e = color e from rfl)
      (show color f = color e from hsame.symm) hef
    exact (Set.disjoint_left.mp hdisjoint hxe) hxf
def IsCoverBoundedColoring (H : SetHypergraph X) {K : Type*}
    (color : H → K) (A : ℕ) : Prop :=
  ∀ k : K,
    ({e : H | color e = k} : Set H).ncard ≤ 1 ∨
      (H.coveredVertices {e : H | color e = k}).ncard ≤ A
lemma exists_cover_bounded_recoloring [Fintype X]
    (H : SetHypergraph X) {K : Type v} [Fintype K]
    (color : H.EdgeColoring K) (A : ℕ) :
    ∃ (L : Type (max u v)) (_ : Fintype L),
      ∃ recolor : H.EdgeColoring L,
        H.IsCoverBoundedColoring recolor A ∧
          Fintype.card L ≤ Fintype.card K +
            ({k : K |
              A < (H.coveredVertices {e : H | color e = k}).ncard} : Set K).ncard *
              (Fintype.card X / (A / 2 + 1)) := by
  classical
  have hmatching : ∀ k : K, H.IsMatching {e : H | color e = k} :=
    (H.edgeColoring_iff_colorClasses_matching color).mp color.valid
  have hexists (k : K) :=
    (hmatching k).exists_cover_bounded_partition_refined A
  choose P hcapacity hsmall hcard using hexists
  let recolor : H → (Σ k : K, (P k).parts) := fun e ↦
    ⟨color e,
      ⟨(P (color e)).part ⟨e, rfl⟩,
        (P (color e)).part_mem.mpr (Finset.mem_univ _)⟩⟩
  have hproper :
      ∀ ⦃e f : H⦄, e ≠ f → (e.1 ∩ f.1).Nonempty → recolor e ≠ recolor f := by
    intro e f hef hinter heq
    exact color.valid hef hinter (congrArg Sigma.fst heq)
  let refined : H.EdgeColoring (Σ k : K, (P k).parts) :=
    ⟨recolor, hproper⟩
  refine ⟨Σ k : K, (P k).parts, inferInstance, refined, ?_, ?_⟩
  · rintro ⟨k, p⟩
    have hclassSubset :
        ({e : H | refined e = ⟨k, p⟩} : Set H) ⊆
          H.matchingPart {e : H | color e = k} p.1 := by
      intro e he
      have hfirst : color e = k := congrArg Sigma.fst he
      subst k
      have hsecond :
          (⟨(P (color e)).part ⟨e, rfl⟩,
              (P (color e)).part_mem.mpr (Finset.mem_univ _)⟩ :
            (P (color e)).parts) = p := by
        exact eq_of_heq ((Sigma.mk.inj_iff.mp he).2)
      have hePart : (⟨e, rfl⟩ : {f : H // color f = color e}) ∈ p.1 := by
        have hmem := (P (color e)).mem_part (Finset.mem_univ
          (⟨e, rfl⟩ : {f : H // color f = color e}))
        have hpart :
            (P (color e)).part ⟨e, rfl⟩ = p.1 :=
          congrArg Subtype.val hsecond
        rw [← hpart]
        exact hmem
      exact ⟨⟨e, rfl⟩, hePart, rfl⟩
    rcases hcapacity k p.1 p.2 with hp | hcover
    · left
      calc
        ({e : H | refined e = ⟨k, p⟩} : Set H).ncard ≤
            (H.matchingPart {e : H | color e = k} p.1).ncard :=
          Set.ncard_mono hclassSubset
        _ = p.1.card := by
          change (Subtype.val ''
            {e : {f : H // color f = k} | e ∈ p.1}).ncard =
            p.1.card
          rw [Set.ncard_image_of_injective _ Subtype.val_injective]
          simp
        _ ≤ 1 := hp
    · right
      apply (Set.ncard_mono ?_).trans hcover
      intro x hx
      simp only [coveredVertices, Set.mem_iUnion] at hx ⊢
      obtain ⟨e, heClass, hxe⟩ := hx
      exact ⟨e, hclassSubset heClass, hxe⟩
  · rw [Fintype.card_sigma]
    have hcoverAmbient (k : K) :
        (H.coveredVertices {e : H | color e = k}).ncard ≤
          Fintype.card X := by
      calc
        (H.coveredVertices {e : H | color e = k}).ncard ≤
            (Set.univ : Set X).ncard :=
          Set.ncard_mono (Set.subset_univ _)
        _ = Fintype.card X := by simp
    calc
      (∑ k : K, Fintype.card ↥(P k).parts) =
          ∑ k : K, (P k).parts.card := by
        simp only [Fintype.card_coe]
      _ ≤ ∑ k : K,
          (1 + if A < (H.coveredVertices {e : H | color e = k}).ncard then
            Fintype.card X / (A / 2 + 1) else 0) := by
        apply Finset.sum_le_sum
        intro k _
        split
        next hlarge =>
          have hquot : (P k).parts.card - 1 ≤
              Fintype.card X / (A / 2 + 1) := by
            apply (Nat.le_div_iff_mul_le (by omega)).2
            exact (hcard k).trans (hcoverAmbient k)
          omega
        next hnotlarge =>
          have hsmall' := hsmall k (Nat.le_of_not_gt hnotlarge)
          omega
      _ = Fintype.card K +
          ({k : K |
            A < (H.coveredVertices {e : H | color e = k}).ncard} : Set K).ncard *
            (Fintype.card X / (A / 2 + 1)) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.mul_one]
        congr 1
        let q := Fintype.card X / (A / 2 + 1)
        let bad : K → Prop := fun k ↦
          A < (H.coveredVertices {e : H | color e = k}).ncard
        change (∑ k : K, if bad k then q else 0) =
          ({k : K | bad k} : Set K).ncard * q
        calc
          (∑ k : K, if bad k then q else 0) =
              ∑ k : K, (if bad k then 1 else 0) * q := by
            apply Finset.sum_congr rfl
            intro k _
            by_cases hk : bad k <;> simp [hk]
          _ = (∑ k : K, if bad k then 1 else 0) * q := by
            rw [Finset.sum_mul]
          _ = ((Finset.univ.filter bad).card : ℕ) * q := by
            congr 1
            rw [← Finset.sum_filter]
            simp
          _ = ({k : K | bad k} : Set K).ncard * q := by
            congr 1
            calc
              (Finset.univ.filter bad).card = Fintype.card {k : K // bad k} :=
                (Fintype.card_subtype bad).symm
              _ = ({k : K | bad k} : Set K).ncard :=
                Set.fintypeCard_eq_ncard ({k : K | bad k} : Set K)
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
def lineGraph (H : SetHypergraph X) : SimpleGraph H where
  Adj e f := e ≠ f ∧ (e.1 ∩ f.1).Nonempty
  symm := ⟨by
    rintro e f ⟨hef, x, hxe, hxf⟩
    exact ⟨hef.symm, x, hxf, hxe⟩⟩
  loopless := ⟨by
    intro e he
    exact he.1 rfl⟩
lemma incidentEdges_ncard_le_div_of_min_size [Fintype X]
    (H : SetHypergraph X) (hlinear : H.IsLinear) (x : X) (r : ℕ)
    (hr : 2 ≤ r) (hsize : ∀ e : H, r ≤ e.1.ncard) :
    (H.incidentEdges x).ncard ≤ (Fintype.card X - 1) / (r - 1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).2
  exact H.incidentEdges_ncard_mul_sub_one_le hlinear x r
    (fun e _he ↦ hsize e)
def nontrivialEdges (H : SetHypergraph X) : SetHypergraph X :=
  {e | e ∈ H ∧ 2 ≤ e.ncard}
def nontrivialIncidentEdges (H : SetHypergraph X) (x : X) : Set H :=
  {e | 2 ≤ e.1.ncard ∧ x ∈ e.1}
lemma nontrivialIncidentEdges_ncard_lt [Fintype X]
    (H : SetHypergraph X) (hlinear : H.IsLinear) (x : X)
    (hsingleton : ({x} : Set X) ∈ H) :
    (H.nontrivialIncidentEdges x).ncard < Fintype.card X := by
  classical
  let singletonEdge : H := ⟨{x}, hsingleton⟩
  have hproper : H.nontrivialIncidentEdges x ⊂ H.incidentEdges x := by
    constructor
    · intro e he
      exact he.2
    · intro hsubset
      have hmem : singletonEdge ∈ H.incidentEdges x := by simp [singletonEdge, incidentEdges]
      have hbad := hsubset hmem
      have : 2 ≤ ({x} : Set X).ncard := hbad.1
      simp at this
  exact (Set.ncard_lt_ncard hproper).trans_le (H.incidentEdges_ncard_le hlinear x)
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
theorem edgeColorable_of_nontrivialEdges [Fintype X] [Nonempty X]
    (H : SetHypergraph X) (hlinear : H.IsLinear)
    (hcore : H.nontrivialEdges.EdgeColorable (Fintype.card X)) :
    H.EdgeColorable (Fintype.card X) := by
  classical
  obtain ⟨c⟩ := hcore
  let fallback : Fin (Fintype.card X) := ⟨0, Fintype.card_pos⟩
  let coreColor (e : H) : Fin (Fintype.card X) :=
    if he : 2 ≤ e.1.ncard then c ⟨e.1, e.2, he⟩ else fallback
  let used (x : X) : Finset (Fin (Fintype.card X)) :=
    (H.nontrivialIncidentEdges x).toFinset.image coreColor
  have used_card_lt (x : X) (hx : ({x} : Set X) ∈ H) :
      (used x).card < Fintype.card X := by
    calc
      (used x).card ≤ (H.nontrivialIncidentEdges x).toFinset.card :=
        Finset.card_image_le
      _ = (H.nontrivialIncidentEdges x).ncard := by
        rw [Set.ncard_eq_toFinset_card']
      _ < Fintype.card X := H.nontrivialIncidentEdges_ncard_lt hlinear x hx
  let singletonColor (x : X) : Fin (Fintype.card X) :=
    if hx : ({x} : Set X) ∈ H then
      Classical.choose (Finset.exists_mem_notMem_of_card_lt_card
        (s := used x) (t := Finset.univ) (by simpa using used_card_lt x hx))
    else fallback
  have singletonColor_not_used (x : X) (hx : ({x} : Set X) ∈ H) :
      singletonColor x ∉ used x := by
    simp only [singletonColor, dif_pos hx]
    exact (Classical.choose_spec (Finset.exists_mem_notMem_of_card_lt_card
      (s := used x) (t := Finset.univ) (by simpa using used_card_lt x hx))).2
  let finalColor (e : H) : Fin (Fintype.card X) :=
    if he : 2 ≤ e.1.ncard then coreColor e
    else if hne : e.1.Nonempty then singletonColor (Classical.choose hne)
    else fallback
  have finalColor_of_nontrivial (e : H) (he : 2 ≤ e.1.ncard) :
      finalColor e = c ⟨e.1, e.2, he⟩ := by
    simp [finalColor, coreColor, he]
  have subsingleton_of_not_nontrivial (e : H) (he : ¬2 ≤ e.1.ncard) :
      e.1.Subsingleton := by
    apply Set.ncard_le_one_iff_subsingleton.mp
    omega
  refine ⟨{ color := finalColor, valid := ?_ }⟩
  intro e f hef hinter
  obtain ⟨x, hxe, hxf⟩ := hinter
  by_cases he : 2 ≤ e.1.ncard
  · by_cases hf : 2 ≤ f.1.ncard
    · rw [finalColor_of_nontrivial e he, finalColor_of_nontrivial f hf]
      apply c.valid
      · intro hcoreeq
        apply hef
        apply Subtype.ext
        exact congrArg (fun z : H.nontrivialEdges ↦ z.1) hcoreeq
      · exact ⟨x, hxe, hxf⟩
    · have hfnonempty : f.1.Nonempty := ⟨x, hxf⟩
      have hfsub := subsingleton_of_not_nontrivial f hf
      have hchoice : Classical.choose hfnonempty = x :=
        hfsub (Classical.choose_spec hfnonempty) hxf
      have hfset : f.1 = {x} := by
        ext y
        constructor
        · intro hy
          have : y = x := hfsub hy hxf
          simp [this]
        · intro hy
          have : y = x := by simpa using hy
          simpa [this] using hxf
      have hxsingleton : ({x} : Set X) ∈ H := by
        rw [← hfset]
        exact f.2
      have heIncident : e ∈ H.nontrivialIncidentEdges x := ⟨he, hxe⟩
      have heUsed : coreColor e ∈ used x := by
        exact Finset.mem_image.mpr ⟨e, Set.mem_toFinset.mpr heIncident, rfl⟩
      have hcolors : coreColor e ≠ singletonColor x := by
        intro hsame
        exact singletonColor_not_used x hxsingleton (hsame ▸ heUsed)
      rw [show finalColor e = coreColor e by simp [finalColor, he]]
      rw [show finalColor f = singletonColor x by
        simp [finalColor, hf, hfnonempty, hchoice]]
      exact hcolors
  · by_cases hf : 2 ≤ f.1.ncard
    · have henonempty : e.1.Nonempty := ⟨x, hxe⟩
      have hesum := subsingleton_of_not_nontrivial e he
      have hchoice : Classical.choose henonempty = x :=
        hesum (Classical.choose_spec henonempty) hxe
      have heset : e.1 = {x} := by
        ext y
        constructor
        · intro hy
          have : y = x := hesum hy hxe
          simp [this]
        · intro hy
          have : y = x := by simpa using hy
          simpa [this] using hxe
      have hxsingleton : ({x} : Set X) ∈ H := by
        rw [← heset]
        exact e.2
      have hfIncident : f ∈ H.nontrivialIncidentEdges x := ⟨hf, hxf⟩
      have hfUsed : coreColor f ∈ used x := by
        exact Finset.mem_image.mpr ⟨f, Set.mem_toFinset.mpr hfIncident, rfl⟩
      have hcolors : singletonColor x ≠ coreColor f := by
        intro hsame
        exact singletonColor_not_used x hxsingleton (hsame.symm ▸ hfUsed)
      rw [show finalColor e = singletonColor x by
        simp [finalColor, he, henonempty, hchoice]]
      rw [show finalColor f = coreColor f by simp [finalColor, hf]]
      exact hcolors
    · have hesub := subsingleton_of_not_nontrivial e he
      have hfsub := subsingleton_of_not_nontrivial f hf
      exfalso
      apply hef
      apply Subtype.ext
      ext y
      constructor
      · intro hy
        have hyx : y = x := hesub hy hxe
        exact hyx ▸ hxf
      · intro hy
        have hyx : y = x := hfsub hy hxf
        exact hyx ▸ hxe
theorem edgeColorable_card_add_div_add_one [Fintype X]
    (H : SetHypergraph X) (hlinear : H.IsLinear)
    (r : ℕ) (hr : 2 ≤ r) (hmin : ∀ e : H, r ≤ e.1.ncard) :
    H.EdgeColorable
      (Fintype.card X + Fintype.card X / (r - 1) + 1) := by
  classical
  obtain ⟨rank, hrank, horder⟩ := H.exists_rank_ordered_by_ncard
  have hbound : ∀ e : H,
      (H.asIndexed.earlierNeighborSet rank e).ncard <
        Fintype.card X + Fintype.card X / (r - 1) + 1 := by
    intro e
    have hle := H.earlierNeighborEdges_ncard_le_card_add_div
      hlinear rank horder r hr hmin e
    change (H.earlierNeighborEdges rank e).ncard <
      Fintype.card X + Fintype.card X / (r - 1) + 1
    omega
  obtain ⟨c⟩ := H.asIndexed.edgeColorable_of_earlierNeighbor_ncard_lt
    (Nat.succ_pos _) rank hrank hbound
  exact ⟨{ color := c.color, valid := c.valid }⟩
theorem edgeColorable_of_edge_ncard_le_two [Fintype X] [Nonempty X]
    (H : SetHypergraph X) (hlinear : H.IsLinear)
    (hmax : ∀ e : H, e.1.ncard ≤ 2) :
    H.EdgeColorable (Fintype.card X) := by
  classical
  let n := Fintype.card X
  let : NeZero n := ⟨Fintype.card_ne_zero⟩
  let encode : X ≃ Fin n := Fintype.equivFin X
  let weight : X → ZMod n := fun x ↦ ZMod.finEquiv n (encode x)
  let coreColor (e : H.nontrivialEdges) : Fin n :=
    (ZMod.finEquiv n).symm (∑ x ∈ e.1.toFinset, weight x)
  have hcore : H.nontrivialEdges.EdgeColorable n := by
    refine ⟨{ color := coreColor, valid := ?_ }⟩
    intro e f hef hinter hsame
    obtain ⟨x, hxe, hxf⟩ := hinter
    have hecard : e.1.ncard = 2 :=
      le_antisymm (hmax ⟨e.1, e.2.1⟩) e.2.2
    have hfcard : f.1.ncard = 2 :=
      le_antisymm (hmax ⟨f.1, f.2.1⟩) f.2.2
    have hxeft : x ∈ e.1.toFinset := Set.mem_toFinset.mpr hxe
    have hxfft : x ∈ f.1.toFinset := Set.mem_toFinset.mpr hxf
    have heerase : (e.1.toFinset.erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hxeft]
      rw [← Set.ncard_eq_toFinset_card' e.1, hecard]
    have hferase : (f.1.toFinset.erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hxfft]
      rw [← Set.ncard_eq_toFinset_card' f.1, hfcard]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp heerase
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hferase
    have hsums : (∑ a ∈ e.1.toFinset, weight a) =
        ∑ a ∈ f.1.toFinset, weight a := by
      exact (ZMod.finEquiv n).symm.injective hsame
    have heraseSums : (∑ a ∈ e.1.toFinset.erase x, weight a) =
        ∑ a ∈ f.1.toFinset.erase x, weight a := by
      rw [← e.1.toFinset.sum_erase_add weight hxeft,
        ← f.1.toFinset.sum_erase_add weight hxfft] at hsums
      exact add_right_cancel hsums
    rw [hy, hz] at heraseSums
    simp only [Finset.sum_singleton] at heraseSums
    have hyz : y = z := by
      apply encode.injective
      apply (ZMod.finEquiv n).injective
      exact heraseSums
    apply hef
    apply Subtype.ext
    apply Set.toFinset_inj.mp
    calc
      e.1.toFinset = insert x (e.1.toFinset.erase x) :=
        (Finset.insert_erase hxeft).symm
      _ = insert x (f.1.toFinset.erase x) := by rw [hy, hz, hyz]
      _ = f.1.toFinset := Finset.insert_erase hxfft
  simpa [n] using H.edgeColorable_of_nontrivialEdges hlinear hcore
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
lemma EdgeColorable.of_subset {H J : SetHypergraph X} {k : ℕ}
    (hcolor : J.EdgeColorable k) (hHJ : H ⊆ J) : H.EdgeColorable k := by
  obtain ⟨c⟩ := hcolor
  exact ⟨c.restrict hHJ⟩
def IsPairComplete (H : SetHypergraph X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ e ∈ H, x ∈ e ∧ y ∈ e
def pairCompletion (H : SetHypergraph X) : SetHypergraph X :=
  H ∪ {e | e.ncard = 2 ∧ ∀ f ∈ H, ¬e ⊆ f}
lemma subset_pairCompletion (H : SetHypergraph X) : H ⊆ H.pairCompletion :=
  Set.subset_union_left
lemma pair_inter_subsingleton_or_subset [Finite X] {e f : Set X}
    (he : e.ncard = 2) : (e ∩ f).Subsingleton ∨ e ⊆ f := by
  classical
  let := Fintype.ofFinite X
  by_cases hi : (e ∩ f).Subsingleton
  · exact Or.inl hi
  · right
    have hcard : e.ncard ≤ (e ∩ f).ncard := by
      have hnot : ¬(e ∩ f).ncard ≤ 1 := by
        intro h
        exact hi (Set.ncard_le_one_iff_subsingleton.mp h)
      omega
    have heq : e ∩ f = e := Set.eq_of_subset_of_ncard_le Set.inter_subset_left hcard
    rw [← heq]
    exact Set.inter_subset_right
lemma pairCompletion_isLinear [Finite X] {H : SetHypergraph X}
    (hH : H.IsLinear) : H.pairCompletion.IsLinear := by
  classical
  let := Fintype.ofFinite X
  intro e he f hf hef
  rcases he with he | he <;> rcases hf with hf | hf
  · exact hH he hf hef
  · rcases pair_inter_subsingleton_or_subset (f := e) hf.1 with hsub | hsub
    · simpa only [Set.inter_comm] using hsub
    · exact (hf.2 e he hsub).elim
  · rcases pair_inter_subsingleton_or_subset (f := f) he.1 with hsub | hsub
    · exact hsub
    · exact (he.2 f hf hsub).elim
  · rcases pair_inter_subsingleton_or_subset (f := f) he.1 with hsub | hsub
    · exact hsub
    · exact (hef (Set.eq_of_subset_of_ncard_le hsub (by rw [hf.1, he.1]))).elim
lemma pairCompletion_isPairComplete (H : SetHypergraph X) :
    H.pairCompletion.IsPairComplete := by
  classical
  intro x y hxy
  by_cases hcovered : ∃ e ∈ H, x ∈ e ∧ y ∈ e
  · obtain ⟨e, he, hx, hy⟩ := hcovered
    exact ⟨e, Or.inl he, hx, hy⟩
  · refine ⟨{x, y}, Or.inr ⟨Set.ncard_pair hxy, ?_⟩, by simp, by simp⟩
    intro f hf hsub
    exact hcovered ⟨f, hf, hsub (by simp), hsub (by simp)⟩
lemma pairCompletion_min_size {H : SetHypergraph X}
    (hsize : ∀ e ∈ H, 2 ≤ e.ncard) :
    ∀ e ∈ H.pairCompletion, 2 ≤ e.ncard := by
  intro e he
  rcases he with he | he
  · exact hsize e he
  · exact he.1.ge
lemma sum_incident_ncard_sub_one_eq [Fintype X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (hcomplete : H.IsPairComplete) (x : X) :
    (∑ e : H.incidentEdges x, (e.1.1.ncard - 1)) = Fintype.card X - 1 := by
  classical
  let Fiber (e : H.incidentEdges x) := (e.1.1 \ {x} : Set X)
  let code (p : Σ e : H.incidentEdges x, Fiber e) : (Set.univ \ {x} : Set X) :=
    ⟨p.2.1, Set.mem_univ _, p.2.2.2⟩
  have hinj : Function.Injective code := by
    intro p q hpq
    have hpoint : p.2.1 = q.2.1 := congrArg Subtype.val hpq
    have hedge : p.1.1 = q.1.1 := by
      apply Subtype.ext
      by_contra hne
      have hsub := hlinear p.1.1.2 q.1.1.2 hne
      have hxmem : x ∈ p.1.1.1 ∩ q.1.1.1 := ⟨p.1.2, q.1.2⟩
      have hymem : p.2.1 ∈ p.1.1.1 ∩ q.1.1.1 := by
        exact ⟨p.2.2.1, hpoint ▸ q.2.2.1⟩
      exact p.2.2.2 (hsub hymem hxmem)
    have hindex : p.1 = q.1 := Subtype.ext hedge
    apply Sigma.ext hindex
    exact (Subtype.heq_iff_coe_eq (fun z ↦ by rw [hindex])).2 hpoint
  have hsurj : Function.Surjective code := by
    intro y
    have hyx : y.1 ≠ x := y.2.2
    obtain ⟨e, he, hx, hy⟩ := hcomplete x y.1 hyx.symm
    refine ⟨⟨⟨⟨e, he⟩, hx⟩, ⟨y.1, hy, hyx⟩⟩, ?_⟩
    exact Subtype.ext rfl
  have hcard := Fintype.card_congr (Equiv.ofBijective code ⟨hinj, hsurj⟩)
  have hdiff (e : H.incidentEdges x) :
      (e.1.1 \ {x}).ncard = e.1.1.ncard - 1 := by
    have hx : x ∈ e.1.1 := e.2
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx), Set.ncard_singleton]
  calc
    (∑ e : H.incidentEdges x, (e.1.1.ncard - 1)) =
        ∑ e : H.incidentEdges x, Fintype.card (Fiber e) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Set.fintypeCard_eq_ncard, hdiff]
    _ = Fintype.card (Σ e : H.incidentEdges x, Fiber e) := by
      rw [Fintype.card_sigma]
    _ = Fintype.card (Set.univ \ {x} : Set X) := hcard
    _ = (Set.univ \ {x} : Set X).ncard := Set.fintypeCard_eq_ncard _
    _ = Fintype.card X - 1 := by
      rw [Set.ncard_sdiff (show ({x} : Set X) ⊆ Set.univ by simp)]
      simp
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
lemma incident_degree_add_excess [Fintype X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (hcomplete : H.IsPairComplete)
    (hsize : ∀ e : H, 2 ≤ e.1.ncard) (x : X) :
    (H.incidentEdges x).ncard + H.incidentExcess x = Fintype.card X - 1 := by
  classical
  calc
    (H.incidentEdges x).ncard + H.incidentExcess x =
        (∑ _e : H.incidentEdges x, 1) +
          ∑ e : H.incidentEdges x, (e.1.1.ncard - 2) := by
            simp [incidentExcess, Set.fintypeCard_eq_ncard]
    _ = ∑ e : H.incidentEdges x, (1 + (e.1.1.ncard - 2)) :=
      (Finset.sum_add_distrib).symm
    _ = ∑ e : H.incidentEdges x, (e.1.1.ncard - 1) := by
      apply Finset.sum_congr rfl
      intro e _
      have he := hsize e.1
      omega
    _ = Fintype.card X - 1 := H.sum_incident_ncard_sub_one_eq hlinear hcomplete x
lemma incidentExcess_eq_degree_deficit [Fintype X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (hcomplete : H.IsPairComplete)
    (hsize : ∀ e : H, 2 ≤ e.1.ncard) (x : X) :
    H.incidentExcess x = Fintype.card X - 1 - (H.incidentEdges x).ncard := by
  have h := H.incident_degree_add_excess hlinear hcomplete hsize x
  omega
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
lemma twice_incident_degree_le_card_add_graph_degree [Fintype X]
    (H : SetHypergraph X) (hlinear : H.IsLinear) (hcomplete : H.IsPairComplete)
    (hsize : ∀ e : H, 2 ≤ e.1.ncard) (x : X) :
    2 * (H.incidentEdges x).ncard ≤
      Fintype.card X - 1 + (H.twoGraph.neighborSet x).ncard := by
  have hsplit := H.twoGraph_degree_add_largeDegree hsize x
  have hexcess := H.incident_degree_add_excess hlinear hcomplete hsize x
  have hlarge := H.largeDegree_le_incidentExcess x
  omega
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]
def colorCovered (H : SetHypergraph V) (c : H.EdgeColoring I) (i : I) : Set V :=
  {v | ∃ e : H, c.color e = i ∧ v ∈ e.1}
def vertexSupport (H : SetHypergraph V) : Set V := {v | ∃ e : H, v ∈ e.1}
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
def largePart (H : SetHypergraph V) : SetHypergraph V := {e | e ∈ H ∧ 3 ≤ e.ncard}
theorem largePart_incident_ncard (H : SetHypergraph V) (v : V) :
    (H.largePart.incidentEdges v).ncard = H.largeDegree v := by
  let e : H.largePart.incidentEdges v ≃ {e : H.incidentEdges v // 3 ≤ e.1.1.ncard} :=
    { toFun := fun e ↦ ⟨⟨⟨e.1.1, e.1.2.1⟩, e.2⟩, e.1.2.2⟩
      invFun := fun e ↦ ⟨⟨e.1.1.1, e.1.1.2, e.2⟩, e.1.2⟩
      left_inv := fun e ↦ rfl
      right_inv := fun e ↦ rfl }
  have hcard := Fintype.card_congr e
  simpa only [largeDegree, Set.fintypeCard_eq_ncard] using hcard
theorem largePart_support_degree_pos (H : SetHypergraph V) {v : V}
    (hv : v ∈ H.largePart.vertexSupport) : 0 < H.largeDegree v := by
  obtain ⟨e, he⟩ := hv
  rw [← H.largePart_incident_ncard v]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, he⟩
theorem large_coloring_parity_degree_budget (H : SetHypergraph V)
    (hlinear : H.IsLinear) (hcomplete : H.IsPairComplete)
    (hsize : ∀ e : H, 2 ≤ e.1.ncard) (c : H.largePart.EdgeColoring I) (v : V) :
    (H.twoGraph.neighborSet v).ncard +
      (∑ i : I, if v ∈ H.largePart.colorCovered c i then 1 else 0) +
      (if v ∈ H.largePart.vertexSupport then 1 else 0) ≤ Fintype.card V - 1 := by
  rw [colorCovered_count, H.largePart_incident_ncard]
  have hsplit := H.twoGraph_degree_add_largeDegree hsize v
  have hbudget := H.incident_degree_add_excess hlinear hcomplete hsize v
  have hexcess := H.largeDegree_le_incidentExcess v
  by_cases hv : v ∈ H.largePart.vertexSupport
  · rw [if_pos hv]
    have hpos := H.largePart_support_degree_pos hv
    omega
  · rw [if_neg hv]
    omega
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
theorem sum_colorCovered_ncard (H : SetHypergraph V) (c : H.EdgeColoring I) :
    (∑ i : I, (H.colorCovered c i).ncard) = ∑ e : H, e.1.ncard := by
  classical
  calc
    (∑ i : I, (H.colorCovered c i).ncard) =
        ∑ i : I, ∑ v : V, if v ∈ H.colorCovered c i then 1 else 0 := by
      exact sum_congr rfl (fun i _ ↦ ncard_eq_sum_indicator _)
    _ = ∑ v : V, ∑ i : I, if v ∈ H.colorCovered c i then 1 else 0 := sum_comm
    _ = ∑ v : V, (H.incidentEdges v).ncard := by simp only [colorCovered_count]
    _ = ∑ v : V, ∑ e : H, if v ∈ e.1 then 1 else 0 := by
      apply sum_congr rfl
      intro v _
      exact ncard_eq_sum_indicator (H.incidentEdges v)
    _ = ∑ e : H, ∑ v : V, if v ∈ e.1 then 1 else 0 := sum_comm
    _ = ∑ e : H, e.1.ncard := by
      exact sum_congr rfl (fun e _ ↦ (ncard_eq_sum_indicator _).symm)
omit [Fintype I] [Fintype V] in
theorem colorCovered_eq_coveredVertices (H : SetHypergraph V) (c : H.EdgeColoring I) (i : I) :
    H.colorCovered c i = H.coveredVertices {e | c.color e = i} := by
  ext v
  simp [colorCovered, coveredVertices]
omit [Fintype I] in
theorem large_colorClasses_mul_le_total_incidence [Finite I] (H : SetHypergraph V)
    (c : H.EdgeColoring I) (A : ℕ) :
    ({i : I | A < (H.coveredVertices {e | c.color e = i}).ncard} : Set I).ncard * (A + 1) ≤
      ∑ e : H, e.1.ncard := by
  classical
  let := Fintype.ofFinite I
  let B := (univ : Finset I).filter fun i ↦ A < (H.colorCovered c i).ncard
  have hcard : B.card =
      ({i : I | A < (H.coveredVertices {e | c.color e = i}).ncard} : Set I).ncard := by
    rw [ncard_eq_sum_indicator]
    simp only [sum_boole, Set.mem_ofPred_eq, ← colorCovered_eq_coveredVertices]
    rfl
  rw [← hcard, ← H.sum_colorCovered_ncard c]
  calc
    B.card * (A + 1) = ∑ _i ∈ B, (A + 1) := by simp
    _ ≤ ∑ i ∈ B, (H.colorCovered c i).ncard := by
      apply sum_le_sum
      intro i hi
      exact (mem_filter.mp hi).2
    _ ≤ ∑ i : I, (H.colorCovered c i).ncard := sum_le_sum_of_subset (subset_univ _)
omit [Fintype V] in
theorem coveredVertices_ncard_le_of_singleton_class [Finite V] (H : SetHypergraph V) (S : Set
  H) (A : ℕ)
    (hS : S.ncard ≤ 1) (hedge : ∀ e : H, e.1.ncard ≤ A) :
    (H.coveredVertices S).ncard ≤ A := by
  classical
  let := Fintype.ofFinite V
  by_cases hnonempty : S.Nonempty
  · obtain ⟨e, he⟩ := hnonempty
    have hs : H.coveredVertices S ⊆ e.1 := by
      intro v hv
      obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hv
      obtain ⟨hfS, hvf⟩ := Set.mem_iUnion.mp hf
      have hfe := (Set.ncard_le_one_iff_subsingleton.mp hS) hfS he
      exact hfe ▸ hvf
    exact (Set.ncard_le_ncard hs).trans (hedge e)
  · have hSempty := Set.not_nonempty_iff_eq_empty.mp hnonempty
    simp [hSempty, coveredVertices]
end SetHypergraph
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
variable {V J : Type*} (X : Set V) (active : X → Finset J)
def requestSource (e : ActiveRequest active) : V := e.1.1.1
def partnerVertices (partner : ActiveRequest active → V) (i : J) : Set V :=
  {v | ∃ e : ActiveRequest active, e.1.2 = i ∧ partner e = v}
def crossMatching (G : _root_.SimpleGraph V) (partner : ActiveRequest active → V)
    (hadj : ∀ e, G.Adj (requestSource X active e) (partner e)) (i : J) : G.Subgraph :=
  pairingSubgraph G (fun e : {e : ActiveRequest active // e.1.2 = i} ↦ requestSource X active e.1)
    (fun e ↦ partner e.1) (fun e ↦ hadj e.1)
theorem crossMatching_verts (G : _root_.SimpleGraph V) (partner : ActiveRequest active → V)
    (hadj : ∀ e, G.Adj (requestSource X active e) (partner e)) (i : J) (v : V) :
    v ∈ (crossMatching X active G partner hadj i).verts ↔
      ∃ e : ActiveRequest active, e.1.2 = i ∧ (requestSource X active e = v ∨ partner e = v) := by
  rw [crossMatching, pairingSubgraph_verts]
  constructor
  · rintro (⟨e, he⟩ | ⟨e, he⟩)
    · exact ⟨e.1, e.2, Or.inl he⟩
    · exact ⟨e.1, e.2, Or.inr he⟩
  · rintro ⟨e, hi, h | h⟩
    · exact Or.inl ⟨⟨e, hi⟩, h⟩
    · exact Or.inr ⟨⟨e, hi⟩, h⟩
theorem crossMatching_adj (G : _root_.SimpleGraph V) (partner : ActiveRequest active → V)
    (hadj : ∀ e, G.Adj (requestSource X active e) (partner e)) (i : J) (x y : V) :
    (crossMatching X active G partner hadj i).Adj x y ↔
      ∃ e : ActiveRequest active, e.1.2 = i ∧
        ((requestSource X active e = x ∧ partner e = y) ∨
          (requestSource X active e = y ∧ partner e = x)) := by
  rw [crossMatching, pairingSubgraph_adj]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e.1, e.2, he⟩
  · rintro ⟨e, hi, he⟩
    exact ⟨⟨e, hi⟩, he⟩
theorem crossMatching_isMatching (G : _root_.SimpleGraph V) (partner : ActiveRequest active → V)
    (hadj : ∀ e, G.Adj (requestSource X active e) (partner e))
    (hout : ∀ e, partner e ∉ X)
    (hproper : ∀ e f, e ≠ f → e.1.2 = f.1.2 → partner e ≠ partner f) (i : J) :
    (crossMatching X active G partner hadj i).IsMatching := by
  apply pairingSubgraph_isMatching
  · intro e f h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Subtype.ext h) (e.2.trans f.2.symm)
  · intro e f h
    apply Subtype.ext
    by_contra hef
    exact hproper e.1 f.1 hef (e.2.trans f.2.symm) h
  · apply Set.disjoint_left.mpr
    rintro v ⟨e, he⟩ ⟨f, hf⟩
    have hv : v ∈ X := he ▸ e.1.1.1.2
    have hf' : partner f.1 = v := hf
    apply hout f.1
    rw [hf']
    exact hv
theorem crossMatching_mem_of_outlier (G : _root_.SimpleGraph V) (partner : ActiveRequest active → V)
    (hadj : ∀ e, G.Adj (requestSource X active e) (partner e)) (hout : ∀ e, partner e ∉ X)
    (i : J) (u : X) :
    u.1 ∈ (crossMatching X active G partner hadj i).verts ↔ i ∈ active u := by
  rw [crossMatching_verts]
  constructor
  · rintro ⟨e, hi, hs | hp⟩
    · have heu : e.1.1 = u := Subtype.ext hs
      have h := e.2
      rwa [hi, heu] at h
    · exact (hout e (hp ▸ u.2)).elim
  · intro hi
    exact ⟨⟨(u, i), hi⟩, rfl, Or.inl rfl⟩
theorem crossMatching_mem_of_not_outlier (G : _root_.SimpleGraph V)
    (partner : ActiveRequest active → V)
    (hadj : ∀ e, G.Adj (requestSource X active e) (partner e))
    (i : J) {v : V} (hv : v ∉ X) :
    v ∈ (crossMatching X active G partner hadj i).verts ↔ v ∈ partnerVertices X active partner
      i := by
  rw [crossMatching_verts]
  constructor
  · rintro ⟨e, hi, hs | hp⟩
    · exact (hv (hs ▸ e.1.1.2)).elim
    · exact ⟨e, hi, hp⟩
  · rintro ⟨e, hi, hp⟩
    exact ⟨e, hi, Or.inr hp⟩
theorem crossMatching_pairwise_disjoint (G : _root_.SimpleGraph V)
    (partner : ActiveRequest active → V)
    (hadj : ∀ e, G.Adj (requestSource X active e) (partner e)) (hout : ∀ e, partner e ∉ X)
    (hproper : ∀ e f, e ≠ f → (e.1.1 = f.1.1 ∨ e.1.2 = f.1.2) → partner e ≠ partner f) :
    Pairwise (fun i j ↦ Disjoint (crossMatching X active G partner hadj i).spanningCoe
      (crossMatching X active G partner hadj j).spanningCoe) := by
  have hne : ∀ e f, requestSource X active e ≠ partner f := by
    intro e f h
    apply hout f
    rw [← h]
    exact e.1.1.2
  have hsame : ∀ e f, requestSource X active e = requestSource X active f →
      partner e = partner f → e = f := by
    intro e f hs hp
    by_contra hef
    exact hproper e f hef (Or.inl (Subtype.ext hs)) hp
  intro i j hij
  apply _root_.SimpleGraph.disjoint_left.mpr
  intro x y hixy hjxy
  obtain ⟨e, he, hexy⟩ := (crossMatching_adj X active G partner hadj i x y).mp hixy
  obtain ⟨f, hf, hfxy⟩ := (crossMatching_adj X active G partner hadj j x y).mp hjxy
  have hcolors (hef : e = f) : False :=
    hij (he.symm.trans ((congrArg (fun e ↦ e.1.2) hef).trans hf))
  rcases hexy with hexy | hexy <;> rcases hfxy with hfxy | hfxy
  · exact hcolors (hsame e f (hexy.1.trans hfxy.1.symm) (hexy.2.trans hfxy.2.symm))
  · exact hne e f (hexy.1.trans hfxy.2.symm)
  · exact hne e f (hexy.1.trans hfxy.2.symm)
  · exact hcolors (hsame e f (hexy.1.trans hfxy.1.symm) (hexy.2.trans hfxy.2.symm))
theorem partnerVertices_subset_compl (partner : ActiveRequest active → V)
    (hout : ∀ e, partner e ∉ X) (i : J) : partnerVertices X active partner i ⊆ Xᶜ := by
  rintro v ⟨e, _, rfl⟩
  exact hout e
theorem partnerVertices_ncard_le [Finite V] [Finite J]
    (partner : ActiveRequest active → V) (i : J) :
    (partnerVertices X active partner i).ncard ≤ X.ncard := by
  classical
  let := Fintype.ofFinite J
  let := Fintype.ofFinite V
  let D : Set (ActiveRequest active) := {e | e.1.2 = i}
  let code : D → X := fun e ↦ e.1.1.1
  have hinj : Function.Injective code := by
    intro e f h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext h (e.2.trans f.2.symm)
  have hcard : D.ncard ≤ X.ncard := by
    simpa only [Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective code hinj
  have himage : partnerVertices X active partner i = partner '' D := by
    ext v
    simp only [partnerVertices, Set.mem_ofPred_eq, Set.mem_image, D]
  rw [himage]
  exact (Set.ncard_image_le).trans hcard
theorem partnerVertices_color_count_le [Finite V] [Fintype J]
    (partner : ActiveRequest active → V) (q : ℕ)
    (hquota : ∀ v, ({e : ActiveRequest active | partner e = v} : Set (ActiveRequest
      active)).ncard ≤ q)
    (v : V) : (∑ i : J, if v ∈ partnerVertices X active partner i then 1 else 0) ≤ q := by
  classical
  let := Fintype.ofFinite V
  have hcount := ncard_eq_sum_indicator
    ({i : J | v ∈ partnerVertices X active partner i} : Set J)
  simp only [Set.mem_ofPred_eq] at hcount
  rw [← hcount]
  have himage : ({i : J | v ∈ partnerVertices X active partner i} : Set J) =
      (fun e : ActiveRequest active ↦ e.1.2) '' {e | partner e = v} := by
    ext i
    simp only [partnerVertices, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨e, he, hp⟩
      exact ⟨e, hp, he⟩
    · rintro ⟨e, hp, he⟩
      exact ⟨e, he, hp⟩
  rw [himage]
  exact (Set.ncard_image_le).trans (hquota v)
theorem crossMatching_avoids (G : _root_.SimpleGraph V) (partner : ActiveRequest active → V)
    (hadj : ∀ e, G.Adj (requestSource X active e) (partner e)) (C : J → Set V)
    (hactive : ∀ u i, i ∈ active u → u.1 ∉ C i)
    (hpartner : ∀ e, partner e ∉ C e.1.2) (i : J) :
    (crossMatching X active G partner hadj i).verts ⊆ (C i)ᶜ := by
  intro v hv
  obtain ⟨e, he, hs | hp⟩ := (crossMatching_verts X active G partner hadj i v).mp hv
  · have hnot : requestSource X active e ∉ C i := by
      rw [← he]
      exact hactive e.1.1 e.1.2 e.2
    exact hs ▸ hnot
  · have hnot : partner e ∉ C i := by rw [← he]; exact hpartner e
    exact hp ▸ hnot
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
lemma exists_matching_few_uncovered {V : Type*} [Finite V]
    (G : SimpleGraph V) (d : ℕ)
    (hnonadj : ∀ v, (G.neighborSet v)ᶜ.ncard ≤ d) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ d := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨M, hM, hmax⟩ := exists_maximum_matching G
  refine ⟨M, hM, ?_⟩
  by_cases hnonempty : M.vertsᶜ.Nonempty
  · obtain ⟨v, hv⟩ := hnonempty
    have hind := maximum_matching_unmatched_pairwise_not_adj M hM hmax
    have hsub : M.vertsᶜ ⊆ (G.neighborSet v)ᶜ := by
      intro w hw
      change ¬G.Adj v w
      by_cases hvw : v = w
      · subst w
        exact fun h ↦ h.ne rfl
      · exact hind hv hw hvw
    exact (Set.ncard_le_ncard hsub).trans (hnonadj v)
  · simp [Set.not_nonempty_iff_eq_empty.mp hnonempty]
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
lemma exists_matching_augment_three {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) {u v a b : V}
    (hu : u ∉ M.verts) (hv : v ∉ M.verts) (huv : u ≠ v)
    (hab : M.Adj a b) (hua : G.Adj u a) (hbv : G.Adj b v) :
    ∃ N : G.Subgraph, N.IsMatching ∧ M.verts ⊂ N.verts := by
  let R := M.deleteVerts {a, b}
  let P := G.subgraphOfAdj hua
  let T := G.subgraphOfAdj hbv
  have hR : R.IsMatching := matching_delete_endpoints M hM hab
  have hP : P.IsMatching := Subgraph.IsMatching.subgraphOfAdj hua
  have hT : T.IsMatching := Subgraph.IsMatching.subgraphOfAdj hbv
  have hPv : P.verts = {u, a} := by simp [P]
  have hTv : T.verts = {b, v} := by simp [T]
  have hRP : Disjoint R.support P.support := by
    rw [hR.support_eq_verts, hP.support_eq_verts, hPv, Set.disjoint_left]
    intro x hx hxP
    change x ∈ M.verts ∧ x ∉ ({a, b} : Set V) at hx
    rcases hxP with (rfl | rfl)
    · exact hu hx.1
    · exact hx.2 (Or.inl rfl)
  have hRPmatch : (R ⊔ P).IsMatching := hR.sup hP hRP
  have hRPT : Disjoint (R ⊔ P).support T.support := by
    rw [hRPmatch.support_eq_verts, hT.support_eq_verts, hTv,
      Subgraph.verts_sup, hPv, Set.disjoint_left]
    intro x hx hxT
    rcases hx with hxR | hxP
    · change x ∈ M.verts ∧ x ∉ ({a, b} : Set V) at hxR
      rcases hxT with (rfl | rfl)
      · exact hxR.2 (Or.inr rfl)
      · exact hv hxR.1
    · rcases hxP with (rfl | rfl) <;> rcases hxT with (h | h)
      · exact hu (h.symm ▸ hab.snd_mem)
      · exact huv h
      · exact hab.ne h
      · exact hv (h ▸ hab.fst_mem)
  let N := (R ⊔ P) ⊔ T
  have hN : N.IsMatching := hRPmatch.sup hT hRPT
  have hkeep : M.verts ⊆ N.verts := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl (Or.inr (hPv.symm ▸ Or.inr hxa))
    · by_cases hxb : x = b
      · exact Or.inr (hTv.symm ▸ Or.inl hxb)
      · exact Or.inl (Or.inl ⟨hx, fun h ↦ h.elim hxa hxb⟩)
  have hnew : u ∈ N.verts := Or.inl (Or.inr (hPv.symm ▸ Or.inl rfl))
  refine ⟨N, hN, Set.ssubset_iff_subset_ne.mpr ⟨hkeep, ?_⟩⟩
  intro heq
  exact hu (heq.symm ▸ hnew)
theorem exists_perfectMatching_of_two_mul_neighbor_ncard_ge
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (heven : Even (Fintype.card V))
    (hdegree : ∀ v, Fintype.card V ≤ 2 * (G.neighborSet v).ncard) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨M, hM, hmax⟩ := exists_maximum_matching G
  have hmaxv (N : G.Subgraph) (hN : N.IsMatching) : N.verts.ncard ≤ M.verts.ncard := by
    rw [matching_verts_ncard_generic N hN, matching_verts_ncard_generic M hM]
    exact Nat.mul_le_mul_left 2 (hmax N hN)
  have hind := maximum_matching_unmatched_pairwise_not_adj M hM hmax
  have hneighbors (x : V) (hx : x ∉ M.verts) : G.neighborSet x ⊆ M.verts := by
    intro y hxy
    by_contra hy
    exact hind hx hy hxy.ne hxy
  refine ⟨M, hM, ?_⟩
  intro u
  by_contra hu
  have htotal : M.verts.ncard + M.vertsᶜ.ncard = Fintype.card V := by
    simpa using Set.ncard_add_ncard_compl M.verts
  have htwo : 1 < M.vertsᶜ.ncard := by
    have hpos : 0 < M.vertsᶜ.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu⟩
    have hMcard := matching_verts_ncard_generic M hM
    obtain ⟨k, hk⟩ := heven
    omega
  obtain ⟨v, hv, hvu⟩ := Set.exists_ne_of_one_lt_ncard htwo u
  have hhas (a : G.neighborSet u) : ∃ b, M.Adj a.1 b :=
    (hM (hneighbors u hu a.2)).exists
  choose mate hmate using hhas
  have hnot (a : G.neighborSet u) : mate a ∉ G.neighborSet v := by
    intro hva
    obtain ⟨N, hN, hstrict⟩ := exists_matching_augment_three M hM hu hv hvu.symm
      (hmate a) a.2 hva.symm
    have hlt := Set.ncard_lt_ncard hstrict
    have hle := hmaxv N hN
    omega
  let f : G.neighborSet u → (M.verts \ G.neighborSet v : Set V) := fun a ↦
    ⟨mate a, (hmate a).snd_mem, hnot a⟩
  have hf : Function.Injective f := by
    intro a b h
    have hsame : mate a = mate b := congrArg Subtype.val h
    have hadj : M.Adj a.1 (mate b) := by
      rw [← hsame]
      exact hmate a
    exact Subtype.ext (hM.eq_of_adj_right hadj (hmate b))
  let _ : Fintype (G.neighborSet u) := Fintype.ofFinite _
  let _ : Fintype (M.verts \ G.neighborSet v : Set V) := Fintype.ofFinite _
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Set.fintypeCard_eq_ncard] at hcard
  rw [Set.ncard_sdiff (hneighbors v hv)] at hcard
  have hsubcard := Set.ncard_le_ncard (hneighbors v hv)
  have hdu := hdegree u
  have hdv := hdegree v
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
lemma exists_missing (G : SimpleGraph V) (D : ℕ)
    (hdegree : ∀ v, G.degree v ≤ D)
    {C : PartialColoring V (Fin (D + 1))} (u : V) :
    ∃ a : Fin (D + 1), Missing G C u a := by
  by_contra h
  simp only [not_exists] at h
  have hpresent : ∀ a : Fin (D + 1),
      ∃ w, G.Adj u w ∧ C s(u, w) = some a := by
    intro a
    exact Classical.not_not.mp ((missing_iff_not_exists G C u a).not.mp (h a))
  choose f hf using hpresent
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    by_contra habval
    have hab' : a ≠ b := by
      intro heq
      exact habval (congrArg Fin.val heq)
    have hsame : C s(u, f a) = some b := by simpa [hab] using (hf b).2
    have habsome : (some a : Option (Fin (D + 1))) = some b :=
      (hf a).2.symm.trans hsame
    exact hab' (Option.some.inj habsome)
  have hcard : D + 1 ≤ G.degree u := by
    let F : Fin (D + 1) → G.neighborFinset u := fun a ↦
      ⟨f a, (G.mem_neighborFinset u (f a)).2 (hf a).1⟩
    have hFinj : Function.Injective F := fun a b heq ↦ by
      apply hfinj
      exact congrArg Subtype.val heq
    have := Fintype.card_le_of_injective F hFinj
    simpa only [Fintype.card_fin, Fintype.card_coe, SimpleGraph.degree] using this
  exact (Nat.not_succ_le_self D) (by
    simpa only [Nat.succ_eq_add_one] using hcard.trans (hdegree u))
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
def kempeSwap {K : Type*} [DecidableEq K] (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph (⊤ : SimpleGraph V) C a b).ConnectedComponent) :
    PartialColoring V K := fun e ↦
  if Touches Q.supp e then swapOption a b (C e) else C e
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
lemma missing_kempeSwapOn_of_mem [Finite V] (G : SimpleGraph V) {K : Type*}
    [DecidableEq K] (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) {v : V}
    (hv : v ∈ Q.supp) (ha : Missing G C v a) :
    Missing G (kempeSwapOn G C a b Q) v b := by
  classical
  let := Fintype.ofFinite V
  intro w hvw
  rw [kempeSwapOn_incident_of_mem G C a b Q hv]
  intro h
  have : swapOption a b (C s(v, w)) = swapOption a b (some a) := by
    simpa using h
  exact ha w hvw (swapOption_injective a b this)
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
theorem exists_improvement_of_uncolored (G : SimpleGraph V) (D : ℕ)
    (hdegree : ∀ v, G.degree v ≤ D) (C : PartialColoring V (Fin (D + 1)))
    (hC : IsProper G C) (x y : V) (hxy : G.Adj x y) (hzero : C s(x, y) = none) :
    ∃ C' : PartialColoring V (Fin (D + 1)), IsProper G C' ∧
      (coloredEdges G C).card < (coloredEdges G C').card :=
  exists_improvement_of_missing_neighbors G C hC x y hxy hzero
    (exists_missing G D hdegree x) (fun v _ ↦ exists_missing G D hdegree v)
theorem exists_complete_proper_coloring (G : SimpleGraph V) (D : ℕ)
    (hdegree : ∀ v, G.degree v ≤ D) :
    ∃ C : PartialColoring V (Fin (D + 1)), IsProper G C ∧
      ∀ x y, G.Adj x y → ∃ a, C s(x, y) = some a := by
  classical
  let good : Finset (PartialColoring V (Fin (D + 1))) := univ.filter (IsProper G)
  have hgood : good.Nonempty := by
    refine ⟨fun _ ↦ none, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro u v w a _ _ h _
    contradiction
  obtain ⟨C, hCgood, hmax⟩ := exists_max_image good (fun C ↦ (coloredEdges G C).card) hgood
  have hC : IsProper G C := (mem_filter.mp hCgood).2
  refine ⟨C, hC, ?_⟩
  intro x y hxy
  cases hc : C s(x, y) with
  | none =>
    obtain ⟨C', hC', hmore⟩ := exists_improvement_of_uncolored G D hdegree C hC x y hxy hc
    exact (Nat.not_lt_of_ge (hmax C' (mem_filter.mpr ⟨mem_univ _, hC'⟩)) hmore).elim
  | some a => exact ⟨a, rfl⟩
end Erdos19.Vizing
end

section
namespace Erdos19.Vizing
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]
theorem exists_proper_edgeLabeling (G : SimpleGraph V) (D : ℕ)
    (hdegree : ∀ v, G.degree v ≤ D) :
    ∃ c : G.EdgeLabeling (Fin (D + 1)),
      ∀ x y z (hxy : G.Adj x y) (hxz : G.Adj x z),
        c.get x y hxy = c.get x z hxz → y = z := by
  obtain ⟨C, hC, hcomplete⟩ := exists_complete_proper_coloring G D hdegree
  let c : G.EdgeLabeling (Fin (D + 1)) := fun e ↦ (C e.val).getD 0
  refine ⟨c, ?_⟩
  intro x y z hxy hxz hsame
  obtain ⟨a, ha⟩ := hcomplete x y hxy
  obtain ⟨b, hb⟩ := hcomplete x z hxz
  have hab : a = b := by simpa only [c, SimpleGraph.EdgeLabeling.get, ha, hb,
    Option.getD_some] using hsame
  exact hC hxy hxz ha (hab ▸ hb)
theorem exists_matching_color_decomposition (G : SimpleGraph V) (D : ℕ)
    (hdegree : ∀ v, G.degree v ≤ D) :
    ∃ M : Fin (D + 1) → SimpleGraph V,
      (∀ a v, (M a).degree v ≤ 1) ∧
      (Pairwise fun a b ↦ Disjoint (M a) (M b)) ∧ (⨆ a, M a) = G := by
  classical
  obtain ⟨c, hc⟩ := exists_proper_edgeLabeling G D hdegree
  refine ⟨c.labelGraph, ?_, c.pairwise_disjoint_labelGraph, c.iSup_labelGraph⟩
  intro a v
  rw [SimpleGraph.degree]
  apply card_le_one.mpr
  intro x hx y hy
  have hxadj : (c.labelGraph a).Adj v x := by
    simpa only [SimpleGraph.mem_neighborFinset] using hx
  have hyadj : (c.labelGraph a).Adj v y := by
    simpa only [SimpleGraph.mem_neighborFinset] using hy
  obtain ⟨hvx, hcx⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj v x).mp hxadj
  obtain ⟨hvy, hcy⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj v y).mp hyadj
  exact hc v x y hvx hvy (hcx.trans hcy.symm)
end Erdos19.Vizing
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
theorem edge_count_le_palette_mul_maximum_matching (G : _root_.SimpleGraph V)
    (M : G.Subgraph)
    (hMmax : ∀ L : G.Subgraph, L.IsMatching → L.edgeSet.ncard ≤ M.edgeSet.ncard)
    (D : ℕ) (hmax : ∀ v, G.degree v ≤ D) :
    G.edgeSet.ncard ≤ (D + 1) * M.edgeSet.ncard := by
  classical
  obtain ⟨c, hc⟩ := Vizing.exists_proper_edgeLabeling G D hmax
  let L (a : Fin (D + 1)) : G.Subgraph :=
    { verts := (c.labelGraph a).support
      Adj := (c.labelGraph a).Adj
      adj_sub := fun h ↦ c.labelGraph_le h
      edge_vert := fun h ↦ ⟨_, h⟩
      symm := (c.labelGraph a).symm }
  have hL : ∀ a, (L a).IsMatching := by
    intro a v hv
    obtain ⟨w, hvw⟩ := hv
    refine ⟨w, hvw, ?_⟩
    intro z hvz
    obtain ⟨hvwG, hvwc⟩ := (EdgeLabeling.labelGraph_adj v w).mp hvw
    obtain ⟨hvzG, hvzc⟩ := (EdgeLabeling.labelGraph_adj v z).mp hvz
    exact hc v z w hvzG hvwG (hvzc.trans hvwc.symm)
  have hunion : (⋃ a : Fin (D + 1), (L a).edgeSet) = G.edgeSet := by
    ext e
    induction e using Sym2.inductionOn with
    | hf x y =>
      simp only [Set.mem_iUnion, Subgraph.mem_edgeSet, mem_edgeSet]
      change (∃ a, (c.labelGraph a).Adj x y) ↔ G.Adj x y
      constructor
      · rintro ⟨a, ha⟩
        exact c.labelGraph_le ha
      · intro hxy
        exact ⟨c.get x y hxy, (EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩⟩
  have hedge : G.edgeSet.ncard ≤ (D + 1) * M.edgeSet.ncard := by
    calc
      G.edgeSet.ncard = (⋃ a : Fin (D + 1), (L a).edgeSet).ncard := by rw [hunion]
      _ ≤ ∑ a : Fin (D + 1), (L a).edgeSet.ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _a : Fin (D + 1), M.edgeSet.ncard :=
        sum_le_sum (fun a _ ↦ hMmax (L a) (hL a))
      _ = (D + 1) * M.edgeSet.ncard := by simp
  exact hedge
theorem exists_maximum_matching_with_degree_bound (G : _root_.SimpleGraph V)
    (d D : ℕ) (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ D) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ L : G.Subgraph, L.IsMatching → L.edgeSet.ncard ≤ M.edgeSet.ncard) ∧
      Fintype.card V * d ≤ (D + 1) * M.verts.ncard := by
  classical
  obtain ⟨M, hM, hMmax⟩ := exists_maximum_matching G
  have hedge := edge_count_le_palette_mul_maximum_matching G M hMmax D hmax
  have hdegree : Fintype.card V * d ≤ 2 * G.edgeSet.ncard := by
    calc
      Fintype.card V * d = ∑ _v : V, d := by simp
      _ ≤ ∑ v : V, G.degree v := sum_le_sum (fun v _ ↦ hmin v)
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
      _ = 2 * G.edgeSet.ncard := by
        rw [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard]
  have hverts := matching_verts_ncard_generic M hM
  refine ⟨M, hM, hMmax, ?_⟩
  rw [hverts]
  nlinarith only [hdegree, Nat.mul_le_mul_left 2 hedge]
theorem exists_maximum_matching_few_uncovered_of_degrees (G : _root_.SimpleGraph V)
    (d D : ℕ) (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ D) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ L : G.Subgraph, L.IsMatching → L.edgeSet.ncard ≤ M.edgeSet.ncard) ∧
      M.vertsᶜ.ncard * (D + 1) ≤ Fintype.card V * (D + 1 - d) := by
  classical
  obtain ⟨M, hM, hMmax, hbound⟩ := exists_maximum_matching_with_degree_bound G d D hmin hmax
  refine ⟨M, hM, hMmax, ?_⟩
  have hsplit : M.vertsᶜ.ncard + M.verts.ncard = Fintype.card V := by
    rw [Set.ncard_compl, Nat.card_eq_fintype_card]
    apply Nat.sub_add_cancel
    have hs := Set.ncard_le_ncard (Set.subset_univ M.verts)
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using hs
  by_cases hdD : d ≤ D + 1
  · have hp := congrArg (fun t ↦ t * (D + 1)) hsplit
    have hq := congrArg (fun t ↦ Fintype.card V * t) (Nat.sub_add_cancel hdD)
    nlinarith only [hbound, hp, hq]
  · have hV : IsEmpty V := ⟨fun v ↦ by have := (hmin v).trans (hmax v); omega⟩
    have hn : Fintype.card V = 0 := Fintype.card_eq_zero
    have hzero : M.vertsᶜ.ncard = 0 := by omega
    simp only [hzero, hn, zero_mul, le_refl]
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
theorem exists_matching_covering_with_degree_bound {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (U : Set V)
    (hU : ∀ u ∈ U, U.ncard ≤ (G.neighborSet u).ncard)
    (d D : ℕ) (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ D) :
    ∃ M : G.Subgraph, M.IsMatching ∧ U ⊆ M.verts ∧
      M.vertsᶜ.ncard * (D + 1) ≤ Fintype.card V * (D + 1 - d) := by
  classical
  obtain ⟨M, hM, hMU, hMmax⟩ := exists_maximum_matching_covering G U hU
  obtain ⟨N, hN, _, hNbound⟩ := exists_maximum_matching_few_uncovered_of_degrees G d D hmin hmax
  have hMcard := hMmax N hN
  have hverts : N.verts.ncard ≤ M.verts.ncard := by
    rw [matching_verts_ncard_generic N hN, matching_verts_ncard_generic M hM]
    exact Nat.mul_le_mul_left 2 hMcard
  have hcompl : M.vertsᶜ.ncard ≤ N.vertsᶜ.ncard := by
    rw [Set.ncard_compl, Set.ncard_compl]
    exact Nat.sub_le_sub_left hverts _
  exact ⟨M, hM, hMU, (Nat.mul_le_mul_right _ hcompl).trans hNbound⟩
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
theorem maximum_matching_degree_bound_on (G : _root_.SimpleGraph V)
    (M : G.Subgraph) (hM : M.IsMatching)
    (hMmax : ∀ L : G.Subgraph, L.IsMatching → L.edgeSet.ncard ≤ M.edgeSet.ncard)
    (A : Set V) (d D : ℕ) (hmin : ∀ v ∈ A, d ≤ G.degree v)
    (hmax : ∀ v, G.degree v ≤ D) :
    A.ncard * d ≤ (D + 1) * M.verts.ncard := by
  classical
  have hedge := edge_count_le_palette_mul_maximum_matching G M hMmax D hmax
  have hdegree : A.ncard * d ≤ 2 * G.edgeSet.ncard := by
    calc
      A.ncard * d = ∑ _v ∈ A.toFinset, d := by rw [Set.ncard_eq_toFinset_card']; simp
      _ ≤ ∑ v ∈ A.toFinset, G.degree v :=
        sum_le_sum (fun v hv ↦ hmin v (Set.mem_toFinset.mp hv))
      _ ≤ ∑ v : V, G.degree v := sum_le_sum_of_subset (subset_univ _)
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
      _ = 2 * G.edgeSet.ncard := by
        rw [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard]
  rw [matching_verts_ncard_generic M hM]
  nlinarith only [hdegree, Nat.mul_le_mul_left 2 hedge]
theorem maximum_matching_uncovered_bound_on (G : _root_.SimpleGraph V)
    (M : G.Subgraph) (hM : M.IsMatching)
    (hMmax : ∀ L : G.Subgraph, L.IsMatching → L.edgeSet.ncard ≤ M.edgeSet.ncard)
    (A : Set V) (hMA : M.verts ⊆ A) (d D : ℕ)
    (hmin : ∀ v ∈ A, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ D) :
    (A \ M.verts).ncard * (D + 1) ≤ A.ncard * (D + 1 - d) := by
  have hbound := maximum_matching_degree_bound_on G M hM hMmax A d D hmin hmax
  have hsplit : (A \ M.verts).ncard + M.verts.ncard = A.ncard := by
    rw [Set.ncard_sdiff hMA]
    exact Nat.sub_add_cancel (Set.ncard_le_ncard hMA)
  by_cases hdD : d ≤ D + 1
  · have hp := congrArg (fun t ↦ t * (D + 1)) hsplit
    have hq := congrArg (fun t ↦ A.ncard * t) (Nat.sub_add_cancel hdD)
    nlinarith only [hbound, hp, hq]
  · have hA : A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h := (hmin v hv).trans (hmax v)
      omega
    simp only [hA, Set.empty_sdiff, Set.ncard_empty, zero_mul, le_refl]
theorem exists_near_perfect_matching_on_set_covering (G : _root_.SimpleGraph V)
    (A Z : Set V) (hsupport : G.support ⊆ A)
    (hZ : ∀ z ∈ Z, Z.ncard ≤ (G.neighborSet z).ncard)
    (d D : ℕ) (hmin : ∀ v ∈ A, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ D) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts ⊆ A ∧ Z ⊆ M.verts ∧
      (A \ M.verts).ncard * (D + 1) ≤ A.ncard * (D + 1 - d) := by
  obtain ⟨M, hM, hMZ, hMmax⟩ := exists_maximum_matching_covering G Z hZ
  have hMA : M.verts ⊆ A := by
    intro v hv
    obtain ⟨w, hw, _⟩ := hM hv
    exact hsupport ⟨w, hw.adj_sub⟩
  exact ⟨M, hM, hMA, hMZ, maximum_matching_uncovered_bound_on G M hM hMmax A hMA d D hmin hmax⟩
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
theorem matchingPartner_not_mem_of_not_mem_image (M : G.Subgraph) (hM : M.IsMatching)
    (Z : Set V) {x : V} (hx : x ∉ matchingPartner M hM '' Z) :
    matchingPartner M hM x ∉ Z := by
  intro h
  exact hx ⟨matchingPartner M hM x, h, matchingPartner_apply_apply M hM x⟩
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem exists_matching_partner_neighbor_set {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (R : _root_.SimpleGraph V) (u : V) (Z : Finset V) :
    ∃ X : Finset V,
      R.degree u ≤ X.card + 2 * Z.card + M.vertsᶜ.ncard ∧
      ∀ x ∈ X, M.Adj x (matchingPartner M hM x) ∧
        R.Adj u (matchingPartner M hM x) ∧ x ∉ Z ∧ matchingPartner M hM x ∉ Z := by
  classical
  let p := matchingPartner M hM
  let D := (Z ∪ Z.image p) ∪ M.vertsᶜ.toFinset
  let A := R.neighborFinset u \ D
  let X := A.image p
  have hD : D.card ≤ 2 * Z.card + M.vertsᶜ.ncard := by
    have h₁ := card_union_le (Z ∪ Z.image p) M.vertsᶜ.toFinset
    have h₂ := card_union_le Z (Z.image p)
    have h₃ : (Z.image p).card ≤ Z.card := card_image_le
    have h₄ : M.vertsᶜ.toFinset.card = M.vertsᶜ.ncard :=
      (Set.ncard_eq_toFinset_card' _).symm
    dsimp only [D]
    omega
  have hXcard : X.card = A.card := card_image_of_injective _ p.injective
  have hA : R.degree u ≤ A.card + D.card := by
    have h := card_le_card_sdiff_add_card (s := R.neighborFinset u) (t := D)
    simpa only [card_neighborFinset_eq_degree] using h
  refine ⟨X, by omega, ?_⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨haR, haD⟩ := mem_sdiff.mp ha
  have haZ : a ∉ Z := fun h ↦ haD (mem_union_left _ (mem_union_left _ h))
  have haimage : a ∉ Z.image p := fun h ↦ haD (mem_union_left _ (mem_union_right _ h))
  have haM : a ∈ M.verts := by
    by_contra haM
    exact haD (mem_union_right _ (Set.mem_toFinset.mpr haM))
  have hpaM : p a ∈ M.verts := (matchingPartner_mem_iff M hM a).mpr haM
  have hppa : p (p a) = a := matchingPartner_apply_apply M hM a
  have hpaZ : p a ∉ Z := by
    intro h
    exact haimage (mem_image.mpr ⟨p a, h, hppa⟩)
  refine ⟨matchingPartner_adj M hM hpaM, ?_, hpaZ, ?_⟩
  · change R.Adj u (p (p a))
    rw [hppa]
    simpa only [mem_neighborFinset] using haR
  · change p (p a) ∉ Z
    simpa only [hppa] using haZ
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
theorem exists_matching_augment_five {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (v : Fin 6 → V) (hinj : Function.Injective v)
    (h0 : v 0 ∉ M.verts) (h5 : v 5 ∉ M.verts)
    (h12 : M.Adj (v 1) (v 2)) (h34 : M.Adj (v 3) (v 4))
    (h01 : G.Adj (v 0) (v 1)) (h23 : G.Adj (v 2) (v 3)) (h45 : G.Adj (v 4) (v 5)) :
    ∃ N : G.Subgraph, N.IsMatching ∧
      N.verts = insert (v 0) (insert (v 5) M.verts) ∧
      N.edgeSet.ncard = M.edgeSet.ncard + 1 ∧
      N.edgeSet ⊆ M.edgeSet ∪ {s(v 0, v 1), s(v 2, v 3), s(v 4, v 5)} := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨M₁, hM₁, hM₁v, _, hM₁e, hM₁keep⟩ :=
    exists_matching_rotation_with_edge_control M hM h0 h12 h01
  have h34' : M₁.Adj (v 3) (v 4) := hM₁keep _ _ h34
    (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide))
  have h2 : v 2 ∉ M₁.verts := by
    rw [hM₁v]
    rintro (heq | hmem)
    · exact hinj.ne (by decide : (2 : Fin 6) ≠ 0) heq
    · exact hmem.2 rfl
  have h5' : v 5 ∉ M₁.verts := by
    rw [hM₁v]
    rintro (heq | hmem)
    · exact hinj.ne (by decide : (5 : Fin 6) ≠ 0) heq
    · exact h5 hmem.1
  obtain ⟨M₂, hM₂, hM₂v, _, hM₂e, _⟩ :=
    exists_matching_rotation_with_edge_control M₁ hM₁ h2 h34' h23
  have h4 : v 4 ∉ M₂.verts := by
    rw [hM₂v]
    rintro (heq | hmem)
    · exact hinj.ne (by decide : (4 : Fin 6) ≠ 2) heq
    · exact hmem.2 rfl
  have h5'' : v 5 ∉ M₂.verts := by
    rw [hM₂v]
    rintro (heq | hmem)
    · exact hinj.ne (by decide : (5 : Fin 6) ≠ 2) heq
    · exact h5' hmem.1
  let P := G.subgraphOfAdj h45
  have hP : P.IsMatching := Subgraph.IsMatching.subgraphOfAdj h45
  have hPv : P.verts = {v 4, v 5} := by simp [P]
  have hdis : Disjoint M₂.support P.support := by
    rw [hM₂.support_eq_verts, hP.support_eq_verts, hPv, Set.disjoint_left]
    intro x hx hxp
    rcases hxp with rfl | rfl
    · exact h4 hx
    · exact h5'' hx
  let N := M₂ ⊔ P
  have hN : N.IsMatching := hM₂.sup hP hdis
  have hNv : N.verts = insert (v 0) (insert (v 5) M.verts) := by
    calc
      N.verts = insert (v 5) (insert (v 4) M₂.verts) := by
        ext x
        simp only [N, Subgraph.verts_sup, hPv, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        tauto
      _ = insert (v 5) (insert (v 4) (insert (v 2) (M₁.verts \ {v 4}))) := by rw [hM₂v]
      _ = insert (v 5) (insert (v 2) (insert (v 4) (M₁.verts \ {v 4}))) := by
        rw [Set.insert_comm (v 4) (v 2)]
      _ = insert (v 5) (insert (v 2) M₁.verts) := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h34'.snd_mem]
      _ = insert (v 5) (insert (v 2) (insert (v 0) (M.verts \ {v 2}))) := by rw [hM₁v]
      _ = insert (v 5) (insert (v 0) (insert (v 2) (M.verts \ {v 2}))) := by
        rw [Set.insert_comm (v 2) (v 0)]
      _ = insert (v 5) (insert (v 0) M.verts) := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h12.snd_mem]
      _ = insert (v 0) (insert (v 5) M.verts) := Set.insert_comm _ _ _
  have hNcard : N.edgeSet.ncard = M.edgeSet.ncard + 1 := by
    have hvcard : N.verts.ncard = M.verts.ncard + 2 := by
      rw [hNv, Set.ncard_insert_of_notMem (by
        rintro (heq | hmem)
        · exact hinj.ne (by decide : (0 : Fin 6) ≠ 5) heq
        · exact h0 hmem), Set.ncard_insert_of_notMem h5]
    rw [matching_verts_ncard_generic N hN, matching_verts_ncard_generic M hM] at hvcard
    omega
  refine ⟨N, hN, hNv, hNcard, ?_⟩
  have hPe : P.edgeSet = {s(v 4, v 5)} := by simp [P]
  intro e he
  change e ∈ (M₂ ⊔ P).edgeSet at he
  rw [Subgraph.edgeSet_sup, hPe] at he
  rcases he with he | he
  · rcases hM₂e he with he | he
    · rcases hM₁e he with he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr he))
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem exists_reservoir_augmentation {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (R : _root_.SimpleGraph V) (hRG : R ≤ G) (hdis : Disjoint M.edgeSet R.edgeSet)
    (Z : Finset V) (u v : V) (hu : u ∉ M.verts) (hv : v ∉ M.verts)
    (huv : u ≠ v) (huZ : u ∉ Z) (hvZ : v ∉ Z) (q : ℕ)
    (hdu : 2 * q + 2 * Z.card + M.vertsᶜ.ncard ≤ R.degree u)
    (hdv : 2 * q + 2 * Z.card + M.vertsᶜ.ncard ≤ R.degree v)
    (hcut : ∀ A B : Finset V, Disjoint A B → A.card = q → B.card = q →
      ∃ x ∈ A, ∃ y ∈ B, R.Adj x y) :
    ∃ N : G.Subgraph, ∃ T : Finset V, N.IsMatching ∧
      N.verts = insert u (insert v M.verts) ∧ N.edgeSet.ncard = M.edgeSet.ncard + 1 ∧
      (T : Set V) ⊆ N.verts ∧ T.card = 6 ∧ Disjoint T Z ∧
      ∀ e ∈ N.edgeSet \ M.edgeSet, e ∈ R.edgeSet ∧ ∀ x ∈ e, x ∈ T := by
  classical
  obtain ⟨X, hXcard, hX⟩ := exists_matching_partner_neighbor_set M hM R u Z
  obtain ⟨Y, hYcard, hY⟩ := exists_matching_partner_neighbor_set M hM R v Z
  have hXlarge : 2 * q ≤ X.card := by omega
  have hYlarge : 2 * q ≤ Y.card := by omega
  obtain ⟨A, hAX, hAcard⟩ := exists_subset_card_eq (show q ≤ X.card by omega)
  have hYdiff : q ≤ (Y \ A).card := by
    have h := card_le_card_sdiff_add_card (s := Y) (t := A)
    omega
  obtain ⟨B, hBY, hBcard⟩ := exists_subset_card_eq hYdiff
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact (mem_sdiff.mp (hBY hxB)).2 hxA
  obtain ⟨x, hxA, y, hyB, hxyR⟩ := hcut A B hAB hAcard hBcard
  obtain ⟨hxp, hux, hxZ, hpxZ⟩ := hX x (hAX hxA)
  obtain ⟨hyp, hvy, hyZ, hpyZ⟩ := hY y (mem_sdiff.mp (hBY hyB)).1
  let p := matchingPartner M hM
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hAB hxA (h ▸ hyB)
  have hnot : ¬M.Adj x y := by
    intro h
    exact Set.disjoint_left.mp hdis (Subgraph.mem_edgeSet.mpr h)
      (by simpa only [mem_edgeSet] using hxyR)
  have hpxx : p x ≠ x := hxp.ne.symm
  have hpyy : p y ≠ y := hyp.ne.symm
  have hpxpy : p x ≠ p y := p.injective.ne hxy
  have hpxy : p x ≠ y := fun h ↦ hnot (h ▸ hxp)
  have hxpy : x ≠ p y := by
    intro h
    apply hnot
    rw [h]
    exact hyp.symm
  have huxne : u ≠ x := fun h ↦ hu (h.symm ▸ hxp.fst_mem)
  have huypne : u ≠ p y := fun h ↦ hu (h.symm ▸ hyp.snd_mem)
  have huyne : u ≠ y := fun h ↦ hu (h.symm ▸ hyp.fst_mem)
  have hupne : u ≠ p x := fun h ↦ hu (h.symm ▸ hxp.snd_mem)
  have hvxne : v ≠ x := fun h ↦ hv (h.symm ▸ hxp.fst_mem)
  have hvypne : v ≠ p y := fun h ↦ hv (h.symm ▸ hyp.snd_mem)
  have hvyne : v ≠ y := fun h ↦ hv (h.symm ▸ hyp.fst_mem)
  have hvpne : v ≠ p x := fun h ↦ hv (h.symm ▸ hxp.snd_mem)
  let path : Fin 6 → V := ![u, p x, x, y, p y, v]
  have hpath : Function.Injective path := by
    have hlist : ([u, p x, x, y, p y, v] : List V).Nodup := by
      simp [hupne, huxne, huyne, huypne, huv, hpxx, hpxy, hpxpy,
        hvpne.symm, hxy, hxpy, hvxne.symm, hpyy.symm, hvyne.symm, hvypne.symm]
    have heq : path = ([u, p x, x, y, p y, v] : List V).get := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact hlist.injective_get
  obtain ⟨N, hN, hNv, hNc, hNe⟩ := exists_matching_augment_five M hM path hpath
    hu hv hxp.symm hyp (hRG hux) (hRG hxyR) (hRG hvy.symm)
  let T := univ.image path
  have hTcard : T.card = 6 := by
    rw [card_image_of_injective _ hpath]
    simp
  have hTdis : Disjoint T Z := by
    apply Finset.disjoint_left.mpr
    intro z hz hzZ
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    fin_cases i <;> simp only [path, ] at hzZ
    · exact huZ hzZ
    · exact hpxZ hzZ
    · exact hxZ hzZ
    · exact hyZ hzZ
    · exact hpyZ hzZ
    · exact hvZ hzZ
  have hTN : (T : Set V) ⊆ N.verts := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    rw [hNv]
    change path i ∈ insert u (insert v M.verts)
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hxp.snd_mem)
    · exact Or.inr (Or.inr hxp.fst_mem)
    · exact Or.inr (Or.inr hyp.fst_mem)
    · exact Or.inr (Or.inr hyp.snd_mem)
    · exact Or.inr (Or.inl rfl)
  refine ⟨N, T, hN, hNv, hNc, hTN, hTcard, hTdis, ?_⟩
  intro e he
  have heNew := (hNe he.1).resolve_left he.2
  have hpair : ∀ i j : Fin 6, R.Adj (path i) (path j) →
      s(path i, path j) ∈ R.edgeSet ∧ ∀ z ∈ s(path i, path j), z ∈ T := by
    intro i j hij
    refine ⟨by simpa only [mem_edgeSet] using hij, ?_⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
  rcases heNew with rfl | rfl | rfl
  · exact hpair 0 1 hux
  · exact hpair 2 3 hxyR
  · exact hpair 4 5 hvy.symm
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
omit [DecidableEq V] in
theorem matching_spanning_degree_le_one (M : G.Subgraph) (hM : M.IsMatching) (v : V) :
    M.spanningCoe.degree v ≤ 1 := by
  classical
  rw [_root_.SimpleGraph.degree]
  apply card_le_one.mpr
  intro x hx y hy
  exact hM.eq_of_adj_left
    (by simpa only [mem_neighborFinset, Subgraph.spanningCoe_adj] using hx)
    (by simpa only [mem_neighborFinset, Subgraph.spanningCoe_adj] using hy)
theorem matching_cut_card_le (M : G.Subgraph) (hM : M.IsMatching)
    (A B : Finset V) (hAB : Disjoint A B) :
    (M.spanningCoe.between (A : Set V) (B : Set V)).edgeFinset.card ≤ A.card := by
  classical
  let C := M.spanningCoe.between (A : Set V) (B : Set V)
  have hC : C.IsBipartiteWith (A : Set V) (B : Set V) :=
    M.spanningCoe.between_isBipartiteWith (Finset.disjoint_coe.mpr hAB)
  calc
    C.edgeFinset.card = ∑ v ∈ A, C.degree v :=
      (C.isBipartiteWith_sum_degrees_eq_card_edges hC).symm
    _ ≤ ∑ _v ∈ A, 1 := by
      apply sum_le_sum
      intro v _
      exact (C.degree_le_of_le between_le).trans (matching_spanning_degree_le_one M hM v)
    _ = A.card := by simp
theorem degree_le_delete_matching_add_one (R : _root_.SimpleGraph V)
    (M : G.Subgraph) (hM : M.IsMatching) (v : V) :
    R.degree v ≤ (R.deleteEdges M.edgeSet).degree v + 1 := by
  classical
  let Q := R.deleteEdges M.edgeSet
  have hsub : R.neighborFinset v ⊆ Q.neighborFinset v ∪ M.spanningCoe.neighborFinset v := by
    intro w hw
    have hr : R.Adj v w := by simpa only [mem_neighborFinset] using hw
    by_cases hm : M.Adj v w
    · apply mem_union_right
      simpa only [mem_neighborFinset, Subgraph.spanningCoe_adj] using hm
    · apply mem_union_left
      have hq : Q.Adj v w := deleteEdges_adj.mpr ⟨hr, fun h ↦ hm (Subgraph.mem_edgeSet.mp h)⟩
      simpa only [mem_neighborFinset] using hq
  have hb : R.degree v ≤ Q.degree v + M.spanningCoe.degree v := by
    have h := (card_le_card hsub).trans (card_union_le _ _)
    simpa only [card_neighborFinset_eq_degree] using h
  exact hb.trans (Nat.add_le_add_left (matching_spanning_degree_le_one M hM v) _)
theorem delete_matching_has_cross_edge (R : _root_.SimpleGraph V)
    (M : G.Subgraph) (hM : M.IsMatching) (A B : Finset V) (hAB : Disjoint A B)
    (hcut : A.card < (R.between (A : Set V) (B : Set V)).edgeFinset.card) :
    ∃ x ∈ A, ∃ y ∈ B, (R.deleteEdges M.edgeSet).Adj x y := by
  classical
  by_contra hnone
  push Not at hnone
  have hle : R.between (A : Set V) (B : Set V) ≤
      M.spanningCoe.between (A : Set V) (B : Set V) := by
    intro x y hxy
    refine ⟨?_, hxy.2⟩
    by_contra hnot
    have hq : (R.deleteEdges M.edgeSet).Adj x y :=
      deleteEdges_adj.mpr ⟨hxy.1, fun h ↦ hnot (Subgraph.mem_edgeSet.mp h)⟩
    rcases hxy.2 with h | h
    · exact hnone x h.1 y h.2 hq
    · exact hnone y h.2 x h.1 hq.symm
  have hcard := card_le_card (edgeFinset_mono hle)
  have hsmall := matching_cut_card_le M hM A B hAB
  omega
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem exists_perfect_matching_using_reservoir {V : Type*} [Fintype V] [DecidableEq V]
    (G R : _root_.SimpleGraph V) (hRG : R ≤ G) (heven : Even (Fintype.card V)) (q : ℕ)
    (hcut : ∀ A B : Finset V, Disjoint A B → A.card = q → B.card = q →
      q < (R.between (A : Set V) (B : Set V)).edgeFinset.card)
    (M : G.Subgraph) (hM : M.IsMatching) (Z : Finset V) (hZM : (Z : Set V) ⊆ M.verts)
    (hdegree : ∀ v, 2 * q + 2 * Z.card + 7 * M.vertsᶜ.ncard + 1 ≤ R.degree v) :
    ∃ N : G.Subgraph, ∃ T : Finset V, N.IsPerfectMatching ∧
      T.card ≤ 3 * M.vertsᶜ.ncard ∧ Disjoint T Z ∧
      ∀ e ∈ N.edgeSet \ M.edgeSet, e ∈ R.edgeSet ∧ ∀ x ∈ e, x ∈ T := by
  classical
  have aux : ∀ m : ℕ, ∀ M : G.Subgraph, M.IsMatching → M.vertsᶜ.ncard = m →
      ∀ Z : Finset V, (Z : Set V) ⊆ M.verts →
      (∀ v, 2 * q + 2 * Z.card + 7 * m + 1 ≤ R.degree v) →
      ∃ N : G.Subgraph, ∃ T : Finset V, N.IsPerfectMatching ∧
        T.card ≤ 3 * m ∧ Disjoint T Z ∧
        ∀ e ∈ N.edgeSet \ M.edgeSet, e ∈ R.edgeSet ∧ ∀ x ∈ e, x ∈ T := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro M hM hm Z hZM hd
      by_cases hm0 : m = 0
      · have hperfect : M.IsPerfectMatching := by
          refine ⟨hM, ?_⟩
          intro v
          by_contra hv
          have hpos := (Set.ncard_pos (Set.toFinite M.vertsᶜ)).mpr ⟨v, hv⟩
          omega
        refine ⟨M, ∅, hperfect, by simp, by simp, ?_⟩
        intro e he
        exact (he.2 he.1).elim
      have htotal : M.verts.ncard + m = Fintype.card V := by
        simpa only [hm, Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl M.verts
      have hm2 : 2 ≤ m := by
        obtain ⟨a, ha⟩ := heven
        have hverts := matching_verts_ncard_generic M hM
        omega
      obtain ⟨u, hu⟩ :=
        (Set.ncard_pos (Set.toFinite M.vertsᶜ)).mp (show 0 < M.vertsᶜ.ncard by omega)
      obtain ⟨v, hv, hvu⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < M.vertsᶜ.ncard by omega) u
      let Q := R.deleteEdges M.edgeSet
      let : DecidableRel Q.Adj := fun x y ↦ Classical.propDecidable (Q.Adj x y)
      have hQG : Q ≤ G := (R.deleteEdges_le M.edgeSet).trans hRG
      have hdis : Disjoint M.edgeSet Q.edgeSet := by
        rw [edgeSet_deleteEdges]
        exact Set.disjoint_sdiff_right
      have hdu : 2 * q + 2 * Z.card + M.vertsᶜ.ncard ≤ Q.degree u := by
        have h : R.degree u ≤ Q.degree u + 1 := by
          simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
            degree_le_delete_matching_add_one R M hM u
        have h' := hd u
        omega
      have hdv : 2 * q + 2 * Z.card + M.vertsᶜ.ncard ≤ Q.degree v := by
        have h : R.degree v ≤ Q.degree v + 1 := by
          simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
            degree_le_delete_matching_add_one R M hM v
        have h' := hd v
        omega
      have hQcut : ∀ A B : Finset V, Disjoint A B → A.card = q → B.card = q →
          ∃ x ∈ A, ∃ y ∈ B, Q.Adj x y := by
        intro A B hAB hA hB
        apply delete_matching_has_cross_edge R M hM A B hAB
        rw [hA]
        exact hcut A B hAB hA hB
      obtain ⟨M₁, T₁, hM₁, hM₁v, _, hT₁M, hT₁card, hT₁Z, hnew₁⟩ :=
        exists_reservoir_augmentation M hM Q hQG hdis Z u v hu hv hvu.symm
          (fun hz ↦ hu (hZM hz)) (fun hz ↦ hv (hZM hz)) q hdu hdv hQcut
      have hM₁card : M₁.verts.ncard = M.verts.ncard + 2 := by
        rw [hM₁v, Set.ncard_insert_of_notMem (by
          rintro (heq | hmem)
          · exact hvu heq.symm
          · exact hu hmem), Set.ncard_insert_of_notMem hv]
      have hremaining : M₁.vertsᶜ.ncard + 2 = m := by
        have ht := Set.ncard_add_ncard_compl M₁.verts
        rw [Nat.card_eq_fintype_card] at ht
        omega
      have hless : M₁.vertsᶜ.ncard < m := by omega
      let Z₁ := Z ∪ T₁
      have hZ₁M : (Z₁ : Set V) ⊆ M₁.verts := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · rw [hM₁v]
          exact Or.inr (Or.inr (hZM hx))
        · exact hT₁M hx
      have hZ₁card : Z₁.card ≤ Z.card + 6 := by
        simpa only [hT₁card] using card_union_le Z T₁
      have hd₁ : ∀ v, 2 * q + 2 * Z₁.card + 7 * M₁.vertsᶜ.ncard + 1 ≤ R.degree v := by
        intro w
        have hw := hd w
        omega
      obtain ⟨N, T₂, hN, hT₂card, hT₂Z, hnew₂⟩ :=
        ih M₁.vertsᶜ.ncard hless M₁ hM₁ rfl Z₁ hZ₁M hd₁
      refine ⟨N, T₁ ∪ T₂, hN, ?_, ?_, ?_⟩
      · have hcard := card_union_le T₁ T₂
        omega
      · apply Finset.disjoint_left.mpr
        intro x hx hxZ
        rcases mem_union.mp hx with hx | hx
        · exact Finset.disjoint_left.mp hT₁Z hx hxZ
        · exact Finset.disjoint_left.mp hT₂Z hx (mem_union_left _ hxZ)
      · intro e he
        by_cases heM₁ : e ∈ M₁.edgeSet
        · obtain ⟨heQ, hsupport⟩ := hnew₁ e ⟨heM₁, he.2⟩
          have heR : e ∈ R.edgeSet := (by
            rw [edgeSet_deleteEdges] at heQ
            exact heQ.1)
          exact ⟨heR, fun x hx ↦ mem_union_left _ (hsupport x hx)⟩
        · obtain ⟨heR, hsupport⟩ := hnew₂ e ⟨he.1, heM₁⟩
          exact ⟨heR, fun x hx ↦ mem_union_right _ (hsupport x hx)⟩
  exact aux _ M hM rfl Z hZM hdegree
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem exists_matching_on_set_using_reservoir {V : Type*} [Fintype V] [DecidableEq V]
    (G R : _root_.SimpleGraph V) (hRG : R ≤ G) (A : Set V) (heven : Even A.ncard) (q : ℕ)
    (hcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q < (R.between (X : Set V) (Y : Set V)).edgeFinset.card)
    (M : G.Subgraph) (hM : M.IsMatching) (hMA : M.verts ⊆ A)
    (Z : Finset V) (hZM : (Z : Set V) ⊆ M.verts)
    (hdegree : ∀ v ∈ A,
      2 * q + 2 * Z.card + 7 * (A \ M.verts).ncard + Aᶜ.ncard + 1 ≤ R.degree v) :
    ∃ N : G.Subgraph, ∃ T : Finset V, N.IsMatching ∧ N.verts = A ∧
      T.card ≤ 3 * (A \ M.verts).ncard ∧ Disjoint T Z ∧
      ∀ e ∈ N.edgeSet \ M.edgeSet, e ∈ R.edgeSet ∧ ∀ x ∈ e, x ∈ T := by
  classical
  have aux : ∀ m : ℕ, ∀ M : G.Subgraph, M.IsMatching → M.verts ⊆ A →
      (A \ M.verts).ncard = m → ∀ Z : Finset V, (Z : Set V) ⊆ M.verts →
      (∀ v ∈ A, 2 * q + 2 * Z.card + 7 * m + Aᶜ.ncard + 1 ≤ R.degree v) →
      ∃ N : G.Subgraph, ∃ T : Finset V, N.IsMatching ∧ N.verts = A ∧
        T.card ≤ 3 * m ∧ Disjoint T Z ∧
        ∀ e ∈ N.edgeSet \ M.edgeSet, e ∈ R.edgeSet ∧ ∀ x ∈ e, x ∈ T := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro M hM hMA hm Z hZM hd
      by_cases hm0 : m = 0
      · have hverts : M.verts = A := by
          apply Set.Subset.antisymm hMA
          intro v hv
          by_contra hvM
          have hpos := (Set.ncard_pos (Set.toFinite (A \ M.verts))).mpr ⟨v, hv, hvM⟩
          omega
        refine ⟨M, ∅, hM, hverts, by simp, by simp, ?_⟩
        intro e he
        exact (he.2 he.1).elim
      have htotal : M.verts.ncard + m = A.ncard := by
        rw [← hm, Set.ncard_sdiff hMA]
        have hle := Set.ncard_le_ncard hMA
        omega
      have hcompl : M.vertsᶜ.ncard = m + Aᶜ.ncard := by
        have h₁ := Set.ncard_add_ncard_compl M.verts
        have h₂ := Set.ncard_add_ncard_compl A
        omega
      have hm2 : 2 ≤ m := by
        obtain ⟨a, ha⟩ := heven
        have hverts := matching_verts_ncard_generic M hM
        omega
      obtain ⟨u, huA, hu⟩ := (Set.ncard_pos (Set.toFinite (A \ M.verts))).mp
        (show 0 < (A \ M.verts).ncard by omega)
      obtain ⟨v, hvAv, hvu⟩ := Set.exists_ne_of_one_lt_ncard
        (show 1 < (A \ M.verts).ncard by omega) u
      have hvA := hvAv.1
      have hv := hvAv.2
      let Q := R.deleteEdges M.edgeSet
      let : DecidableRel Q.Adj := fun x y ↦ Classical.propDecidable (Q.Adj x y)
      have hQG : Q ≤ G := (R.deleteEdges_le M.edgeSet).trans hRG
      have hdis : Disjoint M.edgeSet Q.edgeSet := by
        rw [edgeSet_deleteEdges]
        exact Set.disjoint_sdiff_right
      have hdu : 2 * q + 2 * Z.card + M.vertsᶜ.ncard ≤ Q.degree u := by
        have h : R.degree u ≤ Q.degree u + 1 := by
          simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
            degree_le_delete_matching_add_one R M hM u
        have h' := hd u huA
        omega
      have hdv : 2 * q + 2 * Z.card + M.vertsᶜ.ncard ≤ Q.degree v := by
        have h : R.degree v ≤ Q.degree v + 1 := by
          simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
            degree_le_delete_matching_add_one R M hM v
        have h' := hd v hvA
        omega
      have hQcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
          ∃ x ∈ X, ∃ y ∈ Y, Q.Adj x y := by
        intro X Y hXY hX hY
        apply delete_matching_has_cross_edge R M hM X Y hXY
        rw [hX]
        exact hcut X Y hXY hX hY
      obtain ⟨M₁, T₁, hM₁, hM₁v, _, hT₁M, hT₁card, hT₁Z, hnew₁⟩ :=
        exists_reservoir_augmentation M hM Q hQG hdis Z u v hu hv hvu.symm
          (fun hz ↦ hu (hZM hz)) (fun hz ↦ hv (hZM hz)) q hdu hdv hQcut
      have hM₁A : M₁.verts ⊆ A := by
        rw [hM₁v]
        exact Set.insert_subset huA (Set.insert_subset hvA hMA)
      have hM₁card : M₁.verts.ncard = M.verts.ncard + 2 := by
        rw [hM₁v, Set.ncard_insert_of_notMem (by
          rintro (heq | hmem)
          · exact hvu heq.symm
          · exact hu hmem), Set.ncard_insert_of_notMem hv]
      have hremaining : (A \ M₁.verts).ncard + 2 = m := by
        rw [Set.ncard_sdiff hM₁A]
        have hle := Set.ncard_le_ncard hM₁A
        omega
      have hless : (A \ M₁.verts).ncard < m := by omega
      let Z₁ := Z ∪ T₁
      have hZ₁M : (Z₁ : Set V) ⊆ M₁.verts := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · rw [hM₁v]
          exact Or.inr (Or.inr (hZM hx))
        · exact hT₁M hx
      have hZ₁card : Z₁.card ≤ Z.card + 6 := by
        simpa only [hT₁card] using card_union_le Z T₁
      have hd₁ : ∀ v ∈ A,
          2 * q + 2 * Z₁.card + 7 * (A \ M₁.verts).ncard + Aᶜ.ncard + 1 ≤ R.degree v := by
        intro w hwA
        have hw := hd w hwA
        omega
      obtain ⟨N, T₂, hN, hNA, hT₂card, hT₂Z, hnew₂⟩ :=
        ih (A \ M₁.verts).ncard hless M₁ hM₁ hM₁A rfl Z₁ hZ₁M hd₁
      refine ⟨N, T₁ ∪ T₂, hN, hNA, ?_, ?_, ?_⟩
      · have hcard := card_union_le T₁ T₂
        omega
      · apply Finset.disjoint_left.mpr
        intro x hx hxZ
        rcases mem_union.mp hx with hx | hx
        · exact Finset.disjoint_left.mp hT₁Z hx hxZ
        · exact Finset.disjoint_left.mp hT₂Z hx (mem_union_left _ hxZ)
      · intro e he
        by_cases heM₁ : e ∈ M₁.edgeSet
        · obtain ⟨heQ, hsupport⟩ := hnew₁ e ⟨heM₁, he.2⟩
          have heR : e ∈ R.edgeSet := (by rw [edgeSet_deleteEdges] at heQ; exact heQ.1)
          exact ⟨heR, fun x hx ↦ mem_union_left _ (hsupport x hx)⟩
        · obtain ⟨heR, hsupport⟩ := hnew₂ e ⟨he.1, heM₁⟩
          exact ⟨heR, fun x hx ↦ mem_union_right _ (hsupport x hx)⟩
  exact aux _ M hM hMA rfl Z hZM hdegree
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
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
def totalLoad (load : V → ℕ) : ℕ := ∑ v, load v
def overloadedVertices (K : ℕ) (load : V → ℕ) : Finset V :=
  univ.filter fun v ↦ K * totalLoad load + Fintype.card V ≤ Fintype.card V * load v
def IsLoadBalanced (K : ℕ) (load : V → ℕ) : Prop :=
  ∀ v, Fintype.card V * load v ≤ K * totalLoad load + 2 * Fintype.card V
omit [DecidableEq V] in
theorem overloadedVertices_card_mul_lt (K : ℕ) (load : V → ℕ)
    (hV : 0 < Fintype.card V) :
    K * (overloadedVertices K load).card < Fintype.card V := by
  classical
  let B := overloadedVertices K load
  let n := Fintype.card V
  let S := totalLoad load
  have hsum : B.card * (K * S + n) ≤ n * S := by
    calc
      B.card * (K * S + n) = ∑ _v ∈ B, (K * S + n) := by simp
      _ ≤ ∑ v ∈ B, n * load v := by
        apply sum_le_sum
        intro v hv
        exact (mem_filter.mp hv).2
      _ ≤ ∑ v : V, n * load v := sum_le_sum_of_subset (subset_univ _)
      _ = n * S := by rw [← mul_sum]; rfl
  by_contra hnot
  have hK : n ≤ K * B.card := Nat.le_of_not_gt hnot
  have hprod := Nat.mul_le_mul_right S hK
  have hzero : n * B.card = 0 := by nlinarith only [hsum, hprod]
  have hBzero : B.card = 0 := (Nat.mul_eq_zero.mp hzero).resolve_left (Nat.ne_of_gt hV)
  simp only [hBzero, Nat.mul_zero] at hK
  omega
omit [DecidableEq V] in
theorem totalLoad_mono {load next : V → ℕ} (h : ∀ v, load v ≤ next v) :
    totalLoad load ≤ totalLoad next := by
  classical
  exact sum_le_sum (fun v _ ↦ h v)
omit [DecidableEq V] in
theorem IsLoadBalanced.step {K : ℕ} {load next : V → ℕ}
    (hbal : IsLoadBalanced K load) (hmono : ∀ v, load v ≤ next v)
    (hone : ∀ v, next v ≤ load v + 1)
    (havoid : ∀ v, load v < next v → v ∉ overloadedVertices K load) :
    IsLoadBalanced K next := by
  classical
  have htotal := Nat.mul_le_mul_left K (totalLoad_mono hmono)
  intro v
  by_cases heq : next v = load v
  · rw [heq]
    exact (hbal v).trans (Nat.add_le_add_right htotal _)
  · have hinc : load v < next v := lt_of_le_of_ne (hmono v) (Ne.symm heq)
    have hsmall : Fintype.card V * load v < K * totalLoad load + Fintype.card V := by
      have h := havoid v hinc
      simpa only [overloadedVertices, mem_filter, mem_univ, true_and, not_le] using h
    have hstep := Nat.mul_le_mul_left (Fintype.card V) (hone v)
    nlinarith only [hsmall, hstep, htotal]
omit [DecidableEq V] in
theorem totalLoad_step_le_add_card {load next : V → ℕ} (T : Finset V)
    (hone : ∀ v, next v ≤ load v + 1)
    (hfixed : ∀ v ∉ T, next v = load v) :
    totalLoad next ≤ totalLoad load + T.card := by
  classical
  have hp : ∀ v, next v ≤ load v + if v ∈ T then 1 else 0 := by
    intro v
    by_cases hv : v ∈ T
    · simpa only [hv, ↓reduceIte] using hone v
    · simp only [hv, ↓reduceIte, Nat.add_zero, hfixed v hv, le_refl]
  have hs := sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) ↦ hp v)
  simpa [totalLoad, sum_add_distrib] using hs
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
omit [Fintype V] in
theorem neighbor_ncard_sup_of_disjoint [Finite V] (G H : _root_.SimpleGraph V)
    (hdis : Disjoint G H) (v : V) :
    ((G ⊔ H).neighborSet v).ncard = (G.neighborSet v).ncard + (H.neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  rw [neighborSet_sup]
  exact Set.ncard_union_eq (disjoint_neighborSet.mpr hdis v)
omit [Fintype V] in
theorem base_reservoir_used_degree_identity [Finite V] (G R U : _root_.SimpleGraph V)
    (hRG : R ≤ G) (hUG : U ≤ G) (v : V) :
    ((G \ (R ⊔ U)).neighborSet v).ncard + (R.neighborSet v).ncard +
        (U.neighborSet v).ncard =
      (G.neighborSet v).ncard + ((R ⊓ U).neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  rw [neighborSet_sdiff, neighborSet_sup, neighborSet_inf]
  have hsub : R.neighborSet v ∪ U.neighborSet v ⊆ G.neighborSet v := by
    intro w hw
    exact hw.elim (fun h ↦ hRG h) (fun h ↦ hUG h)
  have hcard := Set.ncard_union_add_ncard_inter (R.neighborSet v) (U.neighborSet v)
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_sdiff hsub]
  omega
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
omit [Fintype V] in
theorem reservoir_load_sup_matching [Finite V] (U R : _root_.SimpleGraph V)
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hdis : Disjoint U M.spanningCoe) (v : V) :
    (((U ⊔ M.spanningCoe) ⊓ R).neighborSet v).ncard =
      ((U ⊓ R).neighborSet v).ncard + ((M.spanningCoe ⊓ R).neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  rw [inf_sup_right]
  exact neighbor_ncard_sup_of_disjoint _ _ (hdis.mono inf_le_left inf_le_left) v
omit [Fintype V] in
theorem matching_reservoir_increment_le_one [Finite V] (R : _root_.SimpleGraph V)
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching) (v : V) :
    ((M.spanningCoe ⊓ R).neighborSet v).ncard ≤ 1 := by
  classical
  let := Fintype.ofFinite V
  have hsub : (M.spanningCoe ⊓ R).neighborSet v ⊆ M.spanningCoe.neighborSet v :=
    fun _ h ↦ h.1
  apply (Set.ncard_le_ncard hsub).trans
  rw [matching_neighbor_ncard G M hM]
  split_ifs <;> omega
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def reservoirLoad (U R : _root_.SimpleGraph V) (v : V) : ℕ :=
  ((U ⊓ R).neighborSet v).ncard
omit [DecidableEq V] [Fintype V] in
theorem reservoir_inter_support_subset {G : _root_.SimpleGraph V}
    (R : _root_.SimpleGraph V) (M N : G.Subgraph) (T : Finset V)
    (hdis : Disjoint M.edgeSet R.edgeSet)
    (hnew : ∀ e ∈ N.edgeSet \ M.edgeSet, ∀ x ∈ e, x ∈ T) :
    (N.spanningCoe ⊓ R).support ⊆ (T : Set V) := by
  classical
  intro v hv
  obtain ⟨w, hvw⟩ := hv
  have heN : s(v, w) ∈ N.edgeSet := Subgraph.mem_edgeSet.mpr hvw.1
  have heR : s(v, w) ∈ R.edgeSet := by simpa only [mem_edgeSet] using hvw.2
  have heM : s(v, w) ∉ M.edgeSet := fun h ↦ Set.disjoint_left.mp hdis h heR
  exact hnew _ ⟨heN, heM⟩ v (by simp)
omit [DecidableEq V] in
theorem reservoirLoad_step {G : _root_.SimpleGraph V}
    (U R : _root_.SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (hdis : Disjoint U M.spanningCoe) (T : Finset V)
    (hsupport : (M.spanningCoe ⊓ R).support ⊆ (T : Set V)) (K : ℕ)
    (hbal : IsLoadBalanced K (reservoirLoad U R))
    (havoid : Disjoint T (overloadedVertices K (reservoirLoad U R))) :
    IsLoadBalanced K (reservoirLoad (U ⊔ M.spanningCoe) R) ∧
      totalLoad (reservoirLoad (U ⊔ M.spanningCoe) R) ≤ totalLoad (reservoirLoad U R) + T.card := by
  classical
  let load := reservoirLoad U R
  let next := reservoirLoad (U ⊔ M.spanningCoe) R
  have heq : ∀ v, next v = load v + ((M.spanningCoe ⊓ R).neighborSet v).ncard :=
    reservoir_load_sup_matching U R M hdis
  have hmono : ∀ v, load v ≤ next v := by
    intro v
    rw [heq]
    exact Nat.le_add_right _ _
  have hone : ∀ v, next v ≤ load v + 1 := by
    intro v
    rw [heq]
    exact Nat.add_le_add_left (matching_reservoir_increment_le_one R M hM v) _
  have hfixed : ∀ v ∉ T, next v = load v := by
    intro v hv
    have hempty : (M.spanningCoe ⊓ R).neighborSet v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hv (hsupport ⟨w, hw⟩)
    rw [heq, hempty, Set.ncard_empty, Nat.add_zero]
  have hnew : ∀ v, load v < next v → v ∉ overloadedVertices K load := by
    intro v hv hvbad
    have hvT : v ∈ T := by
      by_contra hvT
      rw [hfixed v hvT] at hv
      exact (Nat.lt_irrefl _ hv)
    exact Finset.disjoint_left.mp havoid hvT hvbad
  exact ⟨hbal.step hmono hone hnew, totalLoad_step_le_add_card T hone hfixed⟩
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem exists_matching_packing_round
    (G U R Q : _root_.SimpleGraph V) (hRG : R ≤ G)
    (hQ : Q ≤ G \ (R ⊔ U)) (A : Set V) (heven : Even A.ncard)
    (hsupport : Q.support ⊆ A) (B : Finset V) (d D u q : ℕ)
    (hmin : ∀ v ∈ A, d ≤ Q.degree v) (hmax : ∀ v, Q.degree v ≤ D)
    (hB : B.card ≤ d)
    (huncovered : A.ncard * (D + 1 - d) ≤ u * (D + 1))
    (hdegree : ∀ v ∈ A,
      2 * q + 2 * B.card + 7 * u + Aᶜ.ncard + 1 ≤ (R \ U).degree v)
    (hcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q < ((R \ U).between (X : Set V) (Y : Set V)).edgeFinset.card) :
    ∃ N : G.Subgraph, ∃ T : Finset V,
      N.IsMatching ∧ N.verts = A ∧ Disjoint U N.spanningCoe ∧
      T.card ≤ 3 * u ∧ Disjoint T B ∧
      (N.spanningCoe ⊓ R).support ⊆ (T : Set V) := by
  classical
  let Z := B.filter (· ∈ A)
  have hZcard : Z.card ≤ B.card := card_filter_le _ _
  have hZdegree : ∀ z ∈ (Z : Set V), (Z : Set V).ncard ≤ (Q.neighborSet z).ncard := by
    intro z hz
    have hzA := (mem_filter.mp hz).2
    have hd := (hZcard.trans hB).trans (hmin z hzA)
    simpa only [Set.ncard_coe_finset, ← card_neighborSet_eq_degree,
      Set.fintypeCard_eq_ncard] using hd
  obtain ⟨M, hM, hMA, hZM, hMbound⟩ :=
    exists_near_perfect_matching_on_set_covering Q A Z hsupport hZdegree d D hmin hmax
  have hu : (A \ M.verts).ncard ≤ u := by
    exact Nat.le_of_mul_le_mul_right (hMbound.trans huncovered) (by omega)
  let H := G \ U
  have hQH : Q ≤ H := fun _ _ h ↦ ⟨(hQ h).1, fun hU ↦ (hQ h).2 (Or.inr hU)⟩
  have hRH : R \ U ≤ H := fun _ _ h ↦ ⟨hRG h.1, h.2⟩
  let M₀ := liftSubgraph hQH M
  have hM₀ : M₀.IsMatching := hM
  have hM₀A : M₀.verts ⊆ A := hMA
  have hZM₀ : (Z : Set V) ⊆ M₀.verts := hZM
  have hd : ∀ v ∈ A,
      2 * q + 2 * Z.card + 7 * (A \ M₀.verts).ncard + Aᶜ.ncard + 1 ≤ (R \ U).degree v := by
    intro v hv
    have hdv := hdegree v hv
    change 2 * q + 2 * Z.card + 7 * (A \ M.verts).ncard + Aᶜ.ncard + 1 ≤ _
    omega
  let R₀ := R \ U
  let : DecidableRel R₀.Adj := fun x y ↦ Classical.propDecidable (R₀.Adj x y)
  have hd₀ : ∀ v ∈ A,
      2 * q + 2 * Z.card + 7 * (A \ M₀.verts).ncard + Aᶜ.ncard + 1 ≤ R₀.degree v := by
    intro v hv
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hd v hv
  have hc₀ : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q < (R₀.between (X : Set V) (Y : Set V)).edgeFinset.card := by
    intro X Y hXY hX hY
    simpa only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using hcut X Y hXY hX hY
  obtain ⟨N, T, hN, hNA, hTcard, hTZ, hnew⟩ :=
    exists_matching_on_set_using_reservoir H R₀ hRH A heven q hc₀ M₀ hM₀ hM₀A Z hZM₀ hd₀
  have hdis : Disjoint M₀.edgeSet R.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e heM heR
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hadj : M.Adj x y := Subgraph.mem_edgeSet.mp heM
      have hR : R.Adj x y := by simpa only [mem_edgeSet] using heR
      exact (hQ hadj.adj_sub).2 (Or.inl hR)
  have hsupp : (N.spanningCoe ⊓ R).support ⊆ (T : Set V) :=
    reservoir_inter_support_subset R M₀ N T hdis (fun e he ↦ (hnew e he).2)
  let T₀ := T.filter (· ∈ A)
  have hT₀card : T₀.card ≤ 3 * u :=
    (card_filter_le _ _).trans (hTcard.trans (Nat.mul_le_mul_left 3 hu))
  have hT₀B : Disjoint T₀ B := by
    apply Finset.disjoint_left.mpr
    intro v hv hvB
    have hv' := mem_filter.mp hv
    exact Finset.disjoint_left.mp hTZ hv'.1 (mem_filter.mpr ⟨hvB, hv'.2⟩)
  have hsupp₀ : (N.spanningCoe ⊓ R).support ⊆ (T₀ : Set V) := by
    intro v hv
    have hvA : v ∈ A := by
      obtain ⟨w, hw⟩ := hv
      rw [← hNA]
      exact (show N.Adj v w from hw.1).fst_mem
    exact mem_filter.mpr ⟨hsupp hv, hvA⟩
  have hHG : H ≤ G := fun _ _ h ↦ h.1
  refine ⟨liftSubgraph hHG N, T₀, hN, hNA, ?_, hT₀card, hT₀B, hsupp₀⟩
  apply _root_.SimpleGraph.disjoint_left.mpr
  intro x y hU hNxy
  exact (show H.Adj x y from (show N.Adj x y from hNxy).adj_sub).2 hU
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V : Type*} [Fintype V]
omit [Fintype V] in
theorem between_self_support_subset (G : _root_.SimpleGraph V) (A : Set V) :
    (G.between A A).support ⊆ A := by
  rintro v ⟨w, hw⟩
  exact hw.2.elim And.left And.left
omit [Fintype V] in
theorem neighbor_ncard_between_self_le [Finite V] (G : _root_.SimpleGraph V) (A : Set V) (v : V) :
    ((G.between A A).neighborSet v).ncard ≤ (G.neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  exact Set.ncard_le_ncard (fun _ h ↦ h.1)
omit [Fintype V] in
theorem neighbor_ncard_le_between_self_add_compl [Finite V] (G : _root_.SimpleGraph V)
    (A : Set V) {v : V} (hv : v ∈ A) :
    (G.neighborSet v).ncard ≤ ((G.between A A).neighborSet v).ncard + Aᶜ.ncard := by
  classical
  let := Fintype.ofFinite V
  have hsub : G.neighborSet v ⊆ (G.between A A).neighborSet v ∪ Aᶜ := by
    intro w hw
    by_cases hwA : w ∈ A
    · exact Or.inl ⟨hw, Or.inl ⟨hv, hwA⟩⟩
    · exact Or.inr hwA
  exact (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
theorem base_degree_bounds (G R U : _root_.SimpleGraph V)
    (hRG : R ≤ G) (hUG : U ≤ G) (a r i L : ℕ) (v : V)
    (hG : Fintype.card V ≤ (G.neighborSet v).ncard + a)
    (hRlo : r ≤ (R.neighborSet v).ncard + a)
    (hRhi : (R.neighborSet v).ncard ≤ r + a)
    (hUlo : i ≤ (U.neighborSet v).ncard + a)
    (hUhi : (U.neighborSet v).ncard ≤ i)
    (hload : ((R ⊓ U).neighborSet v).ncard ≤ L) :
    Fintype.card V ≤ ((G \ (R ⊔ U)).neighborSet v).ncard + r + i + 2 * a ∧
    ((G \ (R ⊔ U)).neighborSet v).ncard + r + i ≤ Fintype.card V + 2 * a + L := by
  have hidentity := base_reservoir_used_degree_identity G R U hRG hUG v
  have hGhi : (G.neighborSet v).ncard ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card (G.neighborSet v)
  omega
theorem active_base_degree_bounds (G R U : _root_.SimpleGraph V)
    (hRG : R ≤ G) (hUG : U ≤ G) (A : Set V) (a r i L : ℕ)
    (hsmall : Aᶜ.ncard ≤ a) (hri : r + i + 3 * a ≤ Fintype.card V)
    (hG : ∀ v, Fintype.card V ≤ (G.neighborSet v).ncard + a)
    (hRlo : ∀ v, r ≤ (R.neighborSet v).ncard + a)
    (hRhi : ∀ v, (R.neighborSet v).ncard ≤ r + a)
    (hUlo : ∀ v, i ≤ (U.neighborSet v).ncard + a)
    (hUhi : ∀ v, (U.neighborSet v).ncard ≤ i)
    (hload : ∀ v, ((R ⊓ U).neighborSet v).ncard ≤ L) :
    (∀ v ∈ A, Fintype.card V - r - i - 3 * a ≤
      (((G \ (R ⊔ U)).between A A).neighborSet v).ncard) ∧
    (∀ v, (((G \ (R ⊔ U)).between A A).neighborSet v).ncard ≤
      Fintype.card V - r - i + 2 * a + L) := by
  constructor
  · intro v hv
    have hb := (base_degree_bounds G R U hRG hUG a r i L v
      (hG v) (hRlo v) (hRhi v) (hUlo v) (hUhi v) (hload v)).1
    have hrestrict := neighbor_ncard_le_between_self_add_compl (G \ (R ⊔ U)) A hv
    omega
  · intro v
    have hb := (base_degree_bounds G R U hRG hUG a r i L v
      (hG v) (hRlo v) (hRhi v) (hUlo v) (hUhi v) (hload v)).2
    have hrestrict := neighbor_ncard_between_self_le (G \ (R ⊔ U)) A v
    omega
theorem active_base_uncovered_bound (A : Set V) (a r i L c : ℕ)
    (hri : r + i + 3 * a ≤ Fintype.card V)
    (hsize : Fintype.card V ≤ c * (Fintype.card V - r - i - 3 * a + 1)) :
    A.ncard * ((Fintype.card V - r - i + 2 * a + L) + 1 -
      (Fintype.card V - r - i - 3 * a)) ≤
    (c * (5 * a + L + 1)) * ((Fintype.card V - r - i + 2 * a + L) + 1) := by
  have hA : A.ncard ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card A
  have hdiff : ((Fintype.card V - r - i + 2 * a + L) + 1 -
      (Fintype.card V - r - i - 3 * a)) = 5 * a + L + 1 := by omega
  rw [hdiff]
  have hsize' : Fintype.card V ≤ c * (Fintype.card V - r - i + 2 * a + L + 1) :=
    hsize.trans (Nat.mul_le_mul_left c (by omega))
  nlinarith only [Nat.mul_le_mul_right (5 * a + L + 1) (hA.trans hsize')]
omit [Fintype V] in
theorem available_reservoir_degree_lower [Finite V] (R U : _root_.SimpleGraph V) (r a L : ℕ)
    (hR : ∀ v, r ≤ (R.neighborSet v).ncard + a)
    (hload : ∀ v, ((R ⊓ U).neighborSet v).ncard ≤ L) :
    ∀ v, r ≤ ((R \ U).neighborSet v).ncard + a + L := by
  classical
  let := Fintype.ofFinite V
  intro v
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (R.neighborSet v) (U.neighborSet v)
  rw [neighborSet_sdiff]
  have hr := hR v
  have hl := hload v
  rw [neighborSet_inf] at hl
  omega
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V] [Fintype V] in
theorem cut_edge_ncard_le_of_degree_bound [Finite V] (R : _root_.SimpleGraph V)
    (X Y : Finset V) (hXY : Disjoint X Y) (L : ℕ)
    (hL : ∀ v ∈ X, (R.neighborSet v).ncard ≤ L) :
    (R.between (X : Set V) (Y : Set V)).edgeSet.ncard ≤ X.card * L := by
  classical
  let := Fintype.ofFinite V
  let C := R.between (X : Set V) (Y : Set V)
  have hC : C.IsBipartiteWith (X : Set V) (Y : Set V) :=
    R.between_isBipartiteWith (Finset.disjoint_coe.mpr hXY)
  have hcount : C.edgeFinset.card ≤ X.card * L := by
    rw [← C.isBipartiteWith_sum_degrees_eq_card_edges hC]
    calc
      ∑ v ∈ X, C.degree v ≤ ∑ _v ∈ X, L := by
        apply sum_le_sum
        intro v hv
        have hd := Set.ncard_le_ncard (show C.neighborSet v ⊆ R.neighborSet v from fun _ h ↦ h.1)
        simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hd.trans (hL v hv)
      _ = X.card * L := by simp
  simpa only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using hcount
omit [DecidableEq V] [Fintype V] in
theorem reservoir_cut_after_loads [Finite V] (R U : _root_.SimpleGraph V)
    (X Y : Finset V) (hXY : Disjoint X Y) (L : ℕ)
    (hL : ∀ v ∈ X, ((R ⊓ U).neighborSet v).ncard ≤ L) :
    (R.between (X : Set V) (Y : Set V)).edgeSet.ncard ≤
      ((R \ U).between (X : Set V) (Y : Set V)).edgeSet.ncard + X.card * L := by
  classical
  let := Fintype.ofFinite V
  have hdecomp : R.between (X : Set V) (Y : Set V) =
      (R \ U).between (X : Set V) (Y : Set V) ⊔
      (R ⊓ U).between (X : Set V) (Y : Set V) := by
    ext x y
    simp only [between_adj, sup_adj, sdiff_adj, inf_adj]
    tauto
  have hcount := cut_edge_ncard_le_of_degree_bound (R ⊓ U) X Y hXY L hL
  calc
    (R.between (X : Set V) (Y : Set V)).edgeSet.ncard =
        (((R \ U).between (X : Set V) (Y : Set V)).edgeSet ∪
          ((R ⊓ U).between (X : Set V) (Y : Set V)).edgeSet).ncard := by
      rw [hdecomp, edgeSet_sup]
    _ ≤ ((R \ U).between (X : Set V) (Y : Set V)).edgeSet.ncard +
        ((R ⊓ U).between (X : Set V) (Y : Set V)).edgeSet.ncard := Set.ncard_union_le _ _
    _ ≤ ((R \ U).between (X : Set V) (Y : Set V)).edgeSet.ncard + X.card * L :=
      Nat.add_le_add_left hcount _
theorem reservoir_cut_survives_loads (R U : _root_.SimpleGraph V) (q L : ℕ)
    (hL : ∀ v, ((R ⊓ U).neighborSet v).ncard ≤ L)
    (hcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q * (L + 1) < (R.between (X : Set V) (Y : Set V)).edgeSet.ncard) :
    ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q < ((R \ U).between (X : Set V) (Y : Set V)).edgeFinset.card := by
  intro X Y hXY hX hY
  have hbound := reservoir_cut_after_loads R U X Y hXY L (fun v _ ↦ hL v)
  have hlarge := hcut X Y hXY hX hY
  rw [hX] at hbound
  have h : q < ((R \ U).between (X : Set V) (Y : Set V)).edgeSet.ncard := by
    nlinarith only [hbound, hlarge]
  simpa only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using h
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
theorem exists_balanced_matching_packing_round
    (G U R : _root_.SimpleGraph V) (hRG : R ≤ G) (hUG : U ≤ G)
    (A : Set V) (heven : Even A.ncard) (a r i L c q K b : ℕ)
    (hn : 0 < Fintype.card V) (hsmall : Aᶜ.ncard ≤ a)
    (hri : r + i + 3 * a ≤ Fintype.card V)
    (hsize : Fintype.card V ≤ c * (Fintype.card V - r - i - 3 * a + 1))
    (hbad : Fintype.card V ≤ K * (b + 1))
    (hb : b ≤ Fintype.card V - r - i - 3 * a)
    (hmargin : 2 * q + 2 * b + 7 * (c * (5 * a + L + 1)) + 2 * a + L + 1 ≤ r)
    (hG : ∀ v, Fintype.card V ≤ (G.neighborSet v).ncard + a)
    (hRlo : ∀ v, r ≤ (R.neighborSet v).ncard + a)
    (hRhi : ∀ v, (R.neighborSet v).ncard ≤ r + a)
    (hUlo : ∀ v, i ≤ (U.neighborSet v).ncard + a)
    (hUhi : ∀ v, (U.neighborSet v).ncard ≤ i)
    (hload : ∀ v, reservoirLoad U R v ≤ L)
    (hbalanced : IsLoadBalanced K (reservoirLoad U R))
    (hcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q * (L + 1) < (R.between (X : Set V) (Y : Set V)).edgeSet.ncard) :
    ∃ N : G.Subgraph, N.IsMatching ∧ N.verts = A ∧ Disjoint U N.spanningCoe ∧
      IsLoadBalanced K (reservoirLoad (U ⊔ N.spanningCoe) R) ∧
      totalLoad (reservoirLoad (U ⊔ N.spanningCoe) R) ≤
        totalLoad (reservoirLoad U R) + 3 * (c * (5 * a + L + 1)) := by
  classical
  let Q := (G \ (R ⊔ U)).between A A
  let : DecidableRel Q.Adj := fun x y ↦ Classical.propDecidable (Q.Adj x y)
  let B := overloadedVertices K (reservoirLoad U R)
  have hB : B.card ≤ b := by
    have h := (overloadedVertices_card_mul_lt K (reservoirLoad U R) hn).trans_le hbad
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h)
  have hload' : ∀ v, ((R ⊓ U).neighborSet v).ncard ≤ L := by
    intro v
    simpa only [reservoirLoad, inf_comm] using hload v
  obtain ⟨hmin', hmax'⟩ := active_base_degree_bounds G R U hRG hUG A a r i L
    hsmall hri hG hRlo hRhi hUlo hUhi hload'
  have hmin : ∀ v ∈ A, Fintype.card V - r - i - 3 * a ≤ Q.degree v := by
    intro v hv
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hmin' v hv
  have hmax : ∀ v, Q.degree v ≤ Fintype.card V - r - i + 2 * a + L := by
    intro v
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hmax' v
  have hdegree : ∀ v ∈ A,
      2 * q + 2 * B.card + 7 * (c * (5 * a + L + 1)) + Aᶜ.ncard + 1 ≤ (R \ U).degree v := by
    intro v _
    have hd := available_reservoir_degree_lower R U r a L hRlo hload' v
    have hd' : 2 * q + 2 * B.card + 7 * (c * (5 * a + L + 1)) + Aᶜ.ncard + 1 ≤
        ((R \ U).neighborSet v).ncard := by omega
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hd'
  obtain ⟨N, T, hN, hNA, hNU, hT, hTB, hsupp⟩ := exists_matching_packing_round G U R Q hRG
    between_le A heven (between_self_support_subset _ A) B
    (Fintype.card V - r - i - 3 * a) (Fintype.card V - r - i + 2 * a + L)
    (c * (5 * a + L + 1)) q hmin hmax (hB.trans hb)
    (active_base_uncovered_bound A a r i L c hri hsize) hdegree
    (reservoir_cut_survives_loads R U q L hload' hcut)
  obtain ⟨hbal, htotal⟩ := reservoirLoad_step U R N hN hNU T hsupp K hbalanced hTB
  exact ⟨N, hN, hNA, hNU, hbal, htotal.trans (Nat.add_le_add_left hT _)⟩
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
omit [Fintype V] in
theorem used_le (h : IsMatchingPacking G A i U) : U ≤ G := by
  induction h with
  | nil => exact bot_le
  | snoc _ M _ _ _ ih =>
    exact sup_le ih (fun _ _ hadj ↦ (show M.Adj _ _ from hadj).adj_sub)
omit [Fintype V] in
theorem degree_add_absences [Finite V] (h : IsMatchingPacking G A i U) (v : V) :
    (U.neighborSet v).ncard + ∑ j ∈ range i, (if v ∈ A j then 0 else 1) = i := by
  classical
  let := Fintype.ofFinite V
  induction h with
  | nil => simp
  | @snoc i U previous M matching covers disjoint ih =>
    rw [neighbor_ncard_sup_of_disjoint U M.spanningCoe disjoint,
      matching_neighbor_ncard G M matching, covers, sum_range_succ]
    split_ifs <;> omega
omit [Fintype V] in
theorem degree_bounds [Finite V] (h : IsMatchingPacking G A i U) (m a : ℕ) (him : i ≤ m)
    (habs : ∀ v, ∑ j ∈ range m, (if v ∈ A j then 0 else 1) ≤ a) :
    (∀ v, i ≤ (U.neighborSet v).ncard + a) ∧
    (∀ v, (U.neighborSet v).ncard ≤ i) := by
  classical
  let := Fintype.ofFinite V
  have hbound : ∀ v, ∑ j ∈ range i, (if v ∈ A j then 0 else 1) ≤ a := by
    intro v
    exact (sum_le_sum_of_subset (range_mono him)).trans (habs v)
  constructor
  · intro v
    have heq := h.degree_add_absences v
    have hb := hbound v
    omega
  · intro v
    have heq := h.degree_add_absences v
    omega
omit [Fintype V] in
theorem exists_family_exact (h : IsMatchingPacking G A i U) :
    ∃ M : Fin i → G.Subgraph,
      (∀ j, (M j).IsMatching ∧ (M j).verts = A j ∧ (M j).spanningCoe ≤ U) ∧
      Pairwise (fun j k ↦ Disjoint (M j).spanningCoe (M k).spanningCoe) ∧
      (⨆ j, (M j).spanningCoe) = U := by
  induction h with
  | nil =>
    exact ⟨Fin.elim0, fun j ↦ j.elim0, (fun j ↦ j.elim0), by simp⟩
  | @snoc i U previous N hN hNA hUN ih =>
    obtain ⟨M, hM, hpair, hunion⟩ := ih
    refine ⟨Fin.snoc M N, ?_, ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last, Fin.val_last] using ⟨hN, hNA, le_sup_right (a := U)⟩
      | cast j =>
        simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using
          ⟨(hM j).1, (hM j).2.1, (hM j).2.2.trans le_sup_left⟩
    · intro j k hne
      induction j using Fin.lastCases with
      | last =>
        induction k using Fin.lastCases with
        | last => exact (hne rfl).elim
        | cast k =>
          simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
            (hUN.mono_left (hM k).2.2).symm
      | cast j =>
        induction k using Fin.lastCases with
        | last =>
          simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hUN.mono_left (hM j).2.2
        | cast k =>
          simpa only [Fin.snoc_castSucc] using hpair (fun heq ↦ hne (congrArg Fin.castSucc heq))
    · apply le_antisymm
      · apply iSup_le
        intro j
        induction j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using (le_sup_right (a := U) (b := N.spanningCoe))
        | cast j =>
          simpa only [Fin.snoc_castSucc] using (hM j).2.2.trans (le_sup_left (b := N.spanningCoe))
      · apply sup_le
        · rw [← hunion]
          apply iSup_le
          intro j
          exact (by simpa only [Fin.snoc_castSucc] using
            (le_iSup (fun k ↦ ((Fin.snoc M N : Fin (i + 1) → G.Subgraph) k).spanningCoe)
              j.castSucc))
        · exact (by simpa only [Fin.snoc_last] using
            (le_iSup (fun k ↦ ((Fin.snoc M N : Fin (i + 1) → G.Subgraph) k).spanningCoe)
              (Fin.last i)))
omit [Fintype V] in
theorem exists_family [Finite V] (h : IsMatchingPacking G A i U) :
    ∃ M : Fin i → G.Subgraph,
      (∀ j, (M j).IsMatching ∧ (M j).verts = A j ∧ (M j).spanningCoe ≤ U) ∧
      Pairwise (fun j k ↦ Disjoint (M j).spanningCoe (M k).spanningCoe) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨M, hM, hp, _⟩ := h.exists_family_exact
  exact ⟨M, hM, hp⟩
end IsMatchingPacking
end Erdos19
end

section
namespace Erdos19
theorem affine_growth_le_geometric (S : ℕ → ℝ) (x c : ℝ)
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hzero : S 0 = 0) (N : ℕ)
    (hstep : ∀ i < N, S (i + 1) ≤ (1 + x) * S i + c) :
    ∀ i ≤ N, S i ≤ c * i * (1 + x) ^ i := by
  intro i
  induction i with
  | zero => intro _; simp [hzero]
  | succ i ih =>
    intro hi
    have hiN : i < N := by omega
    have hprev := ih (by omega)
    have hone : 1 ≤ (1 + x) ^ (i + 1) := one_le_pow₀ (by linarith)
    calc
      S (i + 1) ≤ (1 + x) * S i + c := hstep i hiN
      _ ≤ (1 + x) * (c * i * (1 + x) ^ i) + c := by
        have hm := mul_le_mul_of_nonneg_left hprev (show 0 ≤ 1 + x by linarith only [hx])
        linarith only [hm]
      _ ≤ (1 + x) * (c * i * (1 + x) ^ i) + c * (1 + x) ^ (i + 1) := by
        have hm := mul_le_mul_of_nonneg_left hone hc
        linarith only [hm]
      _ = c * (i + 1) * (1 + x) ^ (i + 1) := by rw [pow_succ]; ring
      _ = c * (↑(i + 1) : ℝ) * (1 + x) ^ (i + 1) := by push_cast; rfl
theorem affine_growth_le_exponential (S : ℕ → ℝ) (b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hzero : S 0 = 0) (N : ℕ) (hN : 0 < N)
    (hstep : ∀ i < N, S (i + 1) ≤ (1 + b / N) * S i + c) :
    ∀ i ≤ N, S i ≤ c * N * Real.exp b := by
  intro i hi
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : 0 ≤ b / N := div_nonneg hb hNR.le
  have hg := affine_growth_le_geometric S (b / N) c hx hc hzero N hstep i hi
  have hpow : (1 + b / N) ^ i ≤ Real.exp ((b / N) * i) := by
    have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + b / N)
      (by simpa only [add_comm] using Real.add_one_le_exp (b / N)) i
    simpa only [← Real.exp_nat_mul, mul_comm] using h
  have hiR : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hexponent : (b / N) * i ≤ b := by
    calc
      (b / N) * i ≤ (b / N) * N := mul_le_mul_of_nonneg_left hiR hx
      _ = b := by field_simp
  calc
    S i ≤ c * i * (1 + b / N) ^ i := hg
    _ ≤ c * i * Real.exp ((b / N) * i) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ c * N * Real.exp b := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hiR hc)
        (Real.exp_le_exp.mpr hexponent) (Real.exp_nonneg _) (by positivity)
end Erdos19
end

section
namespace Erdos19
def packingTotalBound (n a c K : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => packingTotalBound n a c K i +
      3 * c * (5 * a + K * packingTotalBound n a c K i / n + 3)
def packingLoadBound (n a c K i : ℕ) : ℕ :=
  K * packingTotalBound n a c K i / n + 2
theorem packingTotalBound_succ (n a c K i : ℕ) :
    packingTotalBound n a c K (i + 1) = packingTotalBound n a c K i +
      3 * (c * (5 * a + packingLoadBound n a c K i + 1)) := by
  simp only [packingTotalBound, packingLoadBound]
  ring
theorem packingTotalBound_monotone (n a c K : ℕ) : Monotone (packingTotalBound n a c K) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [packingTotalBound_succ]
  exact Nat.le_add_right _ _
theorem packingLoadBound_monotone (n a c K : ℕ) : Monotone (packingLoadBound n a c K) := by
  intro i j hij
  exact Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_left K (packingTotalBound_monotone n a c K hij))) 2
theorem IsLoadBalanced.le_packingLoadBound {V : Type*} [Fintype V]
    (load : V → ℕ) (a c K i : ℕ) (hn : 0 < Fintype.card V)
    (hbal : IsLoadBalanced K load)
    (htotal : totalLoad load ≤ packingTotalBound (Fintype.card V) a c K i) :
    ∀ v, load v ≤ packingLoadBound (Fintype.card V) a c K i := by
  classical
  intro v
  have h : load v * Fintype.card V ≤
      K * packingTotalBound (Fintype.card V) a c K i + 2 * Fintype.card V := by
    have ht := Nat.mul_le_mul_left K htotal
    have hb := hbal v
    nlinarith only [ht, hb]
  have hd := (Nat.le_div_iff_mul_le hn).mpr h
  simpa only [Nat.add_mul_div_right _ _ hn, packingLoadBound] using hd
theorem packingTotalBound_le_exponential (n a c K : ℕ) (hn : 0 < n) (i : ℕ) (hi : i ≤ n) :
    (packingTotalBound n a c K i : ℝ) ≤
      (3 * c * (5 * a + 3)) * n * Real.exp (3 * c * K) := by
  have hstep : ∀ j < n,
      (packingTotalBound n a c K (j + 1) : ℝ) ≤
        (1 + (3 * c * K : ℝ) / n) * packingTotalBound n a c K j + 3 * c * (5 * a + 3) := by
    intro j _
    have hd : ((K * packingTotalBound n a c K j / n : ℕ) : ℝ) ≤
        (K : ℝ) * packingTotalBound n a c K j / n := by
      simpa only [Nat.cast_mul] using
        (Nat.cast_div_le (m := K * packingTotalBound n a c K j) (n := n) (α := ℝ))
    rw [packingTotalBound]
    push_cast
    calc
      (packingTotalBound n a c K j : ℝ) + 3 * c *
          (5 * a + (K * packingTotalBound n a c K j / n : ℕ) + 3) ≤
        packingTotalBound n a c K j + 3 * c *
          (5 * a + (K : ℝ) * packingTotalBound n a c K j / n + 3) := by
        nlinarith only [mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ 3 * c by positivity)]
      _ = _ := by ring
  exact affine_growth_le_exponential (fun j ↦ (packingTotalBound n a c K j : ℝ))
    (3 * c * K) (3 * c * (5 * a + 3)) (by positivity) (by positivity)
    (by simp [packingTotalBound]) n hn hstep i hi
theorem packingLoadBound_le_exponential (n a c K : ℕ) (hn : 0 < n) (i : ℕ) (hi : i ≤ n) :
    (packingLoadBound n a c K i : ℝ) ≤
      (3 * c * K * (5 * a + 3)) * Real.exp (3 * c * K) + 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : ((K * packingTotalBound n a c K i / n : ℕ) : ℝ) ≤
      (K : ℝ) * packingTotalBound n a c K i / n := by
    simpa only [Nat.cast_mul] using
      (Nat.cast_div_le (m := K * packingTotalBound n a c K i) (n := n) (α := ℝ))
  have ht := packingTotalBound_le_exponential n a c K hn i hi
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (show (0 : ℝ) ≤ K by positivity)) hnR.le
  have heq : (K : ℝ) * ((3 * c * (5 * a + 3)) * n * Real.exp (3 * c * K)) / n =
      (3 * c * K * (5 * a + 3)) * Real.exp (3 * c * K) := by
    field_simp
  rw [heq] at hdiv
  dsimp only [packingLoadBound]
  push_cast
  linarith only [hd, hdiv]
theorem eventually_packing_load_small (c K B : ℕ) (hB : 0 < B) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : ℕ, (a : ℝ) ≤ epsilon * n + 2 → ∀ i ≤ n,
        B * a ≤ n ∧ B * packingLoadBound n a c K i ≤ n := by
  let C : ℝ := 3 * c * K * Real.exp (3 * c * K)
  let epsilon : ℝ := 1 / (20 * B * (C + 1))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have hε : (20 * B * (C + 1)) * epsilon = 1 := by
    dsimp only [epsilon]
    field_simp
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B * (13 * C + 4))
  refine ⟨epsilon, hepsilon, N, ?_⟩
  intro n hn a ha i hi
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by nlinarith only [hN, hNn, hC, hBR]
  have hnpos : 0 < n := by exact_mod_cast hnR
  have hnlarge : 4 * B * (13 * C + 4) < (n : ℝ) := hN.trans_le hNn
  have hεn := congrArg (fun x : ℝ ↦ x * n) hε
  have haB := mul_le_mul_of_nonneg_left ha hBR.le
  have hCε : 0 ≤ (B : ℝ) * C * epsilon * n := by positivity
  have hεn0 : 0 ≤ (B : ℝ) * epsilon * n := by positivity
  have hBa : (B : ℝ) * a ≤ n := by
    nlinarith only [haB, hεn, hCε, hnlarge, hBR, mul_nonneg hBR.le hC]
  have hload := packingLoadBound_le_exponential n a c K hnpos i hi
  have hload' : (packingLoadBound n a c K i : ℝ) ≤ C * (5 * a + 3) + 2 := by
    dsimp only [C]
    nlinarith only [hload]
  have hlB := mul_le_mul_of_nonneg_left hload' hBR.le
  have haBC := mul_le_mul_of_nonneg_left ha (mul_nonneg hBR.le hC)
  have hBL : (B : ℝ) * packingLoadBound n a c K i ≤ n := by
    nlinarith only [hlB, haBC, hεn, hεn0, hnlarge, hBR, mul_nonneg hBR.le hC]
  exact ⟨by exact_mod_cast hBa, by exact_mod_cast hBL⟩
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
theorem exists_prescribed_matching_packing
    (G R : _root_.SimpleGraph V) (hRG : R ≤ G)
    (A : ℕ → Set V) (m a r c q K b : ℕ)
    (hn : 0 < Fintype.card V)
    (heven : ∀ i < m, Even (A i).ncard)
    (hsmall : ∀ i < m, (A i)ᶜ.ncard ≤ a)
    (habs : ∀ v, ∑ i ∈ range m, (if v ∈ A i then 0 else 1) ≤ a)
    (hri : r + m + 3 * a ≤ Fintype.card V)
    (hsize : Fintype.card V ≤ c * (Fintype.card V - r - m - 3 * a + 1))
    (hbad : Fintype.card V ≤ K * (b + 1))
    (hb : b ≤ Fintype.card V - r - m - 3 * a)
    (hmargin : 2 * q + 2 * b +
      7 * (c * (5 * a + packingLoadBound (Fintype.card V) a c K m + 1)) +
      2 * a + packingLoadBound (Fintype.card V) a c K m + 1 ≤ r)
    (hG : ∀ v, Fintype.card V ≤ (G.neighborSet v).ncard + a)
    (hRlo : ∀ v, r ≤ (R.neighborSet v).ncard + a)
    (hRhi : ∀ v, (R.neighborSet v).ncard ≤ r + a)
    (hcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q * (packingLoadBound (Fintype.card V) a c K m + 1) <
        (R.between (X : Set V) (Y : Set V)).edgeSet.ncard) :
    ∃ M : Fin m → G.Subgraph,
      (∀ i, (M i).IsMatching ∧ (M i).verts = A i) ∧
      Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) := by
  classical
  have aux : ∀ i ≤ m, ∃ U : _root_.SimpleGraph V,
      IsMatchingPacking G A i U ∧ IsLoadBalanced K (reservoirLoad U R) ∧
      totalLoad (reservoirLoad U R) ≤ packingTotalBound (Fintype.card V) a c K i := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨⊥, IsMatchingPacking.nil, ?_, ?_⟩
      · intro v
        simp [reservoirLoad]
      · simp [totalLoad, reservoirLoad, packingTotalBound]
    | succ i ih =>
      intro hi
      have him : i < m := by omega
      obtain ⟨U, hpack, hbalanced, htotal⟩ := ih (by omega)
      let L := packingLoadBound (Fintype.card V) a c K i
      have hL : L ≤ packingLoadBound (Fintype.card V) a c K m :=
        packingLoadBound_monotone _ a c K him.le
      have hload : ∀ v, reservoirLoad U R v ≤ L :=
        hbalanced.le_packingLoadBound _ a c K i hn htotal
      obtain ⟨hUlo, hUhi⟩ := hpack.degree_bounds m a him.le habs
      have hri' : r + i + 3 * a ≤ Fintype.card V := by omega
      have hsize' : Fintype.card V ≤ c * (Fintype.card V - r - i - 3 * a + 1) :=
        hsize.trans (Nat.mul_le_mul_left c (by omega))
      have hb' : b ≤ Fintype.card V - r - i - 3 * a := by omega
      have hmargin' : 2 * q + 2 * b + 7 * (c * (5 * a + L + 1)) + 2 * a + L + 1 ≤ r := by
        have hmul := Nat.mul_le_mul_left (7 * c) hL
        nlinarith only [hmargin, hmul, hL]
      have hcut' : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
          q * (L + 1) < (R.between (X : Set V) (Y : Set V)).edgeSet.ncard := by
        intro X Y hXY hX hY
        exact (Nat.mul_le_mul_left q (Nat.add_le_add_right hL 1)).trans_lt (hcut X Y hXY hX hY)
      obtain ⟨N, hN, hNA, hdis, hbal, hsum⟩ := exists_balanced_matching_packing_round
        G U R hRG hpack.used_le (A i) (heven i him) a r i L c q K b
        hn (hsmall i him) hri' hsize' hbad hb' hmargin' hG hRlo hRhi hUlo hUhi hload hbalanced hcut'
      refine ⟨U ⊔ N.spanningCoe, hpack.snoc N hN hNA hdis, hbal, ?_⟩
      rw [packingTotalBound_succ]
      exact hsum.trans (Nat.add_le_add_right htotal _)
  obtain ⟨U, hpack, _, _⟩ := aux m le_rfl
  obtain ⟨M, hM, hp⟩ := hpack.exists_family
  exact ⟨M, fun i ↦ ⟨(hM i).1, (hM i).2.1⟩, hp⟩
end Erdos19
end

section
namespace Erdos19
theorem packing_parameter_margins (n k m a L : ℕ) (hk : 8 ≤ k)
    (hn : 10000 * k * k ≤ n)
    (hm : k * m + 4 * n ≤ k * n)
    (ha : 10000 * k * k * a ≤ n) (hL : 10000 * k * k * L ≤ n) :
    let r := n / k + 1
    let q := n / (100 * k) + 1
    let b := n / (1000 * k * k)
    r + m + 3 * a ≤ n ∧
    n ≤ k * (n - r - m - 3 * a + 1) ∧
    n ≤ (1000 * k * k) * (b + 1) ∧
    b ≤ n - r - m - 3 * a ∧
    2 * q + 2 * b + 7 * (k * (5 * a + L + 1)) + 2 * a + L + 1 ≤ r ∧
    2 * k * (L + 1) ≤ q := by
  dsimp only
  let r := n / k + 1
  let q := n / (100 * k) + 1
  let b := n / (1000 * k * k)
  have hkpos : 0 < k := by omega
  have hk100 : 100 * k ≤ n := by
    have hc : 100 * k ≤ 10000 * k * k := by nlinarith
    exact hc.trans hn
  have hkr : k * r ≤ n + k := by
    have hd := Nat.div_mul_le_self n k
    dsimp only [r]
    nlinarith only [hd]
  have hrk : n ≤ k * r := by
    have hd := Nat.lt_mul_div_succ n hkpos
    exact hd.le
  have hqa : 100 * k * q ≤ n + 100 * k := by
    have hd := Nat.div_mul_le_self n (100 * k)
    dsimp only [q]
    nlinarith only [hd]
  have hqlo : n < 100 * k * q := Nat.lt_mul_div_succ n (by positivity)
  have hba : (1000 * k * k) * b ≤ n := by
    dsimp only [b]
    nlinarith only [Nat.div_mul_le_self n (1000 * k * k)]
  have hbad : n ≤ (1000 * k * k) * (b + 1) :=
    (Nat.lt_mul_div_succ n (by positivity)).le
  have hka : 3 * k * a ≤ n := by
    have hc : 3 * k ≤ 10000 * k * k := by nlinarith
    exact (Nat.mul_le_mul_right a hc).trans ha
  have hkn : k ≤ n := by omega
  have htotal : k * (r + m + 3 * a) + n ≤ k * n := by
    nlinarith only [hkr, hm, hka, hkn]
  have hri : r + m + 3 * a ≤ n := by
    have hm' : k * (r + m + 3 * a) ≤ k * n := by omega
    exact Nat.le_of_mul_le_mul_left hm' hkpos
  have hsub : n - r - m - 3 * a + r + m + 3 * a = n := by omega
  have hsize : n ≤ k * (n - r - m - 3 * a) := by
    have heq := congrArg (fun x ↦ k * x) hsub
    nlinarith only [htotal, heq]
  have hbk : k * b ≤ n := by
    have hc : k ≤ 1000 * k * k := by nlinarith
    exact (Nat.mul_le_mul_right b hc).trans hba
  have hb : b ≤ n - r - m - 3 * a :=
    Nat.le_of_mul_le_mul_left (hbk.trans hsize) hkpos
  have hqsmall : 8 * k * q ≤ n := by nlinarith only [hqa, hk100]
  have hbsmall : 8 * k * b ≤ n := by
    have hc : 8 * k ≤ 1000 * k * k := by nlinarith
    exact (Nat.mul_le_mul_right b hc).trans hba
  have hrepair : 28 * k * k * (5 * a + L + 1) ≤ n := by
    nlinarith only [ha, hL, hn]
  have herror' : 4 * k * k * (2 * a + L + 1) ≤ n := by
    nlinarith only [ha, hL, hn]
  have herror : 4 * k * (2 * a + L + 1) ≤ n := by
    have hc : 4 * k ≤ 4 * k * k := by nlinarith
    exact (Nat.mul_le_mul_right (2 * a + L + 1) hc).trans herror'
  have hmargin : 2 * q + 2 * b + 7 * (k * (5 * a + L + 1)) + 2 * a + L + 1 ≤ r := by
    have hmul : k * (2 * q + 2 * b + 7 * (k * (5 * a + L + 1)) + 2 * a + L + 1) ≤ k * r := by
      nlinarith only [hqsmall, hbsmall, hrepair, herror, hrk]
    exact Nat.le_of_mul_le_mul_left hmul hkpos
  have hcut' : 200 * k * k * (L + 1) ≤ n := by nlinarith only [hL, hn]
  have hcut : 2 * k * (L + 1) ≤ q := by
    have hmul : (100 * k) * (2 * k * (L + 1)) ≤ (100 * k) * q := by
      nlinarith only [hcut', hqlo]
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  exact ⟨hri, hsize.trans (Nat.mul_le_mul_left k (Nat.le_succ _)), hbad, hb, hmargin, hcut⟩
end Erdos19
end

section
namespace Erdos19
open Finset
theorem uniform_abs_deviation_cardRatio_le
    {K : Type*} [Fintype K] [Nonempty K]
    (n : ℕ) (hn : 0 < n) (F : (Fin n → K) → ℝ)
    (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (hLip : RealCoordinateLipschitzFin F c) :
    (({z : Fin n → K | t ≤ |F z - finiteAverage F|} : Set (Fin n → K)).ncard : ℝ) /
        Fintype.card (Fin n → K) ≤ 2 * Real.exp (-t ^ 2 / (2 * n * c ^ 2)) := by
  classical
  let L := finiteLowerTail F t
  let U := finiteLowerTail (fun z ↦ -F z) t
  let p := Real.exp (-t ^ 2 / (2 * n * c ^ 2))
  let q : ℝ := Fintype.card (Fin n → K)
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos
  have hneg : RealCoordinateLipschitzFin (fun z ↦ -F z) c := by
    intro x y i hxy
    simpa only [neg_sub_neg, abs_sub_comm] using hLip x y i hxy
  have hL : (L.card : ℝ) ≤ p * q :=
    (div_le_iff₀ hq).mp (finite_boundedDifferences_lowerTail n F hc ht hn hLip)
  have hU : (U.card : ℝ) ≤ p * q :=
    (div_le_iff₀ hq).mp (finite_boundedDifferences_lowerTail n (fun z ↦ -F z) hc ht hn hneg)
  have hsub : {z : Fin n → K | t ≤ |F z - finiteAverage F|} ⊆
      (L : Set (Fin n → K)) ∪ (U : Set (Fin n → K)) := by
    intro z hz
    change t ≤ |F z - finiteAverage F| at hz
    rcases le_abs.mp hz with hz | hz
    · right
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simpa only [finiteAverage_neg, sub_neg_eq_add, sub_eq_add_neg, add_comm, neg_neg] using hz
    · left
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      linarith
  have hcard : ({z : Fin n → K | t ≤ |F z - finiteAverage F|} : Set (Fin n → K)).ncard ≤
      L.card + U.card := by
    exact (Set.ncard_le_ncard hsub).trans (by
      simpa only [Set.ncard_coe_finset] using
        Set.ncard_union_le (L : Set (Fin n → K)) (U : Set (Fin n → K)))
  apply (div_le_iff₀ hq).2
  have hcardR : (({z : Fin n → K | t ≤ |F z - finiteAverage F|} : Set (Fin n → K)).ncard : ℝ) ≤
      L.card + U.card := by exact_mod_cast hcard
  change _ ≤ (2 * p) * q
  linarith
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
namespace Erdos19
open Finset
theorem uniform_abs_deviation_cardRatio_le_fintype
    {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K]
    (hn : 0 < Fintype.card V) (F : (V → K) → ℝ)
    (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (hLip : ∀ x y : V → K, ∀ i : V, (∀ j, j ≠ i → x j = y j) →
      |F x - F y| ≤ c) :
    (({z : V → K | t ≤ |F z - finiteAverage F|} : Set (V → K)).ncard : ℝ) /
        Fintype.card (V → K) ≤
      2 * Real.exp (-t ^ 2 / (2 * Fintype.card V * c ^ 2)) := by
  classical
  let E := Fintype.equivFin V
  let A : (Fin (Fintype.card V) → K) ≃ (V → K) :=
    Equiv.arrowCongr E.symm (Equiv.refl K)
  have hlocal : RealCoordinateLipschitzFin (fun z ↦ F (A z)) c := by
    intro x y i hxy
    apply hLip (A x) (A y) (E.symm i)
    intro j hji
    change x (E j) = y (E j)
    apply hxy
    intro heq
    apply hji
    apply E.injective
    simpa only [E.apply_symm_apply] using heq
  have htail := uniform_abs_deviation_cardRatio_le (Fintype.card V) hn
    (fun z ↦ F (A z)) c t hc ht hlocal
  rw [finiteAverage_comp_equiv A F] at htail
  have hcard := ncard_setOf_comp_equiv A (fun z ↦ t ≤ |F z - finiteAverage F|)
  rw [hcard, Fintype.card_congr A] at htail
  exact htail
theorem uniformBinCount_restrict {V K : Type*} [Finite V]
    [DecidableEq K] (S : Finset V) (a : K) (z : V → K) :
    uniformBinCount S a z = uniformBinCount (univ : Finset S) a (fun x ↦ z x.1) := by
  classical
  let := Fintype.ofFinite V
  change (∑ v ∈ S, if z v = a then (1 : ℝ) else 0) =
    ∑ v : S, if z v.1 = a then (1 : ℝ) else 0
  exact Finset.sum_subtype S (fun _ ↦ Iff.rfl) _
theorem bin_count_deviation_cardRatio_le
    {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K]
    [DecidableEq K] (S : Finset V) (hS : S.Nonempty) (a : K)
    (t : ℝ) (ht : 0 ≤ t) :
    (({z : V → K | t ≤ |uniformBinCount S a z - (S.card : ℝ) / Fintype.card K|} :
      Set (V → K)).ncard : ℝ) / Fintype.card (V → K) ≤
        2 * Real.exp (-t ^ 2 / (2 * S.card)) := by
  classical
  let P : (S → K) → Prop := fun z ↦
    t ≤ |uniformBinCount univ a z - (S.card : ℝ) / Fintype.card K|
  have hratio := eventRatio_eq_of_restriction S P
    {z : V → K | t ≤ |uniformBinCount S a z - (S.card : ℝ) / Fintype.card K|}
    (fun z ↦ by
      change (t ≤ |uniformBinCount S a z - (S.card : ℝ) / Fintype.card K|) ↔ _
      rw [uniformBinCount_restrict S a z])
  rw [hratio]
  have hn : 0 < Fintype.card S := by simpa only [Fintype.card_coe] using card_pos.mpr hS
  have htail := uniform_abs_deviation_cardRatio_le_fintype hn
    (uniformBinCount (univ : Finset S) a) 1 t (by norm_num) ht
    (uniformBinCount_coordinate_bound _ _)
  simpa only [P, finiteAverage_uniformBinCount, card_univ, Fintype.card_coe,
    one_pow, mul_one] using htail
end Erdos19
end

section
namespace Erdos19
open Finset
theorem bin_count_deviation_cardRatio_le_of_card_le
    {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K]
    [DecidableEq K] (S : Finset V) (a : K) (t L : ℝ)
    (ht : 0 < t) (hL : 0 < L) (hsize : (S.card : ℝ) ≤ L) :
    (({z : V → K | t ≤ |uniformBinCount S a z - (S.card : ℝ) / Fintype.card K|} :
      Set (V → K)).ncard : ℝ) / Fintype.card (V → K) ≤
        2 * Real.exp (-t ^ 2 / (2 * L)) := by
  classical
  by_cases hS : S.Nonempty
  · apply (bin_count_deviation_cardRatio_le S hS a t ht.le).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply Real.exp_le_exp.mpr
    have hSpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm := mul_le_mul_of_nonneg_left hsize (sq_nonneg t)
    nlinarith only [hm]
  · have hSempty : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    have hbad : {z : V → K | t ≤ |uniformBinCount S a z -
        (S.card : ℝ) / Fintype.card K|} = ∅ := by
      ext z
      simp only [hSempty, uniformBinCount, sum_empty, card_empty, Nat.cast_zero,
        zero_div, sub_self, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      exact not_le.mpr ht
    rw [hbad, Set.ncard_empty, Nat.cast_zero, zero_div]
    positivity
theorem exists_uniform_bin_sample_close
    {V K I : Type*} [Finite V] [Fintype K] [Nonempty K]
    [DecidableEq K] [Fintype I] (S : I → Finset V) (a : K)
    (t L : I → ℝ) (ht : ∀ i, 0 < t i) (hL : ∀ i, 0 < L i)
    (hsize : ∀ i, ((S i).card : ℝ) ≤ L i)
    (hprob : (∑ i, 2 * Real.exp (-(t i) ^ 2 / (2 * L i))) < 1) :
    ∃ z : V → K, ∀ i,
      |uniformBinCount (S i) a z - ((S i).card : ℝ) / Fintype.card K| < t i := by
  classical
  let := Fintype.ofFinite V
  let bad : I → Set (V → K) := fun i ↦
    {z | t i ≤ |uniformBinCount (S i) a z - ((S i).card : ℝ) / Fintype.card K|}
  let q : ℝ := Fintype.card (V → K)
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos
  have hbad : ∀ i, ((bad i).ncard : ℝ) ≤
      (2 * Real.exp (-(t i) ^ 2 / (2 * L i))) * q := by
    intro i
    exact (div_le_iff₀ hq).mp
      (bin_count_deviation_cardRatio_le_of_card_le (S i) a (t i) (L i)
        (ht i) (hL i) (hsize i))
  have hsum : (∑ i, ((bad i).ncard : ℝ)) < q := by
    calc
      (∑ i, ((bad i).ncard : ℝ)) ≤
          ∑ i, (2 * Real.exp (-(t i) ^ 2 / (2 * L i))) * q :=
        sum_le_sum (fun i _ ↦ hbad i)
      _ = (∑ i, 2 * Real.exp (-(t i) ^ 2 / (2 * L i))) * q := (sum_mul _ _ _).symm
      _ < q := by simpa only [one_mul] using mul_lt_mul_of_pos_right hprob hq
  have hcount : (∑ i, (bad i).ncard) < Fintype.card (V → K) := by
    dsimp only [q] at hsum
    exact_mod_cast hsum
  obtain ⟨z, hz⟩ := exists_avoiding_of_sum_ncard_lt_card bad hcount
  exact ⟨z, fun i ↦ lt_of_not_ge (hz i)⟩
theorem exists_subset_with_simultaneous_counts
    {V K I : Type*} [Finite V] [DecidableEq V] [Fintype K] [Nonempty K]
    [Fintype I] (U : Finset V) (S : I → Finset V)
    (hSU : ∀ i, S i ⊆ U) (a : K) (t L : I → ℝ)
    (ht : ∀ i, 0 < t i) (hL : ∀ i, 0 < L i)
    (hsize : ∀ i, ((S i).card : ℝ) ≤ L i)
    (hprob : (∑ i, 2 * Real.exp (-(t i) ^ 2 / (2 * L i))) < 1) :
    ∃ R : Finset V, R ⊆ U ∧ ∀ i,
      |((S i ∩ R).card : ℝ) - ((S i).card : ℝ) / Fintype.card K| < t i := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨z, hz⟩ := exists_uniform_bin_sample_close S a t L ht hL hsize hprob
  let R := U.filter fun v ↦ z v = a
  refine ⟨R, filter_subset _ _, ?_⟩
  intro i
  have hinter : S i ∩ R = (S i).filter fun v ↦ z v = a := by
    ext v
    simp only [R, mem_inter, mem_filter]
    constructor
    · exact fun hv ↦ ⟨hv.1, hv.2.2⟩
    · exact fun hv ↦ ⟨hv.1, hSU i hv.1, hv.2⟩
  rw [hinter]
  simpa only [uniformBinCount_eq_card] using hz i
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
theorem exists_exp_tail_mul_polynomial_le_one_of_nonneg
    (c C : ℝ) (r : ℕ) (hc : 0 < c) (_hC : 0 ≤ C) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      2 * Real.exp (-c * (D : ℝ)) * (C * (D : ℝ) ^ r + 1) ≤ 1 :=
  exists_exp_tail_mul_polynomial_le_one c C r hc
def batchColors (theta q : ℝ) (s D : ℕ) : ℕ :=
  ∑ i ∈ range s, ⌊theta * q ^ i * (D : ℝ)⌋₊
lemma sum_range_geometric_eq {q : ℝ} (s : ℕ) (hq : q < 1) :
    ∑ i ∈ range s, q ^ i = (1 - q ^ s) / (1 - q) := by
  rw [geom_sum_eq hq.ne s]
  rw [show q - 1 = -(1 - q) by ring, div_neg]
  ring
lemma sum_range_geometric_le_inv {q : ℝ} (s : ℕ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ i ∈ range s, q ^ i ≤ (1 - q)⁻¹ := by
  simpa [one_div] using
    (geom_sum_Ico_le_of_lt_one (x := q) (m := 0) (n := s) hq0 hq1)
lemma natCast_batchColors_le_geometricSum
    {theta q : ℝ} {s D : ℕ} (htheta : 0 ≤ theta) (hq : 0 ≤ q) :
    (batchColors theta q s D : ℝ) ≤
      theta * (∑ i ∈ range s, q ^ i) * (D : ℝ) := by
  rw [batchColors, Nat.cast_sum]
  calc
    (∑ i ∈ range s, (⌊theta * q ^ i * (D : ℝ)⌋₊ : ℝ)) ≤
        ∑ i ∈ range s, theta * q ^ i * (D : ℝ) := by
      apply sum_le_sum
      intro i hi
      exact Nat.floor_le
        (mul_nonneg (mul_nonneg htheta (pow_nonneg hq i)) (Nat.cast_nonneg D))
    _ = theta * (∑ i ∈ range s, q ^ i) * (D : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
lemma natCast_batchColors_le_div
    {theta q : ℝ} {s D : ℕ} (htheta : 0 ≤ theta) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (batchColors theta q s D : ℝ) ≤ theta / (1 - q) * (D : ℝ) := by
  calc
    (batchColors theta q s D : ℝ) ≤
        theta * (∑ i ∈ range s, q ^ i) * (D : ℝ) :=
      natCast_batchColors_le_geometricSum htheta hq0
    _ ≤ theta * (1 - q)⁻¹ * (D : ℝ) := by
      gcongr
      exact sum_range_geometric_le_inv s hq0 hq1
    _ = theta / (1 - q) * (D : ℝ) := by rw [div_eq_mul_inv]
theorem total_colors_le_of_components
    {theta q gamma sigma rho : ℝ} {k s D : ℕ}
    (htheta : 0 ≤ theta) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrounding : 1 ≤ rho * (D : ℝ))
    (hbudget :
      theta / (1 - q) + (k : ℝ) * (1 + gamma) * q ^ s + rho ≤ 1 + sigma) :
    (batchColors theta q s D : ℝ) +
        (k : ℝ) * (1 + gamma) * q ^ s * (D : ℝ) + 1 ≤
      (1 + sigma) * (D : ℝ) := by
  have hbatch := natCast_batchColors_le_div
    (s := s) (D := D) htheta hq0 hq1
  calc
    (batchColors theta q s D : ℝ) +
          (k : ℝ) * (1 + gamma) * q ^ s * (D : ℝ) + 1 ≤
        theta / (1 - q) * (D : ℝ) +
          (k : ℝ) * (1 + gamma) * q ^ s * (D : ℝ) + rho * (D : ℝ) := by
      gcongr
    _ = (theta / (1 - q) + (k : ℝ) * (1 + gamma) * q ^ s + rho) *
          (D : ℝ) := by ring
    _ ≤ (1 + sigma) * (D : ℝ) :=
      mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg D)
theorem total_colors_le_of_split_components
    {theta q gamma sigma beta delta rho : ℝ} {k s D : ℕ}
    (htheta : 0 ≤ theta) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbatch : theta / (1 - q) ≤ beta)
    (hresidual : (k : ℝ) * (1 + gamma) * q ^ s ≤ delta)
    (hrounding : 1 ≤ rho * (D : ℝ))
    (hbudget : beta + delta + rho ≤ 1 + sigma) :
    (batchColors theta q s D : ℝ) +
        (k : ℝ) * (1 + gamma) * q ^ s * (D : ℝ) + 1 ≤
      (1 + sigma) * (D : ℝ) := by
  apply total_colors_le_of_components htheta hq0 hq1 hrounding
  exact (add_le_add (add_le_add hbatch hresidual) le_rfl).trans hbudget
theorem total_colors_le_of_inverse_rounding
    {theta q gamma sigma : ℝ} {k s D : ℕ}
    (htheta : 0 ≤ theta) (hq0 : 0 ≤ q) (hq1 : q < 1) (hD : 0 < D)
    (hbudget :
      theta / (1 - q) + (k : ℝ) * (1 + gamma) * q ^ s + (D : ℝ)⁻¹ ≤
        1 + sigma) :
    (batchColors theta q s D : ℝ) +
        (k : ℝ) * (1 + gamma) * q ^ s * (D : ℝ) + 1 ≤
      (1 + sigma) * (D : ℝ) := by
  apply total_colors_le_of_components (rho := (D : ℝ)⁻¹) htheta hq0 hq1
  · simp [Nat.cast_ne_zero.mpr hD.ne']
  · exact hbudget
end
end PippengerSpencerParameters
end Erdos76
end

section
namespace Erdos19
theorem exists_linear_quadratic_tail_budget (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 * (n : ℝ) * Real.exp (-c * n) +
        2 * (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) < 1 := by
  obtain ⟨N₀, hN₀⟩ :=
    Erdos76.PippengerSpencerParameters.exists_exp_tail_mul_polynomial_le_one c 2 1 hc
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((2 + c) / c)
  refine ⟨max N₀ (max N₁ 1), ?_⟩
  intro n hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hratio : (2 + c) / c ≤ n := hN₁.trans (by exact_mod_cast
    (le_trans (le_max_left N₁ 1) (le_trans (le_max_right N₀ (max N₁ 1)) hn)))
  have hcn : 2 + c ≤ c * n := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hratio
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have hx := Real.add_one_le_exp (1 : ℝ)
    have he : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [he]
    nlinarith only [hx]
  have h4n : (4 : ℝ) ^ n ≤ Real.exp (2 * n) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 n
    simpa only [← Real.exp_nat_mul, mul_comm] using hp
  have hquad : (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) ≤ Real.exp (-c * n) := by
    calc
      (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) ≤
          Real.exp (2 * n) * Real.exp (-c * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h4n (Real.exp_nonneg _)
      _ = Real.exp (2 * n - c * (n : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-c * n) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_left hcn hnR.le]
  calc
    2 * (n : ℝ) * Real.exp (-c * n) +
        2 * (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) ≤
      2 * (n : ℝ) * Real.exp (-c * n) + 2 * Real.exp (-c * n) := by
        linarith
    _ = 2 * Real.exp (-c * n) * ((n : ℝ) + 1) := by ring
    _ < 2 * Real.exp (-c * n) * (2 * (n : ℝ) + 1) := by
      apply mul_lt_mul_of_pos_left (by linarith)
      positivity
    _ ≤ 1 := by simpa only [pow_one] using hN₀ n ((le_max_left _ _).trans hn)
end Erdos19
end

section
namespace Erdos19
open Finset
theorem eventually_sample_linear_and_quadratic_families
    (k : ℕ) (hk : 0 < k) (eta : ℝ) (heta : 0 < eta) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V I J : Type*) [Fintype V] [DecidableEq V] [Fintype I] [Fintype J],
      Fintype.card I ≤ n → Fintype.card J ≤ 4 ^ n →
      ∀ U : Finset V, ∀ A : I → Finset V, ∀ B : J → Finset V,
      (∀ i, A i ⊆ U) → (∀ j, B j ⊆ U) →
      (∀ i, (A i).card ≤ n) → (∀ j, (B j).card ≤ n ^ 2) →
      ∃ R : Finset V, R ⊆ U ∧
        (∀ i, |((A i ∩ R).card : ℝ) - (A i).card / k| < eta * n) ∧
        (∀ j, |((B j ∩ R).card : ℝ) - (B j).card / k| < eta * (n : ℝ) ^ 2) := by
  classical
  let c := eta ^ 2 / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_linear_quadratic_tail_budget c hc
  refine ⟨max N₀ 1, ?_⟩
  intro n hn V I J _ _ _ _ hI hJ U A B hAU hBU hA hB
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let S : I ⊕ J → Finset V := Sum.elim A B
  let t : I ⊕ J → ℝ := Sum.elim (fun _ ↦ eta * n) (fun _ ↦ eta * (n : ℝ) ^ 2)
  let L : I ⊕ J → ℝ := Sum.elim (fun _ ↦ n) (fun _ ↦ (n : ℝ) ^ 2)
  have hexp₁ : -(eta * (n : ℝ)) ^ 2 / (2 * n) = -c * n := by
    dsimp only [c]
    field_simp
  have hexp₂ : -(eta * (n : ℝ) ^ 2) ^ 2 / (2 * (n : ℝ) ^ 2) =
      -c * (n : ℝ) ^ 2 := by
    dsimp only [c]
    field_simp
  have hprob : (∑ i : I ⊕ J, 2 * Real.exp (-(t i) ^ 2 / (2 * L i))) < 1 := by
    rw [Fintype.sum_sum_type]
    simp only [t, L, Sum.elim_inl, Sum.elim_inr, hexp₁, hexp₂,
      sum_const, card_univ, nsmul_eq_mul]
    have hIR : (Fintype.card I : ℝ) ≤ n := by exact_mod_cast hI
    have hJR : (Fintype.card J : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast hJ
    calc
      (Fintype.card I : ℝ) * (2 * Real.exp (-c * n)) +
          (Fintype.card J : ℝ) * (2 * Real.exp (-c * (n : ℝ) ^ 2)) ≤
        (n : ℝ) * (2 * Real.exp (-c * n)) +
          (4 : ℝ) ^ n * (2 * Real.exp (-c * (n : ℝ) ^ 2)) := by
        exact add_le_add (mul_le_mul_of_nonneg_right hIR (by positivity))
          (mul_le_mul_of_nonneg_right hJR (by positivity))
      _ = 2 * (n : ℝ) * Real.exp (-c * n) +
          2 * (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) := by ring
      _ < 1 := hN₀ n ((le_max_left _ _).trans hn)
  obtain ⟨R, hRU, hR⟩ := exists_subset_with_simultaneous_counts U S
    (by intro i; cases i with | inl i => exact hAU i | inr j => exact hBU j)
    (⟨0, hk⟩ : Fin k) t L
    (by intro i; cases i <;> dsimp only [t, Sum.elim_inl, Sum.elim_inr] <;> positivity)
    (by intro i; cases i <;> dsimp only [L, Sum.elim_inl, Sum.elim_inr] <;> positivity)
    (by
      intro i
      cases i with
      | inl i =>
        dsimp only [S, L, Sum.elim_inl]
        exact_mod_cast hA i
      | inr j =>
        dsimp only [S, L, Sum.elim_inr]
        exact_mod_cast hB j)
    hprob
  refine ⟨R, hRU, ?_, ?_⟩
  · intro i
    simpa only [S, t, Sum.elim_inl, Fintype.card_fin] using hR (Sum.inl i)
  · intro j
    simpa only [S, t, Sum.elim_inr, Fintype.card_fin] using hR (Sum.inr j)
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem eventually_exists_graph_edge_sample (k : ℕ) (hk : 0 < k)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : _root_.SimpleGraph (Fin n),
      ∃ P : Finset (Sym2 (Fin n)), P ⊆ G.edgeFinset ∧
        (∀ v : Fin n, |((G.incidenceFinset v ∩ P).card : ℝ) - (G.degree v : ℝ) / k| <
          eta * n) ∧
        (∀ A B : Finset (Fin n),
          |(((G.between (A : Set (Fin n)) (B : Set (Fin n))).edgeFinset ∩ P).card : ℝ) -
              (G.between (A : Set (Fin n)) (B : Set (Fin n))).edgeFinset.card / k| <
            eta * (n : ℝ) ^ 2) := by
  classical
  obtain ⟨N, hN⟩ := eventually_sample_linear_and_quadratic_families k hk eta heta
  refine ⟨N, ?_⟩
  intro n hn G
  let I := Fin n
  let J := Finset (Fin n) × Finset (Fin n)
  let A : I → Finset (Sym2 (Fin n)) := fun v ↦ G.incidenceFinset v
  let B : J → Finset (Sym2 (Fin n)) := fun p ↦
    (G.between (p.1 : Set (Fin n)) (p.2 : Set (Fin n))).edgeFinset
  have hI : Fintype.card I ≤ n := by simp only [I, Fintype.card_fin, le_refl]
  have hJ : Fintype.card J ≤ 4 ^ n := by
    simp only [J, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    rw [← mul_pow]
    norm_num
  have hA : ∀ i, A i ⊆ G.edgeFinset := fun i ↦ G.incidenceFinset_subset i
  have hB : ∀ p, B p ⊆ G.edgeFinset := fun p ↦ edgeFinset_mono between_le
  have hAsize : ∀ i, (A i).card ≤ n := by
    intro i
    dsimp only [A]
    rw [card_incidenceFinset_eq_degree]
    simpa only [Fintype.card_fin] using (G.degree_lt_card_verts i).le
  have hBsize : ∀ p, (B p).card ≤ n ^ 2 := by
    intro p
    exact ((G.between (p.1 : Set (Fin n)) (p.2 : Set (Fin
      n))).card_edgeFinset_le_card_choose_two).trans
      (by simpa only [Fintype.card_fin] using Nat.choose_le_pow n 2)
  obtain ⟨P, hP, hPA, hPB⟩ := hN n hn (Sym2 (Fin n)) I J hI hJ
    G.edgeFinset A B hA hB hAsize hBsize
  refine ⟨P, hP, ?_, ?_⟩
  · intro v
    simpa only [A, card_incidenceFinset_eq_degree] using hPA v
  · intro S T
    exact hPB (S, T)
end Erdos19
end

section
namespace Erdos19
open Finset
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem between_degree_eq_card_filter (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) {v : V} (hv : v ∈ A) :
    (G.between (A : Set V) (B : Set V)).degree v = (B.filter (G.Adj v)).card := by
  classical
  have hvB : v ∉ B := fun hvB ↦ disjoint_left.mp hAB hv hvB
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [mem_neighborFinset, between_adj, mem_coe, mem_filter, hv, hvB,
    true_and, false_and, or_false, and_comm]
theorem cut_card_add_degree_deficit_ge (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (D : ℝ)
    (hD : ∀ v ∈ A, (Fintype.card V : ℝ) - G.degree v ≤ D) :
    (A.card : ℝ) * B.card ≤
      (G.between (A : Set V) (B : Set V)).edgeFinset.card + A.card * D := by
  classical
  let C := G.between (A : Set V) (B : Set V)
  have hper : ∀ v ∈ A, (B.card : ℝ) ≤ C.degree v + D := by
    intro v hv
    have hpart : (B.filter (G.Adj v)).card +
        (B.filter fun w ↦ ¬G.Adj v w).card = B.card := card_filter_add_card_filter_not _
    have hfull : G.degree v + (univ.filter fun w ↦ ¬G.Adj v w).card = Fintype.card V := by
      have h := @card_filter_add_card_filter_not V univ (G.Adj v) _ _
      simpa only [← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree, card_univ] using h
    have hneg : (B.filter fun w ↦ ¬G.Adj v w).card ≤
        (univ.filter fun w ↦ ¬G.Adj v w).card :=
      card_le_card (filter_subset_filter _ (subset_univ B))
    have hpartR : ((B.filter (G.Adj v)).card : ℝ) +
        (B.filter fun w ↦ ¬G.Adj v w).card = B.card := by exact_mod_cast hpart
    have hfullR : (G.degree v : ℝ) +
        (univ.filter fun w ↦ ¬G.Adj v w).card = Fintype.card V := by exact_mod_cast hfull
    have hnegR : ((B.filter fun w ↦ ¬G.Adj v w).card : ℝ) ≤
        (univ.filter fun w ↦ ¬G.Adj v w).card := by exact_mod_cast hneg
    have hC : C.degree v = (B.filter (G.Adj v)).card :=
      between_degree_eq_card_filter G A B hAB hv
    rw [hC]
    linarith [hD v hv]
  have hsum := sum_le_sum hper
  have hcut : (∑ v ∈ A, C.degree v) = C.edgeFinset.card :=
    C.isBipartiteWith_sum_degrees_eq_card_edges
      (G.between_isBipartiteWith (Finset.disjoint_coe.mpr hAB))
  have hcutR : (∑ v ∈ A, (C.degree v : ℝ)) = C.edgeFinset.card := by exact_mod_cast hcut
  simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, hcutR] using hsum
theorem cut_card_lower_of_min_degree (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (delta : ℝ)
    (hdegree : ∀ v, (1 - delta) * Fintype.card V ≤ (G.degree v : ℝ)) :
    (A.card : ℝ) * B.card ≤
      (G.between (A : Set V) (B : Set V)).edgeFinset.card +
        A.card * (delta * Fintype.card V) := by
  apply cut_card_add_degree_deficit_ge G A B hAB
  intro v _
  linarith [hdegree v]
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem eventually_exists_dense_graph_reservoir (k : ℕ) (hk : 0 < k)
    (alpha epsilon : ℝ) (halpha : 0 < alpha) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∃ P : Finset (Sym2 (Fin n)), P ⊆ G.edgeFinset ∧
        (∀ v : Fin n, |((G.incidenceFinset v ∩ P).card : ℝ) - (n : ℝ) / k| <
          epsilon * n) ∧
        (∀ A B : Finset (Fin n), Disjoint A B →
          alpha * n ≤ (A.card : ℝ) → alpha * n ≤ (B.card : ℝ) →
          (A.card : ℝ) * B.card / (2 * k) <
            ((G.between (A : Set (Fin n)) (B : Set (Fin n))).edgeFinset ∩ P).card) := by
  classical
  let delta := min (epsilon / 4) (alpha / 4)
  let eta := min (epsilon / 4) (alpha ^ 2 / (4 * k))
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have heta : 0 < eta := by dsimp only [eta]; positivity
  obtain ⟨N₀, hN₀⟩ := eventually_exists_graph_edge_sample k hk eta heta
  refine ⟨delta, hdelta, max N₀ 1, ?_⟩
  intro n hn G hdegree
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  obtain ⟨P, hP, hdegrees, hcuts⟩ := hN₀ n ((le_max_left _ _).trans hn) G
  refine ⟨P, hP, ?_, ?_⟩
  · intro v
    have hdle : (G.degree v : ℝ) ≤ n := by
      exact_mod_cast (by simpa only [Fintype.card_fin] using (G.degree_lt_card_verts v).le)
    have hdef : (n : ℝ) - G.degree v ≤ delta * n := by linarith [hdegree v]
    have hdist : |(G.degree v : ℝ) / k - (n : ℝ) / k| ≤ delta * n := by
      rw [← sub_div, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdle) hkR.le)]
      calc
        -(((G.degree v : ℝ) - n) / k) = ((n : ℝ) - G.degree v) / k := by ring
        _ ≤ delta * n / k := div_le_div_of_nonneg_right hdef hkR.le
        _ ≤ delta * n := div_le_self (by positivity) hkOne
    have hslack : eta * n + delta * n ≤ epsilon * n := by
      have hη : eta ≤ epsilon / 4 := min_le_left _ _
      have hδ : delta ≤ epsilon / 4 := min_le_left _ _
      have he := mul_le_mul_of_nonneg_right hη hnR.le
      have hd := mul_le_mul_of_nonneg_right hδ hnR.le
      nlinarith only [he, hd, mul_nonneg hepsilon.le hnR.le]
    exact ((abs_sub_le _ ((G.degree v : ℝ) / k) ((n : ℝ) / k)).trans_lt
      (add_lt_add_of_lt_of_le (hdegrees v) hdist)).trans_le hslack
  · intro A B hAB hA hB
    let a : ℝ := A.card
    let b : ℝ := B.card
    let g : ℝ := (G.between (A : Set (Fin n)) (B : Set (Fin n))).edgeFinset.card
    let p : ℝ := ((G.between (A : Set (Fin n)) (B : Set (Fin n))).edgeFinset ∩ P).card
    have hcut : a * b ≤ g + a * (delta * n) := by
      simpa only [Fintype.card_fin] using cut_card_lower_of_min_degree G A B hAB delta
        (fun v ↦ by simpa only [Fintype.card_fin] using hdegree v)
    have hδ : 4 * delta ≤ alpha := by
      have hd : delta ≤ alpha / 4 := min_le_right _ _
      linarith
    have hδn : 4 * delta * n ≤ b := by
      have hd := mul_le_mul_of_nonneg_right hδ hnR.le
      dsimp only [b]
      nlinarith only [hd, hB]
    have hδa := mul_le_mul_of_nonneg_left hδn (show 0 ≤ a by positivity)
    have hthree : 3 * (a * b) ≤ 4 * g := by
      nlinarith only [hcut, hδa]
    have hη : eta * (4 * k) ≤ alpha ^ 2 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * k)).mp (min_le_right _ _)
    have hηn := mul_le_mul_of_nonneg_right hη (sq_nonneg (n : ℝ))
    have hab : alpha ^ 2 * (n : ℝ) ^ 2 ≤ a * b := by
      have hm := mul_le_mul hA hB (by positivity : 0 ≤ alpha * n)
        (by positivity : (0 : ℝ) ≤ A.card)
      nlinarith only [hm]
    have herror : 4 * k * eta * (n : ℝ) ^ 2 ≤ a * b := by
      nlinarith only [hηn, hab]
    have hsample : g / k < p + eta * (n : ℝ) ^ 2 := by
      have hlow := (abs_lt.mp (hcuts A B)).1
      change -(eta * (n : ℝ) ^ 2) < p - g / k at hlow
      linarith
    have hsample' : g < (p + eta * (n : ℝ) ^ 2) * k := (div_lt_iff₀ hkR).mp hsample
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * k)).2
    change a * b < p * (2 * k)
    nlinarith only [hthree, herror, hsample']
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem exists_graph_realizing_edge_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) (P : Finset (Sym2 V)) (hP : P ⊆ G.edgeFinset) :
    ∃ R : _root_.SimpleGraph V, R ≤ G ∧
      (∀ v, R.degree v = (G.incidenceFinset v ∩ P).card) ∧
      (∀ X Y : Finset V, (R.between (X : Set V) (Y : Set V)).edgeFinset.card =
        ((G.between (X : Set V) (Y : Set V)).edgeFinset ∩ P).card) := by
  classical
  let R := fromEdgeSet (P : Set (Sym2 V))
  let : DecidableRel R.Adj := fun x y ↦ Classical.propDecidable (R.Adj x y)
  have hRG : R ≤ G := by
    intro x y hxy
    have he := hP hxy.1
    simpa only [mem_edgeFinset, mem_edgeSet] using he
  have hRP : R.edgeFinset = P := by
    ext e
    induction e using Sym2.inductionOn with
    | hf x y =>
      simp only [mem_edgeFinset, mem_edgeSet]
      constructor
      · exact And.left
      · intro h
        have hadj : G.Adj x y := by simpa only [mem_edgeFinset, mem_edgeSet] using hP h
        exact ⟨h, hadj.ne⟩
  refine ⟨R, hRG, ?_, ?_⟩
  · intro v
    rw [← card_incidenceFinset_eq_degree]
    congr 1
    rw [incidenceFinset_eq_filter, incidenceFinset_eq_filter, hRP]
    ext e
    simp only [mem_filter, mem_inter]
    constructor
    · intro h
      exact ⟨⟨hP h.1, h.2⟩, h.1⟩
    · intro h
      exact ⟨h.2, h.1.2⟩
  · intro X Y
    have heq : R.between (X : Set V) (Y : Set V) =
        G.between (X : Set V) (Y : Set V) ⊓ R := by
      ext x y
      constructor
      · intro h
        exact ⟨⟨hRG h.1, h.2⟩, h.1⟩
      · intro h
        exact ⟨h.2, h.1.2⟩
    congr 1
    apply Finset.coe_injective
    simp only [coe_edgeFinset, coe_inter]
    rw [heq, edgeSet_inf]
    have hRPset : R.edgeSet = (P : Set (Sym2 V)) := by rw [← coe_edgeFinset, hRP]
    rw [hRPset]
theorem eventually_exists_reservoir_graph (k : ℕ) (hk : 0 < k)
    (alpha epsilon : ℝ) (halpha : 0 < alpha) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∃ R : _root_.SimpleGraph (Fin n), R ≤ G ∧
        (∀ v, |(R.degree v : ℝ) - (n : ℝ) / k| < epsilon * n) ∧
        (∀ X Y : Finset (Fin n), Disjoint X Y →
          alpha * n ≤ (X.card : ℝ) → alpha * n ≤ (Y.card : ℝ) →
          (X.card : ℝ) * Y.card / (2 * k) <
            (R.between (X : Set (Fin n)) (Y : Set (Fin n))).edgeSet.ncard) := by
  obtain ⟨delta, hd, N, hN⟩ :=
    eventually_exists_dense_graph_reservoir k hk alpha epsilon halpha hepsilon
  refine ⟨delta, hd, N, ?_⟩
  intro n hn G hG
  obtain ⟨P, hP, hdegrees, hcuts⟩ := hN n hn G hG
  obtain ⟨R, hRG, hdR, hcR⟩ := exists_graph_realizing_edge_subset G P hP
  refine ⟨R, hRG, ?_, ?_⟩
  · intro v
    rw [hdR]
    exact hdegrees v
  · intro X Y hXY hX hY
    have h := hcuts X Y hXY hX hY
    rw [← hcR] at h
    simpa only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using h
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem eventually_prescribed_matching_packing (k : ℕ) (hk : 8 ≤ k) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∀ m : ℕ, k * m + 4 * n ≤ k * n → ∀ A : ℕ → Set (Fin n),
      (∀ i < m, Even (A i).ncard) →
      (∀ i < m, ((A i)ᶜ.ncard : ℝ) ≤ delta * n) →
      (∀ v, ((∑ i ∈ range m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤ delta * n) →
      ∃ M : Fin m → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts = A i) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) := by
  classical
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  let K := 1000 * k * k
  let B := 10000 * k * k
  obtain ⟨epsilon, hepsilon, N₁, hN₁⟩ :=
    eventually_packing_load_small k K B (by dsimp [B]; positivity)
  let alpha : ℝ := 1 / (100 * k)
  have halpha : 0 < alpha := by dsimp [alpha]; positivity
  obtain ⟨deltaR, hdeltaR, N₂, hN₂⟩ := eventually_exists_reservoir_graph k hkpos
    alpha (epsilon / 2) halpha (by positivity)
  let delta := min deltaR epsilon
  have hdelta : 0 < delta := lt_min hdeltaR hepsilon
  refine ⟨delta, hdelta, max (max N₁ N₂) B, ?_⟩
  intro n hn G hG m hm A heven hsmall habs
  have hn₁ : N₁ ≤ n := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn
  have hn₂ : N₂ ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn
  have hnB : B ≤ n := (le_max_right _ _).trans hn
  have hnpos : 0 < n := lt_of_lt_of_le (by dsimp [B]; positivity) hnB
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hmlen : m ≤ n := by
    have hmul : k * m ≤ k * n := by omega
    exact Nat.le_of_mul_le_mul_left hmul hkpos
  have hdeltaE : delta ≤ epsilon := min_le_right _ _
  have hdeltaR' : delta ≤ deltaR := min_le_left _ _
  have hdeltaEn := mul_le_mul_of_nonneg_right hdeltaE hnR.le
  have hdeltaRn := mul_le_mul_of_nonneg_right hdeltaR' hnR.le
  obtain ⟨R, hRG, hdegrees, hcuts⟩ := hN₂ n hn₂ G (fun v ↦ by
    have hv := hG v
    nlinarith only [hv, hdeltaRn])
  let a := ⌈epsilon * n⌉₊ + 1
  let r := n / k + 1
  let q := n / (100 * k) + 1
  let b := n / K
  let L := packingLoadBound n a k K m
  have halo : epsilon * n + 1 ≤ (a : ℝ) := by
    have h := Nat.le_ceil (epsilon * n)
    dsimp only [a]
    push_cast
    linarith only [h]
  have hahi : (a : ℝ) ≤ epsilon * n + 2 := by
    have h := Nat.ceil_lt_add_one (mul_nonneg hepsilon.le hnR.le)
    dsimp only [a]
    push_cast
    linarith only [h]
  obtain ⟨ha, hL⟩ := hN₁ n hn₁ a hahi m hmlen
  obtain ⟨hri, hsize, hbad, hb, hmargin, hcutmargin⟩ :=
    packing_parameter_margins n k m a L hk hnB hm ha hL
  have hrlo : (n : ℝ) / k ≤ r := by
    apply (div_le_iff₀ hkR).mpr
    have h := (Nat.lt_mul_div_succ n hkpos).le
    have h' : (n : ℝ) ≤ (k : ℝ) * r := by exact_mod_cast h
    nlinarith only [h']
  have hrhi : (r : ℝ) ≤ (n : ℝ) / k + 1 := by
    have h : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
    dsimp only [r]
    push_cast
    linarith only [h]
  have hqlo : alpha * n ≤ (q : ℝ) := by
    have h : (n : ℝ) ≤ (100 * k : ℝ) * q := by
      exact_mod_cast (Nat.lt_mul_div_succ n (show 0 < 100 * k by positivity)).le
    have h' : (n : ℝ) / (100 * k) ≤ q := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [h])
    calc
      alpha * n = (n : ℝ) / (100 * k) := by dsimp only [alpha]; ring
      _ ≤ q := h'
  have hsmallNat : ∀ i < m, (A i)ᶜ.ncard ≤ a := by
    intro i hi
    have h := (hsmall i hi).trans hdeltaEn
    have h' : ((A i)ᶜ.ncard : ℝ) ≤ a := by linarith only [h, halo]
    exact_mod_cast h'
  have habsNat : ∀ v, ∑ i ∈ range m, (if v ∈ A i then 0 else 1) ≤ a := by
    intro v
    have h := (habs v).trans hdeltaEn
    have h' : ((∑ i ∈ range m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤ a := by
      linarith only [h, halo]
    exact_mod_cast h'
  have hGnat : ∀ v, n ≤ (G.neighborSet v).ncard + a := by
    intro v
    have hv := hG v
    have h' : (n : ℝ) ≤ G.degree v + a := by nlinarith only [hv, halo, hdeltaEn]
    have h'' : n ≤ G.degree v + a := by exact_mod_cast h'
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using h''
  have hRlo : ∀ v, r ≤ (R.neighborSet v).ncard + a := by
    intro v
    have hv := (abs_lt.mp (hdegrees v)).1
    have h' : (r : ℝ) ≤ R.degree v + a := by
      nlinarith only [hv, hrhi, halo, mul_nonneg hepsilon.le hnR.le]
    have h'' : r ≤ R.degree v + a := by exact_mod_cast h'
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using h''
  have hRhi : ∀ v, (R.neighborSet v).ncard ≤ r + a := by
    intro v
    have hv := (abs_lt.mp (hdegrees v)).2
    have h' : (R.degree v : ℝ) ≤ r + a := by
      nlinarith only [hv, hrlo, halo, mul_nonneg hepsilon.le hnR.le]
    have h'' : R.degree v ≤ r + a := by exact_mod_cast h'
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using h''
  have hcut : ∀ X Y : Finset (Fin n), Disjoint X Y → X.card = q → Y.card = q →
      q * (L + 1) < (R.between (X : Set (Fin n)) (Y : Set (Fin n))).edgeSet.ncard := by
    intro X Y hXY hX hY
    have h := hcuts X Y hXY (by simpa only [hX] using hqlo) (by simpa only [hY] using hqlo)
    rw [hX, hY] at h
    have hmarginR : (2 * k : ℝ) * (L + 1) ≤ q := by exact_mod_cast hcutmargin
    have hprod := mul_le_mul_of_nonneg_left hmarginR (show (0 : ℝ) ≤ q by positivity)
    have hle : (q : ℝ) * (L + 1) ≤ (q : ℝ) * q / (2 * k) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hprod]
    exact_mod_cast hle.trans_lt h
  apply exists_prescribed_matching_packing G R hRG A m a r k q K b
    (by simpa only [Fintype.card_fin] using hnpos)
    heven hsmallNat habsNat
    (by simpa only [Fintype.card_fin] using hri)
    (by simpa only [Fintype.card_fin] using hsize)
    (by simpa only [Fintype.card_fin] using hbad)
    (by simpa only [Fintype.card_fin] using hb)
    (by simpa only [Fintype.card_fin] using hmargin)
    (by simpa only [Fintype.card_fin] using hGnat) hRlo hRhi
    (by simpa only [Fintype.card_fin] using hcut)
theorem eventually_prescribed_matching_packing_with_slack (zeta : ℝ) (hzeta : 0 < zeta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - zeta) * n → ∀ A : ℕ → Set (Fin n),
      (∀ i < m, Even (A i).ncard) →
      (∀ i < m, ((A i)ᶜ.ncard : ℝ) ≤ delta * n) →
      (∀ v, ((∑ i ∈ range m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤ delta * n) →
      ∃ M : Fin m → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts = A i) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 8 (4 / zeta))
  have hk8 : 8 ≤ k := by
    have h : (8 : ℝ) < k := (le_max_left _ _).trans_lt hk
    have h' : 8 < k := by exact_mod_cast h
    omega
  have hkz : (4 : ℝ) ≤ k * zeta := by
    apply (div_le_iff₀ hzeta).mp
    exact ((le_max_right _ _).trans_lt hk).le
  obtain ⟨delta, hd, N, hN⟩ := eventually_prescribed_matching_packing k hk8
  refine ⟨delta, hd, N, ?_⟩
  intro n hn G hG m hm A heven hsmall habs
  have hm' : k * m + 4 * n ≤ k * n := by
    have h₁ := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ k by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hkz (show (0 : ℝ) ≤ n by positivity)
    have h : (k : ℝ) * m + 4 * n ≤ (k : ℝ) * n := by nlinarith only [h₁, h₂]
    exact_mod_cast h
  exact hN n hn G hG m hm' A heven hsmall habs
theorem eventually_prescribed_matching_packing_fin (zeta : ℝ) (hzeta : 0 < zeta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - zeta) * n → ∀ A : Fin m → Set (Fin n),
      (∀ i, Even (A i).ncard) →
      (∀ i, ((A i)ᶜ.ncard : ℝ) ≤ delta * n) →
      (∀ v, ((∑ i : Fin m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤ delta * n) →
      ∃ M : Fin m → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts = A i) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) := by
  obtain ⟨delta, hd, N, hN⟩ := eventually_prescribed_matching_packing_with_slack zeta hzeta
  refine ⟨delta, hd, N, ?_⟩
  intro n hn G hG m hm A heven hsmall habs
  let A' : ℕ → Set (Fin n) := fun i ↦ if hi : i < m then A ⟨i, hi⟩ else ∅
  have hA : ∀ i : Fin m, A' i = A i := fun i ↦ dif_pos i.isLt
  have hsum : ∀ v, (∑ i ∈ range m, (if v ∈ A' i then 0 else 1)) =
      ∑ i : Fin m, (if v ∈ A i then 0 else 1) := by
    intro v
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _ ↦ by rw [hA])
  obtain ⟨M, hM, hp⟩ := hN n hn G hG m hm A'
    (fun i hi ↦ by simpa only [A', dif_pos hi] using heven ⟨i, hi⟩)
    (fun i hi ↦ by simpa only [A', dif_pos hi] using hsmall ⟨i, hi⟩)
    (fun v ↦ by rw [hsum]; exact habs v)
  exact ⟨M, fun i ↦ ⟨(hM i).1, (hM i).2.trans (hA i)⟩, hp⟩
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
theorem subgraph_map_spanning_disjoint {V W : Type*}
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (P Q : G.Subgraph)
    (hpq : Disjoint P.spanningCoe Q.spanningCoe) :
    Disjoint (P.map f).spanningCoe (Q.map f).spanningCoe := by
  apply _root_.SimpleGraph.disjoint_left.mpr
  intro x y hp hq
  obtain ⟨a, b, hab, ha, hb⟩ := hp
  obtain ⟨c, d, hcd, hc, hd⟩ := hq
  have hac : a = c := hf (ha.trans hc.symm)
  have hbd : b = d := hf (hb.trans hd.symm)
  subst c
  subst d
  exact _root_.SimpleGraph.disjoint_left.mp hpq a b hab hcd
theorem eventually_prescribed_matching_packing_fintype
    (zeta : ℝ) (hzeta : 0 < zeta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V], N ≤ Fintype.card V →
      ∀ G : _root_.SimpleGraph V,
      (∀ v, (1 - delta) * Fintype.card V ≤ (G.degree v : ℝ)) →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - zeta) * Fintype.card V → ∀ A : Fin m → Set V,
      (∀ i, Even (A i).ncard) →
      (∀ i, ((A i)ᶜ.ncard : ℝ) ≤ delta * Fintype.card V) →
      (∀ v, ((∑ i : Fin m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤
        delta * Fintype.card V) →
      ∃ M : Fin m → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts = A i) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) := by
  classical
  obtain ⟨delta, hd, N, hN⟩ := eventually_prescribed_matching_packing_fin zeta hzeta
  refine ⟨delta, hd, N, ?_⟩
  intro V _ hn G hG m hm A heven hsmall habs
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let iso : G.comap e ≃g G := _root_.SimpleGraph.Iso.comap e G
  let A' : Fin m → Set (Fin (Fintype.card V)) := fun i ↦ e ⁻¹' A i
  have hcard (S : Set V) : (e ⁻¹' S).ncard = S.ncard :=
    Set.ncard_preimage_of_injective_subset_range e.injective
      (by rw [e.surjective.range_eq]; exact Set.subset_univ _)
  have hdegree (v : Fin (Fintype.card V)) : (G.comap e).degree v = G.degree (e v) :=
    (iso.degree_eq v).symm
  have hdegreeN (v : Fin (Fintype.card V)) :
      ((G.comap e).neighborSet v).ncard = (G.neighborSet (e v)).ncard := by
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hdegree v
  obtain ⟨M, hM, hp⟩ := hN (Fintype.card V) hn (G.comap e)
    (fun v ↦ by
      have h := hG (e v)
      simp only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at h ⊢
      rwa [hdegreeN]) m hm A'
    (fun i ↦ by change Even (e ⁻¹' A i).ncard; rw [hcard]; exact heven i)
    (fun i ↦ by
      change ((e ⁻¹' (A i)ᶜ).ncard : ℝ) ≤ delta * Fintype.card V
      rw [hcard]
      exact hsmall i)
    (fun v ↦ habs (e v))
  refine ⟨fun i ↦ (M i).map iso.toHom, ?_, ?_⟩
  · intro i
    refine ⟨(hM i).1.map iso.toHom iso.injective, ?_⟩
    rw [Subgraph.map_verts, (hM i).2]
    change e '' (e ⁻¹' A i) = A i
    exact Set.image_preimage_eq _ e.surjective
  · intro i j hij
    exact subgraph_map_spanning_disjoint iso.toHom iso.injective _ _ (hp hij)
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V I : Type*} (G : _root_.SimpleGraph V) (X : Set V)
def inducedMatchingLift (B : (G.induce Xᶜ).Subgraph) : G.Subgraph :=
  B.map (_root_.SimpleGraph.Embedding.induce Xᶜ).toHom
theorem inducedMatchingLift_mem (B : (G.induce Xᶜ).Subgraph) (v : V) :
    v ∈ (inducedMatchingLift G X B).verts ↔ ∃ hv : v ∉ X, (⟨v, hv⟩ : ↥(Xᶜ)) ∈ B.verts := by
  change (∃ w : ↥(Xᶜ), w ∈ B.verts ∧ w.1 = v) ↔ _
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨hv, hw⟩
    exact ⟨⟨v, hv⟩, hw, rfl⟩
theorem inducedMatchingLift_disjoint_cross (P : G.Subgraph)
    (hcross : ∀ x y, P.Adj x y → x ∈ X ∨ y ∈ X) (B : (G.induce Xᶜ).Subgraph) :
    Disjoint P.spanningCoe (inducedMatchingLift G X B).spanningCoe := by
  apply _root_.SimpleGraph.disjoint_left.mpr
  intro x y hp hb
  obtain ⟨a, b, _, ha, hb⟩ := hb
  have hx : x ∉ X := ha ▸ a.2
  have hy : y ∉ X := hb ▸ b.2
  exact (hcross x y hp).elim hx hy
theorem merge_induced_matching_families
    (P : I → G.Subgraph) (B : I → (G.induce Xᶜ).Subgraph)
    (hP : ∀ i, (P i).IsMatching) (hB : ∀ i, (B i).IsMatching)
    (hPd : Pairwise (fun i j ↦ Disjoint (P i).spanningCoe (P j).spanningCoe))
    (hBd : Pairwise (fun i j ↦ Disjoint (B i).spanningCoe (B j).spanningCoe))
    (hcross : ∀ i x y, (P i).Adj x y → x ∈ X ∨ y ∈ X)
    (havoid : ∀ i v, v ∈ (B i).verts → v.1 ∉ (P i).verts) :
    (∀ i, (P i ⊔ inducedMatchingLift G X (B i)).IsMatching) ∧
      Pairwise (fun i j ↦ Disjoint (P i ⊔ inducedMatchingLift G X (B i)).spanningCoe
        (P j ⊔ inducedMatchingLift G X (B j)).spanningCoe) := by
  have hmix (i j : I) := inducedMatchingLift_disjoint_cross G X (P i) (hcross i) (B j)
  have hBd' : Pairwise (fun i j ↦
      Disjoint (inducedMatchingLift G X (B i)).spanningCoe
        (inducedMatchingLift G X (B j)).spanningCoe) := by
    intro i j hij
    exact subgraph_map_spanning_disjoint (_root_.SimpleGraph.Embedding.induce Xᶜ).toHom
      Subtype.val_injective _ _ (hBd hij)
  refine ⟨?_, ?_⟩
  · intro i
    apply (hP i).sup
      ((hB i).map (_root_.SimpleGraph.Embedding.induce Xᶜ).toHom Subtype.val_injective)
    apply Set.disjoint_left.mpr
    intro v hp hb
    obtain ⟨hv, hb⟩ := (inducedMatchingLift_mem G X (B i) v).mp
      ((inducedMatchingLift G X (B i)).support_subset_verts hb)
    exact havoid i ⟨v, hv⟩ hb ((P i).support_subset_verts hp)
  · intro i j hij
    apply _root_.SimpleGraph.disjoint_left.mpr
    intro x y hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact _root_.SimpleGraph.disjoint_left.mp (hPd hij) x y hi hj
    · exact _root_.SimpleGraph.disjoint_left.mp (hmix i j) x y hi hj
    · exact _root_.SimpleGraph.disjoint_left.mp (hmix j i) x y hj hi
    · exact _root_.SimpleGraph.disjoint_left.mp (hBd' hij) x y hi hj
theorem merge_induced_mem_of_outlier (P : G.Subgraph)
    (B : (G.induce Xᶜ).Subgraph) {v : V} (hv : v ∈ X) :
    v ∈ (P ⊔ inducedMatchingLift G X B).verts ↔ v ∈ P.verts := by
  change v ∈ P.verts ∨ v ∈ (inducedMatchingLift G X B).verts ↔ _
  constructor
  · rintro (hp | hb)
    · exact hp
    · obtain ⟨hn, _⟩ := (inducedMatchingLift_mem G X B v).mp hb
      exact (hn hv).elim
  · exact Or.inl
theorem merge_induced_mem_of_not_outlier (P : G.Subgraph)
    (B : (G.induce Xᶜ).Subgraph) {v : V} (hv : v ∉ X) :
    v ∈ (P ⊔ inducedMatchingLift G X B).verts ↔
      v ∈ P.verts ∨ (⟨v, hv⟩ : ↥(Xᶜ)) ∈ B.verts := by
  change v ∈ P.verts ∨ v ∈ (inducedMatchingLift G X B).verts ↔ _
  rw [inducedMatchingLift_mem]
  constructor
  · rintro (hp | ⟨_, hb⟩)
    · exact Or.inl hp
    · exact Or.inr hb
  · rintro (hp | hb)
    · exact Or.inl hp
    · exact Or.inr ⟨hv, hb⟩
end Erdos19
end

section
namespace Erdos19
open scoped Classical
def auxiliaryTarget {V : Type*} (C : Set V) (z : V) : Set V :=
  if Even Cᶜ.ncard then Cᶜ else Cᶜ \ {z}
theorem auxiliaryTarget_subset {V : Type*} (C : Set V) (z : V) :
    auxiliaryTarget C z ⊆ Cᶜ := by
  unfold auxiliaryTarget
  split_ifs
  · exact Set.Subset.rfl
  · exact Set.sdiff_subset
theorem subset_auxiliaryTarget {V : Type*} (C : Set V) (z : V) :
    Cᶜ \ {z} ⊆ auxiliaryTarget C z := by
  unfold auxiliaryTarget
  split_ifs
  · exact Set.sdiff_subset
  · exact Set.Subset.rfl
theorem auxiliaryTarget_compl_subset {V : Type*} (C : Set V) (z : V) :
    (auxiliaryTarget C z)ᶜ ⊆ C ∪ {z} := by
  intro v hv
  by_cases hvC : v ∈ C
  · exact Or.inl hvC
  · by_cases hvz : v = z
    · exact Or.inr hvz
    · exact (hv (subset_auxiliaryTarget C z ⟨hvC, hvz⟩)).elim
theorem auxiliaryTarget_even {V : Type*} [Finite V] (C : Set V) (z : V) (hz : z ∉ C) :
    Even (auxiliaryTarget C z).ncard := by
  classical
  let := Fintype.ofFinite V
  unfold auxiliaryTarget
  split_ifs with heven
  · exact heven
  · rw [Set.ncard_sdiff_singleton_of_mem hz, Nat.even_iff]
    have h := Nat.not_even_iff.mp heven
    omega
theorem auxiliaryTarget_omission_bound {V I : Type*} [Fintype I]
    (C : I → Set V) (f : I → V) (hf : Function.Injective f) (v : V) :
    (∑ i : I, if v ∈ auxiliaryTarget (C i) (f i) then 0 else 1) ≤
      (∑ i : I, if v ∈ C i then 1 else 0) + if v ∈ Set.range f then 1 else 0 := by
  classical
  have hper : ∀ i : I, (if v ∈ auxiliaryTarget (C i) (f i) then 0 else 1) ≤
      (if v ∈ C i then 1 else 0) + (if f i = v then 1 else 0) := by
    intro i
    by_cases hv : v ∈ auxiliaryTarget (C i) (f i)
    · simp only [hv, ↓reduceIte, Nat.zero_le]
    · have h := auxiliaryTarget_compl_subset (C i) (f i) hv
      rcases h with h | h
      · simp only [hv, h, ↓reduceIte]
        omega
      · have hz : f i = v := h.symm
        rw [if_neg hv, if_pos hz]
        omega
  have hfiber : (∑ i : I, if f i = v then 1 else 0) ≤ if v ∈ Set.range f then 1 else 0 := by
    by_cases hv : v ∈ Set.range f
    · rw [if_pos hv]
      simp only [Finset.sum_boole]
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact hf ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    · rw [if_neg hv]
      have hne : ∀ i, f i ≠ v := fun i h ↦ hv ⟨i, h⟩
      simp only [hne, ↓reduceIte, Finset.sum_const_zero, le_refl]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hper i)
  rw [Finset.sum_add_distrib] at hs
  exact hs.trans (Nat.add_le_add_left hfiber _)
end Erdos19
end

section
namespace Erdos19
open scoped Classical
theorem exists_distinct_corrections_avoiding
    {V I : Type*} [Finite V] [Fintype I] (U : Set V) (C : I → Set V)
    (hroom : ∀ i, Fintype.card I + (C i).ncard ≤ U.ncard) :
    ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ U ∧ f i ∉ C i) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨f, hf, hmem⟩ := exists_injective_mem_of_card_le
    (fun i ↦ (U \ C i).toFinset) (fun i ↦ by
      rw [Set.toFinset_card, Set.fintypeCard_eq_ncard]
      have h := hroom i
      have hsub := Set.ncard_le_ncard_sdiff_add_ncard U (C i)
      omega)
  refine ⟨f, hf, fun i ↦ ?_⟩
  have h : f i ∈ U \ C i := Set.mem_toFinset.mp (hmem i)
  exact h
theorem auxiliaryTarget_compl_ncard_le {V : Type*} [Finite V]
    (C : Set V) (z : V) : (auxiliaryTarget C z)ᶜ.ncard ≤ C.ncard + 1 := by
  classical
  let := Fintype.ofFinite V
  exact (Set.ncard_le_ncard (auxiliaryTarget_compl_subset C z)).trans
    (by simpa only [Set.ncard_singleton] using Set.ncard_union_le C {z})
theorem auxiliaryTarget_omission_bound_in_set {V I : Type*} [Fintype I]
    (U : Set V) (C : I → Set V) (f : I → V) (hf : Function.Injective f)
    (hU : ∀ i, f i ∈ U) (v : V) :
    (∑ i : I, if v ∈ auxiliaryTarget (C i) (f i) then 0 else 1) ≤
      (∑ i : I, if v ∈ C i then 1 else 0) + if v ∈ U then 1 else 0 := by
  have h := auxiliaryTarget_omission_bound C f hf v
  have hindicator : (if v ∈ Set.range f then 1 else 0 : ℕ) ≤
      if v ∈ U then 1 else 0 := by
    by_cases hv : v ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hv
      simp [hU i]
    · simp only [hv, ↓reduceIte, Nat.zero_le]
  exact h.trans (Nat.add_le_add_left hindicator _)
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
variable {V I : Type*} (X : Set V) (active : X → Finset I)
def bulkForbidden (partner : ActiveRequest active → V) (C : I → Set V) (i : I) : Set ↥(Xᶜ) :=
  {v | v.1 ∈ C i ∨ v.1 ∈ partnerVertices X active partner i}
theorem crossMatching_touches_outliers (G : _root_.SimpleGraph V)
    (partner : ActiveRequest active → V)
    (hadj : ∀ e, G.Adj (requestSource X active e) (partner e)) (i : I) (x y : V)
    (hxy : (crossMatching X active G partner hadj i).Adj x y) : x ∈ X ∨ y ∈ X := by
  obtain ⟨e, _, h | h⟩ := (crossMatching_adj X active G partner hadj i x y).mp hxy
  · exact Or.inl (h.1 ▸ e.1.1.2)
  · exact Or.inr (h.1 ▸ e.1.1.2)
theorem exists_merged_cross_bulk_matchings [Finite V] [Fintype I]
    (G : _root_.SimpleGraph V) (partner : ActiveRequest active → V)
    (hadj : ∀ e, G.Adj (requestSource X active e) (partner e))
    (hout : ∀ e, partner e ∉ X)
    (hproper : ∀ e f, e ≠ f → (e.1.1 = f.1.1 ∨ e.1.2 = f.1.2) → partner e ≠ partner f)
    (C : I → Set V) (hactive : ∀ u i, i ∈ active u → u.1 ∉ C i)
    (hpartner : ∀ e, partner e ∉ C e.1.2)
    (U : Set V) (f : I → ↥(Xᶜ)) (hf : Function.Injective f) (hfU : ∀ i, (f i).1 ∈ U)
    (B : I → (G.induce Xᶜ).Subgraph)
    (hB : ∀ i, (B i).IsMatching ∧
      (B i).verts = auxiliaryTarget (bulkForbidden X active partner C i) (f i))
    (hBd : Pairwise (fun i j ↦ Disjoint (B i).spanningCoe (B j).spanningCoe)) :
    ∃ M : I → G.Subgraph,
      (∀ i, (M i).IsMatching ∧ (M i).verts ⊆ (C i)ᶜ) ∧
      Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) ∧
      (∀ u : X, (∑ i : I, if u.1 ∈ (M i).verts then 1 else 0) = (active u).card) ∧
      (∀ v, v ∉ X → (∑ i : I, if v ∈ (M i).verts then 0 else 1) ≤
        (∑ i : I, if v ∈ C i then 1 else 0) + if v ∈ U then 1 else 0) := by
  classical
  let := Fintype.ofFinite V
  let P := crossMatching X active G partner hadj
  let M : I → G.Subgraph := fun i ↦ P i ⊔ inducedMatchingLift G X (B i)
  have hP (i : I) : (P i).IsMatching :=
    crossMatching_isMatching X active G partner hadj hout
      (fun e f hef hi ↦ hproper e f hef (Or.inr hi)) i
  have hPd := crossMatching_pairwise_disjoint X active G partner hadj hout hproper
  have havoidP (i : I) : (P i).verts ⊆ (C i)ᶜ :=
    crossMatching_avoids X active G partner hadj C hactive hpartner i
  have havoidB (i : I) (v : ↥(Xᶜ)) (hv : v ∈ (B i).verts) :
      v.1 ∉ C i ∧ v.1 ∉ partnerVertices X active partner i := by
    rw [(hB i).2] at hv
    have h := auxiliaryTarget_subset _ _ hv
    exact ⟨fun hc ↦ h (Or.inl hc), fun hp ↦ h (Or.inr hp)⟩
  obtain ⟨hM, hMd⟩ := merge_induced_matching_families G X P B hP (fun i ↦ (hB i).1)
    hPd hBd (crossMatching_touches_outliers X active G partner hadj) (by
      intro i v hv hp
      exact (havoidB i v hv).2
        ((crossMatching_mem_of_not_outlier X active G partner hadj i v.2).mp hp))
  refine ⟨M, ?_, hMd, ?_, ?_⟩
  · intro i
    refine ⟨hM i, ?_⟩
    intro v hv
    rcases hv with hp | hb
    · exact havoidP i hp
    · obtain ⟨hn, hb⟩ := (inducedMatchingLift_mem G X (B i) v).mp hb
      exact (havoidB i ⟨v, hn⟩ hb).1
  · intro u
    have hmem (i : I) : u.1 ∈ (M i).verts ↔ i ∈ active u :=
      (merge_induced_mem_of_outlier G X (P i) (B i) u.2).trans
        (crossMatching_mem_of_outlier X active G partner hadj hout i u)
    simp [hmem]
  · intro v hv
    have hcover (i : I) (hc : v ∉ C i) (hf' : v ≠ (f i).1) : v ∈ (M i).verts := by
      apply (merge_induced_mem_of_not_outlier G X (P i) (B i) hv).mpr
      by_cases hp : v ∈ partnerVertices X active partner i
      · exact Or.inl ((crossMatching_mem_of_not_outlier X active G partner hadj i hv).mpr hp)
      · right
        rw [(hB i).2]
        apply subset_auxiliaryTarget
        refine ⟨?_, ?_⟩
        · exact fun h ↦ h.elim hc hp
        · intro heq
          exact hf' (congrArg Subtype.val heq)
    have hper (i : I) : (if v ∈ (M i).verts then 0 else 1) ≤
        (if v ∈ C i then 1 else 0) + (if (f i).1 = v then 1 else 0) := by
      by_cases hc : v ∈ C i
      · simp only [hc, ↓reduceIte]; split_ifs <;> omega
      · by_cases heq : (f i).1 = v
        · simp only [heq, hc, ↓reduceIte]; split_ifs <;> omega
        · have hm := hcover i hc (Ne.symm heq)
          simp only [hm, ↓reduceIte, Nat.zero_le]
    have hfval : Function.Injective (fun i ↦ (f i).1) := Subtype.val_injective.comp hf
    have hfiber : (∑ i : I, if (f i).1 = v then 1 else 0) ≤ if v ∈ U then 1 else 0 := by
      by_cases hu : v ∈ U
      · rw [if_pos hu]
        simp only [Finset.sum_boole]
        apply Finset.card_le_one.mpr
        intro i hi j hj
        exact hfval ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      · have hne : ∀ i, (f i).1 ≠ v := fun i heq ↦ hu (heq ▸ hfU i)
        simp only [hne, hu, ↓reduceIte, Finset.sum_const_zero, le_refl]
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hper i)
    rw [Finset.sum_add_distrib] at hs
    exact hs.trans (Nat.add_le_add_left hfiber _)
end Erdos19
end

section
namespace Erdos19
open scoped Classical
theorem compl_subtype_preimage_ncard {V : Type*} [Finite V] (X U : Set V) :
    (Subtype.val ⁻¹' U : Set ↥(Xᶜ)).ncard = (U \ X).ncard := by
  classical
  let := Fintype.ofFinite V
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw, w.2⟩
  · rintro ⟨hu, hx⟩
    exact ⟨⟨v, hx⟩, hu, rfl⟩
theorem bulkForbidden_ncard_le {V I : Type*} [Finite V] [Finite I]
    (X : Set V) (active : X → Finset I) (partner : ActiveRequest active → V)
    (C : I → Set V) (i : I) :
    (bulkForbidden X active partner C i).ncard ≤ (C i).ncard + X.ncard := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite V
  have hpre : bulkForbidden X active partner C i =
      Subtype.val ⁻¹' (C i ∪ partnerVertices X active partner i) := rfl
  rw [hpre, compl_subtype_preimage_ncard]
  exact (Set.ncard_le_ncard Set.sdiff_subset).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left
      (partnerVertices_ncard_le X active partner i) _))
theorem bulkForbidden_color_count_le {V I : Type*} [Finite V] [Fintype I]
    (X : Set V) (active : X → Finset I) (partner : ActiveRequest active → V)
    (C : I → Set V) (q : ℕ)
    (hquota : ∀ v, ({e : ActiveRequest active | partner e = v} : Set (ActiveRequest
      active)).ncard ≤ q)
    (v : ↥(Xᶜ)) :
    (∑ i : I, if v ∈ bulkForbidden X active partner C i then 1 else 0) ≤
      (∑ i : I, if v.1 ∈ C i then 1 else 0) + q := by
  classical
  let := Fintype.ofFinite V
  have hper (i : I) : (if v ∈ bulkForbidden X active partner C i then 1 else 0) ≤
      (if v.1 ∈ C i then 1 else 0) +
        (if v.1 ∈ partnerVertices X active partner i then 1 else 0) := by
    by_cases hc : v.1 ∈ C i <;>
      by_cases hp : v.1 ∈ partnerVertices X active partner i <;>
      simp [bulkForbidden, hc, hp]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hper i)
  rw [Finset.sum_add_distrib] at hs
  exact hs.trans (Nat.add_le_add_left (partnerVertices_color_count_le X active partner q hquota
    v.1) _)
end Erdos19
end

section
namespace Erdos19
open Finset
open scoped Classical
theorem exists_active_colors_for_residual_degree
    {V : Type*} (n m : ℕ) (hm : m < n) (degree : V → ℕ)
    (C : Fin m → Set V)
    (hbudget : ∀ v, degree v + (∑ i : Fin m, if v ∈ C i then 1 else 0) ≤ n - 1) :
    ∃ active : V → Finset (Fin m),
      (∀ v i, i ∈ active v → v ∉ C i) ∧
      (∀ v, (active v).card = degree v - (n - m - 1)) ∧
      (∀ v, degree v ≤ (n - m - 1) + (active v).card) ∧
      (∀ v, (active v).Nonempty → degree v = (n - m - 1) + (active v).card) := by
  classical
  let available (v : V) := (univ : Finset (Fin m)).filter fun i ↦ v ∉ C i
  have hroom : ∀ v, degree v - (n - m - 1) ≤ (available v).card := by
    intro v
    have hsplit : (∑ i : Fin m, if v ∈ C i then 1 else 0) + (available v).card = m := by
      have h := @card_filter_add_card_filter_not (Fin m) univ (fun i ↦ v ∈ C i) _ _
      simpa [available] using h
    have hb := hbudget v
    omega
  have hex : ∀ v, ∃ T : Finset (Fin m), T ⊆ available v ∧
      T.card = degree v - (n - m - 1) := by
    intro v
    exact exists_subset_card_eq (hroom v)
  choose active hsub hcard using hex
  refine ⟨active, ?_, hcard, ?_, ?_⟩
  · intro v i hi
    exact (mem_filter.mp (hsub v hi)).2
  · intro v
    rw [hcard]
    omega
  · intro v hv
    have hpos := card_pos.mpr hv
    have hc := hcard v
    omega
namespace SetHypergraph
theorem exists_large_coloring_active_sets {V : Type*} [Fintype V]
    (H : SetHypergraph V) (hlinear : H.IsLinear) (hcomplete : H.IsPairComplete)
    (hsize : ∀ e : H, 2 ≤ e.1.ncard) (m : ℕ) (hm : m < Fintype.card V)
    (large : H.largePart.EdgeColoring (Fin m)) :
    ∃ active : V → Finset (Fin m),
      (∀ v i, i ∈ active v → v ∉ H.largePart.colorCovered large i) ∧
      (∀ v, (active v).card = (H.twoGraph.neighborSet v).ncard - (Fintype.card V - m - 1)) ∧
      (∀ v, (H.twoGraph.neighborSet v).ncard ≤ (Fintype.card V - m - 1) + (active v).card) ∧
      (∀ v, (active v).Nonempty → (H.twoGraph.neighborSet v).ncard =
        (Fintype.card V - m - 1) + (active v).card) := by
  apply exists_active_colors_for_residual_degree (Fintype.card V) m hm
    (fun v ↦ (H.twoGraph.neighborSet v).ncard) (H.largePart.colorCovered large)
  intro v
  have h := H.large_coloring_parity_degree_budget hlinear hcomplete hsize large v
  omega
end SetHypergraph
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
theorem eventually_matching_packing_with_outliers (zeta : ℝ) (hzeta : 0 < zeta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V], ∀ X : Set V, N ≤ Xᶜ.ncard →
      ∀ G : _root_.SimpleGraph V,
      (∀ v : ↥(Xᶜ), (1 - delta) * Xᶜ.ncard ≤ ((G.induce Xᶜ).degree v : ℝ)) →
      ∀ m : ℕ, m < Fintype.card V → (m : ℝ) ≤ (1 - zeta) * Xᶜ.ncard →
      ∀ C : Fin m → Set V, ∀ U : Set V, ∀ a q : ℕ, 0 < q →
      (∀ i, (C i).ncard ≤ a) →
      m + a + X.ncard ≤ (U \ X).ncard →
      2 * X.ncard + a + (X.ncard * m) / q < Fintype.card V - m - 1 →
      ((a + X.ncard + 1 : ℕ) : ℝ) ≤ delta * Xᶜ.ncard →
      (∀ v : ↥(Xᶜ), (((∑ i : Fin m, if v.1 ∈ C i then 1 else 0) + q + 1 : ℕ) : ℝ) ≤
        delta * Xᶜ.ncard) →
      (∀ v, (G.neighborSet v).ncard + (∑ i : Fin m, if v ∈ C i then 1 else 0) +
        (if v ∈ U then 1 else 0) ≤ Fintype.card V - 1) →
      ∃ M : Fin m → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts ⊆ (C i)ᶜ) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) ∧
        (∀ v, (G.neighborSet v).ncard +
          (∑ i : Fin m, if v ∈ (M i).verts then 0 else 1) ≤ Fintype.card V - 1) := by
  classical
  obtain ⟨delta, hd, N, hN⟩ := eventually_prescribed_matching_packing_fintype zeta hzeta
  refine ⟨delta, hd, N, ?_⟩
  intro V _ X hn G hG m hmn hm C U a q hq hclasses hroom hmargin hsmall hinc hbudget
  have hnpos : 0 < Fintype.card V := lt_of_le_of_lt (Nat.zero_le m) hmn
  let : Nonempty V := Fintype.card_pos_iff.mp hnpos
  obtain ⟨activeAll, hav, _, hdeg, hdegeq⟩ := exists_active_colors_for_residual_degree
    (Fintype.card V) m hmn (fun v ↦ (G.neighborSet v).ncard) C (fun v ↦ by
      have hb := hbudget v
      omega)
  let active : X → Finset (Fin m) := fun u ↦ activeAll u.1
  obtain ⟨partner, hpart, hproper, hquota⟩ := exists_outlier_partners G X m C active
    (Fintype.card V - m - 1) a q hq (fun u ↦ hdegeq u.1) hclasses hmargin
  let F := bulkForbidden X active partner C
  let U' : Set ↥(Xᶜ) := Subtype.val ⁻¹' U
  have hF (i : Fin m) : (F i).ncard ≤ a + X.ncard :=
    (bulkForbidden_ncard_le X active partner C i).trans (Nat.add_le_add_right (hclasses i) _)
  obtain ⟨f, hf, hfmem⟩ := exists_distinct_corrections_avoiding U' F (fun i ↦ by
    have hi := hF i
    rw [Fintype.card_fin, compl_subtype_preimage_ncard]
    omega)
  let A : Fin m → Set ↥(Xᶜ) := fun i ↦ auxiliaryTarget (F i) (f i)
  have heven (i : Fin m) : Even (A i).ncard := auxiliaryTarget_even _ _ (hfmem i).2
  have hsmallA (i : Fin m) : ((A i)ᶜ.ncard : ℝ) ≤ delta * Fintype.card ↥(Xᶜ) := by
    have hi : (A i)ᶜ.ncard ≤ a + X.ncard + 1 :=
      (auxiliaryTarget_compl_ncard_le _ _).trans (Nat.add_le_add_right (hF i) 1)
    rw [Set.fintypeCard_eq_ncard]
    exact (Nat.cast_le.mpr hi).trans hsmall
  have hincA (v : ↥(Xᶜ)) : ((∑ i : Fin m, if v ∈ A i then 0 else 1 : ℕ) : ℝ) ≤
      delta * Fintype.card ↥(Xᶜ) := by
    have ha := auxiliaryTarget_omission_bound F f hf v
    have hb := bulkForbidden_color_count_le X active partner C q hquota v
    have htotal : (∑ i : Fin m, if v ∈ A i then 0 else 1) ≤
        (∑ i : Fin m, if v.1 ∈ C i then 1 else 0) + q + 1 := by
      change (∑ i : Fin m, if v ∈ auxiliaryTarget (F i) (f i) then 0 else 1) ≤ _
      change (∑ i : Fin m, if v ∈ F i then 1 else 0) ≤ _ at hb
      split_ifs at ha <;> omega
    rw [Set.fintypeCard_eq_ncard]
    exact (Nat.cast_le.mpr htotal).trans (hinc v)
  obtain ⟨B, hB, hBd⟩ := hN ↥(Xᶜ) (by simpa only [Set.fintypeCard_eq_ncard] using hn)
    (G.induce Xᶜ) (by
      intro v
      simpa only [Set.fintypeCard_eq_ncard, ← card_neighborSet_eq_degree] using hG v)
    m (by simpa only [Set.fintypeCard_eq_ncard] using hm) A heven hsmallA hincA
  obtain ⟨M, hM, hMd, hcovered, habs⟩ := exists_merged_cross_bulk_matchings X active G partner
    (fun e ↦ (hpart e).1) (fun e ↦ (hpart e).2.1) hproper C (fun u ↦ hav u.1)
    (fun e ↦ (hpart e).2.2) U f hf (fun i ↦ (hfmem i).1) B hB hBd
  refine ⟨M, hM, hMd, ?_⟩
  intro v
  by_cases hv : v ∈ X
  · have hc := hcovered ⟨v, hv⟩
    have hdv := hdeg v
    have hsum : (∑ i : Fin m, if v ∈ (M i).verts then 1 else 0) +
        (∑ i : Fin m, if v ∈ (M i).verts then 0 else 1) = m := by
      rw [← Finset.sum_add_distrib]
      have hper (i : Fin m) : (if v ∈ (M i).verts then 1 else 0) +
          (if v ∈ (M i).verts then 0 else 1) = 1 := by split_ifs <;> rfl
      simp only [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    change (∑ i : Fin m, if v ∈ (M i).verts then 1 else 0) = (activeAll v).card at hc
    omega
  · have ha := habs v hv
    have hb := hbudget v
    omega
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open Finset
variable {X : Type*} [Fintype X]
noncomputable def missingOrderedPairs (H : SetHypergraph X) : Finset (X × X) := by
  classical
  exact univ.filter fun p ↦ p.1 ≠ p.2 ∧ ¬H.twoGraph.Adj p.1 p.2
omit [Fintype X] in
theorem not_twoGraph_adj_of_large_edge (H : SetHypergraph X)
    (hlinear : H.IsLinear) (e : H) (he : 3 ≤ e.1.ncard)
    {x y : X} (hx : x ∈ e.1) (hy : y ∈ e.1) : ¬H.twoGraph.Adj x y := by
  intro hxy
  have hne : e.1 ≠ {x, y} := by
    intro heq
    rw [heq, Set.ncard_pair hxy.1] at he
    omega
  have hsub := hlinear e.2 hxy.2 hne
  exact hxy.1 (hsub ⟨hx, by simp⟩ ⟨hy, by simp⟩)
theorem sum_pair_weight_le_missingOrderedPairs (H J : SetHypergraph X)
    (hlinear : H.IsLinear) (hJH : J ⊆ H) (hmin : ∀ e : J, 3 ≤ e.1.ncard) :
    (∑ e : J, e.1.ncard * (e.1.ncard - 1)) ≤ H.missingOrderedPairs.card := by
  classical
  let code (p : Σ e : J, OrderedPairsInSet e.1) : H.missingOrderedPairs :=
    ⟨p.2.1, mem_filter.mpr ⟨mem_univ _, p.2.2.2.2,
      H.not_twoGraph_adj_of_large_edge hlinear ⟨p.1.1, hJH p.1.2⟩
        (hmin p.1) p.2.2.1 p.2.2.2.1⟩⟩
  have hinj : Function.Injective code := by
    intro p q hpq
    have hpairs : p.2.1 = q.2.1 := congrArg Subtype.val hpq
    have hedge : p.1 = q.1 := by
      apply Subtype.ext
      by_contra heq
      have hsub := hlinear (hJH p.1.2) (hJH q.1.2) heq
      have hfirst : p.2.1.1 ∈ p.1.1 ∩ q.1.1 := by
        refine ⟨p.2.2.1, ?_⟩
        rw [congrArg Prod.fst hpairs]
        exact q.2.2.1
      have hsecond : p.2.1.2 ∈ p.1.1 ∩ q.1.1 := by
        refine ⟨p.2.2.2.1, ?_⟩
        rw [congrArg Prod.snd hpairs]
        exact q.2.2.2.1
      exact p.2.2.2.2 (hsub hfirst hsecond)
    apply Sigma.ext hedge
    exact (Subtype.heq_iff_coe_eq (fun z ↦ by rw [hedge])).2 hpairs
  have hcard := Fintype.card_le_of_injective code hinj
  calc
    (∑ e : J, e.1.ncard * (e.1.ncard - 1)) =
        ∑ e : J, Fintype.card (OrderedPairsInSet e.1) := by
      apply sum_congr rfl
      intro e _
      exact (card_orderedPairsInSet e.1).symm
    _ = Fintype.card (Σ e : J, OrderedPairsInSet e.1) := Fintype.card_sigma.symm
    _ ≤ Fintype.card H.missingOrderedPairs := hcard
    _ = H.missingOrderedPairs.card := Fintype.card_coe _
end Erdos19.SetHypergraph
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
def degreeOutliers {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) (a : ℕ) : Set V :=
  {v | (G.neighborSet v).ncard + a < Fintype.card V}
theorem degreeOutliers_markov {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) (a : ℕ) :
    (degreeOutliers G a).ncard * (a + 1) ≤ ∑ v : V, (G.neighborSet v)ᶜ.ncard := by
  rw [ncard_eq_sum_indicator, sum_mul]
  apply sum_le_sum
  intro v _
  by_cases hv : v ∈ degreeOutliers G a
  · rw [if_pos hv, one_mul]
    have hcount := Set.ncard_add_ncard_compl (G.neighborSet v)
    rw [Nat.card_eq_fintype_card] at hcount
    change (G.neighborSet v).ncard + a < Fintype.card V at hv
    omega
  · rw [if_neg hv, zero_mul]
    exact Nat.zero_le _
theorem induced_compl_neighbor_ncard {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) (X : Set V) (v : ↥(Xᶜ)) :
    ((G.induce Xᶜ).neighborSet v).ncard = (G.neighborSet v.1 \ X).ncard := by
  classical
  let := Fintype.ofFinite V
  have hpre : (G.induce Xᶜ).neighborSet v = Subtype.val ⁻¹' G.neighborSet v.1 := rfl
  rw [hpre, compl_subtype_preimage_ncard]
theorem degreeOutliers_bulk_degree {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (a : ℕ) (v : ↥((degreeOutliers G a)ᶜ)) :
    (degreeOutliers G a)ᶜ.ncard ≤
      ((G.induce (degreeOutliers G a)ᶜ).neighborSet v).ncard + a := by
  have hdegree : Fintype.card V ≤ (G.neighborSet v.1).ncard + a := Nat.le_of_not_lt v.2
  have hcut := Set.ncard_le_ncard_sdiff_add_ncard (G.neighborSet v.1) (degreeOutliers G a)
  have hsplit := Set.ncard_add_ncard_compl (degreeOutliers G a)
  rw [Nat.card_eq_fintype_card] at hsplit
  rw [induced_compl_neighbor_ncard]
  omega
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
theorem twoGraph_degreeOutliers_markov (n a : ℕ) (H : SetHypergraph (Fin n)) :
    (degreeOutliers H.twoGraph a).ncard * (a + 1) ≤ H.missingOrderedPairs.card + n := by
  rw [← H.sum_twoGraph_nonneighbors n]
  exact degreeOutliers_markov H.twoGraph a
end SetHypergraph
theorem outlier_scale_bound (n s x M : ℕ) (hs : 0 < s)
    (hn : 4 * s * s ≤ n) (hM : 4 * s * s * M < n * n)
    (hcount : x * (n / s + 1) ≤ M + n) : x ≤ n / s := by
  by_contra hx
  have hx' : n / s + 1 ≤ x := by omega
  have hfloor : n < s * (n / s + 1) := Nat.lt_mul_div_succ n hs
  have hsquare : n * n < (s * (n / s + 1)) * (s * (n / s + 1)) :=
    Nat.mul_self_lt_mul_self hfloor
  have hcount' : (n / s + 1) * (n / s + 1) ≤ M + n :=
    (Nat.mul_le_mul_right _ hx').trans hcount
  have hscaled := Nat.mul_le_mul_left (s * s) hcount'
  have hsmall : n * n < (s * s) * M + (s * s) * n := by
    nlinarith only [hsquare, hscaled]
  have hn' := Nat.mul_le_mul_right n hn
  nlinarith only [hsmall, hn', hM]
end Erdos19
end

section
namespace Erdos19
theorem outlier_quota_div_bound (x m : ℕ) : 8 * ((x * m) / (8 * x + 1)) ≤ m := by
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx
    have hdiv := Nat.mul_div_le (x * m) (8 * x + 1)
    have hmul : x * (8 * ((x * m) / (8 * x + 1))) ≤ x * m := by
      nlinarith only [hdiv]
    exact Nat.le_of_mul_le_mul_left hmul hxpos
theorem outlier_integer_margins (n s x t m : ℕ) (hs : 100 ≤ s) (hn : 100 ≤ n)
    (hx : x ≤ n / s) (ht : n ≤ 8 * t) (hm : 100 * m ≤ 52 * t)
    (hmn : 4 * m ≤ 3 * n) :
    m < n ∧ 8 * m ≤ 7 * (n - x) ∧ m + n / s + 2 * x ≤ t ∧
      2 * x + n / s + (x * m) / (8 * x + 1) < n - m - 1 := by
  have hscale : 100 * (n / s) ≤ n :=
    (Nat.mul_le_mul_right _ hs).trans (Nat.mul_div_le n s)
  have hxn : x ≤ n := by omega
  have hsplit : n - x + x = n := Nat.sub_add_cancel hxn
  have hm_lt : m < n := by omega
  have hD : n - m - 1 + m + 1 = n := by omega
  have hquota := outlier_quota_div_bound x m
  refine ⟨hm_lt, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
theorem outlier_real_margins (delta : ℝ) (hd : 0 < delta) (n s x : ℕ)
    (hs : 100 ≤ s) (hn : s ≤ n) (hx : x ≤ n / s) (hds : 100 ≤ delta * s) :
    ((n / s + x + 1 : ℕ) : ℝ) ≤ delta * (n - x) ∧
      ((n / s + (8 * x + 1) + 1 : ℕ) : ℝ) ≤ delta * (n - x) := by
  have hspos : 0 < s := by omega
  have ha : 1 ≤ n / s := (Nat.le_div_iff_mul_le hspos).mpr (by simpa using hn)
  have hprod := Nat.mul_div_le n s
  have hxn : x ≤ n := hx.trans (Nat.div_le_self n s)
  have hsplit : n - x + x = n := Nat.sub_add_cancel hxn
  have hsm : s = (s - 1) + 1 := by omega
  have hba : (s - 1) * (n / s) ≤ n - x := by nlinarith only [hprod, hsplit, hx, hsm]
  have hbaR : ((s : ℝ) - 1) * (n / s : ℕ) ≤ (n - x : ℕ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hba
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one] using h
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
  have hfactor : (50 : ℝ) ≤ delta * ((s : ℝ) - 1) := by
    have h := mul_nonneg hd.le (sub_nonneg.mpr hsR)
    nlinarith only [h, hds]
  have hmul := mul_le_mul_of_nonneg_left hbaR hd.le
  rw [Nat.cast_sub hxn] at hmul
  have hmul' := mul_le_mul_of_nonneg_right hfactor (show (0 : ℝ) ≤ (n / s : ℕ) by positivity)
  have hxR : (x : ℝ) ≤ (n / s : ℕ) := by exact_mod_cast hx
  have haR : (1 : ℝ) ≤ (n / s : ℕ) := by exact_mod_cast ha
  constructor <;> push_cast <;> nlinarith only [hmul, hmul', hxR, haR]
end Erdos19
end

section
namespace Erdos19
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V]
def IsDenseCore (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∀ v ∈ S, k ≤ (S.filter (G.Adj v)).card
def IsPeelableOutside (G : SimpleGraph V) (A S : Finset V) (k : ℕ) : Prop :=
  ∀ T : Finset V, T ⊆ A \ S → T.Nonempty →
    ∃ v ∈ T, ((S ∪ T).filter (G.Adj v)).card < k
theorem exists_dense_core_with_peelable_remainder (G : SimpleGraph V)
    (A : Finset V) (k : ℕ) :
    ∃ S : Finset V, S ⊆ A ∧ IsDenseCore G S k ∧ IsPeelableOutside G A S k := by
  classical
  let candidates := A.powerset.filter fun S ↦ IsDenseCore G S k
  have hnonempty : candidates.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset A), ?_⟩⟩
    intro v hv
    exact (notMem_empty v hv).elim
  obtain ⟨S, hS, hmax⟩ := exists_max_image candidates Finset.card hnonempty
  have hSA : S ⊆ A := mem_powerset.mp (mem_filter.mp hS).1
  have hSdense : IsDenseCore G S k := (mem_filter.mp hS).2
  refine ⟨S, hSA, hSdense, ?_⟩
  intro T hT hTnonempty
  by_contra hnone
  push Not at hnone
  have hTA : T ⊆ A := fun v hv ↦ (mem_sdiff.mp (hT hv)).1
  have hdisjoint : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro v hvS hvT
    exact (mem_sdiff.mp (hT hvT)).2 hvS
  have hdense : IsDenseCore G (S ∪ T) k := by
    intro v hv
    rcases mem_union.mp hv with hvS | hvT
    · exact (hSdense v hvS).trans (card_le_card
        (filter_subset_filter _ subset_union_left))
    · exact hnone v hvT
  have hcand : S ∪ T ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (union_subset hSA hTA), hdense⟩
  have hle := hmax (S ∪ T) hcand
  rw [card_union_of_disjoint hdisjoint] at hle
  have hpos := card_pos.mpr hTnonempty
  omega
theorem IsPeelableOutside.mono {G : SimpleGraph V} {A B S : Finset V} {k : ℕ}
    (h : IsPeelableOutside G A S k) (hBA : B ⊆ A) : IsPeelableOutside G B S k := by
  intro T hT hTnonempty
  apply h T _ hTnonempty
  intro v hv
  obtain ⟨hvB, hvS⟩ := mem_sdiff.mp (hT hv)
  exact mem_sdiff.mpr ⟨hBA hvB, hvS⟩
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open Finset
variable {X : Type*} [Fintype X]
theorem neighbor_rank_excess_budget (H : SetHypergraph X)
    (hlinear : H.IsLinear) (e : H) (S T : Finset H)
    (hSN : ∀ f ∈ S, f ∈ H.neighborEdges e) (hTS : T ⊆ S)
    (r R : ℕ) (hr : 1 ≤ r) (hR : r ≤ R)
    (hmin : ∀ f ∈ S, r ≤ f.1.ncard)
    (hlarge : ∀ f ∈ T, R ≤ f.1.ncard) :
    S.card * (r - 1) + T.card * (R - r) ≤
      e.1.ncard * (Fintype.card X - e.1.ncard) := by
  classical
  have hbudget := H.two_family_pairBudget hlinear e
    (T : Set H) ((S \ T : Finset H) : Set H)
    (fun f hf ↦ hSN f (hTS hf))
    (fun f hf ↦ hSN f (mem_sdiff.mp hf).1)
    (by simpa only [Finset.coe_sdiff] using
      (Set.disjoint_sdiff_right : Disjoint (T : Set H) ((S : Set H) \ T)))
    (R - 1) (r - 1)
    (fun f hf ↦ Nat.sub_le_sub_right (hlarge f hf) 1)
    (fun f hf ↦ Nat.sub_le_sub_right (hmin f (mem_sdiff.mp hf).1) 1)
  simp only [Set.ncard_coe_finset] at hbudget
  have hcard : (S \ T).card + T.card = S.card := card_sdiff_add_card_eq_card hTS
  have hweight : R - 1 = (r - 1) + (R - r) := by omega
  rw [hweight, Nat.mul_add] at hbudget
  nlinarith only [hbudget, hcard]
theorem dense_neighbor_rank_excess_budget (H : SetHypergraph X)
    (hlinear : H.IsLinear) (e : H) (S T : Finset H)
    (hSN : ∀ f ∈ S, f ∈ H.neighborEdges e) (hTS : T ⊆ S)
    (m r R : ℕ) (hr : 1 ≤ r) (hR : r ≤ R) (hm : m ≤ S.card)
    (hmin : ∀ f ∈ S, r ≤ f.1.ncard)
    (hlarge : ∀ f ∈ T, R ≤ f.1.ncard) :
    m * (r - 1) + T.card * (R - r) ≤
      e.1.ncard * (Fintype.card X - e.1.ncard) := by
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right (r - 1) hm) _).trans
    (H.neighbor_rank_excess_budget hlinear e S T hSN hTS r R hr hR hmin hlarge)
theorem large_neighbors_mul_gap_le (H : SetHypergraph X)
    (hlinear : H.IsLinear) (e : H) (S : Finset H)
    (hSN : ∀ f ∈ S, f ∈ H.neighborEdges e)
    (m r R : ℕ) (hr : 1 ≤ r) (hR : r ≤ R) (hm : m ≤ S.card)
    (hmin : ∀ f ∈ S, r ≤ f.1.ncard) :
    (S.filter fun f ↦ R ≤ f.1.ncard).card * (R - r) ≤
      e.1.ncard * (Fintype.card X - e.1.ncard) - m * (r - 1) := by
  classical
  have hb := H.dense_neighbor_rank_excess_budget hlinear e S
    (S.filter fun f ↦ R ≤ f.1.ncard) hSN (filter_subset _ _) m r R hr hR hm hmin
    (fun f hf ↦ (mem_filter.mp hf).2)
  omega
theorem neighbor_card_le_div_of_scaled_rank (H : SetHypergraph X)
    (hlinear : H.IsLinear) (e : H) (T : Finset H)
    (hTN : ∀ f ∈ T, f ∈ H.neighborEdges e)
    (a R q : ℕ) (ha : 0 < a) (hR : 0 < R) (heR : e.1.ncard ≤ R)
    (hq : a * R ≤ q) (hweight : ∀ f ∈ T, q ≤ f.1.ncard - 1) :
    T.card ≤ Fintype.card X / a := by
  classical
  have hb := H.ncard_mul_le_pairBudget hlinear e (T : Set H) hTN q hweight
  simp only [Set.ncard_coe_finset] at hb
  apply (Nat.le_div_iff_mul_le ha).2
  apply Nat.le_of_mul_le_mul_left (c := R) _ hR
  calc
    R * (T.card * a) = T.card * (a * R) := by ring
    _ ≤ T.card * q := Nat.mul_le_mul_left _ hq
    _ ≤ e.1.ncard * (Fintype.card X - e.1.ncard) := hb
    _ ≤ R * Fintype.card X := Nat.mul_le_mul heR (Nat.sub_le _ _)
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
variable {X : Type*} [Fintype X]
omit [Fintype X] in
theorem card_crossing_disjoint_sets_le [Finite X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (A B : Set X) (hAB : Disjoint A B)
    (S : Finset H) (hA : ∀ e ∈ S, (A ∩ e.1).Nonempty)
    (hB : ∀ e ∈ S, (B ∩ e.1).Nonempty) :
    S.card ≤ A.ncard * B.ncard := by
  classical
  let := Fintype.ofFinite X
  let a (e : S) : X := Classical.choose (hA e.1 e.2)
  let b (e : S) : X := Classical.choose (hB e.1 e.2)
  have ha (e : S) : a e ∈ A ∩ e.1.1 := Classical.choose_spec (hA e.1 e.2)
  have hb (e : S) : b e ∈ B ∩ e.1.1 := Classical.choose_spec (hB e.1 e.2)
  let code (e : S) : A × B := (⟨a e, (ha e).1⟩, ⟨b e, (hb e).1⟩)
  have hinj : Function.Injective code := by
    intro e f hef
    have haeq : a e = a f := congrArg (fun p : A × B ↦ p.1.1) hef
    have hbeq : b e = b f := congrArg (fun p : A × B ↦ p.2.1) hef
    apply Subtype.ext
    apply Subtype.ext
    by_contra hsets
    have hsub := hlinear e.1.2 f.1.2 hsets
    have hae : a e ∈ e.1.1 ∩ f.1.1 := ⟨(ha e).2, haeq ▸ (ha f).2⟩
    have hbe : b e ∈ e.1.1 ∩ f.1.1 := ⟨(hb e).2, hbeq ▸ (hb f).2⟩
    have hab := hsub hae hbe
    exact Set.disjoint_left.mp hAB (ha e).1 (hab ▸ (hb e).1)
  have hcard := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Set.fintypeCard_eq_ncard] using hcard
omit [Fintype X] in
theorem card_common_neighbors_of_disjoint_le [Finite X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (e f : H) (hdis : Disjoint e.1 f.1)
    (S : Finset H) (hS : ∀ g ∈ S, g ∈ H.commonNeighborEdges e f) :
    S.card ≤ e.1.ncard * f.1.ncard := by
  classical
  let := Fintype.ofFinite X
  exact H.card_crossing_disjoint_sets_le hlinear e.1 f.1 hdis S
    (fun g hg ↦ (hS g hg).1.2) (fun g hg ↦ (hS g hg).2.2)
theorem card_common_neighbors_of_min_rank_le (H : SetHypergraph X)
    (hlinear : H.IsLinear) (e f : H) (hef : e ≠ f)
    (hinter : (e.1 ∩ f.1).Nonempty) (S : Finset H)
    (hS : ∀ g ∈ S, g ∈ H.commonNeighborEdges e f)
    (r : ℕ) (hr : 2 ≤ r) (hmin : ∀ g ∈ S, r ≤ g.1.ncard) :
    S.card ≤ (e.1.ncard - 1) * (f.1.ncard - 1) +
      (Fintype.card X - 1) / (r - 1) := by
  classical
  obtain ⟨w, hwe, hwf⟩ := hinter
  let T := S.filter fun g ↦ w ∈ g.1
  let U := S.filter fun g ↦ w ∉ g.1
  have hT : T.card ≤ (Fintype.card X - 1) / (r - 1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).2
    have hb := H.incidentSubfamily_ncard_mul_sub_one_le hlinear (T : Set H) w r
      (fun g hg ↦ (mem_filter.mp hg).2)
      (fun g hg ↦ hmin g (mem_filter.mp hg).1)
    simpa only [Set.ncard_coe_finset] using hb
  have hdis : Disjoint (e.1 \ {w}) (f.1 \ {w}) := by
    apply Set.disjoint_left.mpr
    intro x hxe hxf
    have hxw := hlinear e.2 f.2 (fun h ↦ hef (Subtype.ext h))
      ⟨hxe.1, hxf.1⟩ ⟨hwe, hwf⟩
    exact hxe.2 (by simpa using hxw)
  have hU : U.card ≤ (e.1.ncard - 1) * (f.1.ncard - 1) := by
    have hcross := H.card_crossing_disjoint_sets_le hlinear
      (e.1 \ {w}) (f.1 \ {w}) hdis U
      (by
        intro g hg
        obtain ⟨hgS, hgw⟩ := mem_filter.mp hg
        obtain ⟨x, hxe, hxg⟩ := (hS g hgS).1.2
        exact ⟨x, ⟨hxe, by simpa only [Set.mem_singleton_iff] using
          (show x ≠ w from fun hxw ↦ hgw (hxw ▸ hxg))⟩, hxg⟩)
      (by
        intro g hg
        obtain ⟨hgS, hgw⟩ := mem_filter.mp hg
        obtain ⟨x, hxf, hxg⟩ := (hS g hgS).2.2
        exact ⟨x, ⟨hxf, by simpa only [Set.mem_singleton_iff] using
          (show x ≠ w from fun hxw ↦ hgw (hxw ▸ hxg))⟩, hxg⟩)
    have hecard : (e.1 \ {w}).ncard = e.1.ncard - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hwe), Set.ncard_singleton]
    have hfcard : (f.1 \ {w}).ncard = f.1.ncard - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hwf), Set.ncard_singleton]
    simpa only [hecard, hfcard] using hcross
  have hsplit : T.card + U.card = S.card := card_filter_add_card_filter_not _
  omega
end Erdos19.SetHypergraph
end

section
namespace Erdos19
open Finset
open scoped Classical
private theorem card_mul_sub_le_of_bipartite_degree_slack
    {V : Type*} (G : _root_.SimpleGraph V)
    (W X Y : Finset V) (hXW : X ⊆ W) (hYW : Y ⊆ W) (hXY : Disjoint X Y)
    (m b u : ℕ)
    (hleft : ∀ x ∈ X, m ≤ (Y.filter (G.Adj x)).card + u + b)
    (hright : ∀ y ∈ Y, (X.filter (G.Adj y)).card ≤ u) :
    X.card * (m - b) ≤ W.card * u := by
  classical
  have hsum : X.card * m ≤ Y.card * u + X.card * (u + b) := by
    calc
      X.card * m = ∑ _x ∈ X, m := by simp
      _ ≤ ∑ x ∈ X, ((Y.filter (G.Adj x)).card + (u + b)) :=
        sum_le_sum (fun x hx ↦ by simpa only [Nat.add_assoc] using hleft x hx)
      _ = (∑ x ∈ X, (Y.filter (G.Adj x)).card) + X.card * (u + b) := by
        rw [sum_add_distrib]; simp
      _ = (∑ y ∈ Y, (X.filter (G.Adj y)).card) + X.card * (u + b) := by
        congr 1
        calc
          (∑ x ∈ X, (Y.filter (G.Adj x)).card) =
              ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then (1 : ℕ) else 0 := by simp
          _ = ∑ y ∈ Y, ∑ x ∈ X, if G.Adj x y then (1 : ℕ) else 0 := by rw [sum_comm]
          _ = ∑ y ∈ Y, (X.filter (G.Adj y)).card := by
            simp [G.adj_comm]
      _ ≤ (∑ _y ∈ Y, u) + X.card * (u + b) := by
        exact Nat.add_le_add_right (sum_le_sum hright) _
      _ = Y.card * u + X.card * (u + b) := by simp
  have hcard : X.card + Y.card ≤ W.card := by
    rw [← card_union_of_disjoint hXY]
    exact card_le_card (union_subset hXW hYW)
  by_cases hbm : b ≤ m
  · have hsub : m - b + b = m := Nat.sub_add_cancel hbm
    have hmul := Nat.mul_le_mul_right u hcard
    nlinarith only [hsum, hsub, hmul]
  · simp only [Nat.sub_eq_zero_of_le (le_of_not_ge hbm), Nat.mul_zero]
    exact Nat.zero_le _
namespace SetHypergraph
variable {X : Type*} [Fintype X]
theorem dense_core_rank_window_card (H : SetHypergraph X)
    (hlinear : H.IsLinear) (S : Finset H) (m r R₁ R₂ b₁ b₂ : ℕ)
    (hr : 2 ≤ r) (hR : R₁ ≤ R₂) (hmin : ∀ f ∈ S, r ≤ f.1.ncard)
    (hdense : IsDenseCore H.lineGraph S m) (e : H) (heS : e ∈ S)
    (her : e.1.ncard = r)
    (hlarge₁ : ((S.filter (H.lineGraph.Adj e)).filter
      fun f ↦ R₁ < f.1.ncard).card ≤ b₁)
    (hlarge₂ : ∀ f ∈ S, H.lineGraph.Adj e f → f.1.ncard ≤ R₁ →
      ((S.filter (H.lineGraph.Adj f)).filter
        fun g ↦ R₂ < g.1.ncard).card ≤ b₂) :
    (m - b₁) * (m - (b₂ + (Fintype.card X - 1) / (r - 1) + 1)) ≤
      (S.filter fun f ↦ f.1.ncard ≤ R₂).card * (r * R₂) := by
  classical
  let N := S.filter (H.lineGraph.Adj e)
  let A := N.filter fun f ↦ f.1.ncard ≤ R₁
  let W := S.filter fun f ↦ f.1.ncard ≤ R₂
  let B := W.filter fun f ↦ f ≠ e ∧ ¬H.lineGraph.Adj e f
  let q := (Fintype.card X - 1) / (r - 1)
  have hAW : A ⊆ W := by
    intro f hf
    obtain ⟨hfN, hfsize⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(mem_filter.mp hfN).1, hfsize.trans hR⟩
  have hBW : B ⊆ W := filter_subset _ _
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro f hfA hfB
    exact (mem_filter.mp hfB).2.2 (mem_filter.mp (mem_filter.mp hfA).1).2
  have hAcard : m - b₁ ≤ A.card := by
    have hsplit : A.card + (N.filter fun f ↦ ¬f.1.ncard ≤ R₁).card = N.card :=
      card_filter_add_card_filter_not _
    have hN := hdense e heS
    have hlarge : (N.filter fun f ↦ ¬f.1.ncard ≤ R₁).card ≤ b₁ := by
      simpa only [not_le, N] using hlarge₁
    change m ≤ N.card at hN
    omega
  have hleft : ∀ f ∈ A,
      m ≤ (B.filter (H.lineGraph.Adj f)).card + r * R₂ + (b₂ + q + 1) := by
    intro f hfA
    obtain ⟨hfN, hfsize⟩ := mem_filter.mp hfA
    obtain ⟨hfS, hef⟩ := mem_filter.mp hfN
    let D := S.filter (H.lineGraph.Adj f)
    let L := D.filter fun g ↦ R₂ < g.1.ncard
    let C := D.filter (H.lineGraph.Adj e)
    let T := B.filter (H.lineGraph.Adj f)
    have hL : L.card ≤ b₂ := hlarge₂ f hfS hef hfsize
    have hC : C.card ≤ r * R₂ + q := by
      have hraw := H.card_common_neighbors_of_min_rank_le hlinear e f hef.1 hef.2
        C (by
          intro g hg
          obtain ⟨hgD, heg⟩ := mem_filter.mp hg
          exact ⟨heg, (mem_filter.mp hgD).2⟩)
        r hr (fun g hg ↦ hmin g (mem_filter.mp (mem_filter.mp hg).1).1)
      have hprod : (e.1.ncard - 1) * (f.1.ncard - 1) ≤ r * R₂ := by
        rw [her]
        exact Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans (hfsize.trans hR))
      exact hraw.trans (Nat.add_le_add_right hprod q)
    have hcover : D ⊆ L ∪ C ∪ T ∪ {e} := by
      intro g hg
      by_cases hglarge : R₂ < g.1.ncard
      · exact mem_union_left _ (mem_union_left _
          (mem_union_left _ (mem_filter.mpr ⟨hg, hglarge⟩)))
      by_cases heg : H.lineGraph.Adj e g
      · exact mem_union_left _ (mem_union_left _
          (mem_union_right _ (mem_filter.mpr ⟨hg, heg⟩)))
      by_cases hge : g = e
      · exact mem_union_right _ (mem_singleton.mpr hge)
      · apply mem_union_left
        apply mem_union_right
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨(mem_filter.mp hg).1, le_of_not_gt hglarge⟩, hge, heg⟩,
          (mem_filter.mp hg).2⟩
    have hcard : D.card ≤ L.card + C.card + T.card + 1 := by
      calc
        D.card ≤ (L ∪ C ∪ T ∪ {e}).card := card_le_card hcover
        _ ≤ (L ∪ C ∪ T).card + ({e} : Finset H).card := card_union_le _ _
        _ ≤ (L ∪ C).card + T.card + ({e} : Finset H).card := by
          exact Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ L.card + C.card + T.card + ({e} : Finset H).card := by
          exact Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
        _ = L.card + C.card + T.card + 1 := by simp
    have hd : m ≤ D.card := hdense f hfS
    change m ≤ T.card + r * R₂ + (b₂ + q + 1)
    omega
  have hright : ∀ f ∈ B, (A.filter (H.lineGraph.Adj f)).card ≤ r * R₂ := by
    intro f hfB
    obtain ⟨hfW, hfe, hef⟩ := mem_filter.mp hfB
    have hdis : Disjoint e.1 f.1 := by
      apply Set.disjoint_left.mpr
      intro x hxe hxf
      exact hef ⟨hfe.symm, x, hxe, hxf⟩
    have hraw := H.card_common_neighbors_of_disjoint_le hlinear e f hdis
      (A.filter (H.lineGraph.Adj f)) (by
        intro g hg
        obtain ⟨hgA, hfg⟩ := mem_filter.mp hg
        exact ⟨(mem_filter.mp (mem_filter.mp hgA).1).2, hfg⟩)
    rw [her] at hraw
    exact hraw.trans (Nat.mul_le_mul_left r (mem_filter.mp hfW).2)
  have hcount := card_mul_sub_le_of_bipartite_degree_slack H.lineGraph W A B
    hAW hBW hAB m (b₂ + q + 1) (r * R₂) hleft hright
  exact (Nat.mul_le_mul_right _ hAcard).trans hcount
end SetHypergraph
end Erdos19
end

section
namespace Erdos19
open Finset
theorem IsPeelableOutside.exists_list_coloring_extension
    {V C : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A S : Finset V} {k : ℕ}
    (hpeel : IsPeelableOutside G A S k) (hSA : S ⊆ A)
    (L : V → Finset C) (hL : ∀ v ∈ A \ S, k ≤ (L v).card)
    (c₀ : V → C)
    (hc₀ : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c₀ v ≠ c₀ w) :
    ∃ c : V → C, (∀ v ∈ S, c v = c₀ v) ∧
      (∀ v ∈ A \ S, c v ∈ L v) ∧
      ∀ v ∈ A, ∀ w ∈ A, G.Adj v w → c v ≠ c w := by
  classical
  have extend : ∀ T : Finset V, T ⊆ A \ S →
      ∃ c : V → C, (∀ v ∈ S, c v = c₀ v) ∧
        (∀ v ∈ T, c v ∈ L v) ∧
        ∀ v ∈ S ∪ T, ∀ w ∈ S ∪ T, G.Adj v w → c v ≠ c w := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hT
      by_cases hempty : T = ∅
      · subst T
        exact ⟨c₀, by simp, by simp, by simpa using hc₀⟩
      obtain ⟨v, hvT, hvdeg⟩ := hpeel T hT (nonempty_iff_ne_empty.mpr hempty)
      obtain ⟨c, hcS, hcL, hc⟩ :=
        ih (T.erase v) (erase_ssubset hvT) (subset_trans (erase_subset v T) hT)
      let N := (S ∪ T.erase v).filter (G.Adj v)
      have hN : N.card < (L v).card := by
        calc
          N.card ≤ ((S ∪ T).filter (G.Adj v)).card := by
            apply card_le_card
            exact filter_subset_filter _ (union_subset_union_right (erase_subset v T))
          _ < k := hvdeg
          _ ≤ (L v).card := hL v (hT hvT)
      have himage : (N.image c).card < (L v).card := card_image_le.trans_lt hN
      obtain ⟨a, haL, ha⟩ := exists_mem_notMem_of_card_lt_card himage
      have hvc : ∀ w ∈ S ∪ T.erase v, G.Adj v w → a ≠ c w := by
        intro w hw hvw heq
        exact ha (mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, hvw⟩, heq.symm⟩)
      have hvS : v ∉ S := (mem_sdiff.mp (hT hvT)).2
      have hmem : ∀ w ∈ S ∪ T, w ≠ v → w ∈ S ∪ T.erase v := by
        intro w hw hwv
        rcases mem_union.mp hw with hwS | hwT
        · exact mem_union_left _ hwS
        · exact mem_union_right _ (mem_erase.mpr ⟨hwv, hwT⟩)
      refine ⟨Function.update c v a, ?_, ?_, ?_⟩
      · intro w hw
        have hwv : w ≠ v := fun h ↦ hvS (h ▸ hw)
        simpa [Function.update_of_ne hwv] using hcS w hw
      · intro w hw
        by_cases hwv : w = v
        · simpa [hwv] using haL
        · simpa [Function.update_of_ne hwv] using hcL w (mem_erase.mpr ⟨hwv, hw⟩)
      · intro w hw z hz hwz
        by_cases hwv : w = v
        · have hzv : z ≠ v := fun h ↦ hwz.ne (hwv.trans h.symm)
          simpa [hwv, Function.update_of_ne hzv] using
            hvc z (hmem z hz hzv) (hwv ▸ hwz)
        · by_cases hzv : z = v
          · simpa [hzv, Function.update_of_ne hwv] using
              (hvc w (hmem w hw hwv) (hzv ▸ hwz.symm)).symm
          · simpa [Function.update_of_ne hwv, Function.update_of_ne hzv] using
              hc w (hmem w hw hwv) z (hmem z hz hzv) hwz
  obtain ⟨c, hcS, hcL, hc⟩ := extend (A \ S) (Subset.refl _)
  refine ⟨c, hcS, hcL, ?_⟩
  simpa only [union_sdiff_of_subset hSA] using hc
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open Finset
open scoped Classical
variable {X : Type*} [Fintype X]
theorem dense_core_pair_weight_lower (H : SetHypergraph X)
    (hlinear : H.IsLinear) (S : Finset H) (h : ℕ) (hh : 1 ≤ h)
    (hmin : ∀ e ∈ S, 4 * h + 1 ≤ e.1.ncard)
    (hdense : IsDenseCore H.lineGraph S (4 * (Fintype.card X / (4 * h) + 1) + 1))
    (hne : S.Nonempty) :
    (Fintype.card X) ^ 2 ≤
      (32 * h ^ 2 * (1 + 4 * h * (1 + 4 * h))) *
        (∑ e ∈ S, e.1.ncard * (e.1.ncard - 1)) := by
  classical
  obtain ⟨e, heS, hemin⟩ := exists_min_image S (fun e : H ↦ e.1.ncard) hne
  let n := Fintype.card X
  let r := e.1.ncard
  let b := n / (4 * h)
  let m := 4 * (b + 1) + 1
  let R₁ := r * (1 + 4 * h)
  let R₂ := r * (1 + 4 * h * (1 + 4 * h))
  let W := S.filter fun f ↦ f.1.ncard ≤ R₂
  have hrge : 4 * h + 1 ≤ r := hmin e heS
  have hrpos : 0 < r := by omega
  have hapos : 0 < 4 * h := by omega
  have hR₁pos : 0 < R₁ := Nat.mul_pos hrpos (by omega)
  have hR : R₁ ≤ R₂ := by
    dsimp only [R₁, R₂]
    apply Nat.mul_le_mul_left
    nlinarith only [Nat.zero_le (h * h)]
  have hlarge₁ : ((S.filter (H.lineGraph.Adj e)).filter
      fun f ↦ R₁ < f.1.ncard).card ≤ b := by
    apply H.neighbor_card_le_div_of_scaled_rank hlinear e _
      (fun f hf ↦ (mem_filter.mp (mem_filter.mp hf).1).2)
      (4 * h) r R₁ hapos hrpos (le_refl _)
    · dsimp only [R₁]; nlinarith only [Nat.zero_le r]
    · intro f hf
      have hx := (mem_filter.mp hf).2
      omega
  have hlarge₂ : ∀ f ∈ S, H.lineGraph.Adj e f → f.1.ncard ≤ R₁ →
      ((S.filter (H.lineGraph.Adj f)).filter fun g ↦ R₂ < g.1.ncard).card ≤ b := by
    intro f hfS hef hfsize
    apply H.neighbor_card_le_div_of_scaled_rank hlinear f _
      (fun g hg ↦ (mem_filter.mp (mem_filter.mp hg).1).2)
      (4 * h) R₁ R₂ hapos hR₁pos hfsize
    · dsimp only [R₁, R₂]; nlinarith only [Nat.zero_le r]
    · intro g hg
      have hx := (mem_filter.mp hg).2
      omega
  have hcount := H.dense_core_rank_window_card hlinear S m r R₁ R₂ b b
    (by omega) hR hemin hdense e heS rfl hlarge₁ hlarge₂
  have hq : (n - 1) / (r - 1) ≤ b := by
    exact (Nat.div_le_div_right (Nat.sub_le n 1)).trans
      (Nat.div_le_div_left (by omega : 4 * h ≤ r - 1) hapos)
  have hfirst : b + 1 ≤ m - b := by dsimp only [m]; omega
  have hsecond : b + 1 ≤ m - (b + (n - 1) / (r - 1) + 1) := by
    dsimp only [m]
    omega
  have hwindow : (b + 1) ^ 2 ≤ W.card * (r * R₂) := by
    have hp := Nat.mul_le_mul hfirst hsecond
    have hp' : (b + 1) ^ 2 ≤ (m - b) * (m - (b + (n - 1) / (r - 1) + 1)) := by
      simpa only [pow_two] using hp
    exact hp'.trans hcount
  have hround : n ≤ 4 * h * (b + 1) := (Nat.lt_mul_div_succ n hapos).le
  have hroundsq : n ^ 2 ≤ 16 * h ^ 2 * (b + 1) ^ 2 := by
    nlinarith only [Nat.mul_le_mul hround hround]
  have hratio : r * R₂ ≤
      2 * (1 + 4 * h * (1 + 4 * h)) * (r * (r - 1)) := by
    have hx : r ≤ 2 * (r - 1) := by omega
    have hy := Nat.mul_le_mul_left (r * (1 + 4 * h * (1 + 4 * h))) hx
    dsimp only [R₂]
    nlinarith only [hy]
  have hsum : W.card * (r * (r - 1)) ≤ ∑ f ∈ S, f.1.ncard * (f.1.ncard - 1) := by
    calc
      W.card * (r * (r - 1)) = ∑ _f ∈ W, r * (r - 1) := by simp
      _ ≤ ∑ f ∈ W, f.1.ncard * (f.1.ncard - 1) := by
        apply sum_le_sum
        intro f hf
        have hrf := hemin f (mem_filter.mp hf).1
        exact Nat.mul_le_mul hrf (Nat.sub_le_sub_right hrf 1)
      _ ≤ ∑ f ∈ S, f.1.ncard * (f.1.ncard - 1) :=
        sum_le_sum_of_subset (filter_subset _ _)
  calc
    n ^ 2 ≤ 16 * h ^ 2 * (b + 1) ^ 2 := hroundsq
    _ ≤ 16 * h ^ 2 * (W.card * (r * R₂)) := Nat.mul_le_mul_left _ hwindow
    _ ≤ 16 * h ^ 2 * (W.card *
        (2 * (1 + 4 * h * (1 + 4 * h)) * (r * (r - 1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hratio)
    _ = (32 * h ^ 2 * (1 + 4 * h * (1 + 4 * h))) *
        (W.card * (r * (r - 1))) := by ring
    _ ≤ (32 * h ^ 2 * (1 + 4 * h * (1 + 4 * h))) *
        (∑ f ∈ S, f.1.ncard * (f.1.ncard - 1)) := Nat.mul_le_mul_left _ hsum
theorem edgeColorable_of_small_pair_volume (H : SetHypergraph X)
    (hlinear : H.IsLinear) (h : ℕ) (hh : 1 ≤ h)
    (hmin : ∀ e : H, 4 * h + 1 ≤ e.1.ncard)
    (hvolume : (32 * h ^ 2 * (1 + 4 * h * (1 + 4 * h))) *
      (∑ e : H, e.1.ncard * (e.1.ncard - 1)) < (Fintype.card X) ^ 2) :
    H.EdgeColorable (4 * (Fintype.card X / (4 * h) + 1) + 1) := by
  classical
  let m := 4 * (Fintype.card X / (4 * h) + 1) + 1
  obtain ⟨S, hS, hdense, hpeel⟩ :=
    exists_dense_core_with_peelable_remainder H.lineGraph univ m
  have hSempty : S = ∅ := by
    by_contra hne
    have hbound := H.dense_core_pair_weight_lower hlinear S h hh
      (fun e _ ↦ hmin e) hdense (nonempty_iff_ne_empty.mpr hne)
    have hsum : (∑ e ∈ S, e.1.ncard * (e.1.ncard - 1)) ≤
        ∑ e : H, e.1.ncard * (e.1.ncard - 1) :=
      sum_le_sum_of_subset (subset_univ _)
    exact (not_lt_of_ge (hbound.trans (Nat.mul_le_mul_left _ hsum))) hvolume
  let c₀ : H → Fin m := fun _ ↦ ⟨0, by dsimp only [m]; omega⟩
  obtain ⟨c, _, _, hc⟩ := hpeel.exists_list_coloring_extension hS
    (fun _ ↦ (univ : Finset (Fin m))) (fun _ _ ↦ by simp)
    c₀ (by simp only [hSempty, notMem_empty, false_implies, implies_true])
  refine ⟨{ color := c, valid := ?_ }⟩
  intro e f hef hinter
  exact hc e (mem_univ _) f (mem_univ _) ⟨hef, hinter⟩
theorem sum_pair_weight_mono {H J : SetHypergraph X} (hJH : J ⊆ H) :
    (∑ e : J, e.1.ncard * (e.1.ncard - 1)) ≤
      ∑ e : H, e.1.ncard * (e.1.ncard - 1) := by
  classical
  let incl : J ↪ H := ⟨fun e ↦ ⟨e.1, hJH e.2⟩, by
    intro e f hef
    exact Subtype.ext (congrArg (fun e : H ↦ e.val) hef)⟩
  calc
    (∑ e : J, e.1.ncard * (e.1.ncard - 1)) =
        ∑ e ∈ univ.map incl, e.1.ncard * (e.1.ncard - 1) := by
      rw [sum_map]
      rfl
    _ ≤ ∑ e : H, e.1.ncard * (e.1.ncard - 1) :=
      sum_le_sum_of_subset (subset_univ _)
theorem edgeColorable_of_small_pair_volume_le_two_div (H : SetHypergraph X)
    (hlinear : H.IsLinear) (h : ℕ) (hh : 1 ≤ h) (hn : 5 * h ≤ Fintype.card X)
    (hmin : ∀ e : H, 4 * h + 1 ≤ e.1.ncard)
    (hvolume : (32 * h ^ 2 * (1 + 4 * h * (1 + 4 * h))) *
      (∑ e : H, e.1.ncard * (e.1.ncard - 1)) < (Fintype.card X) ^ 2) :
    H.EdgeColorable (2 * Fintype.card X / h) := by
  apply (H.edgeColorable_of_small_pair_volume hlinear h hh hmin hvolume).mono
  apply (Nat.le_div_iff_mul_le (by omega : 0 < h)).2
  have hq := Nat.div_mul_le_self (Fintype.card X) (4 * h)
  nlinarith only [hq, hn]
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
variable {X Y : Type*}
def vertexImage (H : SetHypergraph X) (f : X → Y) : SetHypergraph Y :=
  (Set.image f) '' H
noncomputable def vertexImageEdgeEquiv (H : SetHypergraph X) (f : X → Y)
    (hf : Function.Injective f) : H ≃ H.vertexImage f :=
  Equiv.ofBijective (fun e ↦ ⟨f '' e.1, ⟨e.1, e.2, rfl⟩⟩) (by
    constructor
    · intro e g heg
      apply Subtype.ext
      apply hf.image_injective
      exact congrArg (fun e : H.vertexImage f ↦ e.1) heg
    · rintro ⟨e, g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩)
@[simp] theorem vertexImageEdgeEquiv_val (H : SetHypergraph X) (f : X → Y)
    (hf : Function.Injective f) (e : H) :
    (H.vertexImageEdgeEquiv f hf e).1 = f '' e.1 := rfl
@[simp] theorem vertexImageEdgeEquiv_ncard (H : SetHypergraph X) (f : X → Y)
    (hf : Function.Injective f) (e : H) :
    (H.vertexImageEdgeEquiv f hf e).1.ncard = e.1.ncard :=
  Set.ncard_image_of_injective _ hf
theorem vertexImageEdgeEquiv_inter (H : SetHypergraph X) (f : X → Y)
    (hf : Function.Injective f) (e g : H) :
    ((H.vertexImageEdgeEquiv f hf e).1 ∩ (H.vertexImageEdgeEquiv f hf g).1).Nonempty ↔
      (e.1 ∩ g.1).Nonempty := by
  rw [vertexImageEdgeEquiv_val, vertexImageEdgeEquiv_val, ← Set.image_inter hf]
  exact Set.image_nonempty
theorem vertexImage_isLinear_iff (H : SetHypergraph X) (f : X → Y)
    (hf : Function.Injective f) : (H.vertexImage f).IsLinear ↔ H.IsLinear := by
  constructor
  · intro hlin e he g hg heg x hx y hy
    apply hf
    apply hlin (show f '' e ∈ H.vertexImage f from ⟨e, he, rfl⟩)
      (show f '' g ∈ H.vertexImage f from ⟨g, hg, rfl⟩)
      (fun h ↦ heg (hf.image_injective h))
    · exact ⟨Set.mem_image_of_mem f hx.1, Set.mem_image_of_mem f hx.2⟩
    · exact ⟨Set.mem_image_of_mem f hy.1, Set.mem_image_of_mem f hy.2⟩
  · intro hlin e he g hg heg
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨g', hg', rfl⟩ := hg
    rw [← Set.image_inter hf]
    exact (hlin he' hg' (fun h ↦ heg (congrArg (Set.image f) h))).image f
theorem vertexImage_edgeColorable_iff (H : SetHypergraph X) (f : X → Y)
    (hf : Function.Injective f) (q : ℕ) :
    (H.vertexImage f).EdgeColorable q ↔ H.EdgeColorable q := by
  let E := H.vertexImageEdgeEquiv f hf
  constructor
  · rintro ⟨c⟩
    refine ⟨{ color := fun e ↦ c (E e), valid := ?_ }⟩
    intro e g heg hinter
    exact c.valid (fun h ↦ heg (E.injective h))
      ((H.vertexImageEdgeEquiv_inter f hf e g).mpr hinter)
  · rintro ⟨c⟩
    refine ⟨{ color := fun e ↦ c (E.symm e), valid := ?_ }⟩
    intro e g heg hinter
    apply c.valid (fun h ↦ heg (E.symm.injective h))
    apply (H.vertexImageEdgeEquiv_inter f hf (E.symm e) (E.symm g)).mp
    change ((E (E.symm e)).1 ∩ (E (E.symm g)).1).Nonempty
    simpa only [E.apply_symm_apply] using hinter
theorem vertexImage_sum_pair_weight [Fintype X] [Fintype Y]
    (H : SetHypergraph X) (f : X → Y) (hf : Function.Injective f) :
    (∑ e : H.vertexImage f, e.1.ncard * (e.1.ncard - 1)) =
      ∑ e : H, e.1.ncard * (e.1.ncard - 1) := by
  classical
  symm
  apply Fintype.sum_equiv (H.vertexImageEdgeEquiv f hf)
  intro e
  simp only [vertexImageEdgeEquiv_ncard]
def onVertexSet (H : SetHypergraph X) (U : Set X) : SetHypergraph U :=
  {e | Subtype.val '' e ∈ H}
theorem vertexImage_onVertexSet_eq (H : SetHypergraph X) (U : Set X)
    (hsupport : ∀ e ∈ H, e ⊆ U) :
    (H.onVertexSet U).vertexImage Subtype.val = H := by
  ext e
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro he
    have hrange : e ⊆ Set.range (Subtype.val : U → X) := by
      intro x hx
      exact ⟨⟨x, hsupport e he hx⟩, rfl⟩
    have himage := Set.image_preimage_eq_of_subset hrange
    exact ⟨Subtype.val ⁻¹' e, by simpa only [onVertexSet, Set.mem_ofPred_eq, himage] using he,
      himage⟩
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open scoped Classical
theorem exists_small_class_recoloring {V K : Type*} [Fintype V] [Fintype K]
    (H : SetHypergraph V) (c : H.EdgeColoring K) (A : ℕ)
    (hsize : ∀ e : H, e.1.ncard ≤ A) :
    ∃ m : ℕ, ∃ recolor : H.EdgeColoring (Fin m),
      (∀ i, (H.colorCovered recolor i).ncard ≤ A) ∧
      m ≤ Fintype.card K + ((∑ e : H, e.1.ncard) / (A + 1)) *
        (Fintype.card V / (A / 2 + 1)) := by
  classical
  obtain ⟨L, hL, c₀, hbounded, hcard⟩ := H.exists_cover_bounded_recoloring c A
  let : Fintype L := hL
  let sigma := Fintype.equivFin L
  let recolor : H.EdgeColoring (Fin (Fintype.card L)) :=
    ⟨fun e ↦ sigma (c₀.color e), fun _ _ hef hinter heq ↦
      c₀.valid hef hinter (sigma.injective heq)⟩
  have hlarge := H.large_colorClasses_mul_le_total_incidence c A
  have hcount : ({i : K | A < (H.coveredVertices {e | c.color e = i}).ncard} : Set K).ncard ≤
      (∑ e : H, e.1.ncard) / (A + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hlarge
  refine ⟨Fintype.card L, recolor, ?_, ?_⟩
  · intro i
    rw [colorCovered_eq_coveredVertices]
    have hclass : ({e : H | recolor.color e = i} : Set H) =
        {e : H | c₀.color e = sigma.symm i} := by
      ext e
      exact sigma.eq_symm_apply.symm
    rw [hclass]
    rcases hbounded (sigma.symm i) with hsingle | hsmall
    · exact H.coveredVertices_ncard_le_of_singleton_class _ A hsingle hsize
    · exact hsmall
  · exact hcard.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcount) _)
end Erdos19.SetHypergraph
end

section
namespace Erdos19
theorem small_class_extra_colors_bound (n s w : ℕ) (hn : 0 < n) (hs : 0 < s) :
    ((w / (n / s + 1)) * (n / (n / s / 2 + 1))) * n ≤ 2 * s * s * w := by
  let A := n / s
  let x := w / (A + 1)
  let y := n / (A / 2 + 1)
  have hx : x * (A + 1) ≤ w := Nat.div_mul_le_self _ _
  have hy : y * (A / 2 + 1) ≤ n := Nat.div_mul_le_self _ _
  have hbudget : (x * y) * ((A + 1) * (A / 2 + 1)) ≤ w * n := by
    nlinarith only [Nat.mul_le_mul hx hy]
  have hA : n ≤ s * (A + 1) := (Nat.lt_mul_div_succ n hs).le
  have hhalf : A + 1 ≤ 2 * (A / 2 + 1) := by omega
  have hB : n ≤ (2 * s) * (A / 2 + 1) := by
    nlinarith only [hA, Nat.mul_le_mul_left s hhalf]
  have hdenom : n * n ≤ (2 * s * s) * ((A + 1) * (A / 2 + 1)) := by
    nlinarith only [Nat.mul_le_mul hA hB]
  have hprod : ((x * y) * n) * n ≤ (2 * s * s * w) * n := by
    nlinarith only [Nat.mul_le_mul_left (x * y) hdenom,
      Nat.mul_le_mul_left (2 * s * s) hbudget]
  exact Nat.le_of_mul_le_mul_right hprod hn
theorem small_class_palette_margins (n s w t q m : ℕ) (hn : 0 < n) (hs : 100 ≤ s)
    (ht : n ≤ 8 * t) (htn : t ≤ n) (hq : 100 * q ≤ 51 * t)
    (hw : 1600 * s * s * w ≤ n * n)
    (hm : m ≤ q + (w / (n / s + 1)) * (n / (n / s / 2 + 1))) :
    100 * m ≤ 52 * t ∧ m + n / s ≤ t ∧ 4 * m ≤ 3 * n := by
  have hspos : 0 < s := by omega
  let E := (w / (n / s + 1)) * (n / (n / s / 2 + 1))
  have hE := small_class_extra_colors_bound n s w hn hspos
  change E * n ≤ 2 * s * s * w at hE
  have hEmul : (800 * E) * n ≤ n * n := by nlinarith only [hE, hw]
  have hEsmall : 800 * E ≤ n := Nat.le_of_mul_le_mul_right hEmul hn
  have hA : 100 * (n / s) ≤ n := by
    exact (Nat.mul_le_mul_right (n / s) hs).trans (by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self n s)
  dsimp only [E] at hEsmall
  omega
theorem edge_size_le_small_class_scale (n s r : ℕ) (hs : 0 < s) (hr : 2 ≤ r)
    (hweight : 2 * s * s * (r * (r - 1)) < n * n) : r ≤ n / s := by
  apply (Nat.le_div_iff_mul_le hs).mpr
  have hrsub : r - 1 + 1 = r := by omega
  have hrweight : r * r ≤ 2 * (r * (r - 1)) := by nlinarith only [hr, hrsub]
  have hsq : (r * s) * (r * s) < n * n := by
    nlinarith only [Nat.mul_le_mul_left (s * s) hrweight, hweight]
  nlinarith only [hsq]
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
theorem exists_matching_on_even_set_of_dense_induced
    {V : Type*} [Finite V] (G : _root_.SimpleGraph V) (A : Set V)
    (heven : Even A.ncard)
    (hdegree : ∀ v ∈ A, A.ncard ≤ 2 * (A ∩ G.neighborSet v).ncard) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = A := by
  classical
  let := Fintype.ofFinite V
  let _ : Fintype A := Fintype.ofFinite A
  have hneighbors (v : A) : ((G.induce A).neighborSet v).ncard =
      (A ∩ G.neighborSet v.1).ncard := by
    let e : (G.induce A).neighborSet v ≃ ↥(A ∩ G.neighborSet v.1) :=
      { toFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa only [Set.fintypeCard_eq_ncard] using Fintype.card_congr e
  obtain ⟨M, hM⟩ := exists_perfectMatching_of_two_mul_neighbor_ncard_ge (G.induce A)
    (by simpa only [Set.fintypeCard_eq_ncard] using heven) (fun v ↦ by
      rw [hneighbors, Set.fintypeCard_eq_ncard]
      exact hdegree v.1 v.2)
  let emb : G.induce A ↪g G := _root_.SimpleGraph.Embedding.induce A
  refine ⟨M.map emb.toHom, hM.1.map emb.toHom emb.injective, ?_⟩
  have hMv : M.verts = Set.univ := Set.eq_univ_of_forall hM.2
  rw [Subgraph.map_verts, hMv]
  ext v
  constructor
  · rintro ⟨w, _, rfl⟩
    exact w.2
  · intro hv
    exact ⟨⟨v, hv⟩, Set.mem_univ _, rfl⟩
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V : Type*} [Fintype V]
omit [Fintype V] in
theorem matching_covered_buffer_card_le [Finite V] {G : _root_.SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) (B W : Set V) (hBW : Disjoint B W)
    (hcross : ∀ x y, M.Adj x y → (x ∈ B ∧ y ∈ W) ∨ (x ∈ W ∧ y ∈ B)) :
    (M.verts ∩ W).ncard ≤ B.ncard := by
  classical
  let := Fintype.ofFinite V
  have hex : ∀ v : ↥(M.verts ∩ W), ∃ w ∈ B, M.Adj v.1 w := by
    intro v
    obtain ⟨w, hw, _⟩ := hM v.2.1
    rcases hcross v.1 w hw with h | h
    · exact (Set.disjoint_left.mp hBW h.1 v.2.2).elim
    · exact ⟨w, h.2, hw⟩
  choose mate hmateB hmate using hex
  let f : ↥(M.verts ∩ W) → B := fun v ↦ ⟨mate v, hmateB v⟩
  have hf : Function.Injective f := by
    intro v w h
    have heq : mate v = mate w := congrArg Subtype.val h
    have hv : M.Adj v.1 (mate w) := heq ▸ hmate v
    exact Subtype.ext (hM.eq_of_adj_right hv (hmate w))
  simpa only [Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective f hf
omit [Fintype V] in
theorem exists_matching_extension_with_buffer [Finite V]
    (G : _root_.SimpleGraph V) (P : G.Subgraph) (hP : P.IsMatching)
    (A W : Set V) (heven : Even A.ncard) (hPA : P.verts ⊆ A) (hWA : W ⊆ A)
    (hWP : Disjoint W P.verts) (d : ℕ)
    (hroom : 2 * d + (A \ (P.verts ∪ W)).ncard ≤ W.ncard)
    (hmissing : ∀ x ∈ A \ P.verts, (W \ G.neighborSet x).ncard ≤ d) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = A ∧ P ≤ M ∧
      ∀ x y, M.Adj x y → P.Adj x y ∨ x ∈ W ∨ y ∈ W := by
  classical
  let := Fintype.ofFinite V
  let B := A \ (P.verts ∪ W)
  have hBW : Disjoint B W := by
    apply Set.disjoint_left.mpr
    intro x hx hxW
    exact hx.2 (Or.inr hxW)
  let Q := G.between B W
  have hdegree : ∀ x ∈ B, B.ncard ≤ (Q.neighborSet x).ncard := by
    intro x hx
    have hxW : x ∉ W := fun h ↦ hx.2 (Or.inr h)
    have hneighbors : Q.neighborSet x = W ∩ G.neighborSet x := by
      ext y
      change (G.Adj x y ∧ (x ∈ B ∧ y ∈ W ∨ x ∈ W ∧ y ∈ B)) ↔ y ∈ W ∧ G.Adj x y
      simp only [hx, hxW, true_and, false_and, or_false, and_comm]
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard W (G.neighborSet x)
    have hmiss := hmissing x ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩
    rw [hneighbors]
    change 2 * d + B.ncard ≤ W.ncard at hroom
    omega
  obtain ⟨N₀, hN₀, hBN₀⟩ := exists_matching_covering_of_neighbor_ncard_ge Q B hdegree
  let N := liftSubgraph (show Q ≤ G from between_le) N₀
  have hN : N.IsMatching := hN₀
  have hBN : B ⊆ N.verts := hBN₀
  have hcross : ∀ x y, N.Adj x y → (x ∈ B ∧ y ∈ W) ∨ (x ∈ W ∧ y ∈ B) := by
    intro x y hxy
    exact (show Q.Adj x y from (show N₀.Adj x y from hxy).adj_sub).2
  have hNverts : N.verts ⊆ B ∪ W := by
    intro x hx
    obtain ⟨y, hy, _⟩ := hN hx
    exact (hcross x y hy).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hNA : N.verts ⊆ A := fun x hx ↦ (hNverts hx).elim And.left (hWA ·)
  have hPN : Disjoint P.verts N.verts := by
    apply Set.disjoint_left.mpr
    intro x hxP hxN
    rcases hNverts hxN with hxB | hxW
    · exact hxB.2 (Or.inl hxP)
    · exact Set.disjoint_left.mp hWP hxW hxP
  let M₀ := P ⊔ N
  have hM₀ : M₀.IsMatching := hP.sup hN (by
    simpa only [hP.support_eq_verts, hN.support_eq_verts] using hPN)
  have hM₀A : M₀.verts ⊆ A := Set.union_subset hPA hNA
  let T := A \ M₀.verts
  have hTW : T ⊆ W := by
    intro x hx
    by_contra hxW
    have hxB : x ∈ B := ⟨hx.1, fun h ↦ h.elim (fun hxP ↦ hx.2 (Or.inl hxP)) hxW⟩
    exact hx.2 (Or.inr (hBN hxB))
  have hWsub : W ⊆ T ∪ (N.verts ∩ W) := by
    intro x hxW
    by_cases hxN : x ∈ N.verts
    · exact Or.inr ⟨hxN, hxW⟩
    · exact Or.inl ⟨hWA hxW, fun h ↦ h.elim (fun hxP ↦ Set.disjoint_left.mp hWP hxW hxP) hxN⟩
  have hWcard : W.ncard ≤ T.ncard + B.ncard :=
    ((Set.ncard_le_ncard hWsub).trans (Set.ncard_union_le _ _)).trans
      (Nat.add_le_add_left (matching_covered_buffer_card_le N hN B W hBW hcross) _)
  have hTlarge : 2 * d ≤ T.ncard := by
    change 2 * d + B.ncard ≤ W.ncard at hroom
    omega
  have hTeven : Even T.ncard := by
    have hsplit := Set.ncard_sdiff_add_ncard_of_subset hM₀A
    have hverts := matching_verts_ncard_generic M₀ hM₀
    obtain ⟨k, hk⟩ := heven
    rw [Nat.even_iff]
    change T.ncard + M₀.verts.ncard = A.ncard at hsplit
    omega
  have hTdegree : ∀ x ∈ T, T.ncard ≤ 2 * (T ∩ G.neighborSet x).ncard := by
    intro x hx
    have hmiss := hmissing x ⟨hx.1, fun hxP ↦ hx.2 (Or.inl hxP)⟩
    have hmissT : (T \ G.neighborSet x).ncard ≤ d :=
      (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left hTW)).trans hmiss
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard T (G.neighborSet x)
    omega
  obtain ⟨L, hL, hLT⟩ := exists_matching_on_even_set_of_dense_induced G T hTeven hTdegree
  have hM₀L : Disjoint M₀.support L.support := by
    rw [hM₀.support_eq_verts, hL.support_eq_verts, hLT]
    exact Set.disjoint_sdiff_right
  refine ⟨M₀ ⊔ L, hM₀.sup hL hM₀L, ?_, le_trans le_sup_left le_sup_left, ?_⟩
  · change M₀.verts ∪ L.verts = A
    rw [hLT]
    apply Set.Subset.antisymm (Set.union_subset hM₀A Set.sdiff_subset)
    intro x hx
    by_cases hxM : x ∈ M₀.verts
    · exact Or.inl hxM
    · exact Or.inr ⟨hx, hxM⟩
  · intro x y hxy
    rcases hxy with (hPxy | hNxy) | hLxy
    · exact Or.inl hPxy
    · exact Or.inr ((hcross x y hNxy).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.1))
    · exact Or.inr (Or.inl (hTW (hLT ▸ hLxy.fst_mem)))
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
variable {V : Type*} [Fintype V]
theorem exists_small_support_matching_round
    (G U : _root_.SimpleGraph V) (B S C : Set V) (z : V)
    (hBS : Disjoint B S) (hzS : z ∈ S) (hCB : C ⊆ B)
    (hcomplete : ∀ x y, x ≠ y → y ∉ B → G.Adj x y)
    (P : G.Subgraph) (hP : P.IsMatching) (hPv : P.verts = S \ {z})
    (hdis : Disjoint U P.spanningCoe) (d : ℕ)
    (hdegree : ∀ v, (U.neighborSet v).ncard ≤ d)
    (hroom : 2 * B.ncard + S.ncard + 2 * (d + 1) + 1 ≤ Fintype.card V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = auxiliaryTarget C z ∧ P ≤ M ∧
      Disjoint U M.spanningCoe ∧
      ∀ x y, M.Adj x y → P.Adj x y ∨ x ∈ (B ∪ S)ᶜ ∨ y ∈ (B ∪ S)ᶜ := by
  classical
  let R := G \ U
  let W := (B ∪ S)ᶜ
  let A := auxiliaryTarget C z
  have hzC : z ∉ C := fun h ↦ Set.disjoint_left.mp hBS (hCB h) hzS
  let P₀ : R.Subgraph :=
    { verts := P.verts
      Adj := P.Adj
      adj_sub := fun {x y} h ↦ ⟨h.adj_sub,
        fun hU ↦ _root_.SimpleGraph.disjoint_left.mp hdis x y hU h⟩
      edge_vert := P.edge_vert
      symm := P.symm }
  have hP₀ : P₀.IsMatching := hP
  have hP₀A : P₀.verts ⊆ A := by
    intro x hx
    rw [show P₀.verts = S \ {z} from hPv] at hx
    exact subset_auxiliaryTarget C z ⟨fun h ↦ Set.disjoint_left.mp hBS (hCB h) hx.1, hx.2⟩
  have hWA : W ⊆ A := by
    intro x hx
    apply subset_auxiliaryTarget C z
    refine ⟨fun h ↦ hx (Or.inl (hCB h)), ?_⟩
    intro hxz
    exact hx (Or.inr (hxz ▸ hzS))
  have hWP : Disjoint W P₀.verts := by
    apply Set.disjoint_left.mpr
    intro x hxW hxP
    rw [show P₀.verts = S \ {z} from hPv] at hxP
    exact hxW (Or.inr hxP.1)
  have hboundary : A \ (P₀.verts ∪ W) ⊆ B ∪ {z} := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · have hxW : x ∉ W := fun h ↦ hx.2 (Or.inr h)
      have hxS : x ∈ S := by
        by_contra hxS
        exact hxW (fun h ↦ h.elim hxB hxS)
      right
      by_contra hxz
      have hxP : x ∈ P₀.verts := by rw [show P₀.verts = S \ {z} from hPv]; exact ⟨hxS, hxz⟩
      exact hx.2 (Or.inl hxP)
  have hboundcard : (A \ (P₀.verts ∪ W)).ncard ≤ B.ncard + 1 :=
    (Set.ncard_le_ncard hboundary).trans (by
      simpa only [Set.ncard_singleton] using (Set.ncard_union_le B {z}))
  have hWcard : B.ncard + S.ncard + W.ncard = Fintype.card V := by
    have h := Set.ncard_add_ncard_compl (B ∪ S)
    rw [Set.ncard_union_eq hBS] at h
    simpa only [Nat.card_eq_fintype_card] using h
  have hroom' : 2 * (d + 1) + (A \ (P₀.verts ∪ W)).ncard ≤ W.ncard := by omega
  have hmissing : ∀ x ∈ A \ P₀.verts, (W \ R.neighborSet x).ncard ≤ d + 1 := by
    intro x _
    have hsub : W \ R.neighborSet x ⊆ {x} ∪ U.neighborSet x := by
      intro y hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      · by_cases hU : U.Adj x y
        · exact Or.inr hU
        · have hG : G.Adj x y := hcomplete x y (fun h ↦ hyx h.symm)
            (fun hyB ↦ hy.1 (Or.inl hyB))
          exact (hy.2 ⟨hG, hU⟩).elim
    have h := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le {x} (U.neighborSet x))
    rw [Set.ncard_singleton] at h
    have hd := hdegree x
    omega
  obtain ⟨M₀, hM₀, hMA, hPM, hextra⟩ := exists_matching_extension_with_buffer R P₀ hP₀ A W
    (auxiliaryTarget_even C z hzC) hP₀A hWA hWP (d + 1) hroom' hmissing
  let M := liftSubgraph (show R ≤ G from fun _ _ h ↦ h.1) M₀
  refine ⟨M, hM₀, hMA, hPM, ?_, hextra⟩
  apply _root_.SimpleGraph.disjoint_left.mpr
  intro x y hU hM
  exact (show R.Adj x y from (show M₀.Adj x y from hM).adj_sub).2 hU
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
theorem zmod_odd_double_injective (t : ℕ) :
    Function.Injective (fun x : ZMod (2 * t + 1) ↦ x + x) := by
  intro x y hxy
  have hmod : (2 : ZMod (2 * t + 1)) * t + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      ZMod.natCast_self (2 * t + 1)
  apply sub_eq_zero.mp
  linear_combination (x - y) * hmod - (t : ZMod (2 * t + 1)) * hxy
def roundRobinMatching (t : ℕ) (i : ZMod (2 * t + 1)) :
    (⊤ : _root_.SimpleGraph (ZMod (2 * t + 1))).Subgraph where
  verts := {x | x ≠ i}
  Adj x y := x ≠ y ∧ x + y = i + i
  adj_sub := fun h ↦ h.1
  edge_vert := by
    intro x y h hxi
    subst x
    have hyi : y = i := add_left_cancel h.2
    exact h.1 hyi.symm
  symm.symm := by
    intro x y h
    exact ⟨h.1.symm, (add_comm y x).trans h.2⟩
@[simp] theorem roundRobinMatching_verts (t : ℕ) (i : ZMod (2 * t + 1)) :
    (roundRobinMatching t i).verts = {i}ᶜ := rfl
theorem roundRobinMatching_isMatching (t : ℕ) (i : ZMod (2 * t + 1)) :
    (roundRobinMatching t i).IsMatching := by
  intro x hx
  have hxy : x ≠ i + i - x := by
    intro h
    have hdouble : x + x = i + i := by linear_combination h
    exact hx (zmod_odd_double_injective t hdouble)
  refine ⟨i + i - x, ⟨hxy, by abel⟩, ?_⟩
  intro y hy
  change x ≠ y ∧ x + y = i + i at hy
  linear_combination hy.2
theorem roundRobinMatching_pairwise_disjoint (t : ℕ) :
    Pairwise (fun i j ↦ Disjoint (roundRobinMatching t i).spanningCoe
      (roundRobinMatching t j).spanningCoe) := by
  intro i j hij
  apply _root_.SimpleGraph.disjoint_left.mpr
  intro x y hi hj
  exact hij (zmod_odd_double_injective t (hi.2.symm.trans hj.2))
theorem roundRobinMatching_covers_edges (t : ℕ) (x y : ZMod (2 * t + 1)) (hxy : x ≠ y) :
    ∃ i, (roundRobinMatching t i).Adj x y := by
  let : NeZero (2 * t + 1) := ⟨by omega⟩
  have hs := Finite.surjective_of_injective (zmod_odd_double_injective t)
  obtain ⟨i, hi⟩ := hs (x + y)
  exact ⟨i, hxy, hi.symm⟩
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
theorem exists_roundRobin_family {V : Type*} (G : _root_.SimpleGraph V) (t : ℕ)
    (f : Fin (2 * t + 1) ↪ V)
    (hclique : ∀ x y, x ≠ y → G.Adj (f x) (f y)) :
    ∃ P : Fin (2 * t + 1) → G.Subgraph,
      (∀ i, (P i).IsMatching ∧ (P i).verts = Set.range f \ {f i}) ∧
      Pairwise (fun i j ↦ Disjoint (P i).spanningCoe (P j).spanningCoe) ∧
      (∀ x ∈ Set.range f, ∀ y ∈ Set.range f, x ≠ y → ∃ i, (P i).Adj x y) := by
  let : NeZero (2 * t + 1) := ⟨by omega⟩
  let e := (ZMod.finEquiv (2 * t + 1)).toEquiv
  let hom : (⊤ : _root_.SimpleGraph (ZMod (2 * t + 1))) →g G :=
    { toFun := fun x ↦ f (e.symm x)
      map_rel' := fun h ↦ hclique _ _ (fun heq ↦ h (e.symm.injective heq)) }
  have hinj : Function.Injective hom := f.injective.comp e.symm.injective
  let P : Fin (2 * t + 1) → G.Subgraph := fun i ↦ (roundRobinMatching t (e i)).map hom
  have hverts : ∀ i, (P i).verts = Set.range f \ {f i} := by
    intro i
    rw [Subgraph.map_verts, roundRobinMatching_verts]
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨e.symm x, rfl⟩, ?_⟩
      intro heq
      have h : e.symm x = i := f.injective heq
      exact hx ((e.apply_symm_apply x).symm.trans (congrArg e h))
    · rintro ⟨⟨x, rfl⟩, hx⟩
      refine ⟨e x, ?_, ?_⟩
      · intro heq
        exact hx (congrArg f (e.injective heq))
      · exact congrArg f (e.symm_apply_apply x)
  have hmatching : ∀ i, (P i).IsMatching := fun i ↦
    (roundRobinMatching_isMatching t (e i)).map hom hinj
  refine ⟨P, fun i ↦ ⟨hmatching i, hverts i⟩, ?_, ?_⟩
  · intro i j hij
    apply _root_.SimpleGraph.disjoint_left.mpr
    intro x y hixy hjxy
    obtain ⟨a, b, hab, hax, hby⟩ := hixy
    obtain ⟨c, d, hcd, hcx, hdy⟩ := hjxy
    have hac := hinj (hax.trans hcx.symm)
    have hbd := hinj (hby.trans hdy.symm)
    subst c
    subst d
    exact _root_.SimpleGraph.disjoint_left.mp
      (roundRobinMatching_pairwise_disjoint t (fun h ↦ hij (e.injective h))) a b hab hcd
  · rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩ hab
    have heab : e a ≠ e b := fun h ↦ hab (congrArg f (e.injective h))
    obtain ⟨j, hj⟩ := roundRobinMatching_covers_edges t (e a) (e b) heab
    refine ⟨e.symm j, e a, e b, ?_, ?_, ?_⟩
    · simpa only [e.apply_symm_apply] using hj
    · exact congrArg f (e.symm_apply_apply a)
    · exact congrArg f (e.symm_apply_apply b)
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
theorem exists_matching_packing_with_auxiliary_clique {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (B : Set V) (t : ℕ)
    (C : Fin (2 * t + 1) → Set V) (hCB : ∀ i, C i ⊆ B)
    (hcomplete : ∀ x y, x ≠ y → y ∉ B → G.Adj x y)
    (hsize : 2 * B.ncard + 3 * (2 * t + 1) + 1 ≤ Fintype.card V) :
    ∃ f : Fin (2 * t + 1) ↪ V, (∀ i, f i ∉ B) ∧
      ∃ M : Fin (2 * t + 1) → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts = auxiliaryTarget (C i) (f i)) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) ∧
        (∀ x ∈ Set.range f, ∀ y ∈ Set.range f, x ≠ y → (⨆ i, (M i).spanningCoe).Adj x y) := by
  classical
  let q := 2 * t + 1
  have hBcompl : q ≤ Bᶜ.ncard := by
    have hcard := Set.ncard_add_ncard_compl B
    rw [Nat.card_eq_fintype_card] at hcard
    dsimp only [q]
    omega
  have hcards : Fintype.card (Fin q) ≤ Fintype.card ↥(Bᶜ) := by
    simpa only [Fintype.card_fin, Set.fintypeCard_eq_ncard] using hBcompl
  obtain ⟨f₀ : Fin q ↪ ↥(Bᶜ)⟩ := Function.Embedding.nonempty_of_card_le hcards
  let f : Fin q ↪ V := f₀.trans (Function.Embedding.subtype _)
  have hfB : ∀ i, f i ∉ B := fun i ↦ (f₀ i).2
  let S := Set.range f
  have hBS : Disjoint B S := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨i, rfl⟩
    exact hfB i hx
  have hScard : S.ncard = q := by
    rw [Set.ncard_range_of_injective f.injective]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨P, hP, hPdis, hPcover⟩ := exists_roundRobin_family G t f (fun i j hij ↦
    hcomplete (f i) (f j) (fun h ↦ hij (f.injective h)) (hfB j))
  let A : ℕ → Set V := fun i ↦ if hi : i < q then auxiliaryTarget (C ⟨i, hi⟩) (f ⟨i, hi⟩) else ∅
  have hA : ∀ i : Fin q, A i = auxiliaryTarget (C i) (f i) := fun i ↦ dif_pos i.isLt
  have aux : ∀ i ≤ q, ∃ U : _root_.SimpleGraph V,
      IsMatchingPacking G A i U ∧
      (∀ j : Fin q, j.1 < i → (P j).spanningCoe ≤ U) ∧
      (∀ j : Fin q, i ≤ j.1 → Disjoint U (P j).spanningCoe) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨⊥, IsMatchingPacking.nil, (by intro j hj; omega), (by intro j _; simp)⟩
    | succ i ih =>
      intro hi
      have hiq : i < q := by omega
      let j : Fin q := ⟨i, hiq⟩
      obtain ⟨U, hpack, hpast, hfuture⟩ := ih (by omega)
      have hdegree : ∀ v, (U.neighborSet v).ncard ≤ i := by
        intro v
        have h := hpack.degree_add_absences v
        omega
      have hroom : 2 * B.ncard + S.ncard + 2 * (i + 1) + 1 ≤ Fintype.card V := by
        rw [hScard]
        dsimp only [q] at hiq ⊢
        omega
      obtain ⟨N, hN, hNA, hPN, hUN, hextra⟩ := exists_small_support_matching_round G U B S
        (C j) (f j) hBS ⟨j, rfl⟩ (hCB j) hcomplete (P j) (hP j).1 (hP j).2
        (hfuture j le_rfl) i hdegree hroom
      have hNA' : N.verts = A i := hNA.trans (hA j).symm
      refine ⟨U ⊔ N.spanningCoe, hpack.snoc N hN hNA' hUN, ?_, ?_⟩
      · intro k hk
        by_cases hki : k.1 < i
        · exact (hpast k hki).trans le_sup_left
        · have hkj : k = j := Fin.ext (by dsimp only [j]; omega)
          rw [hkj]
          exact (Subgraph.spanningCoe_le_of_le hPN).trans le_sup_right
      · intro k hk
        apply disjoint_sup_left.mpr
        refine ⟨hfuture k (by omega), ?_⟩
        apply _root_.SimpleGraph.disjoint_left.mpr
        intro x y hNxy hPxy
        have hxS : x ∈ S := by
          have hx := (show (P k).Adj x y from hPxy).fst_mem
          rw [(hP k).2] at hx
          exact hx.1
        have hyS : y ∈ S := by
          have hy := (show (P k).Adj x y from hPxy).snd_mem
          rw [(hP k).2] at hy
          exact hy.1
        rcases hextra x y hNxy with hPj | hxW | hyW
        · have hjk : j ≠ k := by
            intro h
            have hval := congrArg Fin.val h
            dsimp only [j] at hval
            omega
          exact _root_.SimpleGraph.disjoint_left.mp (hPdis hjk) x y hPj hPxy
        · exact hxW (Or.inr hxS)
        · exact hyW (Or.inr hyS)
  obtain ⟨U, hpack, hpast, _⟩ := aux q le_rfl
  obtain ⟨M, hM, hdis, hunion⟩ := hpack.exists_family_exact
  refine ⟨f, hfB, M, fun i ↦ ⟨(hM i).1, (hM i).2.1.trans (hA i)⟩, hdis, ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := hPcover x hx y hy hxy
  rw [hunion]
  exact hpast i i.isLt hi
theorem exists_small_support_matching_packing {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (B : Set V)
    (C : Fin (2 * B.ncard + 1) → Set V) (hCB : ∀ i, C i ⊆ B)
    (hcomplete : ∀ x y, x ≠ y → y ∉ B → G.Adj x y)
    (hsize : 8 * B.ncard + 4 ≤ Fintype.card V) :
    ∃ f : Fin (2 * B.ncard + 1) ↪ V, (∀ i, f i ∉ B) ∧
      ∃ M : Fin (2 * B.ncard + 1) → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts = auxiliaryTarget (C i) (f i)) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) ∧
        (∀ x ∈ Set.range f, ∀ y ∈ Set.range f, x ≠ y → (⨆ i, (M i).spanningCoe).Adj x y) := by
  exact exists_matching_packing_with_auxiliary_clique G B B.ncard C hCB hcomplete (by omega)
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
omit [Fintype V] in
theorem matching_family_degree_add_absences [Finite V] (G : _root_.SimpleGraph V) (M : I →
  G.Subgraph)
    (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe)) (v : V) :
    ((⨆ i, (M i).spanningCoe).neighborSet v).ncard +
      (∑ i : I, if v ∈ (M i).verts then 0 else 1) = Fintype.card I := by
  classical
  let := Fintype.ofFinite V
  rw [matching_family_degree G M hM hdis v, ← sum_add_distrib]
  have hper : ∀ i : I, (if v ∈ (M i).verts then 1 else 0) +
      (if v ∈ (M i).verts then 0 else 1) = 1 := by
    intro i
    split_ifs <;> rfl
  simp only [hper, sum_const, card_univ, smul_eq_mul, mul_one]
omit [Fintype V] in
theorem residual_degree_bound_after_matching_family [Finite V] (G : _root_.SimpleGraph V)
    (M : I → G.Subgraph) (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe)) (D : ℕ)
    (hbudget : ∀ v, (G.neighborSet v).ncard +
      (∑ i : I, if v ∈ (M i).verts then 0 else 1) ≤ D + Fintype.card I) :
    ∀ v, ((G \ ⨆ i, (M i).spanningCoe).neighborSet v).ncard ≤ D := by
  classical
  let := Fintype.ofFinite V
  intro v
  have hU : (⨆ i, (M i).spanningCoe) ≤ G :=
    iSup_le (fun i _ _ h ↦ (show (M i).Adj _ _ from h).adj_sub)
  have hsub : (⨆ i, (M i).spanningCoe).neighborSet v ⊆ G.neighborSet v := fun _ h ↦ hU h
  have heq := Set.ncard_sdiff_add_ncard_of_subset hsub
  have hcovered := matching_family_degree_add_absences G M hM hdis v
  have hb := hbudget v
  rw [neighborSet_sdiff]
  omega
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
variable {V I : Type*} [Fintype V]
omit [Fintype V] in
theorem exists_edgeLabeling_of_matching_cover [Finite V] (G : _root_.SimpleGraph V)
    (F : I → _root_.SimpleGraph V)
    (hdegree : ∀ i v, ((F i).neighborSet v).ncard ≤ 1)
    (hcover : ∀ x y, G.Adj x y → ∃ i, (F i).Adj x y) :
    ∃ c : G.EdgeLabeling I,
      (∀ x y z (hxy : G.Adj x y) (hxz : G.Adj x z),
        c.get x y hxy = c.get x z hxz → y = z) ∧
      (∀ e : G.edgeSet, e.1 ∈ (F (c e)).edgeSet) := by
  classical
  let := Fintype.ofFinite V
  have hex : ∀ e : G.edgeSet, ∃ i, e.1 ∈ (F i).edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf x y =>
      obtain ⟨i, hi⟩ := hcover x y (by simpa only [mem_edgeSet] using he)
      exact ⟨i, by simpa only [mem_edgeSet] using hi⟩
  choose c hc using hex
  refine ⟨c, ?_, hc⟩
  intro x y z hxy hxz heq
  have hy : (F (c ⟨s(x, y), hxy⟩)).Adj x y := by
    simpa only [mem_edgeSet] using hc ⟨s(x, y), hxy⟩
  have hz : (F (c ⟨s(x, z), hxz⟩)).Adj x z := by
    simpa only [mem_edgeSet] using hc ⟨s(x, z), hxz⟩
  change c ⟨s(x, y), hxy⟩ = c ⟨s(x, z), hxz⟩ at heq
  rw [← heq] at hz
  exact (Set.ncard_le_one_iff_subsingleton.mp (hdegree _ x)) hy hz
omit [Fintype V] in
theorem exists_edgeLabeling_completing_matchings [Finite V] [Fintype I]
    (G : _root_.SimpleGraph V) (M : I → G.Subgraph)
    (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe)) (D : ℕ)
    (hbudget : ∀ v, (G.neighborSet v).ncard +
      (∑ i : I, if v ∈ (M i).verts then 0 else 1) ≤ D + Fintype.card I) :
    ∃ c : G.EdgeLabeling (I ⊕ Fin (D + 1)),
      (∀ x y z (hxy : G.Adj x y) (hxz : G.Adj x z),
        c.get x y hxy = c.get x z hxz → y = z) ∧
      (∀ (e : G.edgeSet) (i : I), c e = Sum.inl i → e.1 ∈ (M i).edgeSet) := by
  classical
  let := Fintype.ofFinite V
  let U := ⨆ i, (M i).spanningCoe
  let R := G \ U
  let : DecidableRel R.Adj := fun x y ↦ Classical.propDecidable (R.Adj x y)
  have hD : ∀ v, R.degree v ≤ D := by
    intro v
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
      residual_degree_bound_after_matching_family G M hM hdis D hbudget v
  obtain ⟨P, hPdegree, _, hPunion⟩ := Vizing.exists_matching_color_decomposition R D hD
  let F : I ⊕ Fin (D + 1) → _root_.SimpleGraph V := Sum.elim (fun i ↦ (M i).spanningCoe) P
  have hFdegree : ∀ i v, ((F i).neighborSet v).ncard ≤ 1 := by
    intro i v
    cases i with
    | inl i =>
      change ((M i).spanningCoe.neighborSet v).ncard ≤ 1
      rw [matching_neighbor_ncard G (M i) (hM i)]
      split_ifs <;> omega
    | inr i =>
      change ((P i).neighborSet v).ncard ≤ 1
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hPdegree i v
  have hFcover : ∀ x y, G.Adj x y → ∃ i, (F i).Adj x y := by
    intro x y hxy
    by_cases hU : U.Adj x y
    · obtain ⟨i, hi⟩ := iSup_adj.mp hU
      exact ⟨Sum.inl i, hi⟩
    · have hR : R.Adj x y := ⟨hxy, hU⟩
      rw [← hPunion] at hR
      obtain ⟨i, hi⟩ := iSup_adj.mp hR
      exact ⟨Sum.inr i, hi⟩
  obtain ⟨c, hc, hcF⟩ := exists_edgeLabeling_of_matching_cover G F hFdegree hFcover
  refine ⟨c, hc, ?_⟩
  intro e i he
  have h := hcF e
  rw [he] at h
  exact h
end Erdos19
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
theorem edgeColoring_of_large_part_and_pairLabeling [Finite V] {I K : Type*}
    (H J : SetHypergraph V)
    (hrest : ∀ e : H, e.1 ∉ J → e.1.ncard = 2)
    (large : J.EdgeColoring I) (pairs : H.twoGraph.EdgeLabeling (I ⊕ K))
    (hpairs : ∀ x y z (hxy : H.twoGraph.Adj x y) (hxz : H.twoGraph.Adj x z),
      pairs.get x y hxy = pairs.get x z hxz → y = z)
    (havoid : ∀ e : J, ∀ x ∈ e.1, ∀ y (hxy : H.twoGraph.Adj x y),
      pairs.get x y hxy ≠ Sum.inl (large.color e)) :
    Nonempty (H.EdgeColoring (I ⊕ K)) := by
  classical
  let := Fintype.ofFinite V
  let color : H → I ⊕ K := fun e ↦ if h : e.1 ∈ J then
    Sum.inl (large.color ⟨e.1, h⟩) else H.pairLabel pairs e (hrest e h)
  refine ⟨⟨color, ?_⟩⟩
  intro e f hef hinter hsame
  obtain ⟨x, hxe, hxf⟩ := hinter
  by_cases heJ : e.1 ∈ J <;> by_cases hfJ : f.1 ∈ J
  · have heq : large.color ⟨e.1, heJ⟩ = large.color ⟨f.1, hfJ⟩ := by
      simpa only [color, dif_pos heJ, dif_pos hfJ, Sum.inl.injEq] using hsame
    exact large.valid (fun h ↦ hef (Subtype.ext (congrArg (fun e : J ↦ e.1) h)))
      ⟨x, hxe, hxf⟩ heq
  · obtain ⟨y, hxy, hfxy⟩ := exists_pair_at (hrest f hfJ) hxf
    have hpair : H.twoGraph.Adj x y := ⟨hxy, hfxy ▸ f.2⟩
    have heq : pairs.get x y hpair = Sum.inl (large.color ⟨e.1, heJ⟩) := by
      have h := hsame.symm
      simpa only [color, dif_pos heJ, dif_neg hfJ,
        H.pairLabel_eq_get pairs f (hrest f hfJ) x y hpair hfxy] using h
    exact havoid ⟨e.1, heJ⟩ x hxe y hpair heq
  · obtain ⟨y, hxy, hexy⟩ := exists_pair_at (hrest e heJ) hxe
    have hpair : H.twoGraph.Adj x y := ⟨hxy, hexy ▸ e.2⟩
    have heq : pairs.get x y hpair = Sum.inl (large.color ⟨f.1, hfJ⟩) := by
      simpa only [color, dif_neg heJ, dif_pos hfJ,
        H.pairLabel_eq_get pairs e (hrest e heJ) x y hpair hexy] using hsame
    exact havoid ⟨f.1, hfJ⟩ x hxf y hpair heq
  · obtain ⟨y, hxy, hexy⟩ := exists_pair_at (hrest e heJ) hxe
    obtain ⟨z, hxz, hfxz⟩ := exists_pair_at (hrest f hfJ) hxf
    have hpairE : H.twoGraph.Adj x y := ⟨hxy, hexy ▸ e.2⟩
    have hpairF : H.twoGraph.Adj x z := ⟨hxz, hfxz ▸ f.2⟩
    have heq : pairs.get x y hpairE = pairs.get x z hpairF := by
      simpa only [color, dif_neg heJ, dif_neg hfJ,
        H.pairLabel_eq_get pairs e (hrest e heJ) x y hpairE hexy,
        H.pairLabel_eq_get pairs f (hrest f hfJ) x z hpairF hfxz] using hsame
    have hyz := hpairs x y z hpairE hpairF heq
    apply hef
    apply Subtype.ext
    rw [hexy, hfxz, hyz]
end SetHypergraph
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
theorem exists_edgeLabeling_from_matchings_and_residual
    {V I K : Type*} [Finite V] (G : _root_.SimpleGraph V)
    (M : I → G.Subgraph) (hM : ∀ i, (M i).IsMatching)
    (c₀ : (G \ ⨆ i, (M i).spanningCoe).EdgeLabeling K)
    (hc₀ : ∀ x y z (hxy : (G \ ⨆ i, (M i).spanningCoe).Adj x y)
      (hxz : (G \ ⨆ i, (M i).spanningCoe).Adj x z),
      c₀.get x y hxy = c₀.get x z hxz → y = z) :
    ∃ c : G.EdgeLabeling (I ⊕ K),
      (∀ x y z (hxy : G.Adj x y) (hxz : G.Adj x z),
        c.get x y hxy = c.get x z hxz → y = z) ∧
      (∀ (e : G.edgeSet) (i : I), c e = Sum.inl i → e.1 ∈ (M i).edgeSet) := by
  classical
  let := Fintype.ofFinite V
  let F : I ⊕ K → _root_.SimpleGraph V := Sum.elim (fun i ↦ (M i).spanningCoe) c₀.labelGraph
  have hFdegree : ∀ i v, ((F i).neighborSet v).ncard ≤ 1 := by
    intro i v
    cases i with
    | inl i =>
      change ((M i).spanningCoe.neighborSet v).ncard ≤ 1
      rw [matching_neighbor_ncard G (M i) (hM i)]
      split_ifs <;> omega
    | inr k =>
      apply Set.ncard_le_one_iff_subsingleton.mpr
      intro x hx y hy
      obtain ⟨hvx, hcx⟩ := (EdgeLabeling.labelGraph_adj v x).mp hx
      obtain ⟨hvy, hcy⟩ := (EdgeLabeling.labelGraph_adj v y).mp hy
      exact hc₀ v x y hvx hvy (hcx.trans hcy.symm)
  have hFcover : ∀ x y, G.Adj x y → ∃ i, (F i).Adj x y := by
    intro x y hxy
    by_cases hused : (⨆ i, (M i).spanningCoe).Adj x y
    · obtain ⟨i, hi⟩ := iSup_adj.mp hused
      exact ⟨Sum.inl i, hi⟩
    · have hR : (G \ ⨆ i, (M i).spanningCoe).Adj x y := ⟨hxy, hused⟩
      refine ⟨Sum.inr (c₀.get x y hR), ?_⟩
      exact (EdgeLabeling.labelGraph_adj x y).mpr ⟨hR, rfl⟩
  obtain ⟨c, hc, hclass⟩ := exists_edgeLabeling_of_matching_cover G F hFdegree hFcover
  refine ⟨c, hc, ?_⟩
  intro e i he
  have h := hclass e
  rw [he] at h
  exact h
namespace SetHypergraph
theorem edgeColorable_of_avoiding_matching_family_core {V : Type*} [Fintype V]
    (H J : SetHypergraph V)
    (hrest : ∀ e : H, e.1 ∉ J → e.1.ncard = 2) (m D : ℕ) (hD : 0 < D)
    (large : J.EdgeColoring (Fin m)) (M : Fin m → H.twoGraph.Subgraph)
    (hM : ∀ i, (M i).IsMatching)
    (havoid : ∀ e : J, ∀ x ∈ e.1, x ∉ (M (large.color e)).verts)
    (hdegree : ∀ v, (H.twoGraph \ ⨆ i, (M i).spanningCoe).degree v ≤ D)
    (hcore : Vizing.HasMatchingDegreeCore (H.twoGraph \ ⨆ i, (M i).spanningCoe) D) :
    H.EdgeColorable (m + D) := by
  let R := H.twoGraph \ ⨆ i, (M i).spanningCoe
  let : DecidableRel R.Adj := fun x y ↦ Classical.propDecidable (R.Adj x y)
  have hdegree' : ∀ v, R.degree v ≤ D := by
    intro v
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hdegree v
  have hcore' : Vizing.HasMatchingDegreeCore R D := by
    intro x y z hx hxy hxz hy hz
    apply hcore x y z
    · simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hx
    · exact hxy
    · exact hxz
    · simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hy
    · simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hz
  obtain ⟨c₀, hc₀⟩ := Vizing.exists_edgeLabeling_of_matching_core R D hD hdegree' hcore'
  obtain ⟨pairs, hpairs, hclasses⟩ :=
    exists_edgeLabeling_from_matchings_and_residual H.twoGraph M hM c₀ hc₀
  obtain ⟨color⟩ := H.edgeColoring_of_large_part_and_pairLabeling J hrest large pairs hpairs (by
    intro e x hx y hxy hcolor
    have hclass := hclasses ⟨s(x, y), hxy⟩ (large.color e) hcolor
    have hadj : (M (large.color e)).Adj x y := Subgraph.mem_edgeSet.mp hclass
    exact havoid e x hx hadj.fst_mem)
  refine ⟨⟨fun e ↦ finSumFinEquiv (color.color e), ?_⟩⟩
  intro e f hef hinter heq
  exact color.valid hef hinter (finSumFinEquiv.injective heq)
end SetHypergraph
end Erdos19
end

section
namespace Erdos19
open _root_.SimpleGraph
open scoped Classical
theorem residual_matching_core_of_auxiliary_targets {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (m : ℕ) (hm : m < Fintype.card V)
    (C : Fin m → Set V) (f : Fin m ↪ V) (M : Fin m → G.Subgraph)
    (hM : ∀ i, (M i).IsMatching ∧ (M i).verts = auxiliaryTarget (C i) (f i))
    (hdis : Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe))
    (hbudget : ∀ v, (G.neighborSet v).ncard +
      (∑ i : Fin m, if v ∈ C i then 1 else 0) ≤ Fintype.card V - 1)
    (hcover : ∀ x ∈ Set.range f, ∀ y ∈ Set.range f, x ≠ y →
      (⨆ i, (M i).spanningCoe).Adj x y) :
    (∀ v, (G \ ⨆ i, (M i).spanningCoe).degree v ≤ Fintype.card V - m) ∧
    Vizing.HasMatchingDegreeCore (G \ ⨆ i, (M i).spanningCoe) (Fintype.card V - m) := by
  let U := ⨆ i, (M i).spanningCoe
  let R := G \ U
  have hUG : U ≤ G := iSup_le (fun i ↦ (M i).spanningCoe_le)
  have hpointwise : ∀ v, (R.neighborSet v).ncard + m ≤
      Fintype.card V - 1 + if v ∈ Set.range f then 1 else 0 := by
    intro v
    have hmiss := auxiliaryTarget_omission_bound C f f.injective v
    have hmiss' : (∑ i : Fin m, if v ∈ (M i).verts then 0 else 1) ≤
        (∑ i : Fin m, if v ∈ C i then 1 else 0) + if v ∈ Set.range f then 1 else 0 := by
      simpa only [fun i ↦ (hM i).2] using hmiss
    have hcount := matching_family_degree_add_absences G M (fun i ↦ (hM i).1) hdis v
    simp only [Fintype.card_fin] at hcount
    have hsplit : (R.neighborSet v).ncard + (U.neighborSet v).ncard = (G.neighborSet v).ncard := by
      rw [neighborSet_sdiff]
      exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h ↦ hUG h)
    have hb := hbudget v
    change (U.neighborSet v).ncard + _ = m at hcount
    omega
  have hdegree : ∀ v, (R.neighborSet v).ncard ≤ Fintype.card V - m := by
    intro v
    have h := hpointwise v
    split_ifs at h <;> omega
  have hhigh : ∀ v, (R.neighborSet v).ncard = Fintype.card V - m → v ∈ Set.range f := by
    intro v hv
    by_contra hnot
    have h := hpointwise v
    rw [if_neg hnot] at h
    omega
  constructor
  · intro v
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hdegree v
  · intro x y z hx hxy _ hy _
    have hx' : (R.neighborSet x).ncard = Fintype.card V - m := by
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hx
    have hy' : (R.neighborSet y).ncard = Fintype.card V - m := by
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hy
    exact (hxy.2 (hcover x (hhigh x hx') y (hhigh y hy') hxy.1.ne)).elim
end Erdos19
end

section
namespace Erdos19.SetHypergraph
theorem edgeColorable_support_add_div_add_one {V : Type*} [Finite V]
    (H : SetHypergraph V) (B : Set V) (hlinear : H.IsLinear)
    (r : ℕ) (hr : 2 ≤ r) (hmin : ∀ e : H, r ≤ e.1.ncard) (hsupport : ∀ e : H, e.1 ⊆ B) :
    H.EdgeColorable (B.ncard + B.ncard / (r - 1) + 1) := by
  classical
  let := Fintype.ofFinite V
  let J := H.onVertexSet B
  have himage : J.vertexImage Subtype.val = H :=
    H.vertexImage_onVertexSet_eq B (fun e he ↦ hsupport ⟨e, he⟩)
  have hJlinear : J.IsLinear := by
    apply (J.vertexImage_isLinear_iff Subtype.val Subtype.val_injective).mp
    simpa only [himage] using hlinear
  have hJmin : ∀ e : J, r ≤ e.1.ncard := by
    intro e
    have h := hmin ⟨Subtype.val '' e.1, e.2⟩
    simpa only [Set.ncard_image_of_injective _ Subtype.val_injective] using h
  have hc := J.edgeColorable_card_add_div_add_one hJlinear r hr hJmin
  rw [Set.fintypeCard_eq_ncard] at hc
  have hc' := (J.vertexImage_edgeColorable_iff Subtype.val Subtype.val_injective _).mpr hc
  simpa only [himage] using hc'
theorem edgeColorable_two_mul_support_add_one {V : Type*} [Finite V]
    (H : SetHypergraph V) (B : Set V) (hlinear : H.IsLinear)
    (hmin : ∀ e : H, 2 ≤ e.1.ncard) (hsupport : ∀ e : H, e.1 ⊆ B) :
    H.EdgeColorable (2 * B.ncard + 1) := by
  classical
  let := Fintype.ofFinite V
  have h := H.edgeColorable_support_add_div_add_one B hlinear 2 le_rfl hmin hsupport
  simpa only [Nat.reduceSub, Nat.div_one, ← two_mul] using h
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open scoped Classical
theorem twoGraph_adj_of_outside_large_support {V : Type*} [Finite V]
    (H : SetHypergraph V) (hcomplete : H.IsPairComplete)
    (hsize : ∀ e : H, 2 ≤ e.1.ncard) {x y : V} (hxy : x ≠ y)
    (hy : y ∉ H.largePart.vertexSupport) : H.twoGraph.Adj x y := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨e, he, hx, hye⟩ := hcomplete x y hxy
  have hsmall : e.ncard = 2 := by
    have hmin := hsize ⟨e, he⟩
    change 2 ≤ e.ncard at hmin
    have hnot : ¬3 ≤ e.ncard := fun h ↦ hy ⟨⟨e, he, h⟩, hye⟩
    omega
  have heq := eq_pair_of_ncard_eq_two hsmall hxy hx hye
  exact ⟨hxy, heq ▸ he⟩
theorem edgeColorable_of_auxiliary_palette {V : Type*} [Fintype V]
    (H : SetHypergraph V) (hlinear : H.IsLinear) (hcomplete : H.IsPairComplete)
    (hsize : ∀ e : H, 2 ≤ e.1.ncard) (t : ℕ)
    (large : H.largePart.EdgeColoring (Fin (2 * t + 1)))
    (hsmall : 2 * H.largePart.vertexSupport.ncard + 3 * (2 * t + 1) + 1 ≤ Fintype.card V) :
    H.EdgeColorable (Fintype.card V) := by
  classical
  let B := H.largePart.vertexSupport
  let q := 2 * t + 1
  have hq : q < Fintype.card V := by dsimp only [q, B]; omega
  let C := H.largePart.colorCovered large
  have hCB : ∀ i, C i ⊆ B := by
    intro i v hv
    obtain ⟨e, _, he⟩ := hv
    exact ⟨e, he⟩
  obtain ⟨f, _, M, hM, hdis, hcover⟩ :=
    exists_matching_packing_with_auxiliary_clique H.twoGraph B t C hCB
    (fun x y hxy hy ↦ H.twoGraph_adj_of_outside_large_support hcomplete hsize hxy hy) hsmall
  have hbudget : ∀ v, (H.twoGraph.neighborSet v).ncard +
      (∑ i : Fin q, if v ∈ C i then 1 else 0) ≤ Fintype.card V - 1 := by
    intro v
    have h := H.large_coloring_parity_degree_budget hlinear hcomplete hsize large v
    change (H.twoGraph.neighborSet v).ncard + (∑ i : Fin q, if v ∈ C i then 1 else 0) + _ ≤ _ at h
    omega
  obtain ⟨hdegree, hcore⟩ := residual_matching_core_of_auxiliary_targets H.twoGraph q hq C f M
    hM hdis hbudget hcover
  have hrest : ∀ e : H, e.1 ∉ H.largePart → e.1.ncard = 2 := by
    intro e he
    have hmin := hsize e
    have hnot : ¬3 ≤ e.1.ncard := fun h ↦ he ⟨e.2, h⟩
    omega
  have havoid : ∀ e : H.largePart, ∀ x ∈ e.1, x ∉ (M (large.color e)).verts := by
    intro e x hx hMx
    rw [(hM (large.color e)).2] at hMx
    exact auxiliaryTarget_subset _ _ hMx ⟨e, rfl, hx⟩
  have hc := H.edgeColorable_of_avoiding_matching_family_core H.largePart hrest q
    (Fintype.card V - q) (by omega) large M (fun i ↦ (hM i).1) havoid hdegree hcore
  have hpalette : q + (Fintype.card V - q) = Fintype.card V := by omega
  simpa only [hpalette] using hc
theorem edgeColorable_of_small_large_support {V : Type*} [Fintype V]
    (H : SetHypergraph V) (hlinear : H.IsLinear) (hcomplete : H.IsPairComplete)
    (hsize : ∀ e : H, 2 ≤ e.1.ncard)
    (hsmall : 8 * H.largePart.vertexSupport.ncard + 4 ≤ Fintype.card V) :
    H.EdgeColorable (Fintype.card V) := by
  have hJH : H.largePart ⊆ H := fun _ h ↦ h.1
  obtain ⟨large⟩ := H.largePart.edgeColorable_two_mul_support_add_one H.largePart.vertexSupport
    (hlinear.mono hJH) (fun e ↦ by have h := e.2.2; omega) (fun e v hv ↦ ⟨e, hv⟩)
  exact H.edgeColorable_of_auxiliary_palette hlinear hcomplete hsize
    H.largePart.vertexSupport.ncard large (by omega)
theorem edgeColorable_of_support_at_most_eighth {V : Type*} [Fintype V]
    (H : SetHypergraph V) (hlinear : H.IsLinear) (hcomplete : H.IsPairComplete)
    (hsize : ∀ e : H, 2 ≤ e.1.ncard) (hn : 0 < Fintype.card V)
    (hsmall : 8 * H.largePart.vertexSupport.ncard ≤ Fintype.card V) :
    H.EdgeColorable (Fintype.card V) := by
  classical
  let B := H.largePart.vertexSupport
  by_cases hBzero : B.ncard = 0
  · have hBempty : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp hBzero
    have : Nonempty V := Fintype.card_pos_iff.mp hn
    apply H.edgeColorable_of_edge_ncard_le_two hlinear
    intro e
    by_contra he
    have h3 : 3 ≤ e.1.ncard := by omega
    obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite e.1)).mp (by omega : 0 < e.1.ncard)
    have hvB : v ∈ B := ⟨⟨e.1, e.2, h3⟩, hv⟩
    rw [hBempty] at hvB
    exact hvB
  · have hBthree : 3 ≤ B.ncard := by
      obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite B)).mp (by omega : 0 < B.ncard)
      obtain ⟨e, _⟩ := hv
      have hsub : e.1 ⊆ B := fun x hx ↦ ⟨e, hx⟩
      exact e.2.2.trans (Set.ncard_le_ncard hsub)
    have hJH : H.largePart ⊆ H := fun _ h ↦ h.1
    have hc := H.largePart.edgeColorable_support_add_div_add_one B (hlinear.mono hJH) 3
      (by omega) (fun e ↦ e.2.2) (fun e v hv ↦ ⟨e, hv⟩)
    have hpalette : B.ncard + B.ncard / (3 - 1) + 1 ≤ 2 * (B.ncard - 1) + 1 := by omega
    obtain ⟨large⟩ := hc.mono hpalette
    apply H.edgeColorable_of_auxiliary_palette hlinear hcomplete hsize (B.ncard - 1) large
    change 2 * B.ncard + 3 * (2 * (B.ncard - 1) + 1) + 1 ≤ _
    change 8 * B.ncard ≤ _ at hsmall
    omega
end Erdos19.SetHypergraph
end

section
namespace Erdos19
theorem exists_injective_mem_of_bounded_forbidden
    {I K : Type*} [Fintype I] [DecidableEq K]
    (P : Finset K) (L : I → Finset K) (a : ℕ)
    (hpalette : Fintype.card I ≤ P.card)
    (hlist : ∀ i, a ≤ (L i).card)
    (hforbidden : ∀ c ∈ P,
      ((Finset.univ : Finset I).filter fun i ↦ c ∉ L i).card ≤ a) :
    ∃ f : I → K, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp
  intro S
  by_cases hsmall : S.card ≤ a
  · by_cases hS : S.Nonempty
    · obtain ⟨i, hi⟩ := hS
      exact hsmall.trans ((hlist i).trans
        (Finset.card_le_card (Finset.subset_biUnion_of_mem L hi)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  · have hP : P ⊆ S.biUnion L := by
      intro c hc
      by_contra hnot
      have hsub : S ⊆ (Finset.univ : Finset I).filter fun i ↦ c ∉ L i := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        intro hci
        exact hnot (Finset.mem_biUnion.mpr ⟨i, hi, hci⟩)
      exact hsmall ((Finset.card_le_card hsub).trans (hforbidden c hc))
    exact (Finset.card_le_univ S).trans
      (hpalette.trans (Finset.card_le_card hP))
end Erdos19
end

section
namespace Erdos19
open Finset
open scoped Classical
theorem exists_even_targets_with_distinct_corrections
    {V I : Type*} [Finite V] [Fintype I] (U : Set V) (C : I → Set V)
    (hCU : ∀ i, C i ⊆ U)
    (hroom : ∀ i, Fintype.card I + (C i).ncard ≤ U.ncard) :
    ∃ A : I → Set V,
      (∀ i, Even (A i).ncard ∧ A i ⊆ (C i)ᶜ ∧ (A i)ᶜ ⊆ U ∧
        (A i)ᶜ.ncard ≤ (C i).ncard + 1) ∧
      (∀ v, (∑ i : I, if v ∈ A i then 0 else 1) ≤
        (∑ i : I, if v ∈ C i then 1 else 0) + if v ∈ U then 1 else 0) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨f, hf, hmem⟩ := exists_injective_mem_of_card_le
    (fun i ↦ (U \ C i).toFinset) (fun i ↦ by
      rw [Set.toFinset_card, Set.fintypeCard_eq_ncard, Set.ncard_sdiff (hCU i)]
      have h := hroom i
      omega)
  have hfU : ∀ i, f i ∈ U := fun i ↦ (Set.mem_toFinset.mp (hmem i)).1
  have hfC : ∀ i, f i ∉ C i := fun i ↦ (Set.mem_toFinset.mp (hmem i)).2
  let A : I → Set V := fun i ↦ if Even (C i)ᶜ.ncard then (C i)ᶜ else (C i)ᶜ \ {f i}
  have hAsub : ∀ i, A i ⊆ (C i)ᶜ := by
    intro i
    dsimp only [A]
    split_ifs
    · exact Set.Subset.rfl
    · exact Set.sdiff_subset
  have hAsup : ∀ i, (C i)ᶜ \ {f i} ⊆ A i := by
    intro i
    dsimp only [A]
    split_ifs
    · exact Set.sdiff_subset
    · exact Set.Subset.rfl
  have hcompl : ∀ i, (A i)ᶜ ⊆ C i ∪ {f i} := by
    intro i v hv
    by_cases hvC : v ∈ C i
    · exact Or.inl hvC
    · right
      by_contra hvf
      exact hv (hAsup i ⟨hvC, hvf⟩)
  refine ⟨A, ?_, ?_⟩
  · intro i
    refine ⟨?_, hAsub i, ?_, ?_⟩
    · dsimp only [A]
      split_ifs with heven
      · exact heven
      · rw [Set.ncard_sdiff_singleton_of_mem (hfC i)]
        rw [Nat.even_iff]
        have h := Nat.not_even_iff.mp heven
        omega
    · intro v hv
      rcases hcompl i hv with hvC | hvf
      · exact hCU i hvC
      · rw [Set.mem_singleton_iff] at hvf
        exact hvf ▸ hfU i
    · exact (Set.ncard_le_ncard (hcompl i)).trans (by
        simpa only [Set.ncard_singleton] using Set.ncard_union_le (C i) {f i})
  · intro v
    have hper : ∀ i : I, (if v ∈ A i then 0 else 1) ≤
        (if v ∈ C i then 1 else 0) + (if v = f i then 1 else 0) := by
      intro i
      by_cases hvA : v ∈ A i
      · simp only [hvA, ↓reduceIte, zero_le]
      · have h := hcompl i hvA
        rcases h with h | h
        · simp only [hvA, h, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
        · have heq : v = f i := h
          rw [if_neg hvA, if_pos heq]
          omega
    have hfiber : (∑ i : I, if v = f i then 1 else 0) ≤ if v ∈ U then 1 else 0 := by
      by_cases hvU : v ∈ U
      · rw [if_pos hvU]
        simp only [sum_boole]
        apply card_le_one.mpr
        intro i hi j hj
        apply hf
        exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
      · rw [if_neg hvU]
        have hn : ∀ i, v ≠ f i := fun i h ↦ hvU (h ▸ hfU i)
        simp only [hn, ↓reduceIte, sum_const_zero, le_refl]
    have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) ↦ hper i)
    rw [sum_add_distrib] at hs
    exact hs.trans (Nat.add_le_add_left hfiber _)
end Erdos19
end

section
namespace Erdos19
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem eventually_matching_packing_avoiding (zeta : ℝ) (hzeta : 0 < zeta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - zeta) * n →
      ∀ U : Set (Fin n), ∀ C : Fin m → Set (Fin n),
      (∀ i, C i ⊆ U) → (∀ i, m + (C i).ncard ≤ U.ncard) →
      (∀ i, ((C i).ncard : ℝ) ≤ delta * n) →
      (∀ v, ((∑ i : Fin m, (if v ∈ C i then 1 else 0) : ℕ) : ℝ) ≤ delta * n) →
      ∃ M : Fin m → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts ⊆ (C i)ᶜ) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) ∧
        (∀ v, (∑ i : Fin m, if v ∈ (M i).verts then 0 else 1) ≤
          (∑ i : Fin m, if v ∈ C i then 1 else 0) + if v ∈ U then 1 else 0) := by
  classical
  obtain ⟨delta₀, hd₀, N₀, hN₀⟩ := eventually_prescribed_matching_packing_fin zeta hzeta
  let delta := delta₀ / 2
  have hd : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / delta)
  refine ⟨delta, hd, max N₀ N₁, ?_⟩
  intro n hn G hG m hm U C hCU hroom hsmall habs
  have hnR : (0 : ℝ) ≤ n := by positivity
  have hN₁n : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right N₀ N₁).trans hn
  have hunit : 1 ≤ delta * n := by
    have h : 1 / delta ≤ (n : ℝ) := (hN₁.trans_le hN₁n).le
    have h' := (div_le_iff₀ hd).mp h
    nlinarith only [h']
  have hrel : delta₀ * n = delta * n + delta * n := by dsimp only [delta]; ring
  have hG₀ : ∀ v, (1 - delta₀) * n ≤ (G.degree v : ℝ) := by
    intro v
    have hv := hG v
    have hdnonneg := mul_nonneg hd.le hnR
    nlinarith only [hv, hrel, hdnonneg]
  obtain ⟨A, hA, hAcnt⟩ := exists_even_targets_with_distinct_corrections U C hCU
    (fun i ↦ by simpa only [Fintype.card_fin] using hroom i)
  have hsmallA : ∀ i, ((A i)ᶜ.ncard : ℝ) ≤ delta₀ * n := by
    intro i
    have h : ((A i)ᶜ.ncard : ℝ) ≤ (C i).ncard + 1 := by exact_mod_cast (hA i).2.2.2
    have hs := hsmall i
    nlinarith only [h, hs, hunit, hrel]
  have habsA : ∀ v, ((∑ i : Fin m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤ delta₀ * n := by
    intro v
    have hnat : (∑ i : Fin m, if v ∈ A i then 0 else 1) ≤
        (∑ i : Fin m, if v ∈ C i then 1 else 0) + 1 := by
      have h := hAcnt v
      split_ifs at h <;> omega
    have h : ((∑ i : Fin m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤
        (∑ i : Fin m, (if v ∈ C i then 1 else 0) : ℕ) + 1 := by exact_mod_cast hnat
    have hv := habs v
    nlinarith only [h, hv, hunit, hrel]
  obtain ⟨M, hM, hdis⟩ := hN₀ n ((le_max_left _ _).trans hn) G hG₀ m hm A
    (fun i ↦ (hA i).1) hsmallA habsA
  refine ⟨M, fun i ↦ ⟨(hM i).1, (hM i).2 ▸ (hA i).2.1⟩, hdis, ?_⟩
  intro v
  simpa only [fun i ↦ (hM i).2] using hAcnt v
end Erdos19
end

section
namespace Erdos19.SetHypergraph
open Finset
open _root_.SimpleGraph
open scoped Classical
theorem edgeColorable_of_avoiding_matching_family {V : Type*} [Finite V]
    (H J : SetHypergraph V)
    (hrest : ∀ e : H, e.1 ∉ J → e.1.ncard = 2) (m D : ℕ)
    (large : J.EdgeColoring (Fin m)) (M : Fin m → H.twoGraph.Subgraph)
    (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe))
    (havoid : ∀ e : J, ∀ x ∈ e.1, x ∉ (M (large.color e)).verts)
    (hbudget : ∀ v, (H.twoGraph.neighborSet v).ncard +
      (∑ i : Fin m, if v ∈ (M i).verts then 0 else 1) ≤ D + m) :
    H.EdgeColorable (m + (D + 1)) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨pairs, hpairs, hclasses⟩ := exists_edgeLabeling_completing_matchings
    H.twoGraph M hM hdis D (by simpa only [Fintype.card_fin] using hbudget)
  obtain ⟨color⟩ := H.edgeColoring_of_large_part_and_pairLabeling J hrest large pairs hpairs (by
    intro e x hx y hxy hcolor
    have hclass := hclasses ⟨s(x, y), hxy⟩ (large.color e) hcolor
    have hadj : (M (large.color e)).Adj x y := Subgraph.mem_edgeSet.mp hclass
    exact havoid e x hx hadj.fst_mem)
  refine ⟨⟨fun e ↦ finSumFinEquiv (color.color e), ?_⟩⟩
  intro e f hef hinter heq
  exact color.valid hef hinter (finSumFinEquiv.injective heq)
theorem eventually_extend_coloring_with_sparse_classes (zeta : ℝ) (hzeta : 0 < zeta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ H J : SetHypergraph (Fin n), J ⊆ H →
      (∀ e : H, e.1 ∉ J → e.1.ncard = 2) →
      (∀ v, (1 - delta) * n ≤ (H.twoGraph.degree v : ℝ)) →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - zeta) * n →
      ∀ large : J.EdgeColoring (Fin m), ∀ U : Set (Fin n), ∀ C : Fin m → Set (Fin n),
      (∀ e : J, e.1 ⊆ C (large.color e)) →
      (∀ i, C i ⊆ U) → (∀ i, m + (C i).ncard ≤ U.ncard) →
      (∀ i, ((C i).ncard : ℝ) ≤ delta * n) →
      (∀ v, ((∑ i : Fin m, (if v ∈ C i then 1 else 0) : ℕ) : ℝ) ≤ delta * n) →
      (∀ v, (H.twoGraph.neighborSet v).ncard +
        (∑ i : Fin m, if v ∈ C i then 1 else 0) + (if v ∈ U then 1 else 0) ≤ n - 1) →
      H.EdgeColorable n := by
  classical
  obtain ⟨delta, hd, N₀, hN₀⟩ := eventually_matching_packing_avoiding zeta hzeta
  refine ⟨delta, hd, max N₀ 1, ?_⟩
  intro n hn H J _ hrest hG m hm large U C hcovered hCU hroom hsmall habs hbudget
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hmn : m < n := by
    have hprod := mul_pos hzeta hnR
    have h : (m : ℝ) < n := by nlinarith only [hm, hprod]
    exact_mod_cast h
  obtain ⟨M, hM, hdis, hcnt⟩ := hN₀ n ((le_max_left _ _).trans hn) H.twoGraph hG
    m hm U C hCU hroom hsmall habs
  have havoid : ∀ e : J, ∀ x ∈ e.1, x ∉ (M (large.color e)).verts := by
    intro e x hx hMx
    exact (hM (large.color e)).2 hMx (hcovered e hx)
  have hbudgetM : ∀ v, (H.twoGraph.neighborSet v).ncard +
      (∑ i : Fin m, if v ∈ (M i).verts then 0 else 1) ≤ (n - m - 1) + m := by
    intro v
    have hb := hbudget v
    have hc := hcnt v
    omega
  have hcolor := H.edgeColorable_of_avoiding_matching_family J hrest m (n - m - 1)
    large M (fun i ↦ (hM i).1) hdis havoid hbudgetM
  have hpalette : m + (n - m - 1 + 1) = n := by omega
  simpa only [hpalette] using hcolor
end Erdos19.SetHypergraph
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
theorem edgeColorable_of_finiteModel (H : SetHypergraph X) (q : ℕ)
    (hc : Nonempty (H.finiteModel.EdgeColoring q)) : H.EdgeColorable q := by
  classical
  obtain ⟨c⟩ := hc
  exact ⟨H.edgeColoringOfFiniteModel c⟩
theorem finiteModel_edgeDegree_le_div [DecidableEq X] (H : SetHypergraph X)
    (hlinear : H.IsLinear) (k : ℕ) (hk : 2 ≤ k)
    (hmin : ∀ e : H, k ≤ e.val.ncard) (x : X) :
    H.finiteModel.edgeDegree x ≤ (Fintype.card X - 1) / (k - 1) := by
  rw [H.finiteModel_edgeDegree]
  exact H.incidentEdges_ncard_le_div_of_min_size hlinear x k hk hmin
theorem finiteModel_covered_card [DecidableEq X] (H : SetHypergraph X)
    {A : Type*} [DecidableEq A] (c : H → A) (a : A) :
    ((univ.filter fun e ↦ c e = a).biUnion H.finiteModel.support).card =
      (H.coveredVertices {e : H | c e = a}).ncard := by
  classical
  have hset : (↑((univ.filter fun e ↦ c e = a).biUnion H.finiteModel.support) : Set X) =
      H.coveredVertices {e : H | c e = a} := by
    ext x
    simp only [mem_coe, mem_biUnion, mem_filter, mem_univ, true_and,
      H.finiteModel_mem_support, coveredVertices, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [← hset, Set.ncard_coe_finset]
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Erdos76 Erdos76.FiniteHypergraph
theorem eventually_bounded_rank_approximate
    (r k : ℕ) (hr : 0 < r) (hk : 2 ≤ k) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : SetHypergraph (Fin n), H.IsLinear →
      (∀ e : H, k ≤ e.val.ncard) → (∀ e : H, e.val.ncard ≤ r) →
      ∃ q : ℕ, 0 < q ∧
        (q : ℝ) ≤ (1 + epsilon) * (((n - 1) / (k - 1) : ℕ) : ℝ) ∧
        H.EdgeColorable q := by
  classical
  obtain ⟨delta, hdelta, D₀, hround⟩ :=
    Erdos19.bounded_approximate_edgeColoring r hr epsilon hepsilon
  obtain ⟨D₁, hD₁⟩ := exists_nat_gt (1 / delta)
  let Dmin := max D₀ D₁
  refine ⟨(k - 1) * Dmin + 1, ?_⟩
  intro n hn H hlinear hmin hmax
  let D := (n - 1) / (k - 1)
  have hDmin : Dmin ≤ D := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mpr
    have hprod : (k - 1) * Dmin ≤ n - 1 := by omega
    simpa only [Nat.mul_comm] using hprod
  have hD₀ : D₀ ≤ D := (le_max_left _ _).trans hDmin
  have hD₁le : D₁ ≤ D := (le_max_right _ _).trans hDmin
  have hratio : 1 / delta < (D : ℝ) := hD₁.trans_le (by exact_mod_cast hD₁le)
  have hdeltaD : 1 < delta * (D : ℝ) := by
    have h := (div_lt_iff₀ hdelta).mp hratio
    nlinarith
  have hbound : H.finiteModel.IsBounded r := by
    intro e
    simpa only [H.finiteModel_support_card] using hmax e
  have hdeg : ∀ v ∈ H.finiteModel.vertexSet, H.finiteModel.edgeDegree v ≤ D := by
    intro v _
    simpa only [Fintype.card_fin] using H.finiteModel_edgeDegree_le_div hlinear k hk hmin v
  have hpair : ∀ u ∈ H.finiteModel.vertexSet, ∀ v ∈ H.finiteModel.vertexSet, u ≠ v →
      (H.finiteModel.edgePairDegree u v : ℝ) < delta * (D : ℝ) := by
    intro u _ v _ huv
    have hle : (H.finiteModel.edgePairDegree u v : ℝ) ≤ 1 := by
      exact_mod_cast H.finiteModel_edgePairDegree_le_one hlinear huv
    exact hle.trans_lt hdeltaD
  obtain ⟨q, hq, hqbound, hc⟩ := hround (Fin n) H H.finiteModel D hD₀ hbound hdeg hpair
  exact ⟨q, hq, hqbound, H.edgeColorable_of_finiteModel q hc⟩
theorem eventually_bounded_rank_min_three
    (r : ℕ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : SetHypergraph (Fin n), H.IsLinear →
      (∀ e : H, 3 ≤ e.val.ncard) → (∀ e : H, e.val.ncard ≤ r) →
      ∃ q : ℕ, 4 * q ≤ 3 * n ∧ H.EdgeColorable q := by
  obtain ⟨N, hN⟩ := eventually_bounded_rank_approximate r 3 hr (by norm_num)
    (1 / 2) (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn H hlinear hmin hmax
  obtain ⟨q, _, hq, hc⟩ := hN n hn H hlinear hmin hmax
  have hdiv : 2 * ((n - 1) / 2) ≤ n := (Nat.mul_div_le (n - 1) 2).trans (by omega)
  have hdivR : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hdiv
  have hqR : (4 : ℝ) * q ≤ 3 * n := by
    norm_num at hq
    linarith
  exact ⟨q, by exact_mod_cast hqR, hc⟩
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
theorem eventually_small_pair_volume_min_three (h : ℕ) (hh : 1 ≤ h) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : SetHypergraph (Fin n), H.IsLinear →
      (∀ e : H, 3 ≤ e.1.ncard) →
      (32 * h ^ 2 * (1 + 4 * h * (1 + 4 * h))) *
        (∑ e : H, e.1.ncard * (e.1.ncard - 1)) < n ^ 2 →
      ∃ q : ℕ, 2 * h * q ≤ (h + 6) * n ∧ H.EdgeColorable q := by
  classical
  have hhpos : 0 < h := by omega
  have hhR : (0 : ℝ) < h := by exact_mod_cast hhpos
  obtain ⟨N₀, hN₀⟩ := eventually_bounded_rank_approximate (4 * h) 3
    (by omega) (by norm_num) (2 / (h : ℝ)) (by positivity)
  refine ⟨max N₀ (5 * h), ?_⟩
  intro n hn H hlinear hmin hvolume
  let A : SetHypergraph (Fin n) := {e | e ∈ H ∧ e.ncard ≤ 4 * h}
  let B : SetHypergraph (Fin n) := {e | e ∈ H ∧ 4 * h < e.ncard}
  have hAH : A ⊆ H := fun _ he ↦ he.1
  have hBH : B ⊆ H := fun _ he ↦ he.1
  have hAlinear : A.IsLinear := hlinear.mono hAH
  have hBlinear : B.IsLinear := hlinear.mono hBH
  obtain ⟨p, _, hp, hpc⟩ := hN₀ n ((le_max_left _ _).trans hn) A hAlinear
    (fun e ↦ hmin ⟨e.1, e.2.1⟩) (fun e ↦ e.2.2)
  have hpNat : 2 * h * p ≤ (h + 2) * n := by
    have hdNat : 2 * ((n - 1) / 2) ≤ n :=
      (Nat.mul_div_le (n - 1) 2).trans (Nat.sub_le _ _)
    have hd : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hdNat
    have hpR : (2 : ℝ) * h * p ≤ (h + 2) * n := by
      calc
        (2 : ℝ) * h * p ≤ (2 : ℝ) * h *
            ((1 + 2 / (h : ℝ)) * (((n - 1) / 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = (h + 2) * ((2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ)) := by
          field_simp
        _ ≤ (h + 2) * n := mul_le_mul_of_nonneg_left hd (by positivity)
    exact_mod_cast hpR
  have hBvolume : (32 * h ^ 2 * (1 + 4 * h * (1 + 4 * h))) *
      (∑ e : B, e.1.ncard * (e.1.ncard - 1)) < (Fintype.card (Fin n)) ^ 2 := by
    simpa only [Fintype.card_fin] using
      (Nat.mul_le_mul_left _ (sum_pair_weight_mono hBH)).trans_lt hvolume
  have hBc : B.EdgeColorable (2 * n / h) := by
    simpa only [Fintype.card_fin] using B.edgeColorable_of_small_pair_volume_le_two_div
      hBlinear h hh (by simpa only [Fintype.card_fin] using (le_max_right _ _).trans hn)
      (fun e ↦ by have := e.2.2; omega) hBvolume
  have hunion : A ∪ B = H := by
    ext e
    change ((e ∈ H ∧ e.ncard ≤ 4 * h) ∨ (e ∈ H ∧ 4 * h < e.ncard)) ↔ e ∈ H
    constructor
    · rintro (he | he) <;> exact he.1
    · intro he
      by_cases hsize : e.ncard ≤ 4 * h
      · exact Or.inl ⟨he, hsize⟩
      · exact Or.inr ⟨he, lt_of_not_ge hsize⟩
  refine ⟨p + 2 * n / h, ?_, ?_⟩
  · have hq := Nat.div_mul_le_self (2 * n) h
    nlinarith only [hpNat, hq]
  · rw [← hunion]
    exact edgeColorable_union A B hpc hBc
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
universe u
theorem eventually_small_pair_volume_min_three_fintype (h : ℕ) (hh : 1 ≤ h) :
    ∃ N : ℕ, ∀ (X : Type u) [Fintype X], N ≤ Fintype.card X →
      ∀ H : SetHypergraph X, H.IsLinear → (∀ e : H, 3 ≤ e.1.ncard) →
      (32 * h ^ 2 * (1 + 4 * h * (1 + 4 * h))) *
        (∑ e : H, e.1.ncard * (e.1.ncard - 1)) < (Fintype.card X) ^ 2 →
      ∃ q : ℕ, 2 * h * q ≤ (h + 6) * Fintype.card X ∧ H.EdgeColorable q := by
  classical
  obtain ⟨N, hN⟩ := eventually_small_pair_volume_min_three h hh
  refine ⟨N, ?_⟩
  intro X _ hn H hlinear hmin hvolume
  let f := Fintype.equivFin X
  let J := H.vertexImage f
  have hJlinear : J.IsLinear := (H.vertexImage_isLinear_iff f f.injective).mpr hlinear
  have hJmin : ∀ e : J, 3 ≤ e.1.ncard := by
    rintro ⟨e, g, hg, rfl⟩
    rw [Set.ncard_image_of_injective _ f.injective]
    exact hmin ⟨g, hg⟩
  have hJvolume : (32 * h ^ 2 * (1 + 4 * h * (1 + 4 * h))) *
      (∑ e : J, e.1.ncard * (e.1.ncard - 1)) < (Fintype.card X) ^ 2 := by
    rw [H.vertexImage_sum_pair_weight f f.injective]
    exact hvolume
  obtain ⟨q, hq, hc⟩ := hN (Fintype.card X) hn J hJlinear hJmin hJvolume
  exact ⟨q, hq, (H.vertexImage_edgeColorable_iff f f.injective q).mp hc⟩
theorem eventually_small_pair_volume_supported (h : ℕ) (hh : 1 ≤ h) :
    ∃ N : ℕ, ∀ (X : Type u) [Fintype X], ∀ U : Set X, N ≤ U.ncard →
      ∀ H : SetHypergraph X, H.IsLinear → (∀ e : H, e.1 ⊆ U) →
      (∀ e : H, 3 ≤ e.1.ncard) →
      (32 * h ^ 2 * (1 + 4 * h * (1 + 4 * h))) *
        (∑ e : H, e.1.ncard * (e.1.ncard - 1)) < U.ncard ^ 2 →
      ∃ q : ℕ, 2 * h * q ≤ (h + 6) * U.ncard ∧ H.EdgeColorable q := by
  classical
  obtain ⟨N, hN⟩ := eventually_small_pair_volume_min_three_fintype.{u} h hh
  refine ⟨N, ?_⟩
  intro X _ U hn H hlinear hsupport hmin hvolume
  let : Fintype U := Fintype.ofFinite U
  let J := H.onVertexSet U
  have hcard : Fintype.card U = U.ncard := Set.fintypeCard_eq_ncard _
  have himage : J.vertexImage (Subtype.val : U → X) = H :=
    H.vertexImage_onVertexSet_eq U (fun e he ↦ hsupport ⟨e, he⟩)
  have hJlinear : J.IsLinear := by
    apply (J.vertexImage_isLinear_iff Subtype.val Subtype.val_injective).mp
    simpa only [himage] using hlinear
  have hJmin : ∀ e : J, 3 ≤ e.1.ncard := by
    intro e
    have h := hmin ⟨Subtype.val '' e.1, e.2⟩
    simpa only [Set.ncard_image_of_injective _ Subtype.val_injective] using h
  have hweight : (∑ e : J, e.1.ncard * (e.1.ncard - 1)) =
      ∑ e : H, e.1.ncard * (e.1.ncard - 1) := by
    rw [← J.vertexImage_sum_pair_weight Subtype.val Subtype.val_injective, himage]
  obtain ⟨q, hq, hc⟩ := hN U (by simpa only [hcard] using hn) J hJlinear hJmin
    (by simpa only [hweight, hcard] using hvolume)
  refine ⟨q, by simpa only [hcard] using hq, ?_⟩
  have hc' := (J.vertexImage_edgeColorable_iff Subtype.val Subtype.val_injective q).mpr hc
  simpa only [himage] using hc'
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
theorem eventually_color_large_edges_of_few_missing_pairs :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H J : SetHypergraph (Fin n),
      H.IsLinear → J ⊆ H → (∀ e : J, 3 ≤ e.1.ncard) →
      ∀ U : Set (Fin n), (∀ e : J, e.1 ⊆ U) → n ≤ 8 * U.ncard →
      64 * (32 * 300 ^ 2 * (1 + 4 * 300 * (1 + 4 * 300))) *
          H.missingOrderedPairs.card < n ^ 2 →
      ∃ q : ℕ, 100 * q ≤ 51 * U.ncard ∧ J.EdgeColorable q := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_small_pair_volume_supported (300 : ℕ) (by norm_num)
  refine ⟨8 * N₀, ?_⟩
  intro n hn H J hlinear hJH hmin U hsupport hU hmissing
  have hUlarge : N₀ ≤ U.ncard := by omega
  have hcharge := H.sum_pair_weight_le_missingOrderedPairs J hlinear hJH hmin
  have hvolume : (32 * 300 ^ 2 * (1 + 4 * 300 * (1 + 4 * 300))) *
      (∑ e : J, e.1.ncard * (e.1.ncard - 1)) < U.ncard ^ 2 := by
    have hsquare : n ^ 2 ≤ 64 * U.ncard ^ 2 := by
      nlinarith only [Nat.mul_le_mul hU hU]
    have hcharge' := Nat.mul_le_mul_left
      (64 * (32 * 300 ^ 2 * (1 + 4 * 300 * (1 + 4 * 300)))) hcharge
    nlinarith only [hmissing, hsquare, hcharge']
  obtain ⟨q, hq, hc⟩ := hN₀ (Fin n) U hUlarge J (hlinear.mono hJH)
    hsupport hmin hvolume
  refine ⟨q, ?_, hc⟩
  norm_num at hq
  omega
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open Finset
theorem eventually_small_classes_of_few_missing_pairs :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℕ, 100 ≤ s →
      ∀ H J : SetHypergraph (Fin n), H.IsLinear → J ⊆ H →
      (∀ e : J, 3 ≤ e.1.ncard) → ∀ U : Set (Fin n), (∀ e : J, e.1 ⊆ U) → n ≤ 8 * U.ncard →
      64 * (32 * 300 ^ 2 * (1 + 4 * 300 * (1 + 4 * 300))) *
        H.missingOrderedPairs.card < n ^ 2 →
      1600 * s * s * H.missingOrderedPairs.card < n ^ 2 →
      ∃ m : ℕ, ∃ c : J.EdgeColoring (Fin m),
        (∀ i, (J.colorCovered c i).ncard ≤ n / s) ∧
        100 * m ≤ 52 * U.ncard ∧ m + n / s ≤ U.ncard ∧ 4 * m ≤ 3 * n := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_color_large_edges_of_few_missing_pairs
  refine ⟨max N₀ 1, ?_⟩
  intro n hn s hs H J hlinear hJH hmin U hsupport hU hmissing hmissing'
  have hnpos : 0 < n := by omega
  have hspos : 0 < s := by omega
  have hUle : U.ncard ≤ n := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Set.ncard_le_card U
  have hweight := H.sum_pair_weight_le_missingOrderedPairs J hlinear hJH hmin
  have hsize : ∀ e : J, e.1.ncard ≤ n / s := by
    intro e
    have hsingle : e.1.ncard * (e.1.ncard - 1) ≤
        ∑ f : J, f.1.ncard * (f.1.ncard - 1) :=
      single_le_sum (f := fun f : J ↦ f.1.ncard * (f.1.ncard - 1))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ e)
    have hsmall : 2 * s * s * (e.1.ncard * (e.1.ncard - 1)) < n * n := by
      have h₁ := Nat.mul_le_mul_left (2 * s * s) (hsingle.trans hweight)
      have h₂ : 2 * s * s * H.missingOrderedPairs.card ≤
          1600 * s * s * H.missingOrderedPairs.card := by
        gcongr
        norm_num
      nlinarith only [h₁, h₂, hmissing']
    exact edge_size_le_small_class_scale n s e.1.ncard hspos (by have h := hmin e; omega) hsmall
  have hincidence : (∑ e : J, e.1.ncard) ≤ H.missingOrderedPairs.card := by
    apply le_trans _ hweight
    apply sum_le_sum
    intro e _
    have h : 1 ≤ e.1.ncard - 1 := by have h' := hmin e; omega
    nlinarith only [Nat.mul_le_mul_left e.1.ncard h]
  obtain ⟨q, hq, ⟨color⟩⟩ := hN₀ n ((le_max_left _ _).trans hn) H J hlinear hJH hmin
    U hsupport hU hmissing
  obtain ⟨m, c, hclasses, hm⟩ := J.exists_small_class_recoloring color (n / s) hsize
  have hm' : m ≤ q + ((∑ e : J, e.1.ncard) / (n / s + 1)) * (n / (n / s / 2 + 1)) := by
    simpa only [Fintype.card_fin] using hm
  have hvolume : 1600 * s * s * (∑ e : J, e.1.ncard) ≤ n * n := by
    have h := Nat.mul_le_mul_left (1600 * s * s) hincidence
    nlinarith only [h, hmissing']
  obtain ⟨hm52, hroom, hslack⟩ := small_class_palette_margins n s (∑ e : J, e.1.ncard)
    U.ncard q m hnpos hs hU hUle hq hvolume hm'
  exact ⟨m, c, hclasses, hm52, hroom, hslack⟩
end Erdos19.SetHypergraph
end

section
namespace Erdos19.SetHypergraph
open _root_.SimpleGraph
open scoped Classical
theorem eventually_color_pairComplete_of_few_missing_pairs :
    ∃ K : ℕ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ H : SetHypergraph (Fin n), H.IsLinear → H.IsPairComplete →
      (∀ e : H, 2 ≤ e.1.ncard) → K * H.missingOrderedPairs.card < n ^ 2 →
      H.EdgeColorable n := by
  classical
  obtain ⟨delta, hd, N₀, hN₀⟩ := eventually_matching_packing_with_outliers (1 / 8) (by norm_num)
  obtain ⟨s, hs⟩ := exists_nat_gt (max 100 (100 / delta))
  have hs100 : 100 ≤ s := by
    have h : (100 : ℝ) < s := (le_max_left _ _).trans_lt hs
    exact le_of_lt (by exact_mod_cast h)
  have hspos : 0 < s := by omega
  have hds : (100 : ℝ) ≤ delta * s := by
    have h : 100 / delta ≤ (s : ℝ) := ((le_max_right _ _).trans_lt hs).le
    have h' := (div_le_iff₀ hd).mp h
    nlinarith only [h']
  obtain ⟨N₁, hN₁⟩ := eventually_small_classes_of_few_missing_pairs
  let C₀ : ℕ := 64 * (32 * 300 ^ 2 * (1 + 4 * 300 * (1 + 4 * 300)))
  let K := C₀ + 1600 * s * s + 1
  refine ⟨K, by dsimp only [K]; positivity,
    max N₁ (max (4 * s * s) (max (2 * N₀) 100)), ?_⟩
  intro n hn H hlinear hcomplete hsize hmissing
  have hn₁ : N₁ ≤ n := by omega
  have hn₀ : 2 * N₀ ≤ n := by omega
  have hnscale : 4 * s * s ≤ n := by omega
  have hn100 : 100 ≤ n := by omega
  have hns : s ≤ n := by nlinarith only [hnscale, hspos]
  have hnpos : 0 < n := by omega
  by_cases hsmall : 8 * H.largePart.vertexSupport.ncard ≤ n
  · simpa only [Fintype.card_fin] using H.edgeColorable_of_support_at_most_eighth hlinear
      hcomplete hsize (by simpa only [Fintype.card_fin] using hnpos)
      (by simpa only [Fintype.card_fin] using hsmall)
  have hsupport : n ≤ 8 * H.largePart.vertexSupport.ncard := by omega
  have hmissing' (c : ℕ) (hc : c ≤ K) : c * H.missingOrderedPairs.card < n ^ 2 :=
    (Nat.mul_le_mul_right _ hc).trans_lt hmissing
  have hC₀ : C₀ ≤ K := by dsimp only [K]; omega
  have hC₁ : 1600 * s * s ≤ K := by dsimp only [K]; omega
  obtain ⟨m, color, hclasses, hm52, _, hm75⟩ := hN₁ n hn₁ s hs100 H H.largePart hlinear
    (fun _ h ↦ h.1) (fun e ↦ e.2.2) H.largePart.vertexSupport
    (fun e v hv ↦ ⟨e, hv⟩) hsupport (hmissing' C₀ hC₀) (hmissing' _ hC₁)
  let X := degreeOutliers H.twoGraph (n / s)
  let C := H.largePart.colorCovered color
  let U := H.largePart.vertexSupport
  have hX : X.ncard ≤ n / s := by
    apply outlier_scale_bound n s X.ncard H.missingOrderedPairs.card hspos hnscale
    · have hcoef : 4 * s * s ≤ K := by
        have h : 4 * s * s ≤ 1600 * s * s :=
          Nat.mul_le_mul_right s (Nat.mul_le_mul_right s (by norm_num))
        exact h.trans hC₁
      simpa only [pow_two] using hmissing' _ hcoef
    · exact H.twoGraph_degreeOutliers_markov n (n / s)
  have hsplit : Xᶜ.ncard + X.ncard = n := by
    have h := Set.ncard_add_ncard_compl X
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, add_comm] using h
  have hb : Xᶜ.ncard = n - X.ncard := by omega
  have hbR : (Xᶜ.ncard : ℝ) = (n : ℝ) - X.ncard := by
    have h : (Xᶜ.ncard : ℝ) + X.ncard = n := by exact_mod_cast hsplit
    linarith only [h]
  have hscale : 100 * (n / s) ≤ n :=
    (Nat.mul_le_mul_right _ hs100).trans (Nat.mul_div_le n s)
  obtain ⟨hmn, hmslack, hroom, hmargin⟩ := outlier_integer_margins n s X.ncard U.ncard m
    hs100 hn100 hX hsupport hm52 hm75
  obtain ⟨hsmallR, hincR⟩ := outlier_real_margins delta hd n s X.ncard hs100 hns hX hds
  rw [← hbR] at hsmallR hincR
  have hbudget (v : Fin n) : (H.twoGraph.neighborSet v).ncard +
      (∑ i : Fin m, if v ∈ C i then 1 else 0) + (if v ∈ U then 1 else 0) ≤ n - 1 := by
    simpa only [Fintype.card_fin] using
      H.large_coloring_parity_degree_budget hlinear hcomplete hsize color v
  have hG (v : ↥(Xᶜ)) : (1 - delta) * Xᶜ.ncard ≤ ((H.twoGraph.induce Xᶜ).degree v : ℝ) := by
    have hbulk := degreeOutliers_bulk_degree H.twoGraph (n / s) v
    have hbulkR : (Xᶜ.ncard : ℝ) ≤
        ((H.twoGraph.induce Xᶜ).neighborSet v).ncard + (n / s : ℕ) := by exact_mod_cast hbulk
    simp only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    have hsmallR' := hsmallR
    push_cast at hsmallR'
    have hxnonneg : (0 : ℝ) ≤ X.ncard := by positivity
    nlinarith only [hbulkR, hsmallR', hxnonneg]
  obtain ⟨M, hM, hMd, hMb⟩ := hN₀ (Fin n) X (by omega) H.twoGraph hG m
    (by simpa only [Fintype.card_fin] using hmn)
    (by
      rw [← hb] at hmslack
      have h : (8 : ℝ) * m ≤ 7 * Xᶜ.ncard := by exact_mod_cast hmslack
      linarith only [h]) C U (n / s) (8 * X.ncard + 1) (by omega) hclasses
    (by
      have hcut := Set.ncard_le_ncard_sdiff_add_ncard U X
      omega)
    (by simpa only [Fintype.card_fin] using hmargin) hsmallR
    (by
      intro v
      have hv : n ≤ (H.twoGraph.neighborSet v.1).ncard + n / s := by
        have hnot := v.2
        change ¬(H.twoGraph.neighborSet v.1).ncard + n / s < Fintype.card (Fin n) at hnot
        simpa only [Fintype.card_fin] using Nat.le_of_not_lt hnot
      have hbv := hbudget v.1
      have hc : (∑ i : Fin m, if v.1 ∈ C i then 1 else 0) ≤ n / s := by omega
      have hle := Nat.add_le_add_right (Nat.add_le_add_right hc (8 * X.ncard + 1)) 1
      exact (Nat.cast_le.mpr hle).trans hincR)
    (by simpa only [Fintype.card_fin] using hbudget)
  have hrest : ∀ e : H, e.1 ∉ H.largePart → e.1.ncard = 2 := by
    intro e he
    have hlo := hsize e
    have hhi : ¬3 ≤ e.1.ncard := fun h ↦ he ⟨e.2, h⟩
    omega
  have havoid : ∀ e : H.largePart, ∀ v ∈ e.1, v ∉ (M (color.color e)).verts := by
    intro e v hv hMv
    exact (hM (color.color e)).2 hMv ⟨e, rfl, hv⟩
  have hMbudget (v : Fin n) : (H.twoGraph.neighborSet v).ncard +
      (∑ i : Fin m, if v ∈ (M i).verts then 0 else 1) ≤ n - m - 1 + m := by
    have h := hMb v
    simp only [Fintype.card_fin] at h
    omega
  have hcolor := H.edgeColorable_of_avoiding_matching_family H.largePart
    hrest m (n - m - 1) color M (fun i ↦ (hM i).1) hMd havoid hMbudget
  have hpalette : m + (n - m - 1 + 1) = n := by omega
  simpa only [hpalette] using hcolor
theorem missingOrderedPairs_antitone {V : Type*} [Fintype V]
    {H J : SetHypergraph V} (hHJ : H ⊆ J) :
    J.missingOrderedPairs ⊆ H.missingOrderedPairs := by
  classical
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hp'.1, ?_⟩
  intro hadj
  exact hp'.2 ⟨hadj.1, hHJ hadj.2⟩
theorem eventually_color_of_few_missing_pairs :
    ∃ K : ℕ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ H : SetHypergraph (Fin n), H.IsLinear →
      (∀ e : H, 2 ≤ e.1.ncard) → K * H.missingOrderedPairs.card < n ^ 2 →
      H.EdgeColorable n := by
  obtain ⟨K, hK, N, hN⟩ := eventually_color_pairComplete_of_few_missing_pairs
  refine ⟨K, hK, N, ?_⟩
  intro n hn H hlinear hsize hmissing
  have hJlinear : H.pairCompletion.IsLinear := pairCompletion_isLinear hlinear
  have hJsize : ∀ e : H.pairCompletion, 2 ≤ e.1.ncard := fun e ↦
    pairCompletion_min_size (fun e he ↦ hsize ⟨e, he⟩) e.1 e.2
  have hJmissing : K * H.pairCompletion.missingOrderedPairs.card < n ^ 2 :=
    (Nat.mul_le_mul_left K (Finset.card_le_card
      (missingOrderedPairs_antitone H.subset_pairCompletion))).trans_lt hmissing
  exact (hN n hn H.pairCompletion hJlinear H.pairCompletion_isPairComplete hJsize
    hJmissing).of_subset
    H.subset_pairCompletion
theorem eventually_color_of_small_missing_pair_density :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ H : SetHypergraph (Fin n), H.IsLinear →
      (∀ e : H, 2 ≤ e.1.ncard) →
      (H.missingOrderedPairs.card : ℝ) < epsilon * (n : ℝ) ^ 2 → H.EdgeColorable n := by
  obtain ⟨K, hK, N, hN⟩ := eventually_color_of_few_missing_pairs
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / K, by positivity, N, ?_⟩
  intro n hn H hlinear hsize hmissing
  apply hN n hn H hlinear hsize
  have h := mul_lt_mul_of_pos_left hmissing hKR
  have hreal : (K : ℝ) * H.missingOrderedPairs.card < (n : ℝ) ^ 2 := by
    simpa only [← mul_assoc, mul_one_div_cancel hKR.ne', one_mul] using h
  exact_mod_cast hreal
end Erdos19.SetHypergraph
end

end


theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R2.H2 := by
  intro hPS_raw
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
  obtain ⟨s, hs, N, hN⟩ := Erdos19.SetHypergraph.eventually_color_of_few_missing_pairs
  refine ⟨s, hs, max N 1, ?_⟩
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
